import Canon.Lemmas.MainEquivalence.Kernels.Proofs.SheafKernels

/-!
# Transforms of sheaves with kernels

A sheaf `K` on a correspondence `a : H ⟶ X`, `b : H ⟶ Y` of prestacks has a transform from sheaves
on `X` to sheaves on `Y`: pull back along `a`, multiply with `K` and apply the right adjoint of
pullback along `b`.  If the kernel has a dual, the transform is right adjoint to the functor from
`Y` to `X` with the dual kernel.

## Main definitions and results

* `SatakeTheory.MainEquivalence.HasTransform`: transforms with a given kernel.
* `SatakeTheory.MainEquivalence.HasTransform.nonempty_adjunction`: the adjunction.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory DerivedGeometry LanglandsSpectral

namespace CategoryTheory.KernelFunctor

variable {X Y A B : Type*} [Category* X] [Category* Y] [Category* A] [Category* B] {p : Y ⥤ A}
  {q : X ⥤ B} {L : A ⥤ B} {R : B ⥤ A} {G : Y ⥤ X} {Φ : X ⥤ Y}

/-- Natural universal arrows on one side of an adjunction and couniversal ones on the other give an
adjunction. -/
theorem nonempty_adjunction (adj : L ⊣ R) {η : p ⋙ L ⟶ G ⋙ q}
    (hη : ∀ M, q.IsUniversalArrowTo (η.app M)) {ε : Φ ⋙ p ⟶ q ⋙ R}
    (hε : ∀ E M, Function.Bijective fun φ : M ⟶ Φ.obj E => p.map φ ≫ ε.app E) :
    Nonempty (G ⊣ Φ) := by
  let e (M E) : (G.obj M ⟶ E) ≃ (p.obj M ⟶ R.obj (q.obj E)) :=
    (Equiv.ofBijective _ (hη M E)).trans (adj.homEquiv _ _)
  let d (M E) : (M ⟶ Φ.obj E) ≃ (p.obj M ⟶ R.obj (q.obj E)) := Equiv.ofBijective _ (hε E M)
  have he {M E} (f : G.obj M ⟶ E) : e M E f = adj.homEquiv _ _ (η.app M ≫ q.map f) := rfl
  have hd {M E} (f : M ⟶ Φ.obj E) : d M E f = p.map f ≫ ε.app E := rfl
  refine ⟨Adjunction.mkOfHomEquiv
    { homEquiv := fun M E => (e M E).trans (d M E).symm
      homEquiv_naturality_left_symm := fun {M M' E} f g => (e M E).injective ?_
      homEquiv_naturality_right := fun {M E E'} f g => (d M E').injective ?_ }⟩
  · have h := η.naturality f
    dsimp at h
    simp only [Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
    rw [he, q.map_comp, ← reassoc_of% h, adj.homEquiv_naturality_left, ← he,
      Equiv.apply_symm_apply, hd, hd, p.map_comp, Category.assoc]
  · have h := ε.naturality g
    dsimp at h
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
    rw [hd, p.map_comp, Category.assoc, h, ← Category.assoc, ← hd, Equiv.apply_symm_apply, he, he,
      q.map_comp, ← Category.assoc, adj.homEquiv_naturality_right]

end CategoryTheory.KernelFunctor

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X Y H : Prestack k}

/-- The functor `Φ` is the transform with the kernel `K` on the correspondence `a`, `b`: its values
are the images, under the right adjoint of pullback along `b`, of the products of `K` with pullbacks
along `a`. -/
def HasTransform (a : H ⟶ X) (b : H ⟶ Y) (K : sheafColours H)
    (Φ : sheafColours X ⥤ sheafColours Y) : Prop :=
  ∃ ε : Φ ⋙ colourPullback b ⟶ colourPullback a ⋙ tensorRight K,
    ∀ A B, Function.Bijective fun φ : B ⟶ Φ.obj A => (colourPullback b).map φ ≫ ε.app A

/-- **Transforms are right adjoint to functors with the dual kernel.** -/
theorem HasTransform.nonempty_adjunction {a : H ⟶ X} {b : H ⟶ Y} {K K' : sheafColours H}
    [ExactPairing K' K] {Φ : sheafColours X ⥤ sheafColours Y} {G : sheafColours Y ⥤ sheafColours X}
    (hΦ : HasTransform a b K Φ) (hG : HasKernel b a K' G) : Nonempty (G ⊣ Φ) := by
  obtain ⟨ε, hε⟩ := hΦ
  obtain ⟨η, hη⟩ := hG
  exact KernelFunctor.nonempty_adjunction (tensorRightAdjunction K' K) hη hε

end SatakeTheory.MainEquivalence

end
