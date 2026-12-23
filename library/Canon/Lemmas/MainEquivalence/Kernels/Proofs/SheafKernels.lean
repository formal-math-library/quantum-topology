import Canon.Lemmas.MainEquivalence.Kernels.BaseChange
import Canon.Lemmas.MainEquivalence.Kernels.Composition
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Prestacks.Proofs.TensoredArrows

/-!
# Functors of sheaves with kernels

A sheaf `K` on a correspondence `a : H ⟶ X`, `b : H ⟶ Y` of prestacks gives a functor from sheaves
on `X` to sheaves on `Y`: pull back along `a`, multiply with `K` and push forward along `b`, that
is, apply the left adjoint of pullback along `b`.  The composite of two such functors has a kernel,
too.

## Main definitions and results

* `SatakeTheory.MainEquivalence.HasKernel`: functors with a given kernel.
* `SatakeTheory.MainEquivalence.exists_hasKernel`: there is a functor with a given kernel.
* `SatakeTheory.MainEquivalence.HasKernel.nonempty_iso`: it is unique up to isomorphism.
* `SatakeTheory.MainEquivalence.HasKernel.comp`: the kernel of a composite.
* `SatakeTheory.MainEquivalence.HasKernel.nonempty_iso_pullback`: base change.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.IsUniversalArrowTo DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X Y Z H H₁ H₂ H₃ P : Prestack k}

/-- **The projection formula**, with the sheaf from the base on the left. -/
theorem isUniversalArrowTo_whiskerLeft {m : P ⟶ H} (hm : IsUniversallyLeftAdjointable m)
    {K : sheafColours P} {N : sheafColours H} {κ : K ⟶ (colourPullback m).obj N}
    (hκ : (colourPullback m).IsUniversalArrowTo κ) (h : sheafColours H) :
    (colourPullback m).IsUniversalArrowTo
      ((colourPullback m).obj h ◁ κ ≫ μ (colourPullback m) h N) := by
  have := quasicategory_dgAlgebra k
  have hr := isUniversalArrowTo_whiskerRight_colourPullback (isCoCartesianFamily_moduleFamilyProj k)
    hm hκ h
  have e : (colourPullback m).obj h ◁ κ ≫ μ (colourPullback m) h N =
      (β_ _ _).hom ≫ (κ ▷ (colourPullback m).obj h ≫ μ (colourPullback m) N h) ≫
        (colourPullback m).map (β_ N h).hom := by
    rw [Functor.map_braiding]
    simp
  rw [e]
  exact (precomp_iff _ _).2 ((postcomp_iff _ _).2 hr)

/-- The functor `Φ` has the kernel `K` on the correspondence `a`, `b`: its values are the direct
images along `b` of the products of `K` with pullbacks along `a`. -/
def HasKernel (a : H ⟶ X) (b : H ⟶ Y) (K : sheafColours H) (Φ : sheafColours X ⥤ sheafColours Y) :
    Prop :=
  ∃ η : colourPullback a ⋙ tensorRight K ⟶ Φ ⋙ colourPullback b,
    ∀ A, (colourPullback b).IsUniversalArrowTo (η.app A)

/-- There is a functor with a given kernel. -/
theorem exists_hasKernel (a : H ⟶ X) {b : H ⟶ Y} (hb : IsUniversallyLeftAdjointable b)
    (K : sheafColours H) : ∃ Φ, HasKernel a b K Φ := by
  have := quasicategory_dgAlgebra k
  have := isRightAdjoint_colourPullback (isCoCartesianFamily_moduleFamilyProj k) hb
  let adj := Adjunction.ofIsRightAdjoint (colourPullback b)
  exact ⟨(colourPullback a ⋙ tensorRight K) ⋙ (colourPullback b).leftAdjoint,
    Functor.whiskerLeft (colourPullback a ⋙ tensorRight K) adj.unit, fun A =>
      adj.isUniversalArrowTo_unit _⟩

namespace HasKernel

variable {a : H ⟶ X} {b : H ⟶ Y} {K K' : sheafColours H} {Φ Φ' : sheafColours X ⥤ sheafColours Y}

/-- Functors with isomorphic kernels are isomorphic. -/
theorem nonempty_iso (h : HasKernel a b K Φ) (e : K ≅ K') (h' : HasKernel a b K' Φ') :
    Nonempty (Φ ≅ Φ') := by
  obtain ⟨η, hη⟩ := h
  obtain ⟨η', hη'⟩ := h'
  obtain ⟨i, -⟩ := exists_natIso (Functor.isoWhiskerLeft (colourPullback a)
    ((tensoringRight _).mapIso e)) hη hη'
  exact ⟨i⟩

/-- **The composite of functors with kernels has a kernel**, the direct image of the exterior
product. -/
theorem comp {a₁ : H₁ ⟶ X} {b₁ : H₁ ⟶ Y} {a₂ : H₂ ⟶ Y} {b₂ : H₂ ⟶ Z} {a₃ : H₃ ⟶ X} {b₃ : H₃ ⟶ Z}
    {p₁ : P ⟶ H₁} {p₂ : P ⟶ H₂} {m : P ⟶ H₃} {K₁ : sheafColours H₁} {K₂ : sheafColours H₂}
    {K₃ : sheafColours H₃} {Φ : sheafColours X ⥤ sheafColours Y}
    {Ψ : sheafColours Y ⥤ sheafColours Z} (hΦ : HasKernel a₁ b₁ K₁ Φ) (hΨ : HasKernel a₂ b₂ K₂ Ψ)
    (hb : IsUniversallyLeftAdjointable b₁) (hb' : SSet.leftFibrations b₁.hom.left)
    (sq : IsPullback p₁.hom.left p₂.hom.left b₁.hom.left a₂.hom.left)
    (wX : p₁ ≫ a₁ = m ≫ a₃) (wZ : p₂ ≫ b₂ = m ≫ b₃) (hm : IsUniversallyLeftAdjointable m)
    {κ : (colourPullback p₁).obj K₁ ⊗ (colourPullback p₂).obj K₂ ⟶ (colourPullback m).obj K₃}
    (hκ : (colourPullback m).IsUniversalArrowTo κ) : HasKernel a₃ b₃ K₃ (Φ ⋙ Ψ) := by
  obtain ⟨η, hη⟩ := hΦ
  obtain ⟨ζ, hζ⟩ := hΨ
  have wY : p₁ ≫ b₁ = p₂ ≫ a₂ := ObjectProperty.hom_ext _ (Over.OverMorphism.ext sq.w)
  obtain ⟨i, -, -⟩ := exists_colourPullback_square wX
  obtain ⟨j, -, hj⟩ := exists_colourPullback_square wY
  obtain ⟨l, -, -⟩ := exists_colourPullback_square wZ
  obtain ⟨θ, -, hθ⟩ := KernelFunctor.exists_comp (F := 𝟭 _) (Φ := Φ) (Ψ := Φ ⋙ Ψ)
    (b₂ := colourPullback b₂) (b₃ := colourPullback b₃) (η := η)
    (ζ := Functor.whiskerLeft Φ ζ) i j l (κ := κ)
    (fun A => isUniversalArrowTo_pullback_tensor hb hb' sq (fun A => ⟨_, hj A⟩) (hη A) K₂)
    (fun A => hζ (Φ.obj A)) fun A => isUniversalArrowTo_whiskerLeft hm hκ A
  exact ⟨θ, hθ⟩

/-- **Functors with kernels commute with base change.** -/
theorem nonempty_iso_pullback {H' X' Y' : Prestack k} {a' : H' ⟶ X'} {b' : H' ⟶ Y'}
    {K' : sheafColours H'} {Ψ : sheafColours X' ⥤ sheafColours Y'} (hΦ : HasKernel a b K Φ)
    (hΨ : HasKernel a' b' K' Ψ) (hb : IsUniversallyLeftAdjointable b)
    (hb' : SSet.leftFibrations b.hom.left) {h : H' ⟶ H} {x : X' ⟶ X} {y : Y' ⟶ Y}
    (sq : IsPullback h.hom.left b'.hom.left b.hom.left y.hom.left) (w : h ≫ a = a' ≫ x)
    (e : (colourPullback h).obj K ≅ K') :
    Nonempty (Φ ⋙ colourPullback y ≅ colourPullback x ⋙ Ψ) := by
  have := quasicategory_dgAlgebra k
  have : SSet.InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  obtain ⟨η, hη⟩ := hΦ
  obtain ⟨ζ, hζ⟩ := hΨ
  have w' : h ≫ b = b' ≫ y := ObjectProperty.hom_ext _ (Over.OverMorphism.ext sq.w)
  obtain ⟨i, -, -⟩ := exists_colourPullback_square w
  obtain ⟨j, -, hj⟩ := exists_colourPullback_square w'
  exact KernelFunctor.nonempty_iso_pullback i j e (fun A =>
    isUniversalArrowTo_colourPullback_push w' (fun ζ hζ =>
      (hb.isLeftAdjointableAt_field (𝟙 Y)).isKeptUniversal_of_isPullback hb' sq w' hζ) (hη A) hj) hζ

end HasKernel

end SatakeTheory.MainEquivalence

end
