import Canon.Lemmas.MainEquivalence.CentralCharacters.Proofs.LiftedCharacters
import Canon.Lemmas.MainEquivalence.Comparison.Proofs.TensoredValues
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.PointSheafMaps
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.TensoredImages
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.PointColours
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.UnitBaseChange

/-!
# Langlands functors along an isogeny, after the left adjoints

Let `e₁ ⊣ c₁` and `e₂ ⊣ c₂` be Langlands functors of two groups with their left adjoints, `q` a map
of the stacks of local systems, and `Φ` a functor with natural universal arrows from `e₁ N` to
`Φ (e₂ (q N))`, such as the inverse image of crystals along an isogeny.  Then `c₁ (Φ (e₂ (q N)))` is
the tensor product of `N` with one sheaf, the direct image of `c₂ (e₂ 𝒪)`.  So the values at `q N`
are the maps from the structure sheaf to this tensor product.

## Main results

* `CategoryTheory.Adjunction.nonempty_comp_rightAdjoint_iso`: `Φ` commutes with the right adjoints.
* `SatakeTheory.MainEquivalence.exists_productWith_iso`: the tensor product.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral HopfAlgebra SatakeTheory.CoarseFunctor

noncomputable section

/-- **Right adjoints from universal arrows**: a functor that commutes with the left adjoints up to
universal arrows commutes with the right adjoints. -/
theorem CategoryTheory.Adjunction.nonempty_comp_rightAdjoint_iso {A₁ A₂ S₁ S₂ : Type*}
    [Category* A₁] [Category* A₂] [Category* S₁] [Category* S₂] {e₁ : S₁ ⥤ A₁} {c₁ : A₁ ⥤ S₁}
    (adj₁ : e₁ ⊣ c₁) {e₂ : S₂ ⥤ A₂} {c₂ : A₂ ⥤ S₂} (adj₂ : e₂ ⊣ c₂) {q : S₁ ⥤ S₂} {q' : S₂ ⥤ S₁}
    (adj : q ⊣ q') {Φ : A₂ ⥤ A₁} (v : e₁ ⟶ q ⋙ e₂ ⋙ Φ) (hv : ∀ N, Φ.IsUniversalArrowTo (v.app N)) :
    Nonempty (Φ ⋙ c₁ ≅ c₂ ⋙ q') := by
  let E (N : S₁) (B : A₂) : ((q ⋙ e₂).obj N ⟶ B) ≃ (N ⟶ (Φ ⋙ c₁).obj B) :=
    (Equiv.ofBijective _ (hv N B)).trans (adj₁.homEquiv N (Φ.obj B))
  have hE (N B f) : E N B f = adj₁.homEquiv N (Φ.obj B) (v.app N ≫ Φ.map f) := rfl
  let a : q ⋙ e₂ ⊣ Φ ⋙ c₁ := .mkOfHomEquiv
    { homEquiv := E
      homEquiv_naturality_left_symm := fun {N' N B} f g => by
        obtain ⟨g, rfl⟩ := (E N B).surjective g
        refine (Equiv.symm_apply_eq _).2 ?_
        rw [Equiv.symm_apply_apply, hE, hE, Functor.map_comp, ← adj₁.homEquiv_naturality_left]
        exact congrArg _ (v.naturality_assoc f (Φ.map g))
      homEquiv_naturality_right := fun {N B B'} f g => by
        rw [hE, hE, Functor.map_comp, ← Category.assoc, adj₁.homEquiv_naturality_right]
        rfl }
  exact ⟨a.rightAdjointUniq (adj.comp adj₂)⟩

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H₁ H₂ : Type u} [CommRing H₁] [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] [ConnectedSpace (PrimeSpectrum H₂)]
  {Λ₁ Λ₂ : Type u} [AddCommGroup Λ₁] [Module.Free ℤ Λ₁] [Module.Finite ℤ Λ₁] [AddCommGroup Λ₂]
  [Module.Free ℤ Λ₂] [Module.Finite ℤ Λ₂] {Hd₁ Hd₂ : Type u} [CommRing Hd₁] [HopfAlgebra k Hd₁]
  [CommRing Hd₂] [HopfAlgebra k Hd₂] [Algebra.FiniteType k Hd₂]
  [ConnectedSpace (PrimeSpectrum Hd₁)] [ConnectedSpace (PrimeSpectrum Hd₂)]
  {P₁ : Pinning k H₁ Λ₁} {P₂ : Pinning k H₂ Λ₂} {Pd₁ : Pinning k Hd₁ (Module.Dual ℤ Λ₁)}
  {Pd₂ : Pinning k Hd₂ (Module.Dual ℤ Λ₂)} {D₁ : LanglandsDatum X P₁ Pd₁}
  {D₂ : LanglandsDatum X P₂ Pd₂}

/-- **Langlands functors along an isogeny, after the left adjoints**, are tensor products with one
sheaf, whose sections are the values. -/
theorem exists_productWith_iso (h₂ : IsReductive k H₂) (hd₁ : IsReductive k Hd₁)
    (hd₂ : IsReductive k Hd₂) {q : D₂.LS ⟶ D₁.LS} {Φ : D₂.Crystals ⥤ D₁.Crystals}
    (v : D₁.e ⟶ hoPull q ⋙ D₂.e ⋙ Φ) (hv : ∀ N, Φ.IsUniversalArrowTo (v.app N)) :
    ∃ a : SheafClasses D₁.LS, ∀ N : D₁.Sheaves,
      Nonempty ((StableHomotopy.map (isStableCategory_halfTwisted D₁.L)
        (isStableCategory_qcoh D₁.LS) D₁.c).obj (Φ.obj (D₂.e.obj ((hoPull q).obj N))) ≅
          (productWith a).obj N) ∧
      ∀ p : ℤ, Nonempty (D₂.Value ((hoPull q).obj N) p ≃ₗ[k]
        (unitObject D₁.LS ⟶ ((productWith a).obj N)⟦p⟧)) := by
  have : Algebra.Smooth k Hd₁ := hd₁.1
  have : Algebra.Smooth k Hd₂ := hd₂.1
  have hY₁ := isPerfectArtinStack_localSystems (X := X) hd₁ D₁.isClassifyingStack
  have hY₂ := isPerfectArtinStack_localSystems (X := X) hd₂ D₂.isClassifyingStack
  obtain ⟨q', ⟨a⟩⟩ := exists_hoPull_adjunction hY₁ hY₂ q
  obtain ⟨i⟩ := D₁.adj.nonempty_comp_rightAdjoint_iso D₂.adj a v hv
  obtain ⟨j⟩ := D₂.nonempty_comp_functor_iso h₂ hd₂
  let A := D₂.functor.obj D₂.vacuum
  refine ⟨sheafClass (q'.obj A).as.as, fun N => ?_⟩
  obtain ⟨t⟩ := nonempty_comp_tensorClass_iso hY₂ hY₁ a (sheafClass N.as.as)
  have hN : sheafClass ((hoPull q).obj N).as.as = pullbackClass q (sheafClass N.as.as) :=
    (pullbackClass_sheafClass q N.as.as).symm
  obtain ⟨s⟩ := nonempty_tensorClass_comm A.as.as ((hoPull q).obj N).as.as
  obtain ⟨s'⟩ := nonempty_tensorClass_comm N.as.as (q'.obj A).as.as
  have e : q'.obj (D₂.functor.obj (D₂.e.obj ((hoPull q).obj N))) ≅
      (productWith (sheafClass (q'.obj A).as.as)).obj N :=
    q'.mapIso (j.app _ ≪≫ s ≪≫ eqToIso (congrArg (fun c => (Tori.tensorClass c).obj A) hN)) ≪≫
      (t.app A).symm ≪≫ s'
  refine ⟨⟨i.app _ ≪≫ e⟩, fun p => ?_⟩
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u}
    (hC := isStableCategory_halfTwisted D₂.L) (hD := isStableCategory_qcoh D₂.LS)
    D₂.preservesSmallColimits
  let := D₂.adj.leftAdjointCommShift ℤ
  have := D₂.adj.left_adjoint_additive
  have := linear_leftAdjoint_of_hasLanglandsLaws h₂ hd₂ D₂.isClassifyingStack D₂.isDetLine
    D₂.isSatakeMap D₂.hasLanglandsLaws D₂.adj
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u} (hC := isStableCategory_qcoh D₁.LS)
    (hD := isStableCategory_qcoh D₂.LS) (preservesSmallColimits_underlyingPullback_field q)
  let b := a.comp D₂.adj
  let T : D₁.Sheaves ⥤ D₂.Crystals := hoPull q ⋙ D₂.e
  have hb (V) : Function.Bijective fun x : V ⟶ (productWith (sheafClass (q'.obj A).as.as)).obj N =>
      T.map x ≫ T.map e.inv ≫ b.counit.app _ := by
    convert (b.homEquiv V _).symm.bijective.comp (e.homToEquiv (Z := V)).symm.bijective using 2
    rw [← Category.assoc, ← T.map_comp, Function.comp_apply, Adjunction.homEquiv_counit]
    rfl
  obtain ⟨f⟩ := T.nonempty_shift_equiv (k := k) hb (unitObject D₁.LS) p
  have u : T.obj (unitObject D₁.LS) ≅ D₂.vacuum := D₂.e.mapIso (eqToIso (hoPull_obj_unitObject q))
  exact ⟨(f.trans (Linear.homCongr k u (Iso.refl _))).symm⟩

end SatakeTheory.MainEquivalence
