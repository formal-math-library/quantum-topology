import Canon.Lemmas.MainEquivalence.Zeros.LineFunctions

/-!
# Maps to affine schemes extend with their functions

## Main result

* `MainEquivalence.exists_comp_eq_of_functions`: if functions on `Z` are determined on `U`, then a
  map from `U` to an affine scheme extends to `Z` as soon as the inverse images of generating
  functions do.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace MainEquivalence

variable {k : Type u} [CommRing k] {Z U : Over (Spec (CommRingCat.of k))} {H : Type u} [CommRing H]
  [Algebra k H]

attribute [local instance] SplitTorus.globalAlgebra

/-- **Maps to affine schemes extend with their functions.** -/
theorem exists_comp_eq_of_functions {j : U ⟶ Z} (hj : Function.Injective j.left.appTop)
    {t : Set H} (ht : Algebra.adjoin k t = ⊤)
    (f : U ⟶ (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))
    (h : ∀ a ∈ t, ∃ g : Z ⟶ lineMonoid k,
      coordinateOfMap (j ≫ g) = f.left.appTop ((Scheme.ΓSpecIso (.of H)).inv a)) :
    ∃ f' : Z ⟶ (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)), j ≫ f' = f := by
  let r : Γ(Z.left, ⊤) →ₐ[k] Γ(U.left, ⊤) :=
    { j.left.appTop.hom with
      commutes' := fun c => by
        change j.left.appTop.hom (((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ Z.hom.appTop).hom c) =
          ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ U.hom.appTop).hom c
        rw [← CommRingCat.comp_apply, Category.assoc, ← Scheme.Hom.comp_appTop, Over.w] }
  let a : CommRingCat.of H ⟶ Γ(U.left, ⊤) := (Scheme.ΓSpecIso (.of H)).inv ≫ f.left.appTop
  have hf : U.left.toSpecΓ ≫ Spec.map a = f.left :=
    SplitTorus.toSpecΓ_SpecMap_ΓSpecIso_inv_appTop f.left
  let ψ : H →ₐ[k] Γ(U.left, ⊤) :=
    { a.hom with
      commutes' := fun c => by
        have e : CommRingCat.ofHom (algebraMap k H) ≫ a =
            (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ U.hom.appTop := by
          rw [← SplitTorus.ΓSpecIso_inv_toSpecΓ_SpecMap (X := U.left)
            (CommRingCat.ofHom (algebraMap k H) ≫ a), Spec.map_comp,
            ← Category.assoc U.left.toSpecΓ, hf]
          exact congrArg (fun f ↦ _ ≫ Scheme.Hom.appTop f) (Over.w f)
        exact congrArg (fun f => f.hom c) e }
  have hr : ψ.range ≤ r.range := by
    rw [← Algebra.map_top, ← ht, AlgHom.map_adjoin, Algebra.adjoin_le_iff]
    rintro _ ⟨c, hc, rfl⟩
    obtain ⟨g, hg⟩ := h c hc
    exact ⟨coordinateOfMap g, hg⟩
  let φ : H →ₐ[k] Γ(Z.left, ⊤) := (AlgEquiv.ofInjective r hj).symm.toAlgHom.comp
    ((Subalgebra.inclusion hr).comp ψ.rangeRestrict)
  have hφ (c : H) : r (φ c) = ψ c :=
    congrArg Subtype.val ((AlgEquiv.ofInjective r hj).apply_symm_apply _)
  refine ⟨Over.homMk (Z.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ.toRingHom)) ?_,
    Over.OverMorphism.ext ?_⟩
  · have e : CommRingCat.ofHom (algebraMap k H) ≫ CommRingCat.ofHom φ.toRingHom =
        (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ Z.hom.appTop :=
      CommRingCat.hom_ext (RingHom.ext φ.commutes)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Spec.map_comp _ _).symm).trans ?_)
    rw [e]
    exact SplitTorus.toSpecΓ_SpecMap_ΓSpecIso_inv_appTop Z.hom
  · have e : CommRingCat.ofHom φ.toRingHom ≫ j.left.appTop = a :=
      CommRingCat.hom_ext (RingHom.ext hφ)
    show j.left ≫ Z.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ.toRingHom) = f.left
    rw [Scheme.toSpecΓ_naturality_assoc, ← Spec.map_comp, e, hf]

end MainEquivalence

end
