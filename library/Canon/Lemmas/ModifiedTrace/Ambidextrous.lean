/-
The trace on the right ideal of a simple ambidextrous object: existence, with its values on the
endomorphisms of the object, and comparison with the other right traces on the ideal.
-/
import Canon.Lemmas.ModifiedTrace.Ideal
import Canon.Lemmas.ModifiedTrace.RibbonSystem

/-!
# The trace of an ambidextrous object, as a lemma

A simple ambidextrous object `J` of a linear ribbon category carries a right trace on the ideal
of the retracts of the objects `J ⊗ X` whose value on the endomorphism `a • 𝟙 J` is `a`:
`ModifiedTrace.exists_isRightTrace_rightIdealOf`.  The trace is
`RightPartialTraceSystem.extTrace` in the partial-trace system `ModifiedTrace.ribbonSystem` of
the ribbon category.  Every right trace `t'` on this ideal is `t' (𝟙 J)` times a right trace
with the value `1` at `𝟙 J`: `ModifiedTrace.IsRightTrace.eq_smul_of_isAmbidextrous`.

Both rest on the identity `tr_r^Z (f ≫ g) = tr_r^{Z'} (g ≫ f)` for `f : J ⊗ Z ⟶ J ⊗ Z'` and
`g : J ⊗ Z' ⟶ J ⊗ Z`, `ModifiedTrace.ribbonSystem_ptr_comp_comm`.
-/

universe w v u

namespace ModifiedTrace

open CategoryTheory MonoidalCategory BraidedCategory

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- For a simple ambidextrous object `J` of a `k`-linear ribbon category, the right partial
traces of `f ≫ g` and of `g ≫ f` agree, for `f : J ⊗ Z ⟶ J ⊗ Z'` and `g : J ⊗ Z' ⟶ J ⊗ Z`.
Ambidexterity is applied to an endomorphism of `J ⊗ J` built from `f`, `g` and the braiding of
`J` with itself, whose right partial trace is the twist of `J`, an invertible scalar. -/
theorem ribbonSystem_ptr_comp_comm {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ) {J : C}
    (hJ : IsAmbidextrous k θ J) {Z Z' : C} (f : J ⊗ Z ⟶ J ⊗ Z') (g : J ⊗ Z' ⟶ J ⊗ Z) :
    (ribbonSystem (k := k) hθ).ptr J Z (f ≫ g) = (ribbonSystem (k := k) hθ).ptr J Z' (g ≫ f) := by
  have hθJ : IsIso ((ribbonSystem (k := k) hθ).ptr J J (β_ J J).hom) := by
    rw [show (ribbonSystem (k := k) hθ).ptr J J (β_ J J).hom = θ.hom.app J from
      rightPartialTrace_braiding θ J]
    infer_instance
  exact (ribbonSystem (k := k) hθ).ptr_comp_comm hJ.2.1 hJ.2.2 (β_ J J).hom hθJ f g

/-- A simple ambidextrous object `J` of a `k`-linear ribbon category with twist `θ` gives a
right trace on the ideal of the retracts of the objects `J ⊗ X` whose value on the endomorphism
`a • 𝟙 J` of `J` is `a`. -/
theorem exists_isRightTrace_rightIdealOf (θ : 𝟭 C ≅ 𝟭 C) (hθ : TensorCat.IsRibbon θ) (J : C)
    (hJ : IsAmbidextrous k θ J) :
    ∃ t : ∀ P : (rightIdealOf J).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k,
      IsRightTrace θ (rightIdealOf J) t ∧
        ∀ a : k, t ⟨J, rightIdealOf_self J⟩ (a • 𝟙 J) = a := by
  have hs : Function.Bijective fun c : k => c • 𝟙 J := hJ.2.1
  let P : PartialTraceSystem k C := ribbonSystem hθ
  have hc : ∀ {Z Z' : C} (f : J ⊗ Z ⟶ J ⊗ Z') (g : J ⊗ Z' ⟶ J ⊗ Z),
      P.ptr J Z (f ≫ g) = P.ptr J Z' (g ≫ f) := ribbonSystem_ptr_comp_comm hθ hJ
  refine ⟨fun U => P.extTrace hs U.property, ⟨hθ, isIdeal_rightIdealOf J, ?_, ?_⟩, fun a => ?_⟩
  · intro V W f g
    exact P.extTrace_cyclic hs hc V.property W.property f g
  · intro V W h f
    exact P.extTrace_tensor hs hc V.property W h f
  · rw [map_smul, P.extTrace_self_id hs hc (rightIdealOf_self J), smul_eq_mul, mul_one]

/-- Let `J` be a simple ambidextrous object of a `k`-linear ribbon category and `t` a right
trace on the ideal of the retracts of the objects `J ⊗ X` with `t (𝟙 J) = 1`.  Then every right
trace `t'` on this ideal is `t' (𝟙 J) • t`. -/
theorem IsRightTrace.eq_smul_of_isAmbidextrous {θ : 𝟭 C ≅ 𝟭 C} {J : C}
    (hJ : IsAmbidextrous k θ J)
    {t t' : ∀ P : (rightIdealOf J).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}
    (ht : IsRightTrace θ (rightIdealOf J) t) (h1 : t ⟨J, rightIdealOf_self J⟩ (𝟙 J) = 1)
    (ht' : IsRightTrace θ (rightIdealOf J) t') :
    t' = t' ⟨J, rightIdealOf_self J⟩ (𝟙 J) • t := by
  have hθ : TensorCat.IsRibbon θ := ht.1
  have hs : Function.Bijective fun c : k => c • 𝟙 J := hJ.2.1
  let P : PartialTraceSystem k C := ribbonSystem hθ
  have hc : ∀ {Z Z' : C} (f : J ⊗ Z ⟶ J ⊗ Z') (g : J ⊗ Z' ⟶ J ⊗ Z),
      P.ptr J Z (f ≫ g) = P.ptr J Z' (g ≫ f) := ribbonSystem_ptr_comp_comm hθ hJ
  have hJJ : rightIdealOf J J := rightIdealOf_self J
  have hI : IsIdeal (rightIdealOf J) := isIdeal_rightIdealOf J
  have key : ∀ s : ∀ P : (rightIdealOf J).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k,
      IsRightTrace θ (rightIdealOf J) s → ∀ (U : (rightIdealOf J).FullSubcategory)
        (a : U.obj ⟶ U.obj), s U a = s ⟨J, hJJ⟩ (𝟙 J) * P.extTrace hs U.property a := by
    intro s hs' U a
    obtain ⟨Z, ⟨ρ⟩⟩ := U.property
    have hJZ : rightIdealOf J (J ⊗ Z) := (hI.2 J Z hJJ).1
    exact P.eq_mul_extTrace hs hc ρ U.property (s U) (s ⟨J ⊗ Z, hJZ⟩) (s ⟨J, hJJ⟩)
      (fun a b => hs'.2.2.1 U ⟨J ⊗ Z, hJZ⟩ a b) (fun f => hs'.2.2.2 ⟨J, hJJ⟩ Z hJZ f) a
  funext U
  ext a
  have e := key t ht U a
  rw [h1, one_mul] at e
  rw [key t' ht' U a, ← e]
  rfl

end ModifiedTrace
