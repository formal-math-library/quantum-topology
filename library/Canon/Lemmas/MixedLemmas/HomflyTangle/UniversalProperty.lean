/-
The universal property of the morphisms of the framed HOMFLY-PT skein category.
-/
import Canon.Lemmas.FurtherTheory.HomflySkein.PlacedRelations
import Canon.Lemmas.Homfly.SkeinCategory.TangleFunctor

/-!
# Linear maps out of the skein category

The linear maps out of the morphisms between two sign words of the framed HOMFLY-PT skein category
are the functions of framed tangles that satisfy the three local relations, with any tangles below
and above and beside any strands.

## Main results

* `MixedLemmas.existsUnique_linearMap_skein`: this universal property.
-/

open CategoryTheory MonoidalCategory TangleB Homfly FurtherTheory.HomflySkein

universe w

noncomputable section

namespace MixedLemmas

section Placed

variable {k : Type w} [CommRing k] {M : Type*} [AddCommGroup M] [Module k M]

/-- The value of a linear map at a combination of tangles that is placed beside strands and composed
with `f` below and `g` above. -/
def placedMap {U W A X Y : FreeLinear k FT} (Φ : (U ⟶ W) →ₗ[k] M) (f : U ⟶ A ⊗ X)
    (g : A ⊗ Y ⟶ W) : (X ⟶ Y) →ₗ[k] M :=
  Φ ∘ₗ Linear.leftComp k W f ∘ₗ Linear.rightComp k (A ⊗ X) g ∘ₗ (tensorLeft A).mapLinearMap k

/-- The value at one tangle between two tangles. -/
theorem placedMap_single {U W A X Y : FreeLinear k FT} (Φ : (U ⟶ W) →ₗ[k] M)
    (f : U.obj ⟶ A.obj ⊗ X.obj) (g : A.obj ⊗ Y.obj ⟶ W.obj) (b : X.obj ⟶ Y.obj) :
    placedMap Φ (FreeLinear.single f) (FreeLinear.single g) (FreeLinear.single b) =
      Φ (FreeLinear.single (f ≫ A.obj ◁ b ≫ g)) := by
  refine congrArg Φ (?_ : (FreeLinear.single f : U ⟶ A ⊗ X) ≫
    A ◁ (FreeLinear.single b : X ⟶ Y) ≫ (FreeLinear.single g : A ⊗ Y ⟶ W) = _)
  rw [FreeLinear.whiskerLeft_single]
  exact (congrArg _ (FreeLinear.single_comp_single (X := A ⊗ X) (Y := A ⊗ Y) (Z := W)
    (A.obj ◁ b) g)).trans (FreeLinear.single_comp_single (X := U) (Y := A ⊗ X) (Z := W) f _)

/-- A combination that vanishes between any two tangles vanishes between combinations of tangles. -/
theorem placedMap_eq_zero {U W A X Y : FreeLinear k FT} (Φ : (U ⟶ W) →ₗ[k] M) {s : X ⟶ Y}
    (h : ∀ (f : U.obj ⟶ A.obj ⊗ X.obj) (g : A.obj ⊗ Y.obj ⟶ W.obj),
      placedMap Φ (FreeLinear.single f) (FreeLinear.single g) s = 0)
    (f : U ⟶ A ⊗ X) (g : A ⊗ Y ⟶ W) : Φ (f ≫ A ◁ s ≫ g) = 0 := by
  induction f using FreeLinear.hom_induction with
  | zero => rw [Limits.zero_comp, map_zero]
  | add f f' hf hf' => rw [Preadditive.add_comp, map_add, hf, hf', add_zero]
  | smul r f hf => rw [Linear.smul_comp, map_smul, hf, smul_zero]
  | hsingle f =>
    induction g using FreeLinear.hom_induction with
    | zero => rw [Limits.comp_zero, Limits.comp_zero, map_zero]
    | add g g' hg hg' =>
      rw [Preadditive.comp_add, Preadditive.comp_add, map_add, hg, hg', add_zero]
    | smul r g hg => rw [Linear.comp_smul, Linear.comp_smul, map_smul, hg, smul_zero]
    | hsingle g => exact h f g

end Placed

variable {k : Type w} [Field k] {M : Type*} [AddCommGroup M] [Module k M] (x v : kˣ) (z δ : k)
  {u w : List Bool}

/-- **The universal property of the skein category.**  Let `φ` be a function of framed tangles from
`u` to `w` that satisfies the crossing relation, the relation for a full turn of a ribbon and the
relation for a circle, with any tangles below and above and beside any strands.  Then exactly one
linear map on the morphisms of the skein category has the values of `φ` at the classes of
tangles. -/
theorem existsUnique_linearMap_skein (φ : (FT.of u ⟶ FT.of w) → M)
    (hc : ∀ (p : List Bool) (f : FT.of u ⟶ FT.of p ⊗ (FT.of [false] ⊗ FT.of [false]))
      (g : FT.of p ⊗ (FT.of [false] ⊗ FT.of [false]) ⟶ FT.of w),
      (↑x⁻¹ : k) • φ (f ≫ FT.of p ◁ (β_ (FT.of [false]) (FT.of [false])).hom ≫ g) -
        (x : k) • φ (f ≫ FT.of p ◁ (β_ (FT.of [false]) (FT.of [false])).inv ≫ g) =
          z • φ (f ≫ g))
    (hk : ∀ (p : List Bool) (f : FT.of u ⟶ FT.of p ⊗ FT.of [false])
      (g : FT.of p ⊗ FT.of [false] ⟶ FT.of w),
      φ (f ≫ FT.of p ◁ FT.twist.hom.app (FT.of [false]) ≫ g) =
        ((x : k) * (↑v⁻¹ : k)) • φ (f ≫ g))
    (ho : ∀ (p : List Bool) (f : FT.of u ⟶ FT.of p ⊗ FT.of []) (g : FT.of p ⊗ FT.of [] ⟶ FT.of w),
      φ (f ≫ FT.of p ◁ Homfly.circle ≫ g) = δ • φ (f ≫ g)) :
    ∃! L : (SkeinCategory.obj x v z δ u ⟶ SkeinCategory.obj x v z δ w) →ₗ[k] M,
      ∀ T : FT.of u ⟶ FT.of w, L (SkeinCategory.mk x v z δ T) = φ T := by
  let Φ : (wordObj k u ⟶ wordObj k w) →ₗ[k] M := Finsupp.linearCombination k φ
  have hΦ (T : FT.of u ⟶ FT.of w) : Φ (FreeLinear.single T) = φ T :=
    (Finsupp.linearCombination_single k 1 T).trans (one_smul k _)
  have hone {X A : FreeLinear k FT} (f : FT.of u ⟶ A.obj ⊗ X.obj) (g : A.obj ⊗ X.obj ⟶ FT.of w) :
      placedMap Φ (FreeLinear.single f) (FreeLinear.single g) (𝟙 X) = φ (f ≫ g) := by
    rw [← FreeLinear.single_id, placedMap_single, MonoidalCategory.whiskerLeft_id]
    exact (hΦ _).trans (congrArg φ (congrArg (f ≫ ·) (Category.id_comp g)))
  -- the relators placed beside strands are in the kernel
  have hker : (skeinTensorIdeal k x v z δ).hom (wordObj k u) (wordObj k w) ≤ LinearMap.ker Φ := by
    refine (generate_hom_le_span _ _ _ _).trans (Submodule.span_le.2 ?_)
    rintro _ ⟨hs, f, g⟩
    refine placedMap_eq_zero Φ (fun f g => ?_) f g
    cases hs with
    | crossing =>
      rw [map_sub, map_sub, map_smul, map_smul, map_smul, placedMap_single, placedMap_single, hone,
        hΦ, hΦ]
      exact sub_eq_zero.2 (hc _ f g)
    | kink =>
      rw [map_sub, map_smul, placedMap_single]
      exact sub_eq_zero.2 ((hΦ _).trans ((hk _ f g).trans (congrArg (_ • ·) (hone f g).symm)))
    | circle =>
      rw [map_sub, map_smul, placedMap_single, hone, hΦ]
      exact sub_eq_zero.2 (ho _ f g)
  -- the class map is the quotient by the relators
  let π : (wordObj k u ⟶ wordObj k w) →ₗ[k]
      (SkeinCategory.obj x v z δ u ⟶ SkeinCategory.obj x v z δ w) :=
    (skeinTensorIdeal k x v z δ).quotientFunctor.mapLinearMap k
  have hπ : Function.Surjective π := (skeinTensorIdeal k x v z δ).quotientFunctor_map_surjective _ _
  obtain ⟨σ, hσ⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hπ)
  have hfac (f : wordObj k u ⟶ wordObj k w) : Φ (σ (π f)) = Φ f := by
    have h : σ (π f) - f ∈ (skeinTensorIdeal k x v z δ).hom (wordObj k u) (wordObj k w) :=
      ((skeinTensorIdeal k x v z δ).quotientFunctor_map_eq_zero_iff _).1
        ((map_sub π _ _).trans (sub_eq_zero.2 (LinearMap.congr_fun hσ (π f))))
    exact sub_eq_zero.1 ((map_sub Φ _ _).symm.trans (hker h))
  refine ⟨Φ ∘ₗ σ, fun T => (hfac _).trans (hΦ T), fun L hL => LinearMap.ext fun f => ?_⟩
  obtain ⟨f, rfl⟩ := hπ f
  refine Eq.trans ?_ (hfac f).symm
  induction f using FreeLinear.hom_induction with
  | zero => simp only [map_zero]
  | add f g hf hg => simp only [map_add, hf, hg]
  | smul r f hf => simp only [map_smul, hf]
  | hsingle T => exact (hL T).trans (hΦ T).symm

end MixedLemmas

end
