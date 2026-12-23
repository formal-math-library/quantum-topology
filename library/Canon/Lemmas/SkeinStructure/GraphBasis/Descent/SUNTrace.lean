/-
Traces in the purified completion and their behaviour under a change of the field.
-/
import Canon.Lemmas.SkeinStructure.GraphBasis.Descent.SUNExtension

/-!
# The trace pairing of the purified completion and linear relations over the smaller field

The endomorphisms of the unit of the purified completion are scalars and the trace
pairing has no kernel, over every field.  A morphism over the smaller field whose image is a
combination over the larger field of images is therefore a combination of those morphisms over the
smaller field.

## Main results

* `SkeinStructure.GraphBasis.eq_zero_of_forall_ribbonTrace_comp_eq_zero`: no kernel.
* `SkeinStructure.GraphBasis.mem_span_of_sunExtension_map_mem_span`: linear relations descend.
-/

open CategoryTheory MonoidalCategory Homfly Functor.LaxMonoidal Functor.OplaxMonoidal Idempotents

universe w w'

noncomputable section

namespace SkeinStructure.GraphBasis

variable {k : Type w} [Field k] {N : ℕ} (x s : kˣ)

/-- The trace of a combination whose terms have scalar traces. -/
theorem ribbonTrace_sum_smul_comp {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
    [RightRigidCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
    [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C) {A B : C} {ι : Type*} (T : Finset ι) (a : ι → k)
    (v : ι → (A ⟶ B)) (g : B ⟶ A) (d : ι → k)
    (hd : ∀ i, TensorCat.ribbonTrace θ (v i ≫ g) = d i • 𝟙 (𝟙_ C)) :
    TensorCat.ribbonTrace θ ((∑ i ∈ T, a i • v i) ≫ g) = (∑ i ∈ T, a i * d i) • 𝟙 (𝟙_ C) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, Limits.zero_comp, zero_smul, TensorCat.ribbonTrace_zero]
  | insert i T hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Preadditive.add_comp,
      TensorCat.ribbonTrace_add, ih, Linear.smul_comp, TensorCat.ribbonTrace_smul, hd i,
      smul_smul, add_smul]

/-- The twist of the completion of the skein category with coupons. -/
abbrev completedTwist :
    𝟭 (completedCouponSkein k N x s) ≅ 𝟭 (completedCouponSkein k N x s) :=
  TensorCat.karoubiTwist (CouponSkeinCategory.twist x s)

/-- The class of a morphism of the completion in the purified completion preserves the twists. -/
theorem preservesTwist_quotientFunctor :
    TensorCat.PreservesTwist (sunNegligibleIdeal k N x s).quotientFunctor (completedTwist x s)
      (SUNSkeinCategory.purifiedTwist x s) := fun _ => rfl

/-- **The trace pairing of the purified completion has no kernel.** -/
theorem eq_zero_of_forall_ribbonTrace_comp_eq_zero {A B : purifiedCouponSkein k N x s} (f : A ⟶ B)
    (hf : ∀ g : B ⟶ A, TensorCat.ribbonTrace (SUNSkeinCategory.purifiedTwist x s) (f ≫ g) = 0) :
    f = 0 := by
  obtain ⟨P⟩ := A
  obtain ⟨Q⟩ := B
  obtain ⟨f, rfl⟩ := (sunNegligibleIdeal k N x s).quotientFunctor_map_surjective P Q f
  refine ((sunNegligibleIdeal k N x s).quotientFunctor_map_eq_zero_iff f).2
    ((SUNSkeinCategory.mem_sunNegligibleIdeal_iff x s f).2 fun g => ?_)
  have h := hf ((sunNegligibleIdeal k N x s).quotientFunctor.map g)
  erw [← Functor.map_comp, TensorCat.ribbonTrace_map (sunNegligibleIdeal k N x s).quotientFunctor
    (preservesTwist_quotientFunctor x s), Category.id_comp, Category.comp_id] at h
  have hR : TensorCat.IsRibbon (completedTwist (N := N) x s) :=
    Idempotents.Karoubi.isRibbon_natIsoId (CouponSkeinCategory.isRibbon_twist x s)
  have h1 := (SUNSkeinCategory.mem_sunNegligibleIdeal_iff x s _).1
    (((sunNegligibleIdeal k N x s).quotientFunctor_map_eq_zero_iff _).1 h) (𝟙 _)
  rw [Category.comp_id] at h1
  exact (QuiverSeries.ribbonTrace_unit hR _).symm.trans h1

/-- The endomorphisms of the unit of the purified completion are scalars. -/
theorem exists_smul_id_sunUnit (hN : 0 < N)
    (a : 𝟙_ (purifiedCouponSkein k N x s) ⟶ 𝟙_ (purifiedCouponSkein k N x s)) :
    ∃ c : k, a = c • 𝟙 _ := by
  obtain ⟨f, rfl⟩ := (sunNegligibleIdeal k N x s).quotientFunctor_map_surjective
    (𝟙_ (completedCouponSkein k N x s)) (𝟙_ (completedCouponSkein k N x s)) a
  obtain ⟨c, hc⟩ := CouponSkeinCategory.exists_smul_id_unit x s hN f.f
  refine ⟨c, ?_⟩
  rw [show f = c • 𝟙 (𝟙_ (completedCouponSkein k N x s)) from Karoubi.hom_ext _ _ hc,
    Functor.map_smul]
  rfl

/-- The unit of the purified completion is not zero when the empty word is not. -/
theorem id_sunUnit_ne_zero (hne : 𝟙 (𝟙_ (CouponSkeinCategory k N x s)) ≠ 0) :
    𝟙 (𝟙_ (purifiedCouponSkein k N x s)) ≠ 0 := by
  intro h
  have hR : TensorCat.IsRibbon (completedTwist (N := N) x s) :=
    Idempotents.Karoubi.isRibbon_natIsoId (CouponSkeinCategory.isRibbon_twist x s)
  have h1 := (SUNSkeinCategory.mem_sunNegligibleIdeal_iff x s
    (𝟙 (𝟙_ (completedCouponSkein k N x s)))).1
      (((sunNegligibleIdeal k N x s).quotientFunctor_map_eq_zero_iff _).1 h) (𝟙 _)
  rw [Category.comp_id] at h1
  exact hne (congrArg Karoubi.Hom.f ((QuiverSeries.ribbonTrace_unit hR _).symm.trans h1))

variable {K₂ : Type w'} [Field K₂] (φ : k →+* K₂)

/-- The change of the field on scalar endomorphisms of the unit. -/
theorem map_smul_id_eq (c : k) :
    ε (sunExtension (N := N) φ x s) ≫
        (sunExtension φ x s).map (c • 𝟙 (𝟙_ (purifiedCouponSkein k N x s))) ≫
          η (sunExtension (N := N) φ x s) =
      φ c • 𝟙 _ := by
  rw [sunExtension_map_smul, CategoryTheory.Functor.map_id, Linear.smul_comp, Category.id_comp,
    Linear.comp_smul, Functor.Monoidal.ε_η]

/-- The trace of an image whose trace is a known scalar. -/
theorem ribbonTrace_sunExtension_map {A : purifiedCouponSkein k N x s} (u : A ⟶ A) {c : k}
    (hc : TensorCat.ribbonTrace (SUNSkeinCategory.purifiedTwist x s) u = c • 𝟙 _) :
    TensorCat.ribbonTrace
        (SUNSkeinCategory.purifiedTwist (Units.map (φ : k →* K₂) x) (Units.map (φ : k →* K₂) s))
        ((sunExtension φ x s).map u) = φ c • 𝟙 _ := by
  rw [TensorCat.ribbonTrace_map (sunExtension φ x s) (preservesTwist_sunExtension φ x s), hc,
    map_smul_id_eq]

/-- **Linear relations descend.**  If the image of a morphism is a combination over the larger
field of images of members of `S`, then it is a combination of members of `S`. -/
theorem mem_span_of_sunExtension_map_mem_span (hN : 0 < N)
    (hne : 𝟙 (𝟙_ (CouponSkeinCategory k N x s)) ≠ 0) {A B : purifiedCouponSkein k N x s}
    (f : A ⟶ B) (S : Set (A ⟶ B))
    (hf : (sunExtension φ x s).map f ∈
      Submodule.span K₂ ((fun g : A ⟶ B => (sunExtension φ x s).map g) '' S)) :
    f ∈ Submodule.span k S := by
  let _ := φ.toAlgebra
  obtain ⟨ρ, hρ⟩ := TensorCat.ScalarExt.exists_linearMap_one_eq_one k K₂
  obtain ⟨l, hl, hlf⟩ := (Finsupp.mem_span_image_iff_linearCombination K₂).1 hf
  let θ := SUNSkeinCategory.purifiedTwist (k := k) (N := N) x s
  have hne' : 𝟙 (𝟙_ (ExtendedSkein (N := N) φ x s)) ≠ 0 :=
    id_sunUnit_ne_zero _ _ (id_tensorUnit_ne_zero_of_hom (K₂ := K₂) x s hne)
  refine (Submodule.mem_span_set).2 ⟨l.mapRange ρ (map_zero ρ),
    fun g hg => hl (Finsupp.support_mapRange hg), ?_⟩
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_ribbonTrace_comp_eq_zero x s _ fun g => ?_
  choose c hc using fun h : A ⟶ B =>
    exists_smul_id_sunUnit x s hN (TensorCat.ribbonTrace θ (h ≫ g))
  have hG : ∀ h : A ⟶ B, TensorCat.ribbonTrace
      (SUNSkeinCategory.purifiedTwist (Units.map (φ : k →* K₂) x) (Units.map (φ : k →* K₂) s))
      ((sunExtension φ x s).map h ≫ (sunExtension φ x s).map g) = φ (c h) • 𝟙 _ := fun h => by
    rw [← Functor.map_comp]
    exact ribbonTrace_sunExtension_map x s φ _ (hc h)
  -- the trace against `g` of the combination, on both sides
  have hsum : ∑ h ∈ l.support, (l h * φ (c h)) = φ (c f) := by
    refine smul_left_injective K₂ hne' ?_
    dsimp only
    rw [← hG f, ← hlf, Finsupp.linearCombination_apply, Finsupp.sum]
    exact (ribbonTrace_sum_smul_comp _ l.support (fun h => l h)
      (fun h => (sunExtension φ x s).map h) _ (fun h => φ (c h)) hG).symm
  have hρsum : ∑ h ∈ l.support, ρ (l h) * c h = c f := by
    have := congrArg ρ hsum
    rw [map_sum] at this
    have hmul : ∀ (a : K₂) (b : k), ρ (a * φ b) = ρ a * b := fun a b => by
      rw [mul_comm a, mul_comm (ρ a)]
      exact (map_smul ρ b a)
    simp only [hmul] at this
    refine this.trans ?_
    have h1 := hmul 1 (c f)
    rwa [one_mul, hρ, one_mul] at h1
  rw [Finsupp.sum_mapRange_index (h := fun mi r => r • mi) (fun _ => zero_smul k _), Finsupp.sum,
    Preadditive.sub_comp]
  refine (eq_sub_of_add_eq ((TensorCat.ribbonTrace_add θ _ _).symm.trans
    (by rw [sub_add_cancel]))).trans (sub_eq_zero.2 ?_)
  rw [hc f, ← hρsum]
  exact ribbonTrace_sum_smul_comp θ l.support (fun h => ρ (l h)) id g c hc

end SkeinStructure.GraphBasis

end
