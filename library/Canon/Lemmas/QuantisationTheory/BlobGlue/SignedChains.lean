/-
Injectivity of maps of complexes of signed tuples.
-/
import Canon.Lemmas.ChainFactorization.Blob.SignedComplexMap

/-!
# When a map of signed tuples loses no chain

If only tuples of distinct entries carry labels, the coefficient of a chain at an ordered tuple
is well defined.  A map of entries with a left inverse on the labelled tuples, together with a
map of labels that is injective on labels, is then injective on chains; and a tuple that is the
image of no tuple gives a chain outside the image.

## Main results

* `QuantisationTheory.BlobGlue.chainsMap_injective`: the map on chains is injective.
* `QuantisationTheory.BlobGlue.gen_notMem_span_range`: chains on tuples not hit lie outside the
  span of the images.
-/

open Function DirectSum BlobComplex BlobComplex.SignedComplex

universe u u' v w

noncomputable section

namespace QuantisationTheory.BlobGlue

open Classical

variable {k : Type w} [CommRing k] {β : Type u} {L : Type v} [AddCommGroup L] [Module k L]
  {V : ∀ m, (Fin m → β) → Submodule k L}
  (hp : ∀ {m} (B : Fin m → β) (σ : Equiv.Perm (Fin m)), V m (B ∘ σ) = V m B)

local instance (m : ℕ) : AddCommGroup (Diagrams V m) :=
  @DirectSum.instAddCommGroup (Fin m → β) (fun B => ↥(V m B)) fun B => (V m B).addCommGroup

/-- The sign with which a reordering of `C` contributes to the coefficient at `B`. -/
def orderWeight {m : ℕ} (B C : Fin m → β) : k :=
  ∑ σ : Equiv.Perm (Fin m), if C ∘ σ = B then ((Equiv.Perm.sign σ : ℤ) : k) else 0

/-- Reordering the tuple multiplies its weight by the sign. -/
theorem orderWeight_comp_perm {m : ℕ} (B C : Fin m → β) (τ : Equiv.Perm (Fin m)) :
    orderWeight (k := k) B (C ∘ τ) = ((Equiv.Perm.sign τ : ℤ) : k) * orderWeight B C := by
  rw [orderWeight, orderWeight, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => ?_
  have h : C ∘ ⇑(τ * σ) = (C ∘ ⇑τ) ∘ ⇑σ := rfl
  rw [Equiv.coe_mulLeft, h]
  split_ifs
  · rw [← Int.cast_mul, map_mul, Units.val_mul, ← mul_assoc, ← Units.val_mul,
      Int.units_mul_self, Units.val_one, one_mul]
  · rw [mul_zero]

include hp in
/-- The coefficient of a chain at the ordered tuple `B`. -/
def coefficient {m : ℕ} (B : Fin m → β) : Chains V hp m →ₗ[k] L :=
  (orderRelations V hp m).liftQ
    (DirectSum.toModule k _ _ fun C => orderWeight (k := k) B C • (V m C).subtype)
    (Submodule.span_le.2 (by
      rintro _ ⟨⟨C, τ, x⟩, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_zsmul, DirectSum.toModule_lof,
        DirectSum.toModule_lof, LinearMap.smul_apply, LinearMap.smul_apply,
        orderWeight_comp_perm, ← Int.cast_smul_eq_zsmul k, smul_smul, sub_eq_zero]
      rfl))

/-- The coefficient of a generator. -/
theorem coefficient_gen {m : ℕ} (B C : Fin m → β) {x : L} (hx : x ∈ V m C) :
    coefficient hp B (gen V hp C x) = orderWeight (k := k) B C • x := by
  rw [gen_eq V hp C ⟨x, hx⟩]
  exact DirectSum.toModule_lof (M := fun C => ↥(V m C))
    (φ := fun C => orderWeight (k := k) B C • (V m C).subtype) k C ⟨x, hx⟩

/-- A tuple of distinct entries has weight one at itself. -/
theorem orderWeight_self {m : ℕ} {B : Fin m → β} (hB : Injective B) :
    orderWeight (k := k) B B = 1 := by
  rw [orderWeight, Fintype.sum_eq_single (1 : Equiv.Perm (Fin m))]
  · simp
  · exact fun σ hσ => if_neg fun h => hσ (Equiv.ext fun i => hB (congrFun h i))

/-- Tuples with different sets of entries have weight zero at each other. -/
theorem orderWeight_eq_zero {m : ℕ} {B C : Fin m → β} {i : Fin m} (hi : B i ∉ Set.range C) :
    orderWeight (k := k) B C = 0 :=
  Finset.sum_eq_zero fun σ _ => if_neg fun h => hi ⟨σ i, congrFun h i⟩

include hp in
/-- If only tuples of distinct entries carry labels, a chain all whose coefficients vanish is
zero. -/
theorem eq_zero_of_coefficient {m : ℕ} (hinj : ∀ B, V m B ≠ ⊥ → Injective B)
    {z : Chains V hp m} (hz : ∀ B, coefficient hp B z = 0) : z = 0 := by
  let s : Setoid (Fin m → β) :=
    { r := fun B C => ∃ σ : Equiv.Perm (Fin m), B ∘ σ = C
      iseqv := ⟨fun B => ⟨1, rfl⟩,
        fun {B C} ⟨σ, h⟩ => ⟨σ⁻¹, funext fun i => by simp [← h]⟩,
        fun {A B C} ⟨σ, h⟩ ⟨τ, h'⟩ => ⟨σ * τ, by rw [← h', ← h]; rfl⟩⟩ }
  let rep : (Fin m → β) → Fin m → β := fun B => (Quotient.mk s B).out
  have hrep : ∀ B, ∃ σ : Equiv.Perm (Fin m), B ∘ σ = rep B := fun B =>
    Quotient.exact (Quotient.out_eq (Quotient.mk s B)).symm
  choose σ hσ using hrep
  have hV : ∀ B, V m B ≤ V m (rep B) := fun B => by rw [← hσ B, hp]
  let N : Diagrams V m →ₗ[k] Diagrams V m := DirectSum.toModule k _ _ fun B =>
    ((Equiv.Perm.sign (σ B) : ℤ) : k) •
      (DirectSum.lof k _ (fun B => ↥(V m B)) (rep B) ∘ₗ Submodule.inclusion (hV B))
  have hN : ∀ d, (Submodule.Quotient.mk (N d) : Chains V hp m) = Submodule.Quotient.mk d := by
    intro d
    refine LinearMap.congr_fun (f := (orderRelations V hp m).mkQ ∘ₗ N)
      (g := (orderRelations V hp m).mkQ) (DirectSum.linearMap_ext k fun B => LinearMap.ext fun x =>
        ?_) d
    simp only [LinearMap.comp_apply, N, DirectSum.toModule_lof, LinearMap.smul_apply, map_smul]
    show _ • Submodule.Quotient.mk (single V (rep B) ⟨x.1, hV B x.2⟩) =
      (Submodule.Quotient.mk (single V B x) : Chains V hp m)
    rw [← gen_eq V hp, ← gen_eq V hp]
    show _ • gen V hp (rep B) x.1 = _
    rw [← hσ B, gen_comp_perm, ← Int.cast_smul_eq_zsmul k, smul_smul, ← Int.cast_mul,
      ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one, one_smul]
  obtain ⟨d, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  have hsupp : ∀ B, rep B ≠ B → N d B = 0 := by
    intro B hB
    refine LinearMap.congr_fun (f := DirectSum.component k _ (fun B => ↥(V m B)) B ∘ₗ N)
      (g := 0) (DirectSum.linearMap_ext k fun C => LinearMap.ext fun x => ?_) d
    simp only [LinearMap.comp_apply, N, DirectSum.toModule_lof, LinearMap.smul_apply, map_smul,
      LinearMap.zero_apply]
    rw [DirectSum.component.of, dif_neg fun h => hB ?_, smul_zero]
    rw [← h]
    exact congrArg Quotient.out (Quotient.out_eq (Quotient.mk s C))
  suffices h : N d = 0 by
    rw [← hN, h]
    rfl
  refine DirectSum.ext_component k fun B => ?_
  rw [map_zero]
  by_cases hB : rep B = B
  · by_cases hbot : V m B = ⊥
    · exact Subtype.ext ((Submodule.mem_bot k).1 (hbot ▸ (N d B).2))
    refine Subtype.ext ?_
    have h1 : coefficient hp B (Submodule.Quotient.mk (N d)) = (N d B).1 := by
      conv_lhs => rw [← DirectSum.sum_support_of (N d)]
      rw [← Submodule.mkQ_apply, map_sum, map_sum, Finset.sum_eq_single B]
      · show coefficient hp B (Submodule.Quotient.mk (single V B (N d B))) = _
        rw [← gen_eq V hp, coefficient_gen hp B B (N d B).2, orderWeight_self (hinj B hbot),
          one_smul]
      · intro C hC hCB
        show coefficient hp B (Submodule.Quotient.mk (single V C (N d C))) = 0
        rw [← gen_eq V hp, coefficient_gen hp B C (N d C).2]
        refine (smul_eq_zero_of_left (Finset.sum_eq_zero fun τ _ => if_neg fun h => ?_) _)
        have hC' : rep C = C := by_contra fun h' => (DFinsupp.mem_support_iff.1 hC) (hsupp C h')
        refine hCB (hC'.symm.trans ((congrArg Quotient.out ?_).trans hB))
        exact Quotient.sound ⟨τ, h⟩
      · intro h
        simp [DFinsupp.notMem_support_iff.1 h]
    exact h1.symm.trans (hN d ▸ hz B)
  · exact hsupp B hB

variable {β' : Type u'} {L' : Type v} [AddCommGroup L'] [Module k L']
  {V' : ∀ m, (Fin m → β') → Submodule k L'}
  (hp' : ∀ {m} (B : Fin m → β') (σ : Equiv.Perm (Fin m)), V' m (B ∘ σ) = V' m B)
  (φ : β → β') (f : L →ₗ[k] L') (hf : ∀ m B, ∀ x ∈ V m B, f x ∈ V' m (φ ∘ B))

/-- A map of entries that separates the labelled tuples and a map of labels with a left inverse
on labels give an injective map of chains. -/
theorem chainsMap_injective {m : ℕ} (hinj : ∀ B, V m B ≠ ⊥ → Injective B) (r : L' →ₗ[k] L)
    (hr : ∀ B, ∀ x ∈ V m B, r (f x) = x)
    (hφ : ∀ B C : Fin m → β, V m B ≠ ⊥ → V m C ≠ ⊥ → φ ∘ B = φ ∘ C → B = C) :
    Injective (chainsMap hp hp' φ f hf m) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  refine eq_zero_of_coefficient hp hinj fun B => ?_
  by_cases hB : V m B = ⊥
  · refine LinearMap.congr_fun (f := coefficient hp B) (g := 0) (Submodule.linearMap_qext _
      (DirectSum.linearMap_ext k fun C => LinearMap.ext fun x => ?_)) z
    show coefficient hp B (Submodule.Quotient.mk (single V C x)) = 0
    rw [← gen_eq V hp, coefficient_gen hp B C x.2, orderWeight, Finset.sum_smul]
    refine Finset.sum_eq_zero fun σ _ => ?_
    split_ifs with h
    · have hx : x.1 ∈ V m B := h ▸ (hp C σ).symm ▸ x.2
      have hx0 : x.1 = 0 := (Submodule.mem_bot k).1 (by rw [← hB]; exact hx)
      rw [hx0, smul_zero]
    · exact zero_smul k _
  have key : r ∘ₗ coefficient hp' (φ ∘ B) ∘ₗ chainsMap hp hp' φ f hf m = coefficient hp B := by
    refine Submodule.linearMap_qext _ (DirectSum.linearMap_ext k fun C => LinearMap.ext fun x =>
      ?_)
    show r (coefficient hp' (φ ∘ B) (chainsMap hp hp' φ f hf m
        (Submodule.Quotient.mk (single V C x)))) =
      coefficient hp B (Submodule.Quotient.mk (single V C x))
    rw [← gen_eq V hp, chainsMap_gen hp hp' φ f hf C x.2,
      coefficient_gen hp' _ _ (hf m C x.1 x.2), map_smul, hr C x.1 x.2,
      coefficient_gen hp B C x.2]
    by_cases hx : V m C = ⊥
    · have hx0 : x.1 = 0 := (Submodule.mem_bot k).1 (by rw [← hx]; exact x.2)
      rw [hx0, smul_zero, smul_zero]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => if_congr ⟨fun h => ?_, fun h => h ▸ rfl⟩ rfl rfl
    exact hφ _ _ (by rwa [hp]) hB h
  rw [← key, LinearMap.comp_apply, LinearMap.comp_apply, hz, map_zero, map_zero]

/-- A labelled tuple of distinct entries, one of which is no image, gives a chain outside the
span of the images of all maps with the given map of entries. -/
theorem gen_notMem_span_range {ι : Type*} {W : ι → ∀ m, (Fin m → β) → Submodule k L}
    (hW : ∀ a {m} (B : Fin m → β) (σ : Equiv.Perm (Fin m)), W a m (B ∘ σ) = W a m B)
    (f : ι → L →ₗ[k] L') (hf : ∀ a m B, ∀ x ∈ W a m B, f a x ∈ V' m (φ ∘ B)) {m : ℕ}
    {B : Fin m → β'} (hB : Injective B) {i : Fin m} (hi : B i ∉ Set.range φ) {x : L'}
    (hx : x ∈ V' m B) (h0 : x ≠ 0) :
    gen V' hp' B x ∉ ⨆ a, LinearMap.range (chainsMap (hW a) hp' φ (f a) (hf a) m) := by
  intro hmem
  suffices h : (⨆ a, LinearMap.range (chainsMap (hW a) hp' φ (f a) (hf a) m)) ≤
      LinearMap.ker (coefficient hp' B) by
    have := h hmem
    rw [LinearMap.mem_ker, coefficient_gen hp' B B hx, orderWeight_self hB, one_smul] at this
    exact h0 this
  refine iSup_le fun a => ?_
  rw [LinearMap.range_le_ker_iff]
  refine Submodule.linearMap_qext _ (DirectSum.linearMap_ext k fun C => LinearMap.ext fun y => ?_)
  show coefficient hp' B (chainsMap (hW a) hp' φ (f a) (hf a) m
    (Submodule.Quotient.mk (single (W a) C y))) = 0
  rw [← gen_eq (W a) (hW a), chainsMap_gen (hW a) hp' φ (f a) (hf a) C y.2,
    coefficient_gen hp' _ _ (hf a m C y.1 y.2),
    orderWeight_eq_zero (C := φ ∘ C) (i := i) fun ⟨j, hj⟩ => hi ⟨C j, hj⟩, zero_smul]

end QuantisationTheory.BlobGlue

end
