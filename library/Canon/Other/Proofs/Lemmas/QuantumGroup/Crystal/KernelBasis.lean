import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.GlobalBasis
import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.GlobalExistence

/-!
# The kernel of `f → V(λ)` in the global basis

The left multiples of `θ_i^m` are spanned by the global elements with `ε_i ≥ m`. So the reversed
global elements with some `ε_i > λ_i` span the kernel of `P ↦ P v_λ`, the others map to a basis of
`V(λ)`, and a global element with `ε_i > λ_i` is an integral combination of the left multiples of
`θ_i^(a)`, `a > λ_i`.

## Main statements

* `Canon.NegativeHalf.CrystalLabelling.leftMultiples_eq_span_globalVec`
* `Canon.NegativeHalf.CrystalLabelling.projHighestWeight_rev_eq_zero_iff`
* `Canon.NegativeHalf.CrystalLabelling.mem_span_integral_leftMultiples`
-/

noncomputable section

open Finsupp (single)

namespace Canon

open CrystalLattice QuantumGroup

variable {I : Type*} {D : CartanDatum I}

namespace NegativeHalf

/-- The string components show that an integral left multiple of `θ_i^m` is a sum of products
`θ_i^(a) u` with `a ≥ m` and `u` integral. -/
lemma mem_closure_dividedPower_mul {i : I} {m : ℕ} {x : NegativeHalf D} (hx : x ∈ integralForm D)
    (hm : x ∈ leftMultiples i m) :
    x ∈ AddSubmonoid.closure
      {y | ∃ a, m ≤ a ∧ ∃ u ∈ integralForm D, y = dividedPower i a * u} := by
  obtain ⟨N, -, hsum⟩ := exists_sum_kerComponent (i := i) x
  rw [← hsum]
  refine AddSubmonoid.sum_mem _ fun a _ => ?_
  rcases lt_or_ge a m with h | h
  · obtain ⟨z, rfl⟩ := hm
    rw [LinearMap.mulLeft_apply, kerComponent_theta_pow_mul h, mul_zero]
    exact zero_mem _
  · exact AddSubmonoid.subset_closure ⟨a, h, _, kerComponent_mem_integralForm hx a, rfl⟩

namespace CrystalLabelling

variable {ι : Type*} (C : CrystalLabelling D ι) (H : ∀ n, C.IsCompatible n)

include H

/-- The string parts exist at every height. -/
lemma exists_isStringPart_of_pos (i : I) (η : I →₀ ℕ) {m : ℕ} (hm : 1 ≤ m) :
    ∃ G, C.IsStringPart i η m G := by
  suffices key : ∀ k m, η i + 1 ≤ m + k → 1 ≤ m → ∃ G, C.IsStringPart i η m G from
    key (η i + 1) m (by omega) hm
  intro k
  induction k with
  | zero =>
    intro m hk _
    refine ⟨0, fun b hb h => ?_, fun b hb h => ?_, fun x _ hx ⟨z, hz⟩ => ?_,
      fun b c y hb h => ?_, fun n hn b hb h => ?_⟩
    iterate 2 exact absurd (hb ▸ C.eps_le_deg i b) (by omega)
    · suffices x = 0 from this ▸ zero_mem _
      obtain ⟨N, -, hsum⟩ := exists_sum_kerComponent (i := i) x
      rw [← hsum, Finset.sum_eq_zero]
      intro a _
      rcases lt_or_ge a m with ha | ha
      · rw [← hz, LinearMap.mulLeft_apply, kerComponent_theta_pow_mul ha, mul_zero]
      · rw [(kerComponent_mem_weightSpace hx a).2 (by omega), mul_zero]
    iterate 2 exact absurd (hb ▸ C.eps_le_deg i b) (by omega)
  | succ k hk =>
    intro m hm h1
    by_cases hle : η i + 1 ≤ m
    · exact hk m (by omega) h1
    obtain ⟨G, hG⟩ := hk (m + 1) (by omega) (by omega)
    exact C.exists_isStringPart_step
      (add_tsub_cancel_of_le (Finsupp.single_le_iff.2 (show m ≤ η i by omega)))
      (C.exists_isGlobalPart H _).choose_spec hG

/-- An integral homogeneous left multiple of `θ_i^m` is a combination of the global elements with
`ε_i ≥ m`. -/
lemma mem_span_globalVec_of_leftMultiples {i : I} {η : I →₀ ℕ} {m : ℕ} (hm : 1 ≤ m)
    {x : NegativeHalf D} (hx : x ∈ integralForm D) (hη : x ∈ weightSpace η)
    (hxm : x ∈ leftMultiples i m) :
    x ∈ Submodule.span integralLaurent (C.globalVec H '' {b | m ≤ C.eps i b}) := by
  obtain ⟨G, hG⟩ := C.exists_isStringPart_of_pos H i η hm
  refine Submodule.span_mono ?_ (hG.mem_span x hx hη hxm)
  rintro _ ⟨b, hb, rfl⟩
  exact ⟨b, hb.2, (C.globalVec_eq H (hG.isGlobal b hb.1 hb.2)).symm⟩

/-- A global element is a left multiple of `θ_i^(ε_i)`. -/
lemma globalVec_mem_leftMultiples_eps (i : I) (b : ι) :
    C.globalVec H b ∈ leftMultiples i (C.eps i b) := by
  obtain ⟨c, hc, hcb⟩ := C.exists_iterate i b
  have h := C.globalVec_sub_mem_leftMultiples H hc hcb
  have h' : dividedPower i (C.eps i b) * C.globalVec H c ∈ leftMultiples i (C.eps i b) :=
    dividedPower_mul_mem_range i (C.eps i b) (j := 0) ⟨C.globalVec H c, by simp⟩
  simpa using add_mem (range_mulLeft_theta_pow_anti i (Nat.le_succ _) h) h'

/-- The left multiples of `θ_i^m` are spanned by the global elements with `ε_i ≥ m`. -/
theorem leftMultiples_eq_span_globalVec (i : I) {m : ℕ} (hm : 1 ≤ m) :
    leftMultiples i m =
      Submodule.span (RatFunc ℚ) (C.globalVec H '' {b | m ≤ C.eps i b}) := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rintro _ ⟨z, rfl⟩
    have hz : z ∈ Submodule.span (RatFunc ℚ) (Set.range (C.globalVec H)) := by
      have hspan := Submodule.span_le (R := RatFunc ℚ)
        (p := Submodule.span (RatFunc ℚ) (Set.range (C.globalVec H)))
        (s := (integralForm D : Set (NegativeHalf D)))
      refine hspan.2 (fun x hx => ?_) ((span_integralForm_eq_top (D := D)).ge Submodule.mem_top)
      exact Submodule.span_le_restrictScalars integralLaurent (RatFunc ℚ) _
        (C.mem_span_globalVec H hx)
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨b, rfl⟩ := hx
      have hg := C.isGlobal_globalVec H b
      have he : theta i ^ m * C.globalVec H b =
          qFactorial (qVar ^ D.d i) m • (dividedPower i m * C.globalVec H b) := by
        rw [theta_pow_eq, smul_mul_assoc]
      rw [LinearMap.mulLeft_apply, he]
      refine Submodule.smul_mem _ _ (Submodule.span_le_restrictScalars integralLaurent
        (RatFunc ℚ) _ (C.mem_span_globalVec_of_leftMultiples H (η := single i m + C.deg b) hm
          (mul_mem (dividedPower_mem_integralForm i m) hg.mem_integralForm)
          (mul_mem_weightSpace (dividedPower_mem_weightSpace i m) hg.mem_weightSpace) ?_))
      exact dividedPower_mul_mem_range i m (j := 0) ⟨C.globalVec H b, by simp⟩
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
  · rintro _ ⟨b, hb, rfl⟩
    exact range_mulLeft_theta_pow_anti i hb (C.globalVec_mem_leftMultiples_eps H i b)

omit H in
/-- The labels that occur in the basis of `V(λ)` read in the reversed global elements: those
with `ε_i ≤ λ_i` for every `i`. -/
def lowLabels (n : I → ℕ) : Set ι := {b | ∀ i, C.eps i b ≤ n i}

/-- The kernel of `P ↦ P v_λ`, reversed, is spanned by the global elements of the other labels. -/
theorem projHighestWeight_rev_eq_zero_iff (n : I → ℕ) (x : NegativeHalf D) :
    projHighestWeight D n (rev D x) = 0 ↔
      x ∈ Submodule.span (RatFunc ℚ) (C.globalVec H '' (C.lowLabels n)ᶜ) := by
  have h : (⨆ i, leftMultiples (D := D) i (n i + 1)) =
      Submodule.span (RatFunc ℚ) (C.globalVec H '' (C.lowLabels n)ᶜ) := by
    simp_rw [C.leftMultiples_eq_span_globalVec H _ (Nat.le_add_left 1 _)]
    rw [← Submodule.span_iUnion, ← Set.image_iUnion]
    congr 2
    ext b
    simp [lowLabels]
  rw [← h, projHighestWeight_eq_zero_iff]
  constructor <;> intro hx
  · have h1 := Submodule.mem_map_of_mem (f := rev D) hx
    rw [rev_rev, dominantKernel, Submodule.map_iSup] at h1
    refine (iSup_mono fun i => ?_ : (_ : Submodule (RatFunc ℚ) (NegativeHalf D)) ≤ _) h1
    rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨rev D z, by simp [rev_pow_theta]⟩
  · have h1 := Submodule.mem_map_of_mem (f := rev D) hx
    rw [Submodule.map_iSup] at h1
    refine (iSup_mono fun i => ?_ : (_ : Submodule (RatFunc ℚ) (NegativeHalf D)) ≤ _) h1
    rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨rev D z, by simp [rev_pow_theta]⟩

/-- The reversed global elements of the low labels are independent in `V(λ)`. -/
theorem linearIndependent_proj_rev_globalVec (n : I → ℕ) :
    LinearIndependent (RatFunc ℚ)
      fun b : C.lowLabels n => projHighestWeight D n (rev D (C.globalVec H b)) := by
  refine ((C.isNearlyOrthonormal_globalVec H).linearIndependent.comp
    (Subtype.val : C.lowLabels n → ι) Subtype.val_injective).map
      (f := projHighestWeight D n ∘ₗ rev D) ?_
  rw [Submodule.disjoint_def]
  intro x hx hker
  have hd := (C.isNearlyOrthonormal_globalVec H).linearIndependent.disjoint_span_image
    (disjoint_compl_right : Disjoint (C.lowLabels n) (C.lowLabels n)ᶜ)
  refine Submodule.disjoint_def.1 hd x ?_ ((C.projHighestWeight_rev_eq_zero_iff H n x).1 hker)
  rwa [Set.range_comp, Subtype.range_coe] at hx

/-- The reversed global element of a label that is not low vanishes in `V(λ)`. -/
lemma projHighestWeight_rev_globalVec {n : I → ℕ} {b : ι} (hb : b ∉ C.lowLabels n) :
    projHighestWeight D n (rev D (C.globalVec H b)) = 0 :=
  (C.projHighestWeight_rev_eq_zero_iff H n _).2 (Submodule.subset_span ⟨b, hb, rfl⟩)

/-- A global element with `ε_i > m` is a sum of products `θ_i^(a) u`, `a > m`, with `u` integral. -/
theorem mem_span_integral_leftMultiples {i : I} {m : ℕ} {b : ι} (hb : m < C.eps i b) :
    C.globalVec H b ∈ AddSubmonoid.closure
      {y | ∃ a, m + 1 ≤ a ∧ ∃ u ∈ integralForm D, y = dividedPower i a * u} :=
  mem_closure_dividedPower_mul (C.isGlobal_globalVec H b).mem_integralForm
    (range_mulLeft_theta_pow_anti i hb (C.globalVec_mem_leftMultiples_eps H i b))

end CrystalLabelling

end NegativeHalf

end Canon

end
