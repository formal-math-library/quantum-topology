/-
A lower bound for the volume of a representation by weighted tetrahedra.
-/
import Canon.Lemmas.RefinedNotions.DeformedVolume.Proofs.WeightedVolumes

/-!
# A lower bound for the volume of a representation

If a map of the universal cover carries most of finitely many weighted tetrahedra to tetrahedra of
almost maximal volume, and the weights make a cycle, its holonomy has almost the volume of the
manifold.

## Main results

* `RefinedNotions.abs_mul_le_abs_mul`
-/

noncomputable section

open Hyperbolic Hyperbolic.CompleteStructure FiniteTypeFoundations
  Hyperbolic.CompleteStructure.IsCuspCoordinates KashaevVolumeConjecture
  KashaevVolumeConjecture.VolumeRigidity
open Canon.IdealTetrahedron (idealForm)
open Canon.UpperHalfSpace3 (lorentzPoint straightVolume)
open Hyperbolic.UpperHalfSpace (toOther)
open scoped MatrixGroups OnePoint

namespace RefinedNotions

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ} {m l : Fin k → S.Γ}
  {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ} {N : Set Hyperbolic.UpperHalfSpace}
  {ξ : Hyperbolic.UpperHalfSpace → OnePoint ℂ}
  {dev : Hyperbolic.UpperHalfSpace → Hyperbolic.UpperHalfSpace} {φ : OnePoint ℂ → OnePoint ℂ}

/-- The volume of a tetrahedron is at most that of the regular ideal one. -/
theorem abs_straightVolume_pointForm_le (v : Fin 4 → Hyperbolic.UpperHalfSpace) :
    |straightVolume fun i => pointForm N ξ dev φ (v i)| ≤ v3 :=
  Manifold3.GromovThurston.abs_straightVolume_le_v3 fun _ => isConeForm_pointForm _

/-- Tetrahedra in one tube have no volume. -/
theorem straightVolume_pointForm_eq_zero {v : Fin 4 → Hyperbolic.UpperHalfSpace}
    (hv : ∀ i, v i ∈ N ∧ ξ (v i) = ξ (v 0)) :
    straightVolume (fun i => pointForm N ξ dev φ (v i)) = 0 := by
  have e : (fun i => pointForm N ξ dev φ (v i)) = fun _ => idealForm (coordVec (φ (ξ (v 0)))) :=
    funext fun i => by rw [pointForm, if_pos (hv i).1, (hv i).2]
  rw [e]
  refine (straightVolume_coordVec fun _ => φ (ξ (v 0))).trans ?_
  rw [PreBloch.tupleSymbol_of_not_injective fun h =>
    absurd (h (a₁ := 0) (a₂ := 1) rfl) (by decide), map_zero, neg_zero]

open Classical in
/-- **A lower bound for the volume of a representation.** -/
theorem abs_mul_le_abs_mul (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    {ι : Type} [Fintype ι] {ε : ι → ℤ} {pair : ι × Fin 4 → ι × Fin 4}
    (hpair : Function.Involutive pair)
    (hsign : ∀ f, ε (pair f).1 * (-1) ^ ((pair f).2 : ℕ) = -(ε f.1 * (-1) ^ (f.2 : ℕ)))
    {x : ι → Fin 4 → OnePoint ℂ} {y : ι → Fin 4 → Fin 4 → Hyperbolic.UpperHalfSpace}
    (hξ : ∀ p ∈ N, IsParabolicFixedPoint S.Γ (ξ p)) {c : ℝ}
    {T : Finset (Fin 4 → Hyperbolic.UpperHalfSpace)}
    {w w' : (Fin 4 → Hyperbolic.UpperHalfSpace) → ℝ} (hw : ∀ v, 0 ≤ w v) (hw' : ∀ v, 0 ≤ w' v)
    (hin : ∀ v ∈ T, (∀ i, v i ∈ N) → ∀ i, ξ (v i) = ξ (v 0))
    (hout : ∀ v ∈ T, (∀ i, v i ∉ N) →
      (w v ≠ 0 → c ≤ straightVolume fun i => lorentzPoint (toOther (dev (v i)))) ∧
      (w' v ≠ 0 → straightVolume (fun i => lorentzPoint (toOther (dev (v i)))) ≤ -c)) :
    letI := infinityAction hΓ
    (∀ f, ∃ γ : S.Γ,
      (∀ j, γ • x f.1 (f.2.succAbove j) = x (pair f).1 ((pair f).2.succAbove j)) ∧
      ∀ i j, i < j → γ • y f.1 (f.2.succAbove i) (f.2.succAbove j) =
        y (pair f).1 ((pair f).2.succAbove i) ((pair f).2.succAbove j)) →
    (∀ γ : S.Γ, ∀ p ∈ N, γ • p ∈ N ∧ ξ (γ • p) = γ • ξ p) →
    (∀ γ : S.Γ, ∃ A : SL(2, ℂ), (∀ p, dev (γ.1 p) = moebius A (dev p)) ∧
      ∀ z : OnePoint ℂ, φ (γ • z) = moebiusAtInfinity A (φ z)) →
    (∀ β : (Fin 3 → Hyperbolic.UpperHalfSpace) → ℝ,
      (∀ (γ : S.Γ) u, β (fun i => γ • u i) = β u) →
      (∀ u, (∀ i, u i ∈ N ∧ ξ (u i) = ξ (u 0)) → β u = 0) →
      ∑ v ∈ T, (w v - w' v) * ∑ i : Fin 4, (-1 : ℝ) ^ (i : ℕ) * β (v ∘ i.succAbove) = 0) →
    |blochWignerHom (∑ t, ε t • PreBloch.tupleSymbol (x t))| *
        (c * ∑ v ∈ T with ∀ i, v i ∉ N, (w v + w' v) -
          v3 * ∑ v ∈ T with (∃ i, v i ∈ N) ∧ ∃ i, v i ∉ N, (w v + w' v)) ≤
      |blochWignerHom (∑ t, ε t • PreBloch.tupleSymbol (φ ∘ x t))| *
        (v3 * (∑ v ∈ T with ∀ i, v i ∉ N, (w v + w' v) +
          ∑ v ∈ T with (∃ i, v i ∈ N) ∧ ∃ i, v i ∉ N, (w v + w' v))) := by
  let _ := infinityAction hΓ
  intro hglue hN hdev hT
  have key := mul_sum_straightVolume_eq (dev' := id) (φ' := id) hΓ h hpair hsign hξ hglue hN hdev
    (fun γ => ⟨(lift hΓ).toFun γ, fun p => by rw [moebius_lift]; rfl, fun z => rfl⟩) hT
  have hsum : ∀ f : (Fin 4 → Hyperbolic.UpperHalfSpace) → ℝ,
      (∀ v ∈ T, (∀ i, v i ∈ N) → f v = 0) → ∑ v ∈ T, f v =
        ∑ v ∈ T with ∀ i, v i ∉ N, f v + ∑ v ∈ T with (∃ i, v i ∈ N) ∧ ∃ i, v i ∉ N, f v :=
    fun f hf => by
      rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v hv => ?_
      by_cases h1 : ∀ i, v i ∉ N
      · rw [if_pos h1, if_neg fun h2 => h2.1.elim h1, add_zero]
      · by_cases h2 : ∃ i, v i ∉ N
        · rw [if_neg h1, if_pos ⟨by push Not at h1; exact h1, h2⟩, zero_add]
        · push Not at h2
          rw [if_neg h1, if_neg fun h3 => h3.2.elim fun i hi => hi (h2 i), hf v hv h2, add_zero]
  have h1 : c * ∑ v ∈ T with ∀ i, v i ∉ N, (w v + w' v) -
      v3 * ∑ v ∈ T with (∃ i, v i ∈ N) ∧ ∃ i, v i ∉ N, (w v + w' v) ≤
        ∑ v ∈ T, (w v - w' v) * straightVolume (fun i => pointForm N ξ dev φ (v i)) := by
    rw [hsum _ fun v hv hvN => by
      rw [straightVolume_pointForm_eq_zero fun i => ⟨hvN i, hin v hv hvN i⟩, mul_zero],
      Finset.mul_sum, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    refine add_le_add (Finset.sum_le_sum fun v hv => ?_) (Finset.sum_le_sum fun v hv => ?_)
    · obtain ⟨hv, hvN⟩ := Finset.mem_filter.1 hv
      have e : (fun i => pointForm N ξ dev φ (v i)) =
          fun i => lorentzPoint (toOther (dev (v i))) :=
        funext fun i => by rw [pointForm, if_neg (hvN i)]
      rw [e]
      obtain ⟨h1, h2⟩ := hout v hv hvN
      have h3 : c * w v ≤
          w v * straightVolume (fun i => lorentzPoint (toOther (dev (v i)))) := by
        rcases eq_or_ne (w v) 0 with h0 | h0
        · rw [h0, mul_zero, zero_mul]
        · rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (h1 h0) (hw v)
      have h4 : w' v * straightVolume (fun i => lorentzPoint (toOther (dev (v i)))) ≤
          -c * w' v := by
        rcases eq_or_ne (w' v) 0 with h0 | h0
        · rw [h0, mul_zero, zero_mul]
        · rw [mul_comm (-c)]
          exact mul_le_mul_of_nonneg_left (h2 h0) (hw' v)
      linarith
    · have h1 := abs_le.1 (abs_straightVolume_pointForm_le (N := N) (ξ := ξ) (dev := dev)
        (φ := φ) v)
      nlinarith [mul_nonneg (hw v) (sub_nonneg.2 h1.2), mul_nonneg (hw' v) (sub_nonneg.2 h1.2),
        mul_nonneg (hw v) (neg_le_iff_add_nonneg.1 h1.1),
        mul_nonneg (hw' v) (neg_le_iff_add_nonneg.1 h1.1)]
  have h2 : |∑ v ∈ T, (w v - w' v) * straightVolume (fun i => pointForm N ξ id id (v i))| ≤
      v3 * (∑ v ∈ T with ∀ i, v i ∉ N, (w v + w' v) +
        ∑ v ∈ T with (∃ i, v i ∈ N) ∧ ∃ i, v i ∉ N, (w v + w' v)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [hsum _ fun v hv hvN => by
      rw [straightVolume_pointForm_eq_zero fun i => ⟨hvN i, hin v hv hvN i⟩, mul_zero, abs_zero],
      mul_add, Finset.mul_sum, Finset.mul_sum]
    have h3 : ∀ v, |(w v - w' v) * straightVolume (fun i => pointForm N ξ id id (v i))| ≤
        v3 * (w v + w' v) := fun v => by
      rw [abs_mul, mul_comm]
      refine mul_le_mul (abs_straightVolume_pointForm_le v) ((abs_sub _ _).trans_eq ?_)
        (abs_nonneg _) ((abs_nonneg _).trans (abs_straightVolume_pointForm_le (N := N) (ξ := ξ)
          (dev := id) (φ := id) v))
      rw [abs_of_nonneg (hw v), abs_of_nonneg (hw' v)]
    exact add_le_add (Finset.sum_le_sum fun v _ => h3 v) (Finset.sum_le_sum fun v _ => h3 v)
  refine (mul_le_mul_of_nonneg_left (h1.trans (le_abs_self _)) (abs_nonneg _)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
  rw [← abs_mul, ← abs_mul, ← key]
  rfl

end RefinedNotions
