/-
The group of an equivariant nearly isometric frame map is quasi-Fuchsian.
-/
import Canon.Hyperbolic.QuasiFuchsian
import Canon.Lemmas.SurfaceSubgroups.NearlyFuchsian.LimitSet
import Canon.Lemmas.SurfaceSubgroups.NearlyFuchsian.Separation

/-!
# Nearly Fuchsian groups are quasi-Fuchsian

A discrete cocompact set of real frames with an almost equivariant nearly isometric frame map
gives a quasi-Fuchsian group, whose limit set separates the images of `i` and `-i` in the first
frame, with whole discs about them.
-/

open Matrix Filter Topology Hyperbolic Set
open scoped MatrixGroups Matrix.Norms.Frobenius

noncomputable section

namespace SurfaceSubgroups.NearlyFuchsian

variable {η : ℝ} {Φ : SL(2, ℝ) → SL(2, ℂ)} (hΦ : IsNearlyFrameMap Φ η) (hη : η ≤ 1 / 1000)
  {K : Set SL(2, ℝ)} {ρ : SL(2, ℝ) → SL(2, ℂ)}
  (hρ : ∀ k ∈ K, ∀ n, SignNear ((Φ (k * n))⁻¹ * ρ k * Φ n) 1 η)

/-- Matrices with the same isometry have the same action on the sphere at infinity. -/
theorem moebiusAtInfinity_congr {g h : SL(2, ℂ)} (e : moebius g = moebius h) (p : OnePoint ℂ) :
    moebiusAtInfinity g p = moebiusAtInfinity h p := by
  have h1 : moebius (h⁻¹ * g) = 1 := by rw [map_mul, map_inv, e, inv_mul_cancel]
  have hfix : moebiusAtInfinity (h⁻¹ * g) p = p := by
    rcases (moebius_eq_one_iff _).1 h1 with e' | e' <;> rw [e']
    · simp [moebiusAtInfinity]
    · induction p using OnePoint.rec with
      | infty => simp [moebiusAtInfinity, OnePoint.smul_infty_eq_ite]
      | coe z => simp [moebiusAtInfinity, OnePoint.smul_some_eq_ite]
  have := congrArg (moebiusAtInfinity h) hfix
  rwa [moebiusAtInfinity_mul, mul_inv_cancel_left] at this

/-- A frame that sees two given distinct points at infinity at `i` and `-i`. -/
theorem exists_frame_seeing {p q : OnePoint ℂ} (hpq : p ≠ q) : ∃ g : SL(2, ℂ),
    moebiusAtInfinity g Complex.I = p ∧ moebiusAtInfinity g (-Complex.I : ℂ) = q := by
  have htip : ∀ x : OnePoint ℂ, ∃ A : SL(2, ℂ), tip A = x := by
    intro x
    induction x using OnePoint.rec with
    | infty => exact ⟨1, by simp [tip_eq_ite]⟩
    | coe z =>
      obtain ⟨A, h0, h1⟩ : ∃ A : SL(2, ℂ), A 0 0 = z ∧ A 1 0 = 1 :=
        ⟨⟨!![z, -1; 1, 0], by simp [Matrix.det_fin_two]⟩, by simp⟩
      exact ⟨A, by rw [tip_eq_ite, h0, h1]; simp⟩
  obtain ⟨A, rfl⟩ := htip p
  obtain ⟨B, rfl⟩ := htip q
  set D := A 0 0 * B 1 0 - B 0 0 * A 1 0 with hD
  have hD0 : D ≠ 0 := by
    intro h
    apply hpq
    have hA := det_eq_one A
    have hB := det_eq_one B
    rw [tip_eq_ite, tip_eq_ite]
    by_cases hc : A 1 0 = 0
    · have ha : A 0 0 ≠ 0 := fun h0 => by simp [h0, hc] at hA
      have : B 1 0 = 0 := by simpa [hD, hc, ha] using h
      simp [hc, this]
    · have hc' : B 1 0 ≠ 0 := fun h0 => by
        have : B 0 0 = 0 := by simpa [hD, h0, hc] using h
        simp [h0, this] at hB
      rw [if_neg hc, if_neg hc', OnePoint.coe_eq_coe, div_eq_div_iff hc hc']
      linear_combination h
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (D / (2 * Complex.I)) (by norm_num : 0 < 2)
  have hμ0 : μ ≠ 0 := fun h => by
    rw [h, zero_pow two_ne_zero] at hμ
    exact hD0 (by simpa [Complex.I_ne_zero] using hμ.symm)
  obtain ⟨g, g00, g01, g10, g11⟩ : ∃ g : SL(2, ℂ),
      g 0 0 = (A 0 0 - B 0 0) / (2 * Complex.I) / μ ∧ g 0 1 = (A 0 0 + B 0 0) / 2 / μ ∧
      g 1 0 = (A 1 0 - B 1 0) / (2 * Complex.I) / μ ∧ g 1 1 = (A 1 0 + B 1 0) / 2 / μ := by
    refine ⟨⟨!![(A 0 0 - B 0 0) / (2 * Complex.I) / μ, (A 0 0 + B 0 0) / 2 / μ;
      (A 1 0 - B 1 0) / (2 * Complex.I) / μ, (A 1 0 + B 1 0) / 2 / μ], ?_⟩, by simp⟩
    rw [Matrix.det_fin_two]
    simp
    field_simp
    field_simp at hμ
    linear_combination (-2) * hμ + 2 * hD
  have e1 : g 0 0 * Complex.I + g 0 1 = A 0 0 / μ ∧ g 1 0 * Complex.I + g 1 1 = A 1 0 / μ := by
    rw [g00, g01, g10, g11]; constructor <;> field_simp <;> ring
  have e2 : g 0 0 * (-Complex.I) + g 0 1 = B 0 0 / μ ∧
      g 1 0 * (-Complex.I) + g 1 1 = B 1 0 / μ := by
    rw [g00, g01, g10, g11]; constructor <;> field_simp <;> ring
  refine ⟨g, ?_, ?_⟩ <;>
    simp only [moebiusAtInfinity, OnePoint.smul_some_eq_ite, tip_eq_ite]
  · simp [e1.1, e1.2, hμ0, div_div_div_cancel_right₀ hμ0]
  · rw [show ((Matrix.SpecialLinearGroup.toGL g) 1 0 * -Complex.I +
        (Matrix.SpecialLinearGroup.toGL g) 1 1) = B 1 0 / μ from e2.2,
      show ((Matrix.SpecialLinearGroup.toGL g) 0 0 * -Complex.I +
        (Matrix.SpecialLinearGroup.toGL g) 0 1) = B 0 0 / μ from e2.1]
    simp [hμ0, div_div_div_cancel_right₀ hμ0]

include hΦ hη hρ

/-- An almost equivariant matrix keeps each component of the complement of the curve. -/
theorem component_moebiusAtInfinity {k : SL(2, ℝ)} (hk : k ∈ K) {p : OnePoint ℂ}
    (hp : p ∉ range (endPoint Φ)) :
    connectedComponentIn (range (endPoint Φ))ᶜ (moebiusAtInfinity (ρ k) p) =
      connectedComponentIn (range (endPoint Φ))ᶜ p := by
  have himg := image_range_endPoint hΦ hη (hρ k hk)
  set g := ρ k
  have hbase : ∀ e : ℂ, (e = Complex.I ∨ e = -Complex.I) →
      connectedComponentIn (range (endPoint Φ))ᶜ
          (moebiusAtInfinity g (moebiusAtInfinity (Φ 1) e)) =
        connectedComponentIn (range (endPoint Φ))ᶜ (moebiusAtInfinity (Φ 1) e) := by
    intro e he
    obtain ⟨z, hz, hze⟩ := exists_moebius_near_eq (hρ k hk 1) (by linarith) he
    have := moebius_mem_component hΦ hη (k * 1) he hz
    rw [← hze, moebiusAtInfinity_mul, show Φ (k * 1) * ((Φ (k * 1))⁻¹ * g * Φ 1) = g * Φ 1 by group,
      ← moebiusAtInfinity_mul] at this
    rw [← connectedComponentIn_eq this]
    exact component_eq hΦ hη _ he
  set a := moebiusAtInfinity (Φ 1) Complex.I
  set b := moebiusAtInfinity (Φ 1) ((-Complex.I : ℂ) : OnePoint ℂ)
  obtain ⟨-, hall⟩ := separation hΦ hη
  have main : ∀ c : OnePoint ℂ,
      connectedComponentIn (range (endPoint Φ))ᶜ (moebiusAtInfinity g c) =
        connectedComponentIn (range (endPoint Φ))ᶜ c →
      connectedComponentIn (range (endPoint Φ))ᶜ p =
        connectedComponentIn (range (endPoint Φ))ᶜ c →
      connectedComponentIn (range (endPoint Φ))ᶜ (moebiusAtInfinity g p) =
        connectedComponentIn (range (endPoint Φ))ᶜ p := by
    intro c hc hpc
    have hcmem : c ∈ (range (endPoint Φ))ᶜ := by
      refine connectedComponentIn_nonempty_iff.1 ?_
      rw [← hpc]
      exact connectedComponentIn_nonempty_iff.2 hp
    have hmem : p ∈ connectedComponentIn (range (endPoint Φ))ᶜ c :=
      hpc ▸ mem_connectedComponentIn hp
    have hsub : moebiusAtInfinity g '' connectedComponentIn (range (endPoint Φ))ᶜ c ⊆
        (range (endPoint Φ))ᶜ := by
      rintro _ ⟨x, hx, rfl⟩ hxC
      rw [← himg] at hxC
      obtain ⟨y, hy, hyx⟩ := hxC
      exact connectedComponentIn_subset _ _ hx (MulAction.injective _ hyx ▸ hy)
    have himem := (isPreconnected_connectedComponentIn.image _
      (continuous_moebiusAtInfinity g).continuousOn).subset_connectedComponentIn
      ⟨c, mem_connectedComponentIn hcmem, rfl⟩ hsub ⟨p, hmem, rfl⟩
    rw [← connectedComponentIn_eq himem, hc, hpc]
  rcases hall p hp with h | h
  · exact main a (hbase _ (Or.inl rfl)) h
  · exact main b (hbase _ (Or.inr rfl)) h

/-- The group of the matrices `ρ k` is quasi-Fuchsian. -/
theorem isQuasiFuchsian (hfin : ∀ B, {k ∈ K | size k ≤ B}.Finite)
    (hcc : ∃ B, ∀ m : SL(2, ℝ), ∃ k ∈ K, size (k⁻¹ * m) ≤ B)
    (H : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace))
    (hH : (H : Set (UpperHalfSpace ≃ᵢ UpperHalfSpace)) = (fun k => moebius (ρ k)) '' K) :
    IsQuasiFuchsian H := by
  have hHk : ∀ γ, γ ∈ H ↔ ∃ k ∈ K, moebius (ρ k) = γ := fun γ => by
    rw [← SetLike.mem_coe, hH]; rfl
  have hL := limitSet_eq hΦ hη hρ hfin hcc H hH
  refine ⟨fun γ hγ => ?_, fun c r => ?_, ?_, fun g hg p hp => ?_⟩
  · obtain ⟨k, -, rfl⟩ := (hHk γ).1 hγ
    exact ⟨ρ k, rfl⟩
  · refine ((finite_setOf_inter hΦ hη hρ hfin c r).image fun k => moebius (ρ k)).subset ?_
    rintro γ ⟨hγ, hne⟩
    obtain ⟨k, hk, rfl⟩ := (hHk γ).1 hγ
    exact ⟨k, ⟨hk, hne⟩, rfl⟩
  · rw [hL]
    exact exists_embedding_circle hΦ hη
  · obtain ⟨k, hk, hkg⟩ := (hHk _).1 hg
    rw [hL] at hp ⊢
    rw [← moebiusAtInfinity_congr hkg]
    exact component_moebiusAtInfinity hΦ hη hρ hk hp

omit hρ in
/-- Points that the first frame sees near `i` and near `-i` are separated by the curve. -/
theorem separates {p q : OnePoint ℂ} {z w : ℂ} (hz : ‖z - Complex.I‖ ≤ 1 / 4)
    (hw : ‖w - (-Complex.I)‖ ≤ 1 / 4) (hp : moebiusAtInfinity (Φ 1) z = p)
    (hq : moebiusAtInfinity (Φ 1) w = q) :
    p ∉ range (endPoint Φ) ∧ q ∉ range (endPoint Φ) ∧
      connectedComponentIn (range (endPoint Φ))ᶜ p ≠
        connectedComponentIn (range (endPoint Φ))ᶜ q := by
  subst hp hq
  refine ⟨fun ⟨n, hn⟩ => endPoint_ne_moebius_coe hΦ hη 1 n (Or.inl rfl) hz hn,
    fun ⟨n, hn⟩ => endPoint_ne_moebius_coe hΦ hη 1 n (Or.inr rfl) hw hn, fun h => ?_⟩
  rw [← connectedComponentIn_eq (moebius_mem_component hΦ hη 1 (Or.inl rfl) hz),
    ← connectedComponentIn_eq (moebius_mem_component hΦ hη 1 (Or.inr rfl) hw)] at h
  exact (separation hΦ hη).1 h

omit hρ in
/-- A first frame close to a frame that sees `p` and `q` at `±i` gives a curve separating
them. -/
theorem separates_of_near {p q : OnePoint ℂ} {g : SL(2, ℂ)}
    (hp : moebiusAtInfinity g Complex.I = p) (hq : moebiusAtInfinity g (-Complex.I : ℂ) = q)
    (hg : SignNear ((Φ 1)⁻¹ * g) 1 (1 / 40)) :
    p ∉ range (endPoint Φ) ∧ q ∉ range (endPoint Φ) ∧
      connectedComponentIn (range (endPoint Φ))ᶜ p ≠
        connectedComponentIn (range (endPoint Φ))ᶜ q := by
  obtain ⟨z, hz, hze⟩ := exists_moebius_near_eq hg le_rfl (Or.inl rfl)
  obtain ⟨w, hw, hwe⟩ := exists_moebius_near_eq hg le_rfl (Or.inr rfl)
  refine separates hΦ hη hz hw ?_ ?_
  · rw [← hze, moebiusAtInfinity_mul, mul_inv_cancel_left, hp]
  · rw [← hwe, moebiusAtInfinity_mul, mul_inv_cancel_left, hq]

end SurfaceSubgroups.NearlyFuchsian

end
