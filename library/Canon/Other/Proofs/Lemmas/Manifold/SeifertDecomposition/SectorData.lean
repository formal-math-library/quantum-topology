import Canon.Other.Proofs.Lemmas.Analysis.SpecialUnitaryExtension
import Canon.Other.Proofs.Lemmas.Manifold.PeriodicSurface.FlatBase
import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.FlatData
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SeifertLatticeSum.Sectors

/-!
# Flat data of a realisable tuple

A realisable tuple of a sector of the lattice sum gives flat data: the base connection with the
points of the tuple as residues, the twist `(j, 0, …, 0) - j / n` along the fibre, and frames over
the discs with the windings that make the meridians trivial. Half the pairings of weights with
windings in the tubes and of the twist with the residues add up to the phase of the tuple modulo
one.

## Main results

* `Canon.SeifertDecomposition.exists_flatData_of_isRealisable`
-/

noncomputable section

open Set Matrix Finset
open scoped Manifold ContDiff

namespace Canon.SeifertDecomposition

variable {M : ClosedOrientedManifold 3} (D : SeifertDecomposition M) {n : ℕ}

/-- A disc of any radius carries a frame which is a diagonal of powers of the phase on its rim. -/
theorem exists_fill (m : Fin n → ℤ) (hm : ∑ k, m k = 0) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ K : ℂ → Matrix (Fin n) (Fin n) ℂ, (∀ a b, ContDiff ℝ ∞ fun z => K z a b) ∧
      (∀ z, K z ∈ specialUnitaryGroup (Fin n) ℂ) ∧
      ∀ z, ρ ≤ ‖z‖ → K z = diagonal fun k => (z / ‖z‖) ^ m k := by
  have hu : ∀ z : ℂ, z ≠ 0 → ‖z / (‖z‖ : ℂ)‖ = 1 := fun z hz => by simp [hz]
  have hs : ContDiffOn ℝ ∞ (fun z : ℂ => z / (‖z‖ : ℂ)) {0}ᶜ := fun z (hz : z ≠ 0) =>
    (((contDiffAt_norm ℝ hz).inv (norm_ne_zero_iff.2 hz)).smul contDiffAt_id
      |>.congr_of_eventuallyEq (.of_forall fun y => by
        simp [div_eq_inv_mul, Complex.real_smul])).contDiffWithinAt
  let g : ℂ → Matrix (Fin n) (Fin n) ℂ := fun z => diagonal fun k => (z / (‖z‖ : ℂ)) ^ m k
  have hgs : ∀ a b, ContDiffOn ℝ ∞ (fun z => g z a b) {0}ᶜ := fun a b z (hz : z ≠ 0) => by
    simp only [g]
    rcases eq_or_ne a b with rfl | hab
    · simp only [diagonal_apply_eq]
      have h0 : z / (‖z‖ : ℂ) ≠ 0 := div_ne_zero hz (by simpa using hz)
      exact ((((analyticAt_id (𝕜 := ℂ)).zpow h0 (n := m a)).contDiffAt.restrict_scalars ℝ).comp z
        ((hs z hz).contDiffAt (isOpen_compl_singleton.mem_nhds hz))).contDiffWithinAt
    · simp only [diagonal_apply_ne _ hab]
      exact contDiffWithinAt_const
  have hgm : ∀ z ≠ 0, g z ∈ specialUnitaryGroup (Fin n) ℂ := fun z hz => by
    have h0 : z / (‖z‖ : ℂ) ≠ 0 := div_ne_zero hz (by simpa using hz)
    refine mem_specialUnitaryGroup_iff.2 ⟨?_, ?_⟩
    · rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose,
        diagonal_mul_diagonal, ← diagonal_one]
      refine congrArg diagonal (funext fun k => ?_)
      rw [Pi.star_apply, Complex.star_def, Complex.mul_conj', norm_zpow, hu z hz]
      simp
    · have e : ∀ s : Finset (Fin n), ∏ k ∈ s, (z / (‖z‖ : ℂ)) ^ m k =
          (z / (‖z‖ : ℂ)) ^ ∑ k ∈ s, m k := fun s => by
        induction s using Finset.induction with
        | empty => simp
        | insert a s ha ih => rw [prod_insert ha, sum_insert ha, ih, zpow_add₀ h0]
      rw [det_diagonal, e, hm, zpow_zero]
  obtain ⟨K, hKs, hKm, hKe⟩ := exists_extension_specialUnitary hgs hgm
  refine ⟨fun z => K ((ρ⁻¹ : ℝ) • z), fun a b => (hKs a b).comp (contDiff_const_smul _),
    fun z => hKm _, fun z hz => ?_⟩
  show K _ = _
  rw [hKe _ (by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρ.le), inv_mul_eq_div,
    le_div_iff₀ hρ, one_mul]; exact hz)]
  refine congrArg diagonal (funext fun k => congrArg (· ^ m k) ?_)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρ.le), Complex.real_smul]
  push_cast
  rw [mul_div_mul_left]
  simpa using hρ.ne'

/-- An integer vector of coordinate sum zero has an even square. -/
theorem exists_sum_sq_eq_two_mul (ν : Fin n → ℤ) (hν : ∑ k, ν k = 0) :
    ∃ z : ℤ, ∑ k, ν k ^ 2 = 2 * z := by
  choose z hz using fun k => Int.even_mul_succ_self (ν k)
  refine ⟨∑ k, z k, ?_⟩
  calc ∑ k, ν k ^ 2 = ∑ k, (ν k * (ν k + 1) - ν k) := Finset.sum_congr rfl fun k _ => by ring
    _ = 2 * ∑ k, z k := by
      rw [Finset.sum_sub_distrib, hν, sub_zero, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [hz k]; ring

/-- A realisable tuple of a sector gives flat data whose pairings add up to its phase. -/
theorem exists_flatData_of_isRealisable (hs : 2 ≤ D.count + 2 * D.genus) (j : Fin n)
    (t : ∀ i, Fin ((SeifertSumData.sector n D.genus D.p D.q hs j).terms i))
    (ht : (SeifertSumData.sector n D.genus D.p D.q hs j).IsRealisable t) :
    ∃ d : D.FlatData n, AddCircle.toCircle
      ((∑ i, (1 / 2) * ∑ k, (d.tubeWeight i k * (d.charge i k : ℝ) +
          (d.winding k : ℝ) * d.residue i k) : ℝ) : UnitAddCircle) =
        (SeifertSumData.sector n D.genus D.p D.q hs j).tuplePhase t := by
  have hn : 0 < n := j.pos
  have : NeZero n := ⟨hn.ne'⟩
  let J : ℤ := ((j : ℕ) : ℤ)
  let γ : Fin D.count → Fin n → ℤ := fun i => sectorVector n (D.p i) J (t i)
  let P : Fin D.count → Fin n → ℝ := fun i => sectorPoint n (D.p i) J (t i)
  let W : Fin n → ℤ := Pi.single 0 J
  let ξ : Fin D.count → Fin n → ℝ := fun i k => -(D.q i : ℝ) / D.p i * P i k
  have hW : ∑ k, W k = J := Finset.sum_pi_single' 0 J univ |>.trans (if_pos (Finset.mem_univ _))
  have hP : ∀ i, ∑ k, P i k = 0 := fun i => sum_sectorPoint hn _ _ _
  have hγ : ∀ i, ∑ k, γ i k = J := fun i => sum_sectorVector hn _ _ _
  have hξ : ∀ i, ∑ k, ξ i k = 0 := fun i => by rw [← Finset.mul_sum, hP, mul_zero]
  obtain ⟨A, ρ, hρ, -, hgauge, hchart⟩ := exists_flat_form_punctured_surface D.chart
    D.isPositiveDiscChart D.disjoint_chart ξ hξ ht
  let ν : Fin D.count → Fin n → ℤ := fun i k => W k - γ i k
  let m : Fin D.count → Fin n → ℤ := fun i k => D.q i * ν i k
  have hν : ∀ i, ∑ k, ν i k = 0 := fun i => by
    rw [Finset.sum_sub_distrib, hW, hγ, sub_self]
  have hm : ∀ i, ∑ k, m i k = 0 := fun i => by rw [← Finset.mul_sum, hν, mul_zero]
  choose K hKs hKm hKe using fun i =>
    exists_fill (m i) (hm i) (show (0 : ℝ) < ρ / 8 by linarith)
  let d : D.FlatData n :=
    { baseForm := A
      exists_gauge := fun x hx => hgauge x hx
      radius := ρ
      radius_pos := hρ
      residue := ξ
      residue_sum := hξ
      chart_form := fun i z w h0 h1 => (hchart i z (norm_pos_iff.1 h0) h1 w).trans
        (congrArg diagonal (funext fun k => by push_cast; ring))
      winding := W
      shift := -(J : ℝ) / n
      twist_sum := by
        rw [← Int.cast_sum, hW]
        field_simp
        ring
      charge := m
      charge_eq := fun i k => by
        have hp : (D.p i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (D.p_pos i).ne'
        simp only [m, ν, ξ, P, γ, sectorPoint]
        field_simp
        push_cast
        ring
      fill := K
      fill_smooth := hKs
      fill_mem := hKm
      fill_eq := hKe }
  refine ⟨d, ?_⟩
  choose z hz using fun i => exists_sum_sq_eq_two_mul (ν i) (hν i)
  have key : ∀ i, (1 / 2 : ℝ) * ∑ k, (d.tubeWeight i k * (m i k : ℝ) + (W k : ℝ) * ξ i k) =
      -(D.q i : ℝ) / (2 * D.p i) * ∑ k, P i k ^ 2 + (D.a i * D.q i * z i : ℤ) := fun i => by
    have hp : (D.p i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (D.p_pos i).ne'
    have hdet : (D.p i : ℝ) * D.a i - D.q i * D.b i = 1 := by exact_mod_cast D.det_eq_one i
    have hk : ∀ k, d.tubeWeight i k * (m i k : ℝ) + (W k : ℝ) * ξ i k =
        (D.a i * D.q i : ℝ) * (ν i k : ℝ) ^ 2 - (D.q i : ℝ) / D.p i * P i k ^ 2 -
          (D.q i : ℝ) / D.p i * ((J : ℝ) / n) * P i k := fun k => by
      show (D.b i * ξ i k + D.a i * ((W k : ℝ) + -(J : ℝ) / n)) * (m i k : ℝ) + _ = _
      simp only [m, ν, ξ, P, γ, sectorPoint]
      field_simp
      push_cast
      linear_combination (n : ℝ) * (D.q i : ℝ) * ((W k : ℝ) - sectorVector n (D.p i) J (t i) k) *
        ((sectorVector n (D.p i) J (t i) k : ℝ) * n - J) * hdet
    have hz' : ∑ k, (ν i k : ℝ) ^ 2 = 2 * z i := by exact_mod_cast hz i
    rw [Finset.sum_congr rfl fun k _ => hk k, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hP, hz']
    push_cast
    ring
  rw [AddCircle.toCircle_apply_mk, SeifertSumData.tuplePhase, Circle.exp_eq_exp]
  refine ⟨∑ i, D.a i * D.q i * z i, ?_⟩
  rw [Finset.sum_congr rfl fun i _ => key i, Finset.sum_add_distrib]
  rw [show ∑ i, (SeifertSumData.sector n D.genus D.p D.q hs j).phase i (t i) =
    ∑ i : Fin D.count, -(D.q i : ℝ) / (2 * D.p i) * ∑ k, P i k ^ 2 from rfl, Int.cast_sum]
  ring

end Canon.SeifertDecomposition

end
