import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspTruncation.Core
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NaturalMap.IdealSphereAction
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NormalForm
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Smearing.CuspCover
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Smearing.OrbitMeasure

/-!
# Uniformizing groups of finite covolume on the sphere at infinity

Commuting elements of a group that acts freely and properly discontinuously by Poincaré extensions
share an axis or are translations in one frame. When the group has finite covolume it keeps no
finite set of ideal points, and the translations with a common fixed point span a lattice, so that
the part above a great height in their frame has small measure modulo the group. The last fact rests
on the lemma of Shimizu: next to the translation by one, the lower left entry of a matrix vanishes
or has absolute value at least one.

## Main results

* `Canon.IsUniformizingGroup.exists_commonFrame`
* `Canon.IsUniformizingGroup.commuting_pair_cases_of_lift`
* `Canon.IsUniformizingGroup.no_finite_orbit_of_measure_ne_top`
* `Canon.IsUniformizingGroup.exists_independent_translation`
* `Canon.IsUniformizingGroup.exists_high_part_measure_le`
-/

noncomputable section

open MeasureTheory Set Filter Topology Matrix
open scoped MatrixGroups ENNReal Pointwise

namespace Canon

open UpperHalfSpace3

namespace UpperHalfSpace3

/-- The height of the image of a point is at most one over the lower left entry squared and the
height of the point. -/
theorem height_smul_mul_le (A : SL(2, ℂ)) (p : UpperHalfSpace3) :
    (A • p).height * (Complex.normSq (A 1 0) * p.height) ≤ 1 := by
  show p.height / p.heightFactor A * _ ≤ 1
  rw [div_mul_eq_mul_div, div_le_one (p.heightFactor_pos A), heightFactor]
  nlinarith [Complex.normSq_nonneg (A 1 0 * p.base + A 1 1)]

/-- Boxes over a small square near the boundary plane have arbitrarily large measure. -/
theorem exists_lt_measure_box {η : ℝ} (hη : 0 < η) {M : ℝ≥0∞} (hM : M ≠ ⊤) :
    ∃ ε : ℝ, 0 < ε ∧ M < hyperbolicMeasure (cuspBox 1 (1 + η) 0 η ε \ cuspBox 1 (1 + η) 0 η η) := by
  obtain ⟨K, hK⟩ := exists_nat_gt ((M.toReal + (2 * η ^ 2)⁻¹ * (η * η)) * 2 / (η * η))
  set ε : ℝ := 1 / (K + 1) with hε
  have hε0 : 0 < ε := by positivity
  refine ⟨ε, hε0, lt_of_lt_of_le ?_ (le_measure_sdiff (μ := hyperbolicMeasure))⟩
  rw [hyperbolicMeasure_cuspBox hε0, hyperbolicMeasure_cuspBox hη, sub_zero, add_sub_cancel_left,
    ← ENNReal.ofReal_mul hη.le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_sub _ (by positivity)]
  rw [← ENNReal.ofReal_toReal hM]
  have h1 : (K : ℝ) + 1 ≤ ((K : ℝ) + 1) ^ 2 := by nlinarith [K.cast_nonneg (α := ℝ)]
  have h2 : (2 * ε ^ 2)⁻¹ * (η * η) = ((K : ℝ) + 1) ^ 2 * (η * η / 2) := by
    rw [hε]; field_simp
  rw [div_lt_iff₀ (mul_pos hη hη)] at hK
  have h3 : M.toReal < (2 * ε ^ 2)⁻¹ * (η * η) - (2 * η ^ 2)⁻¹ * (η * η) := by
    rw [h2]; nlinarith [mul_pos hη hη]
  exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg h3)).2 h3

end UpperHalfSpace3

namespace IsUniformizingGroup

variable {Δ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {X : Type*} [TopologicalSpace X]

/-- The matrices that give elements of the group in the frame `g`. -/
def frameGroup (Δ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)) (g : SL(2, ℂ)) :
    Subgroup SL(2, ℂ) :=
  Δ.comap (toIsometryEquiv.comp (MulAut.conj g).toMonoidHom)

/-- The isometry of an element of the group in a frame. -/
theorem mem_frameGroup {g A : SL(2, ℂ)} :
    A ∈ frameGroup Δ g ↔ toIsometryEquiv (g * A * g⁻¹) ∈ Δ :=
  Iff.rfl

/-- Every element is given by a matrix in every frame. -/
theorem exists_frameGroup (hlift : ∀ δ : Δ, ∃ A : SL(2, ℂ), toIsometryEquiv A = δ.1)
    (g : SL(2, ℂ)) (δ : Δ) :
    ∃ A ∈ frameGroup Δ g, ∀ p, g⁻¹ • δ.1 p = A • g⁻¹ • p := by
  obtain ⟨B, hB⟩ := hlift δ
  refine ⟨g⁻¹ * B * g, ?_, fun p => ?_⟩
  · rw [mem_frameGroup, show g * (g⁻¹ * B * g) * g⁻¹ = B by group, hB]
    exact δ.2
  · rw [← hB, toIsometryEquiv_apply, mul_smul, mul_smul, smul_inv_smul]

/-- An element in a frame with a fixed point fixes all points. -/
theorem smul_eq_of_fixed (hΔ : IsUniformizingGroup Δ X) {g A : SL(2, ℂ)}
    (hA : A ∈ frameGroup Δ g) {q : UpperHalfSpace3} (h : A • q = q) (p : UpperHalfSpace3) :
    A • p = p := by
  have h1 : (⟨_, mem_frameGroup.1 hA⟩ : Δ) = 1 := hΔ.eq_one_of_smul_eq _ (g • q) (by
    show (g * A * g⁻¹) • g • q = g • q
    rw [mul_smul, mul_smul, inv_smul_smul, h])
  have h2 := congrArg (fun δ : Δ => δ.1 (g • p)) h1
  change (g * A * g⁻¹) • g • p = g • p at h2
  rwa [mul_smul, mul_smul, inv_smul_smul, smul_left_cancel_iff] at h2

/-- Elements in a frame whose images of a point converge are in the end equal. -/
theorem eventually_smul_eq_of_tendsto (hΔ : IsUniformizingGroup Δ X) {g : SL(2, ℂ)}
    {A : ℕ → SL(2, ℂ)} (hA : ∀ n, A n ∈ frameGroup Δ g) {q y : UpperHalfSpace3}
    (h : Tendsto (fun n => A n • q) atTop (𝓝 y)) :
    ∀ᶠ n in atTop, ∀ p : UpperHalfSpace3, A (n + 1) • p = A n • p := by
  obtain ⟨U, hUo, hyU, hU⟩ := hΔ.exists_nhds_disjoint_smul (g • y)
  have hc := ((continuous_const_smul g).tendsto y).comp h
  have hev : ∀ᶠ n in atTop, g • A n • q ∈ U := hc.eventually (hUo.mem_nhds hyU)
  filter_upwards [hev, (tendsto_add_atTop_nat 1).eventually hev] with n h0 h1 p
  have hmem := (frameGroup Δ g).mul_mem (hA (n + 1)) ((frameGroup Δ g).inv_mem (hA n))
  have heq : (⟨_, mem_frameGroup.1 hmem⟩ : Δ) = 1 := hU _ _ h0 (by
    show (g * (A (n + 1) * (A n)⁻¹) * g⁻¹) • g • A n • q ∈ U
    rwa [mul_smul, mul_smul, mul_smul, inv_smul_smul, inv_smul_smul])
  have h2 := congrArg (fun δ : Δ => δ.1 (g • A n • p)) heq
  change (g * (A (n + 1) * (A n)⁻¹) * g⁻¹) • g • A n • p = g • A n • p at h2
  rwa [mul_smul, mul_smul, mul_smul, inv_smul_smul, inv_smul_smul, smul_left_cancel_iff] at h2

/-- Matrices converge when their entries do, and then so do their images of `(0, 1)`. -/
theorem tendsto_smul_default {A : ℕ → SL(2, ℂ)} {B : SL(2, ℂ)}
    (h : ∀ i j, Tendsto (fun n => A n i j) atTop (𝓝 (B i j))) :
    Tendsto (fun n => A n • (default : UpperHalfSpace3)) atTop (𝓝 (B • default)) := by
  refine ((continuous_orbitMap default).tendsto B).comp (tendsto_subtype_rng.2 ?_)
  exact tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => h i j

/-- Next to a dilation that moves heights an upper triangular element is diagonal. -/
theorem apply_zero_one_eq_zero_of_dilation (hΔ : IsUniformizingGroup Δ X) {g A : SL(2, ℂ)}
    {a : ℂˣ} (ha : Complex.normSq a ≠ 1) (hD : dilationMatrix a ∈ frameGroup Δ g)
    (hA : A ∈ frameGroup Δ g) (h10 : A 1 0 = 0) : A 0 1 = 0 := by
  wlog hlt : Complex.normSq a < 1 generalizing a
  · refine this (a := a⁻¹) ?_ ?_ ?_
    · rw [Units.val_inv_eq_inv_val, map_inv₀, ne_eq, inv_eq_one]
      exact ha
    · have : dilationMatrix a⁻¹ = (dilationMatrix a)⁻¹ := eq_inv_of_mul_eq_one_left (by
        rw [← dilationMatrix_mul, inv_mul_cancel]
        ext i j; fin_cases i <;> fin_cases j <;> simp [dilationMatrix_coe])
      exact this ▸ (frameGroup Δ g).inv_mem hD
    · rw [Units.val_inv_eq_inv_val, map_inv₀]
      exact inv_lt_one_of_one_lt₀ (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm ha))
  set μ : ℂ := (a : ℂ) ^ 2
  -- conjugates by the powers of the dilation
  let B : ℕ → SL(2, ℂ) := fun n => (dilationMatrix a) ^ n * A * ((dilationMatrix a) ^ n)⁻¹
  have hB : ∀ n, B n ∈ frameGroup Δ g := fun n => (frameGroup Δ g).mul_mem
    ((frameGroup Δ g).mul_mem ((frameGroup Δ g).pow_mem hD n) hA)
    ((frameGroup Δ g).inv_mem ((frameGroup Δ g).pow_mem hD n))
  have hent : ∀ n, B n 0 0 = A 0 0 ∧ B n 0 1 = μ ^ n * A 0 1 ∧ B n 1 0 = 0 ∧ B n 1 1 = A 1 1 := by
    intro n
    induction n with
    | zero => simp [B, h10]
    | succ n ih =>
      have e : B (n + 1) = dilationMatrix a * B n * (dilationMatrix a)⁻¹ := by
        simp only [B, pow_succ']; group
      obtain ⟨e00, e01, e10, e11⟩ := ih
      rw [e]
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
          Matrix.adjugate_fin_two, dilationMatrix_coe, Matrix.mul_apply, Matrix.vecMul, dotProduct,
          Fin.sum_univ_two, e00, e01, e10, e11, μ] <;>
        field_simp
      ring
  have hμ : ‖μ‖ < 1 := by
    rw [norm_pow, ← Complex.normSq_eq_norm_sq]; exact hlt
  have hdet := A.det_coe
  rw [Matrix.det_fin_two, h10, mul_zero, sub_zero] at hdet
  let L : SL(2, ℂ) := ⟨!![A 0 0, 0; 0, A 1 1], by
    rw [Matrix.det_fin_two_of, mul_zero, sub_zero, hdet]⟩
  have htend := tendsto_smul_default (A := B) (B := L) fun i j => by
    fin_cases i <;> fin_cases j <;>
      simp [L, (hent _).1, (hent _).2.1, (hent _).2.2.1, (hent _).2.2.2]
    · simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hμ).mul_const (A 0 1)
  obtain ⟨N, hN⟩ := (hΔ.eventually_smul_eq_of_tendsto hB htend).exists
  have h1 := congrArg UpperHalfSpace3.base (hN default)
  rw [(triangular_smul (hent (N + 1)).2.2.1 _).1,
    (triangular_smul (hent N).2.2.1 _).1] at h1
  simp only [hent, show (default : UpperHalfSpace3).base = 0 from rfl, mul_zero, zero_add] at h1
  rw [div_left_inj' (right_ne_zero_of_mul (hdet.trans_ne one_ne_zero)), pow_succ] at h1
  by_contra hb
  refine hμ.ne ?_
  have hμ0 : μ ^ N ≠ 0 := pow_ne_zero _ (pow_ne_zero _ a.ne_zero)
  have : μ = 1 := mul_left_cancel₀ hμ0 (by rw [mul_one]; exact mul_right_cancel₀ hb h1)
  rw [this, norm_one]

/-- An upper triangular element that keeps heights is a translation. -/
theorem smul_eq_translation (hΔ : IsUniformizingGroup Δ X) {g A : SL(2, ℂ)}
    (hA : A ∈ frameGroup Δ g) (h10 : A 1 0 = 0) (hn : Complex.normSq (A 1 1) = 1)
    (p : UpperHalfSpace3) :
    (A • p).base = p.base + A 0 1 / A 1 1 ∧ (A • p).height = p.height := by
  have hdet := A.det_coe
  rw [Matrix.det_fin_two, h10, mul_zero, sub_zero] at hdet
  have h11 : A 1 1 ≠ 0 := right_ne_zero_of_mul (hdet.trans_ne one_ne_zero)
  obtain ⟨hb, hh⟩ := triangular_smul h10 p
  refine ⟨?_, by rw [hh, hn, div_one]⟩
  by_cases he : A 0 0 = A 1 1
  · rw [hb, he]; field_simp
  set z₀ := A 0 1 / (A 1 1 - A 0 0)
  have hz : A • (⟨z₀, 1, one_pos⟩ : UpperHalfSpace3) = ⟨z₀, 1, one_pos⟩ := by
    obtain ⟨h1, h2⟩ := triangular_smul h10 (⟨z₀, 1, one_pos⟩ : UpperHalfSpace3)
    ext1
    · rw [h1]
      have := sub_ne_zero.2 (Ne.symm he)
      simp only [z₀]
      field_simp
      ring
    · rw [h2, hn, div_one]
  -- the element is the identity, against the assumption on its diagonal
  exfalso
  have e0 := congrArg UpperHalfSpace3.base (hΔ.smul_eq_of_fixed hA hz ⟨0, 1, one_pos⟩)
  have e1 := congrArg UpperHalfSpace3.base (hΔ.smul_eq_of_fixed hA hz ⟨1, 1, one_pos⟩)
  rw [(triangular_smul h10 _).1] at e0 e1
  simp [h11] at e0
  simp [e0] at e1
  field_simp at e1
  exact he e1

/-- The translation vectors of a frame stay away from zero. -/
theorem exists_pos_of_translation (hΔ : IsUniformizingGroup Δ X) (g : SL(2, ℂ)) :
    ∃ r > (0 : ℝ), ∀ (δ : Δ) (w : ℂ), ‖w‖ < r →
      (∀ p, (g⁻¹ • δ.1 p).base = (g⁻¹ • p).base + w ∧
        (g⁻¹ • δ.1 p).height = (g⁻¹ • p).height) → δ = 1 := by
  obtain ⟨U, hUo, hoU, hU⟩ := hΔ.exists_nhds_disjoint_smul (g • (default : UpperHalfSpace3))
  have hc : Continuous fun w : ℂ => g • (⟨w, 1, one_pos⟩ : UpperHalfSpace3) := by
    have : Continuous fun w : ℂ => (⟨w, 1, one_pos⟩ : UpperHalfSpace3) :=
      continuous_mk continuous_id continuous_const _
    exact (continuous_const_smul g).comp this
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hUo.preimage hc) 0 hoU
  refine ⟨r, hr, fun δ w hw h => hU δ _ hoU ?_⟩
  obtain ⟨hb, hh⟩ := h (g • (default : UpperHalfSpace3))
  rw [inv_smul_smul] at hb hh
  have : δ • g • (default : UpperHalfSpace3) = g • ⟨w, 1, one_pos⟩ := by
    rw [← inv_smul_eq_iff]
    ext1
    · exact hb.trans (zero_add w)
    · exact hh
  rw [this]
  exact hball (mem_ball_zero_iff.2 hw)

/-- A set that meets each orbit at most once in each of finitely many classes has at most that
many times the measure of a fundamental domain. -/
theorem measure_le_card_mul (hΔ : IsUniformizingGroup Δ X) {s A : Set UpperHalfSpace3}
    (hs : IsFundamentalDomain Δ s hyperbolicMeasure) (hA : MeasurableSet A) {κ : Type*} [Fintype κ]
    (c : Δ → κ) (h : ∀ x, ∀ δ δ' : Δ, δ • x ∈ A → δ' • x ∈ A → c δ = c δ' → δ = δ') :
    hyperbolicMeasure A ≤ Fintype.card κ * hyperbolicMeasure s := by
  have := hΔ.countable
  rw [hs.measure_eq_tsum A, ← (Equiv.sigmaFiberEquiv fun δ : Δ => c δ⁻¹).tsum_eq,
    ENNReal.tsum_sigma', tsum_fintype]
  refine (Finset.sum_le_card_nsmul _ _ (hyperbolicMeasure s) fun i _ => ?_).trans
    (by rw [nsmul_eq_mul, Finset.card_univ])
  have hm : ∀ δ : Δ, MeasurableSet (δ • A) := fun δ => by
    rw [← Set.preimage_smul_inv]
    exact hA.preimage (continuous_const_smul δ⁻¹).measurable
  rw [← measure_iUnion₀ (fun δ δ' hne => Disjoint.aedisjoint (Set.disjoint_left.2 ?_))
    fun δ => (hm _).nullMeasurableSet.inter hs.nullMeasurableSet]
  · exact measure_mono (iUnion_subset fun δ => inter_subset_right)
  · intro x hx hx'
    refine hne (Subtype.ext (inv_injective (h x _ _ ?_ ?_ (δ.2.trans δ'.2.symm))))
    · exact Set.mem_smul_set_iff_inv_smul_mem.1 hx.1
    · exact Set.mem_smul_set_iff_inv_smul_mem.1 hx'.1

/-- A group of finite covolume by Poincaré extensions keeps no finite set of ideal points. -/
theorem no_finite_orbit_of_measure_ne_top (hΔ : IsUniformizingGroup Δ X)
    (hlift : ∀ δ : Δ, ∃ A : SL(2, ℂ), toIsometryEquiv A = δ.1) {s : Set UpperHalfSpace3}
    (hs : IsFundamentalDomain Δ s hyperbolicMeasure) (hsf : hyperbolicMeasure s ≠ ⊤)
    (S : Set IdealSphere) (hS : S.Finite) (hne : S.Nonempty) :
    ∃ δ : Δ, ∃ η ∈ S, δ.1 • η ∉ S := by
  by_contra hcon
  push Not at hcon
  obtain ⟨η, hη⟩ := hne
  have : Fintype S := hS.fintype
  obtain ⟨g₀, -, hg₀⟩ := IdealSphere.exists_smul_top η
  let c : Δ → S := fun δ => ⟨δ.1⁻¹ • η, hcon δ⁻¹ η hη⟩
  -- elements in one class differ by an element that fixes the point
  have hstab : ∀ {δ δ' : Δ}, c δ = c δ' → (δ' * δ⁻¹).1 • η = η := fun {δ δ'} h => by
    have h' : δ.1⁻¹ • η = δ'.1⁻¹ • η := congrArg Subtype.val h
    show (δ'.1 * δ.1⁻¹) • η = η
    rw [mul_smul, h', smul_inv_smul]
  have hfix : ∀ δ : Δ, δ.1 • η = η → ∀ t : ℂ, ∃ A ∈ frameGroup Δ (g₀ * translationMatrix t),
      A 1 0 = 0 ∧ ∀ p, (g₀ * translationMatrix t)⁻¹ • δ.1 p =
        A • (g₀ * translationMatrix t)⁻¹ • p := by
    intro δ hδ t
    obtain ⟨B, hB⟩ := hlift δ
    set g := g₀ * translationMatrix t with hg
    refine ⟨g⁻¹ * B * g, ?_, ?_, fun p => by
      rw [← hB, toIsometryEquiv_apply, mul_smul, mul_smul, smul_inv_smul]⟩
    · rw [mem_frameGroup, show g * (g⁻¹ * B * g) * g⁻¹ = B by group, hB]
      exact δ.2
    have htop : toIsometryEquiv g • IdealSphere.top = η := by
      rw [hg, map_mul, mul_smul, show toIsometryEquiv (translationMatrix t) • IdealSphere.top =
        IdealSphere.top from toIsometryEquiv_smul_top (by simp [translationMatrix_coe]), hg₀]
    refine apply_one_zero_eq_zero_of_smul_top ?_
    rw [map_mul, map_mul, map_inv, hB, mul_smul, mul_smul, htop, hδ, ← htop, inv_smul_smul]
  -- a set of large measure that each class meets at most once
  suffices key : ∃ (g : SL(2, ℂ)) (r : ℝ), 0 < r ∧ ∀ δ : Δ, δ.1 • η = η →
      ∀ p, g⁻¹ • p ∈ cuspBox 1 (1 + r) 0 r 0 \ cuspBox 1 (1 + r) 0 r r →
        g⁻¹ • δ.1 p ∈ cuspBox 1 (1 + r) 0 r 0 \ cuspBox 1 (1 + r) 0 r r → δ = 1 by
    obtain ⟨g, r, hr, hone⟩ := key
    obtain ⟨ε, hε, hlt⟩ := exists_lt_measure_box hr
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top (Fintype.card S)) hsf)
    have hb := (isClosed_cuspBox 1 (1 + r) 0 r ε).measurableSet.diff
      (isClosed_cuspBox 1 (1 + r) 0 r r).measurableSet
    have hsub : cuspBox 1 (1 + r) 0 r ε \ cuspBox 1 (1 + r) 0 r r ⊆
        cuspBox 1 (1 + r) 0 r 0 \ cuspBox 1 (1 + r) 0 r r :=
      sdiff_subset_sdiff_left fun x hx => ⟨hx.1, hx.2.1, hε.le.trans hx.2.2⟩
    have hmp := measurePreserving_smul g⁻¹
    refine hlt.not_ge (le_trans (le_of_eq (hmp.measure_preimage hb.nullMeasurableSet).symm) ?_)
    refine hΔ.measure_le_card_mul hs (hb.preimage hmp.measurable) c fun x δ δ' h h' he => ?_
    refine (mul_inv_eq_one.1 (hone (δ' * δ⁻¹) (hstab he) (δ.1 x) (hsub h) ?_)).symm
    show g⁻¹ • (δ'.1 * δ.1⁻¹) (δ.1 x) ∈ _
    rw [IsometryEquiv.mul_apply, IsometryEquiv.inv_apply_self]
    exact hsub h'
  by_cases hall : ∀ A ∈ frameGroup Δ g₀, A 1 0 = 0 → Complex.normSq (A 1 1) = 1
  · -- all elements that fix the point are translations
    obtain ⟨r, hr, hsep⟩ := hΔ.exists_pos_of_translation g₀
    refine ⟨g₀, r / 3, by positivity, fun δ hδ p hp hδp => ?_⟩
    obtain ⟨A, hA, h10, hAp⟩ := hfix δ hδ 0
    have h0 : g₀ * translationMatrix 0 = g₀ := by
      rw [show translationMatrix 0 = 1 by
        ext i j; fin_cases i <;> fin_cases j <;> simp [translationMatrix_coe], mul_one]
    rw [h0] at hA hAp
    have htr := hΔ.smul_eq_translation hA h10 (hall A hA h10)
    refine hsep δ (A 0 1 / A 1 1) ?_ fun q => by rw [hAp]; exact htr _
    obtain ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩, -⟩ := hp.1
    obtain ⟨⟨hu0, hu1⟩, ⟨hv0, hv1⟩, -⟩ := hδp.1
    rw [hAp, (htr _).1] at hu0 hu1 hv0 hv1
    simp only [Complex.add_re, Complex.add_im] at hu0 hu1 hv0 hv1
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    have e1 : |(A 0 1 / A 1 1).re| ≤ r / 3 := abs_le.2 ⟨by linarith, by linarith⟩
    have e2 : |(A 0 1 / A 1 1).im| ≤ r / 3 := abs_le.2 ⟨by linarith, by linarith⟩
    linarith
  -- in a suitable frame all elements that fix the point are diagonal
  push Not at hall
  obtain ⟨A₁, hA₁, h10, hn⟩ := hall
  have hdet := A₁.det_coe
  rw [Matrix.det_fin_two, h10, mul_zero, sub_zero] at hdet
  have h00 : A₁ 0 0 ≠ 0 := left_ne_zero_of_mul (hdet.trans_ne one_ne_zero)
  set a : ℂˣ := Units.mk0 _ h00
  have hd := eq_inv_of_mul_eq_one_right hdet
  have ha : Complex.normSq a ≠ 1 := fun h1 => hn (by
    rw [hd, map_inv₀, show Complex.normSq (A₁ 0 0) = 1 from h1, inv_one])
  have hne : A₁ 1 1 - A₁ 0 0 ≠ 0 := fun h1 => ha (by
    rw [sub_eq_zero.1 h1] at hdet
    have := congrArg Complex.normSq hdet
    rw [map_mul, map_one] at this
    exact (mul_self_eq_one_iff.1 this).resolve_right fun h2 => by
      linarith [Complex.normSq_nonneg (A₁ 0 0)])
  set t := A₁ 0 1 / (A₁ 1 1 - A₁ 0 0)
  set g := g₀ * translationMatrix t with hg
  have hD : dilationMatrix a ∈ frameGroup Δ g := by
    have ht : t * A₁ 1 1 = A₁ 0 0 * t + A₁ 0 1 := by
      linear_combination div_mul_cancel₀ (A₁ 0 1) hne
    have e : translationMatrix t * dilationMatrix a = A₁ * translationMatrix t := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.SpecialLinearGroup.coe_mul, dilationMatrix_coe, translationMatrix_coe,
          Matrix.mul_apply, Fin.sum_univ_two, h10, a, ← hd, ht]
    rw [mem_frameGroup, show g * dilationMatrix a * g⁻¹ =
      g₀ * (translationMatrix t * dilationMatrix a) * (translationMatrix t)⁻¹ * g₀⁻¹ by
        rw [hg]; group, e, show g₀ * (A₁ * translationMatrix t) * (translationMatrix t)⁻¹ * g₀⁻¹ =
      g₀ * A₁ * g₀⁻¹ by group]
    exact hA₁
  obtain ⟨U, hUo, hoU, hU⟩ := hΔ.exists_nhds_disjoint_smul (g • (default : UpperHalfSpace3))
  have hc : Continuous fun u : ℝ => g • (⟨0, Real.exp u, Real.exp_pos u⟩ : UpperHalfSpace3) := by
    have : Continuous fun u : ℝ => (⟨0, Real.exp u, Real.exp_pos u⟩ : UpperHalfSpace3) :=
      continuous_mk continuous_const Real.continuous_exp _
    exact (continuous_const_smul g).comp this
  have h0U : (0 : ℝ) ∈ (fun u : ℝ => g • (⟨0, Real.exp u, Real.exp_pos u⟩ : UpperHalfSpace3)) ⁻¹'
      U := by
    simpa [default] using hoU
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 (hUo.preimage hc) 0 h0U
  set r := min 1 (ρ / 9) with hr
  have hr0 : 0 < r := lt_min one_pos (by positivity)
  refine ⟨g, r, hr0, fun δ hδ p hp hδp => ?_⟩
  obtain ⟨A, hA, hA10, hAp⟩ := hfix δ hδ t
  have hA01 := hΔ.apply_zero_one_eq_zero_of_dilation ha hD hA hA10
  have hsm := triangular_smul hA10
  have hdA := A.det_coe
  rw [Matrix.det_fin_two, hA10, mul_zero, sub_zero] at hdA
  set l : ℝ := (Complex.normSq (A 1 1))⁻¹ with hl
  have h11 : A 1 1 ≠ 0 := right_ne_zero_of_mul (hdA.trans_ne one_ne_zero)
  have hl0 : 0 < l := inv_pos.2 (Complex.normSq_pos.2 h11)
  -- the squared distance to the origin of the plane is multiplied by `l ^ 2`
  set N : UpperHalfSpace3 → ℝ := fun q => Complex.normSq q.base + q.height ^ 2
  have hN : N (A • (g⁻¹ • p)) = l ^ 2 * N (g⁻¹ • p) := by
    simp only [N]
    rw [(hsm _).1, (hsm _).2, hA01, add_zero, map_div₀, map_mul,
      eq_inv_of_mul_eq_one_left hdA, map_inv₀, hl]
    field_simp
  have hbd : ∀ q ∈ cuspBox 1 (1 + r) 0 r 0 \ cuspBox 1 (1 + r) 0 r r, 1 ≤ N q ∧ N q ≤ 1 + 5 * r :=
    fun q ⟨⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩, _⟩, hq⟩ => by
      have ht : q.height < r := not_le.1 fun h => hq ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩, h⟩
      have ht0 := q.height_pos
      have hr1 : r ≤ 1 := min_le_left _ _
      simp only [N, Complex.normSq_apply]
      constructor <;> nlinarith
  have h1 := hbd _ hp
  have h2 := hbd _ hδp
  rw [hAp, hN] at h2
  refine hU δ _ hoU ?_
  have hlast : δ • g • (default : UpperHalfSpace3) =
      g • ⟨0, Real.exp (Real.log l), Real.exp_pos _⟩ := by
    rw [← inv_smul_eq_iff]
    change g⁻¹ • δ.1 (g • (default : UpperHalfSpace3)) = _
    rw [hAp, inv_smul_smul]
    ext1
    · rw [(hsm _).1, hA01]
      simp [default]
    · rw [(hsm _).2]
      show _ = Real.exp _
      rw [Real.exp_log hl0, hl]
      simp [default]
  rw [hlast]
  refine hball (mem_ball_zero_iff.2 ?_)
  have hr9 : r ≤ ρ / 9 := min_le_right _ _
  have hu : l ^ 2 ≤ 1 + 5 * r := by nlinarith [sq_nonneg l]
  have hv : 1 ≤ l ^ 2 * (1 + 5 * r) := le_trans h2.1 (by nlinarith [sq_nonneg l])
  have hlog1 : 2 * Real.log l ≤ 5 * r := by
    rw [show 2 * Real.log l = Real.log (l ^ 2) by rw [Real.log_pow]; norm_num]
    linarith [Real.log_le_sub_one_of_pos (pow_pos hl0 2)]
  have hlog2 : -(5 * r) ≤ 2 * Real.log l := by
    have h5 := Real.log_le_log one_pos hv
    rw [Real.log_one, Real.log_mul (pow_ne_zero _ hl0.ne') (by positivity), Real.log_pow] at h5
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 5 * r by positivity)
    push_cast at h5
    linarith
  rw [Real.norm_eq_abs, abs_lt]
  constructor <;> linarith

/-- Shimizu's lemma: next to the translation by one the lower left entry is zero or at least one
in absolute value. -/
theorem one_le_normSq_of_translation (hΔ : IsUniformizingGroup Δ X) {g A : SL(2, ℂ)}
    (hT : translationMatrix 1 ∈ frameGroup Δ g) (hA : A ∈ frameGroup Δ g) (h10 : A 1 0 ≠ 0) :
    1 ≤ Complex.normSq (A 1 0) := by
  by_contra! hlt
  set c₀ := ‖A 1 0‖
  have hc1 : c₀ < 1 := by
    rw [Complex.normSq_eq_norm_sq] at hlt
    nlinarith [norm_nonneg (A 1 0)]
  let B : ℕ → SL(2, ℂ) := fun n => (fun C => C * translationMatrix 1 * C⁻¹)^[n] A
  have hsucc : ∀ n, B (n + 1) = B n * translationMatrix 1 * (B n)⁻¹ := fun n =>
    Function.iterate_succ_apply' _ _ _
  have hB : ∀ n, B n ∈ frameGroup Δ g := by
    intro n
    induction n with
    | zero => exact hA
    | succ n ih =>
      rw [hsucc]
      exact (frameGroup Δ g).mul_mem ((frameGroup Δ g).mul_mem ih hT)
        ((frameGroup Δ g).inv_mem ih)
  have hrec : ∀ n, B (n + 1) 0 0 = 1 - B n 0 0 * B n 1 0 ∧ B (n + 1) 0 1 = B n 0 0 ^ 2 ∧
      B (n + 1) 1 0 = -B n 1 0 ^ 2 ∧ B (n + 1) 1 1 = 1 + B n 0 0 * B n 1 0 := by
    intro n
    have hd := (B n).det_coe
    rw [Matrix.det_fin_two] at hd
    rw [hsucc]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
        Matrix.adjugate_fin_two, translationMatrix_coe, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination hd
    · ring
    · ring
    · linear_combination hd
  set M := max ‖A 0 0‖ (1 / (1 - c₀))
  have hbound : ∀ n, ‖B n 1 0‖ ≤ c₀ ^ (n + 1) ∧ ‖B n 0 0‖ ≤ M ∧ B n 1 0 ≠ 0 := by
    intro n
    induction n with
    | zero => exact ⟨by rw [pow_one]; exact le_rfl, le_max_left _ _, h10⟩
    | succ n ih =>
      obtain ⟨hc, ha, hne⟩ := ih
      have hM0 : 0 ≤ M := (norm_nonneg _).trans (le_max_left _ _)
      have hcn : c₀ ^ (n + 1) ≤ c₀ :=
        pow_le_of_le_one (norm_nonneg _) hc1.le (Nat.succ_ne_zero n)
      refine ⟨?_, ?_, by rw [(hrec n).2.2.1]; exact neg_ne_zero.2 (pow_ne_zero 2 hne)⟩
      · rw [(hrec n).2.2.1, norm_neg, norm_pow]
        calc ‖B n 1 0‖ ^ 2 ≤ (c₀ ^ (n + 1)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hc 2
          _ ≤ c₀ ^ (n + 1 + 1) := by
            rw [← pow_mul]
            exact pow_le_pow_of_le_one (norm_nonneg _) hc1.le (by omega)
      · rw [(hrec n).1]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_one, norm_mul]
        have h1 : ‖B n 0 0‖ * ‖B n 1 0‖ ≤ M * c₀ :=
          mul_le_mul ha (hc.trans hcn) (norm_nonneg _) hM0
        have h2 : 1 ≤ M * (1 - c₀) := by
          rw [← div_le_iff₀ (by linarith)]
          exact le_max_right _ _
        linarith
  have hc0 : Tendsto (fun n => B n 1 0) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => (hbound n).1)
      ((tendsto_add_atTop_iff_nat 1).2 (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hc1))
  have hac : Tendsto (fun n => B n 0 0 * B n 1 0) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) (by simpa using hc0.norm.const_mul M)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hbound n).2.1 (norm_nonneg _)
  have h00 : Tendsto (fun n => B n 0 0) atTop (𝓝 1) :=
    (tendsto_add_atTop_iff_nat 1).1 (by simpa [hrec] using hac.const_sub 1)
  have htend := tendsto_smul_default (A := B) (B := translationMatrix 1) fun i j => by
    refine (tendsto_add_atTop_iff_nat 1).1 ?_
    fin_cases i <;> fin_cases j <;> simp [hrec, translationMatrix_coe]
    · simpa using hac.const_sub 1
    · simpa using h00.pow 2
    · simpa using (hc0.pow 2).neg
    · simpa using hac.const_add 1
  obtain ⟨N, hN⟩ := (hΔ.eventually_smul_eq_of_tendsto hB htend).exists
  have hsign := eq_or_eq_neg_of_toIsometryEquiv_eq
    (IsometryEquiv.ext fun p => hN p : toIsometryEquiv (B (N + 1)) = toIsometryEquiv (B N))
  have hnorm : ‖B (N + 1) 1 0‖ = ‖B N 1 0‖ := by
    rcases hsign with h | h <;> simp [h]
  rw [(hrec N).2.2.1, norm_neg, norm_pow] at hnorm
  have hpos := norm_pos_iff.2 (hbound N).2.2
  have : ‖B N 1 0‖ < 1 :=
    ((hbound N).1.trans (pow_le_of_le_one (norm_nonneg _) hc1.le (Nat.succ_ne_zero N))).trans_lt hc1
  nlinarith

/-- Next to the translation by one an element that keeps a point above height one above it is a
translation. -/
theorem smul_eq_translation_of_one_lt (hΔ : IsUniformizingGroup Δ X) {g A : SL(2, ℂ)}
    (hT : translationMatrix 1 ∈ frameGroup Δ g) (hA : A ∈ frameGroup Δ g) {q : UpperHalfSpace3}
    (h1 : 1 < q.height) (h2 : 1 < (A • q).height) :
    ∀ p : UpperHalfSpace3,
      (A • p).base = p.base + A 0 1 / A 1 1 ∧ (A • p).height = p.height := by
  have h10 : A 1 0 = 0 := by
    by_contra h
    have h3 := height_smul_mul_le A q
    have h4 : q.height ≤ Complex.normSq (A 1 0) * q.height :=
      le_mul_of_one_le_left q.height_pos.le (hΔ.one_le_normSq_of_translation hT hA h)
    nlinarith
  refine hΔ.smul_eq_translation hA h10 (by_contra fun hn => ?_)
  have hdet := A.det_coe
  rw [Matrix.det_fin_two, h10, mul_zero, sub_zero] at hdet
  have h00 : A 0 0 ≠ 0 := left_ne_zero_of_mul (hdet.trans_ne one_ne_zero)
  have hd := eq_inv_of_mul_eq_one_right hdet
  set a : ℂˣ := Units.mk0 _ h00
  have ha : Complex.normSq a ≠ 1 := fun h => hn (by
    rw [hd, map_inv₀, show Complex.normSq (A 0 0) = 1 from h, inv_one])
  have hne : A 1 1 - A 0 0 ≠ 0 := fun h => ha (by
    rw [sub_eq_zero.1 h] at hdet
    have := congrArg Complex.normSq hdet
    rw [map_mul, map_one] at this
    exact (mul_self_eq_one_iff.1 this).resolve_right fun h' => by
      linarith [Complex.normSq_nonneg (A 0 0)])
  set t := A 0 1 / (A 1 1 - A 0 0)
  have ht : t * A 1 1 = A 0 0 * t + A 0 1 := by
    linear_combination div_mul_cancel₀ (A 0 1) hne
  have e : translationMatrix t * dilationMatrix a = A * translationMatrix t := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.SpecialLinearGroup.coe_mul, dilationMatrix_coe, translationMatrix_coe,
        Matrix.mul_apply, Fin.sum_univ_two, h10, a, ← hd, ht]
  have hD : dilationMatrix a ∈ frameGroup Δ (g * translationMatrix t) := by
    rw [mem_frameGroup, show g * translationMatrix t * dilationMatrix a *
      (g * translationMatrix t)⁻¹ =
        g * (translationMatrix t * dilationMatrix a) * (translationMatrix t)⁻¹ * g⁻¹ by group, e,
      show g * (A * translationMatrix t) * (translationMatrix t)⁻¹ * g⁻¹ = g * A * g⁻¹ by group]
    exact hA
  have hT' : translationMatrix 1 ∈ frameGroup Δ (g * translationMatrix t) := by
    rw [mem_frameGroup, show g * translationMatrix t * translationMatrix 1 *
      (g * translationMatrix t)⁻¹ =
        g * (translationMatrix t * translationMatrix 1) * (translationMatrix t)⁻¹ * g⁻¹ by group,
      ← translationMatrix_add, add_comm, translationMatrix_add, ← mul_assoc g, mul_inv_cancel_right]
    exact hT
  have := hΔ.apply_zero_one_eq_zero_of_dilation ha hD hT' (by simp [translationMatrix_coe])
  simp [translationMatrix_coe] at this

/-- In a group of finite covolume the translations with a common fixed point span a lattice. -/
theorem exists_independent_translation (hΔ : IsUniformizingGroup Δ X)
    (hlift : ∀ δ : Δ, ∃ A : SL(2, ℂ), toIsometryEquiv A = δ.1) {s : Set UpperHalfSpace3}
    (hs : IsFundamentalDomain Δ s hyperbolicMeasure) (hsf : hyperbolicMeasure s ≠ ⊤)
    (g₀ : SL(2, ℂ)) {w : ℂ} (hw : w ≠ 0) (hmem : frameTranslation g₀ w ∈ Δ) :
    ∃ w' : ℂ, LinearIndependent ℝ ![w, w'] ∧ frameTranslation g₀ w' ∈ Δ := by
  obtain ⟨σ, hσ⟩ := IsAlgClosed.exists_pow_nat_eq w (n := 2) two_pos
  have hσ0 : σ ≠ 0 := fun h => hw (by simp [← hσ, h])
  set a : ℂˣ := Units.mk0 σ hσ0
  -- in the frame `g` the translation is by one
  set g := g₀ * dilationMatrix a with hg
  have hconj : ∀ u : ℂ, g * translationMatrix u * g⁻¹ =
      g₀ * translationMatrix (w * u) * g₀⁻¹ := fun u => by
    have : dilationMatrix a * translationMatrix u =
        translationMatrix (w * u) * dilationMatrix a := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.SpecialLinearGroup.coe_mul, dilationMatrix_coe, translationMatrix_coe,
          Matrix.mul_apply, Fin.sum_univ_two, a, ← hσ]
      field_simp
    rw [hg, show g₀ * dilationMatrix a * translationMatrix u * (g₀ * dilationMatrix a)⁻¹ =
      g₀ * (dilationMatrix a * translationMatrix u) * (dilationMatrix a)⁻¹ * g₀⁻¹ by group, this]
    group
  have hT : translationMatrix 1 ∈ frameGroup Δ g := by
    rw [mem_frameGroup, hconj, mul_one]; exact hmem
  by_contra! hno
  obtain ⟨r, hr, hsep⟩ := hΔ.exists_pos_of_translation g
  set η := r / 2
  have hη : 0 < η := by positivity
  obtain ⟨L, hL⟩ := exists_nat_gt ((hyperbolicMeasure s).toReal * 8 / η)
  have hb := (isClosed_cuspBox 0 η 0 (L : ℝ) 2).measurableSet
  have hmp := measurePreserving_smul g⁻¹
  have hle := hΔ.measure_le_card_mul hs (hb.preimage hmp.measurable) (fun _ => ())
    fun x δ δ' h h' _ => ?_
  · rw [hmp.measure_preimage hb.nullMeasurableSet, hyperbolicMeasure_cuspBox two_pos,
      Fintype.card_unit, Nat.cast_one, one_mul, sub_zero, sub_zero, ← ENNReal.ofReal_mul hη.le,
      ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_iff_le_toReal hsf] at hle
    rw [div_lt_iff₀ hη] at hL
    nlinarith
  refine (mul_inv_eq_one.1 ?_).symm
  obtain ⟨A, hA, hAp⟩ := exists_frameGroup hlift g (δ' * δ⁻¹)
  have hmove : A • g⁻¹ • δ • x = g⁻¹ • δ' • x := by
    refine (hAp (δ • x)).symm.trans (congrArg (g⁻¹ • ·) ?_)
    show (δ' * δ⁻¹) • δ • x = δ' • x
    rw [mul_smul, inv_smul_smul]
  obtain ⟨⟨hx0, hx1⟩, -, hh⟩ := h
  obtain ⟨⟨hu0, hu1⟩, -, hh'⟩ := h'
  simp only [toIsometryEquiv_apply] at hx0 hx1 hh hu0 hu1 hh'
  have htr := hΔ.smul_eq_translation_of_one_lt hT hA (q := g⁻¹ • δ • x) (by linarith)
    (by rw [hmove]; linarith)
  set u := A 0 1 / A 1 1
  refine hsep _ u ?_ fun q => by rw [hAp]; exact htr _
  -- the translation is by a real multiple of the first one
  have himem : frameTranslation g₀ (w * u) ∈ Δ := by
    have : frameTranslation g₀ (w * u) = (δ' * δ⁻¹ : Δ).1 := IsometryEquiv.ext fun p => by
      refine MulAction.injective g⁻¹ ?_
      show g⁻¹ • frameTranslation g₀ (w * u) p = g⁻¹ • (δ' * δ⁻¹ : Δ).1 p
      rw [hAp, frameTranslation, ← hconj, toIsometryEquiv_apply, mul_smul, mul_smul, inv_smul_smul]
      ext1
      · rw [translationMatrix_smul_base, (htr _).1]
      · rw [translationMatrix_smul_height, (htr _).2]
    rw [this]; exact (δ' * δ⁻¹).2
  have him : u.im = 0 := by
    by_contra him
    refine hno (w * u) ((LinearIndependent.pair_iff).2 fun α β h => ?_) himem
    have h3 : (α : ℂ) + β * u = 0 := by
      refine mul_left_cancel₀ hw ?_
      rw [mul_zero, ← h, Complex.real_smul, Complex.real_smul]; ring
    have h4 := congrArg Complex.im h3
    simp [him] at h4
    subst h4
    simpa using h3
  have hb := congrArg UpperHalfSpace3.base hmove
  rw [(htr _).1] at hb
  have hre := congrArg Complex.re hb
  rw [Complex.add_re] at hre
  rw [show u = (u.re : ℂ) from Complex.ext rfl (by simp [him]), Complex.norm_real, Real.norm_eq_abs]
  refine lt_of_le_of_lt (abs_le.2 ⟨?_, ?_⟩) (show η < r by simp [η]; linarith)
  · linarith
  · linarith

/-- In a group of finite covolume the part above a great height in the frame of a translation has
small measure modulo the group. -/
theorem exists_high_part_measure_le (hΔ : IsUniformizingGroup Δ X)
    (hlift : ∀ δ : Δ, ∃ A : SL(2, ℂ), toIsometryEquiv A = δ.1) {s : Set UpperHalfSpace3}
    (hs : IsFundamentalDomain Δ s hyperbolicMeasure) (hsf : hyperbolicMeasure s ≠ ⊤)
    (g : SL(2, ℂ)) {w : ℂ} (hw : w ≠ 0) (hmem : frameTranslation g w ∈ Δ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (H : ℝ) (A : Set UpperHalfSpace3), 0 < H ∧ hyperbolicMeasure A ≤ ENNReal.ofReal ε ∧
      ∀ y, H < (g⁻¹ • y).height → ∃ δ : Δ, δ.1 y ∈ A := by
  obtain ⟨v, hli, hv⟩ := hΔ.exists_independent_translation hlift hs hsf g hw hmem
  set R := ‖w‖ + ‖v‖
  have hR : 0 ≤ R := by positivity
  set H := 2 * R ^ 2 / ε + 1 with hH
  have hH1 : 1 ≤ H := le_add_of_nonneg_left (by positivity)
  have hb := (isClosed_cuspBox (-R) R (-R) R H).measurableSet
  refine ⟨H, (fun p => g⁻¹ • p) ⁻¹' cuspBox (-R) R (-R) R H, by linarith, ?_, fun y hy => ?_⟩
  · show hyperbolicMeasure (toIsometryEquiv g⁻¹ ⁻¹' _) ≤ _
    rw [(measurePreserving_smul g⁻¹).measure_preimage hb.nullMeasurableSet,
      hyperbolicMeasure_cuspBox (by linarith), ← ENNReal.ofReal_mul (by linarith),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [inv_mul_le_iff₀ (by positivity)]
    have h1 : 2 * R ^ 2 ≤ H * ε := by
      rw [hH, add_mul, div_mul_cancel₀ _ hε.ne']; linarith
    nlinarith [mul_le_mul_of_nonneg_left (show H ≤ H ^ 2 by nlinarith) hε.le]
  let B := basisOfLinearIndependentOfCardEqFinrank hli (by simp [Complex.finrank_real_complex])
  set z := (g⁻¹ • y).base
  set m := ⌊B.repr z 0⌋
  set n := ⌊B.repr z 1⌋
  have hδ : frameTranslation g (((-m : ℤ) : ℂ) * w + ((-n : ℤ) : ℂ) * v) ∈ Δ := by
    rw [frameTranslation_add]
    exact Δ.mul_mem (Δ.zpow_mem hmem _) (Δ.zpow_mem hv _)
  refine ⟨⟨_, hδ⟩, ?_⟩
  have hbase :
      ‖(g⁻¹ • frameTranslation g (((-m : ℤ) : ℂ) * w + ((-n : ℤ) : ℂ) * v) y).base‖ ≤ R := by
    rw [inv_smul_frameTranslation, translationMatrix_smul_base,
      show z + (((-m : ℤ) : ℂ) * w + ((-n : ℤ) : ℂ) * v) =
        Int.fract (B.repr z 0) • w + Int.fract (B.repr z 1) • v by
        conv_lhs => rw [← B.sum_repr z]
        simp [Fin.sum_univ_two, B, Complex.real_smul, ← Int.self_sub_floor, m, n, z]
        ring]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
      rw [norm_smul, Real.norm_eq_abs, Int.abs_fract] <;>
      exact mul_le_of_le_one_left (norm_nonneg _) (Int.fract_lt_one _).le
  obtain ⟨hre0, hre1⟩ := abs_le.1 ((Complex.abs_re_le_norm _).trans hbase)
  obtain ⟨him0, him1⟩ := abs_le.1 ((Complex.abs_im_le_norm _).trans hbase)
  refine ⟨⟨hre0, hre1⟩, ⟨him0, him1⟩, ?_⟩
  show H ≤ (g⁻¹ • frameTranslation g _ y).height
  rw [inv_smul_frameTranslation, translationMatrix_smul_height]
  exact hy.le

/-- Two commuting Poincaré extensions in a uniformizing group are translations in one frame or
dilations in one frame, one of which moves the heights. -/
theorem exists_commonFrame (hΔ : IsUniformizingGroup Δ X)
    (hlift : ∀ δ : Δ, ∃ A : SL(2, ℂ), toIsometryEquiv A = δ.1) {u v : Δ} (huv : Commute u v) :
    ∃ g : SL(2, ℂ),
      (∃ s t : ℂ, u.1 = frameTranslation g s ∧ v.1 = frameTranslation g t) ∨
      ∃ a b : ℂˣ, (Complex.normSq a ≠ 1 ∨ Complex.normSq b ≠ 1) ∧
        u.1 = toIsometryEquiv (g * dilationMatrix a * g⁻¹) ∧
        v.1 = toIsometryEquiv (g * dilationMatrix b * g⁻¹) := by
  suffices key : ∀ x y : Δ, x ≠ 1 → Commute y x → ∃ g : SL(2, ℂ),
      (∃ s t : ℂ, x.1 = frameTranslation g s ∧ y.1 = frameTranslation g t) ∨
      ∃ a b : ℂˣ, Complex.normSq a ≠ 1 ∧
        x.1 = toIsometryEquiv (g * dilationMatrix a * g⁻¹) ∧
        y.1 = toIsometryEquiv (g * dilationMatrix b * g⁻¹) by
    by_cases hu : u = 1
    · by_cases hv : v = 1
      · have h0 : frameTranslation (1 : SL(2, ℂ)) 0 = 1 :=
          mul_eq_left.1 ((frameTranslation_mul 1 0 0).trans (by rw [add_zero]))
        exact ⟨1, .inl ⟨0, 0, by rw [h0, hu]; rfl, by rw [h0, hv]; rfl⟩⟩
      obtain ⟨g, ⟨s, t, hs, ht⟩ | ⟨a, b, ha, hxa, hyb⟩⟩ := key v u hv huv
      exacts [⟨g, .inl ⟨t, s, ht, hs⟩⟩, ⟨g, .inr ⟨b, a, .inr ha, hyb, hxa⟩⟩]
    · obtain ⟨g, ⟨s, t, hs, ht⟩ | ⟨a, b, ha, hxa, hyb⟩⟩ := key u v hu huv.symm
      exacts [⟨g, .inl ⟨s, t, hs, ht⟩⟩, ⟨g, .inr ⟨a, b, .inl ha, hxa, hyb⟩⟩]
  intro x y hx hyx
  obtain ⟨A, hA⟩ := hlift x
  obtain ⟨B, hB⟩ := hlift y
  obtain ⟨k, hk⟩ := hΔ.exists_conj_eq_normalForm (hA ▸ x.2)
    fun h => hx (Subtype.ext (hA.symm.trans h))
  have hc : Commute (toIsometryEquiv (k * B * k⁻¹))
      (toIsometryEquiv k * toIsometryEquiv A * (toIsometryEquiv k)⁻¹) := by
    rw [map_mul, map_mul, map_inv, hA, hB]
    exact (Commute.conj_iff (toIsometryEquiv k)).2 (hyx.map Δ.subtype)
  have hback : ∀ C D : SL(2, ℂ), toIsometryEquiv (k * C * k⁻¹) = toIsometryEquiv D →
      toIsometryEquiv C = toIsometryEquiv (k⁻¹ * D * k⁻¹⁻¹) := fun C D h => by
    simp only [map_mul, map_inv] at h ⊢
    rw [← h]
    group
  refine ⟨k⁻¹, ?_⟩
  rcases hk with ⟨a, ha, hk⟩ | hk
  · rw [hk] at hc
    obtain ⟨b, hb⟩ := exists_eq_dilationMatrix_of_commute ha hc
    exact .inr ⟨a, b, ha, hA ▸ hback A _ (by rw [map_mul, map_mul, map_inv, hk]),
      hB ▸ hback B _ (by rw [hb])⟩
  · rw [hk] at hc
    obtain ⟨w, hw⟩ := exists_eq_translationMatrix_of_commute hc
    exact .inl ⟨1, w, hA ▸ hback A _ (by rw [map_mul, map_mul, map_inv, hk]),
      hB ▸ hback B _ hw⟩

/-- Commuting elements of a group of Poincaré extensions that acts freely and properly
discontinuously are trivial, are dependent and share an axis, or are translations in one frame. -/
theorem commuting_pair_cases_of_lift (hΔ : IsUniformizingGroup Δ X)
    (hlift : ∀ δ : Δ, ∃ A : SL(2, ℂ), toIsometryEquiv A = δ.1) {u v : Δ} (huv : Commute u v) :
    (u = 1 ∧ v = 1) ∨
      ((∃ m n : ℤ, (m, n) ≠ (0, 0) ∧ u ^ m * v ^ n = 1) ∧
        ∃ (m n : ℤ) (l₁ l₂ : IdealSphere) (c : ℝ), l₁ ≠ l₂ ∧ 1 < c ∧
          formAction (u ^ m * v ^ n).1 l₁.1 = c • l₁.1 ∧
          formAction (u ^ m * v ^ n).1 l₂.1 = c⁻¹ • l₂.1 ∧
          u.1 • l₁ = l₁ ∧ u.1 • l₂ = l₂ ∧ v.1 • l₁ = l₁ ∧ v.1 • l₂ = l₂) ∨
      ∃ (g : SL(2, ℂ)) (w₁ w₂ : ℂ), (w₁ ≠ 0 ∨ w₂ ≠ 0) ∧
        u.1 = frameTranslation g w₁ ∧ v.1 = frameTranslation g w₂ := by
  by_cases h : u = 1 ∧ v = 1
  · exact Or.inl h
  obtain ⟨g, ⟨s, t, hs, ht⟩ | ⟨a, b, hab, ha, hb⟩⟩ := hΔ.exists_commonFrame hlift huv
  · refine .inr (.inr ⟨g, s, t, ?_, hs, ht⟩)
    by_contra! h0
    have hone : frameTranslation g 0 = 1 :=
      mul_eq_left.1 ((frameTranslation_mul g 0 0).trans (by rw [add_zero]))
    exact h ⟨Subtype.ext (by rw [hs, h0.1, hone]; rfl), Subtype.ext (by rw [ht, h0.2, hone]; rfl)⟩
  refine .inr (.inl ?_)
  set l₁ := toIsometryEquiv g • IdealSphere.top
  set l₂ := toIsometryEquiv g • idealOrigin
  have key : ∀ (z : Δ) (d : ℂˣ), z.1 = toIsometryEquiv (g * dilationMatrix d * g⁻¹) →
      (formAction z.1 l₁.1 = Complex.normSq d • l₁.1 ∧
        formAction z.1 l₂.1 = (Complex.normSq d)⁻¹ • l₂.1) ∧ z.1 • l₁ = l₁ ∧ z.1 • l₂ = l₂ :=
    fun z d hd => by
      have hc : toIsometryEquiv g * toIsometryEquiv (dilationMatrix d) =
          z.1 * toIsometryEquiv g := by
        rw [hd, ← map_mul, ← map_mul, inv_mul_cancel_right]
      have h1 : formAction z.1 l₁.1 = Complex.normSq d • l₁.1 :=
        formAction_smul_of_semiconj hc (formAction_dilationMatrix d).1
      have h2 : formAction z.1 l₂.1 = (Complex.normSq d)⁻¹ • l₂.1 :=
        formAction_smul_of_semiconj hc (formAction_dilationMatrix d).2
      have hpos : 0 < Complex.normSq d := Complex.normSq_pos.2 d.ne_zero
      exact ⟨⟨h1, h2⟩, (smul_eq_iff_exists_formAction_eq _ _).2 ⟨_, hpos, h1⟩,
        (smul_eq_iff_exists_formAction_eq _ _).2 ⟨_, inv_pos.2 hpos, h2⟩⟩
  refine ⟨?_, ?_⟩
  · -- squared trace four and a dilation that moves heights exclude each other
    by_contra! hind
    obtain ⟨Au, hAu⟩ := hlift u
    obtain ⟨Av, hAv⟩ := hlift v
    have htr := hΔ.trace_sq_eq_four_of_commute (hAu ▸ u.2) (hAv ▸ v.2)
      (by rw [hAu, hAv]; exact huv.map Δ.subtype) fun m n he => by
        rw [hAu, hAv, ← SubgroupClass.coe_zpow, ← SubgroupClass.coe_zpow] at he
        by_contra hne
        refine hind m (-n) (by simpa using hne) ?_
        rw [_root_.zpow_neg, Subtype.ext he, mul_inv_cancel]
    refine hind 1 0 (by simp) ?_
    rw [zpow_one, zpow_zero, mul_one]
    rw [← hAu] at ha
    have htr' : ((dilationMatrix a : SL(2, ℂ)) 0 0 + dilationMatrix a 1 1) ^ 2 = 4 := by
      have hs : Matrix.trace (g * dilationMatrix a * g⁻¹ : SL(2, ℂ)).1 =
          Matrix.trace (dilationMatrix a : SL(2, ℂ)).1 := by
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
          ← Matrix.SpecialLinearGroup.coe_mul, ← mul_assoc, inv_mul_cancel, one_mul]
      rw [Matrix.trace_fin_two, Matrix.trace_fin_two] at hs
      rw [← hs]
      rcases eq_or_eq_neg_of_toIsometryEquiv_eq ha.symm with h1 | h1
      · rw [h1, htr]
      · rw [h1]
        simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply]
        rw [← htr]; ring
    have hb1 : (a : ℂ) * a = 1 := by
      simp [dilationMatrix_coe] at htr'
      field_simp at htr'
      have : ((a : ℂ) * a - 1) ^ 2 = 0 := by linear_combination htr'
      exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
    have hone : toIsometryEquiv (dilationMatrix a) = 1 := IsometryEquiv.ext fun p => by
      change dilationMatrix a • p = p
      rcases mul_self_eq_one_iff.1 hb1 with h1 | h1 <;>
        ext1 <;> simp [dilationMatrix_smul_base, dilationMatrix_smul_height, h1]
    refine Subtype.ext (hAu.symm.trans (ha.trans ?_))
    rw [map_mul, map_mul, hone, mul_one, ← map_mul, mul_inv_cancel, map_one]
    rfl
  have hne : l₁ ≠ l₂ := fun h' => top_ne_idealOrigin (MulAction.injective _ h')
  obtain ⟨⟨⟨hu₁, hu₂⟩, fu⟩, ⟨⟨hv₁, hv₂⟩, fv⟩⟩ := And.intro (key u a ha) (key v b hb)
  have pick : ∀ (m n : ℤ) (d : ℂˣ), Complex.normSq d ≠ 1 →
      formAction (u ^ m * v ^ n).1 l₁.1 = Complex.normSq d • l₁.1 →
      formAction (u ^ m * v ^ n).1 l₂.1 = (Complex.normSq d)⁻¹ • l₂.1 →
      ∃ (m n : ℤ) (l₁ l₂ : IdealSphere) (c : ℝ), l₁ ≠ l₂ ∧ 1 < c ∧
        formAction (u ^ m * v ^ n).1 l₁.1 = c • l₁.1 ∧
        formAction (u ^ m * v ^ n).1 l₂.1 = c⁻¹ • l₂.1 ∧
        u.1 • l₁ = l₁ ∧ u.1 • l₂ = l₂ ∧ v.1 • l₁ = l₁ ∧ v.1 • l₂ = l₂ := fun m n d hd h1 h2 => by
    rcases lt_or_gt_of_ne hd with hlt | hgt
    · exact ⟨m, n, l₂, l₁, _, hne.symm,
        one_lt_inv_iff₀.2 ⟨Complex.normSq_pos.2 d.ne_zero, hlt⟩, h2, by rw [inv_inv]; exact h1,
        fu.2, fu.1, fv.2, fv.1⟩
    · exact ⟨m, n, l₁, l₂, _, hne, hgt, h1, h2, fu.1, fu.2, fv.1, fv.2⟩
  rcases hab with hd | hd
  · exact pick 1 0 a hd (by simpa using hu₁) (by simpa using hu₂)
  · exact pick 0 1 b hd (by simpa using hv₁) (by simpa using hv₂)

end IsUniformizingGroup

end Canon

end
