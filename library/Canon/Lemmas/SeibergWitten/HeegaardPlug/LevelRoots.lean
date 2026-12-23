/-
Roots of the polynomials that describe limits of solutions near the short orbit of a plug.
-/
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LevelSequence
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Roots of the polynomials of a limit

Near the short orbit the limits of solutions that leave a generator of a Heegaard diagram are given
by monic polynomials in the exponential of the complex time. Their roots are bounded and depend
continuously on the parameter.

## Main results

* `SeibergWitten.HeegaardPlug.exists_isPreconnected_eval_ne_zero`: paths on which a polynomial in
  the exponential of the complex time is not zero.
* `SeibergWitten.HeegaardPlug.HasPolynomials.exists_forall_eval_ne_zero`: the roots are bounded.
* `SeibergWitten.HeegaardPlug.HasPolynomials.exists_tubeMap_eq`: points near the short orbit that
  are not in the limit.
-/

open Complex Filter Manifold Metric Set Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The exponential function takes each value only once in a strip of height at most the period. -/
theorem injOn_exp_div {T a b : ℝ} (hT : 0 < T) (hab : b - a ≤ T) :
    InjOn (fun σ : ℂ => exp (2 * π * σ / T)) (im ⁻¹' Ico a b) := by
  intro σ hσ σ' hσ' h
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h
  have hT' : (T : ℂ) ≠ 0 := ofReal_ne_zero.2 hT.ne'
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h1 : σ = σ' + n * T * I := by
    field_simp at hn
    linear_combination hn
  have h2 : σ.im = σ'.im + n * T := by simpa using congrArg im h1
  have h3 : |(n : ℝ) * T| < T := by
    rw [abs_lt]
    constructor <;> linarith [hσ.1, hσ.2, hσ'.1, hσ'.2]
  rw [abs_mul, abs_of_pos hT, mul_lt_iff_lt_one_left hT] at h3
  have h4 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h3)
  simpa [h4] using h1

/-- A polynomial in the exponential of the complex time has finitely many zeros in a strip. -/
theorem finite_eval_exp_eq_zero {P : Polynomial ℂ} (hP : P ≠ 0) {T a b : ℝ} (hT : 0 < T)
    (hab : b - a ≤ T) : {σ : ℂ | σ.im ∈ Ioo a b ∧ P.eval (exp (2 * π * σ / T)) = 0}.Finite :=
  Finite.of_finite_image ((P.rootSet_finite ℂ).subset (image_subset_iff.2 fun σ hσ => by
    simpa [Polynomial.mem_rootSet, hP] using hσ.2)) ((injOn_exp_div hT hab).mono fun σ hσ =>
      mem_preimage.2 (Ioo_subset_Ico_self hσ.1))

/-- Two points of a strip are joined by a compact connected set on which a polynomial in the
exponential of the complex time is not zero. -/
theorem exists_isPreconnected_eval_ne_zero {P : Polynomial ℂ} (hP : P ≠ 0) {T a b : ℝ} (hT : 0 < T)
    (hab : b - a ≤ T) {σ₀ σ₁ : ℂ} (h₀ : σ₀.im ∈ Ioo a b) (h₁ : σ₁.im ∈ Ioo a b)
    (h₀P : P.eval (exp (2 * π * σ₀ / T)) ≠ 0) (h₁P : P.eval (exp (2 * π * σ₁ / T)) ≠ 0) :
    ∃ Q : Set ℂ, IsCompact Q ∧ IsPreconnected Q ∧ Q ∈ 𝓝 σ₀ ∧ σ₁ ∈ Q ∧
      ∀ σ ∈ Q, σ.im ∈ Ioo a b ∧ P.eval (exp (2 * π * σ / T)) ≠ 0 := by
  set W : Set ℂ := im ⁻¹' Ioo a b
  have hW : IsOpen W := isOpen_Ioo.preimage continuous_im
  have hWc : Convex ℝ W := (convex_Ioo a b).linear_preimage imLm
  set F : Set ℂ := {σ | σ.im ∈ Ioo a b ∧ P.eval (exp (2 * π * σ / T)) = 0}
  have hF : F.Finite := finite_eval_exp_eq_zero hP hT hab
  have hO : IsOpen (W \ F) := hW.sdiff hF.isClosed
  have hc : IsPreconnected (W \ F) := isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ))
    (Module.one_lt_rank_of_one_lt_finrank (by simp)) hW
      hWc.isPreconnected (fun _ _ => BoundarylessManifold.isInteriorPoint) hF
  have hm₀ : σ₀ ∈ W \ F := ⟨h₀, fun h => h₀P h.2⟩
  have hm₁ : σ₁ ∈ W \ F := ⟨h₁, fun h => h₁P h.2⟩
  have hp := (hO.isConnected_iff_isPathConnected.1 ⟨⟨σ₀, hm₀⟩, hc⟩).joinedIn σ₀ hm₀ σ₁ hm₁
  obtain ⟨r, hr, hrO⟩ := nhds_basis_closedBall.mem_iff.1 (hO.mem_nhds hm₀)
  refine ⟨closedBall σ₀ r ∪ range hp.somePath, (isCompact_closedBall _ _).union
    (isCompact_range hp.somePath.continuous), IsPreconnected.union σ₀ (mem_closedBall_self hr.le)
      ⟨0, hp.somePath.source⟩ (convex_closedBall _ _).isPreconnected
        (isPreconnected_range hp.somePath.continuous), mem_of_superset (closedBall_mem_nhds _ hr)
          subset_union_left, Or.inr ⟨1, hp.somePath.target⟩, fun σ hσ => ?_⟩
  have h : σ ∈ W \ F := hσ.elim (fun h => hrO h) fun ⟨t, ht⟩ => ht ▸ hp.somePath_mem t
  exact ⟨h.1, fun h0 => h.2 ⟨h.1, h0⟩⟩

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  {F : PlugField o ι a b c thin T L} {B E : ℂ → ℂ → ℕ∞} {k : ℕ} {δ : ℝ} {η : ℂ → ℂ} {k₀ : ℂ}
  {f : ℂ → Polynomial ℂ}

/-- The values of the polynomials depend continuously on the parameter and the point. -/
theorem HasPolynomials.continuousOn_eval (h : HasPolynomials F B E k δ η k₀ f) :
    ContinuousOn (fun p : ℂ × ℂ => (f p.1).eval p.2) (ball 0 1 ×ˢ univ) := by
  refine ContinuousOn.congr (f := fun p : ℂ × ℂ =>
    ∑ i ∈ Finset.range (k + 1), (f p.1).coeff i * p.2 ^ i) ?_ fun p hp => ?_
  · exact continuousOn_finsetSum _ fun i _ => ((h.analyticOnNhd_coeff i).continuousOn.comp
      continuousOn_fst fun p hp => hp.1).mul (continuousOn_snd.pow i)
  · exact Polynomial.eval_eq_sum_range' (by rw [(h.monic _ hp.1).2]; exact Nat.lt_succ_self k) _

/-- **The roots** of the polynomials are bounded on compact sets. -/
theorem HasPolynomials.exists_forall_eval_ne_zero (h : HasPolynomials F B E k δ η k₀ f) {U : Set ℂ}
    (hU : IsCompact U) (hU1 : U ⊆ ball 0 1) :
    ∃ R : ℝ, ∀ X ∈ U, ∀ Y : ℂ, R ≤ ‖Y‖ → (f X).eval Y ≠ 0 := by
  choose C hC using fun j =>
    hU.exists_bound_of_continuousOn ((h.analyticOnNhd_coeff j).continuousOn.mono hU1)
  refine ⟨∑ j ∈ Finset.range k, |C j| + 1, fun X hX Y hY h0 => ?_⟩
  obtain ⟨hm, hk⟩ := h.monic X (hU1 hX)
  have h1 := NNReal.coe_lt_coe.2 (Polynomial.IsRoot.norm_lt_cauchyBound hm.ne_zero h0)
  refine absurd h1 (not_lt.2 (le_trans ?_ hY))
  rw [Polynomial.cauchyBound, hm.leadingCoeff, hk, nnnorm_one, div_one, NNReal.coe_add,
    NNReal.coe_one, add_le_add_iff_right]
  have h2 : ((Finset.range k).sup fun j => ‖(f X).coeff j‖₊) ≤
      ∑ j ∈ Finset.range k, ‖C j‖₊ := Finset.sup_le fun j hj =>
    ((hC j X hX).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun j => ‖C j‖₊) (fun _ _ => zero_le) hj)
  have h3 := NNReal.coe_le_coe.2 h2
  rw [NNReal.coe_sum] at h3
  exact h3

/-- If the polynomial at the origin has no root in a compact set, then those nearby have none. -/
theorem HasPolynomials.eventually_eval_ne_zero (h : HasPolynomials F B E k δ η k₀ f) {V : Set ℂ}
    (hV : IsCompact V) (h0 : ∀ Y ∈ V, (f 0).eval Y ≠ 0) :
    ∀ᶠ X in 𝓝 (0 : ℂ), ∀ Y ∈ V, (f X).eval Y ≠ 0 := by
  refine hV.eventually_forall_of_forall_eventually fun Y hY => ?_
  have h1 : ball (0 : ℂ) 1 ×ˢ univ ∈ 𝓝 ((0 : ℂ), Y) :=
    prod_mem_nhds (ball_mem_nhds _ one_pos) univ_mem
  exact (h.continuousOn_eval.continuousAt h1).eventually_ne (h0 Y hY)

/-- The limit does not contain the points near the short orbit at which the polynomials do not
vanish. -/
theorem HasPolynomials.exists_tubeMap_eq (h : HasPolynomials F B E k δ η k₀ f) {s : ℝ} (hs : 0 < s)
    {x : M} (hx : x ∈ F.short.image (F.short.radius / 2))
    (hf : ∀ X : ℂ, ‖X‖ = Real.exp (-(2 * π * s)) →
      (f X).eval (exp (2 * π * s / T) * F.winding x) ≠ 0) :
    ∃ q : ℂ × ℂ, ‖q.2‖ < F.short.radius / 2 ∧ F.tubeMap q = (s, x) ∧ E q.1 q.2 = 0 := by
  obtain ⟨⟨t, w⟩, hw, rfl⟩ := hx
  have hr := F.short.radius_pos
  set Z : ℂ := s + t * I
  set w' : ℂ := exp (-(t * F.short.rotation 0) * I) * w
  have hw' : ‖w'‖ = ‖w‖ := by
    have : ‖exp (-(t * F.short.rotation 0) * I)‖ = 1 := by
      exact_mod_cast norm_exp_ofReal_mul_I (-(t * F.short.rotation 0))
    rw [norm_mul, this, one_mul]
  have hZ : F.tubeMap (I * Z, w') = (s, F.short (t, w)) := by
    have h1 : (I * Z).re = -t := by simp [Z]
    have h2 : (I * Z).im = s := by simp [Z]
    have h3 : exp (-((-t : ℝ) * F.short.rotation 0) * I) * w' = w := by
      rw [← mul_assoc, ← exp_add]
      simp
    rw [PlugField.tubeMap, h1, h2, neg_neg]
    exact congrArg (fun w => (s, F.short (t, w))) h3
  refine ⟨(I * Z, w'), hw'.trans_lt hw, hZ, ?_⟩
  have hZs : Z.re = s := by simp [Z]
  have h1 := h.winding_tubeMap Z w' (hw'.trans_lt (hw.trans (half_lt_self hr)))
  rw [hZ, hZs] at h1
  rw [h.short_eq Z w' (hs.trans_eq hZs.symm) (hw'.trans_lt hw)]
  refine analyticOrderAt_eq_zero.2 (Or.inr ?_)
  rw [← h1]
  refine hf _ ?_
  rw [norm_exp]
  congr 1
  simp [Z]

end SeibergWitten.HeegaardPlug
