/-
A uniform bound of the curvature of standard solutions before time one.
-/
import Canon.Lemmas.Riemannian.Coordinate.CurvatureSquare
import Canon.Lemmas.Riemannian.Coordinate.Evolution
import Canon.Lemmas.Riemannian.Coordinate.Frame
import Canon.Lemmas.Riemannian.Surgery.Existence.DerivativeControl
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.Basic
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.MetricDecrease

/-!
# The curvature of standard solutions is bounded before the end

For a family of standard solutions with `|∂R| ≤ C R²` at high curvature, with `R ≤ Q` far out at
each time up to `θ` before which the curvature is bounded, and with curvature bounded at bounded
distance, the scalar curvature is bounded uniformly up to `θ`. The step in time is `1 / (2 C Q)`,
so finitely many steps suffice: far out the derivative bound carries the bound forward, and as the
metrics decrease every point of a fixed ball of coordinates stays at bounded distance from there.

* `Riemannian.IsStandardSolution.exists_uniform_scal_le`: the bound.
-/

open scoped ContDiff Topology
open Set

namespace Riemannian.IsStandardSolution

variable {n : ℕ} {ι : Type*}
  {G : ι → ℝ → Coord.Space n → Coord.Space n →L[ℝ] Coord.Space n →L[ℝ] ℝ} {T : ι → ℝ}
  {θ C₀ Q₀ Q : ℝ}

/-- **The uniform upper bound.** `hderiv` is the derivative bound at high curvature, `hfar` the
bound far out, `hdist` the boundedness of the curvature at bounded distance, along segments. -/
theorem exists_uniform_scal_le [NeZero n] (h : ∀ i, IsStandardSolution (G i) (T i))
    (hC₀ : 0 < C₀) (hQ : 0 < Q) (hQ₀ : Q₀ ≤ Q)
    (hderiv : ∀ i, ∀ t ∈ Ioo 0 (T i), ∀ y, Q₀ < Coord.scal (G i t) y → ∀ d,
      HasDerivAt (fun s => Coord.scal (G i s) y) d t → |d| ≤ C₀ * Coord.scal (G i t) y ^ 2)
    (hfar : ∀ K, ∀ t₀ ∈ Icc 0 θ, ∃ D, ∀ i, t₀ < T i →
      (∀ t ∈ Icc 0 t₀, ∀ y, Coord.scal (G i t) y ≤ K) →
      ∀ y, D ≤ ‖y‖ → Coord.scal (G i t₀) y ≤ Q)
    (hdist : ∀ L, ∃ Φ, ∀ i, ∀ t ∈ Ico 0 (T i), t ≤ θ → ∀ x y : Coord.Space n,
      Coord.scal (G i t) x ≤ 2 * Q →
      (∀ s ∈ Icc (0 : ℝ) 1, G i t (x + s • (y - x)) (y - x) (y - x) ≤ L) →
      Coord.scal (G i t) y ≤ Φ) :
    ∃ K, ∀ i, ∀ t ∈ Ico 0 (T i), t ≤ θ → ∀ y, Coord.scal (G i t) y ≤ K := by
  set δ : ℝ := 1 / (2 * C₀ * Q) with hδ
  have hδ0 : 0 < δ := by positivity
  suffices key : ∀ m : ℕ, ∃ K, ∀ i, ∀ t ∈ Ico 0 (T i), t ≤ θ → t ≤ m * δ →
      ∀ y, Coord.scal (G i t) y ≤ K by
    obtain ⟨m, hm⟩ := exists_nat_ge (θ / δ)
    obtain ⟨K, hK⟩ := key m
    exact ⟨K, fun i t ht htθ => hK i t ht htθ (htθ.trans ((div_le_iff₀ hδ0).1 hm))⟩
  intro m
  induction m with
  | zero =>
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
    · exact ⟨0, fun i => isEmptyElim i⟩
    -- at time zero every solution is the cap, bounded by the derivative bounds of one of them
    obtain ⟨C, hC⟩ := (h i₀).bounded 0 (h i₀).pos 0
    refine ⟨(n : ℝ) ^ 2 * √C, fun i t ht _ ht0 y => ?_⟩
    obtain rfl : t = 0 := le_antisymm (by simpa using ht0) ht.1
    rw [(h i).initial, ← (h i₀).initial]
    refine (le_abs_self _).trans ((Coord.abs_scal_le ((h i₀).isFlowOn.isMetricOn 0)
      (mem_univ y)).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)))
    rw [Coord.curvatureNormSq_eq_derivSq_zero ((h i₀).isFlowOn.isMetricOn 0) (mem_univ y)]
    exact hC 0 (left_mem_Icc.2 le_rfl) y
  | succ m ih =>
    obtain ⟨K, hK⟩ := ih
    rcases lt_or_ge θ (m * δ) with hθm | hθm
    · exact ⟨K, fun i t ht htθ _ => hK i t ht htθ (htθ.trans hθm.le)⟩
    obtain ⟨D₀, hD⟩ := hfar K (m * δ) ⟨by positivity, hθm⟩
    set D : ℝ := max D₀ 0 with hDdef
    set x : Coord.Space n := D • Coord.vec (0 : Fin n) with hx
    have hxn : ‖x‖ = D := by simp [hx, norm_smul, Coord.vec, hDdef]
    have hcap : ContinuousOn
        (fun p : ℝ × Coord.Space n =>
          StandardCap.capCoord (x + p.1 • (p.2 - x)) (p.2 - x) (p.2 - x))
        (Icc 0 1 ×ˢ Metric.closedBall 0 D) := by
      have hc : Continuous (StandardCap.capCoord (E := Coord.Space n)) :=
        continuousOn_univ.1 StandardCap.isMetricOn_capCoord.contDiffOn.continuousOn
      exact (((hc.comp (continuous_const.add (continuous_fst.smul
        (continuous_snd.sub continuous_const)))).clm_apply
          (continuous_snd.sub continuous_const)).clm_apply
            (continuous_snd.sub continuous_const)).continuousOn
    obtain ⟨L, hL⟩ := (isCompact_Icc.prod (isCompact_closedBall _ _)).bddAbove_image hcap
    obtain ⟨Φ, hΦ⟩ := hdist L
    refine ⟨max K (max (2 * Q) Φ), fun i t ht htθ htm y => ?_⟩
    rcases le_or_gt t (m * δ) with hle | hlt
    · exact (hK i t ht htθ hle y).trans (le_max_left _ _)
    set t₀ : ℝ := m * δ with ht₀
    have ht00 : 0 ≤ t₀ := by positivity
    have ht0T : t₀ < T i := hlt.trans ht.2
    have hstep : ∀ z, D ≤ ‖z‖ → Coord.scal (G i t) z ≤ 2 * Q := fun z hz => by
      have hz0 : Coord.scal (G i t₀) z ≤ Q := hD i ht0T
        (fun s hs => hK i s ⟨hs.1, hs.2.trans_lt ht0T⟩ (hs.2.trans (hlt.le.trans htθ)) hs.2)
        z ((le_max_left _ _).trans hz)
      have hIcc : (Icc t₀ t).Nontrivial :=
        nontrivial_of_mem_mem_ne (left_mem_Icc.2 hlt.le) (right_mem_Icc.2 hlt.le) hlt.ne
      have hsub : Icc t₀ t ⊆ Ico 0 (T i) := fun s hs => ⟨ht00.trans hs.1, hs.2.trans_lt ht.2⟩
      have hIco : (Ico 0 (T i)).Nontrivial :=
        hIcc.mono hsub
      have hd : ∀ s ∈ Ico 0 (T i), HasDerivWithinAt (fun r => Coord.scal (G i r) z) _
          (Ico 0 (T i)) s := fun s hs =>
        (h i).isFlowOn.hasDerivWithinAt_scal ordConnected_Ico hIco hs (mem_univ z)
      have hsmall : C₀ * Q * |t - t₀| ≤ 1 / 2 := by
        rw [abs_of_nonneg (sub_nonneg.2 hlt.le)]
        have htd : t - t₀ ≤ δ := by
          push_cast at htm
          linarith
        refine (mul_le_mul_of_nonneg_left htd (by positivity)).trans (le_of_eq ?_)
        rw [hδ]
        field_simp
      refine (Surgery.le_div_of_abs_deriv_le_sq (f := fun r => Coord.scal (G i r) z)
        (f' := fun r => Coord.lap (G i r) (Coord.scal (G i r)) z +
          2 * Coord.tensorInner (G i r) (Coord.ric (G i r)) (Coord.ric (G i r)) z)
        ordConnected_Icc hC₀.le hQ (fun s hs => ((hd s (hsub hs)).continuousWithinAt).mono hsub)
        (fun s hs hsQ => ?_) (left_mem_Icc.2 hlt.le) (right_mem_Icc.2 hlt.le) hz0
        (hsmall.trans_lt (by norm_num))).trans ?_
      · rw [interior_Icc] at hs
        have hs' : s ∈ Ioo 0 (T i) := ⟨ht00.trans_lt hs.1, hs.2.trans ht.2⟩
        have hat := (hd s (Ioo_subset_Ico_self hs')).hasDerivAt (Ico_mem_nhds hs'.1 hs'.2)
        exact ⟨hat, hderiv i s hs' z (hQ₀.trans_lt hsQ) _ hat⟩
      · rw [div_le_iff₀ (by linarith)]
        nlinarith
    rcases le_or_gt D ‖y‖ with hy | hy
    · exact (hstep y hy).trans ((le_max_left _ _).trans (le_max_right _ _))
    refine (hΦ i t ht htθ x y (hstep x hxn.ge) fun s hs => ?_).trans
      ((le_max_right _ _).trans (le_max_right _ _))
    refine ((h i).isFlowOn_Icc ht.2).apply_le_apply (mem_univ _)
      (fun r hr => (h i).nonneg r ⟨hr.1, hr.2.trans_lt ht.2⟩ _) (left_mem_Icc.2 ht.1)
      (right_mem_Icc.2 ht.1) ht.1 _ |>.trans ?_
    rw [(h i).initial]
    exact hL ⟨(s, y), ⟨hs, by simpa using hy.le⟩, rfl⟩

end Riemannian.IsStandardSolution
