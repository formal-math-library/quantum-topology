import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Topology.UnitInterval

/-!
# A second vector carried along a moving first one

A vector independent of the first member of a homotopy of nowhere zero vectors extends to a family
independent of every member: it is projected across the members at times so close that no two
neighbours are perpendicular.

## Main results

* `Canon.exists_independent_family`
-/

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace unitInterval

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {X : Type*} [TopologicalSpace X]

/-- The part of `w` across `e`. -/
private def across (e w : E) : E := w - (⟪e, w⟫ / ⟪e, e⟫) • e

private lemma inner_across {e : E} (he : e ≠ 0) (w : E) : ⟪e, across e w⟫ = 0 := by
  rw [across, inner_sub_right, real_inner_smul_right,
    div_mul_cancel₀ _ (inner_self_ne_zero.2 he), sub_self]

private lemma across_of_inner_eq_zero {e w : E} (h : ⟪e, w⟫ = 0) : across e w = w := by
  simp [across, h]

private lemma across_ne_zero {e e' w : E} (he : ⟪e, e'⟫ ≠ 0) (hw : ⟪e, w⟫ = 0) (hw0 : w ≠ 0) :
    across e' w ≠ 0 := fun h => by
  rw [across, sub_eq_zero] at h
  rw [h, real_inner_smul_right, mul_eq_zero] at hw
  exact hw0 (by rw [h, hw.resolve_right he, zero_smul])

/-- The projections across the members at the times `min s (k δ)`. -/
private def chain (a : I → E) (δ : ℝ) (w : E) (s : I) : ℕ → E
  | 0 => across (a 0) w
  | n + 1 => across (a (Set.projIcc 0 1 zero_le_one (min (s : ℝ) ((n + 1) * δ))))
      (chain a δ w s n)

private lemma chain_spec {a : I → E} (ha : ∀ s, a s ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (hclose : ∀ s t : I, |(s : ℝ) - t| ≤ δ → ⟪a s, a t⟫ ≠ 0) {w : E} (hw : across (a 0) w ≠ 0)
    (s : I) : ∀ n : ℕ, ⟪a (Set.projIcc 0 1 zero_le_one (min (s : ℝ) (n * δ))), chain a δ w s n⟫ = 0
      ∧ chain a δ w s n ≠ 0
  | 0 => by
    have h0 : Set.projIcc (0 : ℝ) 1 zero_le_one (min (s : ℝ) ((0 : ℕ) * δ)) = (0 : I) := by
      simp [min_eq_right s.2.1]
    exact ⟨by rw [h0]; exact inner_across (ha 0) w, hw⟩
  | n + 1 => by
    obtain ⟨ih, ih0⟩ := chain_spec ha hδ hclose hw s n
    refine ⟨by push_cast; exact inner_across (ha _) _, across_ne_zero (hclose _ _ ?_) ih ih0⟩
    have hmem : ∀ x : ℝ, 0 ≤ x → min (s : ℝ) x ∈ Icc (0 : ℝ) 1 := fun x hx =>
      ⟨le_min s.2.1 hx, (min_le_left _ _).trans s.2.2⟩
    rw [Set.projIcc_of_mem _ (hmem _ (by positivity)),
      Set.projIcc_of_mem _ (hmem _ (by positivity))]
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _),
      show (n : ℝ) * δ - ((n : ℝ) + 1) * δ = -δ by ring, abs_neg, abs_of_pos hδ]

private lemma chain_stable {a : I → E} (ha : ∀ s, a s ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (hclose : ∀ s t : I, |(s : ℝ) - t| ≤ δ → ⟪a s, a t⟫ ≠ 0) {w : E} (hw : across (a 0) w ≠ 0)
    (s : I) {n N : ℕ} (hn : (s : ℝ) ≤ n * δ) (hN : n ≤ N) :
    chain a δ w s N = chain a δ w s n := by
  induction N, hN using Nat.le_induction with
  | base => rfl
  | succ N hN ih =>
    have h1 : (s : ℝ) ≤ N * δ :=
      hn.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hN) hδ.le)
    rw [← ih]
    refine across_of_inner_eq_zero ?_
    have := (chain_spec ha hδ hclose hw s N).1
    rwa [min_eq_left (by nlinarith : (s : ℝ) ≤ ((N : ℝ) + 1) * δ), ← min_eq_left h1]

/-- A vector independent of the start of a homotopy of nowhere zero vectors extends to a family
independent of all its members. -/
theorem exists_independent_family [NormalSpace X] [ParacompactSpace X] (a : C(I × X, E))
    (ha : ∀ p, a p ≠ 0) (b : C(X, E)) (hb : ∀ x, LinearIndependent ℝ ![a (0, x), b x]) :
    ∃ B : C(I × X, E), (∀ p, LinearIndependent ℝ ![a p, B p]) ∧ ∀ x, B (0, x) = b x := by
  let P : X → ℝ → Prop := fun x c => ∀ s t : I, |(s : ℝ) - t| ≤ c → ⟪a (s, x), a (t, x)⟫ ≠ 0
  obtain ⟨δ, hδ⟩ := exists_continuous_forall_mem_convex_of_local_const
      (t := fun x => {c | 0 < c ∧ P x c})
    (fun x => convex_iff_forall_pos.2 fun u hu v hv p q hp hq hpq => ⟨by
        simp only [smul_eq_mul]
        exact add_pos (mul_pos hp hu.1) (mul_pos hq hv.1),
      fun s t h => by
        rcases le_total u v with huv | huv
        · exact hv.2 s t (h.trans (by
            simp only [smul_eq_mul]; nlinarith [
              mul_le_mul_of_nonneg_left huv hp.le, congrArg (· * v) hpq]))
        · exact hu.2 s t (h.trans (by
            simp only [smul_eq_mul]; nlinarith [
              mul_le_mul_of_nonneg_left huv hq.le, congrArg (· * u) hpq]))⟩)
    fun x => by
      have hev : ∀ᶠ z : X × ℝ in 𝓝 (x, 0), ∀ s ∈ (univ : Set I), ∀ t : I, |(s : ℝ) - t| ≤ z.2 →
          ⟪a (s, z.1), a (t, z.1)⟫ ≠ 0 := by
        refine isCompact_univ.eventually_forall_of_forall_eventually fun s _ => ?_
        have hc : Continuous fun y : (X × I) × I => ⟪a (y.1.2, y.1.1), a (y.2, y.1.1)⟫ := by
          fun_prop
        have h0 : ⟪a (s, x), a (s, x)⟫ ≠ 0 := inner_self_ne_zero.2 (ha _)
        obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1
          ((hc.continuousAt (x := ((x, s), s))).preimage_mem_nhds (isOpen_ne.mem_nhds h0))
        obtain ⟨U₁, hU₁, U₂, hU₂, hUU⟩ := mem_nhds_prod_iff.1 hU
        obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 hV
        have h1 : U₁ ×ˢ Iio (r / 2) ∈ 𝓝 (x, (0 : ℝ)) :=
          prod_mem_nhds hU₁ (Iio_mem_nhds (half_pos hr))
        filter_upwards [prod_mem_nhds h1 (inter_mem hU₂ (Metric.ball_mem_nhds s (half_pos hr)))]
          with z hz t ht
        refine hUV (show ((z.1.1, z.2), t) ∈ U ×ˢ V from ⟨hUU ⟨hz.1.1, hz.2.1⟩, hrV ?_⟩)
        have h2 : |(z.2 : ℝ) - s| < r / 2 := hz.2.2
        have h3 : z.1.2 < r / 2 := hz.1.2
        show |(t : ℝ) - s| < r
        calc |(t : ℝ) - s| ≤ |(t : ℝ) - z.2| + |(z.2 : ℝ) - s| := abs_sub_le _ _ _
          _ < r := by rw [abs_sub_comm (t : ℝ)]; linarith
      obtain ⟨U, hU, W, hW, hUW⟩ := mem_nhds_prod_iff.1 hev
      obtain ⟨c, hcW, hc0⟩ := (Filter.nonempty_of_mem (inter_mem (mem_nhdsWithin_of_mem_nhds hW)
        (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))) :)
      exact ⟨c, Filter.mem_of_superset hU fun y hy => ⟨hc0, fun s t h =>
        hUW (mk_mem_prod hy hcW) s (mem_univ s) t h⟩⟩
  let n : X → ℕ := fun x => ⌈(δ x)⁻¹⌉₊
  have hb0 : ∀ x, across (a (0, x)) (b x) ≠ 0 := fun x h => by
    have := LinearIndependent.pair_iff.1 (hb x)
      (-(⟪a (0, x), b x⟫ / ⟪a (0, x), a (0, x)⟫)) 1 (by rw [← h, across]; module)
    exact one_ne_zero this.2
  let r : X → ℝ := fun x => ⟪a (0, x), b x⟫ / ⟪a (0, x), a (0, x)⟫
  let W : ℕ → I × X → E := fun N p => chain (fun s => a (s, p.2)) (δ p.2) (b p.2) p.1 N
  have hsn : ∀ (s : I) x, (s : ℝ) ≤ n x * δ x := fun s x =>
    s.2.2.trans ((inv_le_iff_one_le_mul₀ (hδ x).1).1 (Nat.le_ceil _))
  have hstable : ∀ (p : I × X) N, n p.2 ≤ N → W N p = W (n p.2) p := fun p N hN =>
    chain_stable (fun s => ha _) (hδ p.2).1 (hδ p.2).2 (hb0 p.2) p.1 (hsn p.1 p.2) hN
  have hWc : ∀ N, Continuous (W N) := fun N => by
    have hacross : ∀ {e w : I × X → E}, Continuous e → Continuous w → (∀ p, e p ≠ 0) →
        Continuous fun p => across (e p) (w p) := fun he hw h0 =>
      hw.sub (((he.inner hw).div (he.inner he) fun p => inner_self_ne_zero.2 (h0 p)).smul he)
    induction N with
    | zero => exact hacross (by fun_prop) (by fun_prop) fun p => ha _
    | succ N ih =>
      refine hacross (e := fun p => a (Set.projIcc 0 1 zero_le_one
        (min (p.1 : ℝ) ((N + 1) * δ p.2)), p.2)) ?_ ih fun p => ha _
      exact a.continuous.comp ((continuous_projIcc.comp (by fun_prop)).prodMk continuous_snd)
  have hB : Continuous fun p : I × X => W (n p.2) p + r p.2 • a p := by
    refine Continuous.add (continuous_iff_continuousAt.2 fun p => ?_) ?_
    · have hev : ∀ᶠ q : I × X in 𝓝 p, n q.2 ≤ n p.2 + 1 := by
        have hc : ContinuousAt (fun q : I × X => (δ q.2)⁻¹) p :=
          (δ.continuous.comp continuous_snd).continuousAt.inv₀ (hδ p.2).1.ne'
        filter_upwards [hc.eventually (Iio_mem_nhds (show (δ p.2)⁻¹ < (n p.2 + 1 : ℕ) by
          push_cast; exact (Nat.le_ceil _).trans_lt (lt_add_one _)))] with q hq
        exact Nat.ceil_le.2 hq.le
      refine ((hWc (n p.2 + 1)).continuousAt).congr ?_
      filter_upwards [hev] with q hq
      exact hstable q _ hq
    · exact ((Continuous.div (by fun_prop) (by fun_prop) fun x => inner_self_ne_zero.2 (ha _) :
        Continuous r).comp continuous_snd).smul a.continuous
  refine ⟨⟨_, hB⟩, fun ⟨s, x⟩ => ?_, fun x => ?_⟩
  · obtain ⟨h1, h2⟩ := chain_spec (fun s => ha (s, x)) (hδ x).1 (hδ x).2 (hb0 x) s (n x)
    rw [min_eq_left (hsn s x), Set.projIcc_val] at h1
    refine LinearIndependent.pair_iff.2 fun u v e => ?_
    have h3 := congrArg (fun y => ⟪W (n x) (s, x), y⟫) e
    simp only [ContinuousMap.coe_mk, inner_add_right, real_inner_smul_right, inner_zero_right,
      real_inner_comm (a (s, x)) (W (n x) (s, x))] at h3
    rw [show ⟪a (s, x), W (n x) (s, x)⟫ = 0 from h1] at h3
    simp only [mul_zero, zero_add, add_zero] at h3
    have hv : v = 0 := (mul_eq_zero.1 h3).resolve_right (inner_self_ne_zero.2 h2)
    simp only [hv, zero_smul, add_zero] at e
    exact ⟨(smul_eq_zero.1 e).resolve_right (ha _), hv⟩
  · show W (n x) (0, x) + r x • a (0, x) = b x
    rw [chain_stable (fun s => ha (s, x)) (hδ x).1 (hδ x).2 (hb0 x) 0 (n := 0) (by simp)
      (Nat.zero_le _) |> (fun h => (h : W (n x) (0, x) = W 0 (0, x)))]
    exact sub_add_cancel _ _

end Canon

end
