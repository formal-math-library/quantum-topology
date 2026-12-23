/-
Isotopies that drag a point along a prescribed path: concatenation, and existence for every
path up to homotopy.
-/
import Canon.Lemmas.Surface.PointPush.LocalPush
import Canon.Lemmas.Manifold.ChartHomotopy
import Canon.Lemmas.Analysis.SmoothReparam
import Mathlib.Topology.Subpath

/-!
# Dragging a point along a path by an isotopy

Let `S` be a smooth manifold with an orientation `o`.  A smooth isotopy `F` through
`Surface.diffeoGroup o ∅` that starts at the identity drags each point `x` along its *track*
`t ↦ F t x`.

* `Surface.exists_isotopy_trans`: two such isotopies, the first dragging `x` to `y` along `p` and
  the second dragging `y` to `z` along `q`, can be run one after the other: the result drags `x`
  along a path homotopic to `p.trans q`, and it ends at the composite of the two ends.
* `Surface.exists_isotopy_tracking`: on a finite-dimensional Hausdorff manifold, possibly with
  boundary, every path through interior points is, up to homotopy, the track of its starting
  point under such an isotopy.
-/

open scoped Manifold ContDiff Topology
open Set Metric

namespace Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- Running one isotopy after another.  If `F` and `L` are smooth isotopies through
`Surface.diffeoGroup o ∅` starting at the identity, `F` dragging `x` along the path `p` to `y`
and `L` dragging `y` along the path `q` to `z`, then there is such an isotopy `K` ending at
`L 1 * F 1` that drags `x` along a path homotopic to `p.trans q`. -/
theorem exists_isotopy_trans (o : Manifold.Orientation I S) {x y z : S} {F L : ℝ → S ≃ₜ S}
    (hF : ∀ t, F t ∈ diffeoGroup o ∅)
    (hFs : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun w : ℝ × S => F w.1 w.2)) (hF0 : F 0 = 1)
    (hL : ∀ t, L t ∈ diffeoGroup o ∅)
    (hLs : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun w : ℝ × S => L w.1 w.2)) (hL0 : L 0 = 1)
    {p : Path x y} {q : Path y z} (hp : ∀ t : unitInterval, p t = F t x)
    (hq : ∀ t : unitInterval, q t = L t y) :
    ∃ (K : ℝ → S ≃ₜ S) (r : Path x z), (∀ t, K t ∈ diffeoGroup o ∅) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun w : ℝ × S => K w.1 w.2) ∧ K 0 = 1 ∧
      K 1 = L 1 * F 1 ∧ (∀ t : unitInterval, r t = K t x) ∧ r.Homotopic (p.trans q) := by
  have h01 : (0 : ℝ) < 1 / 2 := by norm_num
  have h12 : (1 / 2 : ℝ) < 1 := by norm_num
  set s₁ : ℝ → ℝ := SmoothReparam.step 0 (1 / 2) with hs₁
  set s₂ : ℝ → ℝ := SmoothReparam.step (1 / 2) 1 with hs₂
  have hs₁c : ContDiff ℝ ∞ s₁ := SmoothReparam.contDiff_step _ _
  have hs₂c : ContDiff ℝ ∞ s₂ := SmoothReparam.contDiff_step _ _
  -- the reparametrisation of the concatenated path
  have hρmem : ∀ t : ℝ, (s₁ t + s₂ t) / 2 ∈ unitInterval := by
    intro t
    have a1 := SmoothReparam.step_nonneg 0 (1 / 2) t
    have a2 := SmoothReparam.step_le_one 0 (1 / 2) t
    have a3 := SmoothReparam.step_nonneg (1 / 2) 1 t
    have a4 := SmoothReparam.step_le_one (1 / 2) 1 t
    constructor <;> simp only [hs₁, hs₂] <;> linarith
  let ρ : unitInterval → unitInterval := fun t => ⟨(s₁ t + s₂ t) / 2, hρmem t⟩
  have hρc : Continuous ρ := by
    apply Continuous.subtype_mk
    exact ((hs₁c.continuous.comp continuous_subtype_val).add
      (hs₂c.continuous.comp continuous_subtype_val)).div_const 2
  have hρ0 : ρ 0 = 0 := by
    apply Subtype.ext
    show (s₁ 0 + s₂ 0) / 2 = 0
    rw [hs₁, hs₂, SmoothReparam.step_of_le h01 le_rfl, SmoothReparam.step_of_le h12 h01.le]
    norm_num
  have hρ1 : ρ 1 = 1 := by
    apply Subtype.ext
    show (s₁ 1 + s₂ 1) / 2 = 1
    rw [hs₁, hs₂, SmoothReparam.step_of_ge h01 h12.le, SmoothReparam.step_of_ge h12 le_rfl]
    norm_num
  refine ⟨fun t => L (s₂ t) * F (s₁ t), (p.trans q).reparam ρ hρc hρ0 hρ1,
    fun t => mul_mem (hL _) (hF _), ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun w : ℝ × S => s₁ w.1) :=
      hs₁c.contMDiff.comp contMDiff_fst
    have h2 : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun w : ℝ × S => s₂ w.1) :=
      hs₂c.contMDiff.comp contMDiff_fst
    exact hLs.comp (h2.prodMk (hFs.comp (h1.prodMk contMDiff_snd)))
  · show L (s₂ 0) * F (s₁ 0) = 1
    rw [hs₁, hs₂, SmoothReparam.step_of_le h01 le_rfl, SmoothReparam.step_of_le h12 h01.le, hL0,
      hF0, mul_one]
  · show L (s₂ 1) * F (s₁ 1) = L 1 * F 1
    rw [hs₁, hs₂, SmoothReparam.step_of_ge h01 h12.le, SmoothReparam.step_of_ge h12 le_rfl]
  · intro t
    show (p.trans q) (ρ t) = L (s₂ t) (F (s₁ t) x)
    have hFy : F 1 x = y := by
      have := hp 1
      rw [p.target] at this
      simpa using this.symm
    rw [Path.trans_apply]
    rcases le_total (t : ℝ) (1 / 2) with ht | ht
    · have e2 : s₂ t = 0 := SmoothReparam.step_of_le h12 ht
      have hle : ((ρ t : unitInterval) : ℝ) ≤ 1 / 2 := by
        show (s₁ t + s₂ t) / 2 ≤ 1 / 2
        have a2 := SmoothReparam.step_le_one 0 (1 / 2) (t : ℝ)
        rw [e2]
        simp only [hs₁]
        linarith
      rw [dif_pos hle, hp, e2, hL0]
      have e3 : (2 : ℝ) * ((s₁ t + s₂ t) / 2) = s₁ t := by rw [e2]; ring
      show F (2 * ((s₁ t + s₂ t) / 2)) x = F (s₁ t) x
      rw [e3]
    · have e1 : s₁ t = 1 := SmoothReparam.step_of_ge h01 ht
      rw [e1, hFy]
      split_ifs with hle
      · have e2 : s₂ t = 0 := by
          have hle' : (s₁ t + s₂ t) / 2 ≤ 1 / 2 := hle
          have a3 := SmoothReparam.step_nonneg (1 / 2) 1 (t : ℝ)
          rw [e1] at hle'
          simp only [hs₂] at hle' ⊢
          linarith
        rw [hp, e2, hL0]
        have e3 : (2 : ℝ) * ((s₁ t + s₂ t) / 2) = 1 := by rw [e1, e2]; ring
        show F (2 * ((s₁ t + s₂ t) / 2)) x = y
        rw [e3, hFy]
      · rw [hq]
        have e3 : (2 : ℝ) * ((s₁ t + s₂ t) / 2) - 1 = s₂ t := by rw [e1]; ring
        show L (2 * ((s₁ t + s₂ t) / 2) - 1) y = L (s₂ t) y
        rw [e3]
  · exact ⟨(Path.Homotopy.reparam (p.trans q) ρ hρc hρ0 hρ1).symm⟩

/-- Local existence.  Around every interior point `a` of a finite-dimensional Hausdorff manifold
there is a chart ball such that every path inside it is, up to homotopy, the track of its
starting point under a smooth isotopy through `Surface.diffeoGroup o ∅` that starts at the
identity. -/
theorem exists_isotopy_of_mem_chartBall [FiniteDimensional ℝ E] [T2Space S]
    (o : Manifold.Orientation I S) {a : S} (ha : I.IsInteriorPoint a) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (x y : S) (q : Path x y),
      (∀ t, q t ∈ (extChartAt I a).source ∧
        extChartAt I a (q t) ∈ ball (extChartAt I a a) ε) →
      ∃ (F : ℝ → S ≃ₜ S) (p : Path x y), (∀ t, F t ∈ diffeoGroup o ∅) ∧
        ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun w : ℝ × S => F w.1 w.2) ∧ F 0 = 1 ∧
        (∀ t : unitInterval, p t = F t x) ∧ p.Homotopic q := by
  obtain ⟨ε, τ, hε, hεt, hτG, hτs, hτs', hτa, hτ0⟩ := exists_localPush o ha
  refine ⟨ε, hε, ?_⟩
  intro x y q hq
  set φ := extChartAt I a with hφ
  set c := φ a with hc
  set vx : E := φ x - c with hvxdef
  set vy : E := φ y - c with hvydef
  have hx : x ∈ φ.source ∧ φ x ∈ ball c ε := by
    have := hq 0
    rwa [q.source] at this
  have hy : y ∈ φ.source ∧ φ y ∈ ball c ε := by
    have := hq 1
    rwa [q.target] at this
  have hvx : ‖vx‖ ≤ ε := by
    have := hx.2
    rw [mem_ball, dist_eq_norm] at this
    exact this.le
  have hvy : ‖vy‖ ≤ ε := by
    have := hy.2
    rw [mem_ball, dist_eq_norm] at this
    exact this.le
  let w : ℝ → E := fun t => vx + SmoothReparam.step 0 1 t • (vy - vx)
  have hwc : ContDiff ℝ ∞ w :=
    contDiff_const.add ((SmoothReparam.contDiff_step 0 1).smul contDiff_const)
  have hwle : ∀ t, ‖w t‖ ≤ ε := by
    intro t
    have e : w t = (1 - SmoothReparam.step 0 1 t) • vx + SmoothReparam.step 0 1 t • vy := by
      simp only [w]
      module
    have hmem : w t ∈ closedBall (0 : E) ε := by
      rw [e]
      exact convex_closedBall (0 : E) ε (mem_closedBall_zero_iff.2 hvx)
        (mem_closedBall_zero_iff.2 hvy) (sub_nonneg.2 (SmoothReparam.step_le_one 0 1 t))
        (SmoothReparam.step_nonneg 0 1 t) (by ring)
    exact mem_closedBall_zero_iff.1 hmem
  have hτx : τ vx a = x := by
    rw [hτa vx hvx]
    show φ.symm (c + (φ x - c)) = x
    rw [add_sub_cancel]
    exact φ.left_inv hx.1
  have hτy : τ vy a = y := by
    rw [hτa vy hvy]
    show φ.symm (c + (φ y - c)) = y
    rw [add_sub_cancel]
    exact φ.left_inv hy.1
  have hsymm : (τ vx).symm x = a := by
    rw [Homeomorph.symm_apply_eq, hτx]
  obtain ⟨F, hFdef⟩ : ∃ F : ℝ → S ≃ₜ S, ∀ t, F t = τ (w t) * (τ vx)⁻¹ := ⟨_, fun _ => rfl⟩
  have hFapp : ∀ t z, F t z = τ (w t) ((τ vx).symm z) := by
    intro t z
    rw [hFdef]
    rfl
  have hFx : ∀ t, F t x = φ.symm (c + w t) := by
    intro t
    rw [hFapp, hsymm, hτa _ (hwle t)]
  have hFs : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun z : ℝ × S => F z.1 z.2) := by
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E) ∞ (fun z : ℝ × S => w z.1) :=
      hwc.contMDiff.comp contMDiff_fst
    have h2 : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun z : ℝ × S => (τ vx).symm z.2) :=
      (contMDiff_symm_of_mem_diffeoGroup (hτG vx)).comp contMDiff_snd
    have h3 : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞
        (fun z : ℝ × S => τ (w z.1) ((τ vx).symm z.2)) := hτs.comp (h1.prodMk h2)
    have h4 : (fun z : ℝ × S => F z.1 z.2) = fun z : ℝ × S => τ (w z.1) ((τ vx).symm z.2) :=
      funext fun z => hFapp z.1 z.2
    rw [h4]
    exact h3
  have hw0 : w 0 = vx := by
    simp only [w]
    rw [SmoothReparam.step_of_le zero_lt_one le_rfl, zero_smul, add_zero]
  have hw1 : w 1 = vy := by
    simp only [w]
    rw [SmoothReparam.step_of_ge zero_lt_one le_rfl, one_smul, add_sub_cancel]
  have hF0 : F 0 = 1 := by
    rw [hFdef, hw0, mul_inv_cancel]
  have hF1x : F 1 x = y := by
    rw [hFx, hw1, ← hτa vy hvy, hτy]
  have hF0x : F 0 x = x := by
    rw [hF0]
    rfl
  have hpc : Continuous fun t : unitInterval => F t x := by
    have h1 : Continuous fun z : ℝ × S => F z.1 z.2 := hFs.continuous
    have h2 : Continuous fun t : unitInterval => ((t : ℝ), x) :=
      continuous_subtype_val.prodMk continuous_const
    exact h1.comp h2
  let p : Path x y :=
    { toFun := fun t => F t x
      continuous_toFun := hpc
      source' := hF0x
      target' := hF1x }
  have hFG : ∀ t, F t ∈ diffeoGroup o ∅ := by
    intro t
    rw [hFdef]
    exact mul_mem (hτG _) (inv_mem (hτG _))
  refine ⟨F, p, hFG, hFs, hF0, fun t => rfl, ?_⟩
  apply Path.homotopic_of_extChartAt_mem_convex a (convex_closedBall c ε) hεt
  · intro t
    show F t x ∈ φ.source ∧ φ (F t x) ∈ closedBall c ε
    rw [hFx]
    have hmem : c + w t ∈ closedBall c ε := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      exact hwle t
    exact ⟨φ.map_target (hεt hmem), by rw [φ.right_inv (hεt hmem)]; exact hmem⟩
  · intro t
    exact ⟨(hq t).1, ball_subset_closedBall (hq t).2⟩

/-- Existence.  On a finite-dimensional Hausdorff manifold, possibly with boundary, every path
`q` from `x` through interior points is, up to homotopy, the track of `x` under a smooth isotopy
through `Surface.diffeoGroup o ∅` that starts at the identity: the path is cut into finitely
many pieces, each inside a chart ball around an interior point, and the local isotopies are run
one after the other. -/
theorem exists_isotopy_tracking [FiniteDimensional ℝ E] [T2Space S]
    (o : Manifold.Orientation I S) {x y : S} (q : Path x y)
    (hq : ∀ t, I.IsInteriorPoint (q t)) :
    ∃ (F : ℝ → S ≃ₜ S) (p : Path x y), (∀ t, F t ∈ diffeoGroup o ∅) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun w : ℝ × S => F w.1 w.2) ∧ F 0 = 1 ∧
      (∀ t : unitInterval, p t = F t x) ∧ p.Homotopic q := by
  choose ε hε hloc using fun s : unitInterval => exists_isotopy_of_mem_chartBall o (hq s)
  let U : unitInterval → Set S := fun s =>
    (extChartAt I (q s)).source ∩ extChartAt I (q s) ⁻¹' ball (extChartAt I (q s) (q s)) (ε s)
  have hUo : ∀ s, IsOpen (U s) := fun s => isOpen_extChartAt_preimage' (q s) isOpen_ball
  have hUa : ∀ s, q s ∈ U s := fun s => ⟨mem_extChartAt_source (q s), mem_ball_self (hε s)⟩
  obtain ⟨t, ht0, htm, ⟨n, hn⟩, htc⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval (c := fun s => q ⁻¹' U s)
      (fun s => (hUo s).preimage q.continuous) (fun s _ => mem_iUnion.2 ⟨s, hUa s⟩)
  have key : ∀ k, ∃ (F : ℝ → S ≃ₜ S) (p : Path (q 0) (q (t k))),
      (∀ s, F s ∈ diffeoGroup o ∅) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun w : ℝ × S => F w.1 w.2) ∧ F 0 = 1 ∧
      (∀ s : unitInterval, p s = F s (q 0)) ∧ p.Homotopic (q.subpath 0 (t k)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun _ => 1, q.subpath 0 (t 0), fun _ => one_mem _, contMDiff_snd, rfl, ?_,
        Path.Homotopic.refl _⟩
      intro s
      simp [Path.subpath, ht0]
    | succ k ih =>
      obtain ⟨F, p, hF, hFs, hF0, hp, hpq⟩ := ih
      obtain ⟨a, ha⟩ := htc k
      have hsub : ∀ s, q.subpath (t k) (t (k + 1)) s ∈ U a := by
        intro s
        have h1 : Set.Icc.convexComb (t k) (t (k + 1)) s ∈ Set.uIcc (t k) (t (k + 1)) := by
          rw [← Path.range_subpathAux]
          exact mem_range_self s
        rw [Set.uIcc_of_le (htm (Nat.le_succ k))] at h1
        exact ha h1
      obtain ⟨L, p₂, hL, hLs, hL0, hp₂, hp₂q⟩ :=
        hloc a _ _ (q.subpath (t k) (t (k + 1))) hsub
      obtain ⟨K, r, hK, hKs, hK0, -, hr, hrh⟩ :=
        exists_isotopy_trans o hF hFs hF0 hL hLs hL0 hp hp₂
      exact ⟨K, r, hK, hKs, hK0, hr, hrh.trans ((hpq.hcomp hp₂q).trans
        ⟨Path.Homotopy.subpathTransSubpath q 0 (t k) (t (k + 1))⟩)⟩
  obtain ⟨F, p, hF, hFs, hF0, hp, hpq⟩ := key n
  have htn : t n = 1 := hn n le_rfl
  have hy : y = q (t n) := by rw [htn]; exact q.target.symm
  refine ⟨F, p.cast q.source.symm hy, hF, hFs, hF0, ?_, ?_⟩
  · intro s
    rw [Path.cast_coe, hp s, q.source]
  · refine (hpq.pathCast q.source.symm hy).trans ?_
    have e : (q.subpath 0 (t n)).cast q.source.symm hy = q := by
      ext s
      simp [Path.subpath, htn]
    rw [e]

end Surface
