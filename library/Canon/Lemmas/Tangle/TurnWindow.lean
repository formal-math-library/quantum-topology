/-
A window of the plane in which a tangle diagram is a graph over the abscissa with one
nondegenerate critical point of the height: the window reads one cup or one cap.
-/
import Canon.Lemmas.Tangle.CrossTurnWindow
import Canon.Lemmas.Tangle.GraphDiagram
import Canon.Lemmas.Tangle.GraphVelocity
import Canon.Lemmas.Tangle.WordBranches

/-!
# A turn in a window

In a rectangle of the `(x, z)`-plane let a tangle lie on a graph `z = M x`, `y = Y x`, with
immersed diagram.  In a window strictly inside the rectangle, over which `M` has one critical
point `xm`, nondegenerate, and is strictly monotone on each side of it, and whose two sides carry
no point of the graph at the levels of the window, the diagram reads as one node:

* `TangleB.exists_isWordIn_cup_of_graph`: a minimum of `M` reads as one cup;
* `TangleB.exists_isWordIn_cap_of_graph`: a maximum of `M` reads as one cap.

The level of the critical point carries the turning point and nothing else; every other level of
the window carries at most one point on each side of `xm`, a regular point of the height.
-/

open Set Filter Autonomous.WordCat
open scoped Topology ContDiff

namespace TangleB

variable {a c : ℕ}

/-- A window in which the tangle is a graph `z = M x` with one critical point `xm`, injective on
each side of it: the turning point over `xm`, the clear level of the turning point with no other
point, and the regular levels away from it. -/
private theorem turn_of_graph {T : TangleB a c} {a₀ a₁ b₀ b₁ x₀ x₁ p q xm : ℝ} {M Y : ℝ → ℝ}
    (top : Bool) (hb₀ : 0 ≤ b₀) (hb₁ : b₁ ≤ T.height) (ha₀ : a₀ < x₀) (ha₁ : x₁ < a₁)
    (hp : b₀ < p) (hq : q < b₁) (hxm : xm ∈ Ioo x₀ x₁) (hM : ∀ x ∈ Icc x₀ x₁, ContDiffAt ℝ 2 M x)
    (hcover : ∀ P ∈ T.carrier, P.1 ∈ Icc a₀ a₁ → P.2.2 ∈ Icc b₀ b₁ →
      P.2.2 = M P.1 ∧ P.2.1 = Y P.1)
    (hproj : ∀ j ∈ T.jets, j.1.1 ∈ Icc a₀ a₁ → j.1.2.2 ∈ Icc b₀ b₁ → proj j.2 ≠ 0)
    (hmem : (xm, Y xm, M xm) ∈ T.carrier) (hcrit : deriv M xm = 0)
    (hsecond : if top then iteratedDeriv 2 M xm < 0 else 0 < iteratedDeriv 2 M xm)
    (hne : ∀ x ∈ Icc x₀ x₁, x ≠ xm → deriv M x ≠ 0)
    (hinjL : InjOn M (Icc x₀ xm)) (hinjR : InjOn M (Icc xm x₁))
    (hlev : M xm ∈ Ioo p q) (h0 : M x₀ ∉ Icc p q) (h1 : M x₁ ∉ Icc p q) :
    (∃ s, T.IsTurn (xm, M xm) top s) ∧ T.IsClearLevel x₀ x₁ (M xm) ∧
      T.IsStrandWord x₀ xm (M xm) [] ∧ T.IsStrandWord xm x₁ (M xm) [] ∧
      ∀ z ∈ Icc p q, z ≠ M xm → ∃ l, T.IsLevelWord x₀ x₁ z l := by
  have hx₀₁ : x₀ < x₁ := hxm.1.trans hxm.2
  have hbox : ∀ z ∈ Icc p q, z ∈ Icc b₀ b₁ ∧ 0 < z ∧ z < T.height := fun z hz =>
    ⟨⟨hp.le.trans hz.1, hz.2.trans hq.le⟩, hb₀.trans_lt (hp.trans_le hz.1),
      (hz.2.trans_lt hq).trans_le hb₁⟩
  have hwin : Icc x₀ x₁ ⊆ Icc a₀ a₁ := Icc_subset_Icc ha₀.le ha₁.le
  have hcar : ∀ j ∈ T.jets, j.1 ∈ T.carrier := fun j hj => by
    rw [T.carrier_eq_image_jets]
    exact ⟨j, hj, rfl⟩
  -- the points of the window at its levels lie on the graph
  have hgraph : ∀ j ∈ T.jets, j.1.1 ∈ Icc x₀ x₁ → j.1.2.2 ∈ Icc p q →
      j.1.2.2 = M j.1.1 ∧ j.1.2.1 = Y j.1.1 := fun j hj hx hz =>
    hcover j.1 (hcar j hj) (hwin hx) (hbox _ hz).1
  have hclear : ∀ z ∈ Icc p q, T.IsClearLevel x₀ x₁ z := by
    intro z hz j hj hjz
    refine ⟨fun hx => h0 ?_, fun hx => h1 ?_⟩
    · have e := (hgraph j hj (by rw [hx]; exact left_mem_Icc.mpr hx₀₁.le) (hjz ▸ hz)).1
      rw [← hx, ← e, hjz]
      exact hz
    · have e := (hgraph j hj (by rw [hx]; exact right_mem_Icc.mpr hx₀₁.le) (hjz ▸ hz)).1
      rw [← hx, ← e, hjz]
      exact hz
  -- near a point inside the rectangle the tangle lies on the graph
  have hev : ∀ P₀ : ℝ × ℝ × ℝ, P₀.1 ∈ Ioo a₀ a₁ → P₀.2.2 ∈ Ioo b₀ b₁ →
      ∀ᶠ P in 𝓝 P₀, P ∈ T.carrier → P.2.2 = M P.1 := by
    intro P₀ hx hz
    have e1 : ∀ᶠ P : ℝ × ℝ × ℝ in 𝓝 P₀, P.1 ∈ Ioo a₀ a₁ :=
      (continuous_fst.tendsto P₀).eventually_mem (Ioo_mem_nhds hx.1 hx.2)
    have e2 : ∀ᶠ P : ℝ × ℝ × ℝ in 𝓝 P₀, P.2.2 ∈ Ioo b₀ b₁ :=
      ((continuous_snd.comp continuous_snd).tendsto P₀).eventually_mem
        (Ioo_mem_nhds hz.1 hz.2)
    filter_upwards [e1, e2] with P hP1 hP2 hPc
    exact (hcover P hPc (Ioo_subset_Icc_self hP1) (Ioo_subset_Icc_self hP2)).1
  -- the velocity at a point of the window: `dz = M' dx` and `dx ≠ 0`
  have hvel : ∀ j ∈ T.jets, j.1.1 ∈ Icc x₀ x₁ → j.1.2.2 ∈ Icc p q →
      j.2.2.2 = deriv M j.1.1 * j.2.1 ∧ j.2.1 ≠ 0 := by
    intro j hj hx hz
    obtain ⟨hzb, hz0, hzh⟩ := hbox _ hz
    have hd : HasDerivAt M (deriv M j.1.1) j.1.1 :=
      ((hM _ hx).differentiableAt (by norm_num)).hasDerivAt
    have e := snd_height_eq_mul_of_eventually hj hz0 hzh hd
      (hev j.1 ⟨ha₀.trans_le hx.1, hx.2.trans_lt ha₁⟩ ⟨hp.trans_le hz.1, hz.2.trans_lt hq⟩)
    refine ⟨e, fun h0' => hproj j hj (hwin hx) hzb ?_⟩
    refine Prod.ext h0' ?_
    show j.2.2.2 = 0
    rw [e, h0', mul_zero]
  have hxmI : xm ∈ Icc x₀ x₁ := Ioo_subset_Icc_self hxm
  have hlevI : M xm ∈ Icc p q := Ioo_subset_Icc_self hlev
  refine ⟨?_, hclear _ hlevI, ?_, ?_, ?_⟩
  · -- the turning point
    obtain ⟨j, hj, hj1⟩ : ∃ j ∈ T.jets, j.1 = (xm, Y xm, M xm) := by
      rw [T.carrier_eq_image_jets] at hmem
      exact hmem
    have hjx : j.1.1 = xm := congrArg Prod.fst hj1
    have hjz : j.1.2.2 = M xm := congrArg (fun P : ℝ × ℝ × ℝ => P.2.2) hj1
    obtain ⟨-, hz0, hzh⟩ := hbox _ hlevI
    obtain ⟨κ, t, ht, hjκ, -⟩ := exists_comp_eventually_mem hj (hjz ▸ hz0) (hjz ▸ hzh)
    have hpt : T.comp κ t = (xm, Y xm, M xm) := by
      rw [← hj1, hjκ]
    have hptx : (T.comp κ t).1 = xm := congrArg Prod.fst hpt
    have hptz : (T.comp κ t).2.2 = M xm := congrArg (fun P : ℝ × ℝ × ℝ => P.2.2) hpt
    have hj2 : j.2 = deriv (T.comp κ) t := by
      rw [hjκ]
    obtain ⟨e1, e2⟩ := hvel j hj (hjx ▸ hxmI) (hjz ▸ hlevI)
    rw [hjx, hcrit, zero_mul, hj2] at e1
    rw [hj2] at e2
    have hsec := iteratedDeriv_two_height_of_eventually ht (hptz ▸ hz0) (hptz ▸ hzh)
      (hptx ▸ hM xm hxmI) (hptx ▸ hcrit)
      (hev (T.comp κ t) (hptx ▸ ⟨ha₀.trans hxm.1, hxm.2.trans ha₁⟩)
        (hptz ▸ ⟨hp.trans hlev.1, hlev.2.trans hq⟩))
    rw [hptx] at hsec
    have hsq : 0 < (deriv (T.comp κ) t).1 ^ 2 := by positivity
    refine ⟨decide (0 < (deriv (T.comp κ) t).1), κ, t, ht, ?_, e1, ?_, e2, by simp, ?_⟩
    · rw [hpt]
      rfl
    · rw [hsec]
      cases top
      · exact mul_pos hsecond hsq
      · exact mul_neg_of_neg_of_pos hsecond hsq
    · intro j' hj' hq'
      have hx' : j'.1.1 = xm := congrArg Prod.fst hq'
      have hz' : j'.1.2.2 = M xm := congrArg Prod.snd hq'
      have hy' := (hgraph j' hj' (hx' ▸ hxmI) (hz' ▸ hlevI)).2
      rw [hpt]
      exact Prod.ext hx' (Prod.ext (hy'.trans (by rw [hx'])) hz')
  · -- no point of the level of the turning point on its left
    refine isStrandWord_nil_of_forall_notMem fun j hj => ?_
    obtain ⟨hjJ, hz, hx0, hx1⟩ := hj
    have e := (hgraph j hjJ ⟨hx0.le, (hx1.trans hxm.2).le⟩ (hz ▸ hlevI)).1
    exact hx1.ne (hinjL ⟨hx0.le, hx1.le⟩ (right_mem_Icc.mpr hxm.1.le) (e.symm.trans hz))
  · -- no point of the level of the turning point on its right
    refine isStrandWord_nil_of_forall_notMem fun j hj => ?_
    obtain ⟨hjJ, hz, hx0, hx1⟩ := hj
    have e := (hgraph j hjJ ⟨(hxm.1.trans hx0).le, hx1.le⟩ (hz ▸ hlevI)).1
    exact hx0.ne' (hinjR ⟨hx0.le, hx1.le⟩ (left_mem_Icc.mpr hxm.2.le) (e.symm.trans hz))
  · -- the other levels
    intro z hz hzm
    have hside : ∀ j ∈ T.levelJets x₀ x₁ z, M j.1.1 = z ∧ j.1.1 ≠ xm := by
      intro j hj
      have e := (hgraph j hj.1 ⟨hj.2.2.1.le, hj.2.2.2.le⟩ (hj.2.1 ▸ hz)).1
      exact ⟨e.symm.trans hj.2.1, fun hx => hzm (by rw [← hj.2.1, e, hx])⟩
    have hinj : ∀ j ∈ T.levelJets x₀ x₁ z, ∀ j' ∈ T.levelJets x₀ x₁ z,
        j.1.1 = j'.1.1 → j = j' := by
      intro j hj j' hj' hx
      have g := (hgraph j hj.1 ⟨hj.2.2.1.le, hj.2.2.2.le⟩ (hj.2.1 ▸ hz)).2
      have g' := (hgraph j' hj'.1 ⟨hj'.2.2.1.le, hj'.2.2.2.le⟩ (hj'.2.1 ▸ hz)).2
      have e : j.1 = j'.1 :=
        Prod.ext hx (Prod.ext (by rw [g, g', hx]) (hj.2.1.trans hj'.2.1.symm))
      exact Prod.ext e (snd_eq_of_mem_jets hj.1 hj'.1 e)
    refine exists_isLevelWord_of_finite (hclear z hz) ?_ (fun j hj => ?_) hinj
    · refine Set.Finite.of_finite_image (f := fun j => decide (j.1.1 < xm)) (Set.toFinite _)
        fun j hj j' hj' hdec => ?_
      by_cases h : j.1.1 < xm
      · have h' : j'.1.1 < xm := by
          have := hdec
          simp only [h, decide_true] at this
          exact of_decide_eq_true this.symm
        exact hinj j hj j' hj' (hinjL ⟨hj.2.2.1.le, h.le⟩ ⟨hj'.2.2.1.le, h'.le⟩
          ((hside j hj).1.trans (hside j' hj').1.symm))
      · have h' : ¬ j'.1.1 < xm := by
          have := hdec
          simp only [h, decide_false] at this
          exact of_decide_eq_false this.symm
        exact hinj j hj j' hj' (hinjR ⟨not_lt.mp h, hj.2.2.2.le⟩ ⟨not_lt.mp h', hj'.2.2.2.le⟩
          ((hside j hj).1.trans (hside j' hj').1.symm))
    · have hx : j.1.1 ∈ Icc x₀ x₁ := ⟨hj.2.2.1.le, hj.2.2.2.le⟩
      obtain ⟨e1, e2⟩ := hvel j hj.1 hx (hj.2.1 ▸ hz)
      rw [e1]
      exact mul_ne_zero (hne _ hx (hside j hj).2) e2

/-- **A cup.**  In the rectangle `[a₀, a₁] × [b₀, b₁]` of the plane the tangle lies on a
graph `z = M x`, `y = Y x`, and its diagram is immersed there.  In a window strictly inside,
over which `M` decreases to a nondegenerate minimum at `xm` and then increases, which contains
the level of the minimum and whose top is below the values of `M` at the two sides: the window
reads one cup. -/
theorem exists_isWordIn_cup_of_graph {T : TangleB a c} {a₀ a₁ b₀ b₁ x₀ x₁ p q xm : ℝ}
    {M Y : ℝ → ℝ} (hb₀ : 0 ≤ b₀) (hb₁ : b₁ ≤ T.height) (ha₀ : a₀ < x₀) (ha₁ : x₁ < a₁)
    (hp : b₀ < p) (hq : q < b₁) (hxm : xm ∈ Ioo x₀ x₁) (hM : ∀ x ∈ Icc x₀ x₁, ContDiffAt ℝ 2 M x)
    (hcover : ∀ P ∈ T.carrier, P.1 ∈ Icc a₀ a₁ → P.2.2 ∈ Icc b₀ b₁ →
      P.2.2 = M P.1 ∧ P.2.1 = Y P.1)
    (hproj : ∀ j ∈ T.jets, j.1.1 ∈ Icc a₀ a₁ → j.1.2.2 ∈ Icc b₀ b₁ → proj j.2 ≠ 0)
    (hmem : (xm, Y xm, M xm) ∈ T.carrier) (hcrit : deriv M xm = 0)
    (hmin : 0 < iteratedDeriv 2 M xm) (hleft : ∀ x ∈ Ico x₀ xm, deriv M x < 0)
    (hright : ∀ x ∈ Ioc xm x₁, 0 < deriv M x) (hlev : M xm ∈ Ioo p q) (h0 : q < M x₀)
    (h1 : q < M x₁) : ∃ s, T.IsWordIn x₀ x₁ p q [] [⟨[], .cup s, []⟩] := by
  have hcont : ContinuousOn M (Icc x₀ x₁) := fun x hx => (hM x hx).continuousAt.continuousWithinAt
  have hL : StrictAntiOn M (Icc x₀ xm) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) (hcont.mono (Icc_subset_Icc_right hxm.2.le))
      fun x hx => by
        rw [interior_Icc] at hx
        exact hleft x ⟨hx.1.le, hx.2⟩
  have hR : StrictMonoOn M (Icc xm x₁) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (hcont.mono (Icc_subset_Icc_left hxm.1.le))
      fun x hx => by
        rw [interior_Icc] at hx
        exact hright x ⟨hx.1, hx.2.le⟩
  obtain ⟨⟨s, hs⟩, hclear, hsL, hsR, hreg⟩ := turn_of_graph false hb₀ hb₁ ha₀ ha₁ hp hq hxm hM
    hcover hproj hmem hcrit hmin
    (fun x hx hxne => by
      rcases lt_or_gt_of_ne hxne with h | h
      · exact (hleft x ⟨hx.1, h⟩).ne
      · exact (hright x ⟨h, hx.2⟩).ne')
    hL.injOn hR.injOn hlev (fun h => absurd h.2 (not_le.mpr h0))
    (fun h => absurd h.2 (not_le.mpr h1))
  exact ⟨s, isWordIn_of_forall₂_isLayerAt (List.pairwise_singleton _ _)
    (fun z hz => by
      rw [List.mem_singleton.mp hz]
      exact hlev)
    (List.Forall₂.cons ⟨hclear, xm, hxm.1, hxm.2, hs, hsL, hsR⟩ List.Forall₂.nil)
    fun z hz hzs => hreg z hz fun e => hzs (by rw [e]; exact List.mem_singleton_self _)⟩

/-- **A cap.**  The same with a nondegenerate maximum, in a window whose bottom is above
the values of `M` at the two sides: the window reads one cap. -/
theorem exists_isWordIn_cap_of_graph {T : TangleB a c} {a₀ a₁ b₀ b₁ x₀ x₁ p q xm : ℝ}
    {M Y : ℝ → ℝ} (hb₀ : 0 ≤ b₀) (hb₁ : b₁ ≤ T.height) (ha₀ : a₀ < x₀) (ha₁ : x₁ < a₁)
    (hp : b₀ < p) (hq : q < b₁) (hxm : xm ∈ Ioo x₀ x₁) (hM : ∀ x ∈ Icc x₀ x₁, ContDiffAt ℝ 2 M x)
    (hcover : ∀ P ∈ T.carrier, P.1 ∈ Icc a₀ a₁ → P.2.2 ∈ Icc b₀ b₁ →
      P.2.2 = M P.1 ∧ P.2.1 = Y P.1)
    (hproj : ∀ j ∈ T.jets, j.1.1 ∈ Icc a₀ a₁ → j.1.2.2 ∈ Icc b₀ b₁ → proj j.2 ≠ 0)
    (hmem : (xm, Y xm, M xm) ∈ T.carrier) (hcrit : deriv M xm = 0)
    (hmax : iteratedDeriv 2 M xm < 0) (hleft : ∀ x ∈ Ico x₀ xm, 0 < deriv M x)
    (hright : ∀ x ∈ Ioc xm x₁, deriv M x < 0) (hlev : M xm ∈ Ioo p q) (h0 : M x₀ < p)
    (h1 : M x₁ < p) : ∃ s, T.IsWordIn x₀ x₁ p q [] [⟨[], .cap s, []⟩] := by
  have hcont : ContinuousOn M (Icc x₀ x₁) := fun x hx => (hM x hx).continuousAt.continuousWithinAt
  have hL : StrictMonoOn M (Icc x₀ xm) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (hcont.mono (Icc_subset_Icc_right hxm.2.le))
      fun x hx => by
        rw [interior_Icc] at hx
        exact hleft x ⟨hx.1.le, hx.2⟩
  have hR : StrictAntiOn M (Icc xm x₁) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) (hcont.mono (Icc_subset_Icc_left hxm.1.le))
      fun x hx => by
        rw [interior_Icc] at hx
        exact hright x ⟨hx.1, hx.2.le⟩
  obtain ⟨⟨s, hs⟩, hclear, hsL, hsR, hreg⟩ := turn_of_graph true hb₀ hb₁ ha₀ ha₁ hp hq hxm hM
    hcover hproj hmem hcrit hmax
    (fun x hx hxne => by
      rcases lt_or_gt_of_ne hxne with h | h
      · exact (hleft x ⟨hx.1, h⟩).ne'
      · exact (hright x ⟨h, hx.2⟩).ne)
    hL.injOn hR.injOn hlev (fun h => absurd h.1 (not_le.mpr h0))
    (fun h => absurd h.1 (not_le.mpr h1))
  exact ⟨s, isWordIn_of_forall₂_isLayerAt (List.pairwise_singleton _ _)
    (fun z hz => by
      rw [List.mem_singleton.mp hz]
      exact hlev)
    (List.Forall₂.cons ⟨hclear, xm, hxm.1, hxm.2, hs, hsL, hsR⟩ List.Forall₂.nil)
    fun z hz hzs => hreg z hz fun e => hzs (by rw [e]; exact List.mem_singleton_self _)⟩

end TangleB
