/-
A regular level of a tangle diagram stays regular, with the same sign word, for nearby times of
a smooth family of tangles and nearby heights.
-/
import Canon.Lemmas.Analysis.NormalBand
import Canon.Lemmas.Tangle.CollaredCurves
import Canon.Lemmas.Tangle.MorseWord
import Canon.Lemmas.Tangle.Events

/-!
# A regular level stays regular

Let `G` be a smooth family of tangles and let the level `z₀` of `G e` be regular in the window
from `x₀` to `x₁`, with sign word `l`. Then for all times `u` near `e` and all heights `z` near
`z₀` inside the box, the level `z` of `G u` is regular in the same window, with the same word
(`TangleB.IsLevelWord.eventually`).

The proof follows the points of the level. Around the parameter of each of them the height is
strictly monotone along the curve, uniformly for nearby times, so that the curve meets every
nearby level exactly once in a window of parameters (`TangleB.exists_levelWindow`); for an arc
this parameter stays in `[0, 1]`, because the end points of an arc lie on the top and bottom
faces and its other points strictly between them (`TangleB.arc_param_mem_Icc`). By compactness
no other point of the tangle comes near the level inside the closed window
(`TangleB.eventually_levelParam`).
-/

open Set Filter
open scoped Topology ContDiff

namespace TangleB

variable {a c : ℕ}

/-! ### Calculus in one variable with a parameter -/

/-- A continuous function whose derivative, multiplied by a fixed number, is positive on an
interval is strictly monotone or strictly antitone there. -/
theorem strictMonoOn_or_strictAntiOn_of_mul_deriv_pos {f : ℝ → ℝ} (hf : Continuous f)
    {D s t : ℝ} (h : ∀ x ∈ Icc s t, 0 < D * deriv f x) :
    StrictMonoOn f (Icc s t) ∨ StrictAntiOn f (Icc s t) := by
  rcases lt_trichotomy D 0 with hD | hD | hD
  · right
    refine strictAntiOn_of_deriv_neg (convex_Icc s t) hf.continuousOn fun x hx => ?_
    have := h x (interior_subset hx)
    nlinarith
  · left
    intro x hx
    have := h x hx
    rw [hD, zero_mul] at this
    exact absurd this (lt_irrefl 0)
  · left
    refine strictMonoOn_of_deriv_pos (convex_Icc s t) hf.continuousOn fun x hx => ?_
    have := h x (interior_subset hx)
    nlinarith

/-- Let `F (u, t)` be smooth with `∂F/∂t ≠ 0` at `(e, t₀)`, and let `O` be a neighbourhood of
`(e, t₀)`. Then there is a window `[t₀ - δ, t₀ + δ]` of parameters, as small as we please, such
that for `u` near `e` the window lies in `O`, the derivative `∂F/∂t` keeps its sign on it, and
every value near `F (e, t₀)` is taken by `F (u, ·)` inside the window. -/
theorem exists_monotone_window {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) {e t₀ : ℝ}
    (hD : deriv (fun t => F (e, t)) t₀ ≠ 0) {O : Set (ℝ × ℝ)} (hO : O ∈ 𝓝 (e, t₀)) {m : ℝ}
    (hm : 0 < m) :
    ∃ δ > 0, δ ≤ m ∧ (∀ᶠ u in 𝓝 e, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), (u, t) ∈ O ∧
        0 < deriv (fun t => F (e, t)) t₀ * deriv (fun t => F (u, t)) t) ∧
      ∀ᶠ p : ℝ × ℝ in 𝓝 (e, F (e, t₀)), ∃ τ ∈ Ioo (t₀ - δ) (t₀ + δ), F (p.1, τ) = p.2 := by
  obtain ⟨D, hDdef⟩ : ∃ D, D = deriv (fun t => F (e, t)) t₀ := ⟨_, rfl⟩
  rw [← hDdef] at hD ⊢
  have hcont : Continuous fun p : ℝ × ℝ => deriv (fun t => F (p.1, t)) p.2 :=
    NormalBand.continuous_deriv_snd (c := fun u t => F (u, t)) (hF.of_le (by simp))
  have hpos : {p : ℝ × ℝ | 0 < D * deriv (fun t => F (p.1, t)) p.2} ∈ 𝓝 (e, t₀) := by
    refine (isOpen_lt continuous_const (continuous_const.mul hcont)).mem_nhds ?_
    show 0 < D * deriv (fun t => F (e, t)) t₀
    rw [← hDdef]
    exact mul_self_pos.2 hD
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 (inter_mem hO hpos)
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 hV
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = min (r / 2) m := ⟨_, rfl⟩
  have hδ : 0 < δ := by
    rw [hδdef]
    exact lt_min (by linarith) hm
  have hδr : δ ≤ r / 2 := by
    rw [hδdef]
    exact min_le_left _ _
  have hIV : Icc (t₀ - δ) (t₀ + δ) ⊆ V := by
    intro t ht
    refine hrV ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  have hwin : ∀ u ∈ U, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), (u, t) ∈ O ∧
      0 < D * deriv (fun t => F (u, t)) t := by
    intro u hu t ht
    exact hUV (mk_mem_prod hu (hIV ht))
  have hFc : ∀ u, Continuous fun t => F (u, t) := fun u =>
    hF.continuous.comp (continuous_const.prodMk continuous_id)
  have he : e ∈ U := mem_of_mem_nhds hU
  have hlo : t₀ - δ ∈ Icc (t₀ - δ) (t₀ + δ) := ⟨le_refl _, by linarith⟩
  have hmid : t₀ ∈ Icc (t₀ - δ) (t₀ + δ) := ⟨by linarith, by linarith⟩
  have hhi : t₀ + δ ∈ Icc (t₀ - δ) (t₀ + δ) := ⟨by linarith, le_refl _⟩
  have hclo : Continuous fun p : ℝ × ℝ => F (p.1, t₀ - δ) :=
    hF.continuous.comp (continuous_fst.prodMk continuous_const)
  have hchi : Continuous fun p : ℝ × ℝ => F (p.1, t₀ + δ) :=
    hF.continuous.comp (continuous_fst.prodMk continuous_const)
  refine ⟨δ, hδ, by rw [hδdef]; exact min_le_right _ _,
    Eventually.mono hU fun u hu => hwin u hu, ?_⟩
  rcases strictMonoOn_or_strictAntiOn_of_mul_deriv_pos (hFc e)
      (fun t ht => (hwin e he t ht).2) with hmono | hanti
  · have h1 : F (e, t₀ - δ) < F (e, t₀) := hmono hlo hmid (by linarith)
    have h2 : F (e, t₀) < F (e, t₀ + δ) := hmono hmid hhi (by linarith)
    have hopen : {p : ℝ × ℝ | F (p.1, t₀ - δ) < p.2 ∧ p.2 < F (p.1, t₀ + δ)} ∈
        𝓝 (e, F (e, t₀)) :=
      ((isOpen_lt hclo continuous_snd).inter (isOpen_lt continuous_snd hchi)).mem_nhds ⟨h1, h2⟩
    filter_upwards [hopen] with p hp
    obtain ⟨τ, hτ, hτe⟩ := intermediate_value_Ioo (by linarith : t₀ - δ ≤ t₀ + δ)
      (hFc p.1).continuousOn hp
    exact ⟨τ, hτ, hτe⟩
  · have h1 : F (e, t₀) < F (e, t₀ - δ) := hanti hlo hmid (by linarith)
    have h2 : F (e, t₀ + δ) < F (e, t₀) := hanti hmid hhi (by linarith)
    have hopen : {p : ℝ × ℝ | F (p.1, t₀ + δ) < p.2 ∧ p.2 < F (p.1, t₀ - δ)} ∈
        𝓝 (e, F (e, t₀)) :=
      ((isOpen_lt hchi continuous_snd).inter (isOpen_lt continuous_snd hclo)).mem_nhds ⟨h2, h1⟩
    filter_upwards [hopen] with p hp
    obtain ⟨τ, hτ, hτe⟩ := intermediate_value_Ioo' (by linarith : t₀ - δ ≤ t₀ + δ)
      (hFc p.1).continuousOn hp
    exact ⟨τ, hτ, hτe⟩

/-- A list all of whose members are values of a function at points with a given property is
the image of a list of such points. -/
private theorem exists_list_map_eq {α β : Type*} {f : α → β} {P : α → Prop} {L : List β}
    (h : ∀ b ∈ L, ∃ x, P x ∧ f x = b) : ∃ L' : List α, (∀ x ∈ L', P x) ∧ L'.map f = L := by
  induction L with
  | nil => exact ⟨[], fun x hx => absurd hx List.not_mem_nil, rfl⟩
  | cons b L ih =>
    obtain ⟨x, hx, rfl⟩ := h b List.mem_cons_self
    obtain ⟨L', hL', rfl⟩ := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    refine ⟨x :: L', fun y hy => ?_, rfl⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hx
    · exact hL' y hy

/-! ### The curves of a family of tangles -/

/-- The components of a member of a family of tangles are the curves of the family. -/
theorem comp_eq_familyCurve (G : ℝ → TangleB a c) (u : ℝ) (κ : Fin a ⊕ Fin c) :
    (G u).comp κ = familyCurve G κ u := by
  cases κ <;> rfl

/-- A point of a component of a tangle at a parameter of its parameter set, taken with its
velocity, is a point of the tangle with its velocity. -/
theorem comp_mem_jets (T : TangleB a c) (κ : Fin a ⊕ Fin c) {t : ℝ}
    (ht : t ∈ familyDomain (a := a) (c := c) κ) :
    (T.comp κ t, deriv (T.comp κ) t) ∈ T.jets := by
  rcases κ with i | j
  · exact Or.inl ⟨i, t, ht, rfl⟩
  · exact Or.inr ⟨j, t, rfl⟩

/-- Let the height be strictly monotone or strictly antitone along an arc of a tangle on a
window of parameters of radius at most `1/2` around a parameter of `[0, 1]`. A parameter of the
window at which the arc lies between the bottom and the top of the box belongs to `[0, 1]`: the
end points of the arc lie on the two faces and its other points strictly between them, so the
height cannot return into the box beyond an end point. -/
theorem arc_param_mem_Icc (T : TangleB a c) (i : Fin a) {t₀ δ τ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1)
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    (hmono : StrictMonoOn (fun t => (T.arc i t).2.2) (Icc (t₀ - δ) (t₀ + δ)) ∨
      StrictAntiOn (fun t => (T.arc i t).2.2) (Icc (t₀ - δ) (t₀ + δ)))
    (hτ : τ ∈ Icc (t₀ - δ) (t₀ + δ)) (hz : (T.arc i τ).2.2 ∈ Icc 0 T.height) :
    τ ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨hτ1, hτ2⟩ := hτ
  obtain ⟨h0, h1⟩ := ht₀
  obtain ⟨hz0, hz1⟩ := hz
  have hzero : (T.arc i 0).2.2 = 0 ∨ (T.arc i 0).2.2 = T.height := (T.arc_zero_mem i).2.2.2
  have hone : (T.arc i 1).2.2 = 0 ∨ (T.arc i 1).2.2 = T.height := (T.arc_one_mem i).2.2.2
  have mτ : τ ∈ Icc (t₀ - δ) (t₀ + δ) := ⟨hτ1, hτ2⟩
  by_contra hcon
  rw [mem_Icc, not_and_or, not_le, not_le] at hcon
  rcases hcon with hneg | hbig
  · have ht' : t₀ + δ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    obtain ⟨-, -, -, -, hb1, hb2⟩ := T.arc_mem_openBox i _ ht'
    have m0 : (0 : ℝ) ∈ Icc (t₀ - δ) (t₀ + δ) := ⟨by linarith, by linarith⟩
    have mt' : t₀ + δ ∈ Icc (t₀ - δ) (t₀ + δ) := ⟨by linarith, le_refl _⟩
    rcases hmono with hm | hm
    · have a1 : (T.arc i τ).2.2 < (T.arc i 0).2.2 := hm mτ m0 hneg
      have a2 : (T.arc i 0).2.2 < (T.arc i (t₀ + δ)).2.2 := hm m0 mt' (by linarith)
      rcases hzero with hz | hz <;> linarith
    · have a1 : (T.arc i 0).2.2 < (T.arc i τ).2.2 := hm mτ m0 hneg
      have a2 : (T.arc i (t₀ + δ)).2.2 < (T.arc i 0).2.2 := hm m0 mt' (by linarith)
      rcases hzero with hz | hz <;> linarith
  · have ht' : t₀ - δ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    obtain ⟨-, -, -, -, hb1, hb2⟩ := T.arc_mem_openBox i _ ht'
    have m1 : (1 : ℝ) ∈ Icc (t₀ - δ) (t₀ + δ) := ⟨by linarith, by linarith⟩
    have mt' : t₀ - δ ∈ Icc (t₀ - δ) (t₀ + δ) := ⟨le_refl _, by linarith⟩
    rcases hmono with hm | hm
    · have a1 : (T.arc i 1).2.2 < (T.arc i τ).2.2 := hm m1 mτ hbig
      have a2 : (T.arc i (t₀ - δ)).2.2 < (T.arc i 1).2.2 := hm mt' m1 (by linarith)
      rcases hone with hz | hz <;> linarith
    · have a1 : (T.arc i τ).2.2 < (T.arc i 1).2.2 := hm m1 mτ hbig
      have a2 : (T.arc i 1).2.2 < (T.arc i (t₀ - δ)).2.2 := hm mt' m1 (by linarith)
      rcases hone with hz | hz <;> linarith

/-- The window of a regular point of a level. Let the height have non-zero derivative along the
component `κ` of `G e` at the parameter `t₀`, and let `V` be a neighbourhood of the
`x`-coordinate of the point. Then there is `δ > 0` such that for all times `u` near `e` and all
heights `z` of the box near the height of the point, the component `κ` of `G u` has exactly one
point at the height `z` with parameter within `δ` of `t₀`; its parameter lies in the parameter
set of the component, its `x`-coordinate lies in `V`, and the height moves in the same
direction there. -/
theorem exists_levelWindow {G : ℝ → TangleB a c} (hG : IsSmoothFamily G) {e : ℝ}
    (κ : Fin a ⊕ Fin c) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1)
    (hreg : (deriv ((G e).comp κ) t₀).2.2 ≠ 0) {V : Set ℝ}
    (hV : V ∈ 𝓝 ((G e).comp κ t₀).1) :
    ∃ δ > 0, ∀ᶠ p : ℝ × ℝ in 𝓝 (e, ((G e).comp κ t₀).2.2), p.2 ∈ Icc 0 (G e).height →
      ∃ τ ∈ familyDomain (a := a) (c := c) κ, |τ - t₀| < δ ∧ ((G p.1).comp κ τ).2.2 = p.2 ∧
        (∀ t, |t - t₀| < δ → ((G p.1).comp κ t).2.2 = p.2 → t = τ) ∧
        ((G p.1).comp κ τ).1 ∈ V ∧
        0 < (deriv ((G e).comp κ) t₀).2.2 * (deriv ((G p.1).comp κ) τ).2.2 := by
  obtain ⟨F, hFdef⟩ : ∃ F : ℝ × ℝ → ℝ, F = fun p => (familyCurve G κ p.1 p.2).2.2 := ⟨_, rfl⟩
  have hF : ContDiff ℝ ∞ F := by
    rw [hFdef]
    exact (hG.contDiff_familyCurve κ).snd.snd
  have hFcomp : ∀ u t, ((G u).comp κ t).2.2 = F (u, t) := by
    intro u t
    rw [hFdef, comp_eq_familyCurve]
  have hFderiv : ∀ u t, (deriv ((G u).comp κ) t).2.2 = deriv (fun s => F (u, s)) t := by
    intro u t
    rw [Curve.deriv_snd_snd (((G u).comp_contDiff κ).differentiable (by simp)).differentiableAt]
    have : (fun s => ((G u).comp κ s).2.2) = fun s => F (u, s) := funext fun s => hFcomp u s
    rw [this]
  have hX : Continuous fun p : ℝ × ℝ => (familyCurve G κ p.1 p.2).1 :=
    (hG.contDiff_familyCurve κ).continuous.fst
  have hO : {p : ℝ × ℝ | (familyCurve G κ p.1 p.2).1 ∈ V} ∈ 𝓝 (e, t₀) := by
    refine hX.continuousAt.preimage_mem_nhds ?_
    rw [comp_eq_familyCurve] at hV
    exact hV
  rw [hFderiv] at hreg
  obtain ⟨δ, hδ, hδm, hwin, hex⟩ :=
    exists_monotone_window hF hreg hO (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨δ, hδ, ?_⟩
  rw [hFcomp]
  filter_upwards [hwin.prod_inl_nhds (F (e, t₀)), hex] with p hp hτex hz
  obtain ⟨τ, hτ, hτe⟩ := hτex
  have hmono := strictMonoOn_or_strictAntiOn_of_mul_deriv_pos (f := fun t => F (p.1, t))
    (hF.continuous.comp (continuous_const.prodMk continuous_id)) (fun t ht => (hp t ht).2)
  have hτI : τ ∈ Icc (t₀ - δ) (t₀ + δ) := Ioo_subset_Icc_self hτ
  have hinj : ∀ t, |t - t₀| < δ → F (p.1, t) = p.2 → t = τ := by
    intro t ht hte
    have htI : t ∈ Icc (t₀ - δ) (t₀ + δ) := by
      rw [abs_lt] at ht
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rcases hmono with hm | hm
    · exact hm.injOn htI hτI (hte.trans hτe.symm)
    · exact hm.injOn htI hτI (hte.trans hτe.symm)
  refine ⟨τ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases κ with i | j
    · have hfun : (fun t => ((G p.1).arc i t).2.2) = fun t => F (p.1, t) :=
        funext fun t => hFcomp p.1 t
      refine arc_param_mem_Icc (G p.1) i ht₀ hδ hδm ?_ hτI ?_
      · rw [hfun]
        exact hmono
      · have hh : (G p.1).height = (G e).height := (hG.2.1 p.1).trans (hG.2.1 e).symm
        have hval : ((G p.1).arc i τ).2.2 = p.2 := (hFcomp p.1 τ).trans hτe
        rw [hh, hval]
        exact hz
    · exact mem_univ τ
  · rw [abs_lt]
    exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  · rw [hFcomp]
    exact hτe
  · intro t ht hte
    rw [hFcomp] at hte
    exact hinj t ht hte
  · rw [comp_eq_familyCurve]
    exact (hp τ hτI).1
  · rw [hFderiv, hFderiv]
    exact (hp τ hτI).2

/-- No other point comes near the level. Let the level `z₀` of `G e` be clear over the end
points of the window, and let its points inside the window be the points of the parameters
`ps`. Then for all times `u` near `e` and all heights `z` near `z₀`, every point of `G u` at the
height `z` over the closed window, or over one of its end points, is the point of a parameter
as close as we please (within `δ p`) to a parameter `p` of the list, on the same component. -/
theorem eventually_levelParam {G : ℝ → TangleB a c} (hG : IsSmoothFamily G) {e x₀ x₁ z₀ : ℝ}
    (hclear : (G e).IsClearLevel x₀ x₁ z₀) (ps : List ((Fin a ⊕ Fin c) × ℝ))
    (hps : ∀ p ∈ ps, p.2 ∈ Icc (0 : ℝ) 1)
    (hlev : ∀ j ∈ (G e).levelJets x₀ x₁ z₀,
      ∃ p ∈ ps, j = ((G e).comp p.1 p.2, deriv ((G e).comp p.1) p.2))
    (δ : (Fin a ⊕ Fin c) × ℝ → ℝ) (hδ : ∀ p ∈ ps, 0 < δ p) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 (e, z₀), ∀ κ, ∀ t ∈ Icc (0 : ℝ) 1, ((G q.1).comp κ t).2.2 = q.2 →
      (x₀ ≤ ((G q.1).comp κ t).1 ∧ ((G q.1).comp κ t).1 ≤ x₁ ∨
        ((G q.1).comp κ t).1 = x₀ ∨ ((G q.1).comp κ t).1 = x₁) →
      ∃ p ∈ ps, p.1 = κ ∧ ∃ t', |t' - p.2| < δ p ∧ (G q.1).comp κ t' = (G q.1).comp κ t ∧
        deriv ((G q.1).comp κ) t' = deriv ((G q.1).comp κ) t := by
  refine eventually_all.2 fun κ => ?_
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun t₀ ht₀ => ?_
  have hcurve : Continuous fun z : (ℝ × ℝ) × ℝ => familyCurve G κ z.1.1 z.2 :=
    (hG.contDiff_familyCurve κ).continuous.comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  by_cases hlevel : ((G e).comp κ t₀).2.2 = z₀ ∧
      (x₀ ≤ ((G e).comp κ t₀).1 ∧ ((G e).comp κ t₀).1 ≤ x₁ ∨
        ((G e).comp κ t₀).1 = x₀ ∨ ((G e).comp κ t₀).1 = x₁)
  · obtain ⟨hz, hx⟩ := hlevel
    have hjet : ((G e).comp κ t₀, deriv ((G e).comp κ) t₀) ∈ (G e).jets :=
      (G e).mem_jets_iff_comp.2 ⟨κ, t₀, ht₀, rfl⟩
    obtain ⟨hne0, hne1⟩ := hclear _ hjet hz
    have hx' : x₀ < ((G e).comp κ t₀).1 ∧ ((G e).comp κ t₀).1 < x₁ := by
      rcases hx with ⟨h1, h2⟩ | h | h
      · exact ⟨lt_of_le_of_ne h1 (Ne.symm hne0), lt_of_le_of_ne h2 hne1⟩
      · exact absurd h hne0
      · exact absurd h hne1
    obtain ⟨p, hp, hpe⟩ := hlev _ ⟨hjet, hz, hx'.1, hx'.2⟩
    have hpt : (G e).comp κ t₀ = (G e).comp p.1 p.2 := congrArg Prod.fst hpe
    have hnear : ∀ᶠ z : (ℝ × ℝ) × ℝ in 𝓝 ((e, z₀), t₀), |z.2 - t₀| < δ p := by
      have hsnd : Tendsto (fun z : (ℝ × ℝ) × ℝ => z.2) (𝓝 ((e, z₀), t₀)) (𝓝 t₀) :=
        continuous_snd.continuousAt
      filter_upwards [hsnd (Metric.ball_mem_nhds t₀ (hδ p hp))] with z hz
      rwa [mem_preimage, Metric.mem_ball, Real.dist_eq] at hz
    have hp2 := hps p hp
    obtain ⟨κ', t₁⟩ := p
    rcases κ with i | j <;> rcases κ' with i' | j'
    · obtain ⟨rfl, rfl⟩ := (G e).arc_injective i i' t₀ ht₀ t₁ hp2 hpt
      filter_upwards [hnear] with z hz _ _
      exact ⟨_, hp, rfl, z.2, hz, rfl, rfl⟩
    · exact absurd hpt ((G e).arc_ne_circle i j' t₀ ht₀ t₁)
    · exact absurd hpt.symm ((G e).arc_ne_circle i' j t₁ hp2 t₀)
    · obtain ⟨rfl, n, hn⟩ := (G e).circle_eq_imp hpt
      filter_upwards [hnear] with z hz _ _
      refine ⟨_, hp, rfl, z.2 - n, ?_, ?_, ?_⟩
      · have h3 : z.2 - n - t₁ = z.2 - t₀ := by
          have h4 : t₀ - t₁ = (n : ℝ) := hn
          linarith
        rw [h3]
        exact hz
      · have h3 := (G z.1.1).circle_add_int j (z.2 - n) n
        rw [sub_add_cancel] at h3
        exact h3.symm
      · have h3 := deriv_add_intCast_of_periodic ((G z.1.1).circle_periodic j) (z.2 - n) n
        rw [sub_add_cancel] at h3
        exact h3.symm
  · have hcz : Continuous fun z : (ℝ × ℝ) × ℝ => (familyCurve G κ z.1.1 z.2).2.2 :=
      hcurve.snd.snd
    have hcx : Continuous fun z : (ℝ × ℝ) × ℝ => (familyCurve G κ z.1.1 z.2).1 := hcurve.fst
    have hclosed : IsClosed {z : (ℝ × ℝ) × ℝ | (familyCurve G κ z.1.1 z.2).2.2 = z.1.2 ∧
        (x₀ ≤ (familyCurve G κ z.1.1 z.2).1 ∧ (familyCurve G κ z.1.1 z.2).1 ≤ x₁ ∨
          (familyCurve G κ z.1.1 z.2).1 = x₀ ∨ (familyCurve G κ z.1.1 z.2).1 = x₁)} :=
      (isClosed_eq hcz (continuous_snd.comp continuous_fst)).and
        (((isClosed_le continuous_const hcx).and (isClosed_le hcx continuous_const)).union
          ((isClosed_eq hcx continuous_const).union (isClosed_eq hcx continuous_const)))
    have hmem : ((e, z₀), t₀) ∈ {z : (ℝ × ℝ) × ℝ | (familyCurve G κ z.1.1 z.2).2.2 = z.1.2 ∧
        (x₀ ≤ (familyCurve G κ z.1.1 z.2).1 ∧ (familyCurve G κ z.1.1 z.2).1 ≤ x₁ ∨
          (familyCurve G κ z.1.1 z.2).1 = x₀ ∨ (familyCurve G κ z.1.1 z.2).1 = x₁)}ᶜ := by
      intro hcon
      apply hlevel
      rw [comp_eq_familyCurve]
      exact hcon
    filter_upwards [hclosed.isOpen_compl.mem_nhds hmem] with z hz h1 h2
    refine absurd ?_ hz
    rw [comp_eq_familyCurve] at h1 h2
    exact ⟨h1, h2⟩

/-! ### The theorem -/

/-- A regular level stays regular. Let `G` be a smooth family of tangles and let the level `z₀`
of `G e` be regular in the window from `x₀` to `x₁`, with sign word `l`. Then for all times `u`
near `e` and all heights `z` of the box near `z₀`, the level `z` of `G u` is regular in the
window, with the same sign word. -/
theorem IsLevelWord.eventually {G : ℝ → TangleB a c} (hG : IsSmoothFamily G) {e x₀ x₁ z₀ : ℝ}
    {l : List Bool} (h : (G e).IsLevelWord x₀ x₁ z₀ l) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (e, z₀), p.2 ∈ Icc 0 (G e).height → (G p.1).IsLevelWord x₀ x₁ p.2 l := by
  obtain ⟨hclear, js, hjs, hpw, hreg, rfl⟩ := h
  -- the parameters of the points of the level
  obtain ⟨ps, hps, hmap⟩ : ∃ ps : List ((Fin a ⊕ Fin c) × ℝ), (∀ p ∈ ps, p.2 ∈ Icc (0 : ℝ) 1) ∧
      ps.map (fun p => ((G e).comp p.1 p.2, deriv ((G e).comp p.1) p.2)) = js := by
    refine exists_list_map_eq fun j hj => ?_
    obtain ⟨κ, t, ht, hje⟩ := (G e).mem_jets_iff_comp.1 ((hjs j).1 hj).1
    exact ⟨(κ, t), ht, hje.symm⟩
  subst hmap
  have hlevp : ∀ p ∈ ps, ((G e).comp p.1 p.2).2.2 = z₀ ∧ x₀ < ((G e).comp p.1 p.2).1 ∧
      ((G e).comp p.1 p.2).1 < x₁ := by
    intro p hp
    have h1 := (hjs _).1 (List.mem_map_of_mem hp)
    exact ⟨h1.2.1, h1.2.2.1, h1.2.2.2⟩
  have hregp : ∀ p ∈ ps, (deriv ((G e).comp p.1) p.2).2.2 ≠ 0 := fun p hp =>
    hreg _ (List.mem_map_of_mem hp)
  have hpwp : ps.Pairwise fun p p' => ((G e).comp p.1 p.2).1 < ((G e).comp p'.1 p'.2).1 :=
    (List.pairwise_map (f := fun p : (Fin a ⊕ Fin c) × ℝ =>
      ((G e).comp p.1 p.2, deriv ((G e).comp p.1) p.2))
      (R := fun j j' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => j.1.1 < j'.1.1)).1 hpw
  have hlev : ∀ j ∈ (G e).levelJets x₀ x₁ z₀,
      ∃ p ∈ ps, j = ((G e).comp p.1 p.2, deriv ((G e).comp p.1) p.2) := by
    intro j hj
    obtain ⟨p, hp, hpe⟩ := List.mem_map.1 ((hjs j).2 hj)
    exact ⟨p, hp, hpe.symm⟩
  -- neighbourhoods of the abscissas of the points, pairwise disjoint, in the order of the points
  obtain ⟨V, hVdef⟩ : ∃ V : (Fin a ⊕ Fin c) × ℝ → Set ℝ, V = fun p => {x | x₀ < x ∧ x < x₁ ∧
      ∀ p' ∈ ps, (((G e).comp p'.1 p'.2).1 < ((G e).comp p.1 p.2).1 →
          (((G e).comp p'.1 p'.2).1 + ((G e).comp p.1 p.2).1) / 2 < x) ∧
        (((G e).comp p.1 p.2).1 < ((G e).comp p'.1 p'.2).1 →
          x < (((G e).comp p.1 p.2).1 + ((G e).comp p'.1 p'.2).1) / 2)} := ⟨_, rfl⟩
  have hV : ∀ p ∈ ps, V p ∈ 𝓝 ((G e).comp p.1 p.2).1 := by
    intro p hp
    obtain ⟨-, h0, h1⟩ := hlevp p hp
    rw [hVdef]
    have hlist : ∀ᶠ x in 𝓝 ((G e).comp p.1 p.2).1, ∀ p' ∈ ps,
        (((G e).comp p'.1 p'.2).1 < ((G e).comp p.1 p.2).1 →
          (((G e).comp p'.1 p'.2).1 + ((G e).comp p.1 p.2).1) / 2 < x) ∧
        (((G e).comp p.1 p.2).1 < ((G e).comp p'.1 p'.2).1 →
          x < (((G e).comp p.1 p.2).1 + ((G e).comp p'.1 p'.2).1) / 2) := by
      refine (eventually_all_finite (List.finite_toSet ps)).2 fun p' _ => ?_
      by_cases ha : ((G e).comp p'.1 p'.2).1 < ((G e).comp p.1 p.2).1
      · have hb : ¬ ((G e).comp p.1 p.2).1 < ((G e).comp p'.1 p'.2).1 := not_lt.2 ha.le
        filter_upwards [eventually_gt_nhds (show (((G e).comp p'.1 p'.2).1 +
          ((G e).comp p.1 p.2).1) / 2 < ((G e).comp p.1 p.2).1 by linarith)] with x hx
        exact ⟨fun _ => hx, fun h => absurd h hb⟩
      · by_cases hb : ((G e).comp p.1 p.2).1 < ((G e).comp p'.1 p'.2).1
        · filter_upwards [eventually_lt_nhds (show ((G e).comp p.1 p.2).1 <
            (((G e).comp p.1 p.2).1 + ((G e).comp p'.1 p'.2).1) / 2 by linarith)] with x hx
          exact ⟨fun h => absurd h ha, fun _ => hx⟩
        · exact Eventually.of_forall fun x => ⟨fun h => absurd h ha, fun h => absurd h hb⟩
    filter_upwards [eventually_gt_nhds h0, eventually_lt_nhds h1, hlist] with x hx0 hx1 hxl
    exact ⟨hx0, hx1, hxl⟩
  -- the windows of the points
  have hwin : ∀ p : (Fin a ⊕ Fin c) × ℝ, ∃ δ : ℝ, p ∈ ps → 0 < δ ∧
      ∀ᶠ q : ℝ × ℝ in 𝓝 (e, z₀), q.2 ∈ Icc 0 (G e).height →
        ∃ τ ∈ familyDomain (a := a) (c := c) p.1, |τ - p.2| < δ ∧
          ((G q.1).comp p.1 τ).2.2 = q.2 ∧
          (∀ t, |t - p.2| < δ → ((G q.1).comp p.1 t).2.2 = q.2 → t = τ) ∧
          ((G q.1).comp p.1 τ).1 ∈ V p ∧
          0 < (deriv ((G e).comp p.1) p.2).2.2 * (deriv ((G q.1).comp p.1) τ).2.2 := by
    intro p
    by_cases hp : p ∈ ps
    · obtain ⟨δ, hδ, hev⟩ := exists_levelWindow hG p.1 (hps p hp) (hregp p hp) (hV p hp)
      rw [(hlevp p hp).1] at hev
      exact ⟨δ, fun _ => ⟨hδ, hev⟩⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose δ hδ using hwin
  have H1 := (eventually_all_finite (List.finite_toSet ps)).2 fun p hp => (hδ p hp).2
  have H2 := eventually_levelParam hG hclear ps hps hlev δ fun p hp => (hδ p hp).1
  filter_upwards [H1, H2] with q h1 h2 hz
  choose! τ hτ using fun p hp => h1 p hp hz
  have hxV : ∀ p ∈ ps, ((G q.1).comp p.1 (τ p)).1 ∈ V p := fun p hp => (hτ p hp).2.2.2.2.1
  -- every point of the new level over the closed window is one of the continued points
  have key : ∀ κ, ∀ t ∈ Icc (0 : ℝ) 1, ((G q.1).comp κ t).2.2 = q.2 →
      (x₀ ≤ ((G q.1).comp κ t).1 ∧ ((G q.1).comp κ t).1 ≤ x₁ ∨
        ((G q.1).comp κ t).1 = x₀ ∨ ((G q.1).comp κ t).1 = x₁) →
      ∃ p ∈ ps, ((G q.1).comp κ t, deriv ((G q.1).comp κ) t) =
        ((G q.1).comp p.1 (τ p), deriv ((G q.1).comp p.1) (τ p)) := by
    intro κ t ht hzt hxt
    obtain ⟨p, hp, rfl, t', ht', hc, hd⟩ := h2 κ t ht hzt hxt
    have h3 : t' = τ p := (hτ p hp).2.2.2.1 t' ht' (by rw [hc]; exact hzt)
    rw [h3] at hc hd
    exact ⟨p, hp, by rw [hc, hd]⟩
  refine ⟨?_, ps.map (fun p => ((G q.1).comp p.1 (τ p), deriv ((G q.1).comp p.1) (τ p))),
    ?_, ?_, ?_, ?_⟩
  · intro j hj hjz
    obtain ⟨κ, t, ht, rfl⟩ := (G q.1).mem_jets_iff_comp.1 hj
    constructor
    · intro hx
      obtain ⟨p, hp, hpe⟩ := key κ t ht hjz (Or.inr (Or.inl hx))
      have h3 := hxV p hp
      rw [hVdef] at h3
      have h4 : ((G q.1).comp κ t).1 = ((G q.1).comp p.1 (τ p)).1 :=
        congrArg (fun j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => j.1.1) hpe
      have h5 : x₀ < ((G q.1).comp p.1 (τ p)).1 := h3.1
      rw [← h4] at h5
      exact absurd hx h5.ne'
    · intro hx
      obtain ⟨p, hp, hpe⟩ := key κ t ht hjz (Or.inr (Or.inr hx))
      have h3 := hxV p hp
      rw [hVdef] at h3
      have h4 : ((G q.1).comp κ t).1 = ((G q.1).comp p.1 (τ p)).1 :=
        congrArg (fun j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => j.1.1) hpe
      have h5 : ((G q.1).comp p.1 (τ p)).1 < x₁ := h3.2.1
      rw [← h4] at h5
      exact absurd hx h5.ne
  · intro j
    rw [List.mem_map]
    constructor
    · rintro ⟨p, hp, rfl⟩
      have h3 := hxV p hp
      rw [hVdef] at h3
      exact ⟨comp_mem_jets _ _ (hτ p hp).1, (hτ p hp).2.2.1, h3.1, h3.2.1⟩
    · rintro ⟨hj, hjz, hx0, hx1⟩
      obtain ⟨κ, t, ht, rfl⟩ := (G q.1).mem_jets_iff_comp.1 hj
      obtain ⟨p, hp, hpe⟩ := key κ t ht hjz (Or.inl ⟨hx0.le, hx1.le⟩)
      exact ⟨p, hp, hpe.symm⟩
  · rw [List.pairwise_map]
    refine hpwp.imp_of_mem ?_
    intro p p' hp hp' hlt
    have h3 := hxV p hp
    have h4 := hxV p' hp'
    rw [hVdef] at h3 h4
    have h5 := (h3.2.2 p' hp').2 hlt
    have h6 := (h4.2.2 p hp).1 hlt
    exact h5.trans h6
  · intro j hj
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hj
    exact right_ne_zero_of_mul (hτ p hp).2.2.2.2.2.ne'
  · unfold jetSigns
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun p hp => ?_
    exact decide_eq_decide.2 (neg_iff_neg_of_mul_pos (hτ p hp).2.2.2.2.2)

end TangleB
