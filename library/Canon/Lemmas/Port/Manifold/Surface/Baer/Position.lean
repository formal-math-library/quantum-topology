import Canon.Lemmas.Port.Manifold.Surface.Baer.Chord
import Canon.Lemmas.Port.Notions.Manifold.Surface.MappingClassGroup
import Canon.Lemmas.Port.Notions.Skein.Curves

/-!
# Curves in position to a necklace

A closed curve is in position relative to a pinned set when outside it the curve meets the
necklace in transversal crossings of single circles and when the pinned points of the curve on
the necklace are isolated meetings. Then there are finitely many crossings, each of which changes
the sign of the function of its circle and keeps that of the other one.

## Main definitions

* `Port.Necklace.IsPosition`: transversality to the necklace outside the pinned set.
* `Port.Necklace.crossingCount`: the number of crossings in one period.
* `Port.Necklace.side`: on which side of the circles of one function a point lies.
* `Port.Necklace.Reaches`: related by an isotopy which fixes the pinned set.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff Real

namespace Port.Necklace

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] {n : ℕ}
  (N : Necklace F n)

/-- Outside `P` the curve meets the necklace in crossings only, and its times in `P` are isolated
among the meetings. -/
structure IsPosition (P : Set F) (β : SimpleClosedCurve (𝓡 2) F) : Prop where
  crossing : ∀ t, β t ∈ N.graph → β t ∉ P → ∃ i, N.IsCrossing β t i
  pin : ∀ t, β t ∈ P → ∀ᶠ u in 𝓝[≠] t, β u ∉ N.graph

/-- The times at which the curve meets the necklace. -/
def events (β : ℝ → F) : Set ℝ := β ⁻¹' N.graph

/-- The times in one period at which the curve meets the necklace outside `P`. -/
def crossings (P : Set F) (β : ℝ → F) : Set ℝ := {t ∈ Ico (0 : ℝ) 1 | β t ∈ N.graph ∧ β t ∉ P}

/-- The number of crossings in one period. -/
def crossingCount (P : Set F) (β : ℝ → F) : ℕ := (N.crossings P β).ncard

/-- Whether the function `b` is positive at the point. -/
def side (b : Bool) (x : F) : Bool := decide (0 < N.height b x)

/-- The curve `γ` is the image of `β` under a map isotopic to the identity fixing `P`. -/
def Reaches (P : Set F) (β γ : SimpleClosedCurve (𝓡 2) F) : Prop :=
  ∃ h : F → F, IsSmoothlyIsotopicToId (𝓡 2) P h ∧ ∀ t, γ t = h (β t)

variable {N}

/-- A point off the graph is in the quarter of its sides. -/
theorem mem_quarter_side {x : F} (hx : x ∉ N.graph) :
    x ∈ N.quarter (N.side false x, N.side true x) := by
  simp only [N.mem_graph_iff, not_exists] at hx
  constructor <;> simp only [side]
  · rcases lt_or_gt_of_ne (hx false) with h | h <;> simp [h, h.not_gt]
  · rcases lt_or_gt_of_ne (hx true) with h | h <;> simp [h, h.not_gt]

/-- Near a crossing the curve is off the necklace; the function of the circle changes its sign
and the other one keeps it. -/
theorem IsCrossing.eventually_side {u : ℝ → F} {t : ℝ} {i : ZMod n} (h : N.IsCrossing u t i) :
    (∀ᶠ s in 𝓝[≠] t, u s ∉ N.graph) ∧
    (∀ᶠ s in 𝓝 t, N.side (!N.plane i) (u s) = N.side (!N.plane i) (u t)) ∧
    ∃ b, (∀ᶠ s in 𝓝[<] t, N.side (N.plane i) (u s) = b) ∧
      ∀ᶠ s in 𝓝[>] t, N.side (N.plane i) (u s) = !b := by
  obtain ⟨γ, hγ, he, h0, hd, hs⟩ := h
  set f : ℝ → ℝ := fun τ => (γ τ).2 with hf
  set g : ℝ → ℝ := fun τ => Real.sin (2 * π * (γ τ).1) with hg
  have hfd : HasDerivAt f (deriv f t) t :=
    ((hγ.snd.differentiableAt (by simp))).hasDerivAt
  have hgc : ContinuousAt g t := by
    have := hγ.continuousAt.fst
    fun_prop
  have hpos : ∀ {b : Bool} {s : ℝ} {r : ℝ},
      SignType.sign (N.height b (u s)) = SignType.sign r → N.side b (u s) = decide (0 < r) :=
    fun {b s r} e => decide_eq_decide.2 (by rw [← sign_eq_one_iff, e, sign_eq_one_iff])
  have hP : ∀ᶠ s in 𝓝 t, SignType.sign (N.height (N.plane i) (u s)) = SignType.sign (f s) ∧
      SignType.sign (N.height (!N.plane i) (u s)) = SignType.sign (g s) := by
    filter_upwards [he] with s hs
    rw [hs, comp_apply, ← Prod.mk.eta (p := γ s)]
    exact ⟨N.sign_height _ _ _, N.sign_height_not _ _ _⟩
  have hgs : ∀ᶠ s in 𝓝 t, (0 < g s ↔ 0 < g t) ∧ g s ≠ 0 := by
    rcases lt_or_gt_of_ne (show g t ≠ 0 from hs) with h | h
    · filter_upwards [hgc.eventually (gt_mem_nhds h)] with s hs
      exact ⟨iff_of_false hs.not_gt h.not_gt, hs.ne⟩
    · filter_upwards [hgc.eventually (lt_mem_nhds h)] with s hs
      exact ⟨iff_of_true hs h, hs.ne'⟩
  have hfne : ∀ᶠ s in 𝓝[≠] t, f s ≠ 0 := hfd.eventually_ne hd
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hP.filter_mono nhdsWithin_le_nhds, hgs.filter_mono nhdsWithin_le_nhds, hfne]
      with s ⟨h1, h2⟩ hgs hfs hmem
    obtain ⟨b, hb⟩ := N.mem_graph_iff.1 hmem
    rcases eq_or_ne b (N.plane i) with rfl | hne
    · rw [hb, sign_zero, eq_comm, sign_eq_zero_iff] at h1
      exact hfs h1
    · rw [← Bool.eq_not.2 hne, hb, sign_zero, eq_comm, sign_eq_zero_iff] at h2
      exact hgs.2 h2
  · filter_upwards [hP, hgs] with s h1 h2
    rw [hpos h1.2, hpos hP.self_of_nhds.2, decide_eq_decide]
    exact h2.1
  · have hslope := hfd.tendsto_slope
    have key : ∀ᶠ s in 𝓝[≠] t, 0 < (f s) * deriv f t / (s - t) := by
      have h2 : Tendsto (fun s => slope f t s * deriv f t) (𝓝[≠] t)
          (𝓝 (deriv f t * deriv f t)) := hslope.mul_const _
      filter_upwards [h2.eventually (lt_mem_nhds (mul_self_pos.2 hd))] with s hs
      rwa [slope_def_field, show f t = 0 from h0, sub_zero, div_mul_eq_mul_div] at hs
    refine ⟨decide (deriv f t < 0), ?_, ?_⟩
    · filter_upwards [hP.filter_mono nhdsWithin_le_nhds,
        key.filter_mono (nhdsWithin_mono _ fun s hs => ne_of_lt hs), self_mem_nhdsWithin]
        with s h1 h2 (h3 : s < t)
      rw [hpos h1.1, decide_eq_decide]
      have h2 : 0 < -(f s * deriv f t) := by
        have := div_pos_iff.1 h2
        rcases this with ⟨_, h⟩ | ⟨h, _⟩ <;> linarith
      constructor <;> intro h <;> nlinarith
    · filter_upwards [hP.filter_mono nhdsWithin_le_nhds,
        key.filter_mono (nhdsWithin_mono _ fun s hs => ne_of_gt hs), self_mem_nhdsWithin]
        with s h1 h2 (h3 : t < s)
      rw [hpos h1.1, ← decide_not, decide_eq_decide, not_lt]
      have h2 : 0 < f s * deriv f t := (div_pos_iff_of_pos_right (sub_pos.2 h3)).1 h2
      constructor <;> intro h <;> nlinarith

/-- Adding whole turns keeps a crossing. -/
theorem IsCrossing.add_int {u : ℝ → F} (hu : Periodic u 1) {t : ℝ} {i : ZMod n}
    (h : N.IsCrossing u t i) (m : ℤ) : N.IsCrossing u (t + m) i := by
  obtain ⟨γ, hγ, he, h0, hd, hs⟩ := h
  have hc : Tendsto (fun τ : ℝ => τ - m) (𝓝 (t + m)) (𝓝 t) :=
    (continuous_sub_right (m : ℝ)).tendsto' _ _ (by simp)
  refine ⟨fun τ => γ (τ - m), ?_, ?_, by simpa using h0, ?_, by simpa using hs⟩
  · exact ContDiffAt.comp (t + m) (g := γ) (by simpa using hγ) (contDiffAt_id.sub contDiffAt_const)
  · filter_upwards [hc.eventually he] with τ hτ
    rw [← hu.sub_int_mul_eq (n := m) (x := τ), mul_one]
    exact hτ
  · rw [deriv_comp_sub_const (f := fun τ => (γ τ).2)]
    simpa using hd

namespace IsPosition

variable {P : Set F} {β : SimpleClosedCurve (𝓡 2) F} (hβ : N.IsPosition P β)
include hβ

/-- The meetings with the necklace are isolated. -/
theorem eventually_notMem (t : ℝ) : ∀ᶠ u in 𝓝[≠] t, β u ∉ N.graph := by
  by_cases ht : β t ∈ P
  · exact hβ.pin t ht
  by_cases hg : β t ∈ N.graph
  · obtain ⟨i, hi⟩ := hβ.crossing t hg ht
    exact hi.eventually_side.1
  · have hcl : IsOpen N.graphᶜ := by
      have h : N.graphᶜ = ⋂ b, {x | N.height b x ≠ 0} := by ext x; simp [N.mem_graph_iff]
      rw [h]
      exact isOpen_iInter_of_finite fun b => isOpen_ne_fun (N.height b).continuous continuous_const
    exact nhdsWithin_le_nhds
      (β.contMDiff_toFun.continuous.continuousAt.eventually_mem (hcl.mem_nhds hg))

/-- A bounded interval holds finitely many meetings. -/
theorem finite_events (a b : ℝ) : (Icc a b ∩ N.events β).Finite := by
  refine by_contra fun hinf => ?_
  obtain ⟨x, -, hx⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf isCompact_Icc
    inter_subset_left
  exact accPt_iff_frequently_nhdsNE.1 hx ((hβ.eventually_notMem x).mono fun u hu h => hu h.2)

/-- There are finitely many crossings in a period. -/
theorem finite_crossings : (N.crossings P β).Finite :=
  (hβ.finite_events 0 1).subset fun _ h => ⟨Ico_subset_Icc_self h.1, h.2.1⟩

end IsPosition

/-- Reaching is reflexive. -/
theorem Reaches.refl (P : Set F) (β : SimpleClosedCurve (𝓡 2) F) : Reaches P β β :=
  ⟨id, .id P, fun _ => rfl⟩

/-- Reaching is transitive. -/
theorem Reaches.trans {P : Set F} {β γ δ : SimpleClosedCurve (𝓡 2) F} (h : Reaches P β γ)
    (h' : Reaches P γ δ) : Reaches P β δ := by
  obtain ⟨f, hf, e⟩ := h
  obtain ⟨g, hg, e'⟩ := h'
  exact ⟨g ∘ f, hg.comp hf, fun t => by rw [e', e]; rfl⟩

/-- The image of a curve under a map isotopic to the identity is a curve which is reached. -/
theorem exists_reaches {P : Set F} (β : SimpleClosedCurve (𝓡 2) F) {h : F → F}
    (hh : IsSmoothlyIsotopicToId (𝓡 2) P h) :
    ∃ γ : SimpleClosedCurve (𝓡 2) F, Reaches P β γ ∧ ∀ t, γ t = h (β t) := by
  obtain ⟨H, G, hH, hG, hGH, -, -, -, h1⟩ := id hh
  have hs : ContMDiff (𝓡 2) (𝓡 2) ∞ h := by
    rw [show h = fun x => H (1, x) from funext fun x => (h1 x).symm]
    exact hH.comp (contMDiff_const.prodMk contMDiff_id)
  have hgs : ContMDiff (𝓡 2) (𝓡 2) ∞ fun x => G (1, x) :=
    hG.comp (contMDiff_const.prodMk contMDiff_id)
  have hinv : ∀ x, G (1, h x) = x := fun x => by rw [← h1]; exact hGH 1 x
  let γ : SimpleClosedCurve (𝓡 2) F :=
    { toFun := h ∘ β
      contMDiff_toFun := hs.comp β.contMDiff_toFun
      periodic := fun t => by simp [β.periodic t]
      injective_mod := fun a b e => β.injective_mod a b
        (by simpa [hinv] using congrArg (fun x => G (1, x)) e)
      immersion := fun t h0 => by
        refine β.immersion t ?_
        have hd : ∀ {f : ℝ → F}, ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ f →
            MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) f t := fun hf => hf.mdifferentiable (by simp) t
        have hc := mfderiv_comp t (hgs.mdifferentiable (by simp) _)
          (hd (hs.comp β.contMDiff_toFun))
        rw [show (fun x => G (1, x)) ∘ (h ∘ β.toFun) = β.toFun from
          funext fun u => hinv _] at hc
        refine (congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L (1 : ℝ)) hc).trans ?_
        exact (congrArg (fun v => mfderiv (𝓡 2) (𝓡 2) (fun x => G (1, x)) (h (β t)) v) h0).trans
          (ContinuousLinearMap.map_zero _) }
  exact ⟨γ, ⟨h, hh, fun _ => rfl⟩, fun _ => rfl⟩

end Port.Necklace

end
