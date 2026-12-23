/-
The colours of legs given by a colouring of a projection.
-/
import Canon.Lemmas.SurfaceKnot.GermCocycle
import Canon.Lemmas.SurfaceKnot.Colouring
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-!
# The colour of a leg from a colouring of a projection

A leg starts in a seed of the cocycle of the colouring; the colour found there is carried along
the leg to its end above the surface, where the cocycle is trivial.  The result depends only on
the homotopy class of the leg.

## Main definitions

* `SurfaceKnot.Family.legValue`: the carried colour of a leg.

## Main results

* `SurfaceKnot.Family.IsGermCocycle.legValue_eq`: it is found from every seed;
* `SurfaceKnot.Family.IsGermCocycle.legValue_eq_of_joined`: homotopic legs have one colour.
-/

noncomputable section

open Set Filter Topology Quandles unitInterval
open IsLocalCocycle (Follows)

namespace SurfaceKnot

/-- A leg from a parameter onwards, as a map into the complement. -/
def Leg.tail {S : Set E4} {R : ℝ} (γ : Leg S R) (κ : I) (hκ : κ ≠ 0) (s : I) : ↥Sᶜ :=
  ⟨γ.1 (max κ s), γ.2.2.2 _ fun h => hκ (le_antisymm (h ▸ le_max_left κ s) κ.2.1)⟩

theorem Leg.continuous_tail {S : Set E4} {R : ℝ} (γ : Leg S R) (κ : I) (hκ : κ ≠ 0) :
    Continuous (γ.tail κ hκ) :=
  (γ.1.continuous.comp (continuous_const.max continuous_id)).subtype_mk _

/-- A property that holds near the start holds up to a positive parameter. -/
theorem exists_ne_zero_forall_le {p : I → Prop} (h : ∀ᶠ s in 𝓝 (0 : I), p s) :
    ∃ κ : I, κ ≠ 0 ∧ ∀ s ≤ κ, p s := by
  obtain ⟨r, hr, hp⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨⟨min (r / 2) 1, le_min (by linarith) zero_le_one, min_le_right _ _⟩, fun h0 => ?_,
    fun s hs => hp ?_⟩
  · have h1 : min (r / 2) 1 = (0 : ℝ) := congrArg Subtype.val h0
    exact (lt_min (by linarith) one_pos : (0 : ℝ) < min (r / 2) 1).ne' h1
  · rw [Subtype.dist_eq, Icc.coe_zero, Real.dist_eq, sub_zero, abs_of_nonneg s.2.1]
    have : (s : ℝ) ≤ min (r / 2) 1 := hs
    linarith [min_le_left (r / 2) 1]

namespace Family

variable {M : Type*} [TopologicalSpace M] {A : Atlas M} {e : Family A} {t R : ℝ}
  {X : Type*} [Quandle X]

variable (e t) in
/-- The colour carried along a leg from a seed at its start. -/
def IsLegValue (c : M → X)
    (φ : ↥(e.surface t)ᶜ → ↥(e.surface t)ᶜ → Quandle.automorphisms X)
    (γ : Leg (e.surface t) R) (x : X) : Prop :=
  ∃ U v, e.IsSeed t c φ U v ∧ ∃ (κ : I) (hκ : κ ≠ 0), (∀ s ≤ κ, γ.1 s ∈ U) ∧
    ∃ ν : I → X, Follows φ (γ.tail κ hκ) ν ∧ ν 0 = v (γ.tail κ hκ 0) ∧ ν 1 = x

variable (e t) in
/-- The carried colour of a leg. -/
def legValue [Nonempty X] (c : M → X)
    (φ : ↥(e.surface t)ᶜ → ↥(e.surface t)ᶜ → Quandle.automorphisms X)
    (γ : Leg (e.surface t) R) : X :=
  Classical.epsilon (e.IsLegValue t c φ γ)

/-- A seed is carried along its part of a path. -/
theorem IsSeed.follows_comp {c : M → X}
    {φ : ↥(e.surface t)ᶜ → ↥(e.surface t)ᶜ → Quandle.automorphisms X} {U : Set E4}
    {v : ↥(e.surface t)ᶜ → X} (hv : e.IsSeed t c φ U v) {T : Type*} [TopologicalSpace T]
    {γ : T → ↥(e.surface t)ᶜ} (hγ : Continuous γ) (hU : ∀ s, (γ s).1 ∈ U) :
    Follows φ γ (v ∘ γ) :=
  fun s => (hγ.tendsto s).eventually (hv.follows (γ s) (hU s))

/-- Near the heights above the surface the cocycle is trivial. -/
theorem IsGermCocycle.eventually_smul_eq_of_high {c : M → X}
    {φ : ↥(e.surface t)ᶜ → ↥(e.surface t)ᶜ → Quandle.automorphisms X}
    (hφ : e.IsGermCocycle t c φ) (h : e.IsRegularAt t) (hR : ∀ a, e.level t a ≤ R)
    {y : ↥(e.surface t)ᶜ} (hy : R < lastCoord y.1) :
    ∀ᶠ z in 𝓝 y, ∀ x : X, φ y z • x = x := by
  have hoff : ∀ z : ↥(e.surface t)ᶜ, R < lastCoord z.1 → z ∉ e.belowBranch t :=
    fun z hz ⟨b, _, _, hlt⟩ => (hlt.trans_le (hR b)).not_gt hz
  have hnil : e.sheetsAbove t y.1 = [] := List.eq_nil_iff_forall_not_mem.2 fun d hd =>
    ((h.mem_sheetsAbove.1 hd).2.trans_le (hR d)).not_gt hy
  filter_upwards [((lastCoord.continuous.comp continuous_subtype_val).tendsto y).eventually_const_lt
    hy] with z hz x
  rw [hφ.apply_eq y (hoff y hy) z (hoff z hz), sheetFlip, hnil]
  rfl

namespace IsGermCocycle

variable [CompactSpace M] [T2Space M] {c : M → X}
  {φ : ↥(e.surface t)ᶜ → ↥(e.surface t)ᶜ → Quandle.automorphisms X}
  (hφ : e.IsGermCocycle t c φ) (hc : e.IsGermColouring t c) (h : e.IsRegularAt t)
  (hfin : {b | ¬ e.IsImmersedAt t b}.Finite)

include hφ hc h hfin in
/-- Every leg has a carried colour. -/
theorem exists_isLegValue (γ : Leg (e.surface t) R) : ∃ x, e.IsLegValue t c φ γ x := by
  obtain ⟨a, ha⟩ := γ.2.1
  obtain ⟨U, v, hv, haU⟩ := hφ.exists_isSeed hc h hfin a
  obtain ⟨κ, hκ, hκU⟩ := exists_ne_zero_forall_le
    ((γ.1.continuous.tendsto 0).eventually (hv.isOpen.mem_nhds (ha ▸ haU)))
  obtain ⟨ν, hν, hν0⟩ := hφ.isLocalCocycle.exists_follows (γ.continuous_tail κ hκ)
    (v (γ.tail κ hκ 0))
  exact ⟨ν 1, U, v, hv, κ, hκ, hκU, ν, hν, hν0, rfl⟩

omit [T2Space M] in
include hfin in
/-- The carried colour does not depend on the seed or the parameter. -/
theorem isLegValue_unique {γ : Leg (e.surface t) R} {x x' : X}
    (hx : e.IsLegValue t c φ γ x) (hx' : e.IsLegValue t c φ γ x')
    (hloc : IsLocalCocycle φ) : x = x' := by
  obtain ⟨U, v, hv, κ, hκ, hκU, ν, hν, hν0, rfl⟩ := hx
  obtain ⟨U', v', hv', κ', hκ', hκU', ν', hν', hν'0, rfl⟩ := hx'
  obtain ⟨a, ha⟩ := γ.2.1
  have haU : e.toFun t a ∈ U := ha ▸ hκU 0 κ.2.1
  have haU' : e.toFun t a ∈ U' := ha ▸ hκU' 0 κ'.2.1
  obtain ⟨N, hN, hNsub⟩ := mem_comap.1 (eventually_eq_of_eq_off_lines hfin hv hv' haU haU')
  obtain ⟨τ, hτ, hτN⟩ := exists_ne_zero_forall_le
    ((γ.1.continuous.tendsto 0).eventually (show ∀ᶠ w in 𝓝 (γ.1 0), w ∈ N from ha ▸ hN))
  set ρ := min τ (min κ κ')
  have hρ : ρ ≠ 0 := fun h0 => by
    rcases min_choice τ (min κ κ') with h1 | h1
    · exact hτ (h1.symm.trans h0)
    · rcases min_choice κ κ' with h2 | h2
      exacts [hκ (h2.symm.trans (h1.symm.trans h0)), hκ' (h2.symm.trans (h1.symm.trans h0))]
  have key : ∀ (μ : I → X) (W : Set E4) (w : ↥(e.surface t)ᶜ → X) (s₁ : I) (hs₁ : s₁ ≠ 0),
      ρ ≤ s₁ → e.IsSeed t c φ W w → (∀ s ≤ s₁, γ.1 s ∈ W) →
      Follows φ (γ.tail s₁ hs₁) μ → μ 0 = w (γ.tail s₁ hs₁ 0) →
      ∀ ν₀ : I → X, Follows φ (γ.tail ρ hρ) ν₀ → ν₀ 0 = w (γ.tail ρ hρ 0) → ν₀ 1 = μ 1 := by
    intro μ W w s₁ hs₁ hle hw hW hμ hμ0 ν₀ hν₀ hν₀0
    have hmax : Continuous fun s : I => max s₁ s := continuous_const.max continuous_id
    have hmin : Continuous fun s : I => min s₁ s := continuous_const.min continuous_id
    have htail : γ.tail ρ hρ ∘ (fun s => max s₁ s) = γ.tail s₁ hs₁ := funext fun s =>
      Subtype.ext (congrArg γ.1 (max_eq_right (hle.trans (le_max_left _ _))))
    have hstart : ν₀ ∘ (fun s => min s₁ s) = w ∘ γ.tail ρ hρ ∘ fun s => min s₁ s :=
      (hν₀.comp hmin).eq (hw.follows_comp ((γ.continuous_tail ρ hρ).comp hmin)
        fun s => hW _ (max_le hle (min_le_left _ _))) (s₀ := 0) (by
          simp [hν₀0])
    have hs : ν₀ s₁ = μ 0 := by
      have h1 := congrFun hstart 1
      simp only [Function.comp_apply, min_eq_left (show s₁ ≤ 1 from s₁.2.2)] at h1
      rw [h1, hμ0]
      refine congrArg w (Subtype.ext (congrArg γ.1 ?_))
      rw [max_eq_right hle, max_eq_left (show 0 ≤ s₁ from s₁.2.1)]
    have h2 := congrFun ((htail ▸ hν₀.comp hmax).eq hμ (s₀ := 0)
      (by simp [hs])) 1
    simpa [max_eq_right (show s₁ ≤ 1 from s₁.2.2)] using h2
  obtain ⟨ν₀, hν₀, hν₀0⟩ := hloc.exists_follows (γ.continuous_tail ρ hρ) (v (γ.tail ρ hρ 0))
  rw [← key ν U v κ hκ ((min_le_right _ _).trans (min_le_left _ _)) hv hκU hν hν0 ν₀ hν₀ hν₀0]
  refine key ν' U' v' κ' hκ' ((min_le_right _ _).trans (min_le_right _ _)) hv' hκU' hν' hν'0
    ν₀ hν₀ (hν₀0.trans ?_)
  refine hNsub (show (γ.tail ρ hρ 0).1 ∈ N from hτN _ ?_)
  rw [max_eq_left (show 0 ≤ ρ from ρ.2.1)]
  exact min_le_left _ _

include hφ hc h hfin in
/-- The carried colour is found from every seed. -/
theorem legValue_eq [Nonempty X] {γ : Leg (e.surface t) R} {x : X}
    (hx : e.IsLegValue t c φ γ x) : e.legValue t c φ γ = x :=
  isLegValue_unique hfin (Classical.epsilon_spec (hφ.exists_isLegValue hc h hfin γ)) hx
    hφ.isLocalCocycle

include hφ hc h hfin in
/-- Homotopic legs have one carried colour. -/
theorem legValue_eq_of_joined [Nonempty X] (hR : ∀ a, e.level t a ≤ R)
    {γ γ' : Leg (e.surface t) R} (hj : Joined γ γ') :
    e.legValue t c φ γ = e.legValue t c φ γ' := by
  obtain ⟨P⟩ := hj
  suffices hlc : IsLocallyConstant fun r => e.legValue t c φ (P r) by
    have := hlc.apply_eq_of_preconnectedSpace 0 1
    simpa using this
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun r₀ => ?_
  obtain ⟨a, ha⟩ := (P r₀).2.1
  obtain ⟨U, v, hv, haU⟩ := hφ.exists_isSeed hc h hfin a
  have hev : Continuous fun q : I × I => (P q.1).1 q.2 :=
    continuous_eval.comp ((continuous_subtype_val.comp (P.continuous.comp continuous_fst)).prodMk
      continuous_snd)
  have hbox := (hev.tendsto (r₀, 0)).eventually (hv.isOpen.mem_nhds
    (show (P r₀).1 0 ∈ U from ha ▸ haU))
  rw [nhds_prod_eq] at hbox
  obtain ⟨p, hp, q, hq, hpq⟩ := Filter.eventually_prod_iff.1 hbox
  obtain ⟨κ, hκ, hκq⟩ := exists_ne_zero_forall_le hq
  have hν : ∀ r : {r // p r}, ∃ ν : I → X,
      Follows φ ((P r.1).tail κ hκ) ν ∧ ν 0 = v ((P r.1).tail κ hκ 0) := fun r =>
    hφ.isLocalCocycle.exists_follows ((P r.1).continuous_tail κ hκ) _
  choose ν hν hν0 using hν
  have hval : ∀ r : {r // p r}, e.legValue t c φ (P r.1) = ν r 1 := fun r =>
    hφ.legValue_eq hc h hfin
      ⟨U, v, hv, κ, hκ, fun s hs => hpq r.2 (hκq s hs), ν r, hν r, hν0 r, rfl⟩
  let F : {r // p r} × I → ↥(e.surface t)ᶜ := fun q => (P q.1.1).tail κ hκ q.2
  have hF : Continuous F := (hev.comp ((continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_const.max continuous_snd))).subtype_mk _
  have hfol : Follows φ F fun q => ν q.1 q.2 := by
    have : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
    refine hφ.isLocalCocycle.follows_prod hF (fun r => hν r) fun r => ⟨0, ?_⟩
    have hlow : ∀ (r' : {r // p r}) (s : I), s < κ → ν r' s = v ((P r'.1).tail κ hκ s) := by
      intro r' s hs
      have hmin : Continuous fun u : I => min κ u := continuous_const.min continuous_id
      have h1 := congrFun ((hν r').comp hmin |>.eq
        (hv.follows_comp (((P r'.1).continuous_tail κ hκ).comp hmin) fun u =>
          hpq r'.2 (hκq _ (max_le le_rfl (min_le_left _ _))))
        (s₀ := 0) (by simp [hν0 r'])) s
      simpa [min_eq_right hs.le] using h1
    have hU : (F (r, 0)).1 ∈ U := hpq r.2 (hκq _ (max_le le_rfl (show 0 ≤ κ from κ.2.1)))
    have hκpos : (0 : I) < κ := lt_of_le_of_ne κ.2.1 (Ne.symm hκ)
    filter_upwards [(hF.tendsto (r, 0)).eventually (hv.follows _ hU),
      (continuous_snd.tendsto (r, (0 : I))).eventually (Iio_mem_nhds hκpos)] with q hq hs
    rw [hlow q.1 q.2 hs, hν0 r]
    exact hq
  have hr₀ : p r₀ := hp.self_of_nhds
  have h1 : ∀ᶠ r : {r // p r} in 𝓝 ⟨r₀, hr₀⟩, ν r 1 = ν ⟨r₀, hr₀⟩ 1 := by
    have hpair : Continuous fun r : {r // p r} => (r, (1 : I)) := by fun_prop
    have hhigh := hφ.eventually_smul_eq_of_high h hR (y := F (⟨r₀, hr₀⟩, 1)) (by
      show R < lastCoord ((P r₀).1 (max κ 1))
      rw [max_eq_right (show κ ≤ 1 from κ.2.2)]
      exact (P r₀).2.2.1)
    filter_upwards [(hpair.tendsto _).eventually (hfol (⟨r₀, hr₀⟩, 1)),
      ((hF.comp hpair).tendsto _).eventually hhigh] with r hr hr'
    rw [hr]
    exact (hr' _).symm
  rw [nhds_subtype_eq_comap, eventually_comap] at h1
  filter_upwards [h1, hp] with r hr hrp
  rw [hval ⟨r, hrp⟩, hval ⟨r₀, hr₀⟩]
  exact hr ⟨r, hrp⟩ rfl

end IsGermCocycle

end Family

end SurfaceKnot
