/-
Potentials of real combinations of the turns of functions without zeros.
-/
import Canon.Lemmas.Topology.WindingHom
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Potentials of combinations of turns

Let `f e` be finitely many functions without zeros and `α e` real numbers.  If `∑ e, α e` times
the turn of `f e` vanishes on the loops off a closed set which separates nowhere locally, then
this number is the increase of one function along all paths, on the set and off it.

## Main definitions

* `SkeinStructure.GraphBasis.pathTurn`: the combination of the turns along a path.

## Main results

* `SkeinStructure.GraphBasis.exists_pathTurn_eq_sub`
-/

open Set Filter Topology Complex

noncomputable section

namespace SkeinStructure.GraphBasis

variable {X : Type*} [TopologicalSpace X] {E : Type*} [Fintype E]

/-- The combination with the coefficients `α` of the changes of the arguments of the `f e` along
the path `γ`. -/
def pathTurn (f : E → X → ℂ) (α : E → ℝ) {x y : X} (γ : Path x y) : ℝ :=
  ∑ e, α e * (pathLogChange (f e) γ).im

variable {f : E → X → ℂ} {α : E → ℝ}

/-- The combination is additive. -/
theorem pathTurn_trans (hf : ∀ e, Continuous (f e)) (h0 : ∀ e x, f e x ≠ 0) {x y z : X}
    (γ : Path x y) (γ' : Path y z) :
    pathTurn f α (γ.trans γ') = pathTurn f α γ + pathTurn f α γ' := by
  simp [pathTurn, pathLogChange_trans (hf _) (h0 _), mul_add, Finset.sum_add_distrib]

/-- The combination changes sign with the direction. -/
theorem pathTurn_symm (hf : ∀ e, Continuous (f e)) (h0 : ∀ e x, f e x ≠ 0) {x y : X}
    (γ : Path x y) : pathTurn f α γ.symm = -pathTurn f α γ := by
  simp [pathTurn, pathLogChange_symm (hf _) (h0 _), Finset.sum_neg_distrib]

/-- Along a path in a domain of logarithms the combination is the difference of the values. -/
theorem pathTurn_eq_of_mapsTo {B : Set X} {ℓ : E → X → ℂ} (hℓ : ∀ e, ContinuousOn (ℓ e) B)
    (hexp : ∀ e, ∀ y ∈ B, exp (ℓ e y) = f e y) {x y : X} (γ : Path x y)
    (hγ : ∀ t, γ t ∈ B) :
    pathTurn f α γ = ∑ e, α e * (ℓ e y).im - ∑ e, α e * (ℓ e x).im := by
  rw [pathTurn, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [show pathLogChange (f e) γ = ℓ e (γ 1) - ℓ e (γ 0) from
    logChange_eq ((hℓ e).comp_continuous γ.continuous hγ) fun s => hexp e _ (hγ s),
    γ.source, γ.target, sub_im, mul_sub]

/-- Near every point functions without zeros have continuous logarithms. -/
theorem exists_isOpen_forall_log (hf : ∀ e, Continuous (f e)) (h0 : ∀ e x, f e x ≠ 0) (x : X) :
    ∃ W, IsOpen W ∧ x ∈ W ∧ ∀ e, ∃ ℓ : X → ℂ, ContinuousOn ℓ W ∧
      ∀ y ∈ W, exp (ℓ y) = f e y := by
  refine ⟨⋂ e, (fun y => f e y / f e x) ⁻¹' slitPlane, isOpen_iInter_of_finite fun e =>
    isOpen_slitPlane.preimage ((hf e).div_const _), mem_iInter.2 fun e => ?_, fun e =>
    ⟨fun y => log (f e x) + log (f e y / f e x), ?_, fun y hy => ?_⟩⟩
  · show f e x / f e x ∈ slitPlane
    rw [div_self (h0 e x)]
    exact one_mem_slitPlane
  · exact continuousOn_const.add (((hf e).div_const _).continuousOn.clog fun y hy =>
      (mem_iInter.1 hy e :))
  · rw [exp_add, exp_log (h0 e x), exp_log (div_ne_zero (h0 e y) (h0 e x)),
      mul_div_cancel₀ _ (h0 e x)]

variable [LocallyPathConnectedSpace X] {G : Set X}

/-- **A potential.**  The closed set `G` has a dense path connected complement, near each of its
points it does not separate a domain of logarithms, and the combination vanishes on the loops
off it.  Then the combination is the increase of one function along every path. -/
theorem exists_pathTurn_eq_sub (hf : ∀ e, Continuous (f e)) (h0 : ∀ e x, f e x ≠ 0)
    (hG : IsClosed G) (hd : Dense Gᶜ) (hconn : IsPathConnected Gᶜ)
    (hloc : ∀ x ∈ G, ∃ B, IsOpen B ∧ x ∈ B ∧ IsPreconnected (B \ G) ∧
      ∀ e, ∃ ℓ : X → ℂ, ContinuousOn ℓ B ∧ ∀ y ∈ B, exp (ℓ y) = f e y)
    (hloop : ∀ (x : X) (γ : Path x x), (∀ t, γ t ∉ G) → pathTurn f α γ = 0) :
    ∃ Φ : X → ℝ, ∀ (x y : X) (γ : Path x y), pathTurn f α γ = Φ y - Φ x := by
  classical
  obtain ⟨x₀, hx₀⟩ := hconn.nonempty
  have hj : ∀ y, y ∈ Gᶜ → JoinedIn Gᶜ x₀ y := fun y => hconn.joinedIn x₀ hx₀ y
  let φ : X → ℝ := fun y => if h : y ∈ Gᶜ then pathTurn f α (hj y h).somePath else 0
  have hφ : ∀ (y z : X) (γ : Path y z), (∀ t, γ t ∉ G) → pathTurn f α γ = φ z - φ y := by
    intro y z γ hγ
    have hy : y ∈ Gᶜ := γ.source ▸ hγ 0
    have hz : z ∈ Gᶜ := γ.target ▸ hγ 1
    have hloop' := hloop x₀
      (((hj y hy).somePath.trans γ).trans (hj z hz).somePath.symm) fun t => by
      have := Set.mem_range_self (f := ((hj y hy).somePath.trans γ).trans
        (hj z hz).somePath.symm) t
      rw [Path.trans_range, Path.trans_range, Path.symm_range] at this
      rcases this with (⟨s, hs⟩ | ⟨s, hs⟩) | ⟨s, hs⟩ <;> rw [← hs]
      exacts [(hj y hy).somePath_mem s, hγ s, (hj z hz).somePath_mem s]
    rw [pathTurn_trans hf h0, pathTurn_trans hf h0, pathTurn_symm hf h0] at hloop'
    simp only [φ, dif_pos hy, dif_pos hz]
    linarith
  -- neighbourhoods that are not separated
  have hB : ∀ x, ∃ B, IsOpen B ∧ x ∈ B ∧ IsPreconnected (B \ G) ∧
      ∀ e, ∃ ℓ : X → ℂ, ContinuousOn ℓ B ∧ ∀ y ∈ B, exp (ℓ y) = f e y := by
    intro x
    by_cases hx : x ∈ G
    · exact hloc x hx
    obtain ⟨W, hW, hxW, hlog⟩ := exists_isOpen_forall_log hf h0 x
    have hWG : IsOpen (W \ G) := hW.sdiff hG
    refine ⟨pathComponentIn (W \ G) x, hWG.pathComponentIn x,
      mem_pathComponentIn_self ⟨hxW, hx⟩, ?_, fun e => ?_⟩
    · rw [sdiff_eq_left.2 (Set.disjoint_left.2
        fun y (hy : y ∈ pathComponentIn (W \ G) x) => (pathComponentIn_subset hy).2)]
      exact (isPathConnected_pathComponentIn (show x ∈ W \ G from ⟨hxW, hx⟩)).isConnected.2
    · obtain ⟨ℓ, hℓ, hexp⟩ := hlog e
      exact ⟨ℓ, hℓ.mono fun y hy => (pathComponentIn_subset hy).1,
        fun y hy => hexp y (pathComponentIn_subset hy).1⟩
  choose B hBo hxB hBc ℓ hℓ hexp using hB
  let F : X → X → ℝ := fun x y => ∑ e, α e * (ℓ x e y).im
  have hFc : ∀ x, ContinuousOn (F x) (B x) := fun x => continuousOn_finsetSum _ fun e _ =>
    continuousOn_const.mul (Complex.continuous_im.comp_continuousOn (hℓ x e))
  -- off the set a potential differs from the logarithms by a constant
  have hconst : ∀ x, ∃ c : ℝ, ∀ y ∈ B x \ G, φ y = F x y + c := by
    intro x
    have : PreconnectedSpace ↥(B x \ G) := isPreconnected_iff_preconnectedSpace.1 (hBc x)
    have hlc : IsLocallyConstant fun y : ↥(B x \ G) => φ y - F x y := by
      refine (IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_
      have hopen := ((hBo x).sdiff hG).pathComponentIn (y : X)
      filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
        (hopen.mem_nhds (mem_pathComponentIn_self y.2))] with z hz
      have hγ := fun t => (hz : JoinedIn (B x \ G) y z).somePath_mem t
      have h1 := hφ y z (hz : JoinedIn (B x \ G) y z).somePath fun t => (hγ t).2
      rw [pathTurn_eq_of_mapsTo (fun e => hℓ x e) (fun e => hexp x e) _ fun t => (hγ t).1] at h1
      simp only [F]
      linarith
    obtain ⟨y₀, hy₀⟩ := hd.inter_open_nonempty _ (hBo x) ⟨x, hxB x⟩
    exact ⟨φ y₀ - F x y₀, fun y hy => by
      have := hlc.apply_eq_of_preconnectedSpace ⟨y, hy⟩ ⟨y₀, hy₀⟩
      linarith⟩
  choose c hc using hconst
  let Φ : X → ℝ := fun x => F x x + c x
  have hΦ : ∀ x, ∀ y ∈ B x, Φ y = F x y + c x := by
    intro x y hy
    have hsub := hd.open_subset_closure_inter ((hBo x).inter (hBo y))
    refine Set.EqOn.of_subset_closure (s := (B x ∩ B y) ∩ Gᶜ)
      (f := fun z => F y z + c y) (g := fun z => F x z + c x) (fun z hz => ?_)
      (((hFc y).mono inter_subset_right).add continuousOn_const)
      (((hFc x).mono inter_subset_left).add continuousOn_const) inter_subset_left hsub
      ⟨hy, hxB y⟩
    exact ((hc y z ⟨hz.1.2, hz.2⟩).symm.trans (hc x z ⟨hz.1.1, hz.2⟩))
  refine ⟨Φ, fun x y γ => ?_⟩
  choose L hL hLexp using fun e => exists_continuous_log_of_ne_zero
    (γ := fun t => f e (γ t)) ((hf e).comp γ.continuous) fun t => h0 e _
  have hlc : IsLocallyConstant fun t => Φ (γ t) - ∑ e, α e * (L e t).im := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun t₀ => ?_
    have hmem : γ ⁻¹' B (γ t₀) ∈ 𝓝 t₀ :=
      γ.continuous.continuousAt.preimage_mem_nhds ((hBo _).mem_nhds (hxB _))
    have heq : ∀ e, ∀ᶠ t in 𝓝 t₀,
        (ℓ (γ t₀) e (γ t)).im - (L e t).im = (ℓ (γ t₀) e (γ t₀)).im - (L e t₀).im := by
      intro e
      let d : unitInterval → ℝ := fun t => (ℓ (γ t₀) e (γ t)).im - (L e t).im
      have hint : ∀ t ∈ γ ⁻¹' B (γ t₀), ∃ n : ℤ, d t = n * (2 * Real.pi) := fun t ht => by
        obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1
          ((hexp (γ t₀) e _ ht).trans (hLexp e t).symm)
        exact ⟨n, by simp [d, hn]⟩
      have hd' : ContinuousAt d t₀ :=
        (continuous_im.continuousAt.comp (((hℓ _ e).continuousAt
          ((hBo _).mem_nhds (hxB _))).comp γ.continuous.continuousAt)).sub
          (continuous_im.comp (hL e)).continuousAt
      filter_upwards [hmem, hd' (Metric.ball_mem_nhds _ Real.two_pi_pos)] with t ht hball
      obtain ⟨n, hn⟩ := hint t ht
      obtain ⟨m, hm⟩ := hint t₀ (mem_of_mem_nhds hmem :)
      show d t = d t₀
      rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, hn, hm, ← sub_mul, abs_mul,
        abs_of_pos Real.two_pi_pos, mul_lt_iff_lt_one_left Real.two_pi_pos] at hball
      have h1 : |n - m| < 1 := by exact_mod_cast hball
      rw [hn, hm, sub_eq_zero.1 (Int.abs_lt_one_iff.1 h1)]
    filter_upwards [hmem, eventually_all.2 heq] with t ht hall
    rw [hΦ (γ t₀) _ ht, hΦ (γ t₀) _ (hxB _)]
    simp only [F]
    have : ∑ e, α e * (ℓ (γ t₀) e (γ t)).im - ∑ e, α e * (L e t).im =
        ∑ e, α e * (ℓ (γ t₀) e (γ t₀)).im - ∑ e, α e * (L e t₀).im := by
      simp only [← Finset.sum_sub_distrib, ← mul_sub, hall]
    linarith
  have hends := hlc.apply_eq_of_preconnectedSpace 0 1
  simp only [γ.source, γ.target] at hends
  have : pathTurn f α γ = ∑ e, α e * (L e 1).im - ∑ e, α e * (L e 0).im := by
    rw [pathTurn, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [show pathLogChange (f e) γ = L e 1 - L e 0 from logChange_eq (hL e) (hLexp e), sub_im,
      mul_sub]
  linarith

end SkeinStructure.GraphBasis

end
