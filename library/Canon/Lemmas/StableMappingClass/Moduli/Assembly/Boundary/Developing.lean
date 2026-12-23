/-
The developing map of a form without zeros on a compact Riemann surface.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Forms
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Developing maps

A map of a domain of the plane develops a holomorphic form `θ` without zeros when it pulls `θ`
back to `dz`, so when its composite with a primitive of `θ` is a translation.  On a compact
surface such maps exist on discs of one radius round every point, hence on the whole plane.  If
the surface is connected the map is surjective and its periods form a lattice.

## Main results

* `IsDevelopedAt`: the pullback is `dz` at the point.
* `eqOn_of_isDevelopedAt`, `exists_developing`.
* `exists_lattice_of_developing`: the periods form a lattice.
-/

namespace StableMappingClass.Moduli

open Complex Set Filter Metric Function RiemannSurface
open scoped Topology Manifold

noncomputable section

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The map `g` pulls the form `θ` back to `dz` at `z`. -/
def IsDevelopedAt (θ : atlas ℂ X → ℂ → ℂ) (g : ℂ → X) (z : ℂ) : Prop :=
  ContinuousAt g z ∧
    ∀ e : atlas ℂ X, g z ∈ e.1.source → HasDerivAt (e.1 ∘ g) (θ e (e.1 (g z)))⁻¹ z

variable {θ : atlas ℂ X → ℂ → ℂ}

/-- Being developed depends only on the map near the point. -/
theorem IsDevelopedAt.congr {g g' : ℂ → X} {z : ℂ} (h : IsDevelopedAt θ g z)
    (he : g' =ᶠ[𝓝 z] g) : IsDevelopedAt θ g' z := by
  refine ⟨h.1.congr he.symm, fun e he' => ?_⟩
  rw [he.eq_of_nhds] at he' ⊢
  exact (h.2 e he').congr_of_eventuallyEq (he.fun_comp e.1)

/-- Translations of the argument keep being developed. -/
theorem IsDevelopedAt.comp_add_const {g : ℂ → X} {z a : ℂ} (h : IsDevelopedAt θ g (z + a)) :
    IsDevelopedAt θ (fun w => g (w + a)) z :=
  ⟨h.1.comp (f := fun w => w + a) (continuous_add_const a).continuousAt,
    fun e he => (h.2 e he).comp_add_const z a⟩

variable [RiemannSurface X]

/-- One chart suffices. -/
theorem isDevelopedAt_of_chart (hθ : θ ∈ holomorphicOneForms X) {g : ℂ → X} {z : ℂ}
    (hg : ContinuousAt g z) (e : atlas ℂ X) (he : g z ∈ e.1.source)
    (hd : HasDerivAt (e.1 ∘ g) (θ e (e.1 (g z)))⁻¹ z) : IsDevelopedAt θ g z := by
  refine ⟨hg, fun e' he' => ?_⟩
  set T := e.1.symm.trans e'.1
  have hz : e.1 (g z) ∈ T.source := by simp [T, e.1.map_source he, e.1.left_inv he, he']
  have hT : T (e.1 (g z)) = e'.1 (g z) := by simp [T, e.1.left_inv he]
  have hc := (differentiableAt_transition e' e hz).hasDerivAt.comp z hd
  have h0 : deriv T (e.1 (g z)) ≠ 0 := deriv_transition_ne_zero e' e hz
  rw [(hθ e' e).2.2 _ hz, show (e.1.symm.trans e'.1) (e.1 (g z)) = _ from hT, mul_inv_rev,
    mul_inv_cancel_left₀ h0] at hc
  refine hc.congr_of_eventuallyEq ?_
  filter_upwards [hg.preimage_mem_nhds (e.1.open_source.mem_nhds he)] with w hw
  simp [e.1.left_inv hw]

omit [RiemannSurface X] in
/-- Near each point a form without zeros has a primitive which is a coordinate. -/
theorem exists_primitive_chart (hθ : θ ∈ holomorphicOneForms X)
    (h0 : ∀ e : atlas ℂ X, ∀ w ∈ e.1.target, θ e w ≠ 0) (x : X) :
    ∃ (e : atlas ℂ X) (P : OpenPartialHomeomorph ℂ ℂ), x ∈ e.1.source ∧ e.1 x ∈ P.source ∧
      P.source ⊆ e.1.target ∧ ∀ w ∈ P.source, HasDerivAt P (θ e w) w := by
  let e : atlas ℂ X := ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩
  obtain ⟨r, hr, hsub⟩ := isOpen_iff.1 e.1.open_target _ (mem_chart_target ℂ x)
  have hd : DifferentiableOn ℂ (θ e) (ball (e.1 x) r) := (hθ e e).1.mono hsub
  obtain ⟨F, hF⟩ := hd.isExactOn_ball
  have hs : HasStrictDerivAt F (θ e (e.1 x)) (e.1 x) := by
    have hFd : DifferentiableOn ℂ F (ball (e.1 x) r) := fun w hw =>
      (hF w hw).differentiableAt.differentiableWithinAt
    exact (hFd.analyticAt (ball_mem_nhds _ hr)).hasStrictDerivAt.congr_deriv
      (hF _ (mem_ball_self hr)).deriv
  let Q := (hs.hasStrictFDerivAt_equiv (h0 e _ (mem_chart_target ℂ x))).toOpenPartialHomeomorph F
  refine ⟨e, Q.restrOpen (ball (e.1 x) r) isOpen_ball, mem_chart_source ℂ x,
    ⟨HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _, mem_ball_self hr⟩,
    fun w hw => hsub hw.2, fun w hw => ?_⟩
  exact hF w hw.2

omit [RiemannSurface X] in
/-- Near a point a developed map is read by a primitive as a translation. -/
theorem eventually_primitive_apply {g : ℂ → X} {z : ℂ} {e : atlas ℂ X}
    {P : OpenPartialHomeomorph ℂ ℂ} (hg : ∀ᶠ w in 𝓝 z, IsDevelopedAt θ g w)
    (he : g z ∈ e.1.source) (hP : e.1 (g z) ∈ P.source) (hPe : P.source ⊆ e.1.target)
    (hd : ∀ w ∈ P.source, HasDerivAt P (θ e w) w)
    (h0 : ∀ e : atlas ℂ X, ∀ w ∈ e.1.target, θ e w ≠ 0) :
    ∀ᶠ w in 𝓝 z, g w ∈ e.1.source ∧ e.1 (g w) ∈ P.source ∧
      P (e.1 (g w)) = w + (P (e.1 (g z)) - z) := by
  have hmem : ∀ᶠ w in 𝓝 z,
      IsDevelopedAt θ g w ∧ g w ∈ e.1.source ∧ e.1 (g w) ∈ P.source := by
    have hc := hg.self_of_nhds.1
    filter_upwards [hg, hc.preimage_mem_nhds ((e.1.isOpen_inter_preimage P.open_source).mem_nhds
      ⟨he, hP⟩)] with w hw hw' using ⟨hw, hw'⟩
  obtain ⟨ρ, hρ, hsub⟩ := eventually_nhds_iff_ball.1 hmem
  have hder : ∀ w ∈ ball z ρ, HasDerivAt (fun u => P (e.1 (g u)) - u) 0 w := fun w hw => by
    obtain ⟨hw₁, hw₂, hw₃⟩ := hsub w hw
    have hc : HasDerivAt (fun u => P (e.1 (g u))) 1 w :=
      ((hd _ hw₃).comp w (hw₁.2 e hw₂)).congr_deriv (mul_inv_cancel₀ (h0 e _ (hPe hw₃)))
    exact (hc.fun_sub (hasDerivAt_id' w)).congr_deriv (sub_self 1)
  filter_upwards [ball_mem_nhds z hρ] with w hw
  refine ⟨(hsub w hw).2.1, (hsub w hw).2.2, ?_⟩
  have := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball z ρ).isPreconnected
    (fun u hu => (hder u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (hder u hu).deriv) hw (mem_ball_self hρ)
  linear_combination this

omit [RiemannSurface X] in
/-- A developed map is injective and open near each point. -/
theorem exists_injOn_map_nhds_eq (hθ : θ ∈ holomorphicOneForms X)
    (h0 : ∀ e : atlas ℂ X, ∀ w ∈ e.1.target, θ e w ≠ 0) {g : ℂ → X} {z : ℂ}
    (hg : ∀ᶠ w in 𝓝 z, IsDevelopedAt θ g w) :
    (∃ U ∈ 𝓝 z, InjOn g U) ∧ map g (𝓝 z) = 𝓝 (g z) := by
  obtain ⟨e, P, he, hP, hPe, hd⟩ := exists_primitive_chart hθ h0 (g z)
  have hev := eventually_primitive_apply hg he hP hPe hd h0
  refine ⟨⟨_, hev, fun u hu v hv huv => ?_⟩, ?_⟩
  · have := (hu.2.2.symm.trans (congrArg (fun y => P (e.1 y)) huv)).trans hv.2.2
    exact add_right_cancel this
  · set k := P (e.1 (g z)) - z
    have hz : z + k ∈ P.target := by
      rw [add_sub_cancel]
      exact P.map_source hP
    have hmap : map (fun w => e.1.symm (P.symm (w + k))) (𝓝 z) = 𝓝 (g z) := by
      have h1 : map (fun w => w + k) (𝓝 z) = 𝓝 (z + k) := (Homeomorph.addRight k).map_nhds_eq z
      have h2 : map P.symm (𝓝 (z + k)) = 𝓝 (P.symm (z + k)) := P.symm.map_nhds_eq hz
      have h3 : P.symm (z + k) = e.1 (g z) := by rw [add_sub_cancel, P.left_inv hP]
      rw [show (fun w => e.1.symm (P.symm (w + k))) = e.1.symm ∘ P.symm ∘ (· + k) from rfl,
        ← map_map, ← map_map, h1, h2, h3, e.1.symm.map_nhds_eq (e.1.map_source he),
        e.1.left_inv he]
    refine (map_congr (hev.mono fun w hw => ?_)).trans hmap
    rw [← hw.2.2, P.left_inv hw.2.1, e.1.left_inv hw.1]

/-- **Developed maps with one common value agree.** -/
theorem eqOn_of_isDevelopedAt (hθ : θ ∈ holomorphicOneForms X)
    (h0 : ∀ e : atlas ℂ X, ∀ w ∈ e.1.target, θ e w ≠ 0) {g g' : ℂ → X} {U : Set ℂ}
    (hU : IsOpen U) (hUc : IsPreconnected U) (hg : ∀ z ∈ U, IsDevelopedAt θ g z)
    (hg' : ∀ z ∈ U, IsDevelopedAt θ g' z) {z₀ : ℂ} (hz₀ : z₀ ∈ U) (h : g z₀ = g' z₀) :
    EqOn g g' U := by
  have key : ∀ z ∈ U, g z = g' z → g =ᶠ[𝓝 z] g' := fun z hz hzz => by
    obtain ⟨e, P, he, hP, hPe, hd⟩ := exists_primitive_chart hθ h0 (g z)
    filter_upwards [eventually_primitive_apply (eventually_of_mem (hU.mem_nhds hz) hg)
        he hP hPe hd h0,
      eventually_primitive_apply (eventually_of_mem (hU.mem_nhds hz) hg') (hzz ▸ he) (hzz ▸ hP)
        hPe hd h0] with w hw hw'
    refine e.1.injOn hw.1 hw'.1 (P.injOn hw.2.1 hw'.2.1 ?_)
    rw [hw.2.2, hw'.2.2, hzz]
  set S := {z | g =ᶠ[𝓝 z] g'}
  have hsub : U ⊆ S :=
    hUc.subset_of_closure_inter_subset isOpen_setOfPred_eventually_nhds
      ⟨z₀, hz₀, key z₀ hz₀ h⟩ fun z ⟨hzc, hz⟩ => key z hz <| by
        have : (𝓝[S] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hzc
        have hev : g =ᶠ[𝓝[S] z] g' :=
          eventually_nhdsWithin_of_forall fun w (hw : g =ᶠ[𝓝 w] g') => hw.eq_of_nhds
        exact tendsto_nhds_unique_of_eventuallyEq ((hg z hz).1.mono_left nhdsWithin_le_nhds)
          ((hg' z hz).1.mono_left nhdsWithin_le_nhds) hev
  exact fun z hz => (hsub hz).eq_of_nhds

variable [CompactSpace X]

/-- On a compact surface developed maps exist on discs of one radius. -/
theorem exists_isDevelopedAt_ball (hθ : θ ∈ holomorphicOneForms X)
    (h0 : ∀ e : atlas ℂ X, ∀ w ∈ e.1.target, θ e w ≠ 0) :
    ∃ δ > (0 : ℝ), ∀ (x : X) (c : ℂ), ∃ g : ℂ → X,
      g c = x ∧ ∀ z ∈ ball c δ, IsDevelopedAt θ g z := by
  have hloc : ∀ x₀ ∈ (univ : Set X), ∀ᶠ p in 𝓝 (0 : ℝ) ×ˢ 𝓝 x₀, ∀ c : ℂ, ∃ g : ℂ → X,
      g c = p.2 ∧ ∀ z ∈ ball c p.1, IsDevelopedAt θ g z := fun x₀ _ => by
    obtain ⟨e, P, he, hP, hPe, hd⟩ := exists_primitive_chart hθ h0 x₀
    obtain ⟨r, hr, hsub⟩ := isOpen_iff.1 P.open_target _ (P.map_source hP)
    have hN : ∀ᶠ x in 𝓝 x₀,
        x ∈ e.1.source ∧ e.1 x ∈ P.source ∧ P (e.1 x) ∈ ball (P (e.1 x₀)) (r / 2) :=
      (e.1.open_source.eventually_mem he).and
        (((e.1.continuousAt he).eventually (P.open_source.eventually_mem hP)).and
          (((P.continuousAt hP).comp (e.1.continuousAt he)).preimage_mem_nhds
            (ball_mem_nhds _ (by linarith))))
    filter_upwards [(eventually_le_nhds (show (0 : ℝ) < r / 2 by linarith)).prod_mk hN]
      with p ⟨hp, hx, hxP, hxb⟩ c
    refine ⟨fun z => e.1.symm (P.symm (z + (P (e.1 p.2) - c))),
      by simp [P.left_inv hxP, e.1.left_inv hx], fun z hz => ?_⟩
    set u := z + (P (e.1 p.2) - c) with hu
    have huP : u ∈ P.target := hsub <| by
      rw [mem_ball, dist_eq_norm] at hz hxb ⊢
      rw [show u - P (e.1 x₀) = (z - c) + (P (e.1 p.2) - P (e.1 x₀)) by rw [hu]; ring]
      exact (norm_add_le _ _).trans_lt (by linarith)
    have hue : P.symm u ∈ e.1.target := hPe (P.map_target huP)
    have hds : HasDerivAt P.symm (θ e (P.symm u))⁻¹ u :=
      P.hasDerivAt_symm huP (h0 e _ hue) (hd _ (P.map_target huP))
    have hd' := HasDerivAt.comp_add_const z (P (e.1 p.2) - c) hds
    refine isDevelopedAt_of_chart hθ ?_ e (e.1.map_target hue) ?_
    · exact ContinuousAt.comp (g := e.1.symm) (f := fun w => P.symm (w + (P (e.1 p.2) - c)))
        (e.1.continuousAt_symm hue) hd'.continuousAt
    · rw [e.1.right_inv hue]
      refine hd'.congr_of_eventuallyEq ?_
      filter_upwards [(continuous_add_const (P (e.1 p.2) - c)).continuousAt.preimage_mem_nhds
        (P.open_target.mem_nhds huP)] with w hw
      exact e.1.right_inv (hPe (P.map_target hw))
  obtain ⟨δ, hδ, hδ'⟩ := eventually_nhds_iff_ball.1
    ((isCompact_univ (X := X)).eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
      (P := fun r x => ∀ c : ℂ, ∃ g : ℂ → X, g c = x ∧ ∀ z ∈ ball c r, IsDevelopedAt θ g z)
      fun x hx => by rw [nhds_prod_eq]; exact hloc x hx)
  refine ⟨δ / 2, half_pos hδ, fun x => hδ' _ ?_ x trivial⟩
  rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
  exact half_lt_self hδ

/-- **A form without zeros on a compact surface has a developing map on the whole plane.** -/
theorem exists_developing (hθ : θ ∈ holomorphicOneForms X)
    (h0 : ∀ e : atlas ℂ X, ∀ w ∈ e.1.target, θ e w ≠ 0) (x₀ : X) :
    ∃ p : ℂ → X, p 0 = x₀ ∧ ∀ z, IsDevelopedAt θ p z := by
  obtain ⟨δ, hδ, hex⟩ := exists_isDevelopedAt_ball hθ h0
  have hgrow : ∀ n : ℕ, ∃ g : ℂ → X,
      g 0 = x₀ ∧ ∀ z ∈ ball (0 : ℂ) (δ * (1 + n / 2)), IsDevelopedAt θ g z := fun n => by
    induction n with
    | zero => simpa using hex x₀ 0
    | succ n ih =>
      obtain ⟨g, hg0, hg⟩ := ih
      set R := δ * (1 + n / 2)
      have hR : 0 < R := by positivity
      set R' := δ * (1 + (n + 1 : ℕ) / 2)
      have hR' : R' = R + δ / 2 := by simp only [R', R]; push_cast; ring
      have hc : ∀ w ∈ ball (0 : ℂ) R',
          (R / R') • w ∈ ball (0 : ℂ) R ∧ dist w ((R / R') • w) < δ / 2 := fun w hw => by
        rw [mem_ball_zero_iff] at hw ⊢
        have hpos : 0 < R' := by linarith
        have h1 : R / R' * ‖w‖ < R := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ hpos]
          exact mul_lt_mul_of_pos_left hw hR
        refine ⟨by rwa [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hR hpos)], ?_⟩
        have hδR : δ / 2 / R' = 1 - R / R' := by
          rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hpos.ne', hR', add_comm]
        rw [dist_eq_norm, show w - (R / R') • w = ((δ / 2) / R') • w by
            rw [hδR, sub_smul, one_smul],
          norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), div_mul_eq_mul_div,
          div_lt_iff₀ hpos]
        exact mul_lt_mul_of_pos_left hw (by linarith)
      choose h hh0 hh using fun a : ℂ => hex (g a) a
      have hEq : ∀ w ∈ ball (0 : ℂ) R', ∀ᶠ w' in 𝓝 w,
          h ((R / R') • w') w' = h ((R / R') • w) w' := fun w hw => by
        obtain ⟨hwR, hwd⟩ := hc w hw
        filter_upwards [isOpen_ball.mem_nhds hw, ball_mem_nhds w (show 0 < δ / 4 by linarith),
          (continuous_const_smul (R / R')).continuousAt.preimage_mem_nhds
            (ball_mem_nhds ((R / R') • w) (show 0 < δ / 4 by linarith))] with w' hw' hnear hnear'
        obtain ⟨hw'R, hw'd⟩ := hc w' hw'
        have hin : (R / R') • w' ∈ ball ((R / R') • w) δ :=
          ball_subset_ball (by linarith) hnear'
        have h1 : g ((R / R') • w') = h ((R / R') • w) ((R / R') • w') :=
          eqOn_of_isDevelopedAt hθ h0 (isOpen_ball.inter isOpen_ball)
            ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected (fun u hu => hg u hu.2)
            (fun u hu => hh _ u hu.1) ⟨mem_ball_self hδ, hwR⟩ (hh0 _).symm ⟨hin, hw'R⟩
        refine eqOn_of_isDevelopedAt hθ h0 (isOpen_ball.inter isOpen_ball)
          ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected (fun u hu => hh _ u hu.1)
          (fun u hu => hh _ u hu.2) ⟨mem_ball_self hδ, hin⟩ ((hh0 _).trans h1)
          ⟨mem_ball.2 (hw'd.trans (by linarith)), mem_ball.2 ?_⟩
        exact (dist_triangle _ w _).trans_lt (by rw [mem_ball] at hnear; linarith)
      refine ⟨fun w => h ((R / R') • w) w, ?_, fun w hw => ?_⟩
      · simp [hh0, hg0]
      · exact (hh _ w (mem_ball.2 ((hc w hw).2.trans (by linarith)))).congr (hEq w hw)
  choose g hg0 hg using hgrow
  have hagree : ∀ (a b : ℕ) (z : ℂ), z ∈ ball (0 : ℂ) (δ * (1 + a / 2)) →
      z ∈ ball (0 : ℂ) (δ * (1 + b / 2)) → g a z = g b z := fun a b z ha hb =>
    eqOn_of_isDevelopedAt hθ h0 (isOpen_ball.inter isOpen_ball)
      ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected (fun u hu => hg a u hu.1)
      (fun u hu => hg b u hu.2) ⟨mem_ball_self (by positivity), mem_ball_self (by positivity)⟩
      ((hg0 a).trans (hg0 b).symm) ⟨ha, hb⟩
  let N : ℂ → ℕ := fun z => ⌈2 * ‖z‖ / δ⌉₊
  have hN : ∀ z, z ∈ ball (0 : ℂ) (δ * (1 + N z / 2)) := fun z => by
    have := (div_le_iff₀ hδ).1 (Nat.le_ceil (2 * ‖z‖ / δ))
    rw [mem_ball_zero_iff]
    nlinarith
  refine ⟨fun z => g (N z) z, hg0 _, fun z => (hg _ z (hN z)).congr ?_⟩
  filter_upwards [isOpen_ball.mem_nhds (hN z)] with w hw
  exact hagree _ _ w (hN w) hw

/-- **The developing map of a connected compact surface** is holomorphic, surjective, injective
near each point, and identifies exactly the points differing by an element of a lattice. -/
theorem exists_lattice_of_developing [PreconnectedSpace X] (hθ : θ ∈ holomorphicOneForms X)
    (h0 : ∀ e : atlas ℂ X, ∀ w ∈ e.1.target, θ e w ≠ 0) {p : ℂ → X}
    (hp : ∀ z, IsDevelopedAt θ p z) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) p ∧ IsLocalHomeomorph p ∧ Surjective p ∧
      ∃ b : Module.Basis (Fin 2) ℝ ℂ,
        ∀ z z', p z = p z' ↔ z' - z ∈ Submodule.span ℤ (range b) := by
  have hloc := fun z => exists_injOn_map_nhds_eq hθ h0 (Eventually.of_forall hp : ∀ᶠ w in 𝓝 z, _)
  have hcont : Continuous p := continuous_iff_continuousAt.2 fun z => (hp z).1
  have hopen : IsOpenMap p := IsOpenMap.of_nhds_le fun z => (hloc z).2.ge
  have hlh : IsLocalHomeomorph p := isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun z => by
    obtain ⟨U, hU, hinj⟩ := (hloc z).1
    obtain ⟨V, hVU, hV, hzV⟩ := _root_.mem_nhds_iff.1 hU
    exact ⟨V, hV.mem_nhds hzV, Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
      (hcont.comp continuous_subtype_val) (hinj.mono hVU).injective (hopen.domRestrict hV)⟩
  have hsurj : Surjective p := by
    rw [← range_eq_univ]
    refine IsClopen.eq_univ ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_),
      hopen.isOpen_range⟩ (range_nonempty p)
    obtain ⟨δ, hδ, hex⟩ := exists_isDevelopedAt_ball hθ h0
    obtain ⟨g, hg0, hg⟩ := hex x 0
    have hmap := (exists_injOn_map_nhds_eq hθ h0
      (eventually_of_mem (ball_mem_nhds 0 hδ) hg)).2
    rw [hg0] at hmap
    rw [← hmap]
    refine mem_map.2 (mem_of_superset (ball_mem_nhds 0 hδ) ?_)
    rintro w hw ⟨u, hu⟩
    refine hx ⟨0 + (u - w), (?_ : p (0 + (u - w)) = g 0).trans hg0⟩
    exact eqOn_of_isDevelopedAt hθ h0 isOpen_ball (convex_ball _ _).isPreconnected
      (fun v _ => (hp _).comp_add_const) hg hw (by simpa using hu) (mem_ball_self hδ)
  have htr : ∀ {z z'}, p z = p z' → ∀ w, p (w + (z' - z)) = p w := fun {z z'} h w =>
    eqOn_of_isDevelopedAt hθ h0 isOpen_univ isPreconnected_univ
      (fun v _ => (hp _).comp_add_const) (fun v _ => hp v) (mem_univ z)
      (by rw [add_sub_cancel]; exact h.symm) (mem_univ w)
  let L : Submodule ℤ ℂ := AddSubgroup.toIntSubmodule
    { carrier := {a | p a = p 0}
      add_mem' := fun {a b} ha hb => by
        have := htr (show p 0 = p a from ha.symm) b
        rw [sub_zero, add_comm] at this
        exact this.trans hb
      zero_mem' := rfl
      neg_mem' := fun {a} ha => by
        have := htr (show p a = p 0 from ha) 0
        rwa [zero_add, zero_sub] at this }
  have hmem : ∀ {z z'}, p z = p z' ↔ z' - z ∈ L := fun {z z'} => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := htr h 0
      rwa [zero_add] at this
    · have := htr (show p 0 = p (z' - z) from Eq.symm h) z
      rw [sub_zero, add_sub_cancel] at this
      exact this.symm
  have hdisc : DiscreteTopology L := by
    obtain ⟨U, hU, hinj⟩ := (hloc 0).1
    obtain ⟨V, hVU, hV, h0V⟩ := _root_.mem_nhds_iff.1 hU
    refine discreteTopology_iff_isOpen_singleton_zero.2 ⟨V, hV, ?_⟩
    ext ⟨a, ha⟩
    exact ⟨fun h => Subtype.ext (hinj (hVU h) (hVU h0V) ha),
      fun h => show a ∈ V by rw [show a = 0 from congrArg Subtype.val h]; exact h0V⟩
  have hspan : Submodule.span ℝ (L : Set ℂ) = ⊤ := by
    by_contra hne
    obtain ⟨ℓ, hℓ, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (Ne.lt_top hne)
    have hq : Topology.IsQuotientMap p := hopen.isQuotientMap hcont hsurj
    have hf : (ℓ ∘ surjInv hsurj) ∘ p = ℓ := funext fun z => by
      have h2 := LinearMap.mem_ker.1 (hle (Submodule.subset_span
        ((hmem (z' := z)).1 (surjInv_eq hsurj (p z)))))
      rw [map_sub, sub_eq_zero] at h2
      exact h2.symm
    have hfc : Continuous (ℓ ∘ surjInv hsurj) :=
      hq.continuous_iff.2 (by rw [hf]; exact ℓ.continuous_of_finiteDimensional)
    obtain ⟨M, hM⟩ := (isCompact_range hfc).bddAbove
    obtain ⟨z, hz⟩ := LinearMap.surjective hℓ (M + 1)
    have := hM ⟨p z, congrFun hf z⟩
    linarith
  have : IsZLattice ℝ L := ⟨hspan⟩
  have hrank : Module.finrank ℤ L = 2 := by rw [ZLattice.rank ℝ L, finrank_real_complex]
  let b₀ := Module.finBasisOfFinrankEq ℤ L hrank
  refine ⟨fun z => ?_, hlh, hsurj, b₀.ofZLatticeBasis ℝ L, fun z z' => ?_⟩
  · obtain ⟨hc, hd⟩ := hp z
    let e : atlas ℂ X := ⟨chartAt ℂ (p z), chart_mem_atlas ℂ _⟩
    refine ((mdifferentiableAt_atlas_symm e.2 (mem_chart_target ℂ (p z))).comp z
      (mdifferentiableAt_iff_differentiableAt.2
        (hd e (mem_chart_source ℂ (p z))).differentiableAt)).congr_of_eventuallyEq ?_
    filter_upwards [hc.preimage_mem_nhds ((chartAt ℂ (p z)).open_source.mem_nhds
      (mem_chart_source ℂ (p z)))] with w hw
    exact ((chartAt ℂ (p z)).left_inv hw).symm
  · rw [Module.Basis.ofZLatticeBasis_span]
    exact hmem

end

end StableMappingClass.Moduli
