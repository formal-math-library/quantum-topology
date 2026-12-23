/-
Models of monodromy in zero-dimensional fibres and in the plane, and of Floer data on a point,
for the tests of symplectic Khovanov cohomology.
-/
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.SignedFloer
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.Transport
import Canon.Lemmas.HeegaardFloer.PointOrientation
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.Constant
import Canon.Lemmas.Symplectic.FloerModels
import Canon.Lemmas.Symplectic.GradedPoints
import Canon.SymplecticKhovanov.Braid
import Canon.SymplecticKhovanov.Matching
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Models for symplectic Khovanov cohomology

* `SymplecticKhovanov.Models.halfTurn`: two opposite points making half a turn.
* `SymplecticKhovanov.Models.radial`: the rescaled transport of a constant plane.
* Finite fibres have zero tangent spaces, so that their Hamiltonian flows do nothing.
* The slice, the loops and the volume form for no strands.
* `SymplecticKhovanov.Models.pointFloer`: Floer data in a zero space; for all data there the
  cohomology is the coefficient ring in the difference of the gradings.
-/

open Set Filter EmbeddedKahler HeegaardFloer Manifold
open scoped InnerProductSpace ContDiff Topology

noncomputable section

namespace SymplecticKhovanov.Models

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

omit [InnerProductSpace ℂ E] in
/-- A curve with values in a finite set is constant on a connected set of times. -/
theorem eq_of_mem_finite {u : ℝ → E} {I : Set ℝ} {Y : Set E} (hI : IsPreconnected I)
    (hu : ContinuousOn u I) (hY : Y.Finite) (hm : MapsTo u I Y) {a b : ℝ} (ha : a ∈ I)
    (hb : b ∈ I) : u a = u b := by
  exact hI.constant_of_mapsTo hY.isDiscrete hu hm ha hb

/-- A finite set has zero tangent spaces. -/
theorem tangent_finite {Y : Set E} (hY : Y.Finite) (y : E) : tangent Y y = ⊥ := by
  refine le_bot_iff.1 (Submodule.span_le.2 fun v hv => ?_)
  have hacc : ¬ AccPt y (Filter.principal Y) := fun hP => by
    have h := accPt_iff_nhds.1 hP ((Y \ {y})ᶜ)
      (((hY.subset sdiff_subset).isClosed.isOpen_compl).mem_nhds (by simp))
    obtain ⟨w, ⟨hw, hw'⟩, hne⟩ := h
    exact hw ⟨hw', hne⟩
  simpa using tangentConeAt_subset_zero hacc hv

/-- A finite set is a symplectic submanifold. -/
theorem isSymplecticSubmanifold_finite [FiniteDimensional ℂ E] {Y : Set E} (hY : Y.Finite) :
    IsSymplecticSubmanifold Y := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have e := ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := E)
    (F := Fin (Module.finrank ℝ E) → ℝ) (by simp)
  refine ⟨inferInstance, ⟨0, fun x hx => ⟨_, fun y => e (y - x), add_zero _,
    e.contDiff.comp (contDiff_id.sub contDiff_const), ?_, (Y \ {x})ᶜ,
    (hY.subset sdiff_subset).isClosed.isOpen_compl, by simp, ?_⟩⟩, fun y _ v hv _ => ?_⟩
  · have h : HasFDerivAt (fun y => e (y - x)) (e : E →L[ℝ] Fin (Module.finrank ℝ E) → ℝ) x :=
      e.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x)
    rw [h.fderiv]
    exact e.surjective
  · ext z
    have : z = x → z ∈ Y := fun h => h ▸ hx
    simp only [mem_inter_iff, mem_compl_iff, Set.mem_sdiff, mem_preimage, mem_singleton_iff,
      map_eq_zero_iff _ e.injective, sub_eq_zero]
    tauto
  · rwa [tangent_finite hY, Submodule.mem_bot] at hv

/-- A Hamiltonian flow of a finite set does nothing. -/
theorem flow_finite {Y : Set E} (hY : Y.Finite) {H : ℝ → E → ℝ} {Ψ : ℝ → E → E}
    (h : IsHamiltonianFlow Y H Ψ) {y : E} (hy : y ∈ Y) : Ψ 1 y = y := by
  have h1 := eq_of_mem_finite (u := fun r => Ψ r y) (isPreconnected_Icc (a := (0 : ℝ)) (b := 1))
    (fun s hs => by
      obtain ⟨V, -, hV, -⟩ := h.exists_velocity y hy s hs
      exact hV.continuousWithinAt) hY (fun s hs => (h.bijOn s hs).mapsTo hy)
    (a := 1) (b := 0) ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
  exact h1.trans (h.map_zero y hy)

/-- Curves in finite fibres are transport lines once they are differentiable. -/
theorem isTransportLine_of_finite {F : ℝ → Set E} {σ : ℝ} {u : ℝ → E} {I : Set ℝ}
    (hF : ∀ s ∈ I, (F s).Finite) (hu : ∀ s ∈ I, u s ∈ F s)
    (hd : ∀ s ∈ I, DifferentiableWithinAt ℝ u I s) : IsTransportLine F σ u I := fun s hs =>
  ⟨hu s hs, _, (hd s hs).hasDerivWithinAt, fun w hw => by
    rw [tangent_finite (hF s hs), Submodule.mem_bot] at hw; simp [hw]⟩

/-- A constant curve in a finite set is a Liouville line. -/
theorem isLiouvilleLine_of_finite {Y : Set E} (hY : Y.Finite) {u : ℝ → E} {I : Set ℝ} {z : E}
    (hz : z ∈ Y) (hu : ∀ s ∈ I, u s = z) : IsLiouvilleLine Y u I := fun s hs =>
  ⟨(hu s hs).symm ▸ hz, 0, zero_mem _,
    (hasDerivWithinAt_const s I z).congr hu (hu s hs), fun w hw => by
    rw [tangent_finite hY, Submodule.mem_bot] at hw; simp [hw]⟩

/-- A Liouville line in a finite set stays where it is. -/
theorem liouvilleLine_finite {Y : Set E} (hY : Y.Finite) {u : ℝ → E} {σ : ℝ} (hσ : 0 ≤ σ)
    (h : IsLiouvilleLine Y u (Icc 1 (1 + σ))) : u (1 + σ) = u 1 :=
  eq_of_mem_finite isPreconnected_Icc
    (fun s hs => by
      obtain ⟨-, V, -, hV, -⟩ := h s hs
      exact hV.continuousWithinAt) hY (fun s hs => (h s hs).1) (by simp [hσ]) (by simp [hσ])

/-- In a constant open set the fibres form a smooth family. -/
theorem isSmoothFamilyAt_of_isOpen {O : Set E} (hO : IsOpen O) {I : Set ℝ} {s : ℝ} {y : E}
    (hy : y ∈ O) : IsSmoothFamilyAt (fun _ => O) I s y := by
  refine ⟨0, fun _ => 0, ?_, fun c => ⟨0, Subsingleton.elim _ _⟩⟩
  filter_upwards [(continuous_snd.tendsto (s, y)).eventually (hO.mem_nhds hy)] with p hp
  exact ⟨contDiffAt_const, differentiableAt_const _, fun _ => iff_of_true hp rfl⟩

omit [InnerProductSpace ℂ E] in
/-- In a proper space the sublevel sets of the norm are compact. -/
theorem isCompact_sublevel_univ [ProperSpace E] (a : ℝ) :
    IsCompact {p : ℝ × E | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ (univ : Set E) ∧ ‖p.2‖ ^ 2 / 4 ≤ a} := by
  have h : IsClosed {p : ℝ × E | ‖p.2‖ ^ 2 / 4 ≤ a} := isClosed_le (by fun_prop) continuous_const
  refine (isCompact_Icc.prod (isCompact_closedBall (0 : E) (a + 1))).of_isClosed_subset
    ((isClosed_Icc.preimage continuous_fst).inter (isClosed_univ.inter h)) fun p hp => ⟨hp.1, ?_⟩
  rw [mem_closedBall_zero_iff]
  nlinarith [sq_nonneg (‖p.2‖ - 2), hp.2.2]

section Turning

variable {S : Set ℂ} {e : ℝ → ℂ}

/-- Finitely many points that turn form a smooth family. -/
theorem isSmoothFamilyAt_image_mul (hS : S.Finite) (he : ContDiff ℝ ∞ e) (hn : ∀ s, ‖e s‖ = 1)
    (I : Set ℝ) {s : ℝ} {y : ℂ} (hy : y ∈ (fun z => z * e s) '' S) :
    IsSmoothFamilyAt (fun s => (fun z => z * e s) '' S) I s y := by
  obtain ⟨z, hz, rfl⟩ := hy
  have hne : ∀ s, e s ≠ 0 := fun s => norm_ne_zero_iff.1 (by simp [hn])
  have hS' : ∀ᶠ x in 𝓝 z, x ∈ S → x = z := by
    filter_upwards [((hS.subset sdiff_subset).isClosed.isOpen_compl).mem_nhds
      (show z ∈ (S \ {z})ᶜ by simp)] with x hx hxS
    by_contra h
    exact hx ⟨hxS, h⟩
  have hq : Tendsto (fun p : ℝ × ℂ => p.2 / e p.1) (𝓝 (s, z * e s)) (𝓝 z) := by
    have h : ContinuousAt (fun p : ℝ × ℂ => p.2 / e p.1) (s, z * e s) :=
      continuousAt_snd.div (he.continuous.comp continuous_fst).continuousAt (hne s)
    simpa [ContinuousAt, hne s] using h
  have hd : HasFDerivAt (fun x (_ : Fin 1) => x - z * e s) (.pi fun _ => .id ℂ ℂ) (z * e s) :=
    hasFDerivAt_pi.2 fun _ => (hasFDerivAt_id _).sub_const _
  refine ⟨1, fun p _ => p.2 - z * e p.1, ?_, fun c => ⟨c 0,
    (DFunLike.congr_fun hd.fderiv _).trans (funext fun i => congrArg c (Subsingleton.elim 0 i))⟩⟩
  filter_upwards [hq.eventually hS'] with p hp
  refine ⟨(contDiff_pi.2 fun _ => contDiff_snd.sub
    (contDiff_const.mul (he.comp contDiff_fst))).contDiffAt, by fun_prop, fun _ => ⟨?_, fun h =>
      ⟨z, hz, (sub_eq_zero.1 (congrFun h 0)).symm⟩⟩⟩
  rintro ⟨x, hx, hxp⟩
  rw [← hxp, mul_div_cancel_right₀ _ (hne _)] at hp
  exact funext fun _ => sub_eq_zero.2 (by rw [← hxp, hp hx])

/-- The paths of finitely many points that turn are a rescaled transport, at every level above
them. -/
theorem isRescaledTransport_image_mul (hS : S.Finite) (he : ContDiff ℝ ∞ e) (h0 : e 0 = 1)
    (hn : ∀ s, ‖e s‖ = 1) {c : ℝ} (hc : 0 < c) (hSc : ∀ z ∈ S, ‖z‖ ^ 2 / 4 < c) :
    IsRescaledTransport (fun s => (fun z => z * e s) '' S) c 1 fun y s => y * e (min s 1) := by
  have hF : ∀ s, ((fun z => z * e s) '' S).Finite := fun s => hS.image _
  have hlt : ∀ s, ∀ y ∈ (fun z => z * e s) '' S, ‖y‖ ^ 2 / 4 < c := by
    rintro s _ ⟨z, hz, rfl⟩
    simpa [hn] using hSc z hz
  refine ⟨fun s _ y hy => isSmoothFamilyAt_image_mul hS he hn _ hy, fun a => ?_, hc,
    fun s _ y hy _ => hlt s y hy, one_pos, fun u hu s hs h => absurd h (hlt s _ (hu s hs)).ne,
    fun y _ _ => by simp [h0], ?_, ?_⟩
  · have h1 := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod hS.isCompact).image
      (f := fun p : ℝ × ℂ => (p.1, p.2 * e p.1))
      (continuous_fst.prodMk (continuous_snd.mul (he.continuous.comp continuous_fst)))
    convert h1.inter_right (isClosed_le (f := fun p : ℝ × ℂ => ‖p.2‖ ^ 2 / 4) (by fun_prop)
      (continuous_const (y := a))) using 1
    ext ⟨s, y⟩
    constructor
    · rintro ⟨hs, ⟨z, hz, h2⟩, h⟩
      exact ⟨⟨(s, z), ⟨hs, hz⟩, Prod.ext rfl h2⟩, h⟩
    · rintro ⟨⟨⟨r, z⟩, ⟨hr, hz⟩, h1⟩, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
      exact ⟨hr, ⟨z, hz, rfl⟩, h⟩
  all_goals
    rintro _ ⟨z, hz, rfl⟩ -
    simp only [h0, mul_one]
  · refine isTransportLine_of_finite (fun s _ => hF s)
      (fun s hs => ⟨z, hz, by simp [min_eq_left hs.2]⟩) fun s hs => ?_
    exact ((he.differentiable (by simp) s).const_mul z).differentiableWithinAt.congr
      (fun r hr => by simp [min_eq_left hr.2]) (by simp [min_eq_left hs.2])
  · exact isLiouvilleLine_of_finite (hF 1) (z := z * e 1) ⟨z, hz, rfl⟩
      fun s hs => by simp [min_eq_right hs.1]

/-- Every rescaled transport of finitely many points that turn ends at the turned point. -/
theorem transport_image_mul (hS : S.Finite) (he : Continuous e) (h0 : e 0 = 1)
    (hn : ∀ s, ‖e s‖ = 1) {c σ : ℝ} {U : ℂ → ℝ → ℂ}
    (h : IsRescaledTransport (fun s => (fun z => z * e s) '' S) c σ U) {y : ℂ} (hy : y ∈ S) :
    U y (1 + σ) = y * e 1 := by
  have hne : ∀ s, e s ≠ 0 := fun s => norm_ne_zero_iff.1 (by simp [hn])
  have hF : ∀ s, ((fun z => z * e s) '' S).Finite := fun s => hS.image _
  have hy0 : y ∈ (fun z => z * e 0) '' S := ⟨y, hy, by simp [h0]⟩
  have hc : ‖y‖ ^ 2 / 4 ≤ c := (h.critical_lt 0 (left_mem_Icc.2 zero_le_one) y hy0 fun w hw => by
    rw [tangent_finite (hF 0), Submodule.mem_bot] at hw
    simp [hw]).le
  have hline := h.isTransportLine y hy0 hc
  rw [liouvilleLine_finite (hF 1) h.rescaling_pos.le (h.isLiouvilleLine y hy0 hc)]
  have hw := eq_of_mem_finite (u := fun s => U y s / e s)
    (isPreconnected_Icc (a := (0 : ℝ)) (b := 1)) (fun s hs => ?_) hS (fun s hs => ?_)
    (a := 1) (b := 0) ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
  · simp only [h0, div_one, h.start y hy0 hc] at hw
    exact (div_eq_iff (hne 1)).1 hw
  · obtain ⟨-, V, hV, -⟩ := hline s hs
    exact hV.continuousWithinAt.div he.continuousWithinAt (hne s)
  · obtain ⟨z, hz, hzs⟩ := (hline s hs).1
    simp only at hzs ⊢
    rwa [← hzs, mul_div_cancel_right₀ _ (hne s)]

end Turning

/-- The square roots of one. -/
def signs : Set ℂ := {1, -1}

theorem signs_finite : signs.Finite := (finite_singleton _).insert _

/-- Multiplication by `exp (iπ s)`. -/
def turnBy (s : ℝ) : ℂ := Complex.exp (Real.pi * s * Complex.I)

theorem turnBy_zero : turnBy 0 = 1 := by simp [turnBy]

theorem turnBy_one : turnBy 1 = -1 := by simp [turnBy, Complex.exp_pi_mul_I]

theorem norm_turnBy (s : ℝ) : ‖turnBy s‖ = 1 := by
  rw [turnBy, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]

theorem contDiff_turnBy : ContDiff ℝ ∞ turnBy :=
  Complex.contDiff_exp.comp ((contDiff_const.mul Complex.ofRealCLM.contDiff).mul contDiff_const)

/-- Two opposite points that make half a turn. -/
def halfTurn (s : ℝ) : Set ℂ := (fun z => z * turnBy s) '' signs

theorem halfTurn_finite (s : ℝ) : (halfTurn s).Finite := signs_finite.image _

theorem halfTurn_zero : halfTurn 0 = signs := by simp [halfTurn, turnBy_zero]

theorem halfTurn_one : halfTurn 1 = signs := by
  simp [halfTurn, turnBy_one, signs, Set.pair_comm]

/-- The paths of the transport of the two points. -/
def turning (y : ℂ) (s : ℝ) : ℂ := y * turnBy (min s 1)

theorem isRescaledTransport_halfTurn {c : ℝ} (hc : 1 ≤ c) :
    IsRescaledTransport halfTurn c 1 turning := by
  refine isRescaledTransport_image_mul signs_finite contDiff_turnBy turnBy_zero norm_turnBy
    (by linarith) fun z hz => ?_
  rcases hz with rfl | rfl <;> norm_num <;> linarith

/-- Every rescaled transport of the two points ends at the opposite point. -/
theorem transport_halfTurn {c σ : ℝ} {U : ℂ → ℝ → ℂ} (h : IsRescaledTransport halfTurn c σ U)
    {y : ℂ} (hy : y ∈ signs) : U y (1 + σ) = -y := by
  rw [transport_image_mul signs_finite contDiff_turnBy.continuous turnBy_zero norm_turnBy h hy,
    turnBy_one, mul_neg_one]

/-- The exponent of the radial transport in the plane, with rescaling one. -/
def radialExponent (s : ℝ) : ℝ := if s ≤ 1 then -s / 2 else (s - 2) / 2

/-- The rescaled transport of a constant plane: contraction, then the Liouville flow. -/
def radial (y : ℂ) (s : ℝ) : ℂ := (Real.exp (radialExponent s) : ℂ) * y

theorem radial_two (y : ℂ) : radial y (1 + 1) = y := by norm_num [radial, radialExponent]

theorem hasDerivWithinAt_radial (y : ℂ) (a b : ℝ) {I : Set ℝ} {s : ℝ}
    (hI : ∀ r ∈ I, radialExponent r = a * r + b) (hs : s ∈ I) :
    HasDerivWithinAt (radial y) ((a : ℂ) * radial y s) I s := by
  have hd : HasDerivAt (fun r : ℝ => ((Real.exp (a * r + b) : ℝ) : ℂ) * y)
      ((a : ℂ) * radial y s) s := by
    have h : HasDerivAt (fun r : ℝ => a * r + b) a s := by
      simpa using ((hasDerivAt_id s).const_mul a).add_const b
    refine (h.exp.ofReal_comp.mul_const y).congr_deriv ?_
    rw [radial, hI s hs]
    push_cast
    ring
  exact hd.hasDerivWithinAt.congr (fun r hr => by rw [radial, hI r hr])
    (by rw [radial, hI s hs])

theorem isRescaledTransport_radial {c : ℝ} (hc : 0 < c) :
    IsRescaledTransport (fun _ : ℝ => (univ : Set ℂ)) c 1 radial := by
  have htop : ∀ y, tangent (univ : Set ℂ) y = ⊤ := fun y => by
    rw [tangent, tangentConeAt_univ, Submodule.span_univ]
  refine ⟨fun s _ y hy => isSmoothFamilyAt_of_isOpen isOpen_univ hy,
    isCompact_sublevel_univ, hc, fun s _ y _ h => ?_,
    one_pos, fun u _ s hs he V _ ho => ?_, fun y _ _ => by simp [radial, radialExponent],
    fun y _ _ s hs => ?_, fun y _ _ s hs => ?_⟩
  · have h1 : ‖y‖ ^ 2 = 0 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
      exact h y (htop y ▸ trivial)
    rwa [h1, zero_div]
  · have hV : V = -(((1 / 2 : ℝ) : ℂ) • u s) := eq_neg_of_add_eq_zero_left
      (inner_self_eq_zero.1 (ho _ (htop _ ▸ trivial)))
    rw [hV, inner_neg_right, inner_smul_right, map_neg, RCLike.re_to_complex,
      Complex.re_ofReal_mul, ← RCLike.re_to_complex, inner_self_eq_norm_sq]
    nlinarith
  · refine ⟨mem_univ _, _, hasDerivWithinAt_radial y (-1 / 2) 0 (fun r hr => ?_) hs,
      fun w _ => ?_⟩
    · simp [radialExponent, hr.2]; ring
    · rw [show ((-1 / 2 : ℝ) : ℂ) * radial y s + ((1 / 2 : ℝ) : ℂ) • radial y s = 0 by
        push_cast; rw [smul_eq_mul]; ring, inner_zero_left]
  · refine ⟨mem_univ _, _, htop _ ▸ trivial,
      hasDerivWithinAt_radial y (1 / 2) (-1) (fun r hr => ?_) hs, fun w _ => ?_⟩
    · unfold radialExponent
      split_ifs with h
      · rw [le_antisymm h hr.1]; norm_num
      · ring
    · rw [show ((1 / 2 : ℝ) : ℂ) * radial y s - ((1 / 2 : ℝ) : ℂ) • radial y s = 0 by
        rw [smul_eq_mul]; ring, inner_zero_left]

/-! ### A zero space -/

/-- A continuous function on a connected set with integer values is constant. -/
theorem eq_of_integer_valued {f : ℝ → ℝ} {I : Set ℝ} (hI : IsPreconnected I)
    (hf : ContinuousOn f I) (hZ : ∀ s ∈ I, ∃ m : ℤ, f s = m) {a b : ℝ} (ha : a ∈ I)
    (hb : b ∈ I) : f a = f b := by
  have key : ∀ a ∈ I, ∀ b ∈ I, ¬ f a < f b := fun a ha b hb h => by
    obtain ⟨p, hp⟩ := hZ a ha
    obtain ⟨q, hq⟩ := hZ b hb
    have hpq : p + 1 ≤ q := by
      rw [hp, hq] at h
      exact_mod_cast h
    have hpq' : (p : ℝ) + 1 ≤ q := by exact_mod_cast hpq
    obtain ⟨c, hc, hfc⟩ := hI.intermediate_value ha hb hf
      (show (p : ℝ) + 1 / 2 ∈ Icc (f a) (f b) from ⟨by linarith, by linarith⟩)
    obtain ⟨r, hr⟩ := hZ c hc
    rw [hfc] at hr
    have h2 : ((2 * p + 1 : ℤ) : ℝ) = ((2 * r : ℤ) : ℝ) := by push_cast; linarith
    have h3 : 2 * p + 1 = 2 * r := by exact_mod_cast h2
    omega
  exact le_antisymm (not_lt.1 (key b hb a ha)) (not_lt.1 (key a ha b hb))

section Zero

variable [Subsingleton E] {d : ℕ}

/-- The tangent spaces in a zero space are zero. -/
theorem tangent_subsingleton (Y : Set E) (y : E) : tangent Y y = ⊥ :=
  eq_bot_iff.2 fun v _ => by simp [Subsingleton.elim v 0]

/-- In a zero space, for the form with the value one, every phase is one. -/
theorem hasSquaredPhase_iff (hd : d = 0) {η : E [⋀^Fin d]→ₗ[ℂ] ℂ} (hη : ∀ v, η v = 1)
    (Λ : Submodule ℝ E) (z : Circle) : HasSquaredPhase η Λ z ↔ z = 1 := by
  subst hd
  constructor
  · rintro ⟨b, -, h⟩
    exact Circle.ext (by simpa [hη] using h)
  · rintro rfl
    exact ⟨Module.Basis.empty _, by simp [hη], by simp [hη]⟩

/-- There the phase `exp (2πi a)` is that of the integers `a` alone. -/
theorem hasSquaredPhase_exp_iff (hd : d = 0) {η : E [⋀^Fin d]→ₗ[ℂ] ℂ} (hη : ∀ v, η v = 1)
    (Λ : Submodule ℝ E) (a : ℝ) :
    HasSquaredPhase η Λ (Circle.exp (2 * Real.pi * a)) ↔ ∃ m : ℤ, a = m := by
  rw [hasSquaredPhase_iff hd hη, Circle.exp_eq_one]
  refine exists_congr fun m => ?_
  rw [show (m : ℝ) * (2 * Real.pi) = 2 * Real.pi * m by ring,
    mul_right_inj' (by positivity)]

/-- In a zero space a degree is the difference of the gradings. -/
theorem hasMaslovDegree_iff (Y : Set E) (y : E) (Λ₀ Λ₁ : Submodule ℝ E) (a b : ℝ) (k : ℤ) :
    HasMaslovDegree Y y Λ₀ a Λ₁ b k ↔ (k : ℝ) = b - a := by
  constructor
  · rintro ⟨n, e, α, he, -, -, -, -, hk⟩
    obtain rfl : n = 0 := by
      by_contra hn
      exact he.ne_zero ⟨0, Nat.pos_of_ne_zero hn⟩ (Subsingleton.elim _ _)
    simpa using hk
  · intro hk
    have hs : ∀ Λ Λ' : Submodule ℝ E, Λ = Λ' := fun Λ Λ' =>
      Submodule.ext fun v => by simp [Subsingleton.elim v 0]
    exact ⟨0, Fin.elim0, Fin.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩, hs _ _,
      fun j => j.elim0, hs _ _, hs _ _, by simpa using hk⟩

end Zero

section Data

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Subsingleton E]

/-- The inclusion of the point in a zero space. -/
def zeroEmb : EmbeddedKahler.Models.Point → E := fun _ => 0

theorem isKahlerEmbedding_zeroEmb : IsKahlerEmbedding (d := 0) (zeroEmb (E := E)) :=
  ⟨⟨Manifold.isImmersion_of_injective_mfderiv (by simp) contMDiff_const fun _ =>
      fun a b _ => Subsingleton.elim (α := EmbeddedKahler.Models.Point) a b,
    Topology.IsEmbedding.of_subsingleton _⟩, isClosed_discrete _,
    fun _ _ => Subsingleton.elim _ _⟩

/-- In dimension zero no strip is rigid. -/
theorem rigidStrips_eq_empty {d : ℕ} (hd : d = 0) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M]
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M) (Tα Tβ : Set M) (x y : M) :
    rigidStrips J Tα Tβ x y = ∅ := by
  subst hd
  refine eq_empty_of_forall_notMem ?_
  rintro O ⟨φ, -, u, -, r, b, -, -, -, hm, hn, hb⟩
  rw [Subsingleton.elim (r.operator J) PointOrientation.nullOperator] at hb
  have := PointOrientation.m_eq_n hb
  omega

open EmbeddedKahler.Models in
/-- Floer data in a zero space, for integral gradings. -/
def pointFloer {Y : Set E} (hY : (0 : E) ∈ Y) {η : E → E [⋀^Fin 0]→ₗ[ℂ] ℂ} (hη : ∀ y v, η y v = 1)
    {L₀ L₁ : Set E} (θ₀ θ₁ : E → ℝ) (hθ₀ : ∀ y, ∃ m : ℤ, θ₀ y = m)
    (hθ₁ : ∀ y, ∃ m : ℤ, θ₁ y = m) :
    FloerData (d := 0) Y η L₀ θ₀ L₁ θ₁ where
  M := Point
  ι := zeroEmb
  isKahlerEmbedding := isKahlerEmbedding_zeroEmb
  range_eq := by
    rw [Subsingleton.eq_univ_of_nonempty ⟨0, hY⟩]
    exact eq_univ_of_forall fun y => ⟨0, Subsingleton.elim _ _⟩
  isVolumeFormOn := isVolumeFormOn_const_one _ hη
  isGradedLagrangian_fst := isGradedLagrangian_of_subsingleton
    (fun y _ => Subsingleton.elim 0 y ▸ hY) hη fun y _ => hθ₀ y
  isGradedLagrangian_snd := isGradedLagrangian_of_subsingleton
    (fun y _ => Subsingleton.elim 0 y ▸ hY) hη fun y _ => hθ₁ y
  isCompact_fst := (toFinite _).isCompact
  isCompact_snd := (toFinite _).isCompact
  hamiltonian := fun _ _ => 0
  flow := fun _ y => y
  isHamiltonianFlow :=
    SeidelSmith.isHamiltonianFlow_id (isSymplecticSubmanifold_finite (toFinite Y))
  grading := fun y _ => θ₁ y
  continuousOn_grading := by
    have : (Function.uncurry fun (y : E) (_ : ℝ) => θ₁ y) = fun _ => θ₁ 0 :=
      funext fun p => congrArg θ₁ (Subsingleton.elim _ _)
    rw [this]
    exact continuousOn_const
  grading_zero := fun _ _ => rfl
  hasSquaredPhase := fun y _ _ _ => (hasSquaredPhase_exp_iff rfl (hη y) _ _).2 (hθ₁ y)
  J := complexStructurePath Point
  isRegularPath := by
    refine ⟨⟨PlaneModel.isAlmostComplexPath_smul_I 0, fun _ _ p v _ =>
        ⟨congrArg₂ (inducedForm (d := 0) zeroEmb p) (Subsingleton.elim (α := Point) _ _)
          (Subsingleton.elim (α := Point) _ _),
          fun hv => absurd (Subsingleton.elim (α := Point) v 0) hv⟩,
        ⟨∅, isCompact_empty, fun _ _ _ _ _ => Subsingleton.elim _ _⟩, isKahlerEmbedding_zeroEmb⟩,
      fun y _ => by simp [tangent_subsingleton], fun x hx y hy φ u _ => ⟨0, ?_⟩⟩
    exact ⟨pointRep, PointOrientation.emptyBorder, isOver_pointRep hx.1 hx.2 φ,
        fun _ _ => Subsingleton.elim _ _,
        isLinearization_pointRep _, rfl, rfl,
        (operator_pointRep _).symm ▸ PointOrientation.isFraming_empty⟩

variable {d : ℕ} {Y : Set E} {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {L₀ L₁ : Set E} {θ₀ θ₁ : E → ℝ}

/-- In a zero space the grading does not move along the isotopy. -/
theorem grading_eq (D : FloerData Y η L₀ θ₀ L₁ θ₁) (hd : d = 0) (hη : ∀ y v, η y v = 1)
    (h1 : (0 : E) ∈ L₁) : D.grading 0 1 = θ₁ 0 := by
  rw [← D.grading_zero 0 h1]
  refine eq_of_integer_valued (isPreconnected_Icc (a := (0 : ℝ)) (b := 1))
    (D.continuousOn_grading.comp (continuous_const.prodMk continuous_id).continuousOn
      fun s hs => ⟨h1, hs⟩) (fun s hs => ?_) ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
  exact (hasSquaredPhase_exp_iff hd (hη _) _ _).1 (D.hasSquaredPhase 0 h1 s hs)

/-- The one generator has the difference of the gradings as its degree. -/
theorem hasDegree_iff (D : FloerData Y η L₀ θ₀ L₁ θ₁) (hd : d = 0) (hη : ∀ y v, η y v = 1)
    (h1 : (0 : E) ∈ L₁) (x : D.Generator) (k : ℤ) :
    D.HasDegree x k ↔ (k : ℝ) = θ₁ 0 - θ₀ 0 := by
  rw [← grading_eq D hd hη h1, show θ₀ 0 = θ₀ (D.ι x) from congrArg θ₀ (Subsingleton.elim _ _)]
  constructor
  · rintro ⟨y, -, -, h⟩
    rw [hasMaslovDegree_iff] at h
    rw [show (0 : E) = y from Subsingleton.elim _ _]
    exact h
  · exact fun h => ⟨0, h1, Subsingleton.elim _ _, (hasMaslovDegree_iff ..).2 h⟩

/-- There is exactly one generator. -/
theorem existsUnique_generator (D : FloerData Y η L₀ θ₀ L₁ θ₁) (hY : (0 : E) ∈ Y)
    (h0 : (0 : E) ∈ L₀) (h1 : (0 : E) ∈ L₁) : ∃! _x : D.Generator, True := by
  obtain ⟨p, -⟩ := (D.range_eq.symm ▸ hY : (0 : E) ∈ range D.ι)
  refine ⟨⟨p, ?_, 0, h1, Subsingleton.elim _ _⟩, trivial, fun x _ =>
    Subtype.ext (D.isKahlerEmbedding.1.2.injective (Subsingleton.elim _ _))⟩
  show D.ι p ∈ L₀
  rwa [Subsingleton.elim (D.ι p) 0]

/-- With the zero differential the cohomology is the part of the complex in that degree. -/
theorem gradedCohomology_zero {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] [Module R V]
    (C : ℤ → Submodule R V) (k : ℤ) :
    Nonempty (gradedCohomology (0 : V →ₗ[R] V) C k ≃ₗ[R] C k) :=
  ⟨(Submodule.quotEquivOfEqBot _ (by simp)).trans (LinearEquiv.ofEq _ _ (by simp))⟩

/-- The part of a degree of the free module on the one generator. -/
theorem supported_degree (D : FloerData Y η L₀ θ₀ L₁ θ₁) (hd : d = 0) (hη : ∀ y v, η y v = 1)
    (hY : (0 : E) ∈ Y) (h0 : (0 : E) ∈ L₀) (h1 : (0 : E) ∈ L₁) (R : Type) [CommRing R] (k : ℤ) :
    ((k : ℝ) = θ₁ 0 - θ₀ 0 →
        Nonempty (↥(Finsupp.supported R R {x | D.HasDegree x k}) ≃ₗ[R] R)) ∧
      ((k : ℝ) ≠ θ₁ 0 - θ₀ 0 →
        Subsingleton ↥(Finsupp.supported R R {x | D.HasDegree x k})) := by
  refine ⟨fun hk => ?_, fun hk => ?_⟩
  · obtain ⟨x, -, hx⟩ := existsUnique_generator D hY h0 h1
    let : Unique D.Generator := ⟨⟨x⟩, fun z => hx z trivial⟩
    rw [show {x | D.HasDegree x k} = univ from
      eq_univ_of_forall fun x => (hasDegree_iff D hd hη h1 x k).2 hk, Finsupp.supported_univ]
    exact ⟨Submodule.topEquiv.trans (Finsupp.uniqueLinearEquiv R R x)⟩
  · rw [show {x | D.HasDegree x k} = ∅ from
      eq_empty_of_forall_notMem fun x h => hk ((hasDegree_iff D hd hη h1 x k).1 h),
      Finsupp.supported_empty]
    infer_instance

/-- The cohomology in a zero space is the field in the difference of the gradings. -/
theorem cohomology_point (D : FloerData Y η L₀ θ₀ L₁ θ₁) (hd : d = 0) (hη : ∀ y v, η y v = 1)
    (hY : (0 : E) ∈ Y) (h0 : (0 : E) ∈ L₀) (h1 : (0 : E) ∈ L₁) (k : ℤ) :
    ((k : ℝ) = θ₁ 0 - θ₀ 0 → Nonempty (D.cohomology k ≃ₗ[ZMod 2] ZMod 2)) ∧
      ((k : ℝ) ≠ θ₁ 0 - θ₀ 0 → Subsingleton (D.cohomology k)) := by
  have hD : D.differential = 0 := Finsupp.lhom_ext fun y c => by
    simp only [FloerData.differential, Finsupp.linearCombination_single,
      rigidStrips_eq_empty hd, ncard_empty, Nat.cast_zero, Finsupp.single_zero, finsum_zero,
      smul_zero, LinearMap.zero_apply]
  obtain ⟨h2, h3⟩ := supported_degree D hd hη hY h0 h1 (ZMod 2) k
  obtain ⟨e⟩ : Nonempty (D.cohomology k ≃ₗ[ZMod 2]
      ↥(Finsupp.supported (ZMod 2) (ZMod 2) {x | D.HasDegree x k})) := by
    have h := gradedCohomology_zero (R := ZMod 2)
      (fun i => Finsupp.supported (ZMod 2) (ZMod 2) {x | D.HasDegree x i}) k
    rw [← hD] at h
    exact h
  exact ⟨fun hk => (h2 hk).map e.trans, fun hk =>
    have := h3 hk
    e.injective.subsingleton⟩

/-- With signs it is the ring, in the same degree. -/
theorem cohomologyOver_point (D : FloerData Y η L₀ θ₀ L₁ θ₁) (hd : d = 0)
    (hη : ∀ y v, η y v = 1) (hY : (0 : E) ∈ Y) (h0 : (0 : E) ∈ L₀) (h1 : (0 : E) ∈ L₁)
    (R : Type) [CommRing R] (o : CoherentOrientation {D.J} D.firstSet D.secondSet) (k : ℤ) :
    ((k : ℝ) = θ₁ 0 - θ₀ 0 → Nonempty (D.cohomologyOver R o k ≃ₗ[R] R)) ∧
      ((k : ℝ) ≠ θ₁ 0 - θ₀ 0 → Subsingleton (D.cohomologyOver R o k)) := by
  have hD : D.differentialOver R o = 0 := Finsupp.lhom_ext fun y c => by
    simp only [FloerData.differentialOver, Finsupp.linearCombination_single,
      PointOrientation.signedCount_zeroDim hd, Int.cast_zero, Finsupp.single_zero, finsum_zero,
      smul_zero, LinearMap.zero_apply]
  obtain ⟨h2, h3⟩ := supported_degree D hd hη hY h0 h1 R k
  obtain ⟨e⟩ : Nonempty (D.cohomologyOver R o k ≃ₗ[R]
      ↥(Finsupp.supported R R {x | D.HasDegree x k})) := by
    have h := gradedCohomology_zero (R := R)
      (fun i => Finsupp.supported R R {x | D.HasDegree x i}) k
    rw [← hD] at h
    exact h
  exact ⟨fun hk => (h2 hk).map e.trans, fun hk =>
    have := h3 hk
    e.injective.subsingleton⟩

end Data

/-! ### No strands -/

/-- The slice for no block is a point. -/
theorem subsingleton_slice_zero : Subsingleton (Slice 0) :=
  ⟨fun _ _ => Subtype.ext (PiLp.ext fun p => p.1.elim0)⟩

attribute [local instance] subsingleton_slice_zero

/-- It is the fibre over the empty tuple. -/
theorem fibre_zero (μ : Fin (2 * 0) → ℂ) : fibre 0 μ = univ :=
  eq_univ_of_forall fun y => by simp [fibre]

/-- Its volume form is one. -/
theorem fibreVolume_zero (y : Slice 0) (v : Fin (2 * 0) → Slice 0) : fibreVolume 0 y v = 1 := by
  have h : Function.Surjective (fderiv ℂ (adjointQuotient 0) y) := fun w =>
    ⟨0, funext fun k => k.elim0⟩
  have : IsEmpty (Fin (2 * 0 + (2 * 0 - 1))) := ⟨fun k => k.elim0⟩
  rw [fibreVolume, dif_pos h]
  show (Module.finBasisOfFinrankEq ℂ (Slice 0) (finrank_slice 0)).det _ = 1
  rw [Module.Basis.det_apply, Matrix.det_isEmpty]

/-- The empty configurations are one. -/
theorem subsingleton_configuration_zero :
    Subsingleton (UnorderedConfigurationSpace (Fin (2 * 0)) ℂ) :=
  ⟨fun a b => Quot.induction_on a fun _ => Quot.induction_on b fun _ =>
    congrArg _ (Subtype.ext (funext fun k => k.elim0))⟩

/-- The empty motion is a loop of the empty braid. -/
theorem isBraidLoop_zero (t : Fin (2 * 0) → ℝ) (γ : ℝ → Fin (2 * 0) → ℂ)
    (β : Braid.BraidGroup (2 * 0)) : IsBraidLoop t β γ := by
  have hs := subsingleton_configuration_zero
  have hi : ∀ μ : Fin (2 * 0) → ℂ, Function.Injective μ := fun _ k => k.elim0
  have hc : ∀ γ : ℝ → Fin (2 * 0) → ℂ, ContinuousOn γ (Icc 0 1) := fun _ =>
    (continuous_pi fun k => k.elim0).continuousOn
  refine ⟨⟨?_, funext fun k => k.elim0, by simp [Set.range_eq_empty],
    fun s _ => ⟨hi _, by simp⟩⟩, Braid.planeBase _, Path.refl _, Path.refl _, [],
    ⟨hc _, fun _ => ⟨hi _, Subsingleton.elim _ _⟩⟩, ⟨hc _, fun _ => ⟨hi _, Subsingleton.elim _ _⟩⟩,
    ?_, ?_⟩
  · rw [show γ = fun _ k => k.elim0 from funext fun _ => funext fun k => k.elim0]
    exact contDiff_const
  · have h : MonoidHom.id (Braid.BraidGroup (2 * 0)) = 1 :=
      Braid.BraidGroup.hom_ext fun i => i.elim0
    rw [show β = 1 from DFunLike.congr_fun h β]
    exact map_one _
  · rw [show ((Path.refl (Braid.planeBase (2 * 0))).trans (wordLoop [])).trans
      (Path.refl (Braid.planeBase (2 * 0))).symm = Path.refl _ from
        Path.ext (funext fun _ => Subsingleton.elim _ _)]

/-- The point is carried to itself. -/
theorem isRescaledTransport_slice_zero (F : ℝ → Set (Slice 0))
    (hF : ∀ s, (0 : Slice 0) ∈ F s) {c σ : ℝ} (hc : 0 < c) (hσ : 0 < σ) :
    IsRescaledTransport F c σ (fun _ _ => 0) := by
  obtain rfl : F = fun _ => univ :=
    funext fun s => eq_univ_of_forall fun y => Subsingleton.elim 0 y ▸ hF s
  have h0 : ∀ y : Slice 0, ‖y‖ ^ 2 / 4 < c := fun y => by
    rwa [Subsingleton.elim y 0, norm_zero, sq, zero_mul, zero_div]
  exact ⟨fun s _ y hy => isSmoothFamilyAt_of_isOpen isOpen_univ hy,
    isCompact_sublevel_univ, hc,
    fun s _ y _ _ => h0 y, hσ, fun u _ s _ he => absurd he (h0 _).ne,
    fun _ _ _ => Subsingleton.elim _ _, fun _ _ _ => isTransportLine_of_finite
      (fun _ _ => toFinite _) (fun s _ => hF s) fun _ _ => differentiableWithinAt_const _,
    fun _ _ _ => isLiouvilleLine_of_finite (toFinite _) (hF 1) fun _ _ => rfl⟩

/-- For no strands a continued grading stays where it started. -/
theorem transported_eq {L : Set (Slice 0)} (h0 : (0 : Slice 0) ∈ L) {σ : ℝ} (hσ : 0 ≤ σ)
    {g : Slice 0 → ℝ → ℝ} (hg : ContinuousOn (Function.uncurry g) (L ×ˢ Icc 0 σ))
    {P : ℝ → Slice 0} {Λ : ℝ → Submodule ℝ (Slice 0)}
    (hph : ∀ s ∈ Icc (0 : ℝ) σ, HasSquaredPhase (E := Slice 0) (fibreVolume 0 (P s)) (Λ s)
      (Circle.exp (2 * Real.pi * g 0 s))) :
    g 0 σ = g 0 0 :=
  eq_of_integer_valued (isPreconnected_Icc (a := (0 : ℝ)) (b := σ))
    (hg.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hs => ⟨h0, hs⟩)
    (fun s hs => (hasSquaredPhase_exp_iff (d := 2 * 0) rfl (fibreVolume_zero _) _ _).1 (hph s hs))
    ⟨hσ, le_rfl⟩ ⟨le_rfl, hσ⟩

end SymplecticKhovanov.Models

end
