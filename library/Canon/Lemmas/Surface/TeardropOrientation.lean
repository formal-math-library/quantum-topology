import Canon.Lemmas.Surface.TeardropRegions
import Canon.Lemmas.Surface.OrientationLift

/-!
# A track that cannot be oriented

`TeardropTrack.carrier` is the carrier of a train track.  A point that runs once through the loop
comes back to the switch against the direction in which it left, so that the orientation cover of
this track has no continuous section.

## Main results

* `TeardropTrack.exists_trainTrack`
* `TeardropTrack.not_exists_section`
-/

open Filter Set Topology Real
open scoped Manifold

noncomputable section

namespace AxisTrack

/-- On a punctured plane a continuous vector field along a continuous map is a continuous map to
the tangent bundle. -/
theorem continuous_tangentVector {A : Finset ℝ} {X : Type*} [TopologicalSpace X]
    {f : X → punctured A} (hf : Continuous f) {v : X → Plane} (hv : Continuous v) :
    Continuous fun x => (⟨f x, v x⟩ : TangentBundle (𝓡 2) (punctured A)) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨hf.continuousAt, hv.continuousAt.congr (Eventually.of_forall fun y => ?_)⟩
  have hy : achart Plane (f y) = achart Plane (f x) := Subtype.ext rfl
  show v y = tangentCoordChange (𝓡 2) (f y) (f x) (f y) (v y)
  rw [tangentCoordChange, hy]
  exact ((tangentBundleCore (𝓡 2) (punctured A)).coordChange_self _ _
    (by simp [chartAt_source]) _).symm

end AxisTrack

namespace TeardropTrack

open AxisTrack BranchTrack Surface Surface.TrainTrack

theorem exists_trainTrack : ∃ τ : TrainTrack space,
    τ.carrier = carrier ∧ τ.switches = {origin, tip} := by
  refine ⟨⟨carrier, {origin, tip}, ?_, ⟨isClosed_carrier, fun x hx => ?_, fun γ hγ _ =>
    exists_cusp (by simp) (by simp; norm_num) γ hγ⟩,
    fun x hx => eulerCharacteristic_component_neg hx⟩, rfl, rfl⟩
  · rintro x (rfl | rfl)
    · exact mem_carrier_of_nonpos le_rfl rfl
    · exact Or.inr ⟨rfl, le_rfl⟩
  · obtain ⟨n, v, ⟨U, c, h1, h2, h3, h4, h5, h6, h7, h8⟩, -, hn⟩ := exists_hasArcs hx
    exact ⟨U, n, c, v, h1, h2, h3, h4, h5, h6, h7, h8, hn⟩

theorem loop_mem_space (s : Icc (-2 : ℝ) 2) : loop s ∈ space := by
  refine mem_space_of_height ?_
  by_cases h : (loop s) 1 = 0
  · refine Or.inr ?_
    show 4 - (s : ℝ) ^ 2 ≠ -2 ∧ 4 - (s : ℝ) ^ 2 ≠ -1 ∧ 4 - (s : ℝ) ^ 2 ≠ 1
    rcases mul_eq_zero.1 h with h | h
    · rw [pow_eq_zero_iff two_ne_zero |>.1 h]; norm_num
    · rw [h]; norm_num
  · exact Or.inl h

/-- The loop as a curve in the surface. -/
def loopIn (s : Icc (-2 : ℝ) 2) : space := ⟨loop s, loop_mem_space s⟩

theorem loopIn_mem (s : Icc (-2 : ℝ) 2) : loopIn s ∈ carrier := by
  have h0 : 0 ≤ (loop s) 0 := by
    show 0 ≤ 4 - (s : ℝ) ^ 2
    nlinarith [s.2.1, s.2.2]
  refine Or.inl ?_
  rcases h0.eq_or_lt with h | h
  · have h1 : (loop s) 1 = (loop s) 0 ^ 2 * s := rfl
    show (loop s) 0 ≤ 4 ∧ |(loop s) 1| = bulge ((loop s) 0)
    rw [h1, ← h, bulge_of_nonpos le_rfl]
    norm_num
  · exact (abs_eq_bulge_iff h).2 (congrArg loop (param_loop h.ne'))

variable {τ : TrainTrack space} (h : τ.carrier = carrier)

include h in
theorem isTangent_loop (s : Icc (-2 : ℝ) 2) : τ.IsTangent (loopIn s) (deriv loop s) := by
  have key {b : ℝ} (hb : ∀ t ∈ Ioo (0 : ℝ) 1, (s : ℝ) + b * t ∈ Icc (-2 : ℝ) 2) :
      τ.IsTangent (loopIn s) (b • deriv loop s) := by
    have hd : HasDerivAt (fun t => loop (s + b * t)) (b • deriv loop s) 0 := by
      have hc : Differentiable ℝ fun t => loop (s + b * t) :=
        (contDiff_loop.differentiable one_ne_zero).comp (by fun_prop)
      have := (hc 0).hasDerivAt
      rwa [deriv_loop_arc, mul_zero, add_zero] at this
    have := smul_deriv_mem_posTangentConeAt hd (s := chartAt Plane (loopIn s) ''
      (τ.carrier ∩ (chartAt Plane (loopIn s)).source)) (fun t ht => ⟨loopIn ⟨_, hb t ht⟩,
        ⟨h.ge (loopIn_mem _), by rw [chartAt_source]; trivial⟩, rfl⟩) zero_le_one
    rw [one_smul, mul_zero, add_zero] at this
    exact this
  rcases le_total (s : ℝ) 0 with h0 | h0
  · have := key (b := 1) fun t ht => ⟨by linarith [s.2.1, ht.1], by linarith [ht.2]⟩
    rwa [one_smul] at this
  · have := key (b := -1) fun t ht => ⟨by linarith [ht.2], by linarith [s.2.2, ht.1]⟩
    rw [neg_one_smul] at this
    simpa using OrientationCover.isTangent_neg (h.ge (loopIn_mem s)) this

/-- The loop with its direction of travel, a path in the orientation cover. -/
def lift (s : Icc (-2 : ℝ) 2) : τ.OrientationCover :=
  Quot.mk _ ⟨⟨loopIn s, deriv loop s⟩, h.ge (loopIn_mem s), deriv_loop_ne_zero _,
    isTangent_loop h s⟩

theorem continuous_lift : Continuous (lift h) := by
  refine continuous_quot_mk.comp (Continuous.subtype_mk (continuous_tangentVector ?_ ?_) _)
  · exact (contDiff_loop.continuous.comp continuous_subtype_val).subtype_mk _
  · exact (contDiff_loop.continuous_deriv le_rfl).comp continuous_subtype_val

include h in
/-- The track cannot be oriented: along the loop an orientation comes back reversed. -/
theorem not_exists_section : ¬∃ f : τ.carrier → τ.OrientationCover, Continuous f ∧
    ∀ x, OrientationCover.proj (f x) = x := by
  rintro ⟨f, hf, hfp⟩
  let γ : Icc (-2 : ℝ) 2 → τ.carrier := fun s => ⟨loopIn s, h.ge (loopIn_mem s)⟩
  have hγ : Continuous γ :=
    ((contDiff_loop.continuous.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  let a : Icc (-2 : ℝ) 2 := ⟨-2, by norm_num⟩
  let b : Icc (-2 : ℝ) 2 := ⟨2, by norm_num⟩
  have hab : γ a = γ b := Subtype.ext (Subtype.ext (by
    show loop (-2) = loop 2
    ext i; fin_cases i <;> norm_num [loop]))
  have hne : lift h a ≠ lift h b := fun e => by
    have hr : SameRay ℝ (deriv loop (-2)) (deriv loop 2) := (OrientationCover.mk_eq_mk_iff.1 e).2
    have hd : deriv loop 2 = -deriv loop (-2) := by
      rw [(hasDerivAt_loop 2).deriv, (hasDerivAt_loop (-2)).deriv]
      ext i; fin_cases i <;> norm_num
    rw [hd] at hr
    exact deriv_loop_ne_zero _ (eq_zero_of_sameRay_self_neg hr)
  have : PreconnectedSpace (Icc (-2 : ℝ) 2) := Subtype.preconnectedSpace isPreconnected_Icc
  have hu {g : Icc (-2 : ℝ) 2 → τ.OrientationCover} (hg : Continuous g)
      (hp : ∀ s, OrientationCover.proj (g s) = γ s) (e : f (γ a) = g a) : g a = g b := by
    have := OrientationCover.isCoveringMap_proj.eq_of_comp_eq (hf.comp hγ) hg
      (funext fun s => (hfp (γ s)).trans (hp s).symm) a e
    rw [← this]
    exact congrArg f hab
  rcases OrientationCover.eq_or_eq_involution (ξ := lift h a) (η := f (γ a)) (by rw [hfp]; rfl)
    with e | e
  · exact hne (hu (continuous_lift h) (fun s => rfl) e)
  · exact hne (OrientationCover.involution.injective
      (hu (OrientationCover.involution.continuous.comp (continuous_lift h))
        (fun s => OrientationCover.proj_involution _) e))

end TeardropTrack
