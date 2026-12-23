import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.TietzeExtension

/-!
# Real lifts of circle-valued maps on subsets

A map to the circle lifts on a set when it is there the exponential of a continuous real
function.  Two lifts on a preconnected set differ by a constant, lifts on closed sets with a
preconnected intersection glue, a lift on a closed set extends to a neighbourhood, and maps lift
on continuous injective images of convex compact sets.
-/

open Set Metric
open scoped Topology Real

namespace Manifold3.Sweep

variable {X : Type*} [TopologicalSpace X] {f f' : X → Circle} {s t : Set X}

/-- The map `f` lifts to a continuous real function on `s`. -/
def HasLift (f : X → Circle) (s : Set X) : Prop :=
  ∃ g : X → ℝ, ContinuousOn g s ∧ ∀ x ∈ s, Circle.exp (g x) = f x

/-- A lift restricts to subsets. -/
theorem HasLift.mono (h : HasLift f t) (hst : s ⊆ t) : HasLift f s :=
  let ⟨g, hg, he⟩ := h
  ⟨g, hg.mono hst, fun x hx => he x (hst hx)⟩

/-- Two lifts on a preconnected set differ by a constant. -/
theorem exists_eq_add_of_isPreconnected {g g' : X → ℝ} (hs : IsPreconnected s)
    (hg : ContinuousOn g s) (hg' : ContinuousOn g' s)
    (he : ∀ x ∈ s, Circle.exp (g x) = Circle.exp (g' x)) :
    ∃ n : ℤ, ∀ x ∈ s, g x = g' x + n * (2 * π) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, fun x hx => hx.elim⟩
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (he x₀ hx₀)
  refine ⟨n, Circle.isCoveringMap_exp.eqOn_of_comp_eqOn hs hg
    (hg'.add continuousOn_const) (fun x hx => ?_) hx₀ hn⟩
  show Circle.exp (g x) = Circle.exp (g' x + n * (2 * π))
  rw [Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one, he x hx]

/-- Lifts on two closed sets with preconnected intersection glue. -/
theorem HasLift.union (hs : IsClosed s) (ht : IsClosed t) (hst : IsPreconnected (s ∩ t))
    (h : HasLift f s) (h' : HasLift f t) : HasLift f (s ∪ t) := by
  classical
  obtain ⟨g, hg, he⟩ := h
  obtain ⟨g', hg', he'⟩ := h'
  obtain ⟨n, hn⟩ := exists_eq_add_of_isPreconnected hst (hg.mono inter_subset_left)
    (hg'.mono inter_subset_right) fun x hx => (he x hx.1).trans (he' x hx.2).symm
  refine ⟨fun x => if x ∈ s then g x else g' x + n * (2 * π), ?_, fun x hx => ?_⟩
  · refine ContinuousOn.union_of_isClosed ?_ ?_ hs ht
    · exact hg.congr fun x hx => if_pos hx
    · refine (hg'.add (continuousOn_const (c := (n : ℝ) * (2 * π)))).congr fun x hx => ?_
      by_cases hxs : x ∈ s
      · exact (if_pos hxs).trans (hn x ⟨hxs, hx⟩)
      · exact if_neg hxs
  · by_cases hxs : x ∈ s
    · simp only [hxs, if_true]
      exact he x hxs
    · simp only [hxs, if_false, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
      exact he' x (hx.resolve_left hxs)

/-- A lift on a closed set of a normal space extends to an open neighbourhood of it, without
changing its values. -/
theorem exists_lift_nhds [NormalSpace X] (hf : Continuous f) (hs : IsClosed s) {g : X → ℝ}
    (hg : ContinuousOn g s) (he : ∀ x ∈ s, Circle.exp (g x) = f x) :
    ∃ (U : Set X) (g' : X → ℝ), IsOpen U ∧ s ⊆ U ∧ ContinuousOn g' U ∧
      (∀ x ∈ U, Circle.exp (g' x) = f x) ∧ EqOn g' g s := by
  obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq hs
    ⟨s.domRestrict g, continuousOn_iff_continuous_domRestrict.1 hg⟩
  have hGs : ∀ x ∈ s, G x = g x := fun x hx => DFunLike.congr_fun hG ⟨x, hx⟩
  let r : X → ℂ := fun x => ((f x / Circle.exp (G x) : Circle) : ℂ)
  have hr : Continuous r := continuous_subtype_val.comp (hf.div' (Circle.exp.continuous.comp
    G.continuous))
  have hr1 : ∀ x ∈ s, r x = 1 := fun x hx => by
    show ((f x / Circle.exp (G x) : Circle) : ℂ) = 1
    rw [hGs x hx, he x hx, div_self', Circle.coe_one]
  refine ⟨r ⁻¹' Complex.slitPlane, fun x => G x + Complex.arg (r x),
    Complex.isOpen_slitPlane.preimage hr, fun x hx => ?_, ?_, fun x _ => ?_, fun x hx => ?_⟩
  · simp [hr1 x hx]
  · exact G.continuous.continuousOn.add fun x hx =>
      ((Complex.continuousAt_arg hx).comp hr.continuousAt).continuousWithinAt
  · show Circle.exp (G x + Complex.arg (r x)) = f x
    rw [Circle.exp_add, Circle.exp_arg]
    exact mul_div_cancel _ _
  · simp [hr1 x hx, hGs x hx]

/-- Every point has an open neighbourhood with a lift of prescribed value at the point. -/
theorem exists_local_lift [NormalSpace X] [T1Space X] (hf : Continuous f) (x : X) :
    ∃ (U : Set X) (g : X → ℝ), IsOpen U ∧ x ∈ U ∧ ContinuousOn g U ∧
      ∀ y ∈ U, Circle.exp (g y) = f y := by
  obtain ⟨U, g, hU, hxU, hg, he, -⟩ := exists_lift_nhds hf (isClosed_singleton (x := x))
    (g := fun _ => Complex.arg (f x)) continuousOn_const
    (fun y hy => by rw [mem_singleton_iff.1 hy]; exact Circle.exp_arg (f x))
  exact ⟨U, g, hU, hxU rfl, hg, he⟩

/-- A map lifts on a continuous injective image of a compact convex set. -/
theorem hasLift_image_convex [T2Space X] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K : Set V} (hK : IsCompact K) (hKc : Convex ℝ K) {D : V → X} (hD : ContinuousOn D K)
    (hi : InjOn D K) (hf : ContinuousOn f (D '' K)) : HasLift f (D '' K) := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
  · exact ⟨0, by simp, by simp⟩
  have : ContractibleSpace K := hKc.contractibleSpace ⟨v₀, hv₀⟩
  have : LocallyPathConnectedSpace K := hKc.locallyPathConnectedSpace
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let φ : C(K, Circle) := ⟨fun v => f (D v),
    hf.comp_continuous (hD.comp_continuous continuous_subtype_val fun v => v.2)
      fun v => ⟨v, v.2, rfl⟩⟩
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : ℝ, Circle.exp e₀ = φ ⟨v₀, hv₀⟩ := ⟨_, Circle.exp_arg _⟩
  obtain ⟨Φ, ⟨-, hΦ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts φ
    ⟨v₀, hv₀⟩ e₀ he₀
  let ψ : K → D '' K := fun v => ⟨D v, v, v.2, rfl⟩
  have hψ : Continuous ψ :=
    (hD.comp_continuous continuous_subtype_val fun v => v.2).subtype_mk _
  have hψb : Function.Bijective ψ :=
    ⟨fun v w h => Subtype.ext (hi v.2 w.2 (congrArg Subtype.val h)), by
      rintro ⟨_, v, hv, rfl⟩; exact ⟨⟨v, hv⟩, rfl⟩⟩
  let h : K ≃ₜ D '' K := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ψ hψb) hψ
  refine ⟨fun x => if hx : x ∈ D '' K then Φ (h.symm ⟨x, hx⟩) else 0, ?_, fun x hx => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (Φ.continuous.comp h.symm.continuous).congr fun x => (by simp only [Set.domRestrict_apply, Subtype.coe_prop, dite_true]; rfl)
  · have hval : D (h.symm ⟨x, hx⟩) = x := congrArg Subtype.val (h.apply_symm_apply ⟨x, hx⟩)
    simp only [hx, dite_true]
    exact (congrFun hΦ _).trans (congrArg f hval)

end Manifold3.Sweep
