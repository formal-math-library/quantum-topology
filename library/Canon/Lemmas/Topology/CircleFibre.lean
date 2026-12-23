/-
Fibres of maps to the circle: maps that miss a point, constant maps, subsets of the circle.
-/
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.Topology.CircleMaps
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.FiberBundle.Trivialization

/-!
# Maps to the circle with an empty fibre or a full fibre

Facts in Mathlib's terms about a continuous map `f` from a space to the unit circle.

* `Circle.exists_lift_of_forall_ne`: if `f` misses a point, it lifts through `Circle.exp`.
* `Circle.map_eq_one_of_forall_ne`: such a map is trivial on fundamental groups.
* `Circle.map_eq_one_of_forall_eq`: a constant map is trivial on fundamental groups.
* `Circle.not_isOpen_singleton`: the circle has no isolated point.
* `Circle.eq_univ_of_continuous_injective`: a subset of the circle into which the circle maps
  continuously and injectively is the whole circle.
* `Bundle.Trivialization.exists_homeomorph_preimage_baseSet`: a local trivialisation, read as a
  homeomorphism from the preimage of its base set onto the product of the base set and the
  fibre.
-/

namespace Bundle.Trivialization

variable {Z B F : Type*} [TopologicalSpace Z] [TopologicalSpace B] [TopologicalSpace F]
  {proj : Z → B}

/-- A local trivialisation restricts to a homeomorphism from the preimage of its base set `U`
onto `U × F` whose first component is the projection. -/
theorem exists_homeomorph_preimage_baseSet (e : Trivialization F proj) :
    ∃ h : ↥(proj ⁻¹' e.baseSet) ≃ₜ ↥e.baseSet × F, ∀ x, ((h x).1 : B) = proj x := by
  refine ⟨(Homeomorph.setCongr e.source_eq.symm).trans
    (e.toOpenPartialHomeomorph.toHomeomorphSourceTarget.trans
      ((Homeomorph.setCongr e.target_eq).trans
        ((Homeomorph.Set.prod e.baseSet Set.univ).trans
          (Homeomorph.prodCongr (Homeomorph.refl _) (Homeomorph.Set.univ F))))), fun x => ?_⟩
  exact e.coe_fst (e.mem_source.2 x.2)

end Bundle.Trivialization

namespace Circle

open Real

/-- A point of the unit circle other than `-1` lies in the slit plane. -/
theorem coe_mem_slitPlane {w : Circle} (hw : w ≠ -1) : (w : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra h
  rw [not_or, not_lt, not_not] at h
  obtain ⟨hre, him⟩ := h
  have hn : Complex.normSq (w : ℂ) = 1 := by
    rw [Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]
  rw [Complex.normSq_apply, him, mul_zero, add_zero] at hn
  have hre' : (w : ℂ).re = -1 := by nlinarith
  apply hw
  apply Circle.ext
  apply Complex.ext
  · rw [hre']
    simp
  · rw [him]
    simp

/-- A continuous map to the circle that misses the point `p` lifts through the covering
`Circle.exp`: the argument of `-f / p` is continuous. -/
theorem exists_lift_of_forall_ne {A : Type*} [TopologicalSpace A] (f : C(A, Circle)) (p : Circle)
    (hp : ∀ a, f a ≠ p) : ∃ F : C(A, ℝ), ∀ a, Circle.exp (F a) = f a := by
  have hg : ∀ a, -(f a / p) ≠ -1 := by
    intro a h
    have h1 : f a / p = 1 := neg_injective h
    exact hp a (div_eq_one.1 h1)
  have hcont : Continuous fun a => Complex.arg ((-(f a / p) : Circle) : ℂ) := by
    refine continuous_iff_continuousAt.2 fun a => ?_
    have h1 : ContinuousAt (fun a => ((-(f a / p) : Circle) : ℂ)) a := by
      have : Continuous fun a => ((-(f a / p) : Circle) : ℂ) :=
        continuous_subtype_val.comp ((f.continuous.div_const p).neg)
      exact this.continuousAt
    exact ContinuousAt.comp (f := fun a => ((-(f a / p) : Circle) : ℂ))
      (Complex.continuousAt_arg (coe_mem_slitPlane (hg a))) h1
  refine ⟨⟨fun a => Complex.arg ((-(f a / p) : Circle) : ℂ) + Complex.arg (p : ℂ) + π,
    (hcont.add continuous_const).add continuous_const⟩, fun a => ?_⟩
  show Circle.exp (Complex.arg ((-(f a / p) : Circle) : ℂ) + Complex.arg (p : ℂ) + π) = f a
  rw [Circle.exp_add, Circle.exp_add, Circle.exp_arg, Circle.exp_arg]
  have hpi : Circle.exp π = -1 := by
    apply Circle.ext
    rw [Circle.coe_exp]
    simp [Complex.exp_pi_mul_I]
  rw [hpi]
  simp

/-- A continuous map to the circle that misses a point is trivial on fundamental groups. -/
theorem map_eq_one_of_forall_ne {A : Type*} [TopologicalSpace A] (f : C(A, Circle)) (p : Circle)
    (hp : ∀ a, f a ≠ p) (a₀ : A) (α : FundamentalGroup A a₀) :
    FundamentalGroup.map f a₀ α = 1 := by
  obtain ⟨F, hF⟩ := exists_lift_of_forall_ne f p hp
  exact map_eq_one_of_lift f F hF a₀ α

/-- A constant map to the circle is trivial on fundamental groups. -/
theorem map_eq_one_of_forall_eq {A : Type*} [TopologicalSpace A] (f : C(A, Circle)) (c : Circle)
    (hc : ∀ a, f a = c) (a₀ : A) (α : FundamentalGroup A a₀) :
    FundamentalGroup.map f a₀ α = 1 := by
  refine map_eq_one_of_lift f (ContinuousMap.const A (Complex.arg (c : ℂ))) (fun a => ?_) a₀ α
  rw [hc a]
  exact Circle.exp_arg c

/-- No point of the circle is isolated. -/
theorem not_isOpen_singleton (p : Circle) : ¬ IsOpen ({p} : Set Circle) := by
  intro h
  have hclopen : IsClopen ({p} : Set Circle) := ⟨isClosed_singleton, h⟩
  have huniv : ({p} : Set Circle) = Set.univ := hclopen.eq_univ (Set.singleton_nonempty p)
  have hmem : -p ∈ ({p} : Set Circle) := huniv ▸ Set.mem_univ _
  have h1 : -p = p := hmem
  have h2 : (-(p : ℂ)) = (p : ℂ) := by
    have := congrArg (fun w : Circle => (w : ℂ)) h1
    simpa using this
  have h3 : (2 : ℂ) * (p : ℂ) = 0 := by linear_combination -h2
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact two_ne_zero h4
  · exact Circle.coe_ne_zero p h4

/-- A subset of the circle that receives an injective continuous map from the circle is the
whole circle. -/
theorem eq_univ_of_continuous_injective {S : Set Circle} (ι : Circle → S) (hι : Continuous ι)
    (hinj : Function.Injective ι) : S = Set.univ := by
  have hsurj := Circle.surjective_of_continuous_of_injective
    (g := fun z => (ι z : Circle)) (continuous_subtype_val.comp hι)
    (fun z w h => hinj (Subtype.ext h))
  refine Set.eq_univ_of_forall fun w => ?_
  obtain ⟨z, rfl⟩ := hsurj w
  exact (ι z).2

end Circle
