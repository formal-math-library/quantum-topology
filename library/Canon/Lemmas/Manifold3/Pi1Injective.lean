/-
Subsets whose fundamental groups inject into those of the ambient space.
-/
import Canon.Lemmas.Manifold3.DiscHomotopy
import Canon.Lemmas.Manifold3.Retract
import Canon.Lemmas.Surface.Circle
import Canon.Lemmas.Topology.DiscCone
import Canon.Manifold3.Incompressible
import Canon.Lemmas.Manifold3.LoopContractible
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# π₁-injective subsets and singular discs

A subset `S` of a space `M` is π₁-injective (`Manifold3.IsPi1Injective`) exactly when every loop
of `S` that bounds a singular disc in `M` bounds a singular disc in `S`: every continuous map of
the closed disc into `M` that carries the boundary circle into `S` can be replaced by a map into
`S` with the same values on the circle.

## Main statements

* `Manifold3.IsPi1Injective.exists_extension`,
  `Manifold3.isPi1Injective_of_forall_exists_extension`: the two halves of this equivalence.
* `Manifold3.IsPi1Injective.isLoopContractible`,
  `Manifold3.IsPi1Injective.isLoopContractible_connectedComponentIn`: a π₁-injective subset
  satisfies the loop condition of incompressibility, and so does each of its components.
* `Manifold3.isPi1Injective_of_retraction`, `Manifold3.isPi1Injective_univ_prod_singleton`: a
  retract of the ambient space is π₁-injective, for instance a slice of a product with the circle.
* `Manifold3.IsPi1Injective.image`, `Manifold3.isPi1Injective_image_iff`: invariance under
  homeomorphisms of the ambient space.
-/

open Set Topology unitInterval

namespace Manifold3

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {S : Set M}

/-- Every point of the unit circle of the closed disc lies on the upper or on the lower half of
the circle. -/
theorem DiscHomotopy.exists_upperArc_or_lowerArc (z : Metric.closedBall (0 : ℂ) 1)
    (hz : ‖(z : ℂ)‖ = 1) :
    (∃ t : I, DiscHomotopy.upperArc t = z) ∨ ∃ t : I, DiscHomotopy.lowerArc t = z := by
  have hexp : ∀ θ : ℝ, θ = Complex.arg (z : ℂ) → ((Circle.exp θ : Circle) : ℂ) = z := by
    rintro θ rfl
    rw [Circle.coe_exp]
    have h := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
    rwa [hz, Complex.ofReal_one, one_mul] at h
  have hpi := Real.pi_pos
  rcases le_total 0 (Complex.arg (z : ℂ)) with h0 | h0
  · refine Or.inl ⟨⟨Complex.arg (z : ℂ) / Real.pi, div_nonneg h0 hpi.le,
      (div_le_one hpi).2 (Complex.arg_le_pi _)⟩, Subtype.ext ?_⟩
    rw [DiscHomotopy.upperArc_apply]
    exact hexp _ (by change Real.pi * (Complex.arg (z : ℂ) / Real.pi) = _; field_simp)
  · refine Or.inr ⟨⟨-Complex.arg (z : ℂ) / Real.pi, div_nonneg (neg_nonneg.2 h0) hpi.le,
      (div_le_one hpi).2 (by linarith [Complex.neg_pi_lt_arg (z : ℂ)])⟩, Subtype.ext ?_⟩
    rw [DiscHomotopy.lowerArc_apply]
    exact hexp _ (by change -(Real.pi * (-Complex.arg (z : ℂ) / Real.pi)) = _; field_simp)

/-- If the fundamental groups of `S` inject into those of `M`, then every loop of `S` that bounds
a singular disc in `M` bounds a singular disc in `S`: a continuous map `d` of the closed disc into
`M` that carries the boundary circle into `S` can be replaced by a continuous map into `S` with
the same values on the circle. -/
theorem IsPi1Injective.exists_extension (h : IsPi1Injective S)
    (d : Metric.closedBall (0 : ℂ) 1 → M) (hd : Continuous d)
    (hb : ∀ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → d z ∈ S) :
    ∃ g : Metric.closedBall (0 : ℂ) 1 → M, Continuous g ∧ Set.range g ⊆ S ∧
      ∀ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → g z = d z := by
  have hb' : ∀ u : Circle, d (Circle.toClosedBall u) ∈ S := fun u =>
    hb _ (Circle.norm_coe u)
  -- the boundary circle as a based loop in `S`
  let x₀ : S := ⟨d (Circle.toClosedBall 1), hb' 1⟩
  let p : Path x₀ x₀ :=
    { toFun := fun t => ⟨d (Circle.toClosedBall (Circle.exp (2 * Real.pi * t))), hb' _⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact hd.comp (Circle.toClosedBall.continuous.comp (by fun_prop))
      source' := by simp [x₀]
      target' := by simp [x₀] }
  -- it is null-homotopic in the ambient space, through the disc
  have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) := Circle.contractibleSpace_closedBall
  let q : Path (Circle.toClosedBall 1) (Circle.toClosedBall 1) :=
    { toFun := fun t => Circle.toClosedBall (Circle.exp (2 * Real.pi * t))
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  have hq : q.Homotopic (Path.refl _) := SimplyConnectedSpace.paths_homotopic _ _
  have hM : (p.map continuous_subtype_val).Homotopic (Path.refl (x₀ : M)) :=
    hq.map ⟨d, hd⟩
  -- hence in `S`
  have hS' : p.Homotopic (Path.refl x₀) := by
    have e : FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S, M)) x₀
          (FundamentalGroup.fromPath ⟦p⟧) =
        FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S, M)) x₀
          (FundamentalGroup.fromPath ⟦Path.refl x₀⟧) := Quotient.sound hM
    exact Quotient.exact (h x₀ e)
  obtain ⟨G, hG⟩ := hS'.exists_closedBall_extension
  refine ⟨fun z => (G z : M), continuous_subtype_val.comp G.continuous, ?_, fun z hz => ?_⟩
  · rintro _ ⟨z, rfl⟩
    exact (G z).2
  · obtain ⟨t, ht⟩ := DiscHomotopy.exists_unitInterval_exp_eq (Circle.ofNormOne z hz)
    have hz' : z = ⟨(Circle.exp (2 * Real.pi * t) : ℂ),
        mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩ := by
      apply Subtype.ext
      rw [ht]
      rfl
    have h1 : G z = p t := by
      rw [hz']
      exact hG t
    change (G z : M) = d z
    rw [h1]
    change d (Circle.toClosedBall (Circle.exp (2 * Real.pi * t))) = d z
    rw [ht, Circle.toClosedBall_ofNormOne]

/-- A π₁-injective subset satisfies the loop condition: the boundary of a compressing disc is
trivial in the fundamental group of the ambient space, hence in that of the subset. -/
theorem IsPi1Injective.isLoopContractible (h : IsPi1Injective S) : IsLoopContractible S :=
  fun d hd hS => h.exists_extension d hd.continuous fun z hz => by
    have hz' : z ∈ d ⁻¹' S := by
      rw [hS]
      exact hz
    exact hz'

/-- Every component of a π₁-injective subset satisfies the loop condition: if an embedded disc
meets a component `C` of `S` exactly in its boundary circle, whatever it does with the other
components, this circle bounds a singular disc in `S`, which lies in `C` because it is
connected. -/
theorem IsPi1Injective.isLoopContractible_connectedComponentIn (h : IsPi1Injective S)
    (x : M) : IsLoopContractible (connectedComponentIn S x) := by
  intro d hd hC
  have hbC : ∀ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 →
      d z ∈ connectedComponentIn S x := fun z hz => by
    have hz' : z ∈ d ⁻¹' connectedComponentIn S x := by
      rw [hC]
      exact hz
    exact hz'
  obtain ⟨g, hg, hgS, hgd⟩ := h.exists_extension d hd.continuous fun z hz =>
    connectedComponentIn_subset S x (hbC z hz)
  refine ⟨g, hg, ?_, hgd⟩
  let z₀ : Metric.closedBall (0 : ℂ) 1 := ⟨1, by simp⟩
  have hz₀ : ‖(z₀ : ℂ)‖ = 1 := by
    change ‖(1 : ℂ)‖ = 1
    simp
  have hball : PreconnectedSpace (Metric.closedBall (0 : ℂ) 1) :=
    Subtype.preconnectedSpace (convex_closedBall (0 : ℂ) 1).isPreconnected
  have hx₀ : g z₀ ∈ connectedComponentIn S x := by
    rw [hgd z₀ hz₀]
    exact hbC z₀ hz₀
  rw [connectedComponentIn_eq hx₀]
  exact (isPreconnected_range hg).subset_connectedComponentIn ⟨z₀, rfl⟩ hgS

/-- A subset `S` is π₁-injective as soon as every loop of `S` that bounds a singular disc in `M`
bounds a singular disc in `S`: if every continuous map of the closed disc into `M` that carries
the boundary circle into `S` can be replaced by a continuous map into `S` with the same values
on the circle, then the fundamental groups of `S` inject into those of `M`. -/
theorem isPi1Injective_of_forall_exists_extension
    (h : ∀ d : Metric.closedBall (0 : ℂ) 1 → M, Continuous d →
      (∀ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → d z ∈ S) →
      ∃ g : Metric.closedBall (0 : ℂ) 1 → M, Continuous g ∧ Set.range g ⊆ S ∧
        ∀ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → g z = d z) :
    IsPi1Injective S := by
  intro x a b hab
  induction a using Quotient.inductionOn with
  | _ p =>
    induction b using Quotient.inductionOn with
    | _ q =>
      have hpq : (p.map continuous_subtype_val).Homotopic (q.map continuous_subtype_val) :=
        Quotient.exact hab
      obtain ⟨G, hGp, hGq⟩ := hpq.exists_closedBall_bigon
      have hb : ∀ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → G z ∈ S := fun z hz => by
        rcases DiscHomotopy.exists_upperArc_or_lowerArc z hz with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · rw [hGp t]
          exact (p t).2
        · rw [hGq t]
          exact (q t).2
      obtain ⟨g, hg, hgS, hgd⟩ := h G G.continuous hb
      have hnorm : ∀ u : Circle,
          ‖((Circle.toClosedBall u : Metric.closedBall (0 : ℂ) 1) : ℂ)‖ = 1 :=
        fun u => Circle.norm_coe u
      let g' : C(Metric.closedBall (0 : ℂ) 1, S) :=
        ⟨fun z => ⟨g z, hgS ⟨z, rfl⟩⟩, hg.subtype_mk _⟩
      refine Quotient.sound (Path.homotopic_of_closedBall_bigon p q g' (fun t => ?_) fun t => ?_)
      · apply Subtype.ext
        change g (DiscHomotopy.upperArc t) = (p t : M)
        rw [DiscHomotopy.upperArc_apply, hgd _ (hnorm _), ← DiscHomotopy.upperArc_apply, hGp t]
        rfl
      · apply Subtype.ext
        change g (DiscHomotopy.lowerArc t) = (q t : M)
        rw [DiscHomotopy.lowerArc_apply, hgd _ (hnorm _), ← DiscHomotopy.lowerArc_apply, hGq t]
        rfl

/-- A retract of the ambient space is π₁-injective. -/
theorem isPi1Injective_of_retraction (r : M → M) (hr : Continuous r) (hrS : ∀ x, r x ∈ S)
    (hfix : ∀ x ∈ S, r x = x) : IsPi1Injective S := fun x =>
  FundamentalGroup.map_injective_of_leftInverse
    (⟨Subtype.val, continuous_subtype_val⟩ : C(S, M))
    ⟨fun y => ⟨r y, hrS y⟩, hr.subtype_mk _⟩ (fun s => Subtype.ext (hfix _ s.2)) x

/-- The slice `X × {u}` of `X × S¹` is π₁-injective: it is a retract of the product. -/
theorem isPi1Injective_univ_prod_singleton (X : Type*) [TopologicalSpace X] (u : Circle) :
    IsPi1Injective ((univ : Set X) ×ˢ ({u} : Set Circle)) :=
  isPi1Injective_of_retraction (fun p => (p.1, u)) (by fun_prop) (fun _ => ⟨mem_univ _, rfl⟩)
    fun p hp => Prod.ext rfl (hp.2 : p.2 = u).symm

/-- The image of a π₁-injective subset under a homeomorphism of the ambient space is
π₁-injective. -/
theorem IsPi1Injective.image (e : M ≃ₜ N) (h : IsPi1Injective S) : IsPi1Injective (e '' S) :=
  fun x => FundamentalGroup.map_subtypeVal_injective_image e S x (h _)

/-- Injectivity on fundamental groups is invariant under homeomorphisms of the ambient space. -/
theorem isPi1Injective_image_iff (e : M ≃ₜ N) : IsPi1Injective (e '' S) ↔ IsPi1Injective S := by
  refine ⟨fun h => ?_, IsPi1Injective.image e⟩
  have h' := h.image e.symm
  rwa [← image_comp, e.symm_comp_self, image_id] at h'

end Manifold3
