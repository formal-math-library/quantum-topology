/-
Framings of closed curves given by twisted tubes.
-/
import Canon.TopManifold.FlatDisc
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Framings induced by twisted tubes of the core of a solid torus

In `S¹ × ℝ²` the product tube of the core and the tube turned once about it induce different
framings.  Inducing the same framing is symmetric and transitive.

## Main statements

* `TopManifold.InduceSameFramingIn.symm`, `TopManifold.InduceSameFramingIn.trans`.
* `TopManifold.not_induceSameFramingIn_twist`: one full twist changes it.
-/

open Set Filter
open scoped Topology unitInterval

noncomputable section

namespace TopManifold

variable {S Y : Type*} [TopologicalSpace S] [TopologicalSpace Y]

/-- Inducing the same framing is symmetric. -/
theorem InduceSameFramingIn.symm {B : Set Y} {φ ψ : S → EuclideanSpace ℝ (Fin 2) → Y}
    (h : InduceSameFramingIn B φ ψ) : InduceSameFramingIn B ψ φ := by
  have hK : range (fun s => ψ s 0) = range (fun s => φ s 0) :=
    congrArg range (funext fun s => (h.1 s).symm)
  refine ⟨fun s => (h.1 s).symm, fun U hU hsub => ?_⟩
  rw [hK] at hsub ⊢
  filter_upwards [h.2 U hU hsub] with v ⟨H, he, hm⟩
  exact ⟨H.comp ⟨fun p => (p.1, unitInterval.symm p.2), by fun_prop⟩,
    fun s => by simp [he s], fun p => hm _⟩

/-- Inducing the same framing is transitive. -/
theorem InduceSameFramingIn.trans {B : Set Y} {φ ψ χ : S → EuclideanSpace ℝ (Fin 2) → Y}
    (h : InduceSameFramingIn B φ ψ) (h' : InduceSameFramingIn B ψ χ) :
    InduceSameFramingIn B φ χ := by
  have hK : range (fun s => ψ s 0) = range (fun s => φ s 0) :=
    congrArg range (funext fun s => (h.1 s).symm)
  refine ⟨fun s => (h.1 s).trans (h'.1 s), fun U hU hsub => ?_⟩
  have h2 := h'.2 U hU (by rw [hK]; exact hsub)
  rw [hK] at h2
  filter_upwards [h.2 U hU hsub, h2] with v ⟨H, he, hm⟩ ⟨H', he', hm'⟩
  let sw : ∀ (K : C(S × I, Y)), C(I × S, Y) := fun K => K.comp ⟨Prod.swap, continuous_swap⟩
  let F : ContinuousMap.Homotopy
      (H.comp ⟨fun s => (s, (0 : I)), by fun_prop⟩) (H.comp ⟨fun s => (s, (1 : I)), by fun_prop⟩) :=
    { toContinuousMap := sw H
      map_zero_left := fun _ => rfl
      map_one_left := fun _ => rfl }
  let F' : ContinuousMap.Homotopy
      (H.comp ⟨fun s => (s, (1 : I)), by fun_prop⟩) (H'.comp ⟨fun s => (s, (1 : I)), by fun_prop⟩) :=
    { toContinuousMap := sw H'
      map_zero_left := fun s => ((he' s).1.trans (he s).2.symm)
      map_one_left := fun _ => rfl }
  refine ⟨(F.trans F').toContinuousMap.comp ⟨Prod.swap, continuous_swap⟩, fun s => ⟨?_, ?_⟩,
    fun p => ?_⟩
  · show (F.trans F') (0, s) = _
    rw [ContinuousMap.Homotopy.apply_zero]
    exact (he s).1
  · show (F.trans F') (1, s) = _
    rw [ContinuousMap.Homotopy.apply_one]
    exact (he' s).2
  · show (F.trans F') (p.2, p.1) ∈ _
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · exact hm _
    · exact hm' _

/-- The identification of the complex line with the plane of fibre coordinates. -/
def planeOfComplex : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr

/-- There is no nowhere zero homotopy on the circle from a constant `c` to `z ↦ z * c`. -/
theorem false_of_homotopy_const_mul {c : ℂ} (H : C(I × Circle, ℂ)) (hne : ∀ p, H p ≠ 0)
    (h0 : ∀ z, H (0, z) = c) (h1 : ∀ z, H (1, z) = (z : ℂ) * c) : False := by
  let G : C(I × Circle, Circle) :=
    ⟨fun p => ⟨H p / (‖H p‖ : ℂ), by simp [Submonoid.unitSphere, hne p]⟩, by
      refine Continuous.subtype_mk ?_ _
      exact H.continuous.div (Complex.continuous_ofReal.comp H.continuous.norm)
        fun p => by simp [hne p]⟩
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective (G (0, 1))
  have hc : c ≠ 0 := h0 1 ▸ hne _
  have hG0 : ∀ z, G (0, z) = Circle.exp θ := fun z => by
    refine (Circle.ext ?_).trans hθ.symm
    show H (0, z) / (‖H (0, z)‖ : ℂ) = H (0, 1) / (‖H (0, 1)‖ : ℂ)
    rw [h0, h0]
  have hG1 : ∀ z, G (1, z) = z * Circle.exp θ := fun z => by
    rw [← hG0 z]; refine Circle.ext ?_
    show H (1, z) / (‖H (1, z)‖ : ℂ) = z * (H (0, z) / (‖H (0, z)‖ : ℂ))
    rw [h0, h1, norm_mul, Circle.norm_coe, one_mul, mul_div_assoc]
  have cov := Circle.isCoveringMap_exp
  let L := cov.liftHomotopy G (.const Circle θ) hG0
  have hL : ∀ p, Circle.exp (L p) = G p :=
    congr_fun (cov.liftHomotopy_lifts G (.const Circle θ) hG0)
  let f : ℝ → ℝ := fun x => L (1, Circle.exp x) - x - θ
  have hexp : ∀ x, Circle.exp (f x) = 1 := fun x => by
    simp [f, Circle.exp_sub, hL, hG1, div_self']
  have hf : Continuous f := by fun_prop
  have hconst := cov.const_of_comp hf (fun x y => by rw [hexp, hexp]) (2 * Real.pi) 0
  simp only [f, Circle.exp_two_pi, Circle.exp_zero] at hconst
  linarith [Real.pi_pos]

/-- The tube turned once along the circle does not induce the framing of the product tube. -/
theorem not_induceSameFramingIn_twist :
    ¬ InduceSameFramingIn (univ : Set (Circle × EuclideanSpace ℝ (Fin 2))) (fun s v => (s, v))
      (fun s v => (s, planeOfComplex ((s : ℂ) * planeOfComplex.symm v))) := by
  intro h
  obtain ⟨v, H, he, hm⟩ := (h.2 univ isOpen_univ (subset_univ _)).exists
  refine false_of_homotopy_const_mul (c := planeOfComplex.symm v)
    ⟨fun p => planeOfComplex.symm (H (p.2, p.1)).2, by fun_prop⟩ (fun p hp => ?_)
    (fun z => ?_) (fun z => ?_)
  · refine (hm (p.2, p.1)).2 ⟨(H (p.2, p.1)).1, Prod.ext rfl ?_⟩
    exact ((map_eq_zero_iff _ planeOfComplex.symm.injective).1 hp).symm
  · show planeOfComplex.symm (H (z, 0)).2 = _
    rw [(he z).1]
  · show planeOfComplex.symm (H (z, 1)).2 = _
    rw [(he z).2, LinearIsometryEquiv.symm_apply_apply]

end TopManifold
