/-
The boundaries of some model surfaces.
-/
import Canon.Lemmas.TopManifold.Corner
import Canon.Lemmas.Topology.FinitePieces

/-!
# Boundaries of model surfaces

Values of the intrinsic boundary `TopManifold.boundary 2` on the annulus `S¹ × [0, 1]`, the torus,
the closed disc and the closed half-plane, in the form needed to count boundary components.

## Main statements

* `TopManifold.preimageValHomeomorph`: the subspace of `S` cut out by `B` is `S ∩ B`.
* `TopManifold.boundary_torus`: the torus has empty boundary (the annulus is
  `TopManifold.boundary_circle_prod_unitInterval` of `Canon.Lemmas.TopManifold.Corner`).
* `TopManifold.card_connectedComponents_boundary_annulus`: the boundary of the annulus has two
  connected components.
* `TopManifold.isConnected_boundary_complexClosedBall`,
  `TopManifold.isConnected_boundary_halfPlane`: the boundaries of the closed disc and of the
  closed half-plane are connected.
-/

open Set
open scoped Manifold

namespace TopManifold

/-! ### The part of a subspace cut out by a set -/

/-- The subspace of `S` cut out by a subset `B` of the ambient space is the subspace `S ∩ B`. -/
def preimageValHomeomorph {X : Type*} [TopologicalSpace X] (S B : Set X) :
    ↥(Subtype.val ⁻¹' B : Set S) ≃ₜ ↥(S ∩ B) where
  toFun x := ⟨x.1.1, x.1.2, x.2⟩
  invFun y := ⟨⟨y.1, y.2.1⟩, y.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

/-! ### Model surfaces -/

/-- The torus `S¹ × S¹` has empty boundary. -/
theorem boundary_torus : boundary 2 (Circle × Circle) = ∅ :=
  boundary_eq_empty_of_forall_exists_chart fun p =>
    exists_chart_prod (k := 1) (m := 1) (exists_chart_circle p.1) (exists_chart_circle p.2)

/-- The boundary of the annulus `S¹ × [0, 1]` has two connected components. -/
theorem card_connectedComponents_boundary_annulus :
    Nat.card (ConnectedComponents ↥(boundary 2 (Circle × unitInterval))) = 2 := by
  have hC : ∀ b : Bool, IsConnected {p : Circle × unitInterval | p.2 = if b then 1 else 0} := by
    intro b
    have h : {p : Circle × unitInterval | p.2 = if b then 1 else 0} =
        range fun u : Circle => (u, (if b then 1 else 0 : unitInterval)) := by
      ext ⟨u, t⟩
      constructor
      · intro ht
        have ht' : t = if b then 1 else 0 := ht
        exact ⟨u, by rw [ht']⟩
      · rintro ⟨v, hv⟩
        exact (congrArg Prod.snd hv).symm
    rw [h]
    exact isConnected_range (by fun_prop)
  have hcl : ∀ b : Bool, IsClosed {p : Circle × unitInterval | p.2 = if b then 1 else 0} :=
    fun b => isClosed_eq continuous_snd continuous_const
  have hd : Pairwise (Function.onFun Disjoint
      fun b : Bool => {p : Circle × unitInterval | p.2 = if b then 1 else 0}) := by
    intro a b hab
    refine disjoint_left.2 fun p hpa hpb => ?_
    have hpa' : p.2 = if a then 1 else 0 := hpa
    have hpb' : p.2 = if b then 1 else 0 := hpb
    rw [hpa'] at hpb'
    cases a <;> cases b
    · exact hab rfl
    · simp at hpb'
    · simp at hpb'
    · exact hab rfl
  have hU : boundary 2 (Circle × unitInterval) =
      ⋃ b : Bool, {p : Circle × unitInterval | p.2 = if b then 1 else 0} := by
    rw [boundary_circle_prod_unitInterval]
    ext p
    simp only [mem_ofPred_eq, mem_iUnion, Bool.exists_bool]
    simp
  rw [hU, FinitePieces.card_connectedComponents hC hcl hd]
  simp

/-- The boundary of the closed unit disc is connected: it is the unit circle. -/
theorem isConnected_boundary_complexClosedBall :
    IsConnected (boundary 2 (Metric.closedBall (0 : ℂ) 1)) := by
  rw [boundary_complexClosedBall]
  have h : {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} =
      range fun u : Circle => (⟨(u : ℂ), mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩ :
        Metric.closedBall (0 : ℂ) 1) := by
    ext z
    constructor
    · intro hz
      have hz' : ‖(z : ℂ)‖ = 1 := hz
      exact ⟨⟨(z : ℂ), mem_sphere_zero_iff_norm.2 hz'⟩, Subtype.ext rfl⟩
    · rintro ⟨u, rfl⟩
      exact Circle.norm_coe u
  rw [h]
  exact isConnected_range (Continuous.subtype_mk (by fun_prop) _)

/-- The boundary of the closed half-plane is connected: it is the bounding line. -/
theorem isConnected_boundary_halfPlane : IsConnected (boundary 2 (EuclideanHalfSpace 2)) := by
  rw [boundary_halfSpace]
  have h : {x : EuclideanHalfSpace 2 | x.1 0 = 0} =
      range fun t : ℝ => (⟨!₂[0, t], by simp⟩ : EuclideanHalfSpace 2) := by
    ext x
    constructor
    · intro hx
      have hx' : x.1 0 = 0 := hx
      refine ⟨x.1 1, Subtype.ext ?_⟩
      ext i
      fin_cases i
      · simpa using hx'.symm
      · simp
    · rintro ⟨t, rfl⟩
      simp
  rw [h]
  refine isConnected_range (Continuous.subtype_mk ?_ _)
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
  fin_cases j <;> simp <;> fun_prop

end TopManifold
