/-
Solid tori of smooth tubes, slope curves, and Dehn filling along them.
-/
import Canon.Manifold3.DehnSurgery
import Canon.Knot.Peripheral
import Canon.Lemmas.Knot.TubeNeighbourhood
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.Manifold3.DehnSurgery
import Canon.Lemmas.Manifold3.DehnFilling
import Canon.Lemmas.Manifold3.SolidTorusSurgery

/-!
# Dehn filling along the solid torus of a tube

A smooth tube `T` of a knot in a 3-manifold `M` gives a map `Manifold3.tubeSolidTorus T` of the
solid torus `S¹ × D²` into `M`, a tube of the image of the knot in the sense of `Knot.IsTube`.
This file compares the Dehn filling of the complement of its open part along the curve
`u ↦ (u ^ q, u ^ p)` with the Dehn surgery along `T` of coefficient `p / q`.

## Main results

* `Manifold3.isTube_tubeSolidTorus`: the solid torus of a smooth tube is a tube.
* `Manifold3.exists_isDehnFilling_tubeSolidTorus_iff`: filling the complement of the open solid
  torus of `T` along `u ↦ (u ^ q, u ^ p)` is Dehn surgery along `T` with coefficients `p`, `q`.
-/

open scoped Manifold
open Set Metric

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {L : Knot.Link (𝓡 3) M 1}

/-- The solid torus of a tube of a knot, as a map of `S¹ × D²`: the point `(v, w)` goes to
`T 0 (arg v, w)`. -/
noncomputable def tubeSolidTorus (T : Knot.Tube L) (x : Circle × closedBall (0 : ℂ) 1) : M :=
  T.solidTorusMap 0 (x.2, x.1)

/-- The solid torus of a tube at `(e^{iθ}, w)` is `T 0 (θ, w)`. -/
theorem tubeSolidTorus_exp (T : Knot.Tube L) (θ : ℝ) (w : closedBall (0 : ℂ) 1) :
    tubeSolidTorus T (Circle.exp θ, w) = T 0 (θ, (w : ℂ)) :=
  T.solidTorusMap_exp 0 w θ

/-- The solid torus of a smooth tube of a knot is a tube of the image of the knot. -/
theorem isTube_tubeSolidTorus [T2Space M] (T : Knot.Tube L) :
    Knot.IsTube L.carrier (tubeSolidTorus T) := by
  refine Knot.IsTube.of_isEmbedding ?_ ?_
  · exact (T.isClosedEmbedding_solidTorusMap 0).isEmbedding.comp
      (Homeomorph.prodComm Circle (closedBall (0 : ℂ) 1)).isEmbedding
  · ext y
    constructor
    · rintro ⟨⟨v, w⟩, hw, rfl⟩
      have hw' : (w : ℂ) = 0 := hw
      refine mem_iUnion.2 ⟨0, Complex.arg (v : ℂ), ?_⟩
      rw [← T.core]
      simp [tubeSolidTorus, Knot.Tube.solidTorusMap, hw']
    · intro hy
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hy
      obtain rfl : i = 0 := Subsingleton.elim i 0
      refine ⟨(Circle.exp t, ⟨0, mem_closedBall_zero_iff.2 (by simp)⟩), rfl, ?_⟩
      rw [tubeSolidTorus_exp, ← T.core]

/-- The image of the open solid torus is the open tubular neighbourhood. -/
theorem tubeSolidTorus_image_lt (T : Knot.Tube L) :
    tubeSolidTorus T '' {x | ‖(x.2 : ℂ)‖ < 1} = T.openTube := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact T.apply_mem_openTube_iff.2 hx
  · intro hy
    obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hy
    have hw' : ‖w‖ < 1 := by simpa using hw
    obtain rfl : i = 0 := Subsingleton.elim i 0
    exact ⟨(Circle.exp t, ⟨w, mem_closedBall_zero_iff.2 hw'.le⟩), hw',
      tubeSolidTorus_exp T t _⟩

/-- The image of the boundary torus is the boundary torus of the tube. -/
theorem tubeSolidTorus_image_eq (T : Knot.Tube L) :
    tubeSolidTorus T '' {x | ‖(x.2 : ℂ)‖ = 1} = T.boundaryTorus 0 := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact T.apply_mem_boundaryTorus_iff.2 ⟨rfl, hx⟩
  · rintro ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
    have hw' : ‖w‖ = 1 := by simpa using hw
    exact ⟨(Circle.exp t, ⟨w, mem_closedBall_zero_iff.2 hw'.le⟩), hw',
      tubeSolidTorus_exp T t _⟩

/-- The curve `u ↦ (u ^ q, u ^ p)` on the solid torus of a tube is the surgery curve of the
tube with coefficients `p`, `q`. -/
theorem tubeSolidTorus_zpow_zpow (T : Knot.Tube L) (p q : ℤ) (u : Circle)
    (h : ((u ^ p : Circle) : ℂ) ∈ closedBall (0 : ℂ) 1) :
    tubeSolidTorus T (u ^ q, ⟨((u ^ p : Circle) : ℂ), h⟩) = tubeCurve T 0 p q u := by
  obtain ⟨θ, rfl⟩ : ∃ θ : ℝ, Circle.exp θ = u := ⟨_, Circle.exp_arg u⟩
  rw [tubeCurve_exp]
  have h' : ((Circle.exp θ ^ q, ⟨((Circle.exp θ ^ p : Circle) : ℂ), h⟩) :
      Circle × closedBall (0 : ℂ) 1) =
      (Circle.exp (q * θ), ⟨Complex.exp ((p * θ : ℝ) * Complex.I),
        by rw [← Circle.coe_exp]; exact mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩) := by
    refine Prod.ext ?_ (Subtype.ext ?_)
    · simp
    · simp only [Circle.coe_zpow, Circle.coe_exp]
      rw [← Complex.exp_int_mul]
      congr 1
      push_cast
      ring
  rw [h', tubeSolidTorus_exp]

/-- **Filling along the solid torus of a smooth tube is Dehn surgery along the tube.**  A space
`W` is a Dehn filling of the complement of the open solid torus of the tube `T`, along its
boundary torus and the curve `u ↦ (u ^ q, u ^ p)`, exactly if it is obtained by Dehn surgery
along `T` with coefficients `p`, `q`. -/
theorem exists_isDehnFilling_tubeSolidTorus_iff (T : Knot.Tube L) (p q : ℤ) (W : Type*)
    [TopologicalSpace W] :
    (∃ c : Circle → ↥(tubeSolidTorus T '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ,
      (∀ u, (c u : M) = tubeSolidTorus T (u ^ q, ⟨((u ^ p : Circle) : ℂ),
        mem_closedBall_zero_iff.mpr (Circle.norm_coe (u ^ p)).le⟩)) ∧
      IsDehnFilling ↥(tubeSolidTorus T '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ
        (fun _ : Fin 1 => Subtype.val ⁻¹' (tubeSolidTorus T '' {x | ‖(x.2 : ℂ)‖ = 1}))
        (fun _ => c) W) ↔
      IsDehnSurgery T (fun _ => p) (fun _ => q) W := by
  have hE : (tubeSolidTorus T '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ = T.exterior := by
    rw [tubeSolidTorus_image_lt]
    rfl
  have hX : (fun _ : Fin 1 => Subtype.val ⁻¹' (tubeSolidTorus T '' {x | ‖(x.2 : ℂ)‖ = 1}) :
      Fin 1 → Set ↥(tubeSolidTorus T '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ) =
      fun i => Subtype.val ⁻¹' T.boundaryTorus i := by
    funext i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [tubeSolidTorus_image_eq]
  constructor
  · rintro ⟨c, hc, hfill⟩
    refine ⟨fun i u => ⟨tubeCurve T i p q u, tubeCurve_mem_exterior T i p q u⟩,
      fun i u => rfl, ?_⟩
    rw [hX] at hfill
    refine (isDehnFilling_subtype_congr hE _ _ _ (fun i u => ?_) W).1 hfill
    obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [hc, tubeSolidTorus_zpow_zpow]
  · rintro ⟨c, hc, hfill⟩
    have hmem : ∀ u : Circle, tubeSolidTorus T (u ^ q, ⟨((u ^ p : Circle) : ℂ),
        mem_closedBall_zero_iff.mpr (Circle.norm_coe (u ^ p)).le⟩) ∈
        (tubeSolidTorus T '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ := by
      intro u
      rw [hE, tubeSolidTorus_zpow_zpow]
      exact tubeCurve_mem_exterior T 0 p q u
    refine ⟨fun u => ⟨_, hmem u⟩, fun u => rfl, ?_⟩
    rw [hX]
    refine (isDehnFilling_subtype_congr hE _ _ _ (fun i u => ?_) W).2 hfill
    obtain rfl : i = 0 := Subsingleton.elim i 0
    exact (tubeSolidTorus_zpow_zpow T p q u _).trans (hc 0 u).symm

end Manifold3
