/-
Coordinates of a manifold near the sutures of a balanced diagram.
-/
import Canon.Lemmas.Manifold.HalfSpaceBoundaryCollar
import Canon.Lemmas.Manifold.OutwardHalfSpace
import Canon.Lemmas.Sutured.BoundaryCoordinate
import Canon.Lemmas.Sutured.Diffeomorphism.SurfaceMap

/-!
# Coordinates near the sutures

A collar of the manifold and the collar of an annulus give coordinates `(r, θ, t)` near a suture:
depth, angle along the suture and the coordinate across the annulus.  The height of a balanced
diagram increases along `t` at the suture, and a boundary vector tangent to the level zero there is
a multiple of the velocity along the suture.

## Main results

* `Sutured.SuturedManifold.collarPoint`: the coordinates, for a collar of the manifold.
* `Sutured.BalancedDiagram.height_velocity_pos`: the height increases across a suture.
* `Sutured.BalancedDiagram.apply_velocity_ne_zero`: a tangent vector to the level in the boundary
  on which a functional does not vanish shows that it does not vanish along the suture.
-/

noncomputable section

open Set Filter Module Function
open scoped Manifold ContDiff Topology

namespace Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

attribute [local instance] boundaryCharts isManifold_boundaryCharts

namespace SuturedManifold

variable [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M} (γ : SuturedManifold o)
  (c : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M → M)

/-- The point with depth, angle and coordinate across the annulus `i`. -/
def collarPoint (i : Fin γ.numAnnuli) (x : ℝ × ℝ × ℝ) : M :=
  c (Manifold.halfLineMk x.1, γ.collarToBoundary i (Circle.exp x.2.1, x.2.2))

theorem collarPoint_periodic (i : Fin γ.numAnnuli) (r θ t : ℝ) :
    γ.collarPoint c i (r, θ + 2 * Real.pi, t) = γ.collarPoint c i (r, θ, t) := by
  simp [collarPoint]

variable {c}

theorem collarPoint_zero (hc0 : ∀ y, c (Manifold.halfLineMk 0, y) = y) (i : Fin γ.numAnnuli)
    (θ t : ℝ) : γ.collarPoint c i (0, θ, t) = γ.collar i (Circle.exp θ, t) :=
  hc0 _

theorem contMDiffOn_collarPoint
    (hc : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞ c) (i : Fin γ.numAnnuli) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 3) ∞ (γ.collarPoint c i) {x | 0 ≤ x.1} := by
  refine hc.comp_contMDiffOn (ContMDiffOn.prodMk ?_ ?_)
  · refine Manifold.contMDiffOn_iff_halfLineCoord_comp.2 ?_
    exact contDiff_fst.contMDiff.contMDiffOn.congr fun x hx =>
      Manifold.halfLineCoord_mk_of_nonneg hx
  · refine ((γ.contMDiff_collarToBoundary i).comp ?_).contMDiffOn
    exact (contMDiff_circleExp.comp (contDiff_fst.comp contDiff_snd).contMDiff).prodMk
      (contDiff_snd.comp contDiff_snd).contMDiff

omit [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] in
/-- The first chart coordinate of a velocity in the boundary vanishes. -/
theorem velocity_apply_zero {c : ℝ → M} {s : ℝ}
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) c s) (hb : c s ∈ (𝓡∂ 3).boundary M) :
    (show E3 from mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) c s (1 : ℝ)) 0 = 0 :=
  Manifold.mfderiv_apply_zero_eq_zero hc BoundarylessManifold.isInteriorPoint hb _

omit [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] in
/-- A vector that points neither out of the manifold nor into it has first coordinate zero. -/
theorem apply_zero_of_not_isOutwardPointing {q : M} (hq : q ∈ (𝓡∂ 3).boundary M)
    {v : TangentSpace (𝓡∂ 3) q} (h₁ : ¬ Manifold.IsOutwardPointing (𝓡∂ 3) q v)
    (h₂ : ¬ Manifold.IsOutwardPointing (𝓡∂ 3) q (-v)) : (show E3 from v) 0 = 0 := by
  set w : E3 := v
  have e₁ := Manifold.isOutwardPointing_iff_apply_zero_neg (m := 3) q w
  have e₂ := Manifold.isOutwardPointing_iff_apply_zero_neg (m := 3) q (-w)
  have h1 : 0 ≤ w 0 := not_lt.1 fun h => h₁ (e₁.2 ⟨hq, h⟩)
  have h2 : 0 ≤ (-w) 0 := not_lt.1 fun h => h₂ (e₂.2 ⟨hq, h⟩)
  have h3 : (-w) 0 = -(w 0) := rfl
  show w 0 = 0
  linarith

end SuturedManifold

namespace BalancedDiagram

variable [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} (D : BalancedDiagram γ)

/-- The height increases along the velocity across a suture. -/
theorem height_velocity_pos (i : Fin γ.numAnnuli) (z : Circle) :
    0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height (γ.collar i (z, 0))
      (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => γ.collar i (z, s)) 0 (1 : ℝ))) := by
  obtain ⟨-, hsm, -, -, -, -, ⟨-, -, -, hs⟩, hinc, hbd⟩ := D.isGradientLike
  have hmem : γ.collar i (z, (0 : ℝ)) ∈ (𝓡∂ 3).boundary M :=
    γ.collar_subset i (mem_range_self _)
  obtain ⟨a, ha, hav⟩ := (hbd _).2.2 i z 0 (by norm_num) rfl
  have hedge : γ.collar i (z, (0 : ℝ)) ∉
      {p | ∃ j w, p = γ.collar j (w, -1) ∨ p = γ.collar j (w, 1)} := by
    rintro ⟨j, w, he⟩
    obtain ⟨r, hr, her⟩ : ∃ r, (r = (-1 : ℝ) ∨ r = 1) ∧
        γ.collar i (z, (0 : ℝ)) = γ.collar j (w, r) :=
      he.elim (fun h => ⟨_, .inl rfl, h⟩) (fun h => ⟨_, .inr rfl, h⟩)
    obtain rfl : i = j := by
      by_contra hij
      exact disjoint_left.1 (γ.collar_disjoint hij) ⟨_, rfl⟩ ⟨_, her.symm⟩
    obtain ⟨-, h0⟩ := Prod.mk.inj ((γ.collar_isEmbedding i).injective her)
    rcases hr with rfl | rfl <;> norm_num at h0
  have hpos := hinc _ hedge (D.field_ne_zero_of_mem_boundary hmem)
  have hval : (show E3 from D.field (γ.collar i (z, (0 : ℝ)))) =
      a • (show E3 from mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => γ.collar i (z, s)) 0 (1 : ℝ)) := hav
  refine pos_of_mul_pos_right (a := a) (lt_of_lt_of_eq hpos ?_) ha.le
  refine (congrArg (show E3 →L[ℝ] ℝ from
    mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height (γ.collar i (z, (0 : ℝ)))) hval).trans ?_
  exact (show E3 →L[ℝ] ℝ from
    mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height (γ.collar i (z, (0 : ℝ)))).map_smul a _

/-- The height is constant along a suture. -/
theorem height_suture_velocity (i : Fin γ.numAnnuli) (z : Circle) :
    (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height (γ.collar i (z, 0))
      (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => γ.collar i (z * Circle.exp s, 0)) 0 (1 : ℝ))) = 0 := by
  obtain ⟨-, hsm, -, -, -, -, ⟨-, -, -, hs⟩, -, -⟩ := D.isGradientLike
  set c := fun s : ℝ => γ.collar i (z * Circle.exp s, 0)
  have hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 3) ∞ c :=
    (γ.collar i).contMDiff.comp ((contMDiff_const.mul contMDiff_circleExp).prodMk contMDiff_const)
  have h := mfderiv_comp_apply (0 : ℝ) ((hsm (c 0)).mdifferentiableAt (by simp))
    ((hc 0).mdifferentiableAt (by simp)) (1 : ℝ)
  rw [show D.height ∘ c = fun _ => (0 : ℝ) from funext fun s => hs i _, mfderiv_const] at h
  have e : c 0 = γ.collar i (z, (0 : ℝ)) := by simp [c]
  rw [e] at h
  exact h.symm

/-- A functional that does not vanish on a vector of the boundary tangent to the level zero does
not vanish along the suture. -/
theorem apply_velocity_ne_zero (i : Fin γ.numAnnuli) (z : Circle) (L : E3 →L[ℝ] ℝ) {v : E3}
    (hv : v 0 = 0)
    (hh : (show E3 →L[ℝ] ℝ from
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height (γ.collar i (z, (0 : ℝ)))) v = 0)
    (hL : L v ≠ 0) :
    L (show E3 from
      mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => γ.collar i (z * Circle.exp s, 0)) 0 (1 : ℝ)) ≠ 0 := by
  set a : E3 := show E3 from
    mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => γ.collar i (z * Circle.exp s, 0)) 0 (1 : ℝ)
  set b : E3 := show E3 from
    mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => γ.collar i (z, s)) 0 (1 : ℝ)
  set P : E3 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 3)
  have hbd : γ.collar i (z, (0 : ℝ)) ∈ (𝓡∂ 3).boundary M := γ.collar_subset i (mem_range_self _)
  have ha0 : a 0 = 0 := SuturedManifold.velocity_apply_zero
    ((((γ.collar i).contMDiff.comp
      ((contMDiff_const.mul contMDiff_circleExp).prodMk contMDiff_const)) 0).mdifferentiableAt
        (by simp)) (γ.collar_subset i (mem_range_self _))
  have hb0 : b 0 = 0 := SuturedManifold.velocity_apply_zero
    ((((γ.collar i).contMDiff.comp (contMDiff_const.prodMk contMDiff_id)) 0).mdifferentiableAt
      (by simp)) hbd
  have hli : LinearIndependent ℝ ![a, b] := linearIndependent_suture_velocities (γ := γ) i z
  -- the boundary plane is spanned by the two velocities
  have hspan : Submodule.span ℝ (range ![a, b]) = LinearMap.ker P.toLinearMap := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨k, rfl⟩
      fin_cases k
      exacts [ha0, hb0]
    · rw [finrank_span_eq_card hli, Fintype.card_fin]
      have hr : LinearMap.range P.toLinearMap = ⊤ := LinearMap.range_eq_top.2 fun x =>
        ⟨EuclideanSpace.single 0 x, by simp [P]⟩
      have h := P.toLinearMap.finrank_range_add_finrank_ker
      rw [hr, finrank_top, Module.finrank_self, finrank_euclideanSpace_fin] at h
      omega
  have hv' : v ∈ Submodule.span ℝ (range ![a, b]) := hspan ▸ (hv : P v = 0)
  obtain ⟨k, hk⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.1 hv'
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hk
  have hk1 : k 1 = 0 := by
    rw [← hk, map_add, map_smul, map_smul] at hh
    have ha : (show E3 →L[ℝ] ℝ from
        mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height (γ.collar i (z, (0 : ℝ)))) a = 0 :=
      D.height_suture_velocity i z
    rw [ha, smul_zero, zero_add] at hh
    exact (mul_eq_zero.1 hh).resolve_right (D.height_velocity_pos i z).ne'
  intro h
  refine hL ?_
  rw [← hk, hk1, map_add, map_smul, map_smul, h]
  simp

end BalancedDiagram

end Sutured
