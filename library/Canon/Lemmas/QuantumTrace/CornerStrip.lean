/-
A corner of a smooth ideal triangle is a bigon.
-/
import Canon.Skein.Bigon
import Canon.Lemmas.QuantumTrace.CornerArcClass
import Canon.Lemmas.QuantumTrace.SideChart
import Canon.Lemmas.Skein.BigonCharts
import Canon.Lemmas.Skein.MullerEmbedding

/-!
# The bigon in a corner of a smooth triangle

Let a smooth ideal triangulation of an oriented surface have one face, whose three sides are
three different edges, so that the surface is a triangle.  The strip `[0, 1] × ℝ`, the bigon,
embeds in the triangle as a neighbourhood of a vertex: its left edge goes into a side of the
triangle and its right edge into the side before it.  The embedding is smooth and preserves the
orientations, it sends boundary points to boundary points, and the two edges of the bigon go to
two different components of the boundary: it is an embedding of surfaces with boundary, so it
carries the stated tangles of the bigon to stated tangles of the triangle and induces a map of
stated skein modules.

In the plane coordinates of the face the embedding is
`(s, y) ↦ ((1 - s) ρ(y), s ρ(y))` with `ρ(y) = 1/2 - arctan y / 8`:
the segment `[0, 1] × {y}` goes to the segment which cuts the vertex `0` off at the distance
`ρ(y)`, from the side `0` to the side `2`.

## Main statements

* `Skein.preservesAt_of_faceMap_plane`: a map of the half-plane to a smooth triangle which is a
  differentiable map with positive Jacobian in the plane coordinates of the face preserves the
  orientation.
* `Skein.exists_isMarkedEmbedding_bigon_side`: the embedding of the bigon at a side.
-/

open scoped Manifold ContDiff
open Set Module

noncomputable section

namespace Skein

variable {F E : Type*} {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- A product `A (u₀) * B (u₁)` of a function of the first coordinate and a function of the
second coordinate of the plane is differentiable where the two functions are. -/
theorem hasFDerivAt_mul_coord {A B : ℝ → ℝ} {A' B' : ℝ} (v : EuclideanSpace ℝ (Fin 2))
    (hA : HasDerivAt A A' (v 0)) (hB : HasDerivAt B B' (v 1)) :
    HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) => A (u 0) * B (u 1))
      (A (v 0) • (B' • (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) +
        B (v 1) • (A' • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))) v :=
  HasFDerivAt.mul
    (hA.comp_hasFDerivAt v (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt)
    (hB.comp_hasFDerivAt v (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt)

/-- **Positive Jacobian in the plane coordinates of a face.**  Let `ψ` be a map from the
half-plane to a surface with a smooth ideal triangulation which, in the plane coordinates of a
face, is the restriction of a map `Q` of the plane whose two coordinates are differentiable at
the point `x`, with differentials `L₀` and `L₁`.  If the Jacobian determinant of `Q` at `x` is
positive, then `ψ` preserves the orientation at `x`. -/
theorem preservesAt_of_faceMap_plane {o : Manifold.Orientation (𝓡∂ 2) S}
    {lam : Surface.IdealTriangulation S F E} (h : lam.IsSmooth (𝓡∂ 2) o) (f : F)
    {Q : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hmem : ∀ y : EuclideanHalfSpace 2, Surface.planeToTriangle (Q y.1) ∈ Surface.idealTriangle)
    {ψ : EuclideanHalfSpace 2 → S}
    (hψ : ∀ y, ψ y = lam.faceMap f ⟨Surface.planeToTriangle (Q y.1), hmem y⟩)
    (x : EuclideanHalfSpace 2) {L₀ L₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ}
    (h₀ : HasFDerivAt (fun v => Q v 0) L₀ x.1) (h₁ : HasFDerivAt (fun v => Q v 1) L₁ x.1)
    (hdet : 0 < L₀ (EuclideanSpace.single 0 1) * L₁ (EuclideanSpace.single 1 1) -
      L₀ (EuclideanSpace.single 1 1) * L₁ (EuclideanSpace.single 0 1)) :
    halfPlaneOrientation.PreservesAt o ψ x := by
  obtain ⟨hfin, hg⟩ := h
  obtain ⟨g, hgf, hgsm, hgb⟩ := hg f
  have hψg : ψ = fun y => g (Q y.1) := funext fun y => (hψ y).trans (hgf _ (hmem y)).symm
  subst hψg
  set D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi ![L₀, L₁]) with hD
  have hQ : HasFDerivAt Q D x.1 := by
    rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
    intro i
    fin_cases i
    · exact h₀.hasFDerivWithinAt
    · exact h₁.hasFDerivWithinAt
  obtain ⟨b', hb', hbo⟩ := hgb (Q x.1) (hmem x)
  have hgd := ((hgsm _ (hmem x)).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
  have hq : HasMFDerivAt (𝓡∂ 2) (𝓡 2) (Q ∘ Surface.HalfPlanes.incl 2) x
      (D.comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))) :=
    HasMFDerivAt.comp x hQ.hasMFDerivAt (Surface.HalfPlanes.hasMFDerivAt_incl 2 x)
  have hψd : HasMFDerivAt (𝓡∂ 2) (𝓡∂ 2) (fun y : EuclideanHalfSpace 2 => g (Q y.1)) x
      ((mfderivWithin (𝓡 2) (𝓡∂ 2) g (Surface.planeToTriangle ⁻¹' Surface.idealTriangle)
        (Q x.1)).comp (D.comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))))) := by
    rw [← hasMFDerivWithinAt_univ]
    exact HasMFDerivWithinAt.comp x hgd hq.hasMFDerivWithinAt (fun y _ => hmem y)
  have e0 : ∀ i : Fin 2, D (EuclideanSpace.single i 1) =
      L₀ (EuclideanSpace.single i 1) • EuclideanSpace.single 0 (1 : ℝ) +
        L₁ (EuclideanSpace.single i 1) • EuclideanSpace.single 1 (1 : ℝ) := by
    intro i
    ext j
    fin_cases j <;> simp [hD]
  have hbas : ∀ i, (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis i =
      EuclideanSpace.single i (1 : ℝ) := fun i => by
    rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  refine Manifold.Orientation.preservesAt_of_basis_det_pos
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) hfin
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis b' ?_ hbo.symm ?_
  · exact (Basis.orientation_reindex _ _).symm
  · rw [hψd.mfderiv]
    have hfun : (fun i => ((mfderivWithin (𝓡 2) (𝓡∂ 2) g
        (Surface.planeToTriangle ⁻¹' Surface.idealTriangle) (Q x.1)).comp
          (D.comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))))
            ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis i)) =
        fun i => L₀ (EuclideanSpace.single i 1) • b' 0 + L₁ (EuclideanSpace.single i 1) • b' 1 := by
      funext i
      change mfderivWithin (𝓡 2) (𝓡∂ 2) g (Surface.planeToTriangle ⁻¹' Surface.idealTriangle)
        (Q x.1) (D ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis i)) = _
      rw [hbas, e0, hb' 0, hb' 1]
      exact (map_add _ _ _).trans (congrArg₂ (· + ·) (map_smul _ _ _) (map_smul _ _ _))
    refine lt_of_lt_of_eq ?_ (congrArg b'.det hfun).symm
    rw [Basis.det_apply, Matrix.det_fin_two]
    simp [Basis.toMatrix_apply]
    linarith

namespace CornerStrip

/-- The distance `ρ(y) = 1/2 - arctan y / 8` at which the segment `[0, 1] × {y}` of the bigon
cuts the vertex off. -/
def radius (y : ℝ) : ℝ :=
  1 / 2 - Real.arctan y / 8

/-- The distance is more than a quarter. -/
theorem quarter_lt_radius (y : ℝ) : 1 / 4 < radius y := by
  have h := abs_lt.1 (SideChart.abs_arctan_div_eight_lt y)
  unfold radius
  linarith [h.2]

/-- The distance is less than three quarters. -/
theorem radius_lt (y : ℝ) : radius y < 3 / 4 := by
  have h := abs_lt.1 (SideChart.abs_arctan_div_eight_lt y)
  unfold radius
  linarith [h.1]

/-- The distance is a strictly decreasing function. -/
theorem strictAnti_radius : StrictAnti radius := fun a b hab => by
  have := Real.arctan_strictMono hab
  unfold radius
  linarith

/-- The derivative of the distance. -/
theorem hasDerivAt_radius (y : ℝ) : HasDerivAt radius (-(1 / (1 + y ^ 2) / 8)) y := by
  have h := ((Real.hasDerivAt_arctan y).div_const 8).const_sub (1 / 2)
  exact h

/-- The distance is a smooth function. -/
theorem contDiff_radius : ContDiff ℝ ∞ radius :=
  contDiff_const.sub (Real.contDiff_arctan.div_const 8)

/-- The embedding of the bigon in plane coordinates: `(s, y) ↦ ((1 - s) ρ(y), s ρ(y))`. -/
def plane (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(1 - p.1) * radius p.2, p.1 * radius p.2]

/-- The map `Skein.CornerStrip.plane` is smooth. -/
theorem contDiff_plane : ContDiff ℝ ∞ plane := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact (contDiff_const.sub contDiff_fst).mul (contDiff_radius.comp contDiff_snd)
  · exact contDiff_fst.mul (contDiff_radius.comp contDiff_snd)

/-- The barycentric coordinates of the image of a point of the strip. -/
theorem planeToTriangle_plane (p : ℝ × ℝ) :
    Surface.planeToTriangle (plane p) =
      ![1 - radius p.2, (1 - p.1) * radius p.2, p.1 * radius p.2] := by
  funext i
  fin_cases i
  · simp [Surface.planeToTriangle, plane]
    ring
  · rfl
  · rfl

/-- The map `Skein.CornerStrip.plane` sends the strip into the plane triangle minus its
vertices. -/
theorem planeToTriangle_plane_mem {p : ℝ × ℝ} (hp : p.1 ∈ Icc (0 : ℝ) 1) :
    Surface.planeToTriangle (plane p) ∈ Surface.idealTriangle := by
  have h1 := quarter_lt_radius p.2
  have h2 := radius_lt p.2
  have h3 : 0 ≤ (1 - p.1) * radius p.2 := mul_nonneg (by linarith [hp.2]) (by linarith)
  have h4 : 0 ≤ p.1 * radius p.2 := mul_nonneg hp.1 (by linarith)
  have h5 : (1 - p.1) * radius p.2 + p.1 * radius p.2 = radius p.2 := by ring
  rw [planeToTriangle_plane, Surface.mem_idealTriangle_iff]
  refine ⟨fun i => ?_, ?_, fun i => ?_⟩
  · fin_cases i <;> simp <;> linarith
  · simp
    linarith
  · fin_cases i <;> simp <;> linarith

/-- The derivative of `t ↦ 1 / (1 + t)` on the half-line. -/
theorem hasDerivAt_one_div_one_add {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun t : ℝ => 1 / (1 + t)) (-(1 / (1 + t)) ^ 2) t := by
  have hne : (1 + t) ≠ 0 := by linarith
  have h : HasDerivAt (fun t : ℝ => 1 / (1 + t)) ((0 * (1 + t) - 1 * 1) / (1 + t) ^ 2) t :=
    (hasDerivAt_const t (1 : ℝ)).div ((hasDerivAt_id t).const_add 1) hne
  have e : (0 * (1 + t) - 1 * 1) / (1 + t) ^ 2 = -(1 / (1 + t)) ^ 2 := by
    field_simp
    ring
  rw [← e]
  exact h

/-- The derivative of `t ↦ t / (1 + t)` on the half-line. -/
theorem hasDerivAt_div_one_add {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun t : ℝ => t / (1 + t)) ((1 / (1 + t)) ^ 2) t := by
  have hne : (1 + t) ≠ 0 := by linarith
  have h : HasDerivAt (fun t : ℝ => t / (1 + t)) ((1 * (1 + t) - t * 1) / (1 + t) ^ 2) t :=
    (hasDerivAt_id t).div ((hasDerivAt_id t).const_add 1) hne
  have e : (1 * (1 + t) - t * 1) / (1 + t) ^ 2 = (1 / (1 + t)) ^ 2 := by
    field_simp
    ring
  rw [← e]
  exact h

end CornerStrip

open CornerStrip

/-- **The bigon at the side `0` of a smooth triangle.**  Let a smooth ideal triangulation of an
oriented surface have one face, whose three sides lie on three different edges.  Then the bigon
embeds in the surface as a surface with boundary: smoothly, injectively, preserving the
orientations, boundary points going to boundary points and the two edges to two different
components of the boundary.  Its left edge goes into the side `0` of the face, the parameter of
the side being a strictly decreasing function of the second coordinate. -/
theorem exists_isMarkedEmbedding_bigon_side_zero [Subsingleton F]
    {o : Manifold.Orientation (𝓡∂ 2) S} {lam : Surface.IdealTriangulation S F E}
    (h : lam.IsSmooth (𝓡∂ 2) o) (f : F) (hf : Function.Injective (lam.side f)) :
    ∃ β : Icc (0 : ℝ) 1 × ℝ → S,
      IsMarkedEmbedding Bigon.orientation o
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) ((𝓡∂ 2).boundary S) β ∧
      ∃ τ : ℝ → ℝ, StrictAnti τ ∧ ∀ b : Icc (0 : ℝ) 1 × ℝ, (b.1 : ℝ) = 0 →
        lam.IsSidePoint f 0 (τ b.2) (β b) := by
  have h' := h
  obtain ⟨hfin, hg⟩ := h
  obtain ⟨g, hgf, hgsm, hgb⟩ := hg f
  have hmem : ∀ b : Icc (0 : ℝ) 1 × ℝ,
      plane ((b.1 : ℝ), b.2) ∈ Surface.planeToTriangle ⁻¹' Surface.idealTriangle :=
    fun b => planeToTriangle_plane_mem b.1.2
  set β : Icc (0 : ℝ) 1 × ℝ → S := fun b => g (plane ((b.1 : ℝ), b.2)) with hβ
  have hβf : ∀ b, β b =
      lam.faceMap f ⟨Surface.planeToTriangle (plane ((b.1 : ℝ), b.2)), hmem b⟩ :=
    fun b => hgf _ (hmem b)
  have hsm : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ β := by
    have h1 : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
        (fun b : Icc (0 : ℝ) 1 × ℝ => ((b.1 : ℝ), b.2)) :=
      (contMDiff_subtypeVal_Icc.comp contMDiff_fst).prodMk_space contMDiff_snd
    have h2 : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (𝓡 2) ∞
        (fun b : Icc (0 : ℝ) 1 × ℝ => plane ((b.1 : ℝ), b.2)) :=
      contDiff_plane.contMDiff.comp h1
    exact hgsm.comp_contMDiff h2 hmem
  have hinj : Function.Injective β := by
    intro b b' e
    rw [hβf, hβf] at e
    have h1 : Surface.planeToTriangle (plane ((b.1 : ℝ), b.2)) =
        Surface.planeToTriangle (plane ((b'.1 : ℝ), b'.2)) :=
      congrArg Subtype.val ((lam.faceMap_injective_iff f).2 hf e)
    rw [planeToTriangle_plane, planeToTriangle_plane] at h1
    have e0 := congrFun h1 0
    have e2 := congrFun h1 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      at e0 e2
    have hρ : radius b.2 = radius b'.2 := by linarith
    have hy : b.2 = b'.2 := strictAnti_radius.injective hρ
    have hs : (b.1 : ℝ) = b'.1 := by
      rw [hρ] at e2
      exact mul_right_cancel₀ (by linarith [quarter_lt_radius b'.2]) e2
    exact Prod.ext (Subtype.ext hs) hy
  have hedge : ∀ b : Icc (0 : ℝ) 1 × ℝ,
      ((b.1 : ℝ) = 0 → β b ∈ lam.edgeSet (lam.side f 0)) ∧
        ((b.1 : ℝ) = 1 → β b ∈ lam.edgeSet (lam.side f 2)) := by
    intro b
    rw [hβf]
    constructor
    · intro h0
      refine lam.faceMap_mem_edgeSet ?_
      change Surface.planeToTriangle (plane ((b.1 : ℝ), b.2)) 2 = 0
      rw [planeToTriangle_plane, h0]
      simp
    · intro h1
      refine lam.faceMap_mem_edgeSet ?_
      change Surface.planeToTriangle (plane ((b.1 : ℝ), b.2)) 1 = 0
      rw [planeToTriangle_plane, h1]
      simp
  have hbd : ∀ b, β b ∈ (𝓡∂ 2).boundary S ↔
      b ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) := by
    intro b
    rw [mem_boundary_strip_iff, Surface.IdealTriangulation.mem_boundary_iff (T := lam)]
    constructor
    · rintro ⟨e, -, he⟩
      by_contra hb
      rw [not_or] at hb
      have h0 : 0 < (b.1 : ℝ) := lt_of_le_of_ne b.1.2.1 (Ne.symm hb.1)
      have h1 : (b.1 : ℝ) < 1 := lt_of_le_of_ne b.1.2.2 hb.2
      have hq := quarter_lt_radius b.2
      have hr := radius_lt b.2
      have h3 : 0 < (1 - (b.1 : ℝ)) * radius b.2 := mul_pos (by linarith) (by linarith)
      have h4 : 0 < (b.1 : ℝ) * radius b.2 := mul_pos h0 (by linarith)
      rw [hβf] at he
      refine lam.faceMap_notMem_edgeSet_of_pos (fun i => ?_) e he
      change 0 < Surface.planeToTriangle (plane ((b.1 : ℝ), b.2)) i
      rw [planeToTriangle_plane]
      fin_cases i <;> simp <;> linarith
    · rintro (h0 | h1)
      · exact ⟨_, lam.isBoundaryEdge_side_of_injective f hf 0, (hedge b).1 h0⟩
      · exact ⟨_, lam.isBoundaryEdge_side_of_injective f hf 2, (hedge b).2 h1⟩
  have hcomp : ∀ x ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ),
      ∀ y ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ),
      connectedComponentIn ((𝓡∂ 2).boundary S) (β x) =
          connectedComponentIn ((𝓡∂ 2).boundary S) (β y) →
        connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) x =
          connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) y := by
    intro x hx y hy e
    rw [connectedComponentIn_boundary_strip hx, connectedComponentIn_boundary_strip hy]
    rcases (mem_boundary_strip_iff x).1 hx with hx0 | hx1 <;>
      rcases (mem_boundary_strip_iff y).1 hy with hy0 | hy1
    · rw [hx0, hy0]
    · exact absurd e (lam.connectedComponentIn_boundary_ne f hf (by decide : (0 : Fin 3) ≠ 2)
        ((hedge x).1 hx0) ((hedge y).2 hy1))
    · exact absurd e.symm (lam.connectedComponentIn_boundary_ne f hf
        (by decide : (0 : Fin 3) ≠ 2) ((hedge y).1 hy0) ((hedge x).2 hx1))
    · rw [hx1, hy1]
  have hpres : Bigon.orientation.Preserves o β := by
    intro b
    have hβd : ∀ b', MDifferentiableAt ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) β b' :=
      fun b' => (hsm b').mdifferentiableAt (by simp)
    by_cases hb : (b.1 : ℝ) < 1
    · have hpos : 0 < 1 - (b.1 : ℝ) := by linarith
      let x : EuclideanHalfSpace 2 :=
        ⟨!₂[(b.1 : ℝ) / (1 - b.1), b.2], div_nonneg b.1.2.1 hpos.le⟩
      have hxb : Bigon.leftChart 1 0 x = b := by
        refine Prod.ext (Subtype.ext ?_) ?_
        · rw [Bigon.leftChart_fst_coe]
          change (b.1 : ℝ) / (1 - b.1) / (1 + (b.1 : ℝ) / (1 - b.1)) = b.1
          field_simp
          ring
        · change 1 * b.2 + 0 = b.2
          ring
      have hL := Bigon.isOrientedHalfDisc_leftChart (a := 1) one_pos 0
      have hQ : ∀ y : EuclideanHalfSpace 2,
          (!₂[1 / (1 + y.1 0) * radius (y.1 1), y.1 0 / (1 + y.1 0) * radius (y.1 1)] :
            EuclideanSpace ℝ (Fin 2)) =
          plane (((Bigon.leftChart 1 0 y).1 : ℝ), (Bigon.leftChart 1 0 y).2) := by
        intro y
        have hy : (1 : ℝ) + y.1 0 ≠ 0 := by
          have := y.2
          linarith
        have e2 : (Bigon.leftChart 1 0 y).2 = y.1 1 := by
          change 1 * y.1 1 + 0 = y.1 1
          ring
        ext i
        fin_cases i
        · change 1 / (1 + y.1 0) * radius (y.1 1) =
            (1 - ((Bigon.leftChart 1 0 y).1 : ℝ)) * radius (Bigon.leftChart 1 0 y).2
          rw [Bigon.leftChart_fst_coe, e2]
          congr 1
          field_simp
          ring
        · change y.1 0 / (1 + y.1 0) * radius (y.1 1) =
            ((Bigon.leftChart 1 0 y).1 : ℝ) * radius (Bigon.leftChart 1 0 y).2
          rw [Bigon.leftChart_fst_coe, e2]
      have hd0 : HasFDerivAt
          (fun v : EuclideanSpace ℝ (Fin 2) => 1 / (1 + v 0) * radius (v 1)) _ x.1 :=
        hasFDerivAt_mul_coord (A := fun t => 1 / (1 + t)) (B := radius) x.1
          (hasDerivAt_one_div_one_add x.2) (hasDerivAt_radius _)
      have hd1 : HasFDerivAt
          (fun v : EuclideanSpace ℝ (Fin 2) => v 0 / (1 + v 0) * radius (v 1)) _ x.1 :=
        hasFDerivAt_mul_coord (A := fun t => t / (1 + t)) (B := radius) x.1
          (hasDerivAt_div_one_add x.2) (hasDerivAt_radius _)
      have hcomp' : halfPlaneOrientation.PreservesAt o (β ∘ Bigon.leftChart 1 0) x := by
        refine preservesAt_of_faceMap_plane h' f
          (Q := fun v => !₂[1 / (1 + v 0) * radius (v 1), v 0 / (1 + v 0) * radius (v 1)])
          (fun y => by rw [hQ y]; exact hmem _) (fun y => ?_) x hd0 hd1 ?_
        · change β (Bigon.leftChart 1 0 y) = _
          rw [hβf]
          exact congrArg (lam.faceMap f)
            (Subtype.ext (congrArg Surface.planeToTriangle (hQ y).symm))
        · have hR : 0 < radius (x.1 1) := by linarith [quarter_lt_radius (x.1 1)]
          have hx0 : 0 ≤ x.1 0 := x.2
          have h1 : 0 < 1 + x.1 0 := by linarith
          simp
          positivity
      have key := Manifold.Orientation.PreservesAt.of_comp_right (hL.2.1 x) hcomp' (hβd _)
        ((hL.1 x).mdifferentiableAt (by simp))
      rwa [hxb] at key
    · have hb1 : (b.1 : ℝ) = 1 := le_antisymm b.1.2.2 (not_lt.1 hb)
      let x : EuclideanHalfSpace 2 := ⟨!₂[0, -b.2], by simp⟩
      have hxb : Bigon.rightChart 1 0 x = b := by
        refine Prod.ext (Subtype.ext ?_) ?_
        · rw [Bigon.rightChart_fst_coe, hb1]
          change 1 / (1 + (0 : ℝ)) = 1
          norm_num
        · change 0 - 1 * (-b.2) = b.2
          ring
      have hRc := Bigon.isOrientedHalfDisc_rightChart (a := 1) one_pos 0
      have hQ : ∀ y : EuclideanHalfSpace 2,
          (!₂[y.1 0 / (1 + y.1 0) * radius (-(y.1 1)), 1 / (1 + y.1 0) * radius (-(y.1 1))] :
            EuclideanSpace ℝ (Fin 2)) =
          plane (((Bigon.rightChart 1 0 y).1 : ℝ), (Bigon.rightChart 1 0 y).2) := by
        intro y
        have hy : (1 : ℝ) + y.1 0 ≠ 0 := by
          have := y.2
          linarith
        have e2 : (Bigon.rightChart 1 0 y).2 = -(y.1 1) := by
          change 0 - 1 * y.1 1 = -(y.1 1)
          ring
        ext i
        fin_cases i
        · change y.1 0 / (1 + y.1 0) * radius (-(y.1 1)) =
            (1 - ((Bigon.rightChart 1 0 y).1 : ℝ)) * radius (Bigon.rightChart 1 0 y).2
          rw [Bigon.rightChart_fst_coe, e2]
          congr 1
          field_simp
          ring
        · change 1 / (1 + y.1 0) * radius (-(y.1 1)) =
            ((Bigon.rightChart 1 0 y).1 : ℝ) * radius (Bigon.rightChart 1 0 y).2
          rw [Bigon.rightChart_fst_coe, e2]
      have hB : HasDerivAt (fun u : ℝ => radius (-u))
          (-(1 / (1 + (-(x.1 1)) ^ 2) / 8) * -1) (x.1 1) :=
        (hasDerivAt_radius _).comp _ (hasDerivAt_neg _)
      have hd0 : HasFDerivAt
          (fun v : EuclideanSpace ℝ (Fin 2) => v 0 / (1 + v 0) * radius (-(v 1))) _ x.1 :=
        hasFDerivAt_mul_coord (A := fun t => t / (1 + t)) (B := fun u => radius (-u)) x.1
          (hasDerivAt_div_one_add x.2) hB
      have hd1 : HasFDerivAt
          (fun v : EuclideanSpace ℝ (Fin 2) => 1 / (1 + v 0) * radius (-(v 1))) _ x.1 :=
        hasFDerivAt_mul_coord (A := fun t => 1 / (1 + t)) (B := fun u => radius (-u)) x.1
          (hasDerivAt_one_div_one_add x.2) hB
      have hcomp' : halfPlaneOrientation.PreservesAt o (β ∘ Bigon.rightChart 1 0) x := by
        refine preservesAt_of_faceMap_plane h' f
          (Q := fun v => !₂[v 0 / (1 + v 0) * radius (-(v 1)),
            1 / (1 + v 0) * radius (-(v 1))])
          (fun y => by rw [hQ y]; exact hmem _) (fun y => ?_) x hd0 hd1 ?_
        · change β (Bigon.rightChart 1 0 y) = _
          rw [hβf]
          exact congrArg (lam.faceMap f)
            (Subtype.ext (congrArg Surface.planeToTriangle (hQ y).symm))
        · have hR : 0 < radius (-(x.1 1)) := by linarith [quarter_lt_radius (-(x.1 1))]
          have hx0 : 0 ≤ x.1 0 := x.2
          have h1 : 0 < 1 + x.1 0 := by linarith
          simp
          positivity
      have key := Manifold.Orientation.PreservesAt.of_comp_right (hRc.2.1 x) hcomp' (hβd _)
        ((hRc.1 x).mdifferentiableAt (by simp))
      rwa [hxb] at key
  refine ⟨β, ⟨hsm, hinj, hpres, fun x hx => (hbd x).2 hx, fun x hx => (hbd x).2 hx, hcomp⟩,
    radius, strictAnti_radius, fun b hb => ⟨⟨_, hmem b⟩, ?_, ?_, (hβf b).symm⟩⟩
  · change Surface.planeToTriangle (plane ((b.1 : ℝ), b.2)) 2 = 0
    rw [planeToTriangle_plane, hb]
    simp
  · change Surface.planeToTriangle (plane ((b.1 : ℝ), b.2)) 1 = radius b.2
    rw [planeToTriangle_plane, hb]
    simp

/-- **The bigon at a side of a smooth triangle.**  Let a smooth ideal triangulation of an
oriented surface have one face, whose three sides lie on three different edges, and let `k` be a
side.  Then the bigon embeds in the surface as a surface with boundary, its left edge going into
the side `k` of the face, the parameter of the side being a strictly decreasing function of the
second coordinate. -/
theorem exists_isMarkedEmbedding_bigon_side [Subsingleton F]
    {o : Manifold.Orientation (𝓡∂ 2) S} {lam : Surface.IdealTriangulation S F E}
    (h : lam.IsSmooth (𝓡∂ 2) o) (f : F) (hf : Function.Injective (lam.side f)) (k : Fin 3) :
    ∃ β : Icc (0 : ℝ) 1 × ℝ → S,
      IsMarkedEmbedding Bigon.orientation o
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) ((𝓡∂ 2).boundary S) β ∧
      ∃ τ : ℝ → ℝ, StrictAnti τ ∧ ∀ b : Icc (0 : ℝ) 1 × ℝ, (b.1 : ℝ) = 0 →
        lam.IsSidePoint f k (τ b.2) (β b) := by
  have hrot : ∀ T : Surface.IdealTriangulation S F E, Function.Injective (T.side f) →
      Function.Injective (T.rotated.side f) := fun T hT a b hab => add_right_cancel (hT hab)
  fin_cases k
  · exact exists_isMarkedEmbedding_bigon_side_zero h f hf
  · obtain ⟨β, hβ, τ, hτ, hside⟩ :=
      exists_isMarkedEmbedding_bigon_side_zero h.rotated f (hrot lam hf)
    exact ⟨β, hβ, τ, hτ, fun b hb => (hside b hb).of_rotated⟩
  · obtain ⟨β, hβ, τ, hτ, hside⟩ :=
      exists_isMarkedEmbedding_bigon_side_zero h.rotated.rotated f (hrot _ (hrot lam hf))
    exact ⟨β, hβ, τ, hτ, fun b hb => (hside b hb).of_rotated.of_rotated⟩

end Skein
