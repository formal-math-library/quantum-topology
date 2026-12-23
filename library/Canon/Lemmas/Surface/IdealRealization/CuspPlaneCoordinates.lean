/-
Plane coordinates of the half-disc around a cusp on the boundary of a glued space of ideal
triangles.
-/
import Canon.Lemmas.Skein.PlaneChartBand
import Canon.Lemmas.Skein.WideStrip
import Canon.Lemmas.Skein.WideStrip.Basic
import Canon.Lemmas.Surface.IdealRealization.BoundaryCuspChartSmooth

/-!
# Plane coordinates around a cusp on the boundary of a glued space of ideal triangles

Let `side : F → Fin 3 → E` be a labelling of the sides of finitely many ideal triangles in which
no label is used three times.  The chart `Surface.IdealRealization.bCuspMapC` around the cusps of
the glued space sends the neighbourhood `Surface.IdealRealization.cuspDomain side` of the cusps
injectively into the closed right half-plane; around a cusp on the boundary its image is the
right half of a disc centred on the imaginary axis, without the centre.

This file reads that half-disc as a surface with global plane coordinates
(`Skein.IsPlaneCoordinates`): the part of the glued space over the half-disc of radius `1 / 4`
of a cusp on the boundary is an open subsurface, and the chart, read from the centre of the
cusp, and its inverse are smooth and identify it with the half-disc
`{x | 0 ≤ x 0, x ≠ 0, ‖x‖ < 1 / 4}` of the plane, the boundary being the part on the line
`x 0 = 0`.  Boundary tangles with one rectangle inside such a neighbourhood of a cusp are then
planar bands of a convex open set.

## Main statements

* `Surface.IdealRealization.injOn_bCuspMap`: the chart with values in the half-plane is
  injective on its domain.
* `Surface.IdealRealization.mem_boundary_iff_re_bCuspMapC_eq_zero`: a point near a cusp is on
  the boundary exactly when the chart sends it to the imaginary axis.
* `Surface.IdealRealization.exists_isPlaneCoordinates_cusp`: the plane coordinates of the
  half-disc around a cusp on the boundary.
-/

open Complex Function Topology Set Filter
open scoped Manifold ContDiff

noncomputable section

namespace Surface

namespace IdealRealization

universe u v

variable {F : Type u} {E : Type v} {side : F → Fin 3 → E} [Finite F] [Nonempty F]
  [hs : Fact (SideLeTwo side)]

/-- The chart around the cusps with values in the half-plane is injective on its domain. -/
theorem injOn_bCuspMap : InjOn (bCuspMap (side := side)) (cuspDomain side) := by
  intro z hz z' hz' h
  refine injOn_bCuspMapC hs.out hz hz' ?_
  rw [← halfPlaneCoord_bCuspMap hz, ← halfPlaneCoord_bCuspMap hz', h]

/-- **The boundary points near the cusps are the points that go to the imaginary axis.**  A point
of the domain of the chart around the cusps lies on the boundary of the glued space exactly when
the chart sends it to the imaginary axis. -/
theorem mem_boundary_iff_re_bCuspMapC_eq_zero {z : IdealRealization side}
    (hz : z ∈ cuspDomain side) :
    z ∈ (𝓡∂ 2).boundary (IdealRealization side) ↔ (bCuspMapC hs.out z).re = 0 := by
  have h := (isLocalDiffeomorphAt_bCuspMap hz).isBoundaryPoint_iff (n := ∞) (by simp)
  change (𝓡∂ 2).IsBoundaryPoint z ↔ _
  rw [h]
  change bCuspMap z ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) ↔ _
  rw [Manifold.euclideanHalfSpace_mem_boundary_iff, coe_bCuspMap hz]
  simp

/-- The points of the domain of the chart around the cusps that go to the disc of radius `1 / 4`
around the centre of a cusp form an open set. -/
theorem isOpen_setOf_norm_bCuspMapC_sub_lt (c : (F ⊕ F) × Fin 3) :
    IsOpen {z : IdealRealization side | z ∈ cuspDomain side ∧
      ‖bCuspMapC hs.out z - bCuspCentre hs.out c‖ < 1 / 4} := by
  rw [isOpen_iff_mem_nhds]
  rintro z ⟨hz, hlt⟩
  filter_upwards [isOpen_cuspDomain.mem_nhds hz,
    ((continuousAt_bCuspMapC hz).sub continuousAt_const).norm.eventually_lt continuousAt_const hlt]
    with z' h1 h2
  exact ⟨h1, h2⟩

/-- **Plane coordinates of the half-disc around a cusp on the boundary.**  Let `(f, i)` be a
corner of a triangle at a cusp on the boundary of the glued space.  The points of the domain of
the chart around the cusps that the chart sends into the disc of radius `1 / 4` around the
centre of that cusp form an open subsurface `V`, and the chart, read from the centre, is a
system of global plane coordinates on `V`: it identifies `V` with the right half of the disc of
radius `1 / 4` around the origin of the plane, without the origin, the interior points of `V`
being the points with a positive first coordinate. -/
theorem exists_isPlaneCoordinates_cusp {f : F} {i : Fin 3}
    (hm : CuspCycle.IsMixed (doublePerm hs.out) mirrorCorner (leftCorners F) (Sum.inl f, i)) :
    ∃ (V : TopologicalSpace.Opens (IdealRealization side)) (par : EuclideanSpace ℝ (Fin 2) → V)
      (pl : V → EuclideanSpace ℝ (Fin 2)),
      (∀ z : IdealRealization side, z ∈ V ↔ z ∈ cuspDomain side ∧
        ‖bCuspMapC hs.out z - bCuspCentre hs.out (Sum.inl f, i)‖ < 1 / 4) ∧
      Skein.IsPlaneCoordinates {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ ‖x‖ < 1 / 4}
        {x | 0 ≤ x 0 ∧ x ≠ 0 ∧ ‖x‖ < 1 / 4} par pl ∧
      ∀ z : V, bCuspMapC hs.out (z : IdealRealization side) =
        bCuspCentre hs.out (Sum.inl f, i) + Complex.mk (pl z 0) (pl z 1) := by
  set C := bCuspCentre hs.out (Sum.inl f, i) with hC
  have hCre : C.re = 0 := re_bCuspCentre_of_isMixed hs.out hm
  let V : TopologicalSpace.Opens (IdealRealization side) :=
    ⟨_, isOpen_setOf_norm_bCuspMapC_sub_lt (Sum.inl f, i)⟩
  have hV : ∀ z : V, (z : IdealRealization side) ∈ cuspDomain side ∧
      ‖bCuspMapC hs.out z - C‖ < 1 / 4 := fun z => z.2
  let pl : V → EuclideanSpace ℝ (Fin 2) := fun z =>
    Complex.orthonormalBasisOneI.repr (bCuspMapC hs.out z - C)
  have hpl0 : ∀ z : V, pl z 0 = (bCuspMapC hs.out z).re := fun z => by
    change Complex.orthonormalBasisOneI.repr (bCuspMapC hs.out z - C) 0 = _
    simp [hCre]
  have hpl1 : ∀ z : V, pl z 1 = (bCuspMapC hs.out z).im - C.im := fun z => by
    change Complex.orthonormalBasisOneI.repr (bCuspMapC hs.out z - C) 1 = _
    simp
  have hplnorm : ∀ z : V, ‖pl z‖ = ‖bCuspMapC hs.out z - C‖ := fun z =>
    LinearIsometryEquiv.norm_map _ _
  have hplinj : Injective pl := by
    intro z z' h
    have h1 : bCuspMapC hs.out z - C = bCuspMapC hs.out z' - C :=
      Complex.orthonormalBasisOneI.repr.injective h
    exact Subtype.ext (injOn_bCuspMapC hs.out (hV z).1 (hV z').1 (sub_left_injective h1))
  have hsurj : ∀ x : EuclideanSpace ℝ (Fin 2), 0 ≤ x 0 → x ≠ 0 → ‖x‖ < 1 / 4 →
      ∃ z : V, pl z = x := by
    intro x hx0 hxne hxlt
    have hwC : C + Complex.orthonormalBasisOneI.repr.symm x - C =
        Complex.orthonormalBasisOneI.repr.symm x := add_sub_cancel_left _ _
    have hne : C + Complex.orthonormalBasisOneI.repr.symm x ≠ C := by
      intro h
      rw [h, sub_self] at hwC
      exact hxne ((LinearIsometryEquiv.map_eq_zero_iff _).1 hwC.symm)
    have hlt : ‖C + Complex.orthonormalBasisOneI.repr.symm x - C‖ < 1 / 4 := by
      rw [hwC, LinearIsometryEquiv.norm_map]
      exact hxlt
    have hre : 0 ≤ (C + Complex.orthonormalBasisOneI.repr.symm x).re := by
      have e : (Complex.orthonormalBasisOneI.repr.symm x).re = x 0 := by
        conv_rhs => rw [← Complex.orthonormalBasisOneI.repr.apply_symm_apply x]
        simp
      rw [add_re, hCre, zero_add, e]
      exact hx0
    obtain ⟨z, hz, hzw⟩ := exists_bCuspMapC_eq hs.out (f, i) hne hlt hre
    refine ⟨⟨z, hz, by rw [hzw]; exact hlt⟩, ?_⟩
    change Complex.orthonormalBasisOneI.repr (bCuspMapC hs.out z - C) = x
    rw [hzw, hwC, LinearIsometryEquiv.apply_symm_apply]
  have : Nonempty V := by
    obtain ⟨z, -⟩ := hsurj (EuclideanSpace.single 0 (1 / 8)) (by simp) (by simp)
      (by rw [EuclideanSpace.single, PiLp.norm_single]; norm_num)
    exact ⟨z⟩
  let par : EuclideanSpace ℝ (Fin 2) → V := Function.invFun pl
  have hplpar : ∀ x : EuclideanSpace ℝ (Fin 2), 0 ≤ x 0 → x ≠ 0 → ‖x‖ < 1 / 4 →
      pl (par x) = x := fun x h0 h1 h2 => Function.invFun_eq (hsurj x h0 h1 h2)
  have hparpl : ∀ z, par (pl z) = z := Function.leftInverse_invFun hplinj
  have hplmem : ∀ z : V, 0 ≤ pl z 0 ∧ pl z ≠ 0 ∧ ‖pl z‖ < 1 / 4 := by
    intro z
    refine ⟨?_, fun h0 => ?_, ?_⟩
    · rw [hpl0]
      exact re_bCuspMapC_nonneg hs.out (hV z).1
    · have h1 := norm_bCuspMapC_sub_eq hs.out (hV z).1 (c := (Sum.inl f, i))
        (by linarith [(hV z).2])
      rw [← hC, ← hplnorm, h0, norm_zero] at h1
      exact (cuspRadius_pos _).ne h1
    · rw [hplnorm]
      exact (hV z).2
  refine ⟨V, par, pl, fun z => Iff.rfl, ⟨?_, ?_, ?_, ?_, ?_, hparpl, hplmem, ?_⟩, fun z => ?_⟩
  · have hc : Continuous fun x : EuclideanSpace ℝ (Fin 2) => x 0 := by fun_prop
    exact (isOpen_lt continuous_const hc).inter (isOpen_lt continuous_norm continuous_const)
  · rintro x ⟨h0, h1⟩
    refine ⟨h0.le, fun h => ?_, h1⟩
    rw [h] at h0
    simp at h0
  · have : Nonempty (IdealRealization side) := ⟨mk side (Classical.arbitrary F) centre⟩
    have hy : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞
        (fun x : EuclideanSpace ℝ (Fin 2) => Skein.HalfPlaneBand.pt (x 0) (C.im + x 1))
        {x | 0 ≤ x 0 ∧ x ≠ 0 ∧ ‖x‖ < 1 / 4} :=
      Skein.HalfPlaneBand.contMDiffOn_pt (by fun_prop) (by fun_prop) fun x hx => hx.1
    have hmap : ∀ x : EuclideanSpace ℝ (Fin 2), 0 ≤ x 0 → x ≠ 0 → ‖x‖ < 1 / 4 →
        bCuspMap (par x : IdealRealization side) =
          Skein.HalfPlaneBand.pt (x 0) (C.im + x 1) := by
      intro x hx0 hx1 hx2
      apply Subtype.ext
      rw [coe_bCuspMap (hV (par x)).1, Skein.HalfPlaneBand.pt_val, max_eq_left hx0]
      have e := hplpar x hx0 hx1 hx2
      have e0 := hpl0 (par x)
      have e1 := hpl1 (par x)
      rw [e] at e0 e1
      ext j
      fin_cases j
      · simp [e0]
      · simp [e1]
    have heq : ∀ x ∈ {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ x ≠ 0 ∧ ‖x‖ < 1 / 4},
        (Subtype.val ∘ par) x = Function.invFunOn (bCuspMap (side := side)) (cuspDomain side)
          (Skein.HalfPlaneBand.pt (x 0) (C.im + x 1)) := by
      rintro x ⟨hx0, hx1, hx2⟩
      rw [← hmap x hx0 hx1 hx2]
      exact (injOn_bCuspMap.leftInvOn_invFunOn (hV (par x)).1).symm
    rintro x₀ ⟨h0, h1, h2⟩
    rw [← ContMDiffWithinAt.subtypeVal_comp_iff]
    have hG := Skein.contMDiffAt_invFunOn (n := ∞) isOpen_cuspDomain injOn_bCuspMap
      (hV (par x₀)).1 (isLocalDiffeomorphAt_bCuspMap (hV (par x₀)).1)
    rw [hmap x₀ h0 h1 h2] at hG
    have hcomp : ContMDiffWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞
        (fun x : EuclideanSpace ℝ (Fin 2) =>
          Function.invFunOn (bCuspMap (side := side)) (cuspDomain side)
            (Skein.HalfPlaneBand.pt (x 0) (C.im + x 1)))
        {x | 0 ≤ x 0 ∧ x ≠ 0 ∧ ‖x‖ < 1 / 4} x₀ :=
      hG.comp_contMDiffWithinAt x₀ (hy x₀ ⟨h0, h1, h2⟩)
    exact hcomp.congr heq (heq x₀ ⟨h0, h1, h2⟩)
  · have hg : ∀ z : V, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
        (fun z : IdealRealization side =>
          (bCuspMap z).1 - Complex.orthonormalBasisOneI.repr C) z := by
      intro z
      have h1 : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
          (fun z : IdealRealization side => (bCuspMap z).1) z :=
        ((𝓡∂ 2).contMDiff _).comp z.1 (contMDiffAt_bCuspMap (hV z).1)
      exact h1.sub contMDiffAt_const
    have e : pl = (fun z : IdealRealization side =>
        (bCuspMap z).1 - Complex.orthonormalBasisOneI.repr C) ∘ Subtype.val := by
      funext z
      change Complex.orthonormalBasisOneI.repr (bCuspMapC hs.out z - C) = (bCuspMap z.1).1 - _
      rw [coe_bCuspMap (hV z).1, map_sub]
    rw [e]
    exact fun z => (hg z).comp z (contMDiff_subtype_val z)
  · rintro x ⟨h0, h1, h2⟩
    exact hplpar x h0 h1 h2
  · intro z
    have h := IsLocalDiffeomorph.preimage_boundary (I := 𝓡∂ 2) (I' := 𝓡∂ 2) (n := ∞) (by simp)
      (Manifold.isLocalDiffeomorph_subtype_val V)
    rw [← h, mem_preimage, mem_boundary_iff_re_bCuspMapC_eq_zero (hV z).1, ← hpl0]
    constructor
    · intro h0 hK
      exact hK.1.ne' h0
    · intro hK
      by_contra hne
      exact hK ⟨lt_of_le_of_ne (hplmem z).1 (Ne.symm hne), (hplmem z).2.2⟩
  · apply Complex.ext
    · simp [hpl0, hCre]
    · simp [hpl1]

end IdealRealization

end Surface
