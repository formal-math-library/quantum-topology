/-
Piecewise linear maps of the 3-sphere with its cube structure: inverses, images of polygonal knots,
and central projections of polygons.
-/
import Canon.Lemmas.PiecewiseLinear.Cells
import Canon.Lemmas.PiecewiseLinear.CubeSphere
import Canon.Lemmas.PiecewiseLinear.PolygonImage
import Mathlib.Topology.UnitInterval

/-!
# Inverses of piecewise linear maps of the cube sphere

The boundary of the cube `[-1, 1]⁴` is the union of its eight facets, which are convex.  Hence the
inverse of a continuous injective map of the round `3`-sphere that reads on the cube as a selection
among finitely many affine maps is again such a selection.

* `Knot.sphere_eq_iUnion_facet`: the boundary of the cube is the union of its facets.
* `Knot.exists_inverse_selection_cube`: the inverse of a piecewise linear injective map of the
  round sphere is piecewise linear.
* `Knot.exists_selection_comp`: piecewise linear families composed with piecewise linear maps and
  affine changes of time are piecewise linear.
* `Knot.isPolygonal_image_cubeNormalize_image`: a piecewise linear injective map of the round
  sphere carries the subsets over polygonal knots of the cube to such subsets.
* `Knot.isPolygonal_image_cubeNormalize_iff`: the subsets of the round sphere over the polygonal
  knots of the cube are the central projections of the polygonal knots of Euclidean `4`-space;
  `Knot.isPolygonal_image_cubeNormalize_linearIsometryEquiv`: linear isometries preserve them.
-/

namespace Knot

open Metric

/-- The facets of the cube `[-1, 1]⁴` are convex. -/
theorem convex_facet (k : Fin 4 × Bool) :
    Convex ℝ (closedBall (0 : Fin 4 → ℝ) 1 ∩ {y | y k.1 = if k.2 then 1 else -1}) := by
  refine (convex_closedBall 0 1).inter ?_
  have h : {y : Fin 4 → ℝ | y k.1 = if k.2 then 1 else -1} =
      (LinearMap.proj k.1 : (Fin 4 → ℝ) →ₗ[ℝ] ℝ) ⁻¹' {if k.2 then 1 else -1} := rfl
  rw [h]
  exact (convex_singleton _).linear_preimage _

/-- The boundary of the cube `[-1, 1]⁴` is the union of its eight facets. -/
theorem sphere_eq_iUnion_facet :
    sphere (0 : Fin 4 → ℝ) 1 =
      ⋃ k : Fin 4 × Bool, closedBall (0 : Fin 4 → ℝ) 1 ∩ {y | y k.1 = if k.2 then 1 else -1} := by
  ext y
  rw [Set.mem_iUnion, mem_sphere_zero_iff_norm]
  constructor
  · intro hy
    obtain ⟨-, i, hi⟩ := (norm_eq_one_iff y).mp hy
    have hball : y ∈ closedBall (0 : Fin 4 → ℝ) 1 := by
      rw [mem_closedBall_zero_iff, hy]
    rcases (abs_eq (zero_le_one' ℝ)).mp hi with h | h
    · exact ⟨(i, true), hball, by simpa using h⟩
    · exact ⟨(i, false), hball, by simpa using h⟩
  · rintro ⟨k, hball, hk⟩
    rw [mem_closedBall_zero_iff] at hball
    refine le_antisymm hball ?_
    have h1 : |y k.1| = 1 := by
      have hk' : y k.1 = if k.2 then 1 else -1 := hk
      rw [hk']
      split_ifs <;> simp
    rw [← h1, ← Real.norm_eq_abs]
    exact norm_le_pi_norm y k.1

/-- Let `g` be a continuous injective map of the round sphere that reads on the cube, at a time
`t`, as a selection among finitely many affine maps.  Then its inverse reads on the cube as a
selection among finitely many affine maps. -/
theorem exists_inverse_selection_cube
    {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hg : Continuous g) (hinj : Function.Injective g)
    (A : Finset (((Fin 4 → ℝ) × ℝ) →ᵃ[ℝ] (Fin 4 → ℝ))) (t : ℝ)
    (hA : ∀ x, ∃ a ∈ A, cubeNormalize (g x : EuclideanSpace ℝ (Fin 4)).ofLp =
      a (cubeNormalize (x : EuclideanSpace ℝ (Fin 4)).ofLp, t)) :
    ∃ B : Finset ((Fin 4 → ℝ) →ᵃ[ℝ] (Fin 4 → ℝ)),
      ∀ x, ∃ b ∈ B, b (cubeNormalize (g x : EuclideanSpace ℝ (Fin 4)).ofLp) =
        cubeNormalize (x : EuclideanSpace ℝ (Fin 4)).ofLp := by
  classical
  have hne : ∀ y ∈ sphere (0 : Fin 4 → ℝ) 1, y ∈ {y : Fin 4 → ℝ | y ≠ 0} := by
    intro y hy h0
    rw [h0] at hy
    simp at hy
  have hcont : ContinuousOn
      (fun y => cubeNormalize (g (roundNormalize y) : EuclideanSpace ℝ (Fin 4)).ofLp)
      (sphere (0 : Fin 4 → ℝ) 1) :=
    continuous_cubeNormalize_coe.comp_continuousOn
      (hg.comp_continuousOn (continuousOn_roundNormalize.mono hne))
  have hback : ∀ y ∈ sphere (0 : Fin 4 → ℝ) 1,
      cubeNormalize (roundNormalize y : EuclideanSpace ℝ (Fin 4)).ofLp = y := fun y hy =>
    cubeNormalize_roundNormalize_of_norm_eq_one (by simpa using hy)
  have hinjOn : Set.InjOn
      (fun y => cubeNormalize (g (roundNormalize y) : EuclideanSpace ℝ (Fin 4)).ofLp)
      (sphere (0 : Fin 4 → ℝ) 1) := by
    intro y hy y' hy' h
    have h1 := hinj (injective_cubeNormalize_coe h)
    rw [← hback y hy, ← hback y' hy', h1]
  have hsel : PiecewiseLinear.IsAffineSelectionOn
      (fun y => cubeNormalize (g (roundNormalize y) : EuclideanSpace ℝ (Fin 4)).ofLp)
      (sphere (0 : Fin 4 → ℝ) 1) := by
    refine ⟨A.image fun a => a.comp ((AffineMap.id ℝ (Fin 4 → ℝ)).prod
      (AffineMap.const ℝ (Fin 4 → ℝ) t)), fun y hy => ?_⟩
    obtain ⟨a, ha, h⟩ := hA (roundNormalize y)
    refine ⟨_, Finset.mem_image_of_mem _ ha, ?_⟩
    rw [hback y hy] at h
    simpa using h
  obtain ⟨B, hB⟩ := PiecewiseLinear.exists_inverse_selection convex_facet sphere_eq_iUnion_facet
    hcont hinjOn hsel
  refine ⟨B, fun x => ?_⟩
  obtain ⟨b, hb, h⟩ := hB (cubeNormalize (x : EuclideanSpace ℝ (Fin 4)).ofLp)
    (by simpa using norm_cubeNormalize_coe x)
  refine ⟨b, hb, ?_⟩
  rw [roundNormalize_cubeNormalize_coe] at h
  exact h

/-- A time of a piecewise linear family of maps of the round sphere that is injective has a
piecewise linear inverse. -/
theorem exists_inverse_selection_slice
    {h : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × unitInterval →
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hc : Continuous h)
    {A : Finset (((Fin 4 → ℝ) × ℝ) →ᵃ[ℝ] (Fin 4 → ℝ))}
    (hA : ∀ p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × unitInterval,
      ∃ a ∈ A, cubeNormalize (h p : EuclideanSpace ℝ (Fin 4)).ofLp =
        a (cubeNormalize (p.1 : EuclideanSpace ℝ (Fin 4)).ofLp, (p.2 : ℝ)))
    (t : unitInterval) (hinj : Function.Injective fun x => h (x, t)) :
    ∃ B : Finset ((Fin 4 → ℝ) →ᵃ[ℝ] (Fin 4 → ℝ)),
      ∀ x, ∃ b ∈ B, b (cubeNormalize (h (x, t) : EuclideanSpace ℝ (Fin 4)).ofLp) =
        cubeNormalize (x : EuclideanSpace ℝ (Fin 4)).ofLp :=
  exists_inverse_selection_cube (hc.comp (Continuous.prodMk_left t)) hinj A t fun x => hA (x, t)

/-- A piecewise linear family of maps of the round sphere stays piecewise linear when it is
composed in space with a piecewise linear map `φ` and in time, on a set `T` of times, with a
change of time `s` that is affine there. -/
theorem exists_selection_comp
    {h : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × unitInterval →
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {A : Finset (((Fin 4 → ℝ) × ℝ) →ᵃ[ℝ] (Fin 4 → ℝ))}
    (hA : ∀ p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × unitInterval,
      ∃ a ∈ A, cubeNormalize (h p : EuclideanSpace ℝ (Fin 4)).ofLp =
        a (cubeNormalize (p.1 : EuclideanSpace ℝ (Fin 4)).ofLp, (p.2 : ℝ)))
    {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {B : Finset ((Fin 4 → ℝ) →ᵃ[ℝ] (Fin 4 → ℝ))}
    (hB : ∀ x, ∃ b ∈ B, cubeNormalize (φ x : EuclideanSpace ℝ (Fin 4)).ofLp =
      b (cubeNormalize (x : EuclideanSpace ℝ (Fin 4)).ofLp))
    (τ : ℝ →ᵃ[ℝ] ℝ) {s : unitInterval → unitInterval} {T : Set unitInterval}
    (hs : ∀ t ∈ T, (s t : ℝ) = τ t) :
    ∃ A' : Finset (((Fin 4 → ℝ) × ℝ) →ᵃ[ℝ] (Fin 4 → ℝ)),
      ∀ p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × unitInterval, p.2 ∈ T →
        ∃ a' ∈ A', cubeNormalize (h (φ p.1, s p.2) : EuclideanSpace ℝ (Fin 4)).ofLp =
          a' (cubeNormalize (p.1 : EuclideanSpace ℝ (Fin 4)).ofLp, (p.2 : ℝ)) := by
  classical
  refine ⟨Finset.image₂ (fun a b => a.comp ((b.comp (AffineMap.fst)).prod
    (τ.comp (AffineMap.snd)))) A B, fun p hp => ?_⟩
  obtain ⟨a, ha, h1⟩ := hA (φ p.1, s p.2)
  obtain ⟨b, hb, h2⟩ := hB p.1
  refine ⟨_, Finset.mem_image₂_of_mem ha hb, ?_⟩
  rw [h1, h2, hs p.2 hp]
  simp

/-- Let `g` be a continuous injective map of the round sphere that reads on the cube, at a time
`t`, as a selection among finitely many affine maps.  If the projection to the cube of a subset
`K` of the sphere is a polygonal knot, so is the projection of its image `g '' K`. -/
theorem isPolygonal_image_cubeNormalize_image
    {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hg : Continuous g) (hinj : Function.Injective g)
    (A : Finset (((Fin 4 → ℝ) × ℝ) →ᵃ[ℝ] (Fin 4 → ℝ))) (t : ℝ)
    (hA : ∀ x, ∃ a ∈ A, cubeNormalize (g x : EuclideanSpace ℝ (Fin 4)).ofLp =
      a (cubeNormalize (x : EuclideanSpace ℝ (Fin 4)).ofLp, t))
    {K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hK : IsPolygonal ((fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      cubeNormalize (x : EuclideanSpace ℝ (Fin 4)).ofLp) '' K)) :
    IsPolygonal ((fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      cubeNormalize (x : EuclideanSpace ℝ (Fin 4)).ofLp) '' (g '' K)) := by
  classical
  have hne : ∀ y ∈ (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      cubeNormalize (x : EuclideanSpace ℝ (Fin 4)).ofLp) '' K, y ∈ {y : Fin 4 → ℝ | y ≠ 0} := by
    rintro _ ⟨x, -, rfl⟩ h0
    have h1 := norm_cubeNormalize_coe x
    have h2 : cubeNormalize (x : EuclideanSpace ℝ (Fin 4)).ofLp = 0 := h0
    rw [h2] at h1
    simp at h1
  have himg : (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        cubeNormalize (x : EuclideanSpace ℝ (Fin 4)).ofLp) '' (g '' K) =
      (fun y => cubeNormalize (g (roundNormalize y) : EuclideanSpace ℝ (Fin 4)).ofLp) ''
        ((fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
          cubeNormalize (x : EuclideanSpace ℝ (Fin 4)).ofLp) '' K) := by
    rw [Set.image_image, Set.image_image]
    refine Set.image_congr fun x _ => ?_
    rw [roundNormalize_cubeNormalize_coe]
  rw [himg]
  refine hK.image_of_isAffineSelectionOn ?_ ?_ ?_
  · exact continuous_cubeNormalize_coe.comp_continuousOn
      (hg.comp_continuousOn (continuousOn_roundNormalize.mono hne))
  · rintro _ ⟨x, -, rfl⟩ _ ⟨x', -, rfl⟩ h
    simp only [roundNormalize_cubeNormalize_coe] at h
    rw [hinj (injective_cubeNormalize_coe h)]
  · refine ⟨A.image fun a => a.comp ((AffineMap.id ℝ (Fin 4 → ℝ)).prod
      (AffineMap.const ℝ (Fin 4 → ℝ) t)), ?_⟩
    rintro _ ⟨x, -, rfl⟩
    obtain ⟨a, ha, h⟩ := hA x
    refine ⟨_, Finset.mem_image_of_mem _ ha, ?_⟩
    beta_reduce
    rw [roundNormalize_cubeNormalize_coe, h]
    simp

end Knot

/-! ### Central projections of polygons -/

namespace Knot

open Metric

/-- The central projection of a nonzero point of Euclidean `4`-space to the round sphere, read
through the cube. -/
theorem coe_roundNormalize_cubeNormalize_ofLp {y : EuclideanSpace ℝ (Fin 4)} (hy : y ≠ 0) :
    (roundNormalize (cubeNormalize y.ofLp) : EuclideanSpace ℝ (Fin 4)) = ‖y‖⁻¹ • y := by
  have hy' : y.ofLp ≠ 0 := fun h => hy (by
    have := congrArg (WithLp.toLp 2) h
    simpa using this)
  rw [cubeNormalize_eq, roundNormalize_smul (inv_pos.mpr (norm_pos_iff.mpr hy')) hy',
    coe_roundNormalize hy']

/-- A subset of the round sphere projects to a polygonal knot of the boundary of the cube exactly
when it is the central projection of a polygonal knot of Euclidean `4`-space that misses the
origin and on which the central projection is injective. -/
theorem isPolygonal_image_cubeNormalize_iff {K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} :
    IsPolygonal ((fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        cubeNormalize (x : EuclideanSpace ℝ (Fin 4)).ofLp) '' K) ↔
      ∃ P : Set (EuclideanSpace ℝ (Fin 4)), IsPolygonal P ∧
        (0 : EuclideanSpace ℝ (Fin 4)) ∉ P ∧
        Set.InjOn (fun y : EuclideanSpace ℝ (Fin 4) => ‖y‖⁻¹ • y) P ∧
        Subtype.val '' K = (fun y : EuclideanSpace ℝ (Fin 4) => ‖y‖⁻¹ • y) '' P := by
  constructor
  · intro h
    have hval : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        ‖WithLp.toLp 2 (cubeNormalize (x : EuclideanSpace ℝ (Fin 4)).ofLp)‖⁻¹ •
          WithLp.toLp 2 (cubeNormalize (x : EuclideanSpace ℝ (Fin 4)).ofLp) =
            (x : EuclideanSpace ℝ (Fin 4)) := by
      intro x
      have h0 : cubeNormalize (x : EuclideanSpace ℝ (Fin 4)).ofLp ≠ 0 := fun h0 => by
        have h1 := norm_cubeNormalize_coe x
        rw [h0] at h1
        simp at h1
      rw [← coe_roundNormalize h0, roundNormalize_cubeNormalize_coe]
    refine ⟨(WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm.toLinearMap.toAffineMap ''
      ((fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        cubeNormalize (x : EuclideanSpace ℝ (Fin 4)).ofLp) '' K),
      h.map _ (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm.injective, ?_, ?_, ?_⟩
    · rintro ⟨_, ⟨x, -, rfl⟩, h0⟩
      have h1 := hval x
      have h2 : WithLp.toLp 2 (cubeNormalize (x : EuclideanSpace ℝ (Fin 4)).ofLp) = 0 := h0
      rw [h2, smul_zero] at h1
      exact ne_zero_of_mem_unit_sphere x h1.symm
    · rintro _ ⟨_, ⟨x, -, rfl⟩, rfl⟩ _ ⟨_, ⟨x', -, rfl⟩, rfl⟩ h1
      have h2 : (x : EuclideanSpace ℝ (Fin 4)) = x' := (hval x).symm.trans (h1.trans (hval x'))
      rw [Subtype.ext h2]
    · rw [Set.image_image, Set.image_image]
      exact Set.image_congr fun x _ => (hval x).symm
  · rintro ⟨P, hP, h0, hinj, hK⟩
    have hne : ∀ y ∈ P, y ≠ 0 := fun y hy h => h0 (h ▸ hy)
    have hP' : IsPolygonal ((WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).toLinearMap.toAffineMap '' P) :=
      hP.map _ (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).injective
    have hofLp : ∀ y : EuclideanSpace ℝ (Fin 4),
        (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).toLinearMap.toAffineMap y = y.ofLp := fun _ => rfl
    have himg : (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
          cubeNormalize (x : EuclideanSpace ℝ (Fin 4)).ofLp) '' K =
        cubeNormalize '' ((WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).toLinearMap.toAffineMap '' P) := by
      have hback : ∀ y ∈ P, cubeNormalize ((‖y‖⁻¹ • y : EuclideanSpace ℝ (Fin 4))).ofLp =
          cubeNormalize y.ofLp := by
        intro y hy
        rw [WithLp.ofLp_smul]
        exact cubeNormalize_smul (inv_pos.mpr (norm_pos_iff.mpr (hne y hy))) _
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨y, hy, hyx⟩ : (x : EuclideanSpace ℝ (Fin 4)) ∈
            (fun y : EuclideanSpace ℝ (Fin 4) => ‖y‖⁻¹ • y) '' P := hK ▸ ⟨x, hx, rfl⟩
        refine ⟨y.ofLp, ⟨y, hy, rfl⟩, ?_⟩
        show cubeNormalize y.ofLp = cubeNormalize (x : EuclideanSpace ℝ (Fin 4)).ofLp
        rw [← hyx]
        exact (hback y hy).symm
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        obtain ⟨x, hx, hxy⟩ : (‖y‖⁻¹ • y : EuclideanSpace ℝ (Fin 4)) ∈ Subtype.val '' K :=
          hK ▸ ⟨y, hy, rfl⟩
        refine ⟨x, hx, ?_⟩
        show cubeNormalize (x : EuclideanSpace ℝ (Fin 4)).ofLp = cubeNormalize y.ofLp
        rw [hxy]
        exact hback y hy
    rw [himg]
    refine hP'.image_cubeNormalize ?_ ?_
    · rintro ⟨y, hy, h1⟩
      have h2 : y.ofLp = 0 := h1
      exact hne y hy (by
        have := congrArg (WithLp.toLp 2) h2
        simpa using this)
    · rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩ h1
      have h2 : cubeNormalize y.ofLp = cubeNormalize y'.ofLp := h1
      have h3 : (‖y‖⁻¹ • y : EuclideanSpace ℝ (Fin 4)) = ‖y'‖⁻¹ • y' := by
        rw [← coe_roundNormalize_cubeNormalize_ofLp (hne y hy),
          ← coe_roundNormalize_cubeNormalize_ofLp (hne y' hy'), h2]
      rw [hinj hy hy' h3]

/-- A linear isometry of Euclidean `4`-space carries a subset of the round sphere that projects to
a polygonal knot of the boundary of the cube to such a subset, although it does not preserve the
cube. -/
theorem isPolygonal_image_cubeNormalize_linearIsometryEquiv
    {K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (h : IsPolygonal ((fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      cubeNormalize (x : EuclideanSpace ℝ (Fin 4)).ofLp) '' K))
    (R : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) :
    IsPolygonal ((fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      cubeNormalize (x : EuclideanSpace ℝ (Fin 4)).ofLp) ''
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          ∃ y ∈ K, (x : EuclideanSpace ℝ (Fin 4)) = R y}) := by
  obtain ⟨P, hP, h0, hinj, hK⟩ := isPolygonal_image_cubeNormalize_iff.mp h
  have hN : ∀ y : EuclideanSpace ℝ (Fin 4), ‖R y‖⁻¹ • R y = R (‖y‖⁻¹ • y) := fun y => by
    rw [R.norm_map, map_smul]
  refine isPolygonal_image_cubeNormalize_iff.mpr
    ⟨R.toLinearEquiv.toLinearMap.toAffineMap '' P, hP.map _ R.injective, ?_, ?_, ?_⟩
  · rintro ⟨y, hy, h1⟩
    have h2 : R y = 0 := h1
    rw [map_eq_zero_iff R R.injective] at h2
    exact h0 (h2 ▸ hy)
  · rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩ h1
    have h2 : ‖R y‖⁻¹ • R y = ‖R y'‖⁻¹ • R y' := h1
    rw [hN, hN] at h2
    rw [hinj hy hy' (R.injective h2)]
  · ext z
    constructor
    · rintro ⟨x, ⟨y, hy, hxy⟩, rfl⟩
      obtain ⟨p, hp, hpy⟩ : (y : EuclideanSpace ℝ (Fin 4)) ∈
          (fun y : EuclideanSpace ℝ (Fin 4) => ‖y‖⁻¹ • y) '' P := hK ▸ ⟨y, hy, rfl⟩
      refine ⟨R p, ⟨p, hp, rfl⟩, ?_⟩
      show ‖R p‖⁻¹ • R p = (x : EuclideanSpace ℝ (Fin 4))
      rw [hN, hxy]
      exact congrArg R hpy
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      obtain ⟨y, hy, hyp⟩ : (‖p‖⁻¹ • p : EuclideanSpace ℝ (Fin 4)) ∈ Subtype.val '' K :=
        hK ▸ ⟨p, hp, rfl⟩
      refine ⟨⟨R y, by simp⟩, ⟨y, hy, rfl⟩, ?_⟩
      show R y = ‖R p‖⁻¹ • R p
      rw [hN, hyp]

end Knot
