/-
The sign with which two lifted velocities cross, seen from the two sides of an edge.
-/
import Canon.Lemmas.QuantumTrace.SLn.Tighten.RoundedChord

/-!
# The crossing sign of two velocities in the faces

The velocity of a curve of the surface is the image of the velocity of each of its lifts to a
triangle under the differential of the characteristic map, and these differentials respect the
orientations.  Hence the sign with which the velocities of two lifts through one point cross is
the same in all faces containing the point of the surface, also at the edges.

## Main statements

* `Surface.sideDet_eq`: the crossing number of two directions, in the coordinates of any side.
* `Surface.IdealTriangulation.IsSmooth.sideDet_ne_zero`,
  `Surface.IdealTriangulation.IsSmooth.sideDet_pos_iff`.
-/

open scoped Manifold ContDiff Topology
open Set Module

noncomputable section

namespace Surface

/-- The determinant of two directions of the plane of the triangle. -/
def sideDet (a b : Fin 3 → ℝ) : ℝ := a 1 * b 2 - a 2 * b 1

/-- The determinant in the position and height over the side `k`. -/
theorem sideDet_eq {a b : Fin 3 → ℝ} (ha : a 0 + a 1 + a 2 = 0) (hb : b 0 + b 1 + b 2 = 0)
    (k : Fin 3) : sideDet a b = a (k + 1) * b (k + 2) - a (k + 2) * b (k + 1) := by
  have ha' : a 0 = -a 1 - a 2 := by linarith
  have hb' : b 0 = -b 1 - b 2 := by linarith
  fin_cases k <;> simp [sideDet, ha', hb'] <;> ring

/-- The determinant of two vectors of the plane. -/
private def planeDet (V W : EuclideanSpace ℝ (Fin 2)) : ℝ := V 0 * W 1 - V 1 * W 0

/-- A linear map multiplies the determinants by that of the images of the unit vectors. -/
private theorem planeDet_map (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (V W : EuclideanSpace ℝ (Fin 2)) :
    planeDet (L V) (L W) =
      planeDet (L (EuclideanSpace.single 0 1)) (L (EuclideanSpace.single 1 1)) * planeDet V W := by
  have key : ∀ U : EuclideanSpace ℝ (Fin 2), L U =
      U 0 • L (EuclideanSpace.single 0 1) + U 1 • L (EuclideanSpace.single 1 1) := by
    intro U
    rw [← map_smul, ← map_smul, ← map_add]
    refine congrArg L ?_
    ext i
    fin_cases i <;> simp
  rw [key V, key W]
  simp only [planeDet, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Two bases of one orientation of the plane have determinants of one sign. -/
private theorem planeDet_mul_pos (b b' : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))
    (h : b.orientation = b'.orientation) :
    0 < planeDet (b 0) (b 1) * planeDet (b' 0) (b' 1) := by
  rw [Basis.orientation_eq_iff_det_pos] at h
  have hne : planeDet (b 0) (b 1) ≠ 0 := by
    intro h0
    have h1 := planeDet_map (b.equivFun.trans
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm).toLinearMap (b 0) (b 1)
    rw [h0, mul_zero] at h1
    simp [planeDet, Basis.equivFun_apply] at h1
  have hb' : ∀ i, b' i = b.repr (b' i) 0 • b 0 + b.repr (b' i) 1 • b 1 := fun i => by
    conv_lhs => rw [← b.sum_repr (b' i), Fin.sum_univ_two]
  have hd : planeDet (b' 0) (b' 1) = b.det b' * planeDet (b 0) (b 1) := by
    rw [Basis.det_apply, Matrix.det_fin_two]
    conv_lhs => rw [hb' 0, hb' 1]
    simp only [planeDet, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Basis.toMatrix_apply]
    ring
  rw [hd]
  nlinarith [mul_self_pos.2 hne]

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*}

/-- At the time `τ` the curve `ν` has a lift to the face `g` through `x` with the velocity `a`. -/
def IsLiftVelocity (lam : IdealTriangulation S F E) (g : F) (x : Fin 3 → ℝ) (ν : ℝ → S) (τ : ℝ)
    (a : Fin 3 → ℝ) : Prop :=
  ∃ (u v : ℝ) (y : ℝ → Fin 3 → ℝ), u < v ∧ τ ∈ Icc u v ∧ y τ = x ∧
    (∀ s ∈ Icc u v, ∃ h : y s ∈ idealTriangle, lam.faceMap g ⟨y s, h⟩ = ν s) ∧
    HasDerivWithinAt y a (Icc u v) τ

variable {lam : IdealTriangulation S F E} {g g' : F} {x x' : Fin 3 → ℝ} {ν ρ : ℝ → S} {τ σ : ℝ}
  {a b a' b' : Fin 3 → ℝ}

omit [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- The coordinates of the velocity of a lift sum to zero. -/
theorem IsLiftVelocity.sum_eq_zero (ha : lam.IsLiftVelocity g x ν τ a) :
    a 0 + a 1 + a 2 = 0 := by
  obtain ⟨u, v, y, huv, hτ, -, hl, hd⟩ := ha
  have hc := hasDerivWithinAt_pi.1 hd
  have h2 : HasDerivWithinAt (fun _ => (1 : ℝ)) (a 0 + a 1 + a 2) (Icc u v) τ := by
    refine (((hc 0).add (hc 1)).add (hc 2)).congr_of_mem (fun s hs => ?_) hτ
    obtain ⟨hm, -⟩ := hl s hs
    simpa [Fin.sum_univ_three] using hm.1.2.symm
  exact (uniqueDiffOn_Icc huv τ hτ).eq_deriv _ h2 (hasDerivWithinAt_const _ _ _)

/-- The differential of the characteristic map of a face at a point carries the velocities of
lifts to velocities and is oriented. -/
private theorem IsSmooth.exists_faceDifferential {o : Manifold.Orientation (𝓡∂ 2) S}
    (h : lam.IsSmooth (𝓡∂ 2) o) (g : F) (x : idealTriangle) :
    ∃ (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (b : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))),
      (∀ i, b i = L (EuclideanSpace.single i 1)) ∧
      (b.reindex (finCongr h.choose.symm)).orientation = o.toFun (lam.faceMap g x) ∧
      ∀ (ν : ℝ → S) (τ : ℝ) (a : Fin 3 → ℝ), MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ν τ →
        lam.IsLiftVelocity g x ν τ a →
        (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) ν τ (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) =
          L (triangleToPlane a) := by
  obtain ⟨G, hG1, hG2, hG3⟩ := h.choose_spec g
  set T : Set (EuclideanSpace ℝ (Fin 2)) := planeToTriangle ⁻¹' idealTriangle
  have hpl : planeToTriangle (triangleToPlane x) = x := planeToTriangle_triangleToPlane x.2
  have hmem : triangleToPlane x ∈ T := by
    show planeToTriangle _ ∈ idealTriangle
    rw [hpl]
    exact x.2
  have hGx : G (triangleToPlane x) = lam.faceMap g x := by
    rw [hG1 _ hmem]
    exact congrArg _ (Subtype.ext hpl)
  obtain ⟨b, hb, hbo⟩ := hG3 _ hmem
  refine ⟨(mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) G T
    (triangleToPlane x)).toLinearMap, b, hb, ?_, ?_⟩
  · rw [← hGx]
    exact hbo
  rintro ν τ a hν ⟨u, v, y, huv, hτ, hyτ, hl, hd⟩
  have hP : HasDerivWithinAt (fun s => triangleToPlane (y s)) (triangleToPlane a) (Icc u v) τ := by
    have h0 : HasDerivWithinAt (fun s => ![y s 1, y s 2]) ![a 1, a 2] (Icc u v) τ := by
      refine hasDerivWithinAt_pi.2 fun i => ?_
      fin_cases i
      · simpa using hasDerivWithinAt_pi.1 hd 1
      · simpa using hasDerivWithinAt_pi.1 hd 2
    exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt
      |>.comp_hasDerivWithinAt τ h0)
  have hU : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc u v) τ :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Icc huv τ hτ)
  have hsub : Icc u v ⊆ (fun s => triangleToPlane (y s)) ⁻¹' T := by
    intro s hs
    obtain ⟨hm, -⟩ := hl s hs
    show planeToTriangle _ ∈ idealTriangle
    rw [planeToTriangle_triangleToPlane hm]
    exact hm
  have heq : ∀ s ∈ Icc u v, (G ∘ fun s => triangleToPlane (y s)) s = ν s := by
    intro s hs
    obtain ⟨hm, he⟩ := hl s hs
    rw [Function.comp_apply, hG1 _ (hsub hs), ← he]
    exact congrArg _ (Subtype.ext (planeToTriangle_triangleToPlane hm))
  have hGd : MDifferentiableWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) G T
      (triangleToPlane (y τ)) := by
    rw [hyτ]
    exact (hG2 _ hmem).mdifferentiableWithinAt (by simp)
  rw [← (hν.hasMFDerivAt.hasMFDerivWithinAt (s := Icc u v)).mfderivWithin hU, mfderivWithin_congr
    (fun s hs => (heq s hs).symm) (heq τ hτ).symm,
    mfderivWithin_comp τ (u := T) hGd hP.differentiableWithinAt.mdifferentiableWithinAt hsub hU]
  show (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) G T (triangleToPlane (y τ)))
      (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun s => triangleToPlane (y s))
        (Icc u v) τ (1 : ℝ)) = _
  rw [hyτ, mfderivWithin_eq_fderivWithin]
  refine congrArg
    (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) G T (triangleToPlane x)) ?_
  show fderivWithin ℝ (fun s => triangleToPlane (y s)) (Icc u v) τ (1 : ℝ) = _
  rw [hP.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc huv τ hτ)]
  simp

/-- The crossing number of two directions is the plane determinant of their images. -/
private theorem planeDet_triangleToPlane (a b : Fin 3 → ℝ) :
    planeDet (triangleToPlane a) (triangleToPlane b) = sideDet a b := by
  simp [planeDet, sideDet]

variable {o : Manifold.Orientation (𝓡∂ 2) S}

/-- Lifts of curves with independent velocities have independent velocities. -/
theorem IsSmooth.sideDet_ne_zero (h : lam.IsSmooth (𝓡∂ 2) o) (hx : x ∈ idealTriangle)
    (hν : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ν τ) (hρ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ρ σ)
    (ha : lam.IsLiftVelocity g x ν τ a) (hb : lam.IsLiftVelocity g x ρ σ b)
    (hind : LinearIndependent ℝ
      ![(mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) ν τ (1 : ℝ) : EuclideanSpace ℝ (Fin 2)),
        (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) ρ σ (1 : ℝ) : EuclideanSpace ℝ (Fin 2))]) :
    sideDet a b ≠ 0 := by
  obtain ⟨L, B, -, -, hL⟩ := h.exists_faceDifferential g ⟨x, hx⟩
  rw [hL ν τ a hν ha, hL ρ σ b hρ hb] at hind
  intro h0
  have hplane : ¬ LinearIndependent ℝ ![triangleToPlane a, triangleToPlane b] := by
    intro hi
    have hi' := LinearIndependent.pair_iff.1 hi
    simp only [sideDet] at h0
    by_cases hb2 : a 1 = 0 ∧ a 2 = 0
    · exact one_ne_zero (hi' 1 0 (by ext i; fin_cases i <;> simp [hb2.1, hb2.2])).1
    · have k1 := hi' (b 1) (-a 1) (by ext i; fin_cases i <;> simp <;> linarith)
      have k2 := hi' (b 2) (-a 2) (by ext i; fin_cases i <;> simp <;> linarith)
      exact hb2 ⟨neg_eq_zero.1 k1.2, neg_eq_zero.1 k2.2⟩
  refine hplane (LinearIndependent.of_comp L ?_)
  have e : L ∘ ![triangleToPlane a, triangleToPlane b] =
      ![L (triangleToPlane a), L (triangleToPlane b)] := by
    funext i; fin_cases i <;> rfl
  rw [e]
  exact hind

/-- **The crossing sign does not depend on the face.** -/
theorem IsSmooth.sideDet_pos_iff (h : lam.IsSmooth (𝓡∂ 2) o) (hx : x ∈ idealTriangle)
    (hx' : x' ∈ idealTriangle) (hxx : lam.faceMap g ⟨x, hx⟩ = lam.faceMap g' ⟨x', hx'⟩)
    (hν : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ν τ) (hρ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ρ σ)
    (ha : lam.IsLiftVelocity g x ν τ a) (hb : lam.IsLiftVelocity g x ρ σ b)
    (ha' : lam.IsLiftVelocity g' x' ν τ a') (hb' : lam.IsLiftVelocity g' x' ρ σ b') :
    0 < sideDet a b ↔ 0 < sideDet a' b' := by
  obtain ⟨L, B, hB, hBo, hL⟩ := h.exists_faceDifferential g ⟨x, hx⟩
  obtain ⟨L', B', hB', hBo', hL'⟩ := h.exists_faceDifferential g' ⟨x', hx'⟩
  have hor : (B.reindex (finCongr h.choose.symm)).orientation =
      (B'.reindex (finCongr h.choose.symm)).orientation := by
    rw [hBo, hBo', hxx]
  rw [Basis.orientation_reindex, Basis.orientation_reindex, EquivLike.apply_eq_iff_eq] at hor
  have hpos := planeDet_mul_pos B B' hor
  rw [hB, hB, hB', hB'] at hpos
  have e := planeDet_map L (triangleToPlane a) (triangleToPlane b)
  have e' := planeDet_map L' (triangleToPlane a') (triangleToPlane b')
  rw [← hL ν τ a hν ha, ← hL ρ σ b hρ hb, planeDet_triangleToPlane] at e
  rw [← hL' ν τ a' hν ha', ← hL' ρ σ b' hρ hb', planeDet_triangleToPlane] at e'
  rw [e'] at e
  set κ := planeDet (L (EuclideanSpace.single 0 1)) (L (EuclideanSpace.single 1 1))
  set κ' := planeDet (L' (EuclideanSpace.single 0 1)) (L' (EuclideanSpace.single 1 1))
  have hk : κ' * κ' * sideDet a' b' = κ * κ' * sideDet a b := by linear_combination κ' * e
  constructor <;> intro hp <;> by_contra hle
  · linarith [mul_pos hpos hp, mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg κ') (not_lt.1 hle)]
  · have hκ' : 0 < κ' * κ' := mul_self_pos.2 fun h0 => by simp [h0] at hpos
    linarith [mul_pos hκ' hp, mul_nonpos_of_nonneg_of_nonpos hpos.le (not_lt.1 hle)]

end IdealTriangulation

end Surface
