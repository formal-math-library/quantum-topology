/-
Cylindrical ends in the estimates of the linearised monopole operator.
-/
import Canon.Lemmas.Links3.Manifold.OrthonormalFrame
import Canon.Lemmas.Links3.SeibergWitten.FlatEnds
import Canon.Lemmas.SeibergWitten.Cylinder.EndEstimate
import Canon.Published3.SeibergWitten.CylindricalEnds

/-!
# Cylindrical ends in estimates

The estimates on three-manifolds with cylindrical ends use an orthonormal frame and a vector field
`u`, which gives the spin-c structure.  There the frame is constant along the ends, and the
direction of `u` is parallel and tangent to the level sets of the length, so that these are flat.

## Main results

* `Published3.Links.CylindricalEnds.hasCylindricalEnds_of_frame`: the ends are cylindrical if the
  frame is constant along them.
* `Published3.Links.CylindricalEnds.isCylindricalEnd_iff`: the ends in the estimates are the
  cylindrical ends with such a frame and such a vector field.
-/

open scoped Manifold ContDiff
open Bundle Filter Manifold Set SeibergWitten
open scoped Topology

namespace Published3.Links.CylindricalEnds

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {τ : M → ℝ}

/-- The ends are cylindrical if the last field of an orthonormal frame is the gradient of the length
up to sign and commutes with the other fields. -/
theorem hasCylindricalEnds_of_frame
    (hg : ∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0)
    (hτ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ τ) (hK : ∀ R, IsCompact {x | τ x ≤ R})
    (hd : ∀ x, 0 < τ x → ∀ i, |frameDeriv e i τ x| = if i = 2 then 1 else 0)
    (hc : ∀ x, 0 < τ x → ∀ i k, structureFunction he 2 i k x = 0) :
    Published3.SeibergWitten.HasCylindricalEnds g τ := by
  refine ⟨hτ, hK, fun x => ∑ k, frameDeriv e k τ x • e k x, fun x hx => ?_⟩
  have h1 (v : TangentSpace (𝓡 3) x) : g.inner x (∑ k, frameDeriv e k τ x • e k x) v =
      mfderiv (𝓡 3) 𝓘(ℝ) τ x v := by
    have h (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (c : Fin 3 → ℝ)
        (w : Fin 3 → EuclideanSpace ℝ (Fin 3)) : L (∑ k, c k • w k) = ∑ k, L (w k) * c k := by
      simp [map_sum, mul_comm]
    refine (inner_sum_smul x _ v).trans (Eq.trans ?_ ((congrArg (mfderiv (𝓡 3) 𝓘(ℝ) τ x)
      (he.coeff_sum_eq (fun _ => v) (mem_univ x))).trans (h _ _ _)).symm)
    exact Finset.sum_congr rfl fun k _ => congrArg (_ * ·)
      ((g.symm x _ _).trans (inner_frame he hg x v k))
  refine ⟨h1, ?_, (leviCivita_eq_zero_iff he hg _ x).2 fun i k => ?_⟩
  · refine (inner_sum_smul x _ _).trans ((Finset.sum_congr rfl fun k _ => congrArg (_ * ·)
      ((g.symm x _ _).trans (h1 (e k x)))).trans ?_)
    show ∑ k, frameDeriv e k τ x * frameDeriv e k τ x = 1
    simp only [← abs_mul_abs_self (frameDeriv e _ τ x), hd x hx]
    simp
  · -- the derivatives of the length along the frame are locally constant
    have h2 (k : Fin 3) : (fun y => frameDeriv e k τ y) =ᶠ[𝓝 x] fun _ => frameDeriv e k τ x := by
      have hcont : Continuous (frameDeriv e k τ) := continuous_frameDeriv
        (contMDiff_totalSpace_of_isLocalFrameOn he k).continuous hτ (by simp)
      filter_upwards [(isOpen_lt continuous_const hτ.continuous).mem_nhds hx,
        hcont.continuousAt.eventually (Metric.ball_mem_nhds _ one_pos)] with y hy hxy
      have h3 := (hd y hy k).trans (hd x hx k).symm
      rcases abs_eq_abs.1 h3 with h4 | h4
      · exact h4
      · have h5 := hd x hx k
        rw [Real.dist_eq, h4, ← neg_add', abs_neg, ← two_mul, abs_mul, h5] at hxy
        split_ifs at h5 hxy
        · norm_num at hxy
        · rw [h4, abs_eq_zero.1 h5, neg_zero]
    have h3 : frameDeriv e i (fun y => frameDeriv e k τ y) x = 0 := by
      show mfderiv (𝓡 3) 𝓘(ℝ) (fun y => frameDeriv e k τ y) x (e i x) = 0
      rw [(h2 k).mfderiv_eq, mfderiv_const]
      rfl
    rw [inner_leviCivita_sum_smul he hg (fun k => mdifferentiableAt_const.congr_of_eventuallyEq
      (h2 k)), h3, zero_add]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j = 2
    · rw [hj, (frameLeviCivitaCoeff_apply_two hτ hd hc hx i k).2.1, mul_zero]
    · rw [abs_eq_zero.1 ((hd x hx j).trans (if_neg hj)), zero_mul]

/-- **The cylindrical ends in the estimates** are the cylindrical ends on which the last field of
the frame is the gradient of the length up to sign and commutes with the other fields, and the
direction of `u` is a parallel field tangent to the level sets of the length. -/
theorem isCylindricalEnd_iff
    (hg : ∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0)
    {u : (x : M) → TangentSpace (𝓡 3) x} :
    Cylinder.IsCylindricalEnd he u τ ↔ Published3.SeibergWitten.HasCylindricalEnds g τ ∧
      ContMDiffOn (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u) {x | 0 < τ x} ∧
      ∀ x, 0 < τ x → (∀ i, |frameDeriv e i τ x| = if i = 2 then 1 else 0) ∧
        (∀ i, VectorField.mlieBracket (𝓡 3) (e 2) (e i) x = 0) ∧
        (u x ≠ 0 ∧ direction he u x 2 = 0) ∧
        ∀ v, leviCivita g (fun y => ∑ k, direction he u y k • e k y) x v = 0 := by
  have hp (hτ : Continuous τ)
      (hs : ContMDiffOn (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u) {x | 0 < τ x}) {x : M}
      (hx : 0 < τ x) : (∀ v, leviCivita g (fun y => ∑ k, direction he u y k • e k y) x v = 0) ↔
        ∀ i k, frameDeriv e i (fun y => direction he u y k) x +
          ∑ j, direction he u x j * frameLeviCivitaCoeff he i j k x = 0 := by
    rw [leviCivita_eq_zero_iff he hg]
    refine forall₂_congr fun i k => ?_
    have hx' := (isOpen_lt continuous_const hτ).mem_nhds hx
    rw [inner_leviCivita_sum_smul he hg (f := direction he u) fun k =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).mdifferentiableAt.comp x
        ((hs.contMDiffAt hx').mdifferentiableAt (by simp))]
  have hb (x : M) : (∀ i, VectorField.mlieBracket (𝓡 3) (e 2) (e i) x = 0) ↔
      ∀ i k, structureFunction he 2 i k x = 0 := by
    refine forall_congr' fun i => ⟨fun h k => by rw [structureFunction, h, map_zero], fun h => ?_⟩
    exact (he.coeff_sum_eq (VectorField.mlieBracket (𝓡 3) (e 2) (e i)) (mem_univ x)).trans
      (Finset.sum_eq_zero fun k _ => (congrArg (· • e k x) (h k)).trans (zero_smul ℝ _))
  constructor
  · intro h
    have hP {x : M} (hx : 0 < τ x) := parallel_of_isRotatedFlatRegion h.isRotatedFlatRegion hx
    have hs := h.isRotatedFlatRegion.contMDiffOn_direction
    exact ⟨hasCylindricalEnds_of_frame hg h.contMDiff h.isCompact_le h.abs_frameDeriv_eq
      fun x hx => (hP hx).1, hs, fun x hx => ⟨h.abs_frameDeriv_eq x hx, (hb x).2 (hP hx).1,
        ⟨ne_zero_of_isRotatedFlatRegion h.isRotatedFlatRegion hx,
          h.isRotatedFlatRegion.direction_two x hx⟩,
        (hp h.contMDiff.continuous hs hx).2 (hP hx).2⟩⟩
  · rintro ⟨h, hs, h'⟩
    have hd (x : M) (hx : 0 < τ x) := (h' x hx).1
    have hc (x : M) (hx : 0 < τ x) := (hb x).1 (h' x hx).2.1
    exact ⟨h.contMDiff, h.isCompact_le, isRotatedFlatRegion_of_parallel h.contMDiff hd hc hs
      (fun x hx => (h' x hx).2.2.1) fun x hx => (hp h.contMDiff.continuous hs hx).1 (h' x hx).2.2.2,
      (exists_abs_structureFunction_le h.contMDiff h.isCompact_le
        (fun x hx => (hd x hx 2).trans (if_pos rfl)) hc).imp fun _ hC x _ i j k => hC i j k x, hd⟩

end Published3.Links.CylindricalEnds
