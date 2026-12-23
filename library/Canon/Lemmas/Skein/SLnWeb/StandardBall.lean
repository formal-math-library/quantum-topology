/-
An interior relation in the thickened half-plane, moved to a standard small ball of the cube.
-/
import Canon.Lemmas.Analysis.LocalisedIsotopy
import Canon.Lemmas.Knot.TubeCone
import Canon.Lemmas.Manifold.HalfSpaceT2
import Canon.Lemmas.Manifold.ImplantDiffeotopy
import Canon.Lemmas.Skein.SLnWeb.Ambient
import Canon.Lemmas.Skein.SLnCounit.CubeMap
import Canon.Lemmas.Skein.Fibred.CompactLinear
import Canon.Lemmas.Skein.Fibred.CompactLinearise
import Canon.Lemmas.Skein.Wall.OrientedImplant
import Canon.Lemmas.Skein.HalfPlaneBall
import Canon.Lemmas.Skein.MarkedEnds
import Canon.Lemmas.Skein.CoreTube

/-!
# The interior relations in standard position

Webs which differ by a move in an oriented coordinate ball of the thickened half-plane are
isotopic to webs which differ by the same move in a ball which, in the coordinates of the cube, is
a small axis-parallel cube around the point `(1/2, 1/2, 1/4)`.

The ball is first shrunk by an isotopy supported in it.  Near its centre both it and the standard
small cube are then given by germs of maps with positive Jacobian, which are ends of isotopies
with compact support.

## Main result

* `Skein.FramedWeb.IsBallMove.exists_standard`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace Skein.SLnCounit

open BallStandard

/-- The coordinates, in the chart `(exp u, v, w)` of the thickened half-plane, of the point whose
cube coordinates are `(1/2 + z 2, 1/2 - z 1, 1/4 + z 0)`. -/
def standardBallCoord (z : E3) : E3 :=
  !₂[Real.log (-unsquash (1 / 4 + z 0)), unsquash (1 / 2 - z 1), unsquash (1 / 2 + z 2)]

/-- The interval on which `unsquash` is the inverse of `squash`, seen from the tangent. -/
theorem mul_pi_mem_Ioo {w : ℝ} (hw : w ∈ Ioo (0 : ℝ) 1) :
    Real.pi * (w - 1 / 2) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
  ⟨by nlinarith [Real.pi_pos, hw.1], by nlinarith [Real.pi_pos, hw.2]⟩

/-- `unsquash` is negative below the middle level. -/
theorem unsquash_neg {w : ℝ} (hw : w ∈ Ioo (0 : ℝ) (1 / 2)) : unsquash w < 0 :=
  Real.tan_neg_of_neg_of_pi_div_two_lt (by nlinarith [Real.pi_pos, hw.2])
    (mul_pi_mem_Ioo ⟨hw.1, hw.2.trans (by norm_num)⟩).1

/-- `unsquash` is smooth inside the interval. -/
theorem contDiffAt_unsquash {w : ℝ} (hw : w ∈ Ioo (0 : ℝ) 1) : ContDiffAt ℝ ∞ unsquash w :=
  (Real.contDiffAt_tan.2 (Real.cos_pos_of_mem_Ioo (mul_pi_mem_Ioo hw)).ne').comp w
    (contDiffAt_const.mul (contDiffAt_id.sub contDiffAt_const))

/-- The derivative of `unsquash`. -/
theorem hasDerivAt_unsquash {w : ℝ} (hw : w ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt unsquash (Real.pi / Real.cos (Real.pi * (w - 1 / 2)) ^ 2) w := by
  have h := (Real.hasDerivAt_tan (Real.cos_pos_of_mem_Ioo (mul_pi_mem_Ioo hw)).ne').comp w
    (((hasDerivAt_id w).sub_const (1 / 2)).const_mul Real.pi)
  exact h.congr_deriv (by ring)

/-- The open set on which the standard coordinates are used. -/
def standardBallDomain : Set E3 := {z | ∀ k, |z k| < 1 / 8}

/-- The domain is open. -/
theorem isOpen_standardBallDomain : IsOpen standardBallDomain := by
  simp only [standardBallDomain, ofPred_forall]
  exact isOpen_iInter_of_finite fun k =>
    isOpen_lt (EuclideanSpace.proj k : E3 →L[ℝ] ℝ).continuous.abs continuous_const

/-- On the domain the arguments are in the intervals. -/
theorem standardBallDomain_bounds {z : E3} (hz : z ∈ standardBallDomain) :
    1 / 4 + z 0 ∈ Ioo (0 : ℝ) (1 / 2) ∧ 1 / 2 - z 1 ∈ Ioo (0 : ℝ) 1 ∧
      1 / 2 + z 2 ∈ Ioo (0 : ℝ) 1 := by
  have h0 := abs_lt.1 (hz 0)
  have h1 := abs_lt.1 (hz 1)
  have h2 := abs_lt.1 (hz 2)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

/-- The standard coordinates are smooth on the domain. -/
theorem contDiffOn_standardBallCoord : ContDiffOn ℝ ∞ standardBallCoord standardBallDomain := by
  intro z hz
  obtain ⟨h0, h1, h2⟩ := standardBallDomain_bounds hz
  have hp : ∀ k, ContDiffAt ℝ ∞ (fun y : E3 => y k) z := fun k =>
    (EuclideanSpace.proj k : E3 →L[ℝ] ℝ).contDiff.contDiffAt
  refine (contDiffAt_euclidean.2 fun k => ?_).contDiffWithinAt
  fin_cases k
  · exact (((contDiffAt_unsquash (w := 1 / 4 + z 0) ⟨h0.1, h0.2.trans (by norm_num)⟩).comp z
      (contDiffAt_const.add (hp 0))).neg).log
      (by simpa using (unsquash_neg h0).ne)
  · exact (contDiffAt_unsquash h1).comp z (contDiffAt_const.sub (hp 1))
  · exact (contDiffAt_unsquash h2).comp z (contDiffAt_const.add (hp 2))

/-- The standard coordinates have a positive Jacobian at the centre. -/
theorem det_fderiv_standardBallCoord_pos :
    0 < (fderiv ℝ standardBallCoord 0).det := by
  have h0 : (0 : E3) ∈ standardBallDomain := fun k => by simp
  obtain ⟨b0, b1, b2⟩ := standardBallDomain_bounds h0
  have b0' : (1 / 4 + (0 : E3) 0) ∈ Ioo (0 : ℝ) 1 := ⟨b0.1, b0.2.trans (by norm_num)⟩
  have hd := (contDiffOn_standardBallCoord.contDiffAt
    (isOpen_standardBallDomain.mem_nhds h0)).differentiableAt (by simp)
  have hp : ∀ k, HasFDerivAt (fun y : E3 => y k) (EuclideanSpace.proj k : E3 →L[ℝ] ℝ) 0 :=
    fun k => (EuclideanSpace.proj k : E3 →L[ℝ] ℝ).hasFDerivAt
  have hk : ∀ k, HasFDerivAt (fun y => standardBallCoord y k)
      ((EuclideanSpace.proj k).comp (fderiv ℝ standardBallCoord 0)) 0 := fun k =>
    (EuclideanSpace.proj k : E3 →L[ℝ] ℝ).hasFDerivAt.comp 0 hd.hasFDerivAt
  have f0 : HasFDerivAt (fun y : E3 => 1 / 4 + y 0) _ 0 := (hp 0).const_add (1 / 4)
  have f1 : HasFDerivAt (fun y : E3 => 1 / 2 - y 1) _ 0 := (hp 1).const_sub (1 / 2)
  have f2 : HasFDerivAt (fun y : E3 => 1 / 2 + y 2) _ 0 := (hp 2).const_add (1 / 2)
  have g0 := (hasDerivAt_unsquash b0').comp_hasFDerivAt (0 : E3) f0
  have e0 := (hk 0).unique (g0.neg.log (by simpa using (unsquash_neg b0).ne))
  have g1 := (hasDerivAt_unsquash b1).comp_hasFDerivAt (0 : E3) f1
  have g2 := (hasDerivAt_unsquash b2).comp_hasFDerivAt (0 : E3) f2
  have e1 := (hk 1).unique g1
  have e2 := (hk 2).unique g2
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    Matrix.det_fin_three]
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, ContinuousLinearMap.coe_coe,
    EuclideanSpace.basisFun_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr]
  have key : ∀ k j, fderiv ℝ standardBallCoord 0 (EuclideanSpace.single j 1) k =
      ((EuclideanSpace.proj k).comp (fderiv ℝ standardBallCoord 0)) (EuclideanSpace.single j 1) :=
    fun _ _ => rfl
  simp only [key, e0, e1, e2]
  simp only [smul_apply, neg_apply, smul_eq_mul,
    PiLp.proj_apply, PiLp.single_apply]
  simp
  have hc : ∀ {w : ℝ}, w ∈ Ioo (0 : ℝ) 1 →
      0 < Real.pi / Real.cos (Real.pi * (w - 1 / 2)) ^ 2 := fun hw =>
    div_pos Real.pi_pos (pow_pos (Real.cos_pos_of_mem_Ioo (mul_pi_mem_Ioo hw)) 2)
  have i0 := hc b0'
  have i3 := neg_pos.2 (unsquash_neg b0)
  simp at i0 i3
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (inv_lt_zero.2 i3) i0) Real.pi_pos) Real.pi_pos

/-- An affine map of `ℝ³` with positive determinant is localised. -/
theorem isLocalised_affine (a : E3) (N : E3 ≃L[ℝ] E3) (hN : 0 < (N : E3 →L[ℝ] E3).det) :
    CompactFamily.IsLocalised (0 : E3 →L[ℝ] ℝ) fun x => a + N x := by
  have hlin : CompactFamily.IsLocalised (0 : E3 →L[ℝ] ℝ) fun x => N x := fun R => by
    obtain ⟨D, K, hD, hD1⟩ := Fibred.exists_isCompactIsotopy_linear N hN R
    exact ⟨K, D, ⟨hD.1, hD.2.1, hD.2.2.2.2.1, hD.2.2.2.2.2, hD.2.2.1, hD.det_fderiv_pos⟩,
      fun _ _ => rfl, hD1⟩
  simpa only [add_comm _ a] using
    (CompactFamily.isLocalised_add_const (v := a) (ℓ := (0 : E3 →L[ℝ] ℝ)) rfl).comp hlin

/-- A germ of `ℝ³` with positive Jacobian is the end of an isotopy with compact support. -/
theorem exists_isIsotopy_eq_germ3 {θ : E3 → E3} {V : Set E3} (hV : IsOpen V) (h0 : (0 : E3) ∈ V)
    (hθ : ContDiffOn ℝ ∞ θ V) (hdet : 0 < (fderiv ℝ θ 0).det) :
    ∃ ρ > 0, closedBall (0 : E3) ρ ⊆ V ∧ ∃ C φ, CompactFamily.IsIsotopy C φ ∧
      ∀ x, ‖x‖ ≤ ρ → φ 1 x = θ x := by
  obtain ⟨ρ₁, hρ₁, Θ, hΘ, hsub, heq⟩ := Fibred.exists_contDiff_eqOn_closedBall hV h0 hθ
  have hd : fderiv ℝ Θ 0 = fderiv ℝ θ 0 :=
    (eventuallyEq_of_mem (closedBall_mem_nhds 0 hρ₁) heq).fderiv_eq
  let N : E3 ≃L[ℝ] E3 := (fderiv ℝ Θ 0).toContinuousLinearEquivOfDetNeZero (hd ▸ hdet.ne')
  have hN : (N : E3 →L[ℝ] E3) = fderiv ℝ Θ 0 := rfl
  obtain ⟨ρ₂, hρ₂, C, φ, hφ, -, he⟩ := CompactFamily.exists_isIsotopy_eq_germ
    (ℓ := (0 : E3 →L[ℝ] ℝ)) hΘ N.injective (isLocalised_affine (Θ 0) N (hN ▸ hd ▸ hdet))
    (Eventually.of_forall fun _ _ => rfl)
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂,
    (closedBall_subset_closedBall (min_le_left _ _)).trans hsub, C, φ, hφ, fun x hx => ?_⟩
  rw [he x (hx.trans (min_le_right _ _)),
    heq x (mem_closedBall_zero_iff.2 (hx.trans (min_le_left _ _)))]

/-- The standard ball has unique derivatives. -/
theorem uniqueMDiffOn_standardBall : UniqueMDiffOn (𝓡 3) standardBall := by
  refine uniqueMDiffOn_iff_uniqueDiffOn.2 (uniqueDiffOn_convex ?_ ⟨0, ?_⟩)
  · rw [standardBall, ofPred_forall]
    refine convex_iInter fun k x hx y hy a b ha hb hab => ?_
    simp only [mem_ofPred_eq, abs_le, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    constructor <;> nlinarith
  · rw [mem_interior]
    refine ⟨{z | ∀ k, |z k| < 3}, fun z hz k => (hz k).le, ?_, fun k => by simp⟩
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun k =>
      isOpen_lt (EuclideanSpace.proj k : E3 →L[ℝ] ℝ).continuous.abs continuous_const

/-- The standard coordinates land on the point with the standard cube coordinates. -/
theorem cubeCoord_halfPlaneBall_standardBallCoord {z : E3} (hz : z ∈ standardBallDomain) :
    cubeCoord (HalfPlaneBand.halfPlaneBall (standardBallCoord z)) =
      (1 / 2 + z 2, 1 / 2 - z 1, 1 / 4 + z 0) := by
  obtain ⟨h0, h1, h2⟩ := standardBallDomain_bounds hz
  have hneg := neg_pos.2 (unsquash_neg h0)
  simp only [cubeCoord, cubeMap, HalfPlaneBand.halfPlaneBall, HalfPlaneBand.halfPlaneChart,
    HalfPlaneBand.pt_val_zero, HalfPlaneBand.pt_val_one, standardBallCoord]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.exp_log hneg,
    max_eq_left hneg.le, neg_neg, squash_unsquash ⟨h0.1, h0.2.trans (by norm_num)⟩,
    squash_unsquash h1, squash_unsquash h2]

/-- A point of the thickened half-plane off the wall is in the range of the chart. -/
theorem mem_range_halfPlaneBall {p : EuclideanHalfSpace 2 × ℝ} (hp : 0 < p.1.1 0) :
    p ∈ range HalfPlaneBand.halfPlaneBall := by
  refine ⟨!₂[Real.log (p.1.1 0), p.1.1 1, p.2], Prod.ext (Subtype.ext (PiLp.ext fun i => ?_)) ?_⟩
  · simp only [HalfPlaneBand.halfPlaneBall, HalfPlaneBand.halfPlaneChart, HalfPlaneBand.pt_val]
    fin_cases i <;> simp [Real.exp_log hp, max_eq_left hp.le]
  · simp [HalfPlaneBand.halfPlaneBall]

end Skein.SLnCounit

namespace Skein.FramedWeb

open BallStandard SLnCounit

variable {n : ℕ}

/-- **An interior relation in standard position.**  Webs in the thickened half-plane which differ
by a move in a coordinate ball are, compatibly with the pictures, isotopic to webs which differ
by the same move in a ball that is a small axis-parallel cube in the coordinates of the cube. -/
theorem IsBallMove.exists_standard {ι : Type*}
    {W : ι → FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n}
    {A : ι → Set (TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3)))}
    {V : ι → Set (EuclideanSpace ℝ (Fin 3))}
    (h : IsBallMove Skein.halfPlaneOrientation W A V) :
    ∃ (φ : EuclideanSpace ℝ (Fin 3) → EuclideanHalfSpace 2 × ℝ) (r : ℝ)
      (W' : ι → FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n),
      0 < r ∧ r ≤ 1 / 32 ∧
      IsOrientedBall (thickenedOrientation Skein.halfPlaneOrientation) φ ∧
      (∀ z ∈ standardBall,
        cubeCoord (φ z) = (1 / 2 + r * z 2, 1 / 2 - r * z 1, 1 / 4 + r * z 0)) ∧
      (∀ i, (W i).Isotopic (W' i)) ∧
      (∀ i, (W' i).HasPicture φ standardBall (A i) (V i) fun _ => ∅) ∧
      ∀ i j, AgreeOutside (φ '' standardBall) (W' i) (W' j) := by
  obtain ⟨φ₀, hφ₀, hpic₀, hagree₀⟩ := h
  obtain ⟨φ, hφ, hinj, heq⟩ := hφ₀.exists_injective
  have hpic : ∀ i, (W i).HasPicture φ standardBall (A i) (V i) fun _ => ∅ := fun i =>
    (hpic₀ i).congr uniqueMDiffOn_standardBall (hφ₀.1.mdifferentiable (by simp))
      (hφ.1.mdifferentiable (by simp)) heq
  have hagree : ∀ i j, AgreeOutside (φ '' standardBall) (W i) (W j) := fun i j => by
    rw [show φ '' standardBall = φ₀ '' standardBall from image_congr heq]
    exact hagree₀ i j
  -- the ball read in the chart of the interior
  set χ := HalfPlaneBand.halfPlaneBall
  have hχ : IsOrientedBall (thickenedOrientation Skein.halfPlaneOrientation) χ :=
    HalfPlaneBand.isOrientedBall_halfPlaneBall
  have hχinj : Injective χ := HalfPlaneBand.injective_halfPlaneBall
  have hpos : ∀ {f : E3 → EuclideanHalfSpace 2 × ℝ},
      IsOrientedBall (thickenedOrientation Skein.halfPlaneOrientation) f →
      ∀ z, 0 < (f z).1.1 0 := fun {f} hf z => by
    refine lt_of_le_of_ne (_root_.id (f z).1.2) fun hcon => ?_
    refine Set.disjoint_left.1 (Skein.IsOrientedBall.disjoint_boundary hf) (mem_range_self z) ?_
    rw [ModelWithCorners.boundary_of_boundaryless_right]
    exact ⟨(Manifold.mem_boundary_euclideanHalfSpace_iff _).2 hcon.symm, trivial⟩
  let θ : E3 → E3 := fun z => invFunOn χ univ (φ z)
  have hrange : ∀ z, φ z ∈ range χ := fun z => mem_range_halfPlaneBall (hpos hφ z)
  have hχθ : ∀ z, χ (θ z) = φ z := fun z => by
    obtain ⟨y, hy⟩ := hrange z
    simp only [θ, ← hy, hχinj.injOn.leftInvOn_invFunOn (mem_univ y)]
  have hθ : ContDiff ℝ ∞ θ := contMDiff_iff_contDiff.1
    (((CoreTube.contMDiffOn_invFunOn_of_preserves hχ.1 hχinj hχ.2.1).comp_contMDiff hφ.1 hrange))
  have hθdet : ∀ z, 0 < (fderiv ℝ θ z).det := fun z => by
    have h1 := (CoreTube.preservesAt_iff_det_pos hχ.1 hχinj hχ.2.1 hφ.1.contMDiffAt (hrange z)).1 (hφ.2.1 z)
    have h2 : (fun j => fderiv ℝ θ z (EuclideanSpace.single j (1 : ℝ))) =
        ⇑(fderiv ℝ θ z : E3 →ₗ[ℝ] E3) ∘ ⇑(EuclideanSpace.basisFun (Fin 3) ℝ).toBasis := by
      funext j
      simp
    rw [show (fun j => fderiv ℝ (invFunOn χ univ ∘ φ) z (EuclideanSpace.single j (1 : ℝ))) = _
      from h2, Module.Basis.det_comp, Module.Basis.det_self, mul_one] at h1
    exact h1
  obtain ⟨ρ₁, hρ₁, -, C₁, φ₁, hφ₁, he₁⟩ :=
    exists_isIsotopy_eq_germ3 isOpen_univ (mem_univ _) hθ.contDiffOn (hθdet 0)
  obtain ⟨ρ₂, hρ₂, hρ₂sub, C₂, φ₂, hφ₂, he₂⟩ :=
    exists_isIsotopy_eq_germ3 isOpen_standardBallDomain (fun k => by simp)
      contDiffOn_standardBallCoord det_fderiv_standardBallCoord_pos
  set r : ℝ := min (min ρ₁ ρ₂ / 6) (1 / 32) with hrdef
  have hr : 0 < r := lt_min (by positivity) (by norm_num)
  obtain ⟨C₃, φ₃, hφ₃, -, he₃⟩ :=
    (CompactFamily.isLocalised_add_clm (ℓ := (0 : E3 →L[ℝ] ℝ))
      ((r - 1) • ContinuousLinearMap.id ℝ E3) (κ := r - 1) (by simpa using hr)
      (fun x => by simp) fun _ _ => rfl) 6
  -- the two steps
  have hchange : ∀ {C : Set E3} {ψ : ℝ → E3 → E3} {f : E3 → EuclideanHalfSpace 2 × ℝ},
      CompactFamily.IsIsotopy C ψ → Injective f →
      IsOrientedBall (thickenedOrientation Skein.halfPlaneOrientation) f →
      ∃ Ξ : ℝ → (EuclideanHalfSpace 2 × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯
          (EuclideanHalfSpace 2 × ℝ),
        ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
          (fun p : ℝ × EuclideanHalfSpace 2 × ℝ => Ξ p.1 p.2) ∧
        (∀ x, Ξ 0 x = x) ∧ (∀ s z, Ξ s (f z) = f (ψ s z)) ∧
        ∀ s, ∀ x : EuclideanHalfSpace 2 × ℝ, x.1 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) →
          Ξ s x = x := by
    intro C ψ f hψ hfi hf
    have hsm : ∀ {k : ℝ → E3 → E3}, ContDiff ℝ ∞ (fun q : ℝ × E3 => k q.1 q.2) →
        ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E3)) 𝓘(ℝ, E3) ∞ fun p : ℝ × E3 => k p.1 p.2 := by
      intro k hk
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact hk.contMDiff
    obtain ⟨Ξ, h1, h2, h3, h4⟩ := Manifold.exists_diffeomorph_family_implant hfi
      (isLocalDiffeomorph_of_preserves hf.1 hf.2.1) hψ.isCompact (hsm hψ.contDiff)
      (hsm hψ.inverse.contDiff) (fun s => Function.rightInverse_invFun (hψ.bijective s).2)
      (fun s => Function.leftInverse_invFun (hψ.bijective s).1) hψ.zero hψ.eq_self
    refine ⟨Ξ, h1, h2, h3, fun s x hx => h4 s x ?_⟩
    rintro ⟨z, -, rfl⟩
    exact (hpos hf z).ne' ((Manifold.mem_boundary_euclideanHalfSpace_iff _).1 hx)
  obtain ⟨Ξa, hXa, hXa0, hXaq, hXafix⟩ := hchange hφ₃ hinj hφ
  obtain ⟨Ξb, hXb, hXb0, hXbq, hXbfix⟩ := hchange (hφ₂.comp hφ₁.inverse) hχinj hχ
  let Ψ : ℝ → (EuclideanHalfSpace 2 × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯
      (EuclideanHalfSpace 2 × ℝ) := fun s => (Ξa s).trans (Ξb s)
  have hΨ : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
      fun p : ℝ × EuclideanHalfSpace 2 × ℝ => Ψ p.1 p.2 :=
    hXb.comp (contMDiff_fst.prodMk hXa)
  have hΨ0 : ∀ x, Ψ 0 x = x := fun x => by simp [Ψ, hXa0, hXb0]
  have hnorm : ∀ z ∈ standardBall, ‖z‖ ≤ 6 := fun z hz => norm_le_six_of_mem_standardBall hz
  have hrz : ∀ z ∈ standardBall, ‖r • z‖ ≤ min ρ₁ ρ₂ := fun z hz => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    calc r * ‖z‖ ≤ min ρ₁ ρ₂ / 6 * 6 :=
          mul_le_mul (min_le_left _ _) (hnorm z hz) (norm_nonneg _) (by positivity)
      _ = min ρ₁ ρ₂ := by ring
  have hΨ1 : ∀ z ∈ standardBall, Ψ 1 (φ z) = χ (standardBallCoord (r • z)) := fun z hz => by
    show Ξb 1 (Ξa 1 (φ z)) = _
    rw [hXaq, he₃ z (hnorm z hz)]
    simp only [show z + ((r - 1) • ContinuousLinearMap.id ℝ E3) z = r • z by simp [sub_smul]]
    rw [← hχθ, hXbq, ← he₁ _ ((hrz z hz).trans (min_le_left _ _)),
      Function.leftInverse_invFun (hφ₁.bijective 1).1,
      he₂ _ ((hrz z hz).trans (min_le_right _ _))]
  obtain ⟨W', hW'⟩ := exists_isotopic_family W hΨ hΨ0 fun s => respectsWalls_of_fix
    ((Ψ s).mdifferentiable (by simp))
    fun x hx => by simp [Ψ, hXafix s x hx, hXbfix s x hx]
  have hΨpres := Manifold.Orientation.preserves_of_diffeomorph_family
    (thickenedOrientation Skein.halfPlaneOrientation) Ψ hΨ (Diffeomorph.ext hΨ0) 1
  refine ⟨Ψ 1 ∘ φ, r, W', hr, min_le_right _ _,
    ⟨(Ψ 1).contMDiff.comp hφ.1, fun z => (hΨpres _).comp (hφ.2.1 z)
      ((Ψ 1).mdifferentiable (by simp) _) (hφ.1.mdifferentiable (by simp) _),
      ((Ψ 1).injective.comp hinj).injOn⟩, fun z hz => ?_, fun i => (hW' i).1, fun i => ?_,
    fun i j => ?_⟩
  · rw [comp_apply, hΨ1 z hz, cubeCoord_halfPlaneBall_standardBallCoord
      (hρ₂sub (mem_closedBall_zero_iff.2 ((hrz z hz).trans (min_le_right _ _))))]
    simp
  · exact (hpic i).image (Ψ 1) (hφ.1.mdifferentiable (by simp)) (hW' i).2.1 (hW' i).2.2.1
      (hW' i).2.2.2
  · rw [image_comp]
    exact (hagree i j).image (Ψ 1) (hW' i).2.1 (hW' i).2.2.1 (hW' i).2.2.2 (hW' j).2.1
      (hW' j).2.2.1 (hW' j).2.2.2

end Skein.FramedWeb
