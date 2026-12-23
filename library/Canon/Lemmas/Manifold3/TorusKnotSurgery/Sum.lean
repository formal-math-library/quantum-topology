/-
The reducible surgery on a torus knot is a connected sum of surgeries on the unknot.
-/
import Canon.Knot.Framing
import Canon.Knot.Standard
import Canon.Lemmas.Knot.SphereLinkingNumber
import Canon.Lemmas.Knot.TubeAmbientSphere
import Canon.Lemmas.Knot.TubeFraming
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold3.ConnectedSum.MapsInto
import Canon.Lemmas.Manifold3.OrientedSurgeryTwist
import Canon.Lemmas.Manifold3.SurgeryTubeChange
import Canon.Lemmas.Manifold3.TorusKnotSurgery.SumSide
import Canon.Lemmas.Manifold3.UnitFramedBracket
import Canon.Lemmas.Surgery.UnknotSurgery

/-!
# The reducible surgery on a torus knot

Surgery on `T(s, r)` of coefficient `r s` in a zero-framed tube is surgery along the slope of the
orbits.  It is covered by two overlapping pieces, each a copy of a surgery on the unknot minus a
point: one around the exceptional fibre `b = 0`, with the coefficient `r / s`, and one around the
fibre `a = 0`, with the coefficient `s / r`, which is the first read through the exchange of the
two coordinates.

## Main results

* `Manifold3.TorusKnotSum.exists_summandModel`, `Manifold3.TorusKnotSum.isConnectedSum_of_sides`:
  the pieces, which other reducible surgeries use.
* `Manifold3.TorusKnotSum.exists_isConnectedSum`.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff
open Metric Manifold3.WeightedAction Knot

noncomputable section

namespace Manifold3.TorusKnotSum

/-! ### The exchange of the coordinates -/

/-- The exchange `(a, b) ↦ (b, a)` of the coordinates of the sphere. -/
def swapSphere (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Manifold.sphereEquiv Manifold.swapPairs x

/-- The exchange swaps the two coordinates. -/
theorem swapSphere_apply (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    fstCoord (swapSphere x) = sndCoord x ∧ sndCoord (swapSphere x) = fstCoord x := by
  constructor <;> apply Complex.ext <;>
    simp [swapSphere, fstCoord, sndCoord, Manifold.coe_sphereEquiv, Manifold.swapPairs_apply]

/-- Exchanging the coordinates twice is the identity. -/
theorem swapSphere_swapSphere (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    swapSphere (swapSphere x) = x :=
  ext_coord (by rw [(swapSphere_apply _).1, (swapSphere_apply x).2])
    (by rw [(swapSphere_apply _).2, (swapSphere_apply x).1])

/-- The half turn applied twice is the identity. -/
theorem halfTurnSphere_halfTurnSphere (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    halfTurnSphere (halfTurnSphere x) = x :=
  ext_coord (by rw [(halfTurnSphere_apply _).1, (halfTurnSphere_apply x).1, neg_neg])
    (by rw [(halfTurnSphere_apply _).2, (halfTurnSphere_apply x).2])

/-- Exchanging the two pairs of coordinates has determinant `1`. -/
theorem det_swapPairs : LinearMap.det (Manifold.swapPairs.toLinearEquiv :
    EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) = 1 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis]
  have h : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (Manifold.swapPairs.toLinearEquiv :
        EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) =
      !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix_apply, Manifold.swapPairs_apply]
  rw [h, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove, Matrix.submatrix]

/-- An isometry of `ℝ⁴` of determinant `1` is an oriented local diffeomorphism of the sphere. -/
theorem regular_sphereEquiv
    {A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)}
    (hA : LinearMap.det (A.toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) = 1)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (Manifold.sphereEquiv A) x ∧
      (Manifold.sphereOrientation 3).PreservesAt (Manifold.sphereOrientation 3)
        (Manifold.sphereEquiv A) x := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have h : ∀ B : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4),
      ContMDiff (𝓡 3) (𝓡 3) ∞ (Manifold.sphereEquiv B) := fun B =>
    (Manifold.contMDiff_sphereEquiv B).of_le le_top
  exact ⟨(⟨Manifold.sphereEquiv A, h A, h A.symm⟩ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
      ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1).isLocalDiffeomorph x,
    (Manifold.preserves_sphereEquiv_iff 3 A).2 (by rw [hA]; exact one_pos) x⟩

/-- The reflection carries each orientation of space to its opposite. -/
theorem preservesAt_reflectFirst
    (oE : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 3))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))))) (x : EuclideanSpace ℝ (Fin 3)) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (-oE)).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) oE) reflectFirst x := by
  refine ⟨reflectFirst.toLinearEquiv, fun v => ?_, ?_⟩
  · rw [mfderiv_eq_fderiv]
    exact (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => L v)
      (reflectFirst.toContinuousLinearEquiv.fderiv (x := x))).symm
  · have h1 : _root_.Orientation.map (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))))
        reflectFirst.toLinearEquiv (-oE) = - -oE :=
      (_root_.Orientation.map_eq_neg_iff_det_neg (-oE) _ (by simp)).mpr
        (by rw [det_reflectFirst]; norm_num)
    exact (Manifold.Orientation.reindex_finCongr_self _ _).trans (h1.trans (neg_neg oE))

/-- The direction of the inverse is the inverse of the direction. -/
theorem dir_inv (z : ℂ) : dir z⁻¹ = (dir z)⁻¹ := by
  rw [dir, dir, inv_div, norm_inv, Complex.ofReal_inv, div_inv_eq_mul, inv_mul_eq_div]

variable {u v r s : ℤ}

/-- The exchange inverts the orbit coordinate and exchanges the parameters. -/
theorem swapSphere_point {f ζ : ℂ} (hf : f ≠ 0) (hζ : ζ ≠ 0) :
    swapSphere (point v u s r f ζ) = point u v r s f ζ⁻¹ := by
  have hA : dir f ^ s * dir ζ ^ (-u) ≠ 0 :=
    mul_ne_zero (zpow_ne_zero _ (dir_ne_zero hf)) (zpow_ne_zero _ (dir_ne_zero hζ))
  obtain ⟨c, hc, e1, e2⟩ := exists_coord_ofPair
    (b := (‖ζ‖ : ℂ) * (dir f ^ r * dir ζ ^ v)) (Or.inl hA)
  symm
  rw [point]
  refine ofPair_eq_of_coord (mul_pos hc (norm_pos_iff.2 hζ)) ?_ ?_
  · rw [(swapSphere_apply _).1, point, e2, dir_inv, inv_zpow, ← zpow_neg, neg_neg]
    push_cast
    ring
  · rw [(swapSphere_apply _).2, point, e1, dir_inv, inv_zpow, ← zpow_neg, norm_inv,
      Complex.ofReal_inv]
    have := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hζ)
    push_cast
    field_simp

/-- The complement of the great circle consists of the points with nonzero second coordinate. -/
theorem mem_complement_greatCircle (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    x ∈ SphereTube.greatCircle.complement ↔ sndCoord x ≠ 0 := by
  rw [Knot.Link.mem_complement]
  refine ⟨fun h hx => h 0 _ (tubeMap_arg_fstCoord hx), fun hx i t e => hx ?_⟩
  rw [← e]
  exact (sndCoord_tubeMap_eq_zero_iff t 0).2 rfl

/-! ### The surgeries on the unknot -/

/-- **The model of a summand.**  A surgery of coefficient `r / s` along the tube of the great
circle is the model sphere off its exceptional fibre. -/
theorem exists_summandModel (huv : u * r + v * s = 1)
    {A : Type*} [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) A]
    [IsManifold (𝓡 3) ∞ A] [T2Space A] {oA : Manifold.Orientation (𝓡 3) A}
    {g₀ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → A} {k : ℝ × ℂ → A}
    (hg₀ : ∀ y ∈ SphereTube.greatCircle.complement, ContMDiffAt (𝓡 3) (𝓡 3) ∞ g₀ y ∧
      (Manifold.sphereOrientation 3).PreservesAt oA g₀ y)
    (hg₀i : InjOn g₀ (SphereTube.greatCircle.complement : Set _))
    (hks : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ k)
    (hko : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).Preserves oA k)
    (hc : ∀ m, (∃ y ∈ SphereTube.greatCircle.complement, g₀ y = m) ∨ ∃ t, k (t, 0) = m)
    (hgl : ∀ t a θ : ℝ, g₀ (SphereTube.tube 0 0 ((s : ℝ) * θ + (u : ℝ) * t,
      Complex.exp ((a : ℂ) + (((r : ℝ) * θ + ((-v : ℤ) : ℝ) * t : ℝ) : ℂ) * Complex.I))) =
        k (t, Complex.exp ((a : ℂ) + (θ : ℂ) * Complex.I)))
    (hki : ∀ t t' : ℝ, k (t, 0) = k (t', 0) → ∃ m : ℤ, t - t' = m * (2 * Real.pi))
    (hav : ∀ t, ∀ y ∈ SphereTube.greatCircle.complement, g₀ y ≠ k (t, 0)) :
    ∃ LA : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → A,
      (∀ x ∈ axisDomain, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ LA x ∧
        (Manifold.sphereOrientation 3).PreservesAt oA LA x) ∧
      InjOn LA axisDomain ∧
      (∀ y₀, sndCoord y₀ = 0 → ∀ᶠ y in 𝓝 y₀, sndCoord y ≠ 0 →
        LA (planePoint ((1 + orbitCoord r s y) / (1 - orbitCoord r s y)) (fibreCoord u v y)) =
          g₀ (swapSphere y)) ∧
      (∀ y, sndCoord y = 0 → IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (g₀ ∘ swapSphere) y ∧
        (Manifold.sphereOrientation 3).PreservesAt oA (g₀ ∘ swapSphere) y) ∧
      InjOn (g₀ ∘ swapSphere) {y | sndCoord y = 0} ∧
      (∀ x ∈ axisDomain, ∀ y, sndCoord y = 0 → LA x ≠ g₀ (swapSphere y)) ∧
      ∀ a, (∃ x ∈ axisDomain, LA x = a) ∨ ∃ y, sndCoord y = 0 ∧ g₀ (swapSphere y) = a := by
  have hσ : ∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ swapSphere x ∧
      (Manifold.sphereOrientation 3).PreservesAt (Manifold.sphereOrientation 3) swapSphere x :=
    regular_sphereEquiv det_swapPairs
  have hmem : ∀ y, fstCoord y ≠ 0 → swapSphere y ∈ SphereTube.greatCircle.complement := fun y hy =>
    (mem_complement_greatCircle _).2 (by rwa [(swapSphere_apply y).2])
  have hgA : ∀ y, fstCoord y ≠ 0 → ContMDiffAt (𝓡 3) (𝓡 3) ∞ (g₀ ∘ swapSphere) y ∧
      (Manifold.sphereOrientation 3).PreservesAt oA (g₀ ∘ swapSphere) y := fun y hy =>
    ⟨(hg₀ _ (hmem y hy)).1.comp y (hσ y).1.contMDiffAt, (hg₀ _ (hmem y hy)).2.comp (hσ y).2
      ((hg₀ _ (hmem y hy)).1.mdifferentiableAt (by simp))
      ((hσ y).1.contMDiffAt.mdifferentiableAt (by simp))⟩
  have hgAi : InjOn (g₀ ∘ swapSphere) {y | fstCoord y ≠ 0} := fun y hy y' hy' e => by
    rw [← swapSphere_swapSphere y, hg₀i (hmem y hy) (hmem y' hy') e, swapSphere_swapSphere]
  obtain ⟨LA, hL₁, hL₂, hL₃, hL₄, hL₅⟩ := exists_axisModel (k := k) huv hgA hgAi hks hko
    (fun m => by
      rcases hc m with ⟨y, hy, rfl⟩ | h
      · exact Or.inl ⟨swapSphere y, by
          rw [(swapSphere_apply y).1]; exact (mem_complement_greatCircle y).1 hy,
          congrArg g₀ (swapSphere_swapSphere y)⟩
      · exact Or.inr h)
    (fun t a θ => by
      refine Eq.trans (congrArg g₀ ?_) (hgl t a θ)
      set T : ℝ := (s : ℝ) * θ + (u : ℝ) * t with hT
      set w : ℂ := Complex.exp ((a : ℂ) + (((r : ℝ) * θ + ((-v : ℤ) : ℝ) * t : ℝ) : ℂ) *
        Complex.I) with hw
      show swapSphere _ = Knot.SphereTube.tubeMap 0 (T, w)
      have hρ : 0 < (Knot.SphereTube.rho (T, w))⁻¹ := inv_pos.2 (Knot.SphereTube.rho_pos _)
      rw [← swapSphere_swapSphere (Knot.SphereTube.tubeMap 0 (T, w))]
      refine congrArg swapSphere ?_
      rw [point]
      refine ofPair_eq_of_coord (mul_pos hρ (Real.exp_pos a)) ?_ ?_
      · rw [(swapSphere_apply _).1, sndCoord_tubeMap, dir_exp_mul_I_zpow, dir_exp_add_mul_I,
          ← Complex.exp_int_mul, ← Complex.exp_add, hw]
        push_cast
        rw [Complex.exp_add, mul_assoc]
        congr 3
        ring
      · rw [(swapSphere_apply _).2, fstCoord_tubeMap, dir_exp_mul_I_zpow, dir_exp_add_mul_I,
          ← Complex.exp_int_mul, ← Complex.exp_add, Complex.norm_exp, hT]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
        rw [Real.exp_neg]
        push_cast
        rw [mul_assoc, ← mul_assoc (Complex.exp (a : ℂ)) (Complex.exp (a : ℂ))⁻¹,
          mul_inv_cancel₀ (Complex.exp_ne_zero _), one_mul]
        congr 2
        ring)
    hki (fun t y hy => hav t _ (hmem y hy))
  refine ⟨LA, hL₁, hL₂, hL₃, fun y hy => ?_,
    hgAi.mono fun y hy => fstCoord_ne_zero_of_sndCoord hy, hL₄, hL₅⟩
  have hne := fstCoord_ne_zero_of_sndCoord hy
  refine ⟨Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint ?_
    (SurgeryData.bijective_mfderiv_of_preservesAt (hgA y hne).2), (hgA y hne).2⟩
  filter_upwards [(isOpen_ne_fun continuous_fstCoord continuous_const).mem_nhds hne] with z hz
    using (hgA z hz).1

/-- **A summand.**  Along a zero-framed tube of the unknot there is a surgery of coefficient
`r / s` which is the model sphere off its exceptional fibre. -/
theorem exists_summand (huv : u * r + v * s = 1)
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hL : L = SphereTube.greatCircle) (U : Tube L)
    (hU : ∀ i, (U.corePair i).sphereLinkingNumber 0 1 = 0)
    (hU' : U.PreservesOrientation (Manifold.sphereOrientation 3)) :
    ∃ (A : Type) (_ : TopologicalSpace A) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) A)
      (_ : IsManifold (𝓡 3) ∞ A) (oA : Manifold.Orientation (𝓡 3) A)
      (LA gA : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → A),
      IsOrientedDehnSurgery (Manifold.sphereOrientation 3) U ![r] ![s] oA ∧
      (∀ x ∈ axisDomain, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ LA x ∧
        (Manifold.sphereOrientation 3).PreservesAt oA LA x) ∧
      InjOn LA axisDomain ∧
      (∀ y₀, sndCoord y₀ = 0 → ∀ᶠ y in 𝓝 y₀, sndCoord y ≠ 0 →
        LA (planePoint ((1 + orbitCoord r s y) / (1 - orbitCoord r s y)) (fibreCoord u v y)) =
          gA y) ∧
      (∀ y, sndCoord y = 0 → IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ gA y ∧
        (Manifold.sphereOrientation 3).PreservesAt oA gA y) ∧
      InjOn gA {y | sndCoord y = 0} ∧
      (∀ x ∈ axisDomain, ∀ y, sndCoord y = 0 → LA x ≠ gA y) ∧
      ∀ a, (∃ x ∈ axisDomain, LA x = a) ∨ ∃ y, sndCoord y = 0 ∧ gA y = a := by
  subst hL
  have hv : ∀ x : ℤ, (![x] : Fin 1 → ℤ) = fun _ => x := fun x => funext fun i => by
    rw [Subsingleton.elim i 0, Matrix.cons_val_zero]
  have hdet : ∀ i : Fin 1, (fun _ => u : Fin 1 → ℤ) i * (fun _ => r : Fin 1 → ℤ) i -
      (fun _ => s : Fin 1 → ℤ) i * (fun _ => -v : Fin 1 → ℤ) i = 1 := fun _ => by linarith
  obtain ⟨oA, e, f, he, hes, heo, hfs, hfo, hcov, hglue⟩ :=
    exists_surgery_data U (fun _ => r) (fun _ => s) (fun _ => -v) (fun _ => u) hdet
      (Manifold.sphereOrientation 3) hU'
  have hsurg : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) U (fun _ => r) (fun _ => s)
      oA := ⟨inferInstance, hU', e, f, _, _, he, hes, heo, hfs, hfo, hcov, hdet, hglue⟩
  obtain ⟨Φ, hΦ, hTT⟩ := (SphereTube.tube 0).exists_diffeomorph_of_sphereLinkingNumber_eq U
    (SphereTube.preservesOrientation_tube 0) hU' fun i => by
      rw [hU i, Subsingleton.elim i 0, SphereTube.sphereLinkingNumber_corePair_tube]
  obtain ⟨g₀, k, hg₀, hg₀i, hks, hko, hc, hgl, hki, hav⟩ :=
    (hsurg.of_eqOn_closedBall (SphereTube.preservesOrientation_tube 0) Φ hΦ hTT).exists_data_of_det
      hdet
  have : T2Space _ := hsurg.1
  obtain ⟨LA, hLA⟩ := exists_summandModel huv hg₀ hg₀i (hks 0) (hko 0)
    (fun m => (hc m).imp_right fun ⟨i, t, ht⟩ => ⟨t, by rwa [Subsingleton.elim i 0] at ht⟩)
    (fun t a θ => hgl 0 t a θ) (fun t t' e => (hki 0 0 t t' 0 0 e).2.2) (hav 0)
  refine ⟨_, inferInstance, inferInstance, inferInstance, oA, LA, g₀ ∘ swapSphere, ?_, hLA⟩
  rw [hv, hv]
  exact hsurg

/-! ### The connected sum -/

/-- The half turn preserves the knot domain. -/
theorem halfTurnSphere_mem_knotDomain {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : x ∈ knotDomain) : halfTurnSphere x ∈ knotDomain := by
  obtain ⟨e1, e2⟩ := halfTurnSphere_apply x
  rw [knotDomain, mem_ofPred_eq, e1, e2, Ne, Ne, neg_inj, neg_eq_iff_eq_neg]
  exact hx.symm

/-- The exchange carries the model of the knot to the one with the parameters exchanged. -/
theorem knotModel_halfTurn {M : Type*} {g LM : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    (hL : ∀ x ∈ knotDomain, sndCoord x ≠ 0 →
      LM x = g (point u v r s (sndCoord x) ((planeCoord x - 1) / (planeCoord x + 1))))
    {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : x ∈ knotDomain) (hx0 : sndCoord x ≠ 0) :
    LM (halfTurnSphere x) =
      g (swapSphere (point v u s r (sndCoord x) ((planeCoord x - 1) / (planeCoord x + 1)))) := by
  obtain ⟨e1, e2⟩ := halfTurnSphere_apply x
  obtain ⟨w1, w2⟩ := (mem_knotDomain_iff hx0).1 hx
  have d1 : planeCoord x - 1 ≠ 0 := sub_ne_zero.2 w1
  have d2 : planeCoord x + 1 ≠ 0 := fun h0 => w2 (eq_neg_of_add_eq_zero_left h0)
  have hω : planeCoord (halfTurnSphere x) = -planeCoord x := by
    rw [planeCoord, planeCoord, e1, e2, neg_div]
  rw [hL _ (halfTurnSphere_mem_knotDomain hx) (by rwa [e2]), hω, e2,
    swapSphere_point hx0 (div_ne_zero d1 d2), inv_div]
  congr 2
  rw [← neg_div_neg_eq (-planeCoord x - 1)]
  ring_nf

/-- An oriented model of a summand read in the chart at the pole. -/
theorem preserves_comp_poleChart
    {oE : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 3))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))))}
    (hoE : (Manifold.Orientation.ofModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) oE).Preserves
      (Manifold.sphereOrientation 3) poleChart)
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] {oN : Manifold.Orientation (𝓡 3) N}
    {L : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N}
    (hN : ∀ x ∈ axisDomain, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ L x ∧
      (Manifold.sphereOrientation 3).PreservesAt oN L x) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) oE).Preserves oN
      (L ∘ poleChart) := fun x =>
  (hN _ (poleChart_mem_axisDomain x)).2.comp (hoE x)
    ((hN _ (poleChart_mem_axisDomain x)).1.contMDiffAt.mdifferentiableAt (by simp))
    ((isLocalDiffeomorph_poleChart x).contMDiffAt.mdifferentiableAt (by simp))

/-- **Two sides give a connected sum.**  The model of the middle is covered by the halves of
latitude above `-1 / 4` and below `1 / 4`, each completed by its exceptional part. -/
theorem isConnectedSum_of_sides
    {A : Type*} [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) A]
    [IsManifold (𝓡 3) ∞ A] {oA : Manifold.Orientation (𝓡 3) A}
    {B : Type*} [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) B]
    [IsManifold (𝓡 3) ∞ B] {oB : Manifold.Orientation (𝓡 3) B}
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
    {LA : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → A}
    {LB : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → B}
    {LM : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} {SA SB : Set M} {jA : A → M} {jB : B → M}
    (a₁ : ∀ x ∈ axisDomain, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ LA x ∧
      (Manifold.sphereOrientation 3).PreservesAt oA LA x) (a₂ : InjOn LA axisDomain)
    (b₁ : ∀ x ∈ axisDomain, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ LB x ∧
      (Manifold.sphereOrientation 3).PreservesAt oB LB x) (b₂ : InjOn LB axisDomain)
    (hLM : InjOn LM knotDomain)
    (jA₁ : ∀ a, a ≠ LA (poleChart 0) →
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ jA a ∧ oA.PreservesAt oM jA a)
    (jA₂ : InjOn jA {LA (poleChart 0)}ᶜ)
    (jA₃ : jA '' {LA (poleChart 0)}ᶜ = LM '' {x | x ∈ knotDomain ∧ -(1 / 4) < lat x} ∪ SA)
    (jA₄ : ∀ v : EuclideanSpace ℝ (Fin 3), v ≠ 0 → jA (LA (poleChart v)) = LM (bandPoint v))
    (jB₁ : ∀ b, b ≠ LB (poleChart 0) →
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ jB b ∧ oB.PreservesAt oM jB b)
    (jB₂ : InjOn jB {LB (poleChart 0)}ᶜ)
    (jB₃ : jB '' {LB (poleChart 0)}ᶜ =
      (LM ∘ halfTurnSphere) '' {x | x ∈ knotDomain ∧ -(1 / 4) < lat x} ∪ SB)
    (jB₄ : ∀ v : EuclideanSpace ℝ (Fin 3), v ≠ 0 →
      jB (LB (poleChart v)) = LM (halfTurnSphere (bandPoint v)))
    (hSA : ∀ x ∈ knotDomain, LM x ∉ SA) (hSB : ∀ x ∈ knotDomain, LM x ∉ SB)
    (hS : Disjoint SA SB)
    (hcov : ∀ m, (∃ x ∈ knotDomain, LM x = m) ∨ m ∈ SA ∨ m ∈ SB) :
    IsConnectedSum oA oB oM := by
  obtain ⟨hiA, hiA'⟩ := isLocalDiffeomorph_comp_poleChart a₁ a₂
  obtain ⟨hiB, hiB'⟩ := isLocalDiffeomorph_comp_poleChart b₁ b₂
  obtain ⟨oE, hoE⟩ := Manifold.Orientation.exists_ofModel_preserves (by simp)
    isLocalDiffeomorph_poleChart (Manifold.sphereOrientation 3)
  refine isConnectedSum_iff_mapsInto.2 ⟨LA ∘ poleChart,
    LB ∘ poleChart ∘ reflectFirst, jA, jB, hiA, hiA', fun x => ?_,
    hiB'.comp reflectFirst.injective, ⟨oE, preserves_comp_poleChart hoE a₁, fun x => ?_⟩,
    fun x => (jA₁ x.1 x.2).1, jA₂, fun y => (jB₁ y.1 ?_).1, ?_, fun x hx => (jA₁ x hx).2,
    fun y hy => (jB₁ y ?_).2, ?_, ?_, fun x hx => ?_⟩
  · exact (reflectFirst.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph x).comp
      (K := 𝓡 3) (P := B) (hiB _)
  · refine Manifold.Orientation.preservesAt_neg_left_iff.1 ?_
    rw [Manifold.Orientation.neg_ofModel]
    exact (preserves_comp_poleChart hoE b₁ (reflectFirst x)).comp (preservesAt_reflectFirst oE x)
      ((hiB _).contMDiffAt.mdifferentiableAt (by simp))
      (reflectFirst.toContinuousLinearEquiv.differentiableAt.mdifferentiableAt)
  · simpa [Function.comp_apply] using y.2
  · simpa [Function.comp_apply] using jB₂
  · simpa [Function.comp_apply] using hy
  · rw [show (LB ∘ poleChart ∘ reflectFirst) 0 = LB (poleChart 0) by simp,
      show (LA ∘ poleChart) 0 = LA (poleChart 0) from rfl, jA₃, jB₃]
    refine eq_univ_of_forall fun m => ?_
    rcases hcov m with ⟨x, hx, rfl⟩ | h | h
    · by_cases hl : -(1 / 4) < lat x
      · exact Or.inl (Or.inl ⟨x, ⟨hx, hl⟩, rfl⟩)
      · refine Or.inr (Or.inl ⟨halfTurnSphere x, ⟨halfTurnSphere_mem_knotDomain hx, ?_⟩,
          congrArg LM (halfTurnSphere_halfTurnSphere x)⟩)
        rw [lat_eq_re, (halfTurnSphere_apply x).1, Complex.neg_re, ← lat_eq_re]
        linarith
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inr h)
  · rw [show (LB ∘ poleChart ∘ reflectFirst) 0 = LB (poleChart 0) by simp,
      show (LA ∘ poleChart) 0 = LA (poleChart 0) from rfl, jA₃, jB₃]
    ext m
    constructor
    · rintro ⟨h1, h2⟩
      rcases h1 with ⟨x, ⟨hx, hl⟩, rfl⟩ | h1 <;>
        rcases h2 with ⟨x', ⟨hx', hl'⟩, e⟩ | h2
      · have ex := hLM (halfTurnSphere_mem_knotDomain hx') hx e
        have hl2 : lat x < 1 / 4 := by
          rw [← ex, lat_eq_re, (halfTurnSphere_apply x').1, Complex.neg_re, ← lat_eq_re]
          linarith
        obtain ⟨hb, hb0⟩ := bandPoint_bandCoord (x := x) (abs_lt.2 ⟨hl, hl2⟩)
        refine ⟨LA (poleChart (bandCoord x)), ⟨_, hb0, rfl⟩, ?_⟩
        rw [jA₄ _ hb0, hb]
      · exact absurd h2 (hSB x hx)
      · exact absurd (show LM (halfTurnSphere x') ∈ SA by rwa [Function.comp_apply.symm.trans e])
          (hSA _ (halfTurnSphere_mem_knotDomain hx'))
      · exact (disjoint_left.1 hS h1 h2).elim
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      have hw' : w ≠ 0 := hw
      obtain ⟨h1, h2⟩ := bandLat_mem (norm_pos_iff.2 hw')
      have hl := (lat_bandPoint hw').1
      have hmem : bandPoint w ∈ knotDomain :=
        mem_knotDomain_of_lat (mem_axisDomain_of_lat_lt (by rw [hl]; linarith))
          (by rw [hl]; exact h1)
      refine ⟨Or.inl ⟨bandPoint w, ⟨hmem, by rw [hl]; exact h1⟩, (jA₄ w hw').symm⟩,
        Or.inl ⟨halfTurnSphere (bandPoint w), ⟨halfTurnSphere_mem_knotDomain hmem, ?_⟩, ?_⟩⟩
      · rw [lat_eq_re, (halfTurnSphere_apply _).1, Complex.neg_re, ← lat_eq_re, hl]
        linarith
      · simp only [Function.comp_apply, halfTurnSphere_halfTurnSphere]
        exact (jA₄ w hw').symm
  · have hne : reflectFirst (EuclideanGeometry.inversion 0 1 x) ≠ 0 := by
      simpa [EuclideanGeometry.inversion_eq_center'] using hx
    simp only [Function.comp_apply]
    rw [jA₄ x hx, jB₄ _ hne, halfTurnSphere_bandPoint hx]

/-- **The reducible surgery.**  The surgery of coefficient `r s` in a zero-framed tube of `T(s, r)`
is a connected sum of surgeries of coefficient `r / s` and `s / r` on the unknot. -/
theorem exists_isConnectedSum (h : Int.gcd s r = 1) (T : Tube (Knot.torusKnot s r h))
    (hT : T.IsZeroFramed)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
    (hM : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![r * s] ![1] oM)
    (U : Tube Knot.unknot.toSphere) (hU : U.IsZeroFramed)
    (hU' : U.PreservesOrientation (Manifold.sphereOrientation 3)) :
    ∃ (A : Type) (_ : TopologicalSpace A) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) A)
      (_ : IsManifold (𝓡 3) ∞ A) (oA : Manifold.Orientation (𝓡 3) A)
      (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) B)
      (_ : IsManifold (𝓡 3) ∞ B) (oB : Manifold.Orientation (𝓡 3) B),
      IsOrientedDehnSurgery (Manifold.sphereOrientation 3) U ![r] ![s] oA ∧
      IsOrientedDehnSurgery (Manifold.sphereOrientation 3) U ![s] ![r] oB ∧
      IsConnectedSum oA oB oM := by
  obtain ⟨v, u, hvu⟩ := Int.isCoprime_iff_gcd_eq_one.2 h
  have huv : u * r + v * s = 1 := by linarith
  have huv' : v * s + u * r = 1 := by linarith
  have hv : ∀ x : ℤ, (![x] : Fin 1 → ℤ) = fun _ => x := fun x => funext fun i => by
    rw [Subsingleton.elim i 0, Matrix.cons_val_zero]
  have : T2Space M := hM.1
  have hTo := hM.2.1
  -- the surgery along the tube in orbit coordinates
  have h1 : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) (T.twist fun _ => r * s)
      (fun _ => 0) (fun _ => 1) oM := by
    refine IsOrientedDehnSurgery.twist (k := fun _ => r * s) (p := fun _ => 0) (q := fun _ => 1) ?_
    rw [hv, hv] at hM
    simpa using hM
  obtain ⟨Φ, hΦ, hTT⟩ := (sumTube h huv).exists_diffeomorph_of_sphereLinkingNumber_eq
    (T.twist fun _ => r * s) (preservesOrientation_sumTube h huv) h1.2.1 fun i => by
      rw [sphereLinkingNumber_sumTube,
        Tube.sphereLinkingNumber_corePair_twist_of_preservesOrientation hTo,
        (T.abelianization_parallel_eq_one_iff i (T.parallelLoop i) fun _ => rfl).1 (hT i)]
      ring
  obtain ⟨g, k, hg, hgi, hks, hko, hc, hgl, hki, hav⟩ :=
    (h1.of_eqOn_closedBall (preservesOrientation_sumTube h huv) Φ hΦ hTT).exists_data_of_det
      (r := fun _ => -1) (s := fun _ => 0) (fun _ => by norm_num)
  obtain ⟨LM, hL₁, hL₂, hL₃, hL₄, hL₅⟩ := exists_knotModel (k := k 0) h huv hg hgi (hks 0) (hko 0)
    (fun m => by
      rcases hc m with h | ⟨i, t, ht⟩
      · exact Or.inl h
      · exact Or.inr ⟨t, by rwa [Subsingleton.elim i 0] at ht⟩)
    (fun t a θ => by
      have := hgl 0 t a θ
      simpa [sumTube_apply] using this)
    (fun t t' e => (hki 0 0 t t' 0 0 e).2.2) (fun t y hy => hav 0 t y hy)
  have hax : ∀ y, fstCoord y = 0 ∨ sndCoord y = 0 → IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g y ∧
      (Manifold.sphereOrientation 3).PreservesAt oM g y := fun y hy => by
    have hm := mem_complement_torusKnot h huv (y := y) (by tauto)
    refine ⟨Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint ?_
      (SurgeryData.bijective_mfderiv_of_preservesAt (hg y hm).2), (hg y hm).2⟩
    filter_upwards [(Knot.torusKnot s r h).complement.isOpen.mem_nhds hm] with z hz
      using (hg z hz).1
  have hσ : ∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ swapSphere x ∧
      (Manifold.sphereOrientation 3).PreservesAt (Manifold.sphereOrientation 3) swapSphere x :=
    regular_sphereEquiv det_swapPairs
  have hτ : ∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ halfTurnSphere x ∧
      (Manifold.sphereOrientation 3).PreservesAt (Manifold.sphereOrientation 3) halfTurnSphere x :=
    regular_sphereEquiv det_halfTurnPlane
  have hτmem : ∀ x ∈ knotDomain, halfTurnSphere x ∈ knotDomain := fun x =>
    halfTurnSphere_mem_knotDomain
  -- the two summands
  have hlk : ∀ i, (U.corePair i).sphereLinkingNumber 0 1 = 0 := fun i =>
    (U.abelianization_parallel_eq_one_iff i (U.parallelLoop i) fun _ => rfl).1 (hU i)
  obtain ⟨A, tA, cA, mA, oA, LA, gA, hA, a₁, a₂, a₃, a₄, a₅, a₆, a₇⟩ := exists_summand huv
    Surgery.Unknot.greatCircle_eq_unknot_toSphere.symm U hlk hU'
  obtain ⟨B, tB, cB, mB, oB, LB, gB, hB, b₁, b₂, b₃, b₄, b₅, b₆, b₇⟩ := exists_summand huv'
    Surgery.Unknot.greatCircle_eq_unknot_toSphere.symm U hlk hU'
  obtain ⟨jA, jA₁, jA₂, jA₃, jA₄⟩ := exists_side (gM := g) (LM := LM) huv a₁ a₂ a₃ a₄ a₅ a₆ a₇
    hL₁ hL₂ hL₃ (fun y hy => hax y (Or.inr hy))
    (hgi.mono fun y hy => mem_complement_torusKnot h huv (Or.inr (Or.inl hy)))
    (fun x hx y hy => hL₄ x hx y (Or.inr hy))
  obtain ⟨jB, jB₁, jB₂, jB₃, jB₄⟩ := exists_side (gM := g ∘ swapSphere) (LM := LM ∘ halfTurnSphere)
    huv' b₁ b₂ b₃ b₄ b₅ b₆ b₇
    (fun x hx => ⟨(hτ x).1.comp (K := 𝓡 3) (P := M) (hL₁ _ (hτmem x hx)).1,
      (hL₁ _ (hτmem x hx)).2.comp (hτ x).2
        ((hL₁ _ (hτmem x hx)).1.contMDiffAt.mdifferentiableAt (by simp))
        ((hτ x).1.contMDiffAt.mdifferentiableAt (by simp))⟩)
    (fun x hx y hy e => by
      rw [← halfTurnSphere_halfTurnSphere x, hL₂ (hτmem x hx) (hτmem y hy) e,
        halfTurnSphere_halfTurnSphere])
    (fun x hx hx0 => knotModel_halfTurn hL₃ hx hx0)
    (fun y hy => by
      have hy' : fstCoord (swapSphere y) = 0 := by rwa [(swapSphere_apply y).1]
      exact ⟨(hσ y).1.comp (K := 𝓡 3) (P := M) (hax _ (Or.inl hy')).1,
        (hax _ (Or.inl hy')).2.comp (hσ y).2
          ((hax _ (Or.inl hy')).1.contMDiffAt.mdifferentiableAt (by simp))
          ((hσ y).1.contMDiffAt.mdifferentiableAt (by simp))⟩)
    (fun y hy y' hy' e => by
      have hm : ∀ z, sndCoord z = 0 → swapSphere z ∈ (Knot.torusKnot s r h).complement :=
        fun z hz => mem_complement_torusKnot h huv (Or.inl (by rwa [(swapSphere_apply z).1]))
      rw [← swapSphere_swapSphere y, hgi (hm y hy) (hm y' hy') e, swapSphere_swapSphere])
    (fun x hx y hy => hL₄ _ (hτmem x hx) _ (Or.inl (by rwa [(swapSphere_apply y).1])))
  refine ⟨A, tA, cA, mA, oA, B, tB, cB, mB, oB, hA, hB, isConnectedSum_of_sides a₁ a₂ b₁ b₂ hL₂
    jA₁ jA₂ jA₃ jA₄ jB₁ jB₂ jB₃ jB₄ ?_ ?_ ?_ fun m => ?_⟩
  · rintro x hx ⟨y, hy, e⟩
    exact hL₄ x hx y (Or.inr hy) e.symm
  · rintro x hx ⟨y, hy, e⟩
    exact hL₄ x hx (swapSphere y) (Or.inl (by rwa [(swapSphere_apply y).1])) e.symm
  · refine disjoint_left.2 ?_
    rintro _ ⟨y, hy, rfl⟩ ⟨y', hy', e⟩
    have hy'' : fstCoord (swapSphere y') = 0 := by rwa [(swapSphere_apply y').1]
    have := hgi (mem_complement_torusKnot h huv (Or.inl hy''))
      (mem_complement_torusKnot h huv (Or.inr (Or.inl hy))) e
    rw [this] at hy''
    exact fstCoord_ne_zero_of_sndCoord hy hy''
  · rcases hL₅ m with ⟨x, hx, rfl⟩ | ⟨y, hy | hy, rfl⟩
    · exact Or.inl ⟨x, hx, rfl⟩
    · exact Or.inr (Or.inr ⟨swapSphere y, by rwa [mem_ofPred_eq, (swapSphere_apply y).2],
        congrArg g (swapSphere_swapSphere y)⟩)
    · exact Or.inr (Or.inl ⟨y, hy, rfl⟩)

end Manifold3.TorusKnotSum
