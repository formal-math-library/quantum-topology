/-
The cup product of the angle and the height of a positive band.
-/
import Canon.Lemmas.BordismPresentation.Signature.Model.TorusDegree
import Canon.Lemmas.FloerAnalysis.SURG.TriangleBands

/-!
# The angle and the height of a positive band

Two maps of a closed Riemann surface to the circle, which on a positive band are its angle and its
height, the second taking the value of the core on the core only, have cup product one: together
they are a map to the torus with one point over the image of a point of the core, where it
preserves orientation.

## Main results

* `Surface.CurveIntersection.preservesAt_of_eventually_eq_bandTorus`: the orientation.
* `Surface.CurveIntersection.cupValue_eq_one_of_isBand`: the cup product.
-/

open Set Filter Topology Function FloerAnalysis Manifold Module AlgebraicTopology
  BordismPresentation.SignatureLayer
open FloerAnalysis.Isotopy (IsBand bandDeriv)
open scoped Manifold ContDiff Real

noncomputable section

namespace Surface.CurveIntersection

/-- The angle and the height of a band as a map of the plane to the torus. -/
def bandTorus (p : ℝ × ℝ) : FlatTorus 2 :=
  FlatTorus.proj (FlatTorus.pt (p.1 / (2 * π)) (p.2 + 1 / 2))

/-- The differential of the map to the torus. -/
theorem mfderiv_bandTorus (p : ℝ × ℝ) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) bandTorus p ∧
      ∀ v : ℝ × ℝ, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) bandTorus p v = FlatTorus.pt (v.1 / (2 * π)) v.2 := by
  let L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v => FlatTorus.pt (v.1 / (2 * π)) v.2
        map_add' := fun v w => by ext i; fin_cases i <;> simp [FlatTorus.pt, add_div]
        map_smul' := fun c v => by ext i; fin_cases i <;> simp [FlatTorus.pt, mul_div_assoc] }
  have h : HasFDerivAt (fun p : ℝ × ℝ => L p + FlatTorus.pt 0 (1 / 2)) L p :=
    L.hasFDerivAt.add_const _
  have he : bandTorus = FlatTorus.proj ∘ fun p : ℝ × ℝ => L p + FlatTorus.pt 0 (1 / 2) := by
    funext p
    refine congrArg FlatTorus.proj ?_
    ext i; fin_cases i <;> simp [FlatTorus.pt, L]
  have hp := (FlatTorus.contMDiff_proj (d := 2) 1 (L p + FlatTorus.pt 0 (1 / 2))).mdifferentiableAt
    one_ne_zero
  refine ⟨he ▸ hp.comp p h.hasMFDerivAt.mdifferentiableAt, fun v => ?_⟩
  rw [he, mfderiv_comp p hp h.hasMFDerivAt.mdifferentiableAt, h.hasMFDerivAt.mfderiv,
    FlatTorus.mfderiv_proj]
  rfl

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {o : Manifold.Orientation 𝓘(ℝ, ℂ) S} (ho : ∀ x, o.toFun x =
    (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
  {G : ℝ × ℝ → S} (hG : IsBand G)
  (hpos : ∀ p : ℝ × ℝ, |p.2| < 1 → 0 < signedArea (bandDeriv G p (1, 0)) (bandDeriv G p (0, 1)))

include ho hG hpos

/-- A map to the torus that is the angle and the height near a point of the core of a positive band
preserves orientation there. -/
theorem preservesAt_of_eventually_eq_bandTorus {f : S → FlatTorus 2}
    (hf : ∀ᶠ p in 𝓝 ((0, 0) : ℝ × ℝ), f (G p) = bandTorus p) :
    MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) f (G (0, 0)) ∧
      o.PreservesAt (FlatTorus.orientation 2) f (G (0, 0)) := by
  obtain ⟨Φ, h0, hΦ⟩ := hG.isLocalDiffeomorphAt (0, 0) (by simp)
  have h0' : Φ.symm (G (0, 0)) = (0, 0) := by
    rw [hΦ h0]
    exact Φ.left_inv h0
  have hmem : Φ.target ∈ 𝓝 (G (0, 0)) := by
    rw [hΦ h0]
    exact Φ.open_target.mem_nhds (Φ.map_source h0)
  have hs : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) Φ.symm (G (0, 0)) :=
    (Φ.contMDiffOn_invFun.contMDiffAt hmem).mdifferentiableAt (by simp)
  have hev : f =ᶠ[𝓝 (G (0, 0))] bandTorus ∘ Φ.symm := by
    filter_upwards [hs.continuousAt.eventually (h0'.symm ▸ hf), hmem] with x hx hxt
    exact (congrArg f ((hΦ (Φ.map_target hxt)).trans (Φ.right_inv hxt))).symm.trans hx
  have hfd : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) f (G (0, 0)) :=
    ((mfderiv_bandTorus _).1.comp _ hs).congr_of_eventuallyEq hev
  refine ⟨hfd, ?_⟩
  -- the differential in the coordinates of the band
  let L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℂ) (𝓡 2) f (G (0, 0))
  have hL : ∀ v : ℝ × ℝ, L (bandDeriv G (0, 0) v) = FlatTorus.pt (v.1 / (2 * π)) v.2 := fun v => by
    rw [← (mfderiv_bandTorus (0, 0)).2 v,
      ← (show f ∘ G =ᶠ[𝓝 (0, 0)] bandTorus from hf).mfderiv_eq,
      mfderiv_comp (0, 0) hfd (hG.contMDiff.mdifferentiableAt (by simp))]
    rfl
  let e := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have h1 := congrArg (fun g => g ![bandDeriv G (0, 0) (1, 0), bandDeriv G (0, 0) (0, 1)])
    ((e.det.compLinearMap L.toLinearMap).eq_smul_basis_det Complex.basisOneI)
  simp only [AlternatingMap.smul_apply, AlternatingMap.compLinearMap_apply, smul_eq_mul,
    Surgery.det_basisOneI] at h1
  have h2 : e.det (fun i => L (![bandDeriv G (0, 0) (1, 0), bandDeriv G (0, 0) (0, 1)] i)) =
      1 / (2 * π) := by
    simp only [Basis.det_apply, Matrix.det_fin_two, Basis.toMatrix_apply]
    simp [hL, e, FlatTorus.pt]
  exact Orientation.preservesAt_of_basis_det_pos (n := 2) Complex.finrank_real_complex (by simp)
    Complex.basisOneI e (ho _) (Module.Basis.orientation_reindex _ _).symm
    (pos_of_mul_pos_left (lt_of_lt_of_eq (by positivity) (h2.symm.trans h1))
      (hpos (0, 0) (by simp)).le)

/-- **The cup product of the angle and the height** of a positive band is one. -/
theorem cupValue_eq_one_of_isBand {σ : singularChain S 2} (hσ : IsFundamentalCycle o σ)
    (hc : singularChainBoundary S 2 σ = 0) {B : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S ℝ 1)}
    (hB : ∀ φ ψ : singularCocyclesB ℝ S ℝ 1,
      B (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) =
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 1 1 φ.1 ψ.1) σ)
    {a q : C(S, UnitAddCircle)} {r : ℝ} (hr : 0 < r)
    (ha : ∀ θ y : ℝ, |y| < r → a (G (θ, y)) = ((θ / (2 * π) : ℝ) : UnitAddCircle))
    (hq : ∀ θ y : ℝ, |y| < r → q (G (θ, y)) = ((y + 1 / 2 : ℝ) : UnitAddCircle))
    (hq' : ∀ x, q x = ((1 / 2 : ℝ) : UnitAddCircle) → ∃ θ, x = G (θ, 0)) :
    B (circleClass a) (circleClass q) = 1 := by
  have hev : ∀ᶠ p in 𝓝 ((0, 0) : ℝ × ℝ),
      FlatTorus.ofProd.comp (a.prodMk q) (G p) = bandTorus p := by
    have h : ∀ᶠ p in 𝓝 ((0, 0) : ℝ × ℝ), |p.2| < r :=
      (continuous_snd.abs.tendsto' ((0, 0) : ℝ × ℝ) 0 (by simp)).eventually (eventually_lt_nhds hr)
    filter_upwards [h] with p hp
    refine funext fun i => ?_
    fin_cases i
    exacts [ha p.1 p.2 hp, hq p.1 p.2 hp]
  obtain ⟨hfd, hfo⟩ := preservesAt_of_eventually_eq_bandTorus ho hG hpos hev
  refine cupValue_eq_one hσ hc hB a q (G (0, 0)) BoundarylessManifold.isInteriorPoint hfd hfo
    fun y hy hy' => ?_
  rw [hq 0 0 (by simpa), zero_add] at hy'
  obtain ⟨θ, rfl⟩ := hq' y hy'
  rw [ha θ 0 (by simpa), ha 0 0 (by simpa), zero_div, AddCircle.coe_zero,
    AddCircle.coe_eq_zero_iff] at hy
  obtain ⟨n, hn⟩ := hy
  have hθ : θ = 0 + n * (2 * π) := by
    have hπ := Real.pi_pos
    rw [zsmul_one, eq_div_iff (by positivity)] at hn
    linarith
  rw [hθ, hG.periodic_int]

end Surface.CurveIntersection

end
