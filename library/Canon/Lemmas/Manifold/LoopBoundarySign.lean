/-
Signs for a moving curve on a surface with boundary.
-/
import Canon.Geometry.SkeinCount.Curve
import Canon.Lemmas.Manifold.BoundaryCount
import Canon.Lemmas.Manifold.FrameSign

/-!
# Signs for a moving curve

A moving curve in a three-manifold `N` is a map `H` of the complex plane, where the real part is the
time.  It meets a surface `g` with boundary in `N`.  The signs of the common points at one time, and
of those with the boundary, are found in the product of `N` with the line.

## Main results

* `Manifold.intersectionSign_slice`: the sign at a zero of a function of the time.
* `Manifold.intersectionSign_boundary_eq_sign_det`: the sign of a common point with the boundary.
-/

open Module Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

/-- The orientation of the complex plane. -/
def timePlaneOrientation : Orientation 𝓘(ℝ, ℂ) ℂ :=
  Orientation.ofModel 𝓘(ℝ, ℂ)
    (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
  {H : ℂ → N} {g : S → N} {oS : Orientation (𝓡∂ 2) S} {oN : Orientation IN N} {z : ℂ} {b : S}

omit [IsManifold (𝓡∂ 2) ∞ S] [FiniteDimensional ℝ EN] [IsManifold IN ∞ N] in
/-- The images of a pair of bases under the differentials of two maps to a product with the line. -/
theorem append_mfderiv_prodMk {ρ : ℂ → ℝ} {r : S → ℝ} {ρ' : ℂ →L[ℝ] ℝ}
    {r' : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ} (hH : MDifferentiableAt 𝓘(ℝ, ℂ) IN H z)
    (hg : MDifferentiableAt (𝓡∂ 2) IN g b) (hρ : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ρ z ρ')
    (hr : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℝ) r b r') (u : Fin 2 → ℂ)
    (w : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    (Fin.append (fun i => (show EN × ℝ from
        mfderiv 𝓘(ℝ, ℂ) (IN.prod 𝓘(ℝ, ℝ)) (fun x => (H x, ρ x)) z (u i)))
      fun j => (show EN × ℝ from
        mfderiv (𝓡∂ 2) (IN.prod 𝓘(ℝ, ℝ)) (fun x => (g x, r x)) b (w j))) =
      ![((show EN from mfderiv 𝓘(ℝ, ℂ) IN H z (u 0)), ρ' (u 0)),
        ((show EN from mfderiv 𝓘(ℝ, ℂ) IN H z (u 1)), ρ' (u 1)),
        ((show EN from mfderiv (𝓡∂ 2) IN g b (w 0)), r' (w 0)),
        ((show EN from mfderiv (𝓡∂ 2) IN g b (w 1)), r' (w 1))] := by
  rw [(hH.hasMFDerivAt.prodMk hρ).mfderiv, (hg.hasMFDerivAt.prodMk hr).mfderiv]
  funext k
  fin_cases k <;> rfl

/-- **The sign of a common point with the boundary** is that of a determinant: the velocities of the
moving curve come first, and then the oriented direction of the boundary. -/
theorem intersectionSign_boundary_eq_sign_det (hN : finrank ℝ EN = 3)
    (hH : MDifferentiableAt 𝓘(ℝ, ℂ) IN H z) (hg : MDifferentiableAt (𝓡∂ 2) IN g b) {r : S → ℝ}
    (hr : r =ᶠ[𝓝 b] fun p => extChartAt (𝓡∂ 2) b p 0) (hb : b ∈ (𝓡∂ 2).boundary S)
    (h : H z = g b) {η : ℝ}
    (hη : η = open Classical in
      if oS.toFun b = SkeinsOnBranes.halfPlaneFrame.orientation then 1 else -1)
    {v : Basis (Fin 3) ℝ EN} (hv : (v.reindex (finCongr hN.symm)).orientation = oN.toFun (H z)) :
    intersectionSign timePlaneOrientation oS (oN.prod lineOrientation) (fun x => (H x, (0 : ℝ)))
        (fun p => (g p, r p)) z b =
      SignType.sign (v.det ![(show EN from mfderiv 𝓘(ℝ, ℂ) IN H z (1 : ℂ)),
        (show EN from mfderiv 𝓘(ℝ, ℂ) IN H z Complex.I),
        η • (show EN from mfderiv (𝓡∂ 2) IN g b (EuclideanSpace.single 1 1))]) := by
  have hrb : r b = 0 := hr.self_of_nhds.trans
    ((HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero
      (mem_chart_source (EuclideanHalfSpace 2) b)).1 hb)
  have h4 : finrank ℝ (EN × ℝ) = 3 + 1 := by rw [finrank_prod, hN, finrank_self]
  have h2 : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  obtain ⟨w, hw0, hw1, hw⟩ : ∃ w : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)),
      w 0 = η • EuclideanSpace.single 1 1 ∧ w 1 = EuclideanSpace.single 0 1 ∧
        (w.reindex (finCongr h2.symm)).orientation = oS.toFun b := by
    classical
    have key (F : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (EuclideanSpace ℝ (Fin 2)))
        (h0 : F (finCongr h2.symm 0) = η • EuclideanSpace.single 1 1)
        (h1 : F (finCongr h2.symm 1) = EuclideanSpace.single 0 1)
        (ho : F.orientation = oS.toFun b) :
        ∃ w : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)),
          w 0 = η • EuclideanSpace.single 1 1 ∧ w 1 = EuclideanSpace.single 0 1 ∧
            (w.reindex (finCongr h2.symm)).orientation = oS.toFun b :=
      ⟨F.reindex (finCongr h2), (F.reindex_apply _ _).trans h0, (F.reindex_apply _ _).trans h1, by
        rw [← ho]
        exact congrArg Basis.orientation (Basis.eq_of_apply_eq fun i => by simp)⟩
    have e0 : SkeinsOnBranes.halfPlaneFrame (finCongr h2.symm 0) = EuclideanSpace.single 1 1 := by
      simp [SkeinsOnBranes.halfPlaneFrame]
    have e1 : SkeinsOnBranes.halfPlaneFrame (finCongr h2.symm 1) = EuclideanSpace.single 0 1 := by
      simp [SkeinsOnBranes.halfPlaneFrame]
    by_cases ho : oS.toFun b = SkeinsOnBranes.halfPlaneFrame.orientation
    · rw [if_pos ho] at hη
      exact key _ (by rw [e0, hη, one_smul]) e1 ho.symm
    · rw [if_neg ho] at hη
      refine key (SkeinsOnBranes.halfPlaneFrame.unitsSMul (update 1 (finCongr h2.symm 0) (-1)))
        ?_ ?_ ?_
      · rw [Basis.unitsSMul_apply, e0, update_self, hη]
        simp
      · rw [Basis.unitsSMul_apply, e1, update_of_ne (by simp)]
        simp
      · rw [Basis.orientation_neg_single]
        exact ((SkeinsOnBranes.halfPlaneFrame.orientation_eq_or_eq_neg _).resolve_left ho).symm
  rw [intersectionSign_eq_sign_append (p := 2) (q := 2) Complex.finrank_real_complex h2 h4
    (Prod.ext h hrb.symm) (u := Complex.basisOneI) rfl hw (v := prodLineBasis v)
    (prodLineBasis_orientation hN hv h4),
    append_mfderiv_prodMk hH hg (hasMFDerivAt_const (0 : ℝ) z)
      (hasMFDerivAt_of_eventuallyEq_coordinate hr), hw0, hw1, Complex.coe_basisOneI]
  refine congrArg (fun x : ℝ => ((SignType.sign x : SignType) : ℤ)) (Eq.trans (congrArg _ ?_)
    (prodLineBasis_det_last v _ _ _
      (show EN from mfderiv (𝓡∂ 2) IN g b (EuclideanSpace.single 0 1))))
  funext k
  fin_cases k
  · rfl
  · rfl
  · exact Prod.ext (map_smul (show EuclideanSpace ℝ (Fin 2) →L[ℝ] EN from mfderiv (𝓡∂ 2) IN g b)
      η _) (by simp)
  · exact Prod.ext rfl (by simp)

/-- **The sign at a zero of a function of the time** is, up to the sign of its derivative, that of
the common point of the curve at this time. -/
theorem intersectionSign_slice (hN : finrank ℝ EN = 3)
    (hH : MDifferentiableAt 𝓘(ℝ, ℂ) IN H z) (hg : MDifferentiableAt (𝓡∂ 2) IN g b) {ρ : ℝ → ℝ}
    {d : ℝ} (hρ : HasDerivAt ρ d z.re) (hz : ρ z.re = 0) :
    intersectionSign timePlaneOrientation oS (oN.prod lineOrientation) (fun x => (H x, ρ x.re))
        (fun p => (g p, (0 : ℝ))) z b =
      -SignType.sign d * intersectionSign lineOrientation oS oN
        (fun θ : ℝ => H (z.re + θ * Complex.I)) g z.im b := by
  by_cases h : H z = g b
  swap
  · rw [intersectionSign_of_ne fun h' => h (congrArg Prod.fst h'),
      intersectionSign_of_ne (by rwa [Complex.re_add_im]), mul_zero]
  have h4 : finrank ℝ (EN × ℝ) = 3 + 1 := by rw [finrank_prod, hN, finrank_self]
  have h2 : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  obtain ⟨w, hw⟩ := exists_fin_basis_orientation_eq h2 (oS.toFun b)
  obtain ⟨v, hv⟩ := exists_fin_basis_orientation_eq hN (oN.toFun (H z))
  have hρ' : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun x : ℂ => ρ x.re) z (d • Complex.reCLM) :=
    (hρ.comp_hasFDerivAt z Complex.reCLM.hasFDerivAt).hasMFDerivAt
  have hc : HasMFDerivAt 𝓘(ℝ, ℝ) IN (fun θ : ℝ => H (z.re + θ * Complex.I)) z.im
      ((show ℂ →L[ℝ] EN from mfderiv 𝓘(ℝ, ℂ) IN H z).comp
        (ContinuousLinearMap.toSpanSingleton ℝ Complex.I)) := by
    have h1 (x : ℂ) (hx : x = z) : HasMFDerivAt 𝓘(ℝ, ℂ) IN H x
        (show ℂ →L[ℝ] EN from mfderiv 𝓘(ℝ, ℂ) IN H z) := by
      subst hx
      exact hH.hasMFDerivAt
    have h3 : HasDerivAt (fun θ : ℝ => (z.re + θ * Complex.I : ℂ)) Complex.I z.im := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := z.im)).mul_const Complex.I).const_add
        (z.re : ℂ)
    exact (h1 _ (Complex.re_add_im z)).comp z.im h3.hasFDerivAt.hasMFDerivAt
  rw [intersectionSign_eq_sign_append (p := 2) (q := 2) Complex.finrank_real_complex h2 h4
    (Prod.ext h hz) (u := Complex.basisOneI) rfl hw (v := prodLineBasis v)
    (prodLineBasis_orientation hN hv h4),
    append_mfderiv_prodMk hH hg hρ' (hasMFDerivAt_const (0 : ℝ) b), Complex.coe_basisOneI,
    intersectionSign_eq_sign_append (p := 1) (q := 2) (finrank_self ℝ) h2 hN
      (by rwa [Complex.re_add_im]) (u := Basis.singleton (Fin 1) ℝ) rfl hw (v := v)
      (by rw [Complex.re_add_im]; exact hv), hc.mfderiv]
  have e1 : (prodLineBasis v).det _ = _ := prodLineBasis_det_first v
    (show EN from mfderiv 𝓘(ℝ, ℂ) IN H z (1 : ℂ)) (show EN from mfderiv 𝓘(ℝ, ℂ) IN H z Complex.I)
    (show EN from mfderiv (𝓡∂ 2) IN g b (w 0)) (show EN from mfderiv (𝓡∂ 2) IN g b (w 1)) d
  rw [neg_mul, ← SignType.coe_mul, ← sign_mul, ← SignType.coe_neg, ← Left.sign_neg]
  refine congrArg (fun x : ℝ => ((SignType.sign x : SignType) : ℤ)) (Eq.trans (congrArg _ ?_)
    (e1.trans (congrArg (fun x => -(d * v.det x)) ?_)))
  · funext k
    fin_cases k
    · exact Prod.ext rfl (by simp)
    · exact Prod.ext rfl (by simp)
    · rfl
    · rfl
  · funext k
    fin_cases k
    · exact congrArg (show ℂ →L[ℝ] EN from mfderiv 𝓘(ℝ, ℂ) IN H z)
        (show Complex.I = (Basis.singleton (Fin 1) ℝ 0 : ℝ) • Complex.I by
          rw [Basis.singleton_apply, one_smul])
    · rfl
    · rfl

end Manifold
