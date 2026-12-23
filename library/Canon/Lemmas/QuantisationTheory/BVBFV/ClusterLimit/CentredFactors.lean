/-
Factors of integrands depending on a width, read in the coordinates at a seam.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.ChartFactors
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.TameDomination
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.SeamCentring

/-!
# Factors in coordinates at a seam

A factor of an integrand is a form at one point, at a boundary point or at a pair of points,
which may depend on the width.  In coordinates at a seam it is a form on configurations, and a
product of factors on the coordinate frame is the product of these forms on the standard basis,
times the Jacobian.

## Main definitions

* `QuantisationTheory.BVBFV.ClusterLimit.SeamFactor`: the factors.
* `QuantisationTheory.BVBFV.ClusterLimit.SeamCentring.factorForm`: their forms in the coordinates.
* `QuantisationTheory.BVBFV.ClusterLimit.SeamCentring.coordsInv`: the inverse of the coordinates.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.SeamCentring.det_coordsDeriv_ne_zero`
* `QuantisationTheory.BVBFV.ClusterLimit.SeamCentring.wedgeValue_coords`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Module BVBFV
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

variable {n k m : ℕ}

/-- **A factor depending on a width**: a form at a point, at a boundary point or at a pair. -/
inductive SeamFactor (P : PolarisedManifold (n + 1)) (k m : ℕ)
  | point (p : Fin k ⊕ Fin m) (q : ℕ)
      (f : ℝ → (x : P.M) → TangentSpace (𝓡∂ (n + 2)) x [⋀^Fin q]→L[ℝ] ℝ)
  | boundary (b : Fin m) (q : ℕ)
      (f : (y : P.N) → TangentSpace (𝓡 (n + 1)) y [⋀^Fin q]→L[ℝ] ℝ)
  | pair (p p' : Fin k ⊕ Fin m) (q : ℕ) (f : ℝ → P.PairForm q)

variable {P : PolarisedManifold (n + 1)}

/-- The degree of a factor. -/
def SeamFactor.degree : SeamFactor P k m → ℕ
  | SeamFactor.point _ q _ => q
  | SeamFactor.boundary _ q _ => q
  | SeamFactor.pair _ _ q _ => q

/-- The factor at one width. -/
def SeamFactor.atWidth (h : ℝ) : SeamFactor P k m → PointFactor (n + 1) k m P.M P.N
  | SeamFactor.point p q f => PointFactor.point p q (f h)
  | SeamFactor.boundary b q f => PointFactor.boundary b q f
  | SeamFactor.pair p p' q f => PointFactor.pair p p' q (f h)

variable {seam W : Set P.M} {t : P.M → ℝ} {c : Fin k → P.M} {e : Fin m → P.N}
  {s : Set (ConfigurationVector (n + 1) k m)} (K : SeamCentring P seam W t c e s)

/-- The configuration with given coordinates. -/
def SeamCentring.coordsInv (w : ConfigurationVector (n + 1) k m) :
    ConfigurationVector (n + 1) k m :=
  invFunOn K.coords s w

/-- A factor in the coordinates. -/
def SeamCentring.factorForm (h : ℝ) (w : ConfigurationVector (n + 1) k m) :
    (j : SeamFactor P k m) → ConfigurationVector (n + 1) k m [⋀^Fin j.degree]→L[ℝ] ℝ
  | SeamFactor.point p _ f =>
      (Manifold.formInChartB (𝓡∂ (n + 2)) (K.centre p) (f h)
        ((K.patch p).symm (patchPosition p w))).compContinuousLinearMap
          ((fderiv ℝ (K.patch p).symm (patchPosition p w)).comp (patchPosition p))
  | SeamFactor.boundary b _ f =>
      (Manifold.formInChartB (𝓡 (n + 1)) (e b) f
        ((K.coordsInv w).2 b)).compContinuousLinearMap
          ((K.invDeriv b ((K.coordsInv w).2 b)).comp
            ((ContinuousLinearMap.proj b).comp (ContinuousLinearMap.snd ℝ _ _)))
  | SeamFactor.pair p p' _ f =>
      (Manifold.formInChartB ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (K.centre p, K.centre p') (f h)
        ((K.patch p).symm (patchPosition p w),
          (K.patch p').symm (patchPosition p' w))).compContinuousLinearMap
          (((fderiv ℝ (K.patch p).symm (patchPosition p w)).comp (patchPosition p)).prod
            ((fderiv ℝ (K.patch p').symm (patchPosition p' w)).comp (patchPosition p')))

variable {K} {u : ConfigurationVector (n + 1) k m}

/-- The inverse inverts the coordinates. -/
theorem SeamCentring.coordsInv_coords (hu : u ∈ s) : K.coordsInv (K.coords u) = u :=
  K.injOn_coords.leftInvOn_invFunOn hu

/-- The coordinates are continuous. -/
theorem SeamCentring.continuousOn_coords : ContinuousOn K.coords s := fun _ hu =>
  (K.hasFDerivWithinAt_coords hu).continuousWithinAt

/-- The inverse of the coordinates is continuous on their image. -/
theorem SeamCentring.continuousOn_coordsInv (hs : IsCompact s) :
    ContinuousOn K.coordsInv (K.coords '' s) := by
  refine continuousOn_iff_isClosed.2 fun C hC =>
    ⟨K.coords '' (C ∩ s), ((hs.inter_left hC).image_of_continuousOn
      (K.continuousOn_coords.mono inter_subset_right)).isClosed, ?_⟩
  ext w
  constructor
  · rintro ⟨hw, u, hu, rfl⟩
    rw [mem_preimage, SeamCentring.coordsInv_coords hu] at hw
    exact ⟨mem_image_of_mem _ ⟨hw, hu⟩, mem_image_of_mem _ hu⟩
  · rintro ⟨⟨u, ⟨huC, hu⟩, rfl⟩, hw⟩
    exact ⟨by rwa [mem_preimage, SeamCentring.coordsInv_coords hu], hw⟩

/-- The differential of the coordinates is continuous. -/
theorem SeamCentring.continuousOn_coordsDeriv : ContinuousOn K.coordsDeriv s := by
  refine continuousOn_clm_apply.2 fun x => ?_
  have hd : ContinuousOn (fun u => K.deriv u x) s :=
    continuousOn_clm_apply.1 K.continuousOn_deriv x
  refine (continuousOn_pi.2 fun v => ?_).prodMk (continuous_snd.comp_continuousOn hd)
  exact (((K.isPatch _).contDiffOn.continuousOn_fderiv_of_isOpen (K.patch _).open_source
    (by simp)).comp (((continuous_apply v).comp continuous_fst).comp_continuousOn K.continuousOn)
      fun u hu => K.mem_patch u hu (Sum.inl v)).clm_apply
        (((continuous_apply v).comp continuous_fst).comp_continuousOn hd)

/-- **The Jacobian does not vanish.** -/
theorem SeamCentring.det_coordsDeriv_ne_zero (hu : u ∈ s) : (K.coordsDeriv u).det ≠ 0 := by
  intro h0
  have hinj : Injective (K.coordsDeriv u) := (injective_iff_map_eq_zero _).2 fun x hx => by
    refine Prod.ext (funext fun v => ?_) (funext fun b => ?_)
    · have h1 : fderiv ℝ (K.patch (Sum.inl v)) ((centredMap P c e K.centre u).1 v)
          ((K.deriv u x).1 v) = 0 := congrFun (congrArg Prod.fst hx) v
      have h2 := (K.isPatch (Sum.inl v)).fderiv_symm_fderiv (K.mem_patch u hu (Sum.inl v))
        ((K.deriv u x).1 v)
      rw [show extChartAt (𝓡∂ (n + 2)) (K.centre (Sum.inl v)) (chartPoint P c e u (Sum.inl v)) =
        (centredMap P c e K.centre u).1 v from rfl] at h2
      rw [h1, map_zero] at h2
      have h4 : tangentCoordChange (𝓡∂ (n + 2)) (bulkPoints P c u v) (K.centre (Sum.inl v))
          (bulkPoints P c u v) (tangentCoordChange (𝓡∂ (n + 2)) (c v) (bulkPoints P c u v)
            (bulkPoints P c u v) (x.1 v)) = 0 :=
        (K.position_deriv u hu (Sum.inl v) x).trans h2.symm
      have hsrc : bulkPoints P c u v ∈ (extChartAt (𝓡∂ (n + 2)) (c v)).source :=
        (extChartAt (𝓡∂ (n + 2)) (c v)).map_target (K.bulk_mem u hu v)
      have hd := Manifold.det_tangentCoordChange_ne_zero (𝓡∂ (n + 2)) (c := c v) hsrc
      rw [tangentCoordChange_comp (I := 𝓡∂ (n + 2))
        ⟨⟨hsrc, mem_extChartAt_source _⟩, K.source_mem u hu (Sum.inl v)⟩] at h4
      have h5 : tangentCoordChange (𝓡∂ (n + 2)) (K.centre (Sum.inl v)) (c v) (bulkPoints P c u v)
          (tangentCoordChange (𝓡∂ (n + 2)) (c v) (K.centre (Sum.inl v)) (bulkPoints P c u v)
            (x.1 v)) = x.1 v := by
        rw [tangentCoordChange_comp (I := 𝓡∂ (n + 2))
          ⟨⟨hsrc, K.source_mem u hu (Sum.inl v)⟩, hsrc⟩,
          tangentCoordChange_self (I := 𝓡∂ (n + 2)) hsrc]
      rw [← h5, h4, map_zero]
      rfl
    · have h1 : (K.deriv u x).2 = 0 := congrArg Prod.snd hx
      rw [← K.invDeriv_deriv u hu b x, h1, Pi.zero_apply, map_zero]
      rfl
  exact (LinearEquiv.isUnit_det' (LinearEquiv.ofInjectiveEndo (K.coordsDeriv u).toLinearMap
    hinj)).ne_zero h0

/-- A factor on the velocities is its form in the coordinates on their images. -/
theorem SeamCentring.value_coords (G : GaugeData (n + 1) P.M P.N) (hincl : G.incl = P.incl)
    (hu : u ∈ s) (h : ℝ) (j : SeamFactor P k m)
    (x : Fin (j.atWidth h).degree → ConfigurationVector (n + 1) k m) (hd : _) :
    (j.atWidth h).value G (bulkPoints P c u) (boundaryPoints P e u) (frameMap P c e u ∘ x) =
      K.factorForm h (K.coords u) j (fun i => K.coordsDeriv u (x (Fin.cast hd i))) := by
  rw [chartValue_deriv (K := K.toCentring) hincl hu]
  have hp : ∀ p, (K.patch p).symm (patchPosition p (K.coords u)) =
      centredPosition K.toCentring u p := fun p => by
    rw [SeamCentring.patchPosition_coords hu]
    exact (K.patch p).left_inv (K.mem_patch u hu p)
  have hv : ∀ p y, fderiv ℝ (K.patch p).symm (patchPosition p (K.coords u))
      (patchPosition p (K.coordsDeriv u y)) = configurationPosition p (K.deriv u y) := fun p y => by
    rw [SeamCentring.patchPosition_coords hu, SeamCentring.patchPosition_coordsDeriv hu]
    exact (K.isPatch p).fderiv_symm_fderiv (K.mem_patch u hu p) _
  cases j with
  | point p q f =>
    simp only [SeamFactor.atWidth, chartValue, factorForm, hp]
    exact congrArg (Manifold.formInChartB (𝓡∂ (n + 2)) (K.centre p) (f h)
      (centredPosition K.toCentring u p)) (funext fun i => (hv p (x i)).symm)
  | boundary b q f =>
    simp only [SeamFactor.atWidth, chartValue, factorForm, SeamCentring.coordsInv_coords hu]
    rfl
  | pair p p' q f =>
    simp only [SeamFactor.atWidth, chartValue, factorForm, hp]
    exact congrArg (Manifold.formInChartB ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2)))
      (K.centre p, K.centre p') (f h) (centredPosition K.toCentring u p,
        centredPosition K.toCentring u p'))
      (funext fun i => Prod.ext (hv p (x i)).symm (hv p' (x i)).symm)

/-- The degree at a width is the degree. -/
theorem SeamFactor.degree_atWidth (h : ℝ) (j : SeamFactor P k m) :
    (j.atWidth h).degree = j.degree := by
  cases j <;> rfl

/-- **A product in the coordinates.** -/
theorem SeamCentring.wedgeValue_coords (G : GaugeData (n + 1) P.M P.N) (hincl : G.incl = P.incl)
    (hu : u ∈ s) (h : ℝ) (L : List (SeamFactor P k m)) :
    wedgeValue (L.map fun j => (⟨(j.atWidth h).degree,
        (j.atWidth h).value G (bulkPoints P c u) (boundaryPoints P e u)⟩ :
          HomForm (ConfigurationVector (n + 1) k m)))
        (configurationFrame c (bulkPoints P c u) e (boundaryPoints P e u)) =
      (K.coordsDeriv u).det * wedgeValue (L.map fun j => (⟨j.degree,
        K.factorForm h (K.coords u) j⟩ : HomForm (ConfigurationVector (n + 1) k m)))
        (configurationBasis (n + 1) k m) := by
  obtain ⟨Ω, hΩ⟩ := exists_alternatingMap_eq_wedgeValue (L.map fun j => (⟨j.degree,
    K.factorForm h (K.coords u) j⟩ : HomForm (ConfigurationVector (n + 1) k m)))
    (k * (n + 1 + 1) + m * (n + 1))
  set b := configurationBasis (n + 1) k m
  have hform : ∀ j : SeamFactor P k m, ∃ a : ConfigurationVector (n + 1) k m
      [⋀^Fin (j.atWidth h).degree]→L[ℝ] ℝ,
      (⟨(j.atWidth h).degree, a⟩ : HomForm (ConfigurationVector (n + 1) k m)) =
        ⟨j.degree, K.factorForm h (K.coords u) j⟩ ∧
      ∀ x, (j.atWidth h).value G (bulkPoints P c u) (boundaryPoints P e u)
        (frameMap P c e u ∘ x) = a (K.coordsDeriv u ∘ x) := fun j => by
    cases j <;>
      exact ⟨_, rfl, fun x => SeamCentring.value_coords G hincl hu h _ x rfl⟩
  choose a ha hval using hform
  rw [configurationFrame_eq, wedgeValue_map_congr L (fun j => (j.atWidth h).degree) _ a _
    (K.coordsDeriv u) (fun j _ x => hval j x) b]
  simp only [ha]
  rw [← hΩ, ← hΩ, Ω.eq_smul_basis_det b, AlternatingMap.smul_apply, AlternatingMap.smul_apply,
    Basis.det_self, smul_eq_mul, smul_eq_mul, mul_one, mul_comm]
  have h := b.det_comp (K.coordsDeriv u).toLinearMap b
  rw [Basis.det_self, mul_one] at h
  exact congrArg (· * Ω b) h

end QuantisationTheory.BVBFV.ClusterLimit

end
