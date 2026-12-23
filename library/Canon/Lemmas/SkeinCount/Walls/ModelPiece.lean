/-
Lemmas only: the parametrisation of the part of a curve which is a model curve.
-/
import Canon.Geometry.SkeinCount.Models
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.RiemannSurface.BorderedInterior
import Canon.Lemmas.SkeinCount.Walls.EllipticModel
import Canon.Lemmas.SkeinCount.Walls.ModelDomains
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Model pieces of curves

When the part of a curve in a chart is a model curve, the parametrisation is an open embedding of
the domains, carries exactly the boundary of the domain to the boundary of the curve, has a
positive differential up to the boundary, and follows the boundary orientation.

## Main definitions

* `SkeinsOnBranes.NodalMap.IsModelParam`: a parametrisation as in `NodalMap.IsModelPiece`.

## Main results

* `SkeinsOnBranes.NodalMap.IsModelParam.isOpen_image`,
  `SkeinsOnBranes.NodalMap.IsModelParam.mem_boundary_iff`,
  `SkeinsOnBranes.NodalMap.IsModelParam.injective_mfderivWithin`,
  `SkeinsOnBranes.NodalMap.IsModelParam.det_pos_within`,
  `SkeinsOnBranes.NodalMap.IsModelParam.boundarySpeed_pos`.

This file contains lemmas and auxiliary definitions only.
-/

open Set Metric Filter Topology Complex EuclideanHalfSpace BorderedRiemannSurface
open scoped Manifold ContDiff
open Canon.Models.CayleyDisc (planeCoord planeCoord_apply)

noncomputable section

namespace SkeinsOnBranes

/-- The determinant of a real linear map of the plane, by the images of a direction and of the one
turned by a quarter. -/
private theorem det_mul_normSq (A : ℂ →L[ℝ] ℂ) (τ : ℂ) :
    A.det * Complex.normSq τ =
      (A τ).re * (A (I * τ)).im - (A τ).im * (A (I * τ)).re := by
  have hA : ∀ v : ℂ, A v = v.re • A 1 + v.im • A I := fun v => by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    apply Complex.ext <;> simp
  have hdet : A.det = (A 1).re * (A I).im - (A 1).im * (A I).re := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, Complex.coe_basisOneI]
    ring
  rw [hdet, hA τ, hA (I * τ), Complex.normSq_apply]
  simp
  ring

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]

/-- The map `ψ` parametrises the part of the curve in `U` by the model curves `f` on `D`. -/
structure NodalMap.IsModelParam (u : NodalMap E X) (U : Set X) (Φ : X → Fin 3 → ℂ) {ι : Type}
    (D : Set ℂ) (f : ι → ℂ → Fin 3 → ℂ) (ψ : ι → ℂ → u.carrier) : Prop where
  injOn : InjOn (fun p : ι × ℂ => ψ p.1 p.2) {p | p.2 ∈ D}
  iUnion_image : (⋃ i, ψ i '' D) = u.toFun ⁻¹' U
  contMDiffOn : ∀ i, ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ (ψ i) D
  eq_model : ∀ i, ∀ z ∈ D, Φ (u.toFun (ψ i z)) = f i z
  det_pos : ∀ i, ∀ z ∈ interior D, 0 < LinearMap.det ((fderiv ℝ
    (toComplex ∘ chartAt (EuclideanHalfSpace 2) (ψ i z) ∘ ψ i) z : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)

variable {u : NodalMap E X} {U : Set X} {Φ : X → Fin 3 → ℂ} {ι : Type} {D : Set ℂ}
  {f : ι → ℂ → Fin 3 → ℂ} {ψ : ι → ℂ → u.carrier} {i : ι} {z : ℂ}

/-- A model piece has a parametrisation. -/
theorem NodalMap.isModelPiece_iff :
    u.IsModelPiece U Φ D f ↔ ∃ ψ, u.IsModelParam U Φ D f ψ :=
  ⟨fun ⟨ψ, h, h', h''⟩ => ⟨ψ, h, h', fun i => (h'' i).1, fun i => (h'' i).2.1,
      fun i => (h'' i).2.2⟩,
    fun ⟨ψ, h⟩ => ⟨ψ, h.injOn, h.iUnion_image,
      fun i => ⟨h.contMDiffOn i, h.eq_model i, h.det_pos i⟩⟩⟩

namespace NodalMap.IsModelParam

/-- The parametrisation has its values over `U`. -/
theorem toFun_mem (h : u.IsModelParam U Φ D f ψ) (hz : z ∈ D) : u.toFun (ψ i z) ∈ U := by
  have : ψ i z ∈ ⋃ j, ψ j '' D := mem_iUnion.2 ⟨i, mem_image_of_mem _ hz⟩
  rwa [h.iUnion_image] at this

/-- Each branch of the parametrisation is injective. -/
theorem injOn_branch (h : u.IsModelParam U Φ D f ψ) (i : ι) : InjOn (ψ i) D :=
  fun _ ha _ hb hab => (Prod.mk.injEq .. ▸ h.injOn (x₁ := (i, _)) ha (x₂ := (i, _)) hb hab).2

variable [Finite ι] (h : u.IsModelParam U Φ D f ψ) (hD : ∀ i, IsModelDomain D (f i))
  (hU : IsOpen U)
include h hD hU

/-- The image of a part of a domain open in it is open. -/
theorem isOpen_image (hΦ : ContinuousOn Φ U) {O : Set ℂ} (hO : IsOpen O) (i : ι) :
    IsOpen (ψ i '' (D ∩ O)) := by
  classical
  set C := u.toFun ⁻¹' U with hC
  have hCo : IsOpen C := hU.preimage u.contMDiff_toFun.continuous
  have hH : ContinuousOn (Φ ∘ u.toFun) C :=
    hΦ.comp u.contMDiff_toFun.continuous.continuousOn fun p hp => hp
  have key : ∀ j, ∀ S, IsClosed S → C ∩ closure (ψ j '' (D ∩ S)) ⊆ ψ j '' (D ∩ S) := by
    rintro j S hS p ⟨hpC, hp⟩
    set K := closedBall (Φ (u.toFun p)) 1 with hK
    set N := C ∩ (Φ ∘ u.toFun) ⁻¹' ball (Φ (u.toFun p)) 1 with hN
    have hNo : IsOpen N := hH.isOpen_inter_preimage hCo isOpen_ball
    have hpN : p ∈ N := ⟨hpC, mem_ball_self one_pos⟩
    have hc : IsCompact (ψ j '' (D ∩ S ∩ f j ⁻¹' K)) :=
      ((hD j).isCompact_inter (isCompact_closedBall _ _) hS).image_of_continuousOn
        ((h.contMDiffOn j).continuousOn.mono fun x hx => hx.1.1)
    have hsub : N ∩ ψ j '' (D ∩ S) ⊆ ψ j '' (D ∩ S ∩ f j ⁻¹' K) := by
      rintro _ ⟨⟨-, hb⟩, w, hw, rfl⟩
      refine ⟨w, ⟨hw, ?_⟩, rfl⟩
      rw [mem_preimage, ← h.eq_model j w hw.1]
      exact ball_subset_closedBall hb
    have := (closure_minimal hsub hc.isClosed) (hNo.inter_closure ⟨hpN, hp⟩)
    exact image_mono inter_subset_left this
  let S : ι → Set ℂ := fun j => if j = i then Oᶜ else univ
  have hS : ∀ j, IsClosed (S j) := fun j => by
    by_cases hj : j = i <;> simp [S, hj, hO.isClosed_compl]
  have heq : ψ i '' (D ∩ O) = C ∩ (⋃ j, closure (ψ j '' (D ∩ S j)))ᶜ := by
    ext p
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨h.toFun_mem hw.1, fun hp => ?_⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 hp
      obtain ⟨v, hv, hvw⟩ := key j _ (hS j) ⟨h.toFun_mem hw.1, hj⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h.injOn (x₁ := (j, v)) hv.1 (x₂ := (i, w)) hw.1 hvw)
      exact (by simpa [S] using hv.2 : v ∉ O) hw.2
    · rintro ⟨hp, hnot⟩
      obtain ⟨j, w, hw, rfl⟩ : ∃ j, ∃ w ∈ D, ψ j w = p := by
        rw [hC, ← h.iUnion_image] at hp
        simpa using hp
      by_contra hcon
      refine hnot (mem_iUnion.2 ⟨j, subset_closure ⟨w, ⟨hw, ?_⟩, rfl⟩⟩)
      by_cases hj : j = i
      · subst hj
        simp only [S, if_true, mem_compl_iff]
        exact fun hwO => hcon ⟨w, ⟨hw, hwO⟩, rfl⟩
      · simp [S, hj]
  rw [heq]
  exact hCo.inter (isClosed_iUnion_of_finite fun j => isClosed_closure).isOpen_compl

/-- The inverse of a branch is continuous. -/
theorem continuousOn_invFunOn (hΦ : ContinuousOn Φ U) (i : ι) :
    ContinuousOn (Function.invFunOn (ψ i) D) (ψ i '' D) := by
  intro p hp
  obtain ⟨w, hw, rfl⟩ := hp
  rw [ContinuousWithinAt, (h.injOn_branch i).leftInvOn_invFunOn hw]
  intro N hN
  obtain ⟨O, hON, hO, hwO⟩ := _root_.mem_nhds_iff.1 hN
  refine mem_map.2 (mem_of_superset (mem_nhdsWithin_of_mem_nhds
    ((h.isOpen_image hD hU hΦ hO i).mem_nhds (mem_image_of_mem _ ⟨hw, hwO⟩))) ?_)
  rintro _ ⟨v, hv, rfl⟩
  rw [mem_preimage, (h.injOn_branch i).leftInvOn_invFunOn hv.1]
  exact hON hv.2

/-- Exactly the boundary of the domain goes to the boundary of the curve. -/
theorem mem_boundary_iff (hΦ : ContinuousOn Φ U) (hz : z ∈ D) :
    ψ i z ∈ (𝓡∂ 2).boundary u.carrier ↔ z ∉ interior D := by
  set e := chartAt (EuclideanHalfSpace 2) (ψ i z) with he
  have hea : e ∈ atlas (EuclideanHalfSpace 2) u.carrier := chart_mem_atlas _ _
  have hsrc : ψ i z ∈ e.source := mem_chart_source _ _
  have hcoord : ContinuousOn (fun q => toComplex (e q)) e.source :=
    continuous_toComplex.comp_continuousOn e.continuousOn
  rw [← (𝓡∂ 2).compl_interior, mem_compl_iff, not_iff_not]
  constructor
  · intro hint
    set W := insideTarget e ∩ (fun w => insideParam e w) ⁻¹' (ψ i '' D) with hW
    have hW' : ContinuousOn (insideParam e) (insideTarget e) := fun w hw =>
      (continuousAt_insideParam hw.2).continuousWithinAt
    have hWo : IsOpen W := hW'.isOpen_inter_preimage (isOpen_insideTarget e) (by
      simpa using h.isOpen_image hD hU hΦ isOpen_univ i)
    have hinv : ∀ w ∈ W, ψ i (Function.invFunOn (ψ i) D (insideParam e w)) = insideParam e w ∧
        Function.invFunOn (ψ i) D (insideParam e w) ∈ D := fun w hw =>
      ⟨Function.invFunOn_eq hw.2, Function.invFunOn_mem hw.2⟩
    have hopen : IsOpen ((fun w => Function.invFunOn (ψ i) D (insideParam e w)) '' W) := by
      refine Brouwer.isOpen_image_of_injOn hWo ((h.continuousOn_invFunOn hD hU hΦ i).comp
        (hW'.mono inter_subset_left) fun w hw => hw.2) fun a ha b hb hab => ?_
      have hab' : insideParam e a = insideParam e b := by
        rw [← (hinv a ha).1, ← (hinv b hb).1]
        exact congrArg (ψ i) hab
      rw [← toComplex_insideParam ha.1, ← toComplex_insideParam hb.1, hab']
    have hzW : toComplex (e (ψ i z)) ∈ W :=
      ⟨toComplex_mem_insideTarget hea hsrc hint, by
        rw [mem_preimage, insideParam_toComplex hsrc]; exact mem_image_of_mem _ hz⟩
    refine interior_maximal ?_ hopen ⟨_, hzW, ?_⟩
    · rintro _ ⟨w, hw, rfl⟩
      exact (hinv w hw).2
    · show Function.invFunOn (ψ i) D (insideParam e (toComplex (e (ψ i z)))) = z
      rw [insideParam_toComplex hsrc, (h.injOn_branch i).leftInvOn_invFunOn hz]
  · intro hint
    exact mem_interior_of_det_ne_zero
      ((h.contMDiffOn i).contMDiffAt (mem_interior_iff_mem_nhds.1 hint)) (h.det_pos i z hint).ne'

omit [Finite ι] hU in
/-- The boundary of the domain goes to the points of the brane. -/
theorem mem_range_of_notMem_interior {M : Type*} {L : M → X}
    (hreal : ∀ x ∈ U, x ∈ range L ↔ ∀ k, (Φ x k).im = 0) (hz : z ∈ D) (hzi : z ∉ interior D) :
    u.toFun (ψ i z) ∈ range L :=
  (hreal _ (h.toFun_mem hz)).2 fun k => by
    rw [h.eq_model i z hz]; exact (hD i).im_eq_zero z hz hzi k

omit [Finite ι] hD hU in
/-- The differential of the coordinate of a branch in the chart at a point. -/
theorem hasFDerivWithinAt_coord (hz : z ∈ D) :
    HasFDerivWithinAt (fun w => toComplex (chartAt (EuclideanHalfSpace 2) (ψ i z) (ψ i w)))
      (planeCoord.comp (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) from
        mfderivWithin 𝓘(ℝ, ℂ) (𝓡∂ 2) (ψ i) D z)) D z := by
  have hψ : MDifferentiableWithinAt 𝓘(ℝ, ℂ) (𝓡∂ 2) (ψ i) D z :=
    (h.contMDiffOn i z hz).mdifferentiableWithinAt (by simp)
  have h2 := hψ.hasMFDerivWithinAt.2
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, Function.comp_id, preimage_id, modelWithCornersSelf_coe, range_id,
    inter_univ, id_eq] at h2
  have h3 := (planeCoord.hasFDerivAt).comp_hasFDerivWithinAt z h2
  refine h3.congr (fun w _ => ?_) ?_ <;>
    exact toComplex_chartAt_eq _ _

variable (hΦ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) ∞ Φ U)
include hΦ

omit [Finite ι] in
/-- The differential of a branch is injective up to the boundary. -/
theorem injective_mfderivWithin (hz : z ∈ D) :
    Function.Injective (mfderivWithin 𝓘(ℝ, ℂ) (𝓡∂ 2) (ψ i) D z) := by
  have hψ : MDifferentiableWithinAt 𝓘(ℝ, ℂ) (𝓡∂ 2) (ψ i) D z :=
    (h.contMDiffOn i z hz).mdifferentiableWithinAt (by simp)
  have hH : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (Φ ∘ u.toFun) (ψ i z) :=
    ((hΦ.contMDiffAt (hU.mem_nhds (h.toFun_mem hz))).mdifferentiableAt (by simp)).comp _
      (u.contMDiff_toFun.mdifferentiableAt (by simp))
  obtain ⟨v, hv, hfv⟩ := (hD i).exists_hasDerivAt z hz
  have h1 := (hH.hasMFDerivAt.comp_hasMFDerivWithinAt z hψ.hasMFDerivWithinAt)
    |>.congr_of_eventuallyEq
    (f₁ := f i) (eventually_nhdsWithin_of_forall fun w hw => (h.eq_model i w hw).symm)
    (h.eq_model i z hz).symm
  have h1' : HasFDerivWithinAt (f i) (show ℂ →L[ℝ] Fin 3 → ℂ from
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (Φ ∘ u.toFun) (ψ i z)).comp
        (mfderivWithin 𝓘(ℝ, ℂ) (𝓡∂ 2) (ψ i) D z)) D z := h1.hasFDerivWithinAt
  have h3 : HasFDerivWithinAt (f i)
      ((ContinuousLinearMap.toSpanSingleton ℂ v).restrictScalars ℝ) D z :=
    (hfv.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have h2 := ((hD i).uniqueDiffOn z hz).eq h1' h3
  intro a b hab
  have key : ∀ c : ℂ, mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (Φ ∘ u.toFun) (ψ i z)
      (mfderivWithin 𝓘(ℝ, ℂ) (𝓡∂ 2) (ψ i) D z c) = c • v :=
    fun c => congrFun (congrArg (fun T : ℂ →L[ℝ] Fin 3 → ℂ => ⇑T) h2) c
  exact smul_left_injective ℂ hv ((key a).symm.trans ((congrArg _ hab).trans (key b)))

omit [Finite ι] in
/-- The differential of a branch is positive up to the boundary. -/
theorem det_pos_within (hz : z ∈ D) :
    0 < (fderivWithin ℝ
      (fun w => toComplex (chartAt (EuclideanHalfSpace 2) (ψ i z) (ψ i w))) D z).det := by
  have hcont := (h.contMDiffOn i).continuousOn
  have hder := h.hasFDerivWithinAt_coord (i := i) hz
  set e := chartAt (EuclideanHalfSpace 2) (ψ i z) with he
  set g := fun w => toComplex (e (ψ i w)) with hg
  rw [hder.fderivWithin ((hD i).uniqueDiffOn z hz)]
  -- the determinant is not zero
  refine lt_of_le_of_ne ?_ (Ne.symm fun h0 => ?_)
  rotate_left
  · have hker := LinearMap.bot_lt_ker_of_det_eq_zero h0
    obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker.ne'
    have hinj : Function.Injective planeCoord := fun p q hpq => by
      have hre := congrArg Complex.re hpq
      have him := congrArg Complex.im hpq
      simp [planeCoord_apply] at hre him
      ext k
      fin_cases k
      · exact him
      · exact hre
    refine ha0 (h.injective_mfderivWithin hD hU hΦ (i := i) hz (hinj (a₂ := mfderivWithin 𝓘(ℝ, ℂ)
      (𝓡∂ 2) (ψ i) D z 0) ((LinearMap.mem_ker.1 ha).trans ?_)))
    exact (((planeCoord.comp (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) from
      mfderivWithin 𝓘(ℝ, ℂ) (𝓡∂ 2) (ψ i) D z))).map_zero).symm
  -- it is not negative
  obtain ⟨O, hO, hzO, hOs⟩ : ∃ O, IsOpen O ∧ z ∈ O ∧ ∀ w ∈ D ∩ O, ψ i w ∈ e.source := by
    obtain ⟨O, hO, hO'⟩ := (continuousOn_iff'.1 hcont) e.source e.open_source
    exact ⟨O, hO, (hO'.subset ⟨mem_chart_source _ _, hz⟩).1,
      fun w hw => (hO'.symm.subset ⟨hw.2, hw.1⟩).1⟩
  have hgd : ContDiffOn ℝ ∞ g (D ∩ O) := by
    have h1 : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
        (fun w => planeCoord (extChartAt (𝓡∂ 2) (ψ i z) (ψ i w))) (D ∩ O) :=
      planeCoord.contMDiff.comp_contMDiffOn ((contMDiffOn_extChartAt (x := ψ i z)).comp
        ((h.contMDiffOn i).mono inter_subset_left) hOs)
    exact (contMDiffOn_iff_contDiffOn.1 h1).congr fun w _ => toComplex_chartAt_eq _ _
  have hdiff : UniqueDiffOn ℝ (D ∩ O) := (hD i).uniqueDiffOn.inter hO
  have hzcl : z ∈ closure (interior D ∩ O) := by
    rw [inter_comm]
    exact hO.inter_closure ⟨hzO, (hD i).subset_closure_interior hz⟩
  have hval : fderivWithin ℝ g (D ∩ O) z =
      planeCoord.comp (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) from
        mfderivWithin 𝓘(ℝ, ℂ) (𝓡∂ 2) (ψ i) D z) :=
    (hder.mono inter_subset_left).fderivWithin (hdiff z ⟨hz, hzO⟩)
  rw [← hval]
  refine (isClosed_Ici (a := (0 : ℝ))).closure_subset
    ((((ContinuousLinearMap.continuous_det.comp_continuousOn
      (hgd.continuousOn_fderivWithin hdiff (by simp))) z ⟨hz, hzO⟩).mono
        (inter_subset_inter_left _ interior_subset)).mem_closure hzcl fun w hw => ?_)
  obtain ⟨hwi, hwO⟩ := hw
  have hwD : w ∈ D := interior_subset hwi
  show 0 ≤ (fderivWithin ℝ g (D ∩ O) w).det
  have hnhds : D ∩ O ∈ 𝓝 w :=
    inter_mem (mem_interior_iff_mem_nhds.1 hwi) (hO.mem_nhds hwO)
  rw [fderivWithin_of_mem_nhds hnhds]
  exact det_fderiv_coord_nonneg
    ((h.contMDiffOn i).contMDiffAt (mem_interior_iff_mem_nhds.1 hwi)) (hOs w ⟨hwD, hwO⟩)
    (h.det_pos i w hwi)

/-- A branch follows the boundary orientation where the boundary of its domain is run with the
domain on the left. -/
theorem boundarySpeed_pos {γ : ℝ → ℂ} {θ : ℝ} {τ : ℂ} (hγ : HasDerivAt γ τ θ) (hτ : τ ≠ 0)
    (hfr : ∀ᶠ a in 𝓝 θ, γ a ∈ D ∧ γ a ∉ interior D)
    (hin : ∀ᶠ a in 𝓝[>] (0 : ℝ), γ θ + a • (I * τ) ∈ D) :
    0 < boundarySpeed (ψ i ∘ γ) univ θ := by
  have hθ : γ θ ∈ D := hfr.self_of_nhds.1
  have hder := h.hasFDerivWithinAt_coord (i := i) hθ
  have hpos := h.det_pos_within hD hU hΦ (i := i) hθ
  set e := chartAt (EuclideanHalfSpace 2) (ψ i (γ θ)) with he
  set g := fun w => toComplex (e (ψ i w)) with hg
  rw [hder.fderivWithin ((hD i).uniqueDiffOn _ hθ)] at hpos
  set A := planeCoord.comp (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) from
    mfderivWithin 𝓘(ℝ, ℂ) (𝓡∂ 2) (ψ i) D (γ θ))
  have hgγ : HasDerivAt (g ∘ γ) (A τ) θ := by
    obtain ⟨N, hN, hNo, hθN⟩ := _root_.eventually_nhds_iff.1 hfr
    exact (hder.comp_hasDerivWithinAt θ hγ.hasDerivWithinAt fun a ha => (hN a ha).1).hasDerivAt
      (hNo.mem_nhds hθN)
  have hbd0 : (g (γ θ)).im = 0 := by
    have := (h.mem_boundary_iff hD hU hΦ.continuousOn (i := i) hθ).2 hfr.self_of_nhds.2
    rw [← (𝓡∂ 2).compl_interior, mem_compl_iff] at this
    refine le_antisymm (not_lt.1 fun hlt => this ?_) (e (ψ i (γ θ))).2
    exact (BorderedRiemannSurface.isInteriorPoint_iff (chart_mem_atlas _ _)
      (mem_chart_source _ _)).2 hlt
  have him : (A τ).im = 0 := by
    refine IsLocalMin.hasDerivAt_eq_zero (f := fun a => (g (γ a)).im) (a := θ)
      (Eventually.of_forall fun a => ?_) (Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ hgγ)
    show (g (γ θ)).im ≤ (g (γ a)).im
    rw [hbd0]
    exact (e (ψ i (γ a))).2
  have hnonneg : 0 ≤ (A (I * τ)).im := by
    obtain ⟨N, hN, hNsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hin
    have hmaps : MapsTo (fun a : ℝ => γ θ + a • (I * τ)) (N ∩ Ioi 0) D := fun a ha => hNsub ha
    have hl : HasDerivWithinAt (fun a : ℝ => γ θ + a • (I * τ)) (I * τ) (N ∩ Ioi 0) 0 :=
      ((((hasDerivAt_id (0 : ℝ)).smul_const (I * τ)).const_add (γ θ)).hasDerivWithinAt).congr_deriv
        (one_smul _ _)
    have hder' : HasFDerivWithinAt g A D (γ θ + (0 : ℝ) • (I * τ)) := by simpa using hder
    have hd := Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt (0 : ℝ)
      (hder'.comp_hasDerivWithinAt 0 hl hmaps)
    have hmem : N ∩ Ioi 0 ∈ 𝓝[Ioi (0 : ℝ)] 0 := by
      rw [inter_comm]; exact inter_mem_nhdsWithin _ hN
    have hd' := hd.mono_of_mem_nhdsWithin hmem
    refine ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope'
      (self_notMem_Ioi (a := (0 : ℝ)))).1 hd') (eventually_nhdsWithin_of_forall fun a ha => ?_)
    simp only [slope_def_field, Function.comp_apply, zero_smul, add_zero, sub_zero,
      Complex.imCLM_apply, hbd0]
    exact div_nonneg (e (ψ i _)).2 (le_of_lt ha)
  have hprod := det_mul_normSq A τ
  rw [him, zero_mul, sub_zero] at hprod
  have hre : 0 < (A τ).re := by
    by_contra hle
    nlinarith [mul_pos hpos (Complex.normSq_pos.2 hτ)]
  have := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ hgγ).deriv
  show 0 < derivWithin (fun a => (e (ψ i (γ a))).val 1) univ θ
  rw [derivWithin_univ]
  exact this.symm ▸ hre

end NodalMap.IsModelParam

end SkeinsOnBranes

end
