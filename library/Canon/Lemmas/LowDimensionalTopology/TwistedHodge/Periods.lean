/-
Every class of the twisted cohomology of a surface is that of a unique harmonic form.
-/
import Canon.Lemmas.LowDimensionalTopology.TwistedHodge.Harmonic
import Canon.Lemmas.LowDimensionalTopology.TwistedHodge.Surface
import Canon.Lemmas.LowDimensionalTopology.TwistedHodge.Adjoint

/-!
# Harmonic representatives of twisted classes

At a point of Teichmüller space every tangent cocycle of an irreducible representation differs by
a coboundary from the periods of a twisted holomorphic one-form, and only the zero form has periods
that are a coboundary.

## Main results

* `LowDimensionalTopology.TwistedHodge.exists_harmonicPeriod_eq_add_coboundary`
* `LowDimensionalTopology.TwistedHodge.eq_zero_of_harmonicPeriod_eq_coboundary`
-/

open Complex Matrix Set FlatConnection QuantumRep.SUn
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff MatrixGroups

noncomputable section

namespace LowDimensionalTopology.TwistedHodge

variable {g n : ℕ} {d : ZMod n}


/-- The adjoint representation of the surface group at a representation with central holonomy. -/
def adjointRep (ρ : IrreducibleRep g n d) :
    RelatorGroup g →*
      (EuclideanSpace ℂ (Fin n × Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n × Fin n)) :=
  PresentedGroup.toGroup (f := fun x => adjointHom (ρ.1.1 (some x))) <| by
    rintro r rfl
    rw [show (FreeGroup.lift fun x => adjointHom (ρ.1.1 (some x))) =
      adjointHom.comp (FreeGroup.lift fun x => ρ.1.1 (some x)) from
        FreeGroup.ext_hom _ _ fun x => by simp, MonoidHom.comp_apply]
    refine adjointHom_eq_one_of_commute _ fun A => ?_
    rw [show ((FreeGroup.lift fun x => ρ.1.1 (some x)) _).1 = _ from ρ.holonomy_relator]
    simp [specialUnitaryCentre]

/-- The adjoint representation conjugates by the holonomy. -/
theorem adjointRep_mk (ρ : IrreducibleRep g n d) (w : FreeGroup (Fin g × Fin 2))
    (A : Matrix (Fin n) (Fin n) ℂ) :
    adjointRep ρ (PresentedGroup.mk _ w) (toVec A) =
      toVec (ρ.holonomy w * A * star (ρ.holonomy w)) := by
  have e : (adjointRep ρ).comp (PresentedGroup.mk _) =
      adjointHom.comp (FreeGroup.lift fun x => ρ.1.1 (some x)) :=
    FreeGroup.ext_hom _ _ fun x => by
      simp only [MonoidHom.comp_apply, FreeGroup.lift_apply_of]
      exact PresentedGroup.toGroup.of _
  rw [← MonoidHom.comp_apply, e]
  exact adjointIso_toVec _ _

/-- The skew part, as a real linear map of vectors. -/
def skewMap : EuclideanSpace ℂ (Fin n × Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n × Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => toVec (skewPart (toVec.symm v))
      map_add' := fun v w => by rw [map_add, skewPart_add, map_add]
      map_smul' := fun r v => by
        rw [← Complex.coe_smul, map_smul, Complex.coe_smul, skewPart_smul_real, ← Complex.coe_smul,
          map_smul, Complex.coe_smul, RingHom.id_apply] }

/-- The skew part as a map of vectors. -/
theorem skewMap_apply (v : EuclideanSpace ℂ (Fin n × Fin n)) :
    skewMap v = toVec (skewPart (toVec.symm v)) :=
  rfl

/-- The twisted form of a map of the half-plane: the trace-free part of half of `∂P - (∂̄P)ᴴ`. -/
def halfDiff (P : ℂ → EuclideanSpace ℂ (Fin n × Fin n)) (z : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  traceFree ((1 / 2 : ℂ) • (toVec.symm (dz P z) - star (toVec.symm (dzbar P z))))

/-- The derivative of the skew part of a map is its harmonic form. -/
theorem skewMap_fderiv (P : ℂ → EuclideanSpace ℂ (Fin n × Fin n)) (z v : ℂ) :
    skewMap (fderiv ℝ P z v) = toVec (harmonicForm (halfDiff P) z v) := by
  rw [fderiv_apply_eq_dz, skewMap_apply, map_add, map_smul, map_smul, skewPart_smul_add]
  rfl

/-- **The periods of the twisted form of a map** are the differences of its skew part. -/
theorem segmentPeriod_halfDiff {P : ℂ → EuclideanSpace ℂ (Fin n × Fin n)}
    (hP : ContDiffOn ℝ ∞ P upperHalfPlaneSet) {a b : ℂ} (ha : a ∈ upperHalfPlaneSet)
        (hb : b ∈ upperHalfPlaneSet) :
    segmentPeriod (halfDiff P) a b =
      toVec.symm (skewMap (P b)) - toVec.symm (skewMap (P a)) := by
  ext i j
  let L : EuclideanSpace ℂ (Fin n × Fin n) →L[ℝ] ℂ :=
    ((EuclideanSpace.proj (i, j)).restrictScalars ℝ).comp skewMap
  have hd : ∀ z ∈ upperHalfPlaneSet, HasFDerivAt (fun w => L (P w)) (L.comp (fderiv ℝ P z)) z :=
    fun z hz => L.hasFDerivAt.comp z ((hP.differentiableOn (by simp)).differentiableAt
      (isOpen_upperHalfPlaneSet.mem_nhds hz)).hasFDerivAt
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, a + t * (b - a) ∈ upperHalfPlaneSet := fun t ht => by
    simpa [Complex.real_smul] using
      (convex_halfSpace_im_gt 0).add_smul_sub_mem (show 0 < a.im from ha) (show 0 < b.im from hb) ht
  have hder : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => L (P (a + s * (b - a))))
      (harmonicForm (halfDiff P) (a + t * (b - a)) (b - a) i j) t := fun t ht => by
    have h1 : HasDerivAt (fun s : ℝ => a + s * (b - a)) (b - a) t := by
      simpa using (((hasDerivAt_id t).ofReal_comp).mul_const (b - a)).const_add a
    refine ((hd _ (hmem t ht)).comp_hasDerivAt t h1).congr_deriv ?_
    simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      skewMap_fderiv, PiLp.proj_apply, toVec_apply]
  have hc : ContinuousOn (fun t : ℝ => harmonicForm (halfDiff P) (a + t * (b - a)) (b - a) i j)
      (Icc 0 1) := by
    refine ContinuousOn.congr (f := fun t : ℝ => L (fderiv ℝ P (a + t * (b - a)) (b - a))) ?_
      fun t _ => by
        simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
          skewMap_fderiv, PiLp.proj_apply, toVec_apply]
    exact L.continuous.comp_continuousOn
        (((hP.continuousOn_fderiv_of_isOpen isOpen_upperHalfPlaneSet
      (by simp)).comp (Continuous.continuousOn (by fun_prop)) hmem).clm_apply continuousOn_const)
  simp only [segmentPeriod, Matrix.of_apply, Matrix.sub_apply]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hder t (by rwa [uIcc_of_le zero_le_one] at ht))
    (hc.intervalIntegrable_of_Icc zero_le_one)]
  simp [L]

/-- A marked generator moves the half-plane as the matrix does. -/
theorem coe_markedGenerator_smul (h : SurfaceGroupExtension g →* SL(2, ℝ)) (x : Fin g × Fin 2)
    (z : UpperHalfPlane) :
    ((markedGenerator h x • z : UpperHalfPlane) : ℂ) = moebius (markedGenerator h x) z :=
  (moebius_coe _ z).symm

/-- **Every class is harmonic.**  At a point of Teichmüller space every tangent cocycle differs by
a coboundary from the periods of a twisted holomorphic form. -/
theorem exists_harmonicPeriod_eq_add_coboundary (hg : 2 ≤ g)
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h)
    (ρ : IrreducibleRep g n d) (c : ρ.tangentCocycles) :
    ∃ (f : ℂ → Matrix (Fin n) (Fin n) ℂ) (hf : IsAdjointDifferential h ρ f)
      (X : Matrix (Fin n) (Fin n) ℂ), star X = -X ∧ Matrix.trace X = 0 ∧
      ∀ x, harmonicPeriod h hh hf (PresentedGroup.of (some x)) = c.1 (FreeGroup.of x) +
        (ρ.holonomy (FreeGroup.of x) * X * star (ρ.holonomy (FreeGroup.of x)) - X) := by
  obtain ⟨ι, hι, hpc⟩ := exists_surfaceHom hg hh
  -- the cocycle descends to the surface group
  let Ψ : FreeGroup (Fin g × Fin 2) →* Equiv.Perm (EuclideanSpace ℂ (Fin n × Fin n)) :=
    MonoidHom.mk' (fun w => (adjointRep ρ (PresentedGroup.mk _ w)).toLinearEquiv.toEquiv.trans
      (Equiv.addLeft (toVec (c.1 w)))) fun v w => Equiv.ext fun p => by
        obtain ⟨A, rfl⟩ := toVec.surjective p
        simp only [Equiv.Perm.mul_apply, Equiv.trans_apply, LinearEquiv.coe_toEquiv,
          LinearIsometryEquiv.coe_toLinearEquiv, Equiv.coe_addLeft, adjointRep_mk, ← map_add,
          c.2.2.1 v w, IrreducibleRep.holonomy_mul]
        congr 1
        simp [mul_add, add_mul, mul_assoc, add_assoc]
  have hΨ : ∀ r ∈ ({FreeGroup.mk (surfaceWord g)} : Set (FreeGroup (Fin g × Fin 2))),
      FreeGroup.lift (fun x => Ψ (FreeGroup.of x)) r = 1 := by
    rintro r rfl
    rw [show (FreeGroup.lift fun x => Ψ (FreeGroup.of x)) = Ψ from
      FreeGroup.ext_hom _ _ fun x => by simp]
    ext p
    simp [Ψ, c.2.2.2, PresentedGroup.one_of_mem (mem_singleton (FreeGroup.mk (surfaceWord g)))]
  let Φ := PresentedGroup.toGroup hΨ
  have hΦ : ∀ w, Φ (PresentedGroup.mk _ w) = Ψ w := fun w =>
    congrArg (fun φ : FreeGroup _ →* _ => φ w) (FreeGroup.ext_hom (Φ.comp (PresentedGroup.mk _)) Ψ
      fun x => PresentedGroup.toGroup.of hΨ)
  set c' : (RelatorGroup g) → EuclideanSpace ℂ (Fin n × Fin n) := fun γ => Φ γ 0 with hc'
  have hc'mk : ∀ w, c' (PresentedGroup.mk _ w) = toVec (c.1 w) := fun w => by
    simp [hc', hΦ, Ψ]
  have haff : ∀ γ p, Φ γ p = c' γ + adjointRep ρ γ p := fun γ p => by
    induction γ using PresentedGroup.induction_on with
    | _ w => rw [hc'mk, hΦ]; simp [Ψ]
  obtain ⟨P, hPe, hP, hPh, hPa⟩ := exists_harmonic_equivariant (R := adjointRep ρ) (c := c') hpc
    fun γ δ => by
      rw [← haff γ (c' δ)]
      simp only [hc', map_mul, Equiv.Perm.mul_apply]
  have hP1 : ContDiffOn ℝ 1 P upperHalfPlaneSet := hP.of_le (by simp)
  set U : Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ := fun x => ρ.holonomy (FreeGroup.of x)
  have hR : ∀ x p, toVec.symm (adjointRep ρ (PresentedGroup.of x) p) =
      U x * toVec.symm p * star (U x) := fun x p => by
    obtain ⟨A, rfl⟩ := toVec.surjective p
    rw [show (PresentedGroup.of x : RelatorGroup g) = PresentedGroup.mk _ (FreeGroup.of x) from rfl,
      adjointRep_mk, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  have hUU : ∀ x, (ρ.1.1 (some x)).1 = U x := fun x => by simp [U, IrreducibleRep.holonomy]
  have hf : IsAdjointDifferential h ρ (halfDiff P) := by
    refine ⟨fun i j => ?_, fun z => trace_traceFree _, fun x z => ?_⟩
    · have hA : ∀ k l, DifferentiableOn ℂ (fun w => toVec.symm (dz P w) k l) upperHalfPlaneSet :=
        fun k l => (EuclideanSpace.proj (𝕜 := ℂ) (k, l)).differentiable.comp_differentiableOn hPh
      have hB : ∀ k l, DifferentiableOn ℂ (fun w => conj (toVec.symm (dzbar P w) k l))
          upperHalfPlaneSet :=
        fun k l => (hPa (EuclideanSpace.single (k, l) 1)).congr fun w _ => by
          simp [EuclideanSpace.inner_single_right]
      have hM : ∀ k l, DifferentiableOn ℂ (fun w => ((1 / 2 : ℂ) • (toVec.symm (dz P w) -
          star (toVec.symm (dzbar P w)))) k l) upperHalfPlaneSet := fun k l =>
        (((hA k l).sub (hB l k)).const_mul (1 / 2 : ℂ)).congr fun w _ => by
          simp [Matrix.star_apply]
      simp only [halfDiff, traceFree, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.trace, Matrix.diag_apply, smul_eq_mul]
      exact (hM i j).sub (((DifferentiableOn.fun_sum fun k _ => hM k k).div_const _).mul_const _)
    · rw [coe_markedGenerator_smul, ← hι x]
      obtain ⟨e1, e2⟩ := hPe.dz_moebius hP1 (PresentedGroup.of x) (z := (z : ℂ)) z.im_pos
      set D := deriv (moebius (ι (PresentedGroup.of x))) z with hD
      have hD' : D = (automorphyFactor (ι (PresentedGroup.of x)) z ^ 2)⁻¹ :=
        (hasDerivAt_moebius _ z.im_pos).deriv
      rw [← hD', halfDiff, halfDiff, ← traceFree_smul, smul_comm D, smul_sub]
      have e1' := congrArg toVec.symm e1
      have e2' := congrArg (fun p => star (toVec.symm p)) e2
      simp only [map_smul, hR, star_smul, RCLike.star_def, Complex.conj_conj, star_mul,
        star_star] at e1' e2'
      rw [e1', e2', ← mul_assoc, ← sub_mul, ← mul_sub]
      have htr : ∀ A, Matrix.trace (U x * A * star (U x)) = Matrix.trace A := fun A => by
        rw [Matrix.trace_mul_cycle, mul_eq_one_comm.1 (ρ.holonomy_mul_star _), one_mul]
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, traceFree, htr, traceFree, mul_sub, sub_mul]
      simp only [Matrix.mul_smul, Matrix.smul_mul, mul_one, U, ρ.holonomy_mul_star]
  obtain ⟨hX1, hX2⟩ := skewPart_mem (toVec.symm (P I))
  refine ⟨halfDiff P, hf, skewPart (toVec.symm (P I)), hX1, hX2, fun x => ?_⟩
  have hIm : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  have hm : h (PresentedGroup.of (some x)) = ι (PresentedGroup.of x) := (hι x).symm
  rw [harmonicPeriod, hm, ← moebius_coe, UpperHalfPlane.coe_I,
    segmentPeriod_halfDiff hP hIm (moebius_mem _ hIm), hPe _ I hIm]
  simp only [skewMap_apply, map_add, LinearEquiv.symm_apply_apply, hR]
  rw [← hUU x, skewPart_conj, hUU x,
    show (PresentedGroup.of x : RelatorGroup g) = PresentedGroup.mk _ (FreeGroup.of x) from rfl,
    hc'mk,
    LinearEquiv.symm_apply_apply, skewPart_of_mem (c.2.1 _).1 (c.2.1 _).2]
  abel

/-- **The skew primitive of a twisted form**: the integral from `i` of its harmonic form, with its
law under the marked generators. -/
theorem exists_skewPrimitive {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) {ρ : IrreducibleRep g n d} {f : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hf : IsAdjointDifferential h ρ f) :
    ∃ P : ℂ → EuclideanSpace ℂ (Fin n × Fin n), ContDiffOn ℝ ∞ P upperHalfPlaneSet ∧ P I = 0 ∧
      (∀ w, star (toVec.symm (P w)) = -toVec.symm (P w)) ∧
      (∀ w ∈ upperHalfPlaneSet, dz P w = toVec (f w) ∧ dzbar P w = -toVec (star (f w))) ∧
      ∀ x, ∀ w ∈ upperHalfPlaneSet, P (moebius (markedGenerator h x) w) =
        toVec (harmonicPeriod h hh hf (PresentedGroup.of (some x))) +
          adjointRep ρ (PresentedGroup.of x) (P w) := by
  set fv : ℂ → EuclideanSpace ℂ (Fin n × Fin n) := fun w => toVec (f w)
  have hfv : DifferentiableOn ℂ fv upperHalfPlaneSet :=
    differentiableOn_euclidean.2 fun p => hf.1 p.1 p.2
  obtain ⟨G, hG⟩ := (convex_halfSpace_im_gt 0).exists_forall_hasDerivWithinAt hfv
  have hGd : ∀ w ∈ upperHalfPlaneSet, HasDerivAt G (fv w) w := fun w hw =>
    (hG w hw).hasDerivAt (isOpen_upperHalfPlaneSet.mem_nhds hw)
  set P₂ : ℂ → EuclideanSpace ℂ (Fin n × Fin n) := fun w => (2 : ℂ) • G w
  have hP₂s : ContDiffOn ℝ ∞ P₂ upperHalfPlaneSet :=
    ((DifferentiableOn.contDiffOn (fun w hw => (hGd w hw).differentiableAt.differentiableWithinAt)
      isOpen_upperHalfPlaneSet).restrict_scalars ℝ).const_smul (2 : ℂ)
  have hdP₂ : ∀ w ∈ upperHalfPlaneSet, dz P₂ w = (2 : ℂ) • fv w ∧ dzbar P₂ w = 0 := fun w hw =>
    dz_eq_of_hasFDerivAt ((((hGd w hw).const_smul (2 : ℂ))).hasFDerivAt.restrictScalars ℝ)
      fun v => by simp [smul_smul]
  have hhalf : ∀ w ∈ upperHalfPlaneSet, halfDiff P₂ w = f w := fun w hw => by
    have htr : Matrix.trace (f w) = 0 := hf.2.1 ⟨w, hw⟩
    simp [halfDiff, hdP₂ w hw, fv, traceFree, htr]
  set P : ℂ → EuclideanSpace ℂ (Fin n × Fin n) := fun w =>
    skewMap (P₂ w) - skewMap (P₂ I) with hP
  have hPs : ContDiffOn ℝ ∞ P upperHalfPlaneSet :=
    (skewMap.contDiff.comp_contDiffOn hP₂s).sub contDiffOn_const
  have hdP : ∀ w ∈ upperHalfPlaneSet, dz P w = toVec (f w) ∧ dzbar P w = -toVec (star (f w)) :=
    fun w hw => dz_eq_of_hasFDerivAt ((skewMap.hasFDerivAt.comp w ((hP₂s.differentiableOn
      (by simp)).differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hw)).hasFDerivAt).sub_const _)
      fun v => by
        rw [ContinuousLinearMap.comp_apply, skewMap_fderiv]
        simp [harmonicForm, hhalf w hw, sub_eq_add_neg, star_smul]
  have hseg : ∀ b ∈ upperHalfPlaneSet, segmentPeriod f I b = toVec.symm (P b) := fun b hb => by
    have hIm : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
    rw [hP, map_sub, ← segmentPeriod_halfDiff hP₂s hIm hb]
    ext i j
    simp only [segmentPeriod, Matrix.of_apply]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    have hm : I + (t : ℂ) * (b - I) ∈ upperHalfPlaneSet := by
      simpa [Complex.real_smul] using
        (convex_halfSpace_im_gt 0).add_smul_sub_mem (show 0 < I.im by simp)
          (show 0 < b.im from hb) ht
    simp only [harmonicForm, hhalf _ hm]
  refine ⟨P, hPs, sub_self _, fun w => ?_, hdP, fun x w hw => ?_⟩
  · simp only [hP, map_sub, skewMap_apply, LinearEquiv.symm_apply_apply, star_sub,
      (skewPart_mem _).1]
    abel
  have hIm : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  set a := markedGenerator h x
  set R := adjointRep ρ (PresentedGroup.of x)
  set Q : ℂ → EuclideanSpace ℂ (Fin n × Fin n) := fun u => P (moebius a u) - R (P u)
  have hQI : Q I = toVec (harmonicPeriod h hh hf (PresentedGroup.of (some x))) := by
    rw [harmonicPeriod, show h (PresentedGroup.of (some x)) = a from rfl, ← moebius_coe,
      UpperHalfPlane.coe_I, hseg _ (moebius_mem _ hIm)]
    simp [Q, hP]
  have hd : ∀ u ∈ upperHalfPlaneSet, DifferentiableAt ℝ P u := fun u hu =>
    (hPs.differentiableOn (by simp)).differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hu)
  have hQd : ∀ u ∈ upperHalfPlaneSet, HasFDerivAt Q
      (0 : ℂ →L[ℝ] EuclideanSpace ℂ (Fin n × Fin n)) u := by
    intro u hu
    refine (((hd _ (moebius_mem a hu)).hasFDerivAt.comp u
      ((differentiableAt_moebius a hu).restrictScalars ℝ).hasFDerivAt).sub
      (((R.toLinearIsometry.toContinuousLinearMap).restrictScalars ℝ).hasFDerivAt.comp u
        (hd u hu).hasFDerivAt)).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    obtain ⟨e1, e2⟩ := hdP _ (moebius_mem a hu)
    obtain ⟨e3, e4⟩ := hdP u hu
    have hdv : fderiv ℝ (moebius a) u v = deriv (moebius a) u * v := by
      rw [(differentiableAt_moebius a hu).fderiv_restrictScalars ℝ,
        ContinuousLinearMap.coe_restrictScalars', fderiv_eq_smul_deriv, smul_eq_mul, mul_comm]
    lift u to UpperHalfPlane using hu
    have hfx : deriv (moebius a) u • f (moebius a u) =
        ρ.holonomy (FreeGroup.of x) * f u * star (ρ.holonomy (FreeGroup.of x)) := by
      rw [← hf.2.2 x u, coe_markedGenerator_smul, (hasDerivAt_moebius a u.im_pos).deriv]
      rfl
    simp only [_root_.sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, hdv, fderiv_apply_eq_dz, e1, e2, e3, e4,
      map_add, map_smul, map_neg, R, show (PresentedGroup.of x :
        PresentedGroup {FreeGroup.mk (surfaceWord g)}) =
          PresentedGroup.mk _ (FreeGroup.of x) from rfl, adjointRep_mk, ← hfx,
      smul_smul, map_mul, _root_.zero_apply, smul_neg, mul_comm v]
    rw [show ρ.holonomy (FreeGroup.of x) * star (f u) * star (ρ.holonomy (FreeGroup.of x)) =
      star (deriv (moebius a) u • f (moebius a u)) by rw [hfx]; simp [mul_assoc]]
    simp [star_smul, smul_smul, mul_comm]
  have hQw : Q w = Q I := (convex_halfSpace_im_gt 0).is_const_of_fderivWithin_eq_zero
    (fun u hu => (hQd u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => by rw [fderivWithin_of_isOpen isOpen_upperHalfPlaneSet hu]; exact
        (hQd u hu).fderiv)
    hw hIm
  rw [← hQI, ← hQw]
  simp [Q]

/-- **Harmonic representatives are unique**: a twisted holomorphic form whose periods are a
coboundary vanishes. -/
theorem eq_zero_of_harmonicPeriod_eq_coboundary (hg : 2 ≤ g)
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h)
    {ρ : IrreducibleRep g n d} {f : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hf : IsAdjointDifferential h ρ f) {X : Matrix (Fin n) (Fin n) ℂ}
    (hper : ∀ x, harmonicPeriod h hh hf (PresentedGroup.of (some x)) =
      ρ.holonomy (FreeGroup.of x) * X * star (ρ.holonomy (FreeGroup.of x)) - X)
    (z : UpperHalfPlane) : f z = 0 := by
  obtain ⟨ι, hι, hpc⟩ := exists_surfaceHom hg hh
  obtain ⟨P, hPs, -, -, hdP, hPe⟩ := exists_skewPrimitive hh hf
  set P' : ℂ → EuclideanSpace ℂ (Fin n × Fin n) := fun w => P w + toVec X with hP'
  -- the normalised primitive is invariant
  have hgen : ∀ x, ∀ w ∈ upperHalfPlaneSet, P' (moebius (ι (PresentedGroup.of x)) w) =
      adjointRep ρ (PresentedGroup.of x) (P' w) := fun x w hw => by
    simp only [hP', map_add, hι, hPe x w hw, hper, map_sub]
    rw [show (PresentedGroup.of x : RelatorGroup g) = PresentedGroup.mk _ (FreeGroup.of x) from rfl,
      adjointRep_mk]
    abel
  have hinv : IsAffineEquivariant ι (adjointRep ρ) (fun γ => (0 : EuclideanSpace ℂ (Fin n × Fin n))
      - adjointRep ρ γ 0) P' := by
    intro γ w hw
    let H : Subgroup (RelatorGroup g) :=
      { carrier := {γ | ∀ w ∈ upperHalfPlaneSet, P' (moebius (ι γ) w) = adjointRep ρ γ (P' w)}
        one_mem' := fun w hw => by simp [moebius_one hw]
        mul_mem' := fun {a b} ha hb w hw => by
          rw [map_mul, moebius_mul _ _ hw, ha _ (moebius_mem _ hw), hb w hw, map_mul,
            LinearIsometryEquiv.mul_def, LinearIsometryEquiv.trans_apply]
        inv_mem' := fun {a} ha w hw => by
          have e := ha _ (moebius_mem (ι a⁻¹) hw)
          rw [map_inv, moebius_moebius_inv _ hw] at e
          rw [e, ← LinearIsometryEquiv.trans_apply, ← LinearIsometryEquiv.mul_def, ← map_mul,
            inv_mul_cancel, map_one, map_inv]
          rfl }
    simp only [map_zero, sub_zero, zero_add]
    exact PresentedGroup.generated_by _ H (fun x => hgen x) γ w hw
  have hdP' : ∀ w, dz P' w = dz P w ∧ dzbar P' w = dzbar P w := fun w => by
    simp [dz, dzbar, hP', fderiv_add_const]
  have hfv : DifferentiableOn ℂ (fun w => toVec (f w)) upperHalfPlaneSet :=
    differentiableOn_euclidean.2 fun p => hf.1 p.1 p.2
  have h0 := harmonic_coboundary_eq_zero hpc hinv (hPs.add contDiffOn_const)
    (hfv.congr fun w hw => (hdP' w).1.trans (hdP w hw).1) (fun v => by
      have e : ∀ w ∈ upperHalfPlaneSet,
          inner ℂ (dzbar P' w) v = -∑ p : Fin n × Fin n, v p * f w p.2 p.1 := fun w hw => by
        rw [(hdP' w).2, (hdP w hw).2, inner_neg_left]
        simp [PiLp.inner_apply, Fintype.sum_prod_type, Matrix.star_apply]
      exact ((DifferentiableOn.fun_sum fun p _ => (hf.1 p.2 p.1).const_mul (v p)).neg).congr e)
    (z := (z : ℂ)) z.im_pos
  rw [(hdP' _).1, (hdP _ z.im_pos).1] at h0
  exact toVec.injective (by rw [map_zero]; exact h0.1)

end LowDimensionalTopology.TwistedHodge
