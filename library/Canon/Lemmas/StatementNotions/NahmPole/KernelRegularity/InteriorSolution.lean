/-
Kernel elements are classical solutions in the interior.
-/
import Canon.Gauge.NahmPole.KernelElement
import Canon.Lemmas.Analysis.DiracSystem.LocalSolution
import Canon.Lemmas.Analysis.NahmPole.AnnihilatorCompact
import Canon.Lemmas.Gauge.NahmPole.LocalModel.BlockSystem
import Canon.Lemmas.FurtherTheory.NahmPole.TransposePairing
import Canon.Lemmas.StatementNotions.NahmPole.Polyhomogeneous.SystemChange
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Kernel elements in the interior

A weak solution of the linearised equations in `y^λ L²` is, in the blocks of an orthonormal coframe
and a gauge, a weak solution of a first order system of Dirac type.  So it is almost everywhere a
smooth function that solves this system at every point.

## Main results

* `KapustinWitten.IsKernelElement.weakSystem_frameReading`: the weak system.
* `KapustinWitten.IsKernelElement.exists_systemOp_eq_zero`: the solution of the system.
-/

open Set MeasureTheory Filter Topology NahmPole
open scoped Manifold ContDiff Bundle RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace KapustinWitten

/-- A function that vanishes where a compactly supported one does is smooth if it is smooth on an
open set around that support. -/
theorem contDiff_of_tsupport_subset {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {U : Set Coord} (hU : IsOpen U) {φ : Coord → E} {f : Coord → F}
    (hs : tsupport φ ⊆ U) (hf : ContDiffOn ℝ ∞ f U) (h0 : ∀ z, φ z = 0 → f z = 0) :
    ContDiff ℝ ∞ f := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  by_cases hz : z ∈ tsupport φ
  · exact hf.contDiffAt (hU.mem_nhds (hs hz))
  · refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hz] with y hy
    exact h0 y (image_eq_zero_of_notMem_tsupport hy)

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  [FiniteDimensional ℝ 𝔸] [CompleteSpace 𝔸] {G : Submonoid 𝔸}
  {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : W => TangentSpace (𝓡∂ 4) x)}
  {F : Fields P} {𝒰 : Atlas P o} {lam : ℝ}
  {ψ : Fin 𝒰.size → Coord → (Fin 4 → 𝔸) × (Fin 4 → 𝔸)}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {c : Fin 𝒰.size} {e : Coord → Matrix (Fin 4) (Fin 4) ℝ} {u v : Coord → 𝔸}
  (h : IsGaugedCoframe g (𝒰.chart c) G e u v) {inc : V →ₗ[ℝ] 𝔸} {proj : 𝔸 →ₗ[ℝ] V}
  (hinc : LinearMap.range inc = Submodule.span ℝ (Gauge.lieAlgebra G))
  (hproj : ∀ X, proj (inc X) = X)
  (hlie : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
    ∀ Y ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
      X * Y - Y * X ∈ Submodule.span ℝ (Gauge.lieAlgebra G))

include h hinc hproj hlie

omit [CompleteSpace 𝔸] in
/-- The coefficients of the system through those of the linearisation. -/
theorem frameValueInv_principal_zeroth {z : Coord} (hz : z ∈ 𝒰.region c) (x : Blocks V) :
    (∀ μ, frameValueInv e u v proj z
        (WeakEquation.principal g F 𝒰 c μ z (frameField e u v inc z x)) =
        frameSymbol e μ z x) ∧
      frameValueInv e u v proj z (WeakEquation.zeroth g F 𝒰 c z (frameField e u v inc z x) +
          ∑ μ, WeakEquation.principal g F 𝒰 c μ z
            (fderiv ℝ (frameField e u v inc) z (Pi.single μ 1) x)) =
        frameZero g F (𝒰.chart c) (𝒰.triv c) e u v inc proj z x := by
  have hd : z ∈ domain (𝒰.chart c) := hz.1.1
  have key := fun (y : Blocks V) dy => congrArg (frameValueInv e u v proj z)
    (h.linearizationAt_frameField F (i := 𝒰.triv c) hinc hproj hlie hd hz.2 y dy)
  simp only [h.frameValueInv_frameValue hproj hd] at key
  have hsplit : ∀ (p : (Fin 4 → 𝔸) × (Fin 4 → 𝔸)) (q : Fin 4 → (Fin 4 → 𝔸) × (Fin 4 → 𝔸)),
      linearization g F (𝒰.chart c) (𝒰.triv c) z
        ((p.1, fun μ => (q μ).1), (p.2, fun μ => (q μ).2)) =
        WeakEquation.zeroth g F 𝒰 c z p + ∑ μ, WeakEquation.principal g F 𝒰 c μ z (q μ) := by
    intro p q
    simp only [WeakEquation.zeroth, WeakEquation.principal, LinearMap.comp_apply, ← map_sum,
      ← map_add]
    refine congrArg (linearizationMap _ _ _ _) ?_
    have hd : ∑ μ, LinearMap.single ℝ (fun _ : Fin 4 => (Fin 4 → 𝔸) × (Fin 4 → 𝔸)) μ (q μ) = q :=
      by simpa using Finset.univ_sum_single q
    rw [hd]
    simp [valueJet, derivJet]
  simp only [hsplit] at key
  refine ⟨fun μ => ?_, ?_⟩
  · have h1 := key 0 (Pi.single μ x)
    simp only [map_zero, zero_add, add_zero] at h1
    rw [Finset.sum_eq_single μ (fun ν _ hν => by simp [hν]) (by simp),
      Finset.sum_eq_single μ (fun ν _ hν => by simp [hν]) (by simp)] at h1
    simpa using h1
  · have h1 := key x 0
    simpa using h1

omit [CompleteSpace 𝔸] in
/-- **The transposed equation against a test covector**: with the coefficients of a covector field
`⟪φ, I ·⟫` in a basis as test functions it is minus the weak system. -/
theorem sum_coord_transposed_eq {φ : Coord → Blocks V} {z : Coord} (hz : z ∈ 𝒰.region c)
    (hφ : DifferentiableAt ℝ φ z) {p : (Fin 4 → 𝔸) × (Fin 4 → 𝔸)} (hp : p ∈ fieldValues G)
    {ι : Type*} [Fintype ι] (C : ι → Target 𝔸 →L[ℝ] ℝ) {η : ι → Coord → ℝ}
    (hη : ∀ k, ContDiff ℝ ∞ (η k))
    (hsum : ∀ y q, ∑ k, η k y * C k q = ⟪φ y, frameValueInv e u v proj y q⟫) :
    transposedLinearization g F (𝒰.chart c) (𝒰.triv c) (fun y => ∑ k, η k y • C k) z p =
      -((∑ μ, ⟪fderiv ℝ φ z (Pi.single μ 1),
          frameSymbol e μ z (frameReading e u v proj z p)⟫) +
        ⟪φ z, ((∑ μ, fderiv ℝ (frameSymbol (V := V) e μ) z (Pi.single μ 1)) -
          frameZero g F (𝒰.chart c) (𝒰.triv c) e u v inc proj z)
            (frameReading e u v proj z p)⟫) := by
  rw [FurtherTheory.TransposePairing.transpose_sum g F 𝒰 c C hη hz p]
  have hO : IsOpen (𝒰.region c) := 𝒰.isOpen_region c
  have hOd : 𝒰.region c ⊆ domain (𝒰.chart c) := fun z hz => hz.1.1
  obtain ⟨hM, -, -, hI⟩ := h.contDiffOn_frame inc proj
  set x := frameReading e u v proj z p
  have hx : frameField e u v inc z x = p := h.frameField_frameReading hinc hproj (hOd hz) hp
  obtain ⟨h1, h2⟩ := frameValueInv_principal_zeroth h hinc hproj hlie (F := F) hz x
  set P := fun μ y => (WeakEquation.principal g F 𝒰 c μ y).toContinuousLinearMap
  have hP : ∀ μ, DifferentiableAt ℝ (P μ) z := fun μ =>
    ((WeakEquation.contDiffOn_principalMap g F 𝒰 c μ).contDiffAt
      (hO.mem_nhds hz)).differentiableAt (by simp)
  have hMd : DifferentiableAt ℝ (frameField e u v inc) z :=
    ((hM.mono hOd).contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
  have hId : DifferentiableAt ℝ (frameValueInv e u v proj) z :=
    ((hI.mono hOd).contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
  have had : ∀ μ, DifferentiableAt ℝ (frameSymbol (V := V) e μ) z := fun μ =>
    (((h.contDiffOn_frameSymbol (V := V) μ).mono hOd).contDiffAt
      (hO.mem_nhds hz)).differentiableAt (by simp)
  have hdsum : ∀ (v' : Coord) q, ∑ k, fderiv ℝ (η k) z v' * C k q =
      fderiv ℝ (fun y => ⟪φ y, frameValueInv e u v proj y q⟫) z v' := fun v' q => by
    rw [← show (fun y => ∑ k, η k y * C k q) = fun y => ⟪φ y, frameValueInv e u v proj y q⟫ from
      funext fun y => hsum y q,
      fderiv_fun_sum fun k _ => (((hη k).differentiable (by simp) z).mul_const _),
      _root_.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [fderiv_mul_const ((hη k).differentiable (by simp) z)]
    simp [mul_comm]
  -- the derivative of the identity for the symbols
  have hD : ∀ μ, fderiv ℝ (fun y => ⟪φ y, frameValueInv e u v proj y (P μ z p)⟫) z
        (Pi.single μ 1) + ⟪φ z, frameValueInv e u v proj z
          (fderiv ℝ (P μ) z (Pi.single μ 1) p)⟫ =
      ⟪fderiv ℝ φ z (Pi.single μ 1), frameSymbol e μ z x⟫ +
        ⟪φ z, fderiv ℝ (frameSymbol (V := V) e μ) z (Pi.single μ 1) x⟫ -
        ⟪φ z, frameValueInv e u v proj z
          (P μ z (fderiv ℝ (frameField e u v inc) z (Pi.single μ 1) x))⟫ := by
    intro μ
    have heq : (fun y => frameValueInv e u v proj y (P μ y (frameField e u v inc y x))) =ᶠ[𝓝 z]
        fun y => frameSymbol e μ y x :=
      eventually_of_mem (hO.mem_nhds hz) fun y hy =>
        (frameValueInv_principal_zeroth h hinc hproj hlie (F := F) hy x).1 μ
    have hd1 := (hId.hasFDerivAt.clm_apply ((hP μ).hasFDerivAt.clm_apply
      (hMd.hasFDerivAt.clm_apply (hasFDerivAt_const x z)))).congr_of_eventuallyEq heq.symm
    have hd2 := DFunLike.congr_fun
      (hd1.unique ((had μ).hasFDerivAt.clm_apply (hasFDerivAt_const x z))) (Pi.single μ 1 : Coord)
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      zero_apply, map_zero, zero_add, hx] at hd2
    have hI1 : frameValueInv e u v proj z (P μ z p) = frameSymbol e μ z x := by
      rw [← hx]
      exact h1 μ
    rw [fderiv_inner_apply ℝ hφ (hId.clm_apply (differentiableAt_const _)),
      fderiv_clm_apply hId (differentiableAt_const _), ← hd2, hI1]
    simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add,
      ContinuousLinearMap.flip_apply, inner_add_right, map_add]
    ring
  have hTk : ∀ k, η k z • linearization g F (𝒰.chart c) (𝒰.triv c) z ((p.1, 0), (p.2, 0)) -
      ∑ μ, fderiv ℝ (fun v => η k v • linearization g F (𝒰.chart c) (𝒰.triv c) v
        ((0, Pi.single μ p.1), (0, Pi.single μ p.2))) z (Pi.single μ 1) =
      η k z • WeakEquation.zeroth g F 𝒰 c z p -
        ∑ μ, (fderiv ℝ (η k) z (Pi.single μ 1) • P μ z p +
          η k z • fderiv ℝ (P μ) z (Pi.single μ 1) p) := fun k => by
    rw [WeakEquation.transpose_eq]
    simp only [WeakEquation.fderiv_smul_principal g F 𝒰 c (hη k) hz]
    rfl
  have hZ : ⟪φ z, frameValueInv e u v proj z (WeakEquation.zeroth g F 𝒰 c z p)⟫ +
      ∑ μ, ⟪φ z, frameValueInv e u v proj z
        (P μ z (fderiv ℝ (frameField e u v inc) z (Pi.single μ 1) x))⟫ =
      ⟪φ z, frameZero g F (𝒰.chart c) (𝒰.triv c) e u v inc proj z x⟫ := by
    rw [← hx, ← inner_sum, ← inner_add_right, ← map_sum, ← map_add]
    exact congrArg _ h2
  simp only [hTk, map_sub, map_sum, map_add, map_smul, smul_eq_mul, Finset.sum_sub_distrib]
  rw [hsum, Finset.sum_comm]
  simp only [Finset.sum_add_distrib, hsum, hdsum]
  have hDs := Finset.sum_congr rfl fun μ (_ : μ ∈ Finset.univ) => hD μ
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hDs
  simp only [sub_apply, inner_sub_right, _root_.sum_apply, inner_sum]
  linarith

variable (hψ : IsKernelElement g F 𝒰 lam ψ)
include hψ

omit hinc hproj hlie in
/-- The blocks of a kernel element are square integrable on compact parts of the region. -/
theorem memLp_frameReading {K : Set Coord} (hK : K ⊆ 𝒰.region c) (hKc : IsCompact K) :
    MemLp (fun z => frameReading e u v proj z (ψ c z)) 2 (volume.restrict K) := by
  obtain ⟨-, hN, -, -⟩ := h.contDiffOn_frame (V := V) 0 proj
  have hOd : 𝒰.region c ⊆ domain (𝒰.chart c) := fun z hz => hz.1.1
  have hy : ContinuousOn (fun z : Coord => z 3 ^ lam • frameReading e u v proj z) K :=
    ((continuous_apply 3).continuousOn.rpow_const fun z hz => Or.inl (hK hz).2.ne').smul
      ((hN.mono hOd).continuousOn.mono hK)
  obtain ⟨B, hB⟩ := hKc.exists_bound_of_continuousOn hy
  have hm := (hψ.memLp c).mono_measure (Measure.restrict_mono hK le_rfl)
  have e1 : ∀ z ∈ K, (z 3 ^ lam • frameReading e u v proj z) (z 3 ^ (-lam) • ψ c z) =
      frameReading e u v proj z (ψ c z) :=
    fun z hz => by simp [smul_smul, ← Real.rpow_add (hK hz).2]
  refine hm.of_le_mul (c := B) ((isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
    ((hy.aestronglyMeasurable hKc.measurableSet).prodMk hm.aestronglyMeasurable)).congr
    ((ae_restrict_iff' hKc.measurableSet).2 (ae_of_all _ e1))) ?_
  refine (ae_restrict_iff' hKc.measurableSet).2 (ae_of_all _ fun z hz => ?_)
  rw [← e1 z hz]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (hB z hz) (norm_nonneg _))

/-- **The weak equation on the blocks.** -/
theorem IsKernelElement.weakSystem_frameReading {φ : Coord → Blocks V} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ 𝒰.region c) :
    (∑ μ, ∫ z, ⟪fderiv ℝ φ z (Pi.single μ 1),
        frameSymbol e μ z (frameReading e u v proj z (ψ c z))⟫) +
      ∫ z, ⟪φ z, ((∑ μ, fderiv ℝ (frameSymbol (V := V) e μ) z (Pi.single μ 1)) -
        frameZero g F (𝒰.chart c) (𝒰.triv c) e u v inc proj z)
          (frameReading e u v proj z (ψ c z))⟫ = 0 := by
  have hO : IsOpen (𝒰.region c) := 𝒰.isOpen_region c
  have hOd : 𝒰.region c ⊆ domain (𝒰.chart c) := fun z hz => hz.1.1
  have hOp : 𝒰.region c ⊆ domain (𝒰.chart c) ∩ {z | 0 < z 3} := fun z hz => ⟨hz.1.1, hz.2⟩
  obtain ⟨-, -, -, hI⟩ := h.contDiffOn_frame inc proj
  have ha : ∀ μ, ContDiffOn ℝ ∞ (frameSymbol (V := V) e μ) (𝒰.region c) := fun μ =>
    (h.contDiffOn_frameSymbol μ).mono hOd
  set b := frameZero g F (𝒰.chart c) (𝒰.triv c) e u v inc proj
  have hb : ContinuousOn b (𝒰.region c) := ((h.contDiffOn_frameZero (inc := inc) (proj := proj) F
    (𝒰.isOrientedChart c) (𝒰.source_subset c)).mono hOp).continuousOn
  set w := fun z => frameReading e u v proj z (ψ c z)
  let bas := Module.finBasis ℝ (Target 𝔸)
  set η : Fin (Module.finrank ℝ (Target 𝔸)) → Coord → ℝ :=
    fun k z => ⟪φ z, frameValueInv e u v proj z (bas k)⟫
  have hη : ∀ k, ContDiff ℝ ∞ (η k) := fun k => contDiff_of_tsupport_subset hO hφs
    (hφ.contDiffOn.inner ℝ ((hI.mono hOd).clm_apply contDiffOn_const))
    fun z hz => by simp [η, hz]
  set C := fun k => LinearMap.toContinuousLinearMap (bas.coord k)
  have hsum : ∀ z q, ∑ k, η k z * C k q = ⟪φ z, frameValueInv e u v proj z q⟫ := fun z q => by
    calc _ = ⟪φ z, frameValueInv e u v proj z (∑ k, bas.repr q k • bas k)⟫ := by
          simp [η, C, inner_sum, inner_smul_right, map_sum, mul_comm, -Module.Basis.sum_repr]
      _ = _ := by rw [bas.sum_repr q]
  set θ : Coord → Target 𝔸 →L[ℝ] ℝ := fun z => ∑ k, η k z • C k
  have hθs : Function.support θ ⊆ Function.support φ := fun z hz hz' =>
    hz (Finset.sum_eq_zero fun k _ => by simp [η, hz'])
  have hzero : ∫ z in 𝒰.region c,
      transposedLinearization g F (𝒰.chart c) (𝒰.triv c) θ z (ψ c z) = 0 :=
    hψ.integral_eq_zero c θ (ContDiff.sum fun k _ => (hη k).smul contDiff_const)
      (hφc.mono hθs) ((closure_mono hθs).trans hφs)
  set R := fun z => (∑ μ, ⟪fderiv ℝ φ z (Pi.single μ 1), frameSymbol e μ z (w z)⟫) +
    ⟪φ z, ((∑ μ, fderiv ℝ (frameSymbol (V := V) e μ) z (Pi.single μ 1)) - b z) (w z)⟫
  have hR : ∫ z in 𝒰.region c, R z = 0 := by
    rw [← neg_eq_zero, ← integral_neg, ← hzero]
    refine setIntegral_congr_ae hO.measurableSet ?_
    filter_upwards [(ae_restrict_iff' hO.measurableSet).1 (hψ.mem_fieldValues c)] with z hz hzO
    exact (sum_coord_transposed_eq h hinc hproj hlie hzO (hφ.differentiable (by simp) z)
      (hz hzO) C hη hsum).symm
  -- integrability of the parts
  have hint' : ∀ {B : Coord → Blocks V →L[ℝ] Blocks V} {p : Coord → Blocks V},
      ContinuousOn B (𝒰.region c) → Continuous p → (∀ z ∉ tsupport φ, p z = 0) →
      Integrable (fun z => ⟪p z, B z (w z)⟫) := fun {B p} hB hp h0 => by
    refine (NahmPole.integrable_inner_of_memLp hφc.isCompact
      (q := fun z => ContinuousLinearMap.adjoint (B z) (p z))
      ((ContinuousLinearMap.adjoint.continuous.comp_continuousOn (hB.mono hφs)).clm_apply
        hp.continuousOn) (fun z hz => by simp [h0 z hz])
      (memLp_frameReading h hψ (proj := proj) hφs hφc.isCompact)).congr
      (Eventually.of_forall fun z => ?_)
    exact ContinuousLinearMap.adjoint_inner_left _ _ _
  have i1 : ∀ μ, Integrable fun z => ⟪fderiv ℝ φ z (Pi.single μ 1), frameSymbol e μ z (w z)⟫ :=
    fun μ => hint' (ha μ).continuousOn ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
      fun z hz => by simp [fderiv_of_notMem_tsupport ℝ hz]
  have i2 : Integrable fun z =>
      ⟪φ z, ((∑ μ, fderiv ℝ (frameSymbol (V := V) e μ) z (Pi.single μ 1)) - b z) (w z)⟫ :=
    hint' (((continuousOn_finsetSum _ fun μ _ =>
      ((ha μ).continuousOn_fderiv_of_isOpen hO (by simp)).clm_apply continuousOn_const)).sub hb)
      hφ.continuous fun z hz => image_eq_zero_of_notMem_tsupport hz
  have hRO : ∀ z ∉ 𝒰.region c, R z = 0 := fun z hz => by
    have hzs : z ∉ tsupport φ := fun hs => hz (hφs hs)
    simp [R, image_eq_zero_of_notMem_tsupport hzs, fderiv_of_notMem_tsupport ℝ hzs]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hRO] at hR
  rw [← integral_finsetSum _ fun μ _ => i1 μ,
    ← integral_add (integrable_finsetSum _ fun μ _ => i1 μ) i2]
  exact hR

/-- **The solution of the system.**  A kernel element is almost everywhere the field of a smooth
solution of the system on the blocks. -/
theorem IsKernelElement.exists_systemOp_eq_zero :
    ∃ U : Coord → Blocks V, ContDiffOn ℝ ∞ U (𝒰.region c) ∧
      (∀ z ∈ 𝒰.region c, systemOp (frameSymbol e)
        (frameZero g F (𝒰.chart c) (𝒰.triv c) e u v inc proj) U z = 0) ∧
      (∀ᵐ z ∂volume.restrict (𝒰.region c), frameField e u v inc z (U z) = ψ c z) := by
  have hO : IsOpen (𝒰.region c) := 𝒰.isOpen_region c
  have hOd : 𝒰.region c ⊆ domain (𝒰.chart c) := fun z hz => hz.1.1
  have hOp : 𝒰.region c ⊆ domain (𝒰.chart c) ∩ {z | 0 < z 3} := fun z hz => ⟨hz.1.1, hz.2⟩
  have ha : ∀ μ, ContDiffOn ℝ ∞ (frameSymbol (V := V) e μ) (𝒰.region c) := fun μ =>
    (h.contDiffOn_frameSymbol μ).mono hOd
  set b := frameZero g F (𝒰.chart c) (𝒰.triv c) e u v inc proj
  set b' := fun z => (∑ μ, fderiv ℝ (frameSymbol (V := V) e μ) z (Pi.single μ 1)) - b z
  have hb' : ContDiffOn ℝ ∞ b' (𝒰.region c) := (ContDiffOn.sum fun μ _ =>
    ((ha μ).fderiv_of_isOpen hO le_rfl).clm_apply contDiffOn_const).sub
      ((h.contDiffOn_frameZero (inc := inc) (proj := proj) F (𝒰.isOrientedChart c)
        (𝒰.source_subset c)).mono hOp)
  set w := fun z => frameReading e u v proj z (ψ c z)
  have hweak := fun φ hφ hφc hφs =>
    hψ.weakSystem_frameReading h hinc hproj hlie (φ := φ) hφ hφc hφs
  obtain ⟨U, hU, hUe⟩ := DiracSystem.exists_contDiffOn_ae_eq_of_compact (μ := volume)
    (a := frameSymbol (V := V) e) (G := fun i j z => (gram g (𝒰.chart c) z)⁻¹ i j)
    (Pi.basisFun ℝ (Fin 4)) hO ha (fun i j z hz p q => h.inner_frameSymbol_add (hOd hz) i j p q)
    (fun i j => (contDiffOn_gram_inv g (𝒰.isOrientedChart c) i j).mono hOd)
    (fun z hz p hp => h.sum_gram_inv_pos (hOd hz) hp) hb'
    (w := w) (fun K hK hKc => memLp_frameReading h hψ hK hKc)
    (fun φ hφ hφc hφs => by simpa only [Pi.basisFun_apply] using hweak φ hφ hφc hφs)
  have hUe' := (ae_restrict_iff' hO.measurableSet).1 hUe
  refine ⟨U, hU, fun z hz => ?_, ?_⟩
  · have heq := DiracSystem.sum_fderiv_apply_eq_of_weak (μ := volume)
      (fun i : Fin 4 => (Pi.single i 1 : Coord)) hO (fun μ => (ha μ).of_le (by simp))
      hb'.continuousOn (hU.of_le (by simp)) (fun φ hφ hφc hφs => ?_) hz
    · have hd : ∀ μ, fderiv ℝ (fun y => frameSymbol e μ y (U y)) z (Pi.single μ 1) =
          frameSymbol e μ z (fderiv ℝ U z (Pi.single μ 1)) +
            fderiv ℝ (frameSymbol (V := V) e μ) z (Pi.single μ 1) (U z) := fun μ => by
        rw [fderiv_clm_apply (((ha μ).contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp))
          ((hU.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp))]
        simp
      simp only [hd, Finset.sum_add_distrib, b', sub_apply, _root_.sum_apply] at heq
      rw [systemOp, ← add_right_cancel_iff (a := ∑ μ, fderiv ℝ (frameSymbol (V := V) e μ) z
        (Pi.single μ 1) (U z)), zero_add, add_right_comm, heq, sub_add_cancel]
    · have hswap : ∀ {p : Coord → Blocks V} {B : Coord → Blocks V →L[ℝ] Blocks V},
          (∀ y ∉ tsupport φ, p y = 0) → ∫ y, ⟪p y, B y (U y)⟫ = ∫ y, ⟪p y, B y (w y)⟫ :=
        fun {p B} hp => integral_congr_ae (hUe'.mono fun y hy => by
          by_cases hs : y ∈ tsupport φ
          · simp only [hy (hφs hs)]
          · simp [hp y hs])
      have hd0 : ∀ μ : Fin 4, ∀ y ∉ tsupport φ, fderiv ℝ φ y (Pi.single μ 1) = 0 :=
        fun μ y hy => by simp [fderiv_of_notMem_tsupport ℝ hy]
      rw [hswap fun y hy => image_eq_zero_of_notMem_tsupport hy,
        Finset.sum_congr rfl fun μ _ => hswap (hd0 μ)]
      exact hweak φ hφ hφc hφs
  · filter_upwards [hUe, hψ.mem_fieldValues c, ae_restrict_mem hO.measurableSet] with z h1 h2 h3
    rw [h1]
    exact h.frameField_frameReading hinc hproj (hOd h3) h2

end KapustinWitten

end
