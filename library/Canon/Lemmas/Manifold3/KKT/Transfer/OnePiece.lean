/-
The integral over configurations of a form supported in one piece.
-/
import Canon.Lemmas.Manifold3.KKT.Transfer.Piece

/-!
# The integral of a form supported in one piece

A form of top degree which vanishes at configurations outside a piece and is integrable in the
coordinates of the piece has as integral over the configurations the sign of the piece times its
integral in these coordinates.

## Main results

* `Manifold3.KKT.isIntegralOverConfigurations_pieceIntegral`.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Module MeasureTheory Manifold Jacobi Jacobi.PointClusters Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold3.KKT

open Jacobi.Diagram (IsIntegralOverConfigurations configurationChartFrame configurationSign
  configurationChartDomain weightedIntegrand)

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : E3 → M} {r ε : ℝ}
  {z : Fin m → M} {F : (Fin m → M) → (Fin m × Fin 3 → E3) → ℝ}

/-- The integral of `F` in the coordinates of a piece, with the sign of the piece. -/
def pieceIntegral (o : Manifold.Orientation (𝓡 3) M) (e : E3 → M) (z : Fin m → M) (ε : ℝ)
    (F : (Fin m → M) → (Fin m × Fin 3 → E3) → ℝ) : ℝ :=
  pieceSign o e z * ∫ w in pieceBox e z ε, F (pieceMap e z w) (pieceFrame e z w)

/-- The derivative of the coordinates about a point read in the chart at `c`. -/
def placeDeriv (e : E3 → M) (x c : M) (u : E3) : E3 →L[ℝ] E3 :=
  (tangentCoordChange (𝓡 3) (placeMap e x u) c (placeMap e x u)).comp
    (mfderiv 𝓘(ℝ, E3) (𝓡 3) (placeMap e x) u : E3 →L[ℝ] E3)

theorem tangentCoordChange_placeDeriv {x c : M} {u : E3}
    (hc : placeMap e x u ∈ (extChartAt (𝓡 3) c).source) (v : E3) :
    tangentCoordChange (𝓡 3) c (placeMap e x u) (placeMap e x u) (placeDeriv e x c u v) =
      mfderiv 𝓘(ℝ, E3) (𝓡 3) (placeMap e x) u v := by
  have hp := mem_extChartAt_source (I := 𝓡 3) (placeMap e x u)
  exact (tangentCoordChange_comp (I := 𝓡 3) ⟨⟨hp, hc⟩, hp⟩).trans
    (tangentCoordChange_self (I := 𝓡 3) hp)

/-- A form of top degree changes between products of charts by the Jacobian determinants. -/
theorem isTopForm_charts (hF : Diagram.IsLinearTopForm F) : ConfigurationPartition.IsTopForm F := by
  intro c d x hc hd
  let e₀ : Fin m × Fin 3 → E3 := fun a => EuclideanSpace.single a.2 1
  let C : M → Fin m → E3 →ₗ[ℝ] E3 := fun a v =>
    (tangentCoordChange (𝓡 3) a (x v) (x v)).toLinearMap
  have h1 := hF x e₀ fun v => C (c v) v
  have h2 := hF x e₀ fun v => C (d v) v
  change F x (fun a => C (c a.1) a.1 (e₀ a)) = _ * F x (fun a => C (d a.1) a.1 (e₀ a))
  rw [h1, h2, ← mul_assoc, ← Finset.prod_mul_distrib]
  refine congrArg (· * _) (Finset.prod_congr rfl fun v _ => ?_)
  rw [mul_comm, ContinuousLinearMap.det, ← LinearMap.det_comp]
  congr 1
  ext w : 1
  exact (tangentCoordChange_comp (I := 𝓡 3)
    ⟨⟨hc v, hd v⟩, mem_extChartAt_source (I := 𝓡 3) (x v)⟩).symm

section

variable (he : IsEndParametrisation o e) (hr : r ≤ 1) (hε : IsRadius e r z ε)
include he hr hε

/-- The signed coefficient in charts, times the absolute Jacobian, is the signed coefficient in
the coordinates of the piece. -/
theorem abs_det_mul_coefficient (hF : Diagram.IsLinearTopForm F) {w : Fin m → E3}
    (hw : w ∈ pieceBox e z ε) {c : Fin m → M}
    (hc : ∀ v, pieceMap e z w v ∈ (extChartAt (𝓡 3) (c v)).source) :
    |∏ v, (placeDeriv e (z v) (c v) (w v)).det| *
        (configurationSign o c (pieceMap e z w) *
          F (pieceMap e z w) (configurationChartFrame c (pieceMap e z w))) =
      pieceSign o e z * F (pieceMap e z w) (pieceFrame e z w) := by
  set x := pieceMap e z w with hx
  let L : Fin m → E3 →ₗ[ℝ] E3 := fun v => (placeDeriv e (z v) (c v) (w v)).toLinearMap
  let C : Fin m → E3 →ₗ[ℝ] E3 := fun v =>
    (tangentCoordChange (𝓡 3) (c v) (x v) (x v)).toLinearMap
  let e₀ : Fin m × Fin 3 → E3 := fun a => EuclideanSpace.single a.2 1
  have hCL : ∀ v u, C v (L v u) = mfderiv 𝓘(ℝ, E3) (𝓡 3) (placeMap e (z v)) (w v) u :=
    fun v u => tangentCoordChange_placeDeriv (hc v) u
  have hform : F x (pieceFrame e z w) =
      (∏ v, LinearMap.det (L v)) * F x (configurationChartFrame c x) := by
    have h1 : pieceFrame e z w = fun a => (C a.1 ∘ₗ L a.1) (e₀ a) :=
      funext fun a => (hCL a.1 (e₀ a)).symm
    rw [h1, hF x e₀ fun v => C v ∘ₗ L v,
      show configurationChartFrame c x = fun a => C a.1 (e₀ a) from rfl, hF x e₀ C]
    simp only [LinearMap.det_comp, Finset.prod_mul_distrib]
    ring
  change |∏ v, LinearMap.det (L v)| * _ = _
  rw [hform]
  by_cases h0 : ∏ v, LinearMap.det (L v) = 0
  · rw [h0]
    simp
  have hne : ∀ v, LinearMap.det (L v) ≠ 0 := fun v h =>
    h0 (Finset.prod_eq_zero (Finset.mem_univ v) h)
  have hsign : pieceSign o e z =
      (∏ v, (SignType.sign (LinearMap.det (L v)) : ℝ)) * configurationSign o c x := by
    rw [pieceSign, configurationSign, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    have h1 : (fun i => configurationChartFrame c x (v, Fin.cast finrank_euclideanSpace_fin i)) =
        fun i => tangentCoordChange (𝓡 3) (c v) (x v) (x v)
          (ConfigurationPartition.slotBasis i) := by
      funext i; rw [ConfigurationPartition.slotBasis_apply]; rfl
    rw [h1, ← Diagram.frameSign_tangentCoordChange_comp o (hc v) (L v) (hne v),
      ← frameSign_placeFrame he hr hε v (mem_closedBall_of_mem_pieceBox hw v)]
    congr 1
    funext i
    rw [ConfigurationPartition.slotBasis_apply]
    exact (hCL v _).symm
  have habs : |∏ v, LinearMap.det (L v)| =
      (∏ v, (SignType.sign (LinearMap.det (L v)) : ℝ)) * ∏ v, LinearMap.det (L v) := by
    rw [Finset.abs_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun v _ => (sign_mul_self _).symm
  rw [habs, hsign]
  ring

/-- The configurations of distinct points of a piece form an open set. -/
theorem isOpen_injectivePiece [T2Space M] :
    IsOpen {w | w ∈ pieceBox e z ε ∧ Injective (pieceMap e z w)} := by
  refine isOpen_iff_mem_nhds.2 fun w hw => ?_
  refine inter_mem ((isOpen_pieceBox e z ε).mem_nhds hw.1) ?_
  show ∀ᶠ x in 𝓝 w, Injective (pieceMap e z x)
  have h : ∀ᶠ x in 𝓝 w, ∀ a b : Fin m, a ≠ b → pieceMap e z x a ≠ pieceMap e z x b := by
    refine eventually_all.2 fun a => eventually_all.2 fun b => ?_
    by_cases hab : a = b
    · exact Eventually.of_forall fun x h => absurd hab h
    · exact (((continuousAt_pieceMap he hr hε hw.1 a).prodMk
        (continuousAt_pieceMap he hr hε hw.1 b)).eventually
          ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds (hw.2.ne hab))).mono
        fun x hx _ => hx
  exact h.mono fun x hx a b hab => by_contra fun hne => hx a b hne hab

/-- The distinct configurations of a piece that lie in given charts form an open set. -/
theorem isOpen_injectivePiece_inter [T2Space M] (c : Fin m → M) :
    IsOpen ({w | w ∈ pieceBox e z ε ∧ Injective (pieceMap e z w)} ∩
      {w | ∀ v, pieceMap e z w v ∈ (extChartAt (𝓡 3) (c v)).source}) := by
  refine isOpen_iff_mem_nhds.2 fun w hw =>
    inter_mem ((isOpen_injectivePiece he hr hε).mem_nhds hw.1) ?_
  show ∀ᶠ x in 𝓝 w, ∀ v, pieceMap e z x v ∈ (extChartAt (𝓡 3) (c v)).source
  exact eventually_all.2 fun v => (continuousAt_pieceMap he hr hε hw.1.1 v).preimage_mem_nhds
    ((isOpen_extChartAt_source (c v)).mem_nhds (hw.2 v))

/-- The change from the coordinates of a piece to charts. -/
theorem hasFDerivAt_pieceChart {w : Fin m → E3} (hw : w ∈ pieceBox e z ε) {c : Fin m → M}
    (hc : ∀ v, pieceMap e z w v ∈ (extChartAt (𝓡 3) (c v)).source) :
    HasFDerivAt (fun w v => extChartAt (𝓡 3) (c v) (pieceMap e z w v))
      (ContinuousLinearMap.pi fun v =>
        (placeDeriv e (z v) (c v) (w v)).comp (ContinuousLinearMap.proj v)) w := by
  refine hasFDerivAt_pi.2 fun v => ?_
  have hd : MDifferentiableAt 𝓘(ℝ, E3) (𝓡 3) (placeMap e (z v)) (w v) :=
    (contMDiffAt_placeMap_ball he hr hε v
      (mem_closedBall_of_mem_pieceBox hw v)).mdifferentiableAt (by simp)
  exact (Manifold.hasFDerivAt_extChartAt_comp (𝓡 3) hd (hc v)).comp
    (f := fun w : Fin m → E3 => w v) w (hasFDerivAt_apply v w)

/-- The change to charts is one to one. -/
theorem injOn_pieceChart (c : Fin m → M) :
    InjOn (fun w v => extChartAt (𝓡 3) (c v) (pieceMap e z w v))
      (pieceBox e z ε ∩ {w | ∀ v, pieceMap e z w v ∈ (extChartAt (𝓡 3) (c v)).source}) :=
  fun _ hw _ hw' h => injOn_pieceMap he hr hε hw.1 hw'.1 (funext fun v =>
    (extChartAt (𝓡 3) (c v)).injOn (hw.2 v) (hw'.2 v) (congrFun h v))

/-- The weighted integrand in charts, times the absolute Jacobian, in the coordinates of a
piece. -/
theorem abs_det_smul_weightedIntegrand (hF : Diagram.IsLinearTopForm F) (ρ : M → M → ℝ)
    {w : Fin m → E3} (hw : w ∈ pieceBox e z ε) {c : Fin m → M}
    (hc : ∀ v, pieceMap e z w v ∈ (extChartAt (𝓡 3) (c v)).source) :
    |(ContinuousLinearMap.pi fun v => (placeDeriv e (z v) (c v) (w v)).comp
        (ContinuousLinearMap.proj v) : (Fin m → E3) →L[ℝ] Fin m → E3).det| •
      weightedIntegrand o F ρ c (fun v => extChartAt (𝓡 3) (c v) (pieceMap e z w v)) =
      (∏ v, ρ (c v) (pieceMap e z w v)) *
        (pieceSign o e z * F (pieceMap e z w) (pieceFrame e z w)) := by
  have key := abs_det_mul_coefficient (o := o) he hr hε hF hw hc
  have hsymm : (fun v => (extChartAt (𝓡 3) (c v)).symm (extChartAt (𝓡 3) (c v)
      (pieceMap e z w v))) = pieceMap e z w :=
    funext fun v => (extChartAt (𝓡 3) (c v)).left_inv (hc v)
  rw [smul_eq_mul, show (ContinuousLinearMap.pi fun v => (placeDeriv e (z v) (c v) (w v)).comp
      (ContinuousLinearMap.proj v) : (Fin m → E3) →L[ℝ] Fin m → E3).det =
        ∏ v, (placeDeriv e (z v) (c v) (w v)).det from
    LinearMap.det_pi fun v => (placeDeriv e (z v) (c v) (w v) : E3 →ₗ[ℝ] E3)]
  simp only [weightedIntegrand, congrFun hsymm]
  linear_combination (∏ v, ρ (c v) (pieceMap e z w v)) * key

variable [T2Space M] [CompactSpace M]

/-- **The integral of a form supported in one piece** is the signed integral in its
coordinates. -/
theorem isIntegralOverConfigurations_pieceIntegral (hF : Diagram.IsLinearTopForm F)
    (hint : IntegrableOn (fun w => F (pieceMap e z w) (pieceFrame e z w)) (pieceBox e z ε))
    (hsupp : ∀ x, Injective x → x ∉ pieceMap e z '' pieceBox e z ε → ∀ u, F x u = 0) :
    IsIntegralOverConfigurations o F (pieceIntegral o e z ε F) := by
  classical
  intro ρ hρ
  let g : (Fin m → E3) → ℝ := fun w => F (pieceMap e z w) (pieceFrame e z w)
  let π : (Fin m → M) → (Fin m → E3) → ℝ := fun c w => ∏ v, ρ (c v) (pieceMap e z w v)
  let Φ : (Fin m → M) → (Fin m → E3) → Fin m → E3 := fun c w v =>
    extChartAt (𝓡 3) (c v) (pieceMap e z w v)
  let B : Set (Fin m → E3) := {w | w ∈ pieceBox e z ε ∧ Injective (pieceMap e z w)}
  let D : (Fin m → M) → Set (Fin m → E3) := fun c =>
    B ∩ {w | ∀ v, pieceMap e z w v ∈ (extChartAt (𝓡 3) (c v)).source}
  have hBo : IsOpen B := isOpen_injectivePiece he hr hε
  have hDo : ∀ c, IsOpen (D c) := isOpen_injectivePiece_inter he hr hε
  have hπc : ∀ c, ContinuousOn (π c) B := fun c => continuousOn_finsetProd _ fun v _ =>
    (ρ (c v)).contMDiff.continuous.comp_continuousOn fun w hw =>
      (continuousAt_pieceMap he hr hε hw.1 v).continuousWithinAt
  have hπ1 : ∀ c w, ‖π c w‖ ≤ 1 := fun c w => by
    rw [Real.norm_eq_abs]
    exact ConfigurationPartition.abs_prod_weight_le ρ c (pieceMap e z w)
  have hπ0 : ∀ c, ∀ w ∈ B \ D c, π c w = 0 := by
    rintro c w ⟨hwB, hwD⟩
    obtain ⟨v, hv⟩ : ∃ v, pieceMap e z w v ∉ (extChartAt (𝓡 3) (c v)).source := by
      by_contra h
      push Not at h
      exact hwD ⟨hwB, h⟩
    refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
    by_contra hne
    rw [extChartAt_source] at hv
    exact hv (hρ (c v) (subset_tsupport _ hne))
  have hBint : ∀ c, IntegrableOn (fun w => π c w * (pieceSign o e z * g w)) B := fun c =>
    ((hint.mono_set fun w hw => hw.1).const_mul _).bdd_mul (c := 1)
      ((hπc c).aestronglyMeasurable hBo.measurableSet) (Eventually.of_forall (hπ1 c))
  let Φ' : (Fin m → M) → (Fin m → E3) → (Fin m → E3) →L[ℝ] Fin m → E3 := fun c w =>
    ContinuousLinearMap.pi fun v =>
      (placeDeriv e (z v) (c v) (w v)).comp (ContinuousLinearMap.proj v)
  have hΦ : ∀ c, ∀ w ∈ D c, HasFDerivWithinAt (Φ c) (Φ' c w) (D c) w := fun c w hw =>
    (hasFDerivAt_pieceChart he hr hε hw.1.1 hw.2).hasFDerivWithinAt
  have hΦi : ∀ c, InjOn (Φ c) (D c) := fun c _ hw _ hw' h =>
    injOn_pieceChart he hr hε c ⟨hw.1.1, hw.2⟩ ⟨hw'.1.1, hw'.2⟩ h
  have hsymm : ∀ c, ∀ w ∈ D c,
      (fun v => (extChartAt (𝓡 3) (c v)).symm (Φ c w v)) = pieceMap e z w := fun c w hw =>
    funext fun v => (extChartAt (𝓡 3) (c v)).left_inv (hw.2 v)
  have hpt : ∀ c, ∀ w ∈ D c,
      |(Φ' c w).det| • weightedIntegrand o F (fun a b => ρ a b) c (Φ c w) =
        π c w * (pieceSign o e z * g w) := fun c w hw =>
    abs_det_smul_weightedIntegrand he hr hε hF (fun a b => ρ a b) hw.1.1 hw.2
  have himg : ∀ c, Φ c '' D c ⊆ configurationChartDomain c := by
    rintro c _ ⟨w, hw, rfl⟩
    refine ⟨fun v => (extChartAt (𝓡 3) (c v)).map_source (hw.2 v), ?_⟩
    rw [hsymm c w hw]
    exact hw.1.2
  have hzero : ∀ c, ∀ y ∈ configurationChartDomain c \ Φ c '' D c,
      weightedIntegrand o F (fun a b => ρ a b) c y = 0 := by
    rintro c y ⟨⟨hy, hinj⟩, hyn⟩
    simp only [weightedIntegrand]
    rw [hsupp _ hinj ?_ _, mul_zero]
    rintro ⟨w, hw, hwx⟩
    have hwv := congrFun hwx
    refine hyn ⟨w, ⟨⟨hw, by rw [hwx]; exact hinj⟩,
      fun v => (hwv v).symm ▸ (extChartAt (𝓡 3) (c v)).map_target (hy v)⟩, funext fun v => ?_⟩
    change extChartAt (𝓡 3) (c v) (pieceMap e z w v) = y v
    rw [hwv]
    exact (extChartAt (𝓡 3) (c v)).right_inv (hy v)
  have hCm : ∀ c : Fin m → M, MeasurableSet (configurationChartDomain c) := fun c =>
    (ConfigurationPartition.isOpen_configurationChartDomain c).measurableSet
  have hIm : ∀ c, MeasurableSet (Φ c '' D c) := fun c =>
    measurable_image_of_fderivWithin (hDo c).measurableSet (hΦ c) (hΦi c)
  refine ⟨fun c => ?_, ?_⟩
  · have h1 : IntegrableOn (weightedIntegrand o F (fun a b => ρ a b) c) (Φ c '' D c) := by
      rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume (hDo c).measurableSet
        (hΦ c) (hΦi c)]
      exact ((hBint c).mono_set inter_subset_left).congr_fun (fun w hw => (hpt c w hw).symm)
        (hDo c).measurableSet
    have h2 : IntegrableOn (weightedIntegrand o F (fun a b => ρ a b) c)
        (configurationChartDomain c \ Φ c '' D c) :=
      integrableOn_zero.congr_fun (fun y hy => (hzero c y hy).symm) ((hCm c).diff (hIm c))
    exact (h1.union h2).mono_set fun y hy =>
      (em (y ∈ Φ c '' D c)).imp id fun h => ⟨hy, h⟩
  have hc : ∀ c : Fin m → M,
      ∫ y in configurationChartDomain c, weightedIntegrand o F (fun a b => ρ a b) c y =
        ∫ w in B, π c w * (pieceSign o e z * g w) := fun c => by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (hCm c) (himg c) (hzero c),
      integral_image_eq_integral_abs_det_fderiv_smul volume (hDo c).measurableSet (hΦ c) (hΦi c),
      setIntegral_congr_fun (hDo c).measurableSet (hpt c),
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hBo.measurableSet
        (inter_subset_left (t := {w | ∀ v, pieceMap e z w v ∈ (extChartAt (𝓡 3) (c v)).source}))
        fun w hw => by rw [hπ0 c w hw, zero_mul]]
  simp only [hc]
  have hfin : {a : M | (Function.support (ρ a)).Nonempty}.Finite :=
    ρ.locallyFinite.finite_nonempty_of_compact
  rw [finsum_eq_sum_of_support_subset (s := Fintype.piFinset fun _ : Fin m => hfin.toFinset),
    ← integral_finsetSum _ fun c _ => hBint c, pieceIntegral, ← integral_const_mul]
  · refine (setIntegral_congr_fun hBo.measurableSet fun w _ => ?_).trans (setIntegral_congr_set ?_)
    · show _ = pieceSign o e z * g w
      rw [← Finset.sum_mul, ← Finset.prod_univ_sum (fun _ : Fin m => hfin.toFinset)
        fun v a => ρ a (pieceMap e z w v),
        Finset.prod_eq_one fun v _ => ?_, one_mul]
      rw [← finsum_eq_sum_of_support_subset _ fun a ha => ?_]
      · exact ρ.sum_eq_one (mem_univ _)
      · exact hfin.mem_toFinset.2 ⟨_, ha⟩
    · filter_upwards [ae_injective_pieceMap he hr hε] with w hw
      exact propext ⟨fun h => h.1, fun h => ⟨h, hw h⟩⟩
  · intro c hcs
    refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun v => hfin.mem_toFinset.2 ?_)
    by_contra hv
    refine hcs (integral_eq_zero_of_ae (Eventually.of_forall fun w => ?_))
    have h0 : ρ (c v) (pieceMap e z w v) = 0 := by_contra fun h => hv ⟨_, h⟩
    show π c w * _ = 0
    rw [show π c w = 0 from Finset.prod_eq_zero (Finset.mem_univ v) h0, zero_mul]

/-- A form that has an integral over the configurations is integrable in the coordinates of
every piece. -/
theorem integrableOn_piece_of_isIntegralOverConfigurations (hF : Diagram.IsLinearTopForm F)
    {s : ℝ} (hs : IsIntegralOverConfigurations o F s) :
    IntegrableOn (fun w => pieceSign o e z * F (pieceMap e z w) (pieceFrame e z w))
      (pieceBox e z ε) := by
  classical
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source (𝓡 3) M
  let B : Set (Fin m → E3) := {w | w ∈ pieceBox e z ε ∧ Injective (pieceMap e z w)}
  let g : (Fin m → E3) → ℝ := fun w => pieceSign o e z * F (pieceMap e z w) (pieceFrame e z w)
  let π : (Fin m → M) → (Fin m → E3) → ℝ := fun c w => ∏ v, ρ (c v) (pieceMap e z w v)
  have hfin : {a : M | (Function.support (ρ a)).Nonempty}.Finite :=
    ρ.locallyFinite.finite_nonempty_of_compact
  have hB : IsOpen B := isOpen_injectivePiece he hr hε
  have hterm : ∀ c : Fin m → M, IntegrableOn (fun w => π c w * g w) B := by
    intro c
    set D := B ∩ {w | ∀ v, pieceMap e z w v ∈ (extChartAt (𝓡 3) (c v)).source}
    have hD : MeasurableSet D := (isOpen_injectivePiece_inter he hr hε c).measurableSet
    have himg : (fun w v => extChartAt (𝓡 3) (c v) (pieceMap e z w v)) '' D ⊆
        configurationChartDomain c := by
      rintro _ ⟨w, hw, rfl⟩
      refine ⟨fun v => (extChartAt (𝓡 3) (c v)).map_source (hw.2 v), ?_⟩
      simp only
      rw [show (fun v => (extChartAt (𝓡 3) (c v)).symm (extChartAt (𝓡 3) (c v)
          (pieceMap e z w v))) = pieceMap e z w from
        funext fun v => (extChartAt (𝓡 3) (c v)).left_inv (hw.2 v)]
      exact hw.1.2
    have h := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hD
      (fun w hw => (hasFDerivAt_pieceChart he hr hε hw.1.1 hw.2).hasFDerivWithinAt)
      (fun _ hw _ hw' h => injOn_pieceChart he hr hε c ⟨hw.1.1, hw.2⟩ ⟨hw'.1.1, hw'.2⟩ h)
      (weightedIntegrand o F (fun a b => ρ a b) c)).1 (((hs ρ hρ).1 c).mono_set himg)
    have hDg : IntegrableOn (fun w => π c w * g w) D := h.congr_fun
      (fun w hw => abs_det_smul_weightedIntegrand he hr hε hF (fun a b => ρ a b) hw.1.1 hw.2) hD
    have hrest : IntegrableOn (fun w => π c w * g w) (B \ D) := by
      refine integrableOn_zero.congr_fun (fun w hw => ?_) (hB.measurableSet.diff hD)
      obtain ⟨v, hv⟩ : ∃ v, pieceMap e z w v ∉ (extChartAt (𝓡 3) (c v)).source := by
        by_contra h
        push Not at h
        exact hw.2 ⟨hw.1, h⟩
      rw [extChartAt_source] at hv
      show 0 = π c w * g w
      rw [show π c w = 0 from Finset.prod_eq_zero (Finset.mem_univ v)
        (by_contra fun hne => hv (hρ (c v) (subset_tsupport _ hne))), zero_mul]
    exact (hDg.union hrest).mono_set fun w hw => (em (w ∈ D)).imp id fun h => ⟨hw, h⟩
  have hsum : IntegrableOn
      (fun w => ∑ c ∈ Fintype.piFinset fun _ : Fin m => hfin.toFinset, π c w * g w) B :=
    integrable_finsetSum _ fun c _ => hterm c
  refine (hsum.congr_fun (fun w _ => ?_) hB.measurableSet).congr_set_ae ?_
  · simp only [π, g]
    rw [← Finset.sum_mul, ← Finset.prod_univ_sum (fun _ : Fin m => hfin.toFinset)
      fun v a => ρ a (pieceMap e z w v), Finset.prod_eq_one fun v _ => ?_, one_mul]
    rw [← finsum_eq_sum_of_support_subset _ fun a ha => ?_]
    · exact ρ.sum_eq_one (mem_univ _)
    · exact hfin.mem_toFinset.2 ⟨_, ha⟩
  · filter_upwards [ae_injective_pieceMap he hr hε] with w hw
    exact propext ⟨fun h => ⟨h, hw h⟩, fun h => h.1⟩

end

end Manifold3.KKT

end
