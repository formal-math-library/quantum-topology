/-
The integral over the last point of a form supported in a pair of tree charts.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.TameDomination
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.OnePoint.ChartIntegral
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.OnePoint.Fibre
import Canon.Lemmas.RibbonGraph.Cutoff

/-!
# One piece of the integral over the last point

A monomial in the logarithms of the scales times a form on the blow-up space with compact support
in compatible charts has, integrated over the last point, the same shape: a sum of monomials
times pull-backs of smooth forms from the blow-up space of the other points.

## Main results

* `QuantisationTheory.BVBFV.ForgetPair.exists_fillDensity`: the pulled-back density.
* `QuantisationTheory.BVBFV.ForgetPair.exists_blowupForm_eq`: the coordinates back to the blow-up.
* `QuantisationTheory.BVBFV.ForgetPair.exists_lastPointIntegral_blowupForm`
-/

open MeasureTheory Set Function Filter Manifold
open scoped Manifold ContDiff Topology
open FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n m r D : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] (oN : Manifold.Orientation (𝓡 n) N)
  {ε : N → EuclideanSpace ℝ (Fin D)}

/-- A function with compact support in an open set where it is smooth is smooth. -/
theorem contDiff_of_tsupport_subset {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {s : Set E} (hs : IsOpen s)
    (hf : ContDiffOn ℝ ∞ f s) (hsupp : tsupport f ⊆ s) : ContDiff ℝ ∞ f :=
  contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : x ∈ s
    · exact hf.contDiffAt (hs.mem_nhds hx)
    · exact (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.1 fun h => hx (hsupp h))

omit [T2Space N] [CompactSpace N] in
/-- The sign of a chart frame is smooth, as it is locally constant. -/
theorem contDiffOn_chartSign_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : N)
    {g : E → N} {s : Set E} (hs : IsOpen s) (hg : ContinuousOn g s)
    (hgs : MapsTo g s (extChartAt (𝓡 n) c).source) :
    ContDiffOn ℝ ∞ (fun x => chartSign oN c (g x)) s := by
  intro x hx
  refine ContDiffAt.contDiffWithinAt ?_
  have hc : ContinuousOn (fun x => chartSign oN c (g x)) s :=
    (continuousOn_chartSign oN c).comp hg hgs
  have hev : (fun x' => chartSign oN c (g x')) =ᶠ[𝓝 x] fun _ => chartSign oN c (g x) := by
    filter_upwards [(hc.continuousAt (hs.mem_nhds hx)).eventually (Metric.ball_mem_nhds _ one_pos)]
      with x' hx'
    have h1 : ∀ x, |chartSign oN c x| = 1 := fun x => _root_.BVBFV.abs_frameSign _ _
    rcases abs_eq (zero_le_one) |>.1 (h1 (g x')) with h | h <;>
      rcases abs_eq (zero_le_one) |>.1 (h1 (g x)) with h' | h' <;>
      simp only [h, h', Real.dist_eq] at hx' ⊢ <;> norm_num at hx'
  exact contDiffAt_const.congr_of_eventuallyEq hev

namespace ForgetPair

variable (P : ForgetPair (n := n) ε m)
  {par : (Fin m → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) →
    Fin (m + 1) → EuclideanSpace ℝ (Fin n)}

omit [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] in
/-- A monomial in the scales of the immersed configuration is smooth up to the logarithms of the
relative scales. -/
theorem isLogSmoothOn_monomial {m : ℕ} (C : TreeChart (n := n) ε m) (p : Finset (Fin m) → ℕ) :
    IsLogSmoothOn C.tree.logScales C.coords (C.coords ∩ C.tree.posCoords)
      fun q => logarithmicMonomial (C.immersed q) p := by
  refine isLogSmoothOn_logarithmicMonomial (fun S hS => ?_) p
  obtain ⟨A, f, hf, hA⟩ := C.log_clusterScale S hS
  exact (isLogSmoothOn_sum_add A hf).congr fun q hq => hA q hq.1 hq.2

open Classical in
omit [T2Space N] [CompactSpace N] in
/-- **The pulled-back density.** Over the coordinates of the last point the density of a form
supported in the charts is, up to one sign, a sum of products of powers of logarithms with the
contractions of smooth forms of compact support on the coordinates. -/
theorem exists_fillDensity (hpar : P.upper.tree.IsFill P.isForgettable par)
    (h₁ : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε) (h₂ : Injective ε)
    (p : Finset (Fin (m + 1)) → ℕ)
    {Θ : BlowupSpace D (m + 1) → BlowupSpace D (m + 1) [⋀^Fin (r + n)]→L[ℝ] ℝ}
    (hΘ : ContDiff ℝ ∞ Θ) (hΘc : HasCompactSupport Θ) (hsupp : tsupport Θ ⊆ P.upper.domain) :
    ∃ (σ : ℝ) (J : ℕ) (pJ : Fin J → P.upper.tree.Node → ℕ)
      (η : Fin J → (Fin (m + 1) → EuclideanSpace ℝ (Fin n)) →
        (Fin (m + 1) → EuclideanSpace ℝ (Fin n)) [⋀^Fin (r + n)]→L[ℝ] ℝ),
      (∀ j, ContDiff ℝ ∞ (η j)) ∧ (∀ j, HasCompactSupport (η j)) ∧
      (∀ j q, q ∉ P.upper.coords → η j q = 0) ∧
      ∀ (y : Fin m → N) (a : EuclideanSpace ℝ (Fin n)), Injective y →
        blowupMap (ε ∘ y) ∈ P.lower.domain →
        par (P.lower.toCoords (blowupMap (ε ∘ y)), a) ∈ P.upper.tree.posCoords →
        par (P.lower.toCoords (blowupMap (ε ∘ y)), a) ∈ P.upper.coords →
        |(mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n)
              (P.fillPoint par (P.lower.toCoords (blowupMap (ε ∘ y)))) a :
            EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det| •
          lastPointDensity oN (blowupForm ε p Θ) y
            (P.fillPoint par (P.lower.toCoords (blowupMap (ε ∘ y))) a) =
        σ • (∑ j, P.upper.tree.fillIntegrand par (η j) (pJ j)
            (P.lower.toCoords (blowupMap (ε ∘ y))) a).compContinuousLinearMap
          ((fderiv ℝ P.lower.toCoords (blowupMap (ε ∘ y))).comp (blowupTangent ε y)) := by
  obtain ⟨σ, hσ⟩ := ClusterTree.exists_sign_det hpar
  obtain ⟨J, pJ, F, hF, hmon⟩ := isLogSmoothOn_monomial P.upper p
  -- cut off to the coordinates of the support
  have hK : IsCompact (P.upper.toCoords '' tsupport Θ) :=
    hΘc.isCompact.image_of_continuousOn (P.upper.contDiffOn_toCoords.continuousOn.mono hsupp)
  obtain ⟨L, hL, hKL, hLc⟩ := exists_compact_between hK P.upper.isOpen_coords
    (by rintro _ ⟨z, hz, rfl⟩; exact P.upper.mapsTo_toCoords (hsupp hz))
  obtain ⟨χ, hχ, -, hχ1, hχ0⟩ := exists_contDiff_one_nhds_of_subset_interior hK.isClosed hKL
  set c := P.upper.centre (Fin.last m)
  set s := fun q : Fin (m + 1) → EuclideanSpace ℝ (Fin n) =>
    chartSign oN c ((extChartAt (𝓡 n) c).symm (P.upper.tree.position q (Fin.last m)))
  set η := fun (j : Fin J) q => (χ q * (s q * F j q)) •
    (Θ (P.upper.blowup q)).compContinuousLinearMap (fderiv ℝ P.upper.blowup q)
  have hs : ContDiffOn ℝ ∞ s P.upper.coords := by
    refine contDiffOn_chartSign_comp oN c P.upper.isOpen_coords
      ((continuousOn_extChartAt_symm c).comp (continuous_apply (Fin.last m) |>.comp
        P.upper.tree.contDiff_position.continuous).continuousOn fun q hq =>
          P.upper.position_mem q hq _) fun q hq => ?_
    exact (extChartAt (𝓡 n) c).map_target (P.upper.position_mem q hq _)
  have hzero : ∀ j q, q ∉ L → η j q = 0 := fun j q hq => by
    simp only [η, hχ0 q hq, zero_mul, zero_smul]
  have hts : ∀ j, tsupport (η j) ⊆ L := fun j =>
    closure_minimal (fun q hq => by_contra fun h => hq (hzero j q h)) hL.isClosed
  have hηs : ∀ j, ContDiff ℝ ∞ (η j) := fun j => by
    refine contDiff_of_tsupport_subset P.upper.isOpen_coords ?_ ((hts j).trans hLc)
    refine (hχ.contDiffOn.mul (hs.mul (hF j))).smul
      (Manifold.contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
        ((hΘ.comp_contDiffOn P.upper.contDiffOn_blowup).prodMk ?_))
    exact P.upper.contDiffOn_blowup.fderiv_of_isOpen P.upper.isOpen_coords (by simp)
  refine ⟨σ, J, pJ, η, hηs, fun j => IsCompact.of_isClosed_subset hL (isClosed_tsupport _) (hts j),
    fun j q hq => hzero j q fun h => hq (hLc h), fun y a hy hz ha hac => ?_⟩
  obtain ⟨hxr, hinj, himm, hblow⟩ := P.fillPoint_spec hpar hy hz ha hac
  obtain ⟨-, hderiv, hslot⟩ := P.lastSlot_fill hpar h₁ h₂ hy hz ha hac
    (Θ (P.upper.blowup (par (P.lower.toCoords (blowupMap (ε ∘ y)), a))))
  set Q := P.lower.toCoords (blowupMap (ε ∘ y))
  set q := par (Q, a) with hq
  set x := P.fillPoint par Q a
  have hxs : x ∈ (extChartAt (𝓡 n) c).source :=
    (extChartAt (𝓡 n) c).map_target (P.upper.position_mem q hac _)
  rw [hderiv]
  refine (abs_det_smul_lastPointDensity oN (blowupForm ε p Θ) hxs hxr
    (P.upper.tree.lastDeriv par (Q, a))).trans ?_
  set T := (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) from
    tangentCoordChange (𝓡 n) c x x)
  by_cases hΘ0 : Θ (P.upper.blowup q) = 0
  · have hΘz : Θ (blowupMap (ε ∘ Fin.snoc y x)) = 0 := hblow ▸ hΘ0
    have hl : lastSlot (((blowupForm ε p Θ (Fin.snoc y x)).compContinuousLinearMap
        (appendLast m (EuclideanSpace ℝ (Fin n)))).compContinuousLinearMap
          ((ContinuousLinearMap.id ℝ _).prodMap
            (T.comp (P.upper.tree.lastDeriv par (Q, a))))) = 0 :=
      ContinuousAlternatingMap.ext fun v => by simp [lastSlot_apply, blowupForm, hΘz]
    rw [hl, smul_zero]
    refine (smul_eq_zero_of_right σ (ContinuousAlternatingMap.ext fun v => ?_)).symm
    have hsum : ∑ j, P.upper.tree.fillIntegrand par (η j) (pJ j) Q a = 0 :=
      Finset.sum_eq_zero fun j _ => ContinuousAlternatingMap.ext fun v => by
        simp [ClusterTree.fillIntegrand, lastSlot_apply, η, ← hq, hΘ0]
    simp [hsum]
  have hqK : q ∈ P.upper.toCoords '' tsupport Θ := by
    have hmem : blowupMap (ε ∘ Fin.snoc y x) ∈ tsupport Θ :=
      subset_tsupport Θ (hblow ▸ hΘ0)
    obtain ⟨hsrc, hco, -⟩ := P.upper.toCoords_blowupMap _ hinj (hsupp hmem)
    refine ⟨_, hmem, hco.trans (Eq.trans ?_
      (P.upper.tree.coordinates_position fun S => (ha S).ne'))⟩
    refine congrArg _ (funext fun i => ?_)
    have h1 : chartImmersion ε (P.upper.centre i) (P.upper.tree.position q i) =
        ε ((Fin.snoc y x : Fin (m + 1) → N) i) := congrFun himm i
    rw [← h₂ h1, (extChartAt (𝓡 n) _).right_inv (P.upper.position_mem q hac i)]
  have hone : χ q = 1 := hχ1.self_of_nhdsSet q hqK
  have hform : blowupForm ε p Θ (Fin.snoc y x) = logarithmicMonomial (P.upper.immersed q) p •
      (Θ (P.upper.blowup q)).compContinuousLinearMap (blowupTangent (n := n) ε (Fin.snoc y x)) := by
    rw [himm, hblow, blowupForm]
  have hlin : ∀ (t : ℝ) (ξ : (Fin (m + 1) → EuclideanSpace ℝ (Fin n)) [⋀^Fin (r + n)]→L[ℝ] ℝ),
      lastSlot (((t • ξ).compContinuousLinearMap (appendLast m (EuclideanSpace ℝ (Fin n)))
        ).compContinuousLinearMap ((ContinuousLinearMap.id ℝ _).prodMap
          (T.comp (P.upper.tree.lastDeriv par (Q, a))))) =
      t • lastSlot ((ξ.compContinuousLinearMap (appendLast m (EuclideanSpace ℝ (Fin n)))
        ).compContinuousLinearMap ((ContinuousLinearMap.id ℝ _).prodMap
          (T.comp (P.upper.tree.lastDeriv par (Q, a))))) := fun t ξ => by
    rw [← map_smul]
    rfl
  rw [hform, hlin, hslot, hσ (Q, a) ha, smul_smul, mul_assoc, mul_smul]
  congr 1
  set B := lastSlot ((Θ (P.upper.blowup q)).compContinuousLinearMap
    ((fderiv ℝ P.upper.blowup q).comp (fderiv ℝ par (Q, a))))
  have hterm : ∀ j, P.upper.tree.fillIntegrand par (η j) (pJ j) Q a =
      ((∏ S, P.upper.tree.logScales S q ^ pJ j S) * (s q * F j q)) • B := fun j => by
    rw [ClusterTree.fillIntegrand, ← hq]
    simp only [η, hone, one_mul]
    rw [mul_smul (∏ S, P.upper.tree.logScales S q ^ pJ j S)]
    congr 1
  rw [Finset.sum_congr rfl fun j _ => hterm j, ← Finset.sum_smul,
    show logarithmicMonomial (P.upper.immersed q) p = _ from hmon q ⟨hac, ha⟩]
  refine ContinuousAlternatingMap.ext fun v => ?_
  simp only [ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, smul_eq_mul]
  rw [show chartSign oN c x = s q from rfl, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

open Classical in
omit [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] in
/-- **From the coordinates back to the blow-up space.** A function smooth up to the logarithms of
the relative scales, carried by the derivative of the coordinates and cut off, is a sum of
monomials times pull-backs of smooth forms. -/
theorem exists_blowupForm_eq (C : TreeChart (n := n) ε m) (h₂ : Injective ε)
    {G : (Fin m → EuclideanSpace ℝ (Fin n)) → (Fin m → EuclideanSpace ℝ (Fin n)) [⋀^Fin r]→L[ℝ] ℝ}
    (hG : IsLogSmoothOn C.tree.logScales univ C.tree.posCoords G)
    {χ : BlowupSpace D m → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχs : tsupport χ ⊆ C.domain) :
    ∃ (J : ℕ) (p : Fin J → Finset (Fin m) → ℕ)
      (Θ : Fin J → BlowupSpace D m → BlowupSpace D m [⋀^Fin r]→L[ℝ] ℝ),
      (∀ j, ContDiff ℝ ∞ (Θ j)) ∧ ∀ y : Fin m → N, Injective y →
        ∑ j, blowupForm (n := n) ε (p j) (Θ j) y = if blowupMap (ε ∘ y) ∈ C.domain then
          χ (blowupMap (ε ∘ y)) • (G (C.toCoords (blowupMap (ε ∘ y)))).compContinuousLinearMap
            ((fderiv ℝ C.toCoords (blowupMap (ε ∘ y))).comp (blowupTangent ε y))
        else 0 := by
  set s₀ : Set (BlowupSpace D m) :=
    C.domain ∩ (fun y => blowupMap (ε ∘ y)) '' {y : Fin m → N | Injective y}
  set ℓ : {S : Finset (Fin m) // 2 ≤ S.card} → BlowupSpace D m → ℝ :=
    fun S z => Real.log (clusterPairing z.1 (z.2 S.1) S.1)
  have hℓ : ∀ (S : {S : Finset (Fin m) // 2 ≤ S.card}) {y : Fin m → N}, Injective y →
      ℓ S (blowupMap (ε ∘ y)) = Real.log (clusterScale (ε ∘ y) S.1) := fun S y hy => by
    simp only [ℓ]
    rw [clusterPairing_blowupMap (h₂.comp hy) S.2]
  obtain ⟨J, pk, H, hH, he⟩ := hG.comp (t := C.domain) (t₀ := s₀) (ℓ' := ℓ)
    C.contDiffOn_toCoords (mapsTo_univ _ _)
    (fun z hz => by
      obtain ⟨hzd, y, hy, rfl⟩ := hz
      exact (C.toCoords_spec hy hzd).2.1) fun S => by
    obtain ⟨f, hf, hrel⟩ := C.log_relScale S
    have hcard : ∀ U : C.tree.Node, 2 ≤ U.1.card := fun U => C.tree.one_lt_card U.1 U.2
    rcases hnext : C.tree.next S with _ | U
    · refine ((isLogSmoothOn_apply (⟨S.1, hcard S⟩ : {S : Finset (Fin m) // 2 ≤ S.card})).add
        (isLogSmoothOn_of_contDiffOn hf)).congr ?_
      rintro z ⟨hzd, y, hy, rfl⟩
      rw [ClusterTree.logScales, hrel y hy hzd, hnext, hℓ _ hy]
      simp
    · refine (((isLogSmoothOn_apply (⟨S.1, hcard S⟩ : {S : Finset (Fin m) // 2 ≤ S.card})).add
        ((isLogSmoothOn_of_contDiffOn (contDiffOn_const (c := (-1 : ℝ)))).smul
          (isLogSmoothOn_apply (⟨U.1, hcard U⟩ : {S : Finset (Fin m) // 2 ≤ S.card})))).add
        (isLogSmoothOn_of_contDiffOn hf)).congr ?_
      rintro z ⟨hzd, y, hy, rfl⟩
      rw [ClusterTree.logScales, hrel y hy hzd, hnext, hℓ _ hy, hℓ _ hy]
      simp [sub_eq_add_neg]
  set Θ := fun (j : Fin J) (z : BlowupSpace D m) =>
    χ z • (H j z).compContinuousLinearMap (fderiv ℝ C.toCoords z)
  refine ⟨J, fun j S => if h : 2 ≤ S.card then pk j ⟨S, h⟩ else 0, Θ, fun j => ?_,
    fun y hy => ?_⟩
  · refine contDiff_of_tsupport_subset C.isOpen_domain (hχ.contDiffOn.smul
      (Manifold.contDiff_alternating_compContinuousLinearMap.comp_contDiffOn ((hH j).prodMk
        (C.contDiffOn_toCoords.fderiv_of_isOpen C.isOpen_domain (by simp)))))
      ((tsupport_smul_subset_left _ _).trans hχs)
  · split_ifs with hz
    · have hmon : ∀ j, logarithmicMonomial (ε ∘ y)
          (fun S => if h : 2 ≤ S.card then pk j ⟨S, h⟩ else 0) =
            ∏ S, ℓ S (blowupMap (ε ∘ y)) ^ pk j S := fun j => by
        rw [logarithmicMonomial, Finset.prod_subtype (p := fun S : Finset (Fin m) => 2 ≤ S.card) _
          (fun S => by simp)]
        exact Finset.prod_congr rfl fun S _ => by rw [dif_pos S.2, hℓ S hy]
      refine ContinuousAlternatingMap.ext fun w => ?_
      rw [show G (C.toCoords (blowupMap (ε ∘ y))) = _ from he _ ⟨hz, y, hy, rfl⟩]
      simp only [blowupForm, Θ, hmon, ContinuousAlternatingMap.sum_apply,
        ContinuousAlternatingMap.smul_apply,
        ContinuousAlternatingMap.compContinuousLinearMap_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
    · have h0 : χ (blowupMap (ε ∘ y)) = 0 :=
        image_eq_zero_of_notMem_tsupport fun h => hz (hχs h)
      exact Finset.sum_eq_zero fun j _ => ContinuousAlternatingMap.ext fun w => by
        simp [blowupForm, Θ, h0]

open Classical in
/-- **The integral of one piece over the last point.** -/
theorem exists_lastPointIntegral_blowupForm
    (h₁ : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε) (h₂ : Injective ε)
    (p : Finset (Fin (m + 1)) → ℕ)
    {Θ : BlowupSpace D (m + 1) → BlowupSpace D (m + 1) [⋀^Fin (r + n)]→L[ℝ] ℝ}
    (hΘ : ContDiff ℝ ∞ Θ) (hΘc : HasCompactSupport Θ)
    (hsupp : tsupport Θ ⊆ P.upper.domain ∩ forgetPoints Fin.castSucc ⁻¹' P.lower.domain) :
    ∃ (J : ℕ) (p' : Fin J → Finset (Fin m) → ℕ)
      (Θ' : Fin J → BlowupSpace D m → BlowupSpace D m [⋀^Fin r]→L[ℝ] ℝ),
      (∀ j, ContDiff ℝ ∞ (Θ' j)) ∧ ∀ y : Fin m → N, Injective y →
        (∀ c, IntegrableOn (fun u => ((Manifold.chartPartition (𝓡 n) N).1 c
            ((extChartAt (𝓡 n) c).symm u) * chartJac (𝓡 n) c ((extChartAt (𝓡 n) c).symm u)) •
              lastPointDensity oN (blowupForm ε p Θ) y ((extChartAt (𝓡 n) c).symm u))
          (extChartAt (𝓡 n) c).target) ∧
        lastPointIntegral oN (blowupForm ε p Θ) y = ∑ j, blowupForm ε (p' j) (Θ' j) y := by
  obtain ⟨par, hpar, hfill⟩ := ClusterTree.exists_fill P.isForgettable
  obtain ⟨σ, J, pJ, η, hη, hηc, hη0, hdens⟩ := P.exists_fillDensity oN hpar h₁ h₂ p hΘ hΘc
    (hsupp.trans inter_subset_left)
  choose hint hlog using fun j => hfill r (η j) (hη j) (hηc j) (pJ j)
  set T' := P.upper.tree.forget P.isForgettable
  set G := fun Q => σ • ∑ j, ∫ a in P.upper.tree.fillSet par Q,
    P.upper.tree.fillIntegrand par (η j) (pJ j) Q a
  have hGl : IsLogSmoothOn P.lower.tree.logScales univ P.lower.tree.posCoords G := by
    rw [P.tree_eq]
    exact (isLogSmoothOn_of_contDiffOn (contDiffOn_const (c := σ))).smul
      (IsLogSmoothOn.finsetSum Finset.univ fun j _ => hlog j)
  have hKC : IsCompact (forgetPoints Fin.castSucc '' tsupport Θ) :=
    hΘc.isCompact.image (forgetPoints Fin.castSucc).continuous
  obtain ⟨L, hL, hKL, hLd⟩ := exists_compact_between hKC P.lower.isOpen_domain
    (image_subset_iff.2 fun z hz => (hsupp hz).2)
  obtain ⟨χ, hχ, -, hχ1, hχ0⟩ := exists_contDiff_one_nhds_of_subset_interior hKC.isClosed hKL
  have hχs : tsupport χ ⊆ P.lower.domain :=
    (closure_minimal (fun z (hz : χ z ≠ 0) => by_contra fun h => hz (hχ0 z h))
      hL.isClosed).trans hLd
  obtain ⟨K, p', Θ', hΘ', hback⟩ := exists_blowupForm_eq P.lower h₂ hGl hχ hχs
  refine ⟨K, p', Θ', hΘ', fun y hy => ?_⟩
  set z := blowupMap (ε ∘ y) with hzdef
  -- outside the support the density vanishes
  have hden0 : ∀ x, lastPointDensity oN (blowupForm ε p Θ) y x ≠ 0 →
      x ∉ range y ∧ blowupMap (ε ∘ Fin.snoc y x) ∈ tsupport Θ ∧
        z ∈ forgetPoints Fin.castSucc '' tsupport Θ := by
    intro x hx
    by_cases hxr : x ∈ range y
    · exact absurd (by rw [lastPointDensity, if_pos hxr]) hx
    have hmem : blowupMap (ε ∘ Fin.snoc y x) ∈ tsupport Θ := subset_tsupport Θ fun h => hx (by
      rw [lastPointDensity, if_neg hxr]
      refine smul_eq_zero_of_right _ (ContinuousAlternatingMap.ext fun v => ?_)
      simp [lastSlot_apply, blowupForm, h])
    refine ⟨hxr, hmem, _, hmem, ?_⟩
    rw [forgetPoints_blowupMap (Fin.castSucc_injective m), hzdef]
    exact congrArg blowupMap (funext fun i => by simp)
  by_cases hzd : z ∈ P.lower.domain
  swap
  · have hall : ∀ x, lastPointDensity oN (blowupForm ε p Θ) y x = 0 := fun x => by_contra fun h =>
      hzd (by obtain ⟨w, hw, hwz⟩ := (hden0 x h).2.2; exact hwz ▸ (hsupp hw).2)
    refine ⟨fun c => ?_, ?_⟩
    · simp only [hall, smul_zero]
      exact integrable_zero _ _ _
    · rw [hback y hy, if_neg hzd, lastPointIntegral]
      exact finsum_eq_zero_of_forall_eq_zero fun c => by simp [chartIntegral, hall]
  obtain ⟨-, hQpos, -, -, -⟩ := P.lower.toCoords_spec hy hzd
  set Q := P.lower.toCoords z
  set Lw := (fderiv ℝ P.lower.toCoords z).comp (blowupTangent (n := n) ε y)
  set Φ : ((Fin m → EuclideanSpace ℝ (Fin n)) [⋀^Fin r]→L[ℝ] ℝ) →L[ℝ]
      (Fin m → EuclideanSpace ℝ (Fin n)) [⋀^Fin r]→L[ℝ] ℝ :=
    σ • ContinuousAlternatingMap.compContinuousLinearMapCLM Lw
  set F := fun a => ∑ j, P.upper.tree.fillIntegrand par (η j) (pJ j) Q a
  set U := {a | par (Q, a) ∈ P.upper.tree.posCoords ∧ par (Q, a) ∈ P.upper.coords}
  have hUopen : IsOpen U := by
    have h := hpar.contDiffOn.continuousOn.isOpen_inter_preimage hpar.isOpen_preimage
      P.upper.isOpen_coords
    exact h.preimage (Continuous.prodMk_right Q)
  have hUsub : U ⊆ P.upper.tree.fillSet par Q := fun a ha => ha.1
  have hFzero : ∀ a ∈ P.upper.tree.fillSet par Q \ U, F a = 0 := fun a ha =>
    Finset.sum_eq_zero fun j _ => ContinuousAlternatingMap.ext fun v => by
      simp [ClusterTree.fillIntegrand, lastSlot_apply, hη0 j _ fun h => ha.2 ⟨ha.1, h⟩]
  have hQ' : Q ∈ T'.posCoords :=
    (congrArg ClusterTree.posCoords P.tree_eq).subset hQpos
  have hFint : IntegrableOn F (P.upper.tree.fillSet par Q) :=
    integrable_finsetSum _ fun j _ => hint j Q hQ'
  have hg : ∀ a ∈ U, MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n)
      (P.fillPoint par Q) a := fun a ha => (P.lastSlot_fill hpar h₁ h₂ hy hzd ha.1 ha.2
        (r := r) 0).1
  have hinj : InjOn (P.fillPoint par Q) U := by
    intro a ha a' ha' he
    have h1 := P.fillPoint_spec hpar hy hzd ha.1 ha.2
    have h2 := P.fillPoint_spec hpar hy hzd ha'.1 ha'.2
    have hpos : P.upper.tree.position (par (Q, a)) = P.upper.tree.position (par (Q, a')) := by
      funext i
      induction i using Fin.lastCases with
      | last =>
        exact (extChartAt (𝓡 n) (P.upper.centre (Fin.last m))).symm.injOn
          (P.upper.position_mem _ ha.2 _) (P.upper.position_mem _ ha'.2 _) he
      | cast i =>
        rw [← P.upper.tree.position_forgetCoords P.isForgettable,
          ← P.upper.tree.position_forgetCoords P.isForgettable, hpar.forget_eq _ ha.1,
          hpar.forget_eq _ ha'.1]
    have hq : par (Q, a) = par (Q, a') := by
      rw [← P.upper.tree.coordinates_position fun S => (ha.1 S).ne',
        ← P.upper.tree.coordinates_position fun S => (ha'.1 S).ne', hpos]
    have h3 := congrFun hq (Fin.last m)
    rwa [hpar.last_eq _ ha.1, hpar.last_eq _ ha'.1] at h3
  have hcover : ∀ x, lastPointDensity oN (blowupForm ε p Θ) y x ≠ 0 →
      x ∈ P.fillPoint par Q '' U := by
    intro x hx
    obtain ⟨hxr, hmem, -⟩ := hden0 x hx
    obtain ⟨a, hpa, hgx⟩ := P.exists_fill_eq hpar hy hxr (hsupp hmem).1 hzd
    obtain ⟨hc, hp, -, -, -⟩ := P.upper.toCoords_spec (Fin.snoc_injective_iff.2 ⟨hy, hxr⟩)
      (hsupp hmem).1
    exact ⟨a, ⟨hpa ▸ hp, hpa ▸ hc⟩, hgx⟩
  have hEq : EqOn (fun a => |(mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n)
      (P.fillPoint par Q) a : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det| •
        lastPointDensity oN (blowupForm ε p Θ) y (P.fillPoint par Q a)) (fun a => Φ (F a)) U :=
    fun a ha => hdens y a hy hzd ha.1 ha.2
  have hΦint : IntegrableOn (fun a => |(mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n)
      (P.fillPoint par Q) a : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det| •
        lastPointDensity oN (blowupForm ε p Θ) y (P.fillPoint par Q a)) U :=
    IntegrableOn.congr_fun (Φ.integrable_comp (hFint.mono_set hUsub)) hEq.symm
      hUopen.measurableSet
  refine ⟨fun c => (integrableOn_chart_of_parametrization (𝓡 n) volume hUopen.measurableSet hg
    hinj hcover hΦint c).1, ?_⟩
  have hval : lastPointIntegral oN (blowupForm ε p Θ) y = (G Q).compContinuousLinearMap Lw := by
    rw [lastPointIntegral, finsum_chartIntegral_eq_setIntegral_parametrization (𝓡 n) volume
      hUopen.measurableSet hg hinj hcover hΦint,
      setIntegral_congr_fun hUopen.measurableSet hEq, Φ.integral_comp_comm (hFint.mono_set hUsub),
      ← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        (hpar.isOpen_preimage.preimage (Continuous.prodMk_right Q)).measurableSet hUsub hFzero]
    change Φ (∫ a in P.upper.tree.fillSet par Q,
      ∑ j, P.upper.tree.fillIntegrand par (η j) (pJ j) Q a) = _
    rw [integral_finsetSum _ fun j _ => hint j Q hQ']
    rfl
  rw [hback y hy, if_pos hzd]
  by_cases hzK : z ∈ forgetPoints Fin.castSucc '' tsupport Θ
  · rw [hχ1.self_of_nhdsSet z hzK, one_smul, hval]
  · have hall : ∀ x, lastPointDensity oN (blowupForm ε p Θ) y x = 0 :=
      fun x => by_contra fun h => hzK (hden0 x h).2.2
    have h0 : lastPointIntegral oN (blowupForm ε p Θ) y = 0 :=
      finsum_eq_zero_of_forall_eq_zero fun c => by simp [chartIntegral, hall]
    exact h0.trans (smul_eq_zero_of_right _ (hval.symm.trans h0)).symm

end ForgetPair

end QuantisationTheory.BVBFV

end
