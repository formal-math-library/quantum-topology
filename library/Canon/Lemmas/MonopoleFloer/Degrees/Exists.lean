/-
Torsion classes have degrees.
-/
import Canon.Lemmas.MonopoleFloer.Degrees.Dimension
import Canon.Lemmas.MonopoleFloer.Degrees.Finiteness
import Canon.Lemmas.MonopoleFloer.Degrees.GaugeIndex
import Canon.Lemmas.MonopoleFloer.Degrees.IrreducibleTerm
import Canon.Lemmas.MonopoleFloer.Degrees.LiftLimits

/-!
# Degrees of torsion classes

If the first Chern class of the spin-c structure is torsion, the critical classes on the blow-up
have degrees: the relative indices from their operators to one operator.  The lifts of a class to
data with small hills have the same degree, except for the second lifts, whose degree is less by
one.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_isDegree_lifts`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter MonopoleFloer UniformSpace SemilinearFlow Module
open FurtherProofs.MonopoleKnot
open FurtherProofs.InstantonKnot (HasGap)
open FarTopology.InstantonClosed
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction jetValue contMDiff_direction)

noncomputable section

set_option maxSynthPendingDepth 3

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)}

include hu hu0 hq

/-- **The relative index** from the term of a critical point depends on its class only. -/
private theorem relativeIndex_eq_of_isRepresentedBy (hf : HasFlatConnection he u)
    (ha : ∀ c, IsCriticalPoint he u q c → IsNondegenerate he u q c) {a : CriticalClass he u q}
    {c c' : BlownUp Y} (hc : a.IsRepresentedBy he u q c) (hc' : a.IsRepresentedBy he u q c')
    {B B' C : Completion (FrameFields he SpinorPair) →L[ℝ] Completion (FrameFields he SpinorPair)}
    (hB : IsPointTerm hn q c B) (hB' : IsPointTerm hn q c' B')
    (hC : HasGap (freeOperator (he := he) hn) 0 C) :
    relativeIndex (freeOperator (he := he) hn) B C =
      relativeIndex (freeOperator (he := he) hn) B' C := by
  obtain ⟨g, hg, rfl⟩ := hc.areGaugeEquivalent hu0 hc'
  rw [← relativeIndex_add (solvable_freeOperator hn hu hu0).toRegularOperator
    (hB.hasGap hu hu0 hq (ha _ hc.1)) (hB'.hasGap hu hu0 hq (ha _ hc'.1)) hC,
    hB.relativeIndex_gauge hu hu0 hq hf (ha _ hc.1) hg hB', zero_add]

/-- Relative indices are differences of degrees. -/
private theorem isDegree_of_relativeIndex (ha : IsAdmissiblePerturbation he u q)
    {deg : CriticalClass he u q → ℤ} (h : ∀ {a b : CriticalClass he u q} {c c' : BlownUp Y}
      {B B' : Completion (FrameFields he SpinorPair) →L[ℝ] Completion (FrameFields he SpinorPair)},
      a.IsRepresentedBy he u q c → b.IsRepresentedBy he u q c' → IsPointTerm hn q c B →
        IsPointTerm hn q c' B' →
          relativeIndex (freeOperator (he := he) hn) B B' = deg a - deg b) :
    IsDegree he u q deg := by
  have hfin := finite_setOf_degree hu hu0 hq ha (deg := deg) fun {a b γ} hγ hr hne hab => by
    obtain ⟨c, hc, h0⟩ := hγ.2.2.2.1
    obtain ⟨c', hc', h1⟩ := hγ.2.2.2.2
    obtain ⟨B, hB⟩ := exists_isPointTerm hn hu hu0 hq hc.1.1
    obtain ⟨B', hB'⟩ := exists_isPointTerm hn hu hu0 hq hc'.1.1
    have h2 := one_le_relativeIndex hu hu0 hq hγ h0 h1 hB hB' ha hab hne
    rw [h hc hc' hB hB'] at h2
    omega
  refine ⟨fun n => (hfin n).1, fun n => (hfin n).2, fun {a b γ n} hγ hab hd => ?_,
    fun {a b γ n} hγ hr hd => ?_⟩
  all_goals
    obtain ⟨c, hc, h0⟩ := hγ.2.2.2.1
    obtain ⟨c', hc', h1⟩ := hγ.2.2.2.2
    obtain ⟨B, hB⟩ := exists_isPointTerm hn hu hu0 hq hc.1.1
    obtain ⟨B', hB'⟩ := exists_isPointTerm hn hu hu0 hq hc'.1.1
    rw [← h hc hc' hB hB']
  · exact hd.relativeIndex_eq hu hu0 hq hγ h0 h1 hB hB' ha hab
  · exact hd.relativeIndex_eq hu hu0 hq hγ h0 h1 hB hB' ha hr

omit hq in
variable (hn) in
/-- There is a symmetric term without kernel. -/
private theorem exists_symmetricTerm : ∃ (hT : SolvableOperator (freeOperator (he := he) hn))
    (Q : End ℝ (FrameFields he SpinorPair))
    (C : Completion (FrameFields he SpinorPair) →L[ℝ] Completion (FrameFields he SpinorPair))
    (Z : Lp SpinorPair 2 (frameVolume e) →L[ℝ] Lp SpinorPair 2 (frameVolume e)),
    Q ∈ adjointableTerms hT ∧ Q.IsSymmetric ∧ Function.Injective (freeOperator hn - Q) ∧
      (∀ v : FrameFields he SpinorPair, C v = Q v) ∧ HasGap (freeOperator (he := he) hn) 0 C ∧
        IsZeroPart sliceSymbol Z (Q - freeOperator hn) := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  have hT := solvableOperator_freeOperator hu hu0 hn
  obtain ⟨s, hs⟩ := exists_injective_sub hT.toRegularOperator
  obtain ⟨Z, hZ⟩ := exists_isZeroPart_sliceOperator hu hu0 (isTame_zero_of_frame hu hu0) hn
    isSmoothMap_zero (x := 0) ⟨contMDiff_const, contMDiff_const⟩
  have hQ : (s • 1 : End ℝ (FrameFields e.isFrame SpinorPair)) ∈ adjointableTerms hT :=
    (adjointableTerms hT).smul_mem (one_mem _) s
  have hs' : (s • 1 : End ℝ (FrameFields e.isFrame SpinorPair)).IsSymmetric := fun v w => by
    simp [real_inner_smul_left, real_inner_smul_right]
  have h0 : Function.Injective
      (freeOperator (he := e.isFrame) hn - (s • 1 : End ℝ (FrameFields e.isFrame SpinorPair))) :=
    (injective_iff_map_eq_zero _).2 fun v hv => hs v (sub_eq_zero.1 hv)
  have hC (v : FrameFields e.isFrame SpinorPair) :
      (s • ContinuousLinearMap.id ℝ (Completion (FrameFields e.isFrame SpinorPair))) v =
        (s • 1 : End ℝ (FrameFields e.isFrame SpinorPair)) v := by
    simp [Completion.coe_smul]
  refine ⟨hT, s • 1, s • .id ℝ _, Z + s • .id ℝ _, hQ, hs', h0, hC,
    hasGap_of_injective (hasSmoothCore_freeOperator hu hu0 hn hT) hQ hs' h0 hC, fun v => ?_⟩
  have h1 := hZ v
  rw [perturbed_apply] at h1 ⊢
  have h2 (w : FrameFields e.isFrame SpinorPair) : w.toLp = toLpIsometry SpinorPair e.isFrame w :=
    rfl
  rw [add_apply, ← add_assoc, h1, smul_apply, ContinuousLinearMap.id_apply, jetValue_smoothJet,
    h2, h2, h2, ← map_smul, ← map_add]
  refine congrArg _ ?_
  rw [freeOperator, sub_neg_eq_add, LinearMap.add_apply, add_comm]
  rfl

end MonopoleFloer

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞
  (direction D.isLocalFrameOn D.field)}

/-- The degree of an irreducible class as a relative index. -/
private theorem degree_eq (hf : HasFlatConnection D.isLocalFrameOn D.field)
    (ha : ∀ c, IsCriticalPoint D.isLocalFrameOn D.field D.perturbation c →
      MonopoleFloer.IsNondegenerate D.isLocalFrameOn D.field D.perturbation c)
    {a : D.BlownUpClass} {c : BlownUp D.Slice} (hc : a.IsRepresentedBy _ _ _ c) (hr : c.radius ≠ 0)
    {B C : Completion (FrameFields D.isLocalFrameOn SpinorPair) →L[ℝ]
      Completion (FrameFields D.isLocalFrameOn SpinorPair)} (hB : IsPointTerm hn D.perturbation c B)
    {hT : SolvableOperator (freeOperator (he := D.isLocalFrameOn) hn)}
    {Q : End ℝ (FrameFields D.isLocalFrameOn SpinorPair)} (hQ : Q ∈ adjointableTerms hT)
    (hs : Q.IsSymmetric) (h0 : Function.Injective (freeOperator hn - Q))
    (hC : ∀ v : FrameFields D.isLocalFrameOn SpinorPair, C v = Q v)
    (hg : HasGap (freeOperator (he := D.isLocalFrameOn) hn) 0 C)
    {Z : Lp SpinorPair 2 (frameVolume D.frame) →L[ℝ] Lp SpinorPair 2 (frameVolume D.frame)}
    (hZ : IsZeroPart sliceSymbol Z (Q - freeOperator hn)) :
    D.degree a = relativeIndex (freeOperator (he := D.isLocalFrameOn) hn) B C +
      boundedFlow (jetValue D.isLocalFrameOn SpinorPair)
        (diracL D.isLocalFrameOn sliceSymbol _ isFrameChange_one) Z 0 := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have := completeSpace_frameSobolevJets (V := SpinorPair) D.isLocalFrameOn
  have hc' : a.IsRepresentedBy _ _ _ (Quot.out a).1 := ⟨(Quot.out a).2, Quot.out_eq a⟩
  have hx := isSmoothField_blowDown hc'.1.1.1
  obtain ⟨B', hB'⟩ := exists_isPointTerm hn hu hu0 D.isTame hc'.1.1
  rw [relativeIndex_eq_of_isRepresentedBy hu hu0 D.isTame hf ha hc hc' hB hB' hg,
    hB'.relativeIndex_eq_boundedFlow hu hu0 D.isTame (ha _ hc'.1)
      ((hc.rate_eq hu hu0 D.isTame hc').1.trans_ne hr) hQ hs h0 hC hx (isZeroPart_zeroPart hx) hZ,
    boundedFlow_add (compactResolvent_diracL isCliffordSystem_sliceSymbol _ isFrameChange_one)
      (zeroPart_mem_symmOps hx) (hZ.mem_symmOps isCliffordSystem_sliceSymbol
        (hs.sub hT.isSymmetric)) fun _ _ => by simp]
  rfl

/-- **Torsion classes have degrees.**  The first lifts of a class have the same degree, and the
degree of the second ones is less by one. -/
theorem exists_isDegree_lifts (hf : HasFlatConnection D.isLocalFrameOn D.field)
    (ha : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation) :
    ∃ deg : D.BlownUpClass → ℤ, IsDegree D.isLocalFrameOn D.field D.perturbation deg ∧
      ∀ {p σ k} (P : D.Push p σ k) x a, D.IsHillFor 0 k →
        (P.IsFirstLift x a → ∀ᶠ n in atTop, (P.datum n).degree (x n) = deg a) ∧
        (P.IsSecondLift x a → ∀ᶠ n in atTop, (P.datum n).degree (x n) = deg a - 1) := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hn := contMDiff_direction D.isLocalFrameOn D.field hu hu0
  obtain ⟨hT, Q, C, Z, hQ, hs, h0, hC, hg, hZ⟩ := exists_symmetricTerm hu hu0 hn
  have hB (a : D.BlownUpClass) := exists_isPointTerm hn hu hu0 D.isTame (Quot.out a).2.1
  choose B hB using hB
  set deg : D.BlownUpClass → ℤ := fun a =>
    relativeIndex (freeOperator (he := D.isLocalFrameOn) hn) (B a) C +
      boundedFlow (jetValue D.isLocalFrameOn SpinorPair)
        (diracL D.isLocalFrameOn sliceSymbol _ isFrameChange_one) Z 0 with hdeg
  have h1 {a : D.BlownUpClass} {c : BlownUp D.Slice} (hc : a.IsRepresentedBy _ _ _ c)
      {B' : Completion (FrameFields D.isLocalFrameOn SpinorPair) →L[ℝ]
        Completion (FrameFields D.isLocalFrameOn SpinorPair)}
      (hB' : IsPointTerm hn D.perturbation c B') :
      relativeIndex (freeOperator (he := D.isLocalFrameOn) hn) B' C =
        relativeIndex (freeOperator (he := D.isLocalFrameOn) hn) (B a) C :=
    relativeIndex_eq_of_isRepresentedBy hu hu0 D.isTame hf ha.1 hc
      ⟨(Quot.out a).2, Quot.out_eq a⟩ hB' (hB a) hg
  refine ⟨deg, isDegree_of_relativeIndex (hn := hn) hu hu0 D.isTame ha
    fun {a b c c' B B'} hc hc' hB hB' => ?_, fun {p σ k} P x a hk => ?_⟩
  · have h2 := relativeIndex_add hT.toRegularOperator (hB.hasGap hu hu0 D.isTame (ha.1 _ hc.1))
      (hB'.hasGap hu hu0 D.isTame (ha.1 _ hc'.1)) hg
    rw [h1 hc hB, h1 hc' hB'] at h2
    simp only [hdeg]
    omega
  · classical
    have key {I : Set ℝ} (h : P.IsLiftIn I x a)
        (hI : I = Ioo (1 / 4) (1 / 2) ∨ I = Ioi (1 / 2) ∧ a ∉ stableClasses _ _ _) :
        ∀ᶠ n in atTop, (P.datum n).degree (x n) =
          deg a + if I = Ioo (1 / 4) (1 / 2) ∧ a ∈ unstableClasses _ _ _ then -1 else 0 := by
      obtain ⟨c, c₀, h₀, h2⟩ := h.exists_relativeIndex_eq hk ha hI hn
      obtain ⟨B₀, hB₀⟩ := exists_isPointTerm hn hu hu0 D.isTame h₀.1.1
      filter_upwards [h2] with n ⟨hx, hr, h3⟩
      obtain ⟨B', hB'⟩ := exists_isPointTerm hn hu hu0 (P.isTame n) hx.1.1
      have h4 := relativeIndex_add hT.toRegularOperator
        (hB'.hasGap hu hu0 (P.isTame n) ((P.isAdmissiblePerturbation n).1 _ hx.1))
        (hB₀.hasGap hu hu0 D.isTame (ha.1 _ h₀.1)) hg
      rw [h3 B' B₀ hB' hB₀, h1 h₀ hB₀] at h4
      rw [degree_eq (D := P.datum n) hf (P.isAdmissiblePerturbation n).1 hx hr hB' hQ hs h0 hC hg
        hZ, ← h4]
      simp only [hdeg]
      ring
    refine ⟨fun h => ?_, fun h => ?_⟩
    · by_cases hS : a ∈ stableClasses _ _ _
      · rw [Push.IsFirstLift, if_pos hS] at h
        have hU := (disjoint_classes D).2.2.notMem_of_mem_left hS
        exact (key h (.inl rfl)).mono fun n hn => by rwa [if_neg fun h => hU h.2, add_zero] at hn
      · rw [Push.IsFirstLift, if_neg hS] at h
        have hI : Ioi (1 / 2 : ℝ) ≠ Ioo (1 / 4) (1 / 2) := fun h => by
          have h6 : (1 : ℝ) ∈ Ioo (1 / 4) (1 / 2) := h ▸ (by norm_num : (1 : ℝ) ∈ Ioi (1 / 2))
          exact absurd h6.2 (by norm_num)
        exact (key h (.inr ⟨rfl, hS⟩)).mono fun n hn => by
          rwa [if_neg fun h => hI h.1, add_zero] at hn
    · exact (key h.2 (.inl rfl)).mono fun n hn => by rwa [if_pos ⟨rfl, h.1⟩] at hn

end FurtherProofs.MonopoleKnot.SliceDatum
