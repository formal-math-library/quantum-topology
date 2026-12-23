import Canon.Other.Proofs.Lemmas.Manifold.Surface.NullhomotopicCurve
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.CrossingMove
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Pinched
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.PushGraph
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Pushing across a pinched product region

A filling of a pinch in a crossing of `S` and `T` is a map of the pinched product over the part of
`S` onto a region that is the identity below, the pairing above, and lies on the positive sides of
the two bands. It extends by the model to an open embedding of a neighbourhood, and pushing along
the lines carries `T` past the part by an isotopy supported near the region: afterwards `S` meets
the new set exactly where it met `T` outside the region, and they cross again.

## Main definitions

* `Canon.HasSpaceChartsOn`
* `Canon.Crossing.Pinch.region`, `Canon.Crossing.Pinch.IsFilling`

## Main results

* `Canon.Crossing.Pinch.IsFilling.exists_chart`, `Canon.Crossing.Pinch.IsFilling.exists_push`
-/

noncomputable section

open Set Function Topology Filter

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Each point of the set has a chart to space. -/
def HasSpaceChartsOn {X : Type*} [TopologicalSpace X] (O : Set X) : Prop :=
  ∀ x ∈ O, ∃ e : OpenPartialHomeomorph X E3, x ∈ e.source

/-- A surface times the line has charts to space. -/
theorem hasSpaceChartsOn_prod_real {Y : Type*} [TopologicalSpace Y] (hY : HasPlaneCharts Y) :
    HasSpaceChartsOn (univ : Set (Y × ℝ)) := fun q _ => by
  obtain ⟨e, he⟩ := hY q.1
  let L : (ℂ × ℝ) ≃L[ℝ] E3 := ContinuousLinearEquiv.ofFinrankEq (by
    simp [Module.finrank_prod, Complex.finrank_real_complex])
  exact ⟨(e.prod (OpenPartialHomeomorph.refl ℝ)).trans L.toHomeomorph.toOpenPartialHomeomorph,
    by simp [he]⟩

/-- Invariance of domain between spaces with charts to space. -/
theorem isOpen_image_of_spaceCharts {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {U : Set A} {V : Set B} (hA : HasSpaceChartsOn U) (hB : HasSpaceChartsOn V) (hU : IsOpen U)
    {f : A → B} (hf : ContinuousOn f U) (hi : InjOn f U) (hm : MapsTo f U V) :
    IsOpen (f '' U) := by
  refine isOpen_iff_forall_mem_open.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨e, he⟩ := hA x hx
  obtain ⟨d, hd⟩ := hB (f x) (hm hx)
  set W := e.target ∩ e.symm ⁻¹' (U ∩ f ⁻¹' d.source)
  have hW : IsOpen W :=
    e.isOpen_inter_preimage_symm (hf.isOpen_inter_preimage hU d.open_source)
  set g : E3 → E3 := fun w => d (f (e.symm w))
  have hgc : ContinuousOn g W := d.continuousOn.comp
    (hf.comp (e.continuousOn_symm.mono inter_subset_left) fun w hw => hw.2.1) fun w hw => hw.2.2
  have hgi : InjOn g W := fun v hv w hw h => e.symm.injOn hv.1 hw.1
    (hi hv.2.1 hw.2.1 (d.injOn hv.2.2 hw.2.2 h))
  refine ⟨d.symm '' (g '' W), ?_, d.isOpen_image_symm_of_subset_target
    (isOpen_image_of_continuousOn_injOn hW hgc hgi) ?_, g (e x), ⟨e x, ?_, rfl⟩, ?_⟩
  · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨e.symm w, hw.2.1, (d.left_inv hw.2.2).symm⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact d.map_source hw.2.2
  · exact ⟨e.map_source he, by simp [he, hx, hd]⟩
  · simp [g, e.left_inv he, d.left_inv hd]

variable {X : Type*} [TopologicalSpace X] {S T O : Set X} {C : Crossing S T O}

namespace Crossing.Pinch

variable (P : C.Pinch)

/-- The pinched product over the part. -/
def region : Set ((S ∩ O : Set X) × ℝ) := {q | 0 ≤ q.2 ∧ q.2 ≤ P.depth q.1}

theorem mem_part_of_mem_region {q} (hq : q ∈ P.region) : q.1 ∈ P.part :=
  (P.depth_nonneg_iff q.1).1 (hq.1.trans hq.2)

theorem isCompact_region [T2Space X] : IsCompact P.region := by
  refine (P.isCompact_part.prod
    (isCompact_Icc (a := (0 : ℝ)) (b := P.width / 2))).of_isClosed_subset
    ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le continuous_snd (P.continuous_depth.comp continuous_fst)))
    fun q hq => ⟨P.mem_part_of_mem_region hq, hq.1, hq.2.trans (P.depth_mem_Icc q.1).2⟩

/-- The map `h` of the pinched product is the identity below and the pairing above, stays in `O`
and is on the positive sides of both bands off the rim. -/
structure IsFilling (h : (S ∩ O : Set X) × ℝ → X) : Prop where
  continuousOn : ContinuousOn h P.region
  injOn : InjOn h P.region
  mapsTo : MapsTo h P.region O
  apply_zero : ∀ y ∈ P.part, h (y, 0) = y
  apply_depth : ∀ y ∈ P.part, h (y, P.depth y) = P.pair y
  left_mem : ∀ y ∈ P.part, 0 < P.depth y →
    ∀ᶠ t : ℝ in 𝓝[>] 0, C.left (y, halfClamp t) ∈ h '' P.region
  right_mem : ∀ y ∈ P.part, 0 < P.depth y →
    ∀ᶠ t : ℝ in 𝓝[>] 0, C.right (P.pair y, halfClamp t) ∈ h '' P.region

variable {P} {h : (S ∩ O : Set X) × ℝ → X} [T2Space X]

theorem IsFilling.isClosed_image (hh : P.IsFilling h) : IsClosed (h '' P.region) :=
  (P.isCompact_region.image_of_continuousOn hh.continuousOn).isClosed

/-- Open products inside the pinched product go into the interior of the filled region. -/
theorem IsFilling.mem_interior (hh : P.IsFilling h) (hY : HasPlaneCharts (S ∩ O : Set X))
    (hO : HasSpaceChartsOn O) {q} (h0 : 0 < q.2) (h1 : q.2 < P.depth q.1) :
    h q ∈ interior (h '' P.region) := by
  set V : Set ((S ∩ O : Set X) × ℝ) := {q | 0 < q.2 ∧ q.2 < P.depth q.1}
  have hV : IsOpen V := (isOpen_lt continuous_const continuous_snd).inter
    (isOpen_lt continuous_snd (P.continuous_depth.comp continuous_fst))
  have hsub : V ⊆ P.region := fun q hq => ⟨hq.1.le, hq.2.le⟩
  exact interior_maximal (image_mono hsub) (isOpen_image_of_spaceCharts
    (fun q _ => hasSpaceChartsOn_prod_real hY q (mem_univ q)) hO hV (hh.continuousOn.mono hsub)
    (hh.injOn.mono hsub) fun q hq => hh.mapsTo (hsub hq)) ⟨q, ⟨h0, h1⟩, rfl⟩

/-- The two graphs do not go into the interior of the filled region. -/
theorem IsFilling.notMem_interior (hh : P.IsFilling h) (hY : HasPlaneCharts (S ∩ O : Set X))
    (hO : HasSpaceChartsOn O) {q} (hq : q ∈ P.region) (hq' : q.2 = 0 ∨ q.2 = P.depth q.1) :
    h q ∉ interior (h '' P.region) := fun hi => by
  have : Nonempty ((S ∩ O : Set X) × ℝ) := ⟨q⟩
  set g := invFunOn h P.region
  have hsub : interior (h '' P.region) ⊆ h '' P.region := interior_subset
  have hopen : IsOpen (g '' interior (h '' P.region)) := by
    refine isOpen_image_of_spaceCharts (fun x hx => hO x ?_) (hasSpaceChartsOn_prod_real hY)
      isOpen_interior
        ((continuousOn_invFunOn P.isCompact_region hh.continuousOn hh.injOn).mono hsub)
      (fun a ha b hb e => by
        rw [← invFunOn_eq (hsub ha), ← invFunOn_eq (hsub hb)]
        exact congrArg h e)
      (mapsTo_univ _ _)
    obtain ⟨w, hw, rfl⟩ := hsub hx
    exact hh.mapsTo hw
  have hgq : g (h q) = q := hh.injOn.leftInvOn_invFunOn hq
  have hmem : q ∈ g '' interior (h '' P.region) := ⟨h q, hi, hgq⟩
  have hreg : g '' interior (h '' P.region) ⊆ P.region :=
    image_subset_iff.2 fun x hx => invFunOn_mem (hsub hx)
  obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, ∀ t : ℝ, |t| < ε → (q.1, q.2 + t) ∈ P.region := by
    have hc : ContinuousAt (fun t : ℝ => (q.1, q.2 + t)) 0 := by fun_prop
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1
      (hc.preimage_mem_nhds (by simpa using hopen.mem_nhds hmem))
    exact ⟨ε, hε, fun t ht => hreg (hb (by simpa using ht))⟩
  have h1 := hball (ε / 2) (by rw [abs_of_pos (half_pos hε)]; linarith)
  have h2 := hball (-(ε / 2)) (by rw [abs_neg, abs_of_pos (half_pos hε)]; linarith)
  rcases hq' with e | e
  · linarith [h2.1]
  · have := h1.2
    simp only at this
    linarith

/-- The model classifies the points near the two graphs: on a neighbourhood it goes into the
filled region exactly on the pinched product. -/
theorem IsFilling.exists_sides (hh : P.IsFilling h) (hY : HasPlaneCharts (S ∩ O : Set X))
    (hOo : IsOpen O) (hO : HasSpaceChartsOn O) :
    ∃ U, IsOpen U ∧ U ⊆ P.modelDomain ∧ InjOn P.model U ∧ MapsTo P.model U O ∧
      (∀ y ∈ P.part, (y, (0 : ℝ)) ∈ U ∧ (y, P.depth y) ∈ U) ∧
      ∀ q ∈ U, P.model q ∈ h '' P.region ↔ q ∈ P.region := by
  have hd := P.continuous_depth
  have hwid := P.width_pos
  have hwid' := P.width_le
  set W := h '' P.region
  obtain ⟨N₀, hN₀, hN₀d, hN₀i, hN₀g⟩ := P.exists_isOpen_injOn_model
  set N := N₀ ∩ P.model ⁻¹' O
  have hNo : IsOpen N := (P.continuousOn_model.mono hN₀d).isOpen_inter_preimage hN₀ hOo
  have hNd : N ⊆ P.modelDomain := inter_subset_left.trans hN₀d
  have hNi : InjOn P.model N := hN₀i.mono inter_subset_left
  have hNg : ∀ y ∈ P.part, (y, (0 : ℝ)) ∈ N ∧ (y, P.depth y) ∈ N := fun y hy =>
    ⟨⟨(hN₀g y hy).1, show P.model _ ∈ O by rw [P.model_zero hy]; exact y.2.2⟩,
      ⟨(hN₀g y hy).2, show P.model _ ∈ O by rw [P.model_depth hy]; exact (P.pair y).2.2⟩⟩
  have hNc : HasSpaceChartsOn N := fun q _ => hasSpaceChartsOn_prod_real hY q (mem_univ q)
  have hopen : ∀ V ⊆ N, IsOpen V → IsOpen (P.model '' V) := fun V hV hVo =>
    isOpen_image_of_spaceCharts (fun q hq => hNc q (hV hq)) hO hVo
      (P.continuousOn_model.mono (hV.trans hNd)) (hNi.mono hV) fun q hq => (hV hq).2
  -- a connected set off the graphs is inside or outside
  have hdich : ∀ A ⊆ N, IsPreconnected A → (∀ q ∈ A, q ∈ P.region → 0 < q.2 ∧ q.2 < P.depth q.1) →
      (∃ q ∈ A, P.model q ∈ W) → ∀ q ∈ A, P.model q ∈ interior W := by
    intro A hA hAc hoff hmeet
    have hsub : P.model '' A ⊆ interior W ∪ Wᶜ := by
      rintro _ ⟨q, hq, rfl⟩
      by_cases hw : P.model q ∈ W
      · refine .inl ?_
        obtain ⟨w, hw, he⟩ := hw
        rw [← he]
        by_cases hz : 0 < w.2 ∧ w.2 < P.depth w.1
        · exact hh.mem_interior hY hO hz.1 hz.2
        exfalso
        have hw' : w.2 = 0 ∨ w.2 = P.depth w.1 := by
          by_contra hne
          push Not at hne
          exact hz ⟨hw.1.lt_of_ne' hne.1, hw.2.lt_of_ne hne.2⟩
        have hwp := P.mem_part_of_mem_region hw
        have hmw : P.model w = h w := by
          obtain ⟨y, z⟩ := w
          rcases hw' with (rfl : z = 0) | (rfl : z = P.depth y)
          · rw [P.model_zero hwp, hh.apply_zero y hwp]
          · rw [P.model_depth hwp, hh.apply_depth y hwp]
        have hwN : w ∈ N := by
          obtain ⟨y, z⟩ := w
          rcases hw' with (rfl : z = 0) | (rfl : z = P.depth y)
          exacts [(hNg y hwp).1, (hNg y hwp).2]
        obtain rfl : q = w := hNi (hA hq) hwN (he.symm.trans hmw.symm)
        exact hz (hoff q hq hw)
      · exact .inr hw
    intro q hq
    refine (hAc.image _ (P.continuousOn_model.mono (hA.trans hNd))).subset_left_of_subset_union
      isOpen_interior hh.isClosed_image.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset) hsub ?_ ⟨q, hq, rfl⟩
    obtain ⟨a, ha, haW⟩ := hmeet
    exact ⟨_, ⟨a, ha, rfl⟩, (hsub ⟨a, ha, rfl⟩).resolve_right fun h => h haW⟩
  let Good : Set ((S ∩ O : Set X) × ℝ) := {q | P.model q ∈ W ↔ q ∈ P.region}
  -- boxes at the two graphs off the rim
  have hbot : ∀ y ∈ P.part, 0 < P.depth y → ∃ (U : Set (S ∩ O : Set X)) (η : ℝ), IsOpen U ∧
      y ∈ U ∧ 0 < η ∧ U ×ˢ Ioo (-η) η ⊆ N ∧ (∀ u ∈ U, 2 * η < P.depth u) ∧
      ∀ q ∈ U ×ˢ Ioo (-η) η, q ∈ Good := by
    intro y hy hdy
    obtain ⟨A, B, hA, hyA, hB, hB0, hAB⟩ := mem_nhds_prod_iff'.1 (hNo.mem_nhds (hNg y hy).1)
    obtain ⟨η₀, hη₀, hη₀B⟩ := Metric.isOpen_iff.1 hB 0 hB0
    set η := min (min η₀ (P.depth y / 4)) (P.width / 64)
    have hη : 0 < η := lt_min (lt_min hη₀ (by positivity)) (by positivity)
    have hη1 : η ≤ η₀ := (min_le_left _ _).trans (min_le_left _ _)
    have hη2 : η ≤ P.depth y / 4 := (min_le_left _ _).trans (min_le_right _ _)
    have hη3 : η ≤ P.width / 64 := min_le_right _ _
    have := hY.locallyPathConnectedSpace
    set U := connectedComponentIn (A ∩ {u | 2 * η < P.depth u}) y
    have hU : IsOpen U := (hA.inter (isOpen_lt continuous_const hd)).connectedComponentIn
    have hyU : y ∈ U := mem_connectedComponentIn ⟨hyA, show 2 * η < P.depth y by linarith⟩
    have hUs : U ⊆ A ∩ {u | 2 * η < P.depth u} := connectedComponentIn_subset _ _
    have hsub : U ×ˢ Ioo (-η) η ⊆ N := fun q hq => hAB ⟨(hUs hq.1).1, hη₀B (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
      exact (abs_lt.2 hq.2).trans_le hη1)⟩
    have hUp : ∀ u ∈ U, u ∈ P.part := fun u hu =>
      (P.depth_nonneg_iff u).1 (by linarith [(hUs hu).2.out])
    have himg : P.model '' (U ×ˢ Ioo (-η) η) ∈ 𝓝 (y : X) := by
      refine (hopen _ hsub (hU.prod isOpen_Ioo)).mem_nhds ⟨(y, 0), ⟨hyU, by simp [hη]⟩, ?_⟩
      exact P.model_zero hy
    have hin : ∃ q ∈ U ×ˢ Ioo 0 η, P.model q ∈ W := by
      have ht : Tendsto (fun t : ℝ => C.left (y, halfClamp t)) (𝓝[>] 0) (𝓝 (y : X)) := by
        refine (Continuous.tendsto' ?_ 0 _ ?_).mono_left nhdsWithin_le_nhds
        · exact C.isOpenEmbedding_left.continuous.comp
            (continuous_const.prodMk continuous_halfClamp)
        · rw [halfClamp_zero, C.left_zero]
      obtain ⟨t, ⟨⟨hti, htW⟩, ht0, htη⟩⟩ := (((ht.eventually_mem himg).and
        (hh.left_mem y hy hdy)).and (Ioo_mem_nhdsGT hη)).exists
      obtain ⟨⟨u, z⟩, hq, he⟩ := hti
      refine ⟨(u, z), ⟨hq.1, ?_, hq.2.2⟩, he.symm ▸ htW⟩
      have hz2 : z ≤ P.depth u / 2 := by linarith [hq.2.2, (hUs hq.1).2.out]
      simp only [model, if_pos hz2] at he
      have := congrArg Subtype.val (Prod.ext_iff.1 (C.isOpenEmbedding_left.injective he)).2
      rw [halfClamp_of_abs_le (by linarith [abs_lt.2 hq.2]),
        halfClamp_of_abs_le (by rw [abs_of_pos ht0]; linarith)] at this
      linarith
    have hIn : ∀ q ∈ U ×ˢ Ioo 0 η, P.model q ∈ interior W := hdich _
      ((prod_mono_right (Ioo_subset_Ioo_left (by linarith))).trans hsub)
      (isPreconnected_connectedComponentIn.prod isPreconnected_Ioo)
      (fun q hq _ => ⟨hq.2.1, by linarith [hq.2.2, (hUs hq.1).2.out]⟩) hin
    have hOut : ∀ q ∈ U ×ˢ Ioo (-η) 0, P.model q ∉ W := fun q hq hqW => by
      have hall := hdich _ ((prod_mono_right (Ioo_subset_Ioo_right hη.le)).trans hsub)
        (isPreconnected_connectedComponentIn.prod isPreconnected_Ioo)
        (fun q hq hr => absurd hr.1 (not_le.2 hq.2.2)) ⟨q, hq, hqW⟩
      have hsubW : P.model '' (U ×ˢ Ioo (-η) η) ⊆ W := by
        rintro _ ⟨w, hw, rfl⟩
        rcases lt_trichotomy w.2 0 with hz | hz | hz
        · exact interior_subset (hall w ⟨hw.1, hw.2.1, hz⟩)
        · rw [show w = (w.1, (0 : ℝ)) from Prod.ext rfl hz, P.model_zero (hUp _ hw.1)]
          exact ⟨(w.1, 0), ⟨le_rfl, by linarith [(hUs hw.1).2.out]⟩, hh.apply_zero _ (hUp _ hw.1)⟩
        · exact interior_subset (hIn w ⟨hw.1, hz, hw.2.2⟩)
      refine hh.notMem_interior hY hO (q := (y, 0)) ⟨le_rfl, hdy.le⟩ (.inl rfl) ?_
      rw [hh.apply_zero y hy]
      exact interior_mono hsubW (mem_interior_iff_mem_nhds.2 himg)
    refine ⟨U, η, hU, hyU, hη, hsub, fun u hu => (hUs hu).2, fun q hq => ?_⟩
    rcases lt_trichotomy q.2 0 with hz | hz | hz
    · exact iff_of_false (hOut q ⟨hq.1, hq.2.1, hz⟩) fun h => hz.not_ge h.1
    · rw [show q = (q.1, (0 : ℝ)) from Prod.ext rfl hz]
      refine iff_of_true ?_ ⟨le_rfl, by linarith [(hUs hq.1).2.out]⟩
      rw [P.model_zero (hUp _ hq.1)]
      exact ⟨(q.1, 0), ⟨le_rfl, by linarith [(hUs hq.1).2.out]⟩, hh.apply_zero _ (hUp _ hq.1)⟩
    · exact iff_of_true (interior_subset (hIn q ⟨hq.1, hz, hq.2.2⟩))
        ⟨hz.le, by linarith [hq.2.2, (hUs hq.1).2.out]⟩
  have htop : ∀ y ∈ P.part, 0 < P.depth y → ∃ (U : Set (S ∩ O : Set X)) (η : ℝ), IsOpen U ∧
      y ∈ U ∧ 0 < η ∧ (∀ u ∈ U, ∀ t ∈ Ioo (-η) η, (u, P.depth u - t) ∈ N) ∧
      (∀ u ∈ U, 2 * η < P.depth u) ∧
      ∀ u ∈ U, ∀ t ∈ Ioo (-η) η, (u, P.depth u - t) ∈ Good := by
    intro y hy hdy
    let ρ : (S ∩ O : Set X) × ℝ → (S ∩ O : Set X) × ℝ := fun q => (q.1, P.depth q.1 - q.2)
    have hρ : Continuous ρ := continuous_fst.prodMk ((hd.comp continuous_fst).sub continuous_snd)
    have hρρ : ∀ q, ρ (ρ q) = q := fun q => by simp [ρ]
    obtain ⟨A, B, hA, hyA, hB, hB0, hAB⟩ := mem_nhds_prod_iff'.1
      ((hNo.preimage hρ).mem_nhds (show (y, (0 : ℝ)) ∈ ρ ⁻¹' N by
        simpa [ρ] using (hNg y hy).2))
    obtain ⟨η₀, hη₀, hη₀B⟩ := Metric.isOpen_iff.1 hB 0 hB0
    set η := min (min η₀ (P.depth y / 4)) (P.width / 64)
    have hη : 0 < η := lt_min (lt_min hη₀ (by positivity)) (by positivity)
    have hη1 : η ≤ η₀ := (min_le_left _ _).trans (min_le_left _ _)
    have hη2 : η ≤ P.depth y / 4 := (min_le_left _ _).trans (min_le_right _ _)
    have hη3 : η ≤ P.width / 64 := min_le_right _ _
    have := hY.locallyPathConnectedSpace
    set U := connectedComponentIn (A ∩ {u | 2 * η < P.depth u}) y
    have hU : IsOpen U := (hA.inter (isOpen_lt continuous_const hd)).connectedComponentIn
    have hyU : y ∈ U := mem_connectedComponentIn ⟨hyA, show 2 * η < P.depth y by linarith⟩
    have hUs : U ⊆ A ∩ {u | 2 * η < P.depth u} := connectedComponentIn_subset _ _
    have hsub : ρ '' (U ×ˢ Ioo (-η) η) ⊆ N := by
      rintro _ ⟨q, hq, rfl⟩
      exact hAB ⟨(hUs hq.1).1, hη₀B (by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
        exact (abs_lt.2 hq.2).trans_le hη1)⟩
    have hUp : ∀ u ∈ U, u ∈ P.part := fun u hu =>
      (P.depth_nonneg_iff u).1 (by linarith [(hUs hu).2.out])
    have hρo : IsOpen (ρ '' (U ×ˢ Ioo (-η) η)) := by
      rw [Set.image_eq_preimage_of_inverse hρρ hρρ]
      exact (hU.prod isOpen_Ioo).preimage hρ
    have hρy : ρ (y, 0) = (y, P.depth y) := by simp [ρ]
    have himg : P.model '' (ρ '' (U ×ˢ Ioo (-η) η)) ∈ 𝓝 (P.pair y : X) := by
      refine (hopen _ hsub hρo).mem_nhds
        ⟨ρ (y, 0), mem_image_of_mem _ ⟨hyU, by simp [hη]⟩, ?_⟩
      rw [hρy, P.model_depth hy]
    have hin : ∃ q ∈ ρ '' (U ×ˢ Ioo 0 η), P.model q ∈ W := by
      have ht : Tendsto (fun t : ℝ => C.right (P.pair y, halfClamp t)) (𝓝[>] 0)
          (𝓝 (P.pair y : X)) := by
        refine (Continuous.tendsto' ?_ 0 _ ?_).mono_left nhdsWithin_le_nhds
        · exact C.isOpenEmbedding_right.continuous.comp
            (continuous_const.prodMk continuous_halfClamp)
        · rw [halfClamp_zero, C.right_zero]
      obtain ⟨t, ⟨⟨hti, htW⟩, ht0, htη⟩⟩ := (((ht.eventually_mem himg).and
        (hh.right_mem y hy hdy)).and (Ioo_mem_nhdsGT hη)).exists
      obtain ⟨_, ⟨⟨u, z⟩, hq, rfl⟩, he⟩ := hti
      refine ⟨ρ (u, z), mem_image_of_mem _ ⟨hq.1, ?_, hq.2.2⟩, he.symm ▸ htW⟩
      have hz2 : ¬ P.depth u - z ≤ P.depth u / 2 := by linarith [hq.2.2, (hUs hq.1).2.out]
      simp only [ρ, model, if_neg hz2, sub_sub_cancel] at he
      have := congrArg Subtype.val (Prod.ext_iff.1 (C.isOpenEmbedding_right.injective he)).2
      rw [halfClamp_of_abs_le (by linarith [abs_lt.2 hq.2]),
        halfClamp_of_abs_le (by rw [abs_of_pos ht0]; linarith)] at this
      linarith
    have hIn : ∀ q ∈ ρ '' (U ×ˢ Ioo 0 η), P.model q ∈ interior W := hdich _
      ((image_mono (prod_mono_right (Ioo_subset_Ioo_left (by linarith)))).trans hsub)
      ((isPreconnected_connectedComponentIn.prod isPreconnected_Ioo).image _ hρ.continuousOn)
      (by
        rintro _ ⟨q, hq, rfl⟩ -
        simp only [ρ]
        constructor <;> linarith [hq.2.1, hq.2.2, (hUs hq.1).2.out]) hin
    have hOut : ∀ q ∈ ρ '' (U ×ˢ Ioo (-η) 0), P.model q ∉ W := fun q hq hqW => by
      have hall := hdich _ ((image_mono (prod_mono_right (Ioo_subset_Ioo_right hη.le))).trans hsub)
        ((isPreconnected_connectedComponentIn.prod isPreconnected_Ioo).image _ hρ.continuousOn)
        (by
          rintro _ ⟨q, hq, rfl⟩ hr
          have := hr.2
          simp only [ρ] at this
          linarith [hq.2.2]) ⟨q, hq, hqW⟩
      have hsubW : P.model '' (ρ '' (U ×ˢ Ioo (-η) η)) ⊆ W := by
        rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        rcases lt_trichotomy w.2 0 with hz | hz | hz
        · exact interior_subset (hall _ (mem_image_of_mem _ ⟨hw.1, hw.2.1, hz⟩))
        · rw [show ρ w = (w.1, P.depth w.1) by simp [ρ, hz], P.model_depth (hUp _ hw.1)]
          exact ⟨(w.1, P.depth w.1), ⟨by linarith [(hUs hw.1).2.out], le_rfl⟩,
            hh.apply_depth _ (hUp _ hw.1)⟩
        · exact interior_subset (hIn _ (mem_image_of_mem _ ⟨hw.1, hz, hw.2.2⟩))
      refine hh.notMem_interior hY hO (q := (y, P.depth y)) ⟨hdy.le, le_rfl⟩ (.inr rfl) ?_
      rw [hh.apply_depth y hy]
      exact interior_mono hsubW (mem_interior_iff_mem_nhds.2 himg)
    refine ⟨U, η, hU, hyU, hη, fun u hu t ht => hsub ⟨(u, t), ⟨hu, ht⟩, rfl⟩,
      fun u hu => (hUs hu).2, fun u hu t ht => ?_⟩
    rcases lt_trichotomy t 0 with hz | hz | hz
    · exact iff_of_false (hOut _ ⟨(u, t), ⟨hu, ht.1, hz⟩, rfl⟩)
        fun h => by linarith [h.2]
    · subst hz
      rw [sub_zero]
      refine iff_of_true ?_ ⟨by linarith [(hUs hu).2.out], le_rfl⟩
      rw [P.model_depth (hUp _ hu)]
      exact ⟨(u, P.depth u), ⟨by linarith [(hUs hu).2.out], le_rfl⟩, hh.apply_depth _ (hUp _ hu)⟩
    · exact iff_of_true (interior_subset (hIn _ ⟨(u, t), ⟨hu, hz, ht.2⟩, rfl⟩))
        ⟨by linarith [ht.2, (hUs hu).2.out], by linarith⟩
  -- the rim
  have hrim : ∀ p ∈ P.rim, ∃ V ∈ 𝓝 (C.crossLeft (p, ⟨0, by simp⟩), (0 : ℝ)), V ⊆ Good := by
    intro p hp
    let κ : ((S ∩ T ∩ O : Set X) × Ioo (-1 : ℝ) 1) × ℝ → (S ∩ O : Set X) × ℝ :=
      Prod.map C.crossLeft id
    have hκ : IsOpenEmbedding κ := C.isOpenEmbedding_crossLeft.prodMap IsOpenEmbedding.id
    have hy0 : C.crossLeft (p, ⟨0, by simp⟩) ∈ P.part :=
      (P.mem_part_iff p hp _ (by simp [hwid])).2 le_rfl
    obtain ⟨A', D, hA', hpA', hD, hD0, hAD⟩ := mem_nhds_prod_iff'.1
      ((hNo.preimage hκ.continuous).mem_nhds
        (show ((p, (⟨0, by simp⟩ : Ioo (-1 : ℝ) 1)), (0 : ℝ)) ∈ κ ⁻¹' N from (hNg _ hy0).1))
    obtain ⟨A, B, hA, hpA, hB, hB0, hAB⟩ := mem_nhds_prod_iff'.1 (hA'.mem_nhds hpA')
    obtain ⟨η₁, hη₁, hη₁B⟩ := Metric.isOpen_iff.1 hB _ hB0
    obtain ⟨η₂, hη₂, hη₂D⟩ := Metric.isOpen_iff.1 hD _ hD0
    set η := min (min η₁ η₂) (P.width / 64)
    have hη : 0 < η := lt_min (lt_min hη₁ hη₂) (by positivity)
    have hη3 : η ≤ P.width / 64 := min_le_right _ _
    let pt : (S ∩ T ∩ O : Set X) → ℝ → ℝ → (S ∩ O : Set X) × ℝ :=
      fun p' b z => (C.crossLeft (p', halfClamp b), z)
    have hpt : ∀ p' ∈ A ∩ P.rim, ∀ b z, |b| < η → |z| < η →
        pt p' b z ∈ N ∧ P.depth (pt p' b z).1 = b := by
      intro p' hp' b z hb hz
      have e : (halfClamp b : ℝ) = b := halfClamp_of_abs_le (by linarith)
      refine ⟨hAD (a := ((p', halfClamp b), z))
        ⟨hAB (a := (p', halfClamp b)) ⟨hp'.1, hη₁B ?_⟩, hη₂D ?_⟩, ?_⟩
      · rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, e, sub_zero]
        exact hb.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      · rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
        exact hz.trans_le ((min_le_left _ _).trans (min_le_right _ _))
      · rw [P.depth_crossLeft hp'.2 (by rw [e]; linarith), e]
        obtain ⟨h1, h2⟩ := abs_lt.1 hb
        rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    have hpart : ∀ p' ∈ A ∩ P.rim, ∀ b z, |b| < η → |z| < η → 0 ≤ b → (pt p' b z).1 ∈ P.part :=
      fun p' hp' b z hb hz hb0 => (P.depth_nonneg_iff _).1 (((hpt p' hp' b z hb hz).2).symm ▸ hb0)
    -- a segment off the graphs
    have hseg : ∀ p' ∈ A ∩ P.rim, ∀ γ : ℝ → ℝ × ℝ, Continuous γ → ∀ I : Set ℝ, IsPreconnected I →
        (∀ u ∈ I, |(γ u).1| < η ∧ |(γ u).2| < η) →
        (∀ u ∈ I, 0 ≤ (γ u).2 → (γ u).2 ≤ (γ u).1 → 0 < (γ u).2 ∧ (γ u).2 < (γ u).1) →
        ∀ u ∈ I, ∀ u' ∈ I, P.model (pt p' (γ u).1 (γ u).2) ∈ W →
          P.model (pt p' (γ u').1 (γ u').2) ∈ W := by
      intro p' hp' γ hγ I hI hb hoff u hu u' hu' hW
      refine interior_subset (hdich ((fun u => pt p' (γ u).1 (γ u).2) '' I) ?_
        (hI.image _ (Continuous.continuousOn ?_)) ?_ ⟨_, mem_image_of_mem _ hu, hW⟩ _
        (mem_image_of_mem _ hu'))
      · rintro _ ⟨v, hv, rfl⟩
        exact (hpt p' hp' _ _ (hb v hv).1 (hb v hv).2).1
      · exact (C.continuous_crossLeft.comp (continuous_const.prodMk
          (continuous_halfClamp.comp (continuous_fst.comp hγ)))).prodMk (continuous_snd.comp hγ)
      · rintro _ ⟨v, hv, rfl⟩ hr
        have h2 := hr.2
        rw [(hpt p' hp' _ _ (hb v hv).1 (hb v hv).2).2] at h2 ⊢
        exact hoff v hv hr.1 h2
    -- below and above the middle of the band
    have hlow : ∀ p' ∈ A ∩ P.rim, ∀ b, |b| < η → 0 < b →
        ∀ᶠ z in 𝓝 (0 : ℝ), pt p' b z ∈ Good := by
      intro p' hp' b hb hb0
      have hd' := (hpt p' hp' b 0 hb (by simpa using hη)).2
      obtain ⟨U, η', -, hyU, hη', -, -, hU⟩ :=
        hbot _ (hpart p' hp' b 0 hb (by simpa using hη) hb0.le) (hd'.symm ▸ hb0)
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 hη') hη'] with z hz using hU _ ⟨hyU, hz⟩
    have hhigh : ∀ p' ∈ A ∩ P.rim, ∀ b, |b| < η → 0 < b →
        ∀ᶠ z in 𝓝 b, pt p' b z ∈ Good := by
      intro p' hp' b hb hb0
      have hd' := (hpt p' hp' b 0 hb (by simpa using hη)).2
      obtain ⟨U, η', -, hyU, hη', -, -, hU⟩ :=
        htop _ (hpart p' hp' b 0 hb (by simpa using hη) hb0.le) (hd'.symm ▸ hb0)
      filter_upwards [Ioo_mem_nhds (show b - η' < b by linarith) (show b < b + η' by linarith)]
        with z hz
      have := hU _ hyU (b - z) ⟨by linarith [hz.2], by linarith [hz.1]⟩
      rwa [hd', sub_sub_cancel] at this
    have houtlow : ∀ p' ∈ A ∩ P.rim, ∀ b z, |b| < η → |z| < η → 0 < b → z < 0 →
        P.model (pt p' b z) ∉ W := by
      intro p' hp' b z hb hz hb0 hz0 hW
      obtain ⟨z', ⟨hG, hz'⟩, hz'2⟩ := ((((hlow p' hp' b hb hb0).filter_mono
        nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Iio (0 : ℝ)))).and
        (nhdsWithin_le_nhds (Ioo_mem_nhds (show -η < 0 by linarith) hη))).exists
      have := hseg p' hp' (fun u => (b, u)) (by fun_prop) (Ioo (-η) 0) isPreconnected_Ioo
        (fun u hu => ⟨hb, abs_lt.2 ⟨hu.1, hu.2.trans hη⟩⟩)
        (fun u hu h => absurd h (not_le.2 hu.2)) z ⟨(abs_lt.1 hz).1, hz0⟩ z' ⟨hz'2.1, hz'⟩ hW
      exact (mem_Iio.1 hz').not_ge (hG.1 this).1
    have houthigh : ∀ p' ∈ A ∩ P.rim, ∀ b z, |b| < η → |z| < η → 0 < b → b < z →
        P.model (pt p' b z) ∉ W := by
      intro p' hp' b z hb hz hb0 hzb hW
      obtain ⟨z', ⟨hG, hz'⟩, hz'2⟩ := ((((hhigh p' hp' b hb hb0).filter_mono
        nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi b))).and
        (nhdsWithin_le_nhds (Ioo_mem_nhds (show -η < b by linarith) (abs_lt.1 hb).2))).exists
      have := hseg p' hp' (fun u => (b, u)) (by fun_prop) (Ioo b η) isPreconnected_Ioo
        (fun u hu => ⟨hb, abs_lt.2 ⟨by linarith [hu.1], hu.2⟩⟩)
        (fun u hu _ h => absurd h (not_le.2 hu.1)) z ⟨hzb, (abs_lt.1 hz).2⟩ z' ⟨hz', hz'2.2⟩ hW
      have h2 := (hG.1 this).2
      rw [(hpt p' hp' b z' hb (abs_lt.2 hz'2)).2] at h2
      exact (mem_Ioi.1 hz').not_ge h2
    refine ⟨κ '' (((A ∩ P.rim) ×ˢ {b : Ioo (-1 : ℝ) 1 | |(b : ℝ)| < η}) ×ˢ Ioo (-η) η), ?_, ?_⟩
    · exact (hκ.isOpenMap _ (((hA.inter P.isClopen_rim.isOpen).prod
        (isOpen_lt (by fun_prop) continuous_const)).prod isOpen_Ioo)).mem_nhds
        ⟨((p, ⟨0, by simp⟩), 0), ⟨⟨⟨hpA, hp⟩, by simp [hη]⟩, by simp [hη]⟩, rfl⟩
    rintro _ ⟨⟨⟨p', ⟨b, hbI⟩⟩, z⟩, ⟨⟨hp', hb⟩, hz⟩, rfl⟩
    simp only [mem_ofPred_eq] at hb
    have hz' : |z| < η := abs_lt.2 hz
    have hq : κ ((p', ⟨b, hbI⟩), z) = pt p' b z :=
      Prod.ext (congrArg (fun b => C.crossLeft (p', b))
        (Subtype.ext (halfClamp_of_abs_le (by linarith)).symm)) rfl
    rw [hq]
    obtain ⟨hN', hdb⟩ := hpt p' hp' b z hb hz'
    show P.model _ ∈ W ↔ _
    rw [region, mem_ofPred_eq, hdb]
    refine ⟨fun hW => ?_, fun ⟨h0, h1⟩ => ?_⟩
    · by_contra hcon
      rcases lt_or_ge 0 b with hb0 | hb0
      · by_cases hz0 : z < 0
        · exact houtlow p' hp' b z hb hz' hb0 hz0 hW
        · exact houthigh p' hp' b z hb hz' hb0
            (not_le.1 fun h => hcon ⟨not_lt.1 hz0, h⟩) hW
      by_cases hz0 : z < 0
      · -- sideways below
        refine houtlow p' hp' (η / 2) z (by rw [abs_of_pos (half_pos hη)]; linarith) hz'
          (half_pos hη) hz0 (hseg p' hp' (fun u => (u, z)) (by fun_prop) (Icc b (η / 2))
            isPreconnected_Icc (fun u hu => ⟨abs_lt.2 ⟨by linarith [(abs_lt.1 hb).1, hu.1],
              by linarith [hu.2]⟩, hz'⟩) (fun u _ h => absurd h (not_le.2 hz0))
            b ⟨le_rfl, by linarith⟩ (η / 2) ⟨by linarith, le_rfl⟩ hW)
      · -- up and sideways above
        set m := max z (η / 2)
        have hm : |m| < η := abs_lt.2 ⟨by linarith [le_max_right z (η / 2)],
          max_lt (abs_lt.1 hz').2 (by linarith)⟩
        have hm0 : η / 2 ≤ m := le_max_right _ _
        have h1 := hseg p' hp' (fun u => (b, u)) (by fun_prop) (Icc z m) isPreconnected_Icc
          (fun u hu => ⟨hb, abs_lt.2 ⟨by linarith [(abs_lt.1 hz').1, hu.1],
            by linarith [(abs_lt.1 hm).2, hu.2]⟩⟩)
          (fun u hu h0 h1 => absurd ⟨not_lt.1 hz0, by linarith [hu.1]⟩ hcon)
          z ⟨le_rfl, le_max_left _ _⟩ m ⟨le_max_left _ _, le_rfl⟩ hW
        refine houthigh p' hp' (η / 4) m (by rw [abs_of_pos (by positivity)]; linarith) hm
          (by positivity) (by linarith) (hseg p' hp' (fun u => (u, m)) (by fun_prop)
            (Icc b (η / 4)) isPreconnected_Icc (fun u hu => ⟨abs_lt.2
              ⟨by linarith [(abs_lt.1 hb).1, hu.1], by linarith [hu.2]⟩, hm⟩)
            (fun u hu _ h => absurd h (by linarith [hu.2]))
            b ⟨le_rfl, by linarith⟩ (η / 4) ⟨by linarith, le_rfl⟩ h1)
    · have hpp := hpart p' hp' b z hb hz' (h0.trans h1)
      rcases h0.eq_or_lt with h0 | h0
      · refine ⟨((pt p' b z).1, 0), ⟨le_rfl, (P.depth_nonneg_iff _).2 hpp⟩, ?_⟩
        rw [hh.apply_zero _ hpp, show pt p' b z = ((pt p' b z).1, (0 : ℝ)) from
          Prod.ext rfl h0.symm, P.model_zero hpp]
      rcases h1.eq_or_lt with h1 | h1
      · refine ⟨((pt p' b z).1, P.depth (pt p' b z).1), ⟨(P.depth_nonneg_iff _).2 hpp, le_rfl⟩, ?_⟩
        rw [hh.apply_depth _ hpp, show pt p' b z = ((pt p' b z).1, P.depth (pt p' b z).1) from
          Prod.ext rfl (h1.trans hdb.symm), P.model_depth hpp]
      obtain ⟨z₀, ⟨hG, hz₀⟩⟩ := (((hlow p' hp' b hb (h0.trans h1)).filter_mono
        nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT (show (0 : ℝ) < z from h0))).exists
      have hW₀ : P.model (pt p' b z₀) ∈ W := hG.2 ⟨hz₀.1.le, by
        rw [(hpt p' hp' b z₀ hb (abs_lt.2 ⟨by linarith [hz₀.1], by linarith [hz₀.2, hz.2]⟩)).2]
        linarith [hz₀.2]⟩
      exact hseg p' hp' (fun u => (b, u)) (by fun_prop) (Ioo 0 b) isPreconnected_Ioo
        (fun u hu => ⟨hb, abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2, (abs_lt.1 hb).2]⟩⟩)
        (fun u hu _ _ => hu) z₀ ⟨hz₀.1, hz₀.2.trans h1⟩ z ⟨h0, h1⟩ hW₀
  -- the neighbourhood
  refine ⟨N ∩ interior Good, hNo.inter isOpen_interior, inter_subset_left.trans hNd,
    hNi.mono inter_subset_left, fun q hq => hq.1.2, fun y hy => ?_,
    fun q hq => interior_subset (s := Good) hq.2⟩
  rcases ((P.depth_nonneg_iff y).2 hy).lt_or_eq with hdy | hdy
  · refine ⟨⟨(hNg y hy).1, mem_interior_iff_mem_nhds.2 ?_⟩,
      ⟨(hNg y hy).2, mem_interior_iff_mem_nhds.2 ?_⟩⟩
    · obtain ⟨U, η, hU, hyU, hη, -, -, hG⟩ := hbot y hy hdy
      exact mem_of_superset ((hU.prod isOpen_Ioo).mem_nhds ⟨hyU, by simp [hη]⟩) hG
    · obtain ⟨U, η, hU, hyU, hη, -, -, hG⟩ := htop y hy hdy
      refine mem_of_superset ((((hU.preimage continuous_fst).inter ((isOpen_Ioo (a := -η)
        (b := η)).preimage ((hd.comp continuous_fst).sub continuous_snd)))).mem_nhds
          ⟨hyU, by simp [hη]⟩) fun q hq => ?_
      have := hG q.1 hq.1 _ hq.2
      simpa using this
  · obtain ⟨p, hp, rfl⟩ := P.eq_of_depth_eq_zero hdy.symm
    obtain ⟨V, hV, hVG⟩ := hrim p hp
    have hmem : (C.crossLeft (p, ⟨0, by simp⟩), (0 : ℝ)) ∈ N ∩ interior Good :=
      ⟨(hNg _ hy).1, mem_interior_iff_mem_nhds.2 (mem_of_superset hV hVG)⟩
    refine ⟨hmem, ?_⟩
    rwa [← hdy]

/-- A filled region has a neighbourhood that is an open piece of `S × ℝ`, the region being the
pinched product, on which `T` is below the depth and `S` not below zero; off the pinched product
it is the model and misses the filled region. -/
theorem IsFilling.exists_chart (hh : P.IsFilling h) (hY : HasPlaneCharts (S ∩ O : Set X))
    (hOo : IsOpen O) (hO : HasSpaceChartsOn O) :
    ∃ (U : Set ((S ∩ O : Set X) × ℝ)) (J : (S ∩ O : Set X) × ℝ → X), IsOpen U ∧ P.region ⊆ U ∧
      IsOpenEmbedding (U.domRestrict J) ∧ MapsTo J U O ∧ EqOn J h P.region ∧
      (∀ q ∈ U, (J q ∈ T → q.2 ≤ P.depth q.1) ∧ (J q ∈ S → 0 ≤ q.2)) ∧
      ∀ q ∈ U, q ∉ P.region → J q = P.model q ∧ J q ∉ h '' P.region := by
  classical
  obtain ⟨U₀, hU₀, hU₀d, hU₀i, hU₀O, hU₀g, hU₀W⟩ := hh.exists_sides hY hOo hO
  have hd := P.continuous_depth
  set V₀ : Set ((S ∩ O : Set X) × ℝ) := {q | 0 < q.2 ∧ q.2 < P.depth q.1}
  have hV₀ : IsOpen V₀ := (isOpen_lt continuous_const continuous_snd).inter
    (isOpen_lt continuous_snd (hd.comp continuous_fst))
  let J : (S ∩ O : Set X) × ℝ → X := fun q => if q ∈ P.region then h q else P.model q
  have hJh : EqOn J h P.region := fun q hq => if_pos hq
  have hedge : ∀ q ∈ P.region, q ∉ V₀ → q ∈ U₀ ∧ h q = P.model q := by
    rintro ⟨y, z⟩ hq hV
    have hy := P.mem_part_of_mem_region hq
    by_cases hz : z = 0
    · subst hz
      exact ⟨(hU₀g y hy).1, (hh.apply_zero y hy).trans (P.model_zero hy).symm⟩
    · obtain rfl : z = P.depth y := by
        by_contra hne
        exact hV ⟨hq.1.lt_of_ne' hz, hq.2.lt_of_ne hne⟩
      exact ⟨(hU₀g y hy).2, (hh.apply_depth y hy).trans (P.model_depth hy).symm⟩
  set U₁ := V₀ ∪ U₀
  have hU₁ : IsOpen U₁ := hV₀.union hU₀
  have hV₀r : V₀ ⊆ P.region := fun q hq => ⟨hq.1.le, hq.2.le⟩
  have hreg : P.region ⊆ U₁ := fun q hq => (em (q ∈ V₀)).imp id fun h => (hedge q hq h).1
  have hcl : IsClosed P.region := (P.isCompact_region).isClosed
  have hJc : ContinuousOn J U₁ := by
    refine fun q hq => ContinuousAt.continuousWithinAt ?_
    by_cases hqV : q ∈ V₀
    · exact ((hh.continuousOn.mono hV₀r).continuousAt (hV₀.mem_nhds hqV)).congr
        (eventuallyEq_of_mem (hV₀.mem_nhds hqV) fun w hw => (hJh (hV₀r hw)).symm)
    have hqU : q ∈ U₀ := hq.resolve_left hqV
    by_cases hqr : q ∈ P.region
    · -- on a graph: from both sides
      rw [← continuousWithinAt_univ, ← union_compl_self P.region]
      refine ContinuousWithinAt.union ?_ ?_
      · exact (hh.continuousOn q hqr).congr hJh (hJh hqr)
      · exact (((P.continuousOn_model.continuousAt (P.isOpen_modelDomain.mem_nhds
          (hU₀d hqU)))).continuousWithinAt).congr (fun w hw => if_neg hw)
          ((hJh hqr).trans (hedge q hqr hqV).2)
    · exact (P.continuousOn_model.continuousAt (P.isOpen_modelDomain.mem_nhds (hU₀d hqU))).congr
        (eventuallyEq_of_mem (hcl.isOpen_compl.mem_nhds hqr) fun w hw => (if_neg hw).symm)
  have hJi : InjOn J U₁ := by
    have hout : ∀ w ∈ U₁, w ∉ P.region → J w = P.model w ∧ w ∈ U₀ ∧ P.model w ∉ h '' P.region :=
      fun w hw hwr => by
        have hwU : w ∈ U₀ := hw.resolve_left fun h => hwr (hV₀r h)
        exact ⟨if_neg hwr, hwU, fun h => hwr ((hU₀W w hwU).1 h)⟩
    intro a ha b hb e
    by_cases har : a ∈ P.region <;> by_cases hbr : b ∈ P.region
    · exact hh.injOn har hbr (((hJh har).symm.trans e).trans (hJh hbr))
    · obtain ⟨h1, -, h3⟩ := hout b hb hbr
      exact absurd ⟨a, har, (hJh har).symm.trans (e.trans h1)⟩ h3
    · obtain ⟨h1, -, h3⟩ := hout a ha har
      exact absurd ⟨b, hbr, (hJh hbr).symm.trans (e.symm.trans h1)⟩ h3
    · obtain ⟨h1, h1', -⟩ := hout a ha har
      obtain ⟨h2, h2', -⟩ := hout b hb hbr
      exact hU₀i h1' h2' (h1.symm.trans (e.trans h2))
  have hJO : MapsTo J U₁ O := fun q hq => by
    by_cases hqr : q ∈ P.region
    · rw [hJh hqr]
      exact hh.mapsTo hqr
    · simp only [J, if_neg hqr]
      exact hU₀O (hq.resolve_left fun h => hqr (hV₀r h))
  set Good : Set ((S ∩ O : Set X) × ℝ) :=
    {q | (J q ∈ T → q.2 ≤ P.depth q.1) ∧ (J q ∈ S → 0 ≤ q.2)}
  have hw := P.width_pos
  have hw' := P.width_le
  have hgood : ∀ q ∈ P.region, q ∈ interior Good := by
    intro q hq
    rw [mem_interior_iff_mem_nhds]
    by_cases hqV : q ∈ V₀
    · exact mem_of_superset (hV₀.mem_nhds hqV) fun w hw => ⟨fun _ => hw.2.le, fun _ => hw.1.le⟩
    have key : ∀ w : (S ∩ O : Set X) × ℝ, (w ∈ P.region ∨ (P.model w ∈ T → w.2 ≤ P.depth w.1) ∧
        (P.model w ∈ S → 0 ≤ w.2)) → w ∈ Good := fun w hw => by
      by_cases hwr : w ∈ P.region
      · exact ⟨fun _ => hwr.2, fun _ => hwr.1⟩
      · show (J w ∈ T → _) ∧ (J w ∈ S → _)
        simp only [J, if_neg hwr]
        exact hw.resolve_left hwr
    have hdq : Continuous fun w : (S ∩ O : Set X) × ℝ => P.depth w.1 := hd.comp continuous_fst
    rcases (hq.1.trans hq.2).lt_or_eq with hpos | h0
    · by_cases hz : q.2 = 0
      · -- below
        refine mem_of_superset (((isOpen_lt continuous_snd.abs continuous_const).inter
          (isOpen_lt (continuous_const.mul continuous_snd.abs) hdq)).mem_nhds
          ⟨show |q.2| < P.width / 64 by simp [hz]; positivity,
            show 2 * |q.2| < P.depth q.1 by simpa [hz] using hpos⟩) fun w ⟨hw1, hw2⟩ => key w ?_
        simp only [mem_ofPred_eq, Pi.mul_apply] at hw1 hw2
        obtain ⟨h1, h2⟩ := abs_lt.1 hw1
        refine or_iff_not_imp_left.2 fun hwr => ⟨fun _ => by
          linarith [le_abs_self w.2, abs_nonneg w.2], fun hS => ?_⟩
        simp only [model, if_pos (show w.2 ≤ P.depth w.1 / 2 by linarith [le_abs_self w.2]),
          C.left_mem_iff, halfClamp_of_abs_le (show |w.2| ≤ 1 / 2 by linarith)] at hS
        exact hS.ge
      · -- above
        have hz' : q.2 = P.depth q.1 := by
          by_contra hne
          exact hqV ⟨hq.1.lt_of_ne' hz, hq.2.lt_of_ne hne⟩
        refine mem_of_superset (((isOpen_lt (hdq.sub continuous_snd).abs continuous_const).inter
          (isOpen_lt (continuous_const.mul (hdq.sub continuous_snd).abs) hdq)).mem_nhds
          ⟨show |P.depth q.1 - q.2| < P.width / 64 by simp [hz']; positivity,
            show 2 * |P.depth q.1 - q.2| < P.depth q.1 by simpa [hz'] using hpos⟩)
          fun w ⟨hw1, hw2⟩ => key w ?_
        simp only [mem_ofPred_eq, Pi.mul_apply, Pi.sub_apply] at hw1 hw2
        refine or_iff_not_imp_left.2 fun hwr => ⟨fun hT => ?_, fun _ => by
          linarith [le_abs_self (P.depth w.1 - w.2), abs_nonneg (P.depth w.1 - w.2)]⟩
        simp only [model, if_neg (show ¬ w.2 ≤ P.depth w.1 / 2 by
            linarith [le_abs_self (P.depth w.1 - w.2)]),
          C.right_mem_iff, halfClamp_of_abs_le
            (show |P.depth w.1 - w.2| ≤ 1 / 2 by linarith)] at hT
        linarith
    · -- at the rim
      have hz : q.2 = 0 := le_antisymm (hq.2.trans h0.ge) hq.1
      refine mem_of_superset (((isOpen_lt hdq.abs continuous_const).inter
        ((isOpen_lt continuous_snd.abs continuous_const).inter
          (isOpen_lt (hdq.sub continuous_snd).abs continuous_const))).mem_nhds
        ⟨show |P.depth q.1| < P.width / 64 by simp [← h0]; positivity,
          show |q.2| < P.width / 64 by simp [hz]; positivity,
          show |P.depth q.1 - q.2| < P.width / 64 by simp [hz, ← h0]; positivity⟩)
        fun w ⟨hw1, hw2, hw3⟩ => key w ?_
      simp only [mem_ofPred_eq, Pi.sub_apply] at hw1 hw2 hw3
      obtain ⟨p, -, -, e⟩ := P.model_of_abs_depth_le (q := w) (by linarith) (.inl (by linarith))
        (.inl (by linarith))
      rw [e, C.tube_mem_left, C.tube_mem_right, halfClamp_of_abs_le (by linarith),
        halfClamp_of_abs_le (by linarith)]
      exact .inr ⟨fun h => (sub_eq_zero.1 h).ge, fun h => h.ge⟩
  refine ⟨U₁ ∩ interior Good, J, hU₁.inter isOpen_interior,
    subset_inter hreg hgood, ?_, fun q hq => hJO hq.1, hJh,
    fun q hq => interior_subset (s := Good) hq.2, fun q hq hqr => ⟨if_neg hqr, ?_⟩⟩
  rotate_left
  · rw [show J q = P.model q from if_neg hqr]
    exact fun hW => hqr ((hU₀W q (hq.1.resolve_left fun h' => hqr (hV₀r h'))).1 hW)
  set U := U₁ ∩ interior Good
  have hUo : IsOpen U := hU₁.inter isOpen_interior
  refine .of_continuous_injective_isOpenMap
    (continuousOn_iff_continuous_domRestrict.1 (hJc.mono inter_subset_left))
    (injOn_iff_injective.1 (hJi.mono inter_subset_left)) fun V hV => ?_
  have himg : U.domRestrict J '' V = J '' (Subtype.val '' V) := by rw [image_image]; rfl
  rw [himg]
  refine isOpen_image_of_spaceCharts (fun q _ => hasSpaceChartsOn_prod_real hY q (mem_univ q)) hO
    (hUo.isOpenMap_subtype_val V hV) (hJc.mono ?_) (hJi.mono ?_) fun q hq => hJO ?_
  all_goals
    first
      | exact (image_subset_iff.2 fun x _ => x.2.1)
      | obtain ⟨x, -, rfl⟩ := hq; exact x.2.1

/-- A pinch with a filling is removed by an isotopy supported near the filled region: afterwards
`S` meets the image of `T` exactly where it met `T` outside the region, and they cross there. -/
theorem IsFilling.exists_push (hh : P.IsFilling h) (hY : HasPlaneCharts (S ∩ O : Set X))
    (hOo : IsOpen O) (hO : HasSpaceChartsOn O) {N : Set X} (hN : IsOpen N)
    (hWN : h '' P.region ⊆ N) :
    ∃ (K : Set X) (ψ : X ≃ₜ X), IsCompact K ∧ K ⊆ N ∩ O ∧ IsIsotopicToIdRel Kᶜ ψ ∧
      S ∩ ψ '' T ∩ O = (S ∩ T ∩ O) \ h '' P.region ∧
      ∃ C' : Crossing S (ψ '' T) O, C'.IsShrunk C := by
  classical
  obtain ⟨U₀, J, hU₀, hreg₀, hj₀, hJO, hJh, hgood, -⟩ := hh.exists_chart hY hOo hO
  set U := U₀ ∩ J ⁻¹' N
  have hJc : ContinuousOn J U₀ := continuousOn_iff_continuous_domRestrict.2 hj₀.continuous
  have hU : IsOpen U := hJc.isOpen_inter_preimage hU₀ hN
  have hreg : P.region ⊆ U := fun q hq =>
    ⟨hreg₀ hq, show J q ∈ N from hJh hq ▸ hWN ⟨q, hq, rfl⟩⟩
  have hj : IsOpenEmbedding (U.domRestrict J) :=
    hj₀.comp (IsOpenEmbedding.inclusion inter_subset_left
      (hU.preimage continuous_subtype_val))
  have hw := P.width_pos
  have hd : Continuous fun q : (S ∩ O : Set X) × ℝ => P.depth q.1 :=
    P.continuous_depth.comp continuous_fst
  -- points near the region
  set B := P.part ∪ P.halfBand
  have hB : ∀ y, -(P.width / 4) ≤ P.depth y → y ∈ B := fun y hy => by
    by_cases hyb : y ∈ P.band
    · obtain ⟨⟨p, b⟩, ⟨hp, hb⟩, rfl⟩ := hyb
      rw [P.depth_crossLeft hp hb, le_max_iff, or_iff_right (by linarith), le_min_iff] at hy
      by_cases hb0 : 0 ≤ (b : ℝ)
      · exact .inl ((P.mem_part_iff p hp b hb).2 hb0)
      · refine .inr ⟨(p, b), ⟨hp, show |(b : ℝ)| ≤ _ from ?_⟩, rfl⟩
        rw [abs_of_neg (not_le.1 hb0)]
        linarith [hy.2]
    · refine .inl ?_
      by_contra hyp
      simp only [depth, dif_neg hyb, if_neg hyp] at hy
      linarith
  set K₁ : Set ((S ∩ O : Set X) × ℝ) := B ×ˢ Icc (-P.width) P.width
  have hK₁ : IsCompact K₁ := (P.isCompact_part.union P.isCompact_halfBand).prod isCompact_Icc
  let ρ : (S ∩ O : Set X) × ℝ → ℝ := fun q =>
    max (-P.depth q.1) (max (-(q.2 / 2)) (q.2 - P.depth q.1))
  have hρ : Continuous ρ :=
    hd.neg.max ((continuous_snd.div_const 2).neg.max (continuous_snd.sub hd))
  obtain ⟨δ, hδ, hδw, hδU⟩ : ∃ δ > 0, δ ≤ P.width / 4 ∧ ∀ q ∈ K₁, ρ q ≤ δ → q ∈ U := by
    rcases (K₁ \ U).eq_empty_or_nonempty with he | hne
    · exact ⟨P.width / 4, by linarith, le_rfl, fun q hq _ => sdiff_eq_empty.1 he hq⟩
    obtain ⟨q₀, hq₀, hmin⟩ := (hK₁.diff hU).exists_isMinOn hne hρ.continuousOn
    have hpos : 0 < ρ q₀ := by
      by_contra hle
      simp only [ρ, not_lt, max_le_iff] at hle
      exact hq₀.2 (hreg ⟨by linarith [hle.2.1], by linarith [hle.2.2]⟩)
    refine ⟨min (P.width / 4) (ρ q₀ / 2), lt_min (by linarith) (by linarith), min_le_left _ _,
      fun q hq hle => by_contra fun hqU => ?_⟩
    have h1 : ρ q₀ ≤ ρ q := hmin ⟨hq, hqU⟩
    linarith [min_le_right (P.width / 4) (ρ q₀ / 2)]
  set K : Set ((S ∩ O : Set X) × ℝ) :=
    {q | -δ ≤ P.depth q.1 ∧ -(2 * δ) ≤ q.2 ∧ q.2 ≤ P.depth q.1 + δ}
  have hKK₁ : K ⊆ K₁ := fun q hq =>
    ⟨hB _ (by linarith [hq.1]), by linarith [hq.2.1],
      by linarith [hq.2.2, (P.depth_mem_Icc q.1).2]⟩
  have hK : IsCompact K := hK₁.of_isClosed_subset
    ((isClosed_le continuous_const hd).inter ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le continuous_snd (hd.add continuous_const)))) hKK₁
  have hKU : K ⊆ U := fun q hq => hδU q (hKK₁ hq)
    (max_le (by linarith [hq.1]) (max_le (by linarith [hq.2.1]) (by linarith [hq.2.2])))
  have hregK : P.region ⊆ K := fun q hq =>
    ⟨by linarith [hq.1.trans hq.2], by linarith [hq.1], by linarith [hq.2]⟩
  choose e he using hY
  let _ : ChartedSpace ℂ (S ∩ O : Set X) :=
    { atlas := range e
      chartAt := e
      mem_chart_source := he
      chart_mem_atlas := mem_range_self }
  have : LocallyCompactSpace (S ∩ O : Set X) := ChartedSpace.locallyCompactSpace ℂ _
  obtain ⟨ψ, hψ, hψfix, hmeet⟩ := exists_isotopy_pushAcross (S := S) (T := T) hj P.continuous_depth
    (φ' := fun y => min (P.depth y) (-δ)) (P.continuous_depth.min continuous_const)
    (fun y => min_le_left _ _) hδ hK hKU
    (fun y z hne hz => by
      have hlt : -δ < P.depth y := by
        by_contra hle
        exact hne (min_eq_left (not_lt.1 hle))
      rw [min_eq_right hlt.le] at hz
      exact ⟨hlt.le, by linarith [hz.1], hz.2⟩)
    (fun p hp => (hgood _ p.2.1).1 hp) (fun p hp => (hgood _ p.2.1).2 hp)
    fun p => .inl ((min_le_right _ _).trans_lt (neg_lt_zero.2 hδ))
  set K₀ := U.domRestrict J '' (Subtype.val ⁻¹' K)
  set M := U.domRestrict J '' {p : U | min (P.depth p.1.1) (-δ) ≠ P.depth p.1.1}
  have hMo : IsOpen M := hj.isOpenMap _
    (isOpen_ne_fun ((hd.min continuous_const).comp continuous_subtype_val)
      (hd.comp continuous_subtype_val))
  have hK₀ : IsCompact K₀ := by
    refine (Subtype.isCompact_iff.2 ?_).image hj.continuous
    rwa [Subtype.image_preimage_coe, inter_eq_right.2 hKU]
  have hK₀NO : K₀ ⊆ N ∩ O := by
    rintro _ ⟨q, -, rfl⟩
    exact ⟨q.2.2, hJO q.2.1⟩
  -- on the common part the lines that move are those of the region
  have hiff : ∀ x ∈ S ∩ T ∩ O, (x ∈ K₀ ↔ x ∈ h '' P.region) ∧ (x ∈ M ↔ x ∈ h '' P.region) := by
    intro x hx
    have hto : ∀ q : U, U.domRestrict J q = x → x ∈ h '' P.region := fun q e => by
      have hq : (q : (S ∩ O : Set X) × ℝ) ∈ P.region :=
        ⟨(hgood _ q.2.1).2 (show J q ∈ S from (show J q = x from e) ▸ hx.1.1),
          (hgood _ q.2.1).1 (show J q ∈ T from (show J q = x from e) ▸ hx.1.2)⟩
      exact ⟨q, hq, (hJh hq).symm.trans e⟩
    refine ⟨⟨fun ⟨q, _, e⟩ => hto q e, fun ⟨q, hq, e⟩ =>
        ⟨⟨q, hreg hq⟩, hregK hq, (hJh hq).trans e⟩⟩,
      ⟨fun ⟨q, _, e⟩ => hto q e, fun ⟨q, hq, e⟩ => ⟨⟨q, hreg hq⟩, ?_, (hJh hq).trans e⟩⟩⟩
    show min (P.depth q.1) (-δ) ≠ P.depth q.1
    rw [min_eq_right (by linarith [hq.1.trans hq.2])]
    linarith [hq.1.trans hq.2]
  have hM : S ∩ ψ '' T ∩ O = (S ∩ T ∩ O) \ M := by
    rw [hmeet]
    exact inter_comm _ _ |>.trans ((inter_sdiff_assoc _ _ _).symm.trans (by rw [inter_comm O]))
  have hW : (S ∩ T ∩ O) \ M = (S ∩ T ∩ O) \ h '' P.region :=
    Set.ext fun x => and_congr_right fun hx => not_congr (hiff x hx).2
  have hKW : (S ∩ T ∩ O) \ K₀ = (S ∩ T ∩ O) \ h '' P.region :=
    Set.ext fun x => and_congr_right fun hx => not_congr (hiff x hx).1
  refine ⟨K₀, ψ, hK₀, hK₀NO, hψ, hM.trans hW, ?_⟩
  exact C.exists_moved hK₀ (hK₀NO.trans inter_subset_right) hψfix
    (hM.trans (hW.trans hKW.symm)) (by
      rw [hKW, ← hW]
      exact C.isCompact_inter.diff hMo)

end Crossing.Pinch

end Canon

end
