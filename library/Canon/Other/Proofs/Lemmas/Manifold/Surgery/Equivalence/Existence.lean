import Canon.Other.Proofs.Lemmas.Manifold.Open.Gluing
import Canon.Other.Proofs.Lemmas.Manifold.OpensVal
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.Relation
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.TubeSwap

/-!
# Every system of tubes has a surgery

The complement of the cores of a system of tubes in a closed oriented three-manifold, glued to
the open tubes by the exchange of the circle factors, is the result of surgery along the tubes.

## Main results

* `Canon.IsTubeSystem.exists_isSurgeryExchange`
-/

noncomputable section

open Set Filter Function Topology Module
open scoped Manifold ContDiff

namespace Canon.IsTubeSystem

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {n : ℕ} {τ : Fin n → ℝ × ℂ → M} (h : IsTubeSystem τ)

/-- The complement of the cores, as an open set. -/
def coresComplement : TopologicalSpace.Opens M := ⟨(tubeCores τ)ᶜ, h.isOpen_compl_tubeCores⟩

/-- The union of the tubes, as an open set. -/
def tubesUnion : TopologicalSpace.Opens M :=
  ⟨⋃ i, range (τ i),
    isOpen_iUnion fun i => (h.isLocalDiffeomorph i).isLocalHomeomorph.isOpenMap.isOpen_range⟩

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- The punctured tubes lie in the tubes. -/
theorem mem_tubesUnion {x : M} (hx : x ∈ puncturedPart τ) : x ∈ h.tubesUnion := by
  obtain ⟨i, p, -, rfl⟩ := mem_iUnion.1 hx
  exact mem_iUnion.2 ⟨i, p, rfl⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- A point of a tube off its core is in the complement of the cores. -/
theorem mem_coresComplement (i : Fin n) {p : ℝ × ℂ} (hp : p.2 ≠ 0) :
    τ i p ∈ h.coresComplement :=
  mt h.mem_tubeCores_iff.1 hp

open Classical in
/-- The gluing map, from the tubes to the complement of the cores. -/
def swapGluing (i₀ : Fin n) :
    PartialDiffeomorph (𝓡 3) (𝓡 3) h.tubesUnion h.coresComplement ∞ where
  toFun b := if hb : swapTubes τ b ∈ h.coresComplement then ⟨_, hb⟩
    else ⟨τ i₀ (0, 1), h.mem_coresComplement i₀ (by simp)⟩
  invFun a := if ha : swapTubes τ a ∈ h.tubesUnion then ⟨_, ha⟩
    else ⟨τ i₀ (0, 1), mem_iUnion.2 ⟨i₀, _, rfl⟩⟩
  source := {b | (b : M) ∈ puncturedPart τ}
  target := {a | (a : M) ∈ puncturedPart τ}
  map_source' b hb := by
    change _ ∈ puncturedPart τ
    simp only [dif_pos (show swapTubes τ b ∈ h.coresComplement from
      h.puncturedPart_subset (h.swapTubes_mem hb))]
    exact h.swapTubes_mem hb
  map_target' a ha := by
    change _ ∈ puncturedPart τ
    simp only [dif_pos (h.mem_tubesUnion (h.swapTubes_mem ha))]
    exact h.swapTubes_mem ha
  left_inv' b hb := by
    simp only [dif_pos (show swapTubes τ b ∈ h.coresComplement from
      h.puncturedPart_subset (h.swapTubes_mem hb)), h.swapTubes_swapTubes hb, dif_pos b.2,
      Subtype.coe_eta]
  right_inv' a ha := by
    simp only [dif_pos (h.mem_tubesUnion (h.swapTubes_mem ha)), h.swapTubes_swapTubes ha,
      dif_pos a.2, Subtype.coe_eta]
  open_source := h.isOpen_puncturedPart.preimage continuous_subtype_val
  open_target := h.isOpen_puncturedPart.preimage continuous_subtype_val
  contMDiffOn_toFun b hb := by
    refine ContMDiffAt.contMDiffWithinAt ?_
    have hc := (h.contMDiffAt_swapTubes hb).comp b contMDiff_subtype_val.contMDiffAt
    have he : (Subtype.val ∘ fun b : h.tubesUnion => if hb : swapTubes τ b ∈ h.coresComplement then
        (⟨_, hb⟩ : h.coresComplement)
        else ⟨τ i₀ (0, 1), h.mem_coresComplement i₀ (by simp)⟩) =ᶠ[𝓝 b]
        swapTubes τ ∘ Subtype.val := by
      filter_upwards [(h.isOpen_puncturedPart.preimage continuous_subtype_val).mem_nhds hb]
        with y hy
      simp only [comp_apply, dif_pos (show swapTubes τ y ∈ h.coresComplement from
        h.puncturedPart_subset (h.swapTubes_mem hy))]
    exact (h.coresComplement.isLocalDiffeomorph_val _).contMDiffAt_of_comp_o
      (IsInducing.subtypeVal.continuousAt_iff.2 (hc.continuousAt.congr he.symm))
      (hc.congr_of_eventuallyEq he)
  contMDiffOn_invFun a ha := by
    refine ContMDiffAt.contMDiffWithinAt ?_
    have hc := (h.contMDiffAt_swapTubes ha).comp a contMDiff_subtype_val.contMDiffAt
    have he : (Subtype.val ∘ fun a : h.coresComplement => if ha : swapTubes τ a ∈ h.tubesUnion then
        (⟨_, ha⟩ : h.tubesUnion) else ⟨τ i₀ (0, 1), mem_iUnion.2 ⟨i₀, _, rfl⟩⟩) =ᶠ[𝓝 a]
        swapTubes τ ∘ Subtype.val := by
      filter_upwards [(h.isOpen_puncturedPart.preimage continuous_subtype_val).mem_nhds ha]
        with y hy
      simp only [comp_apply, dif_pos (h.mem_tubesUnion (h.swapTubes_mem hy))]
    exact (h.tubesUnion.isLocalDiffeomorph_val _).contMDiffAt_of_comp_o
      (IsInducing.subtypeVal.continuousAt_iff.2 (hc.continuousAt.congr he.symm))
      (hc.congr_of_eventuallyEq he)

omit [IsManifold (𝓡 3) ∞ M] in
/-- The gluing map is the exchange. -/
theorem coe_swapGluing (i₀ : Fin n) {b : h.tubesUnion} (hb : (b : M) ∈ puncturedPart τ) :
    (h.swapGluing i₀ b : M) = swapTubes τ b :=
  congrArg Subtype.val (dif_pos (c := swapTubes τ b ∈ h.coresComplement)
    (h.puncturedPart_subset (h.swapTubes_mem hb)))

/-- The gluing map respects the orientation on the complement and the opposite one on the
tubes. -/
theorem preservesOrientationAt_swapGluing (o : ManifoldOrientation (𝓡 3) M) (i₀ : Fin n)
    (b : h.tubesUnion) (hb : b ∈ (h.swapGluing i₀).source) :
    PreservesOrientationAt ((-o).restrict h.tubesUnion) (o.restrict h.coresComplement)
      (h.swapGluing i₀) b := by
  have hA := o.isOrientationPreserving_restrict h.coresComplement (h.swapGluing i₀ b)
  have hB := (-o).isOrientationPreserving_restrict h.tubesUnion b
  have he : (Subtype.val ∘ h.swapGluing i₀) =ᶠ[𝓝 b] swapTubes τ ∘ Subtype.val := by
    filter_upwards [(h.swapGluing i₀).open_source.mem_nhds hb] with y hy
    exact h.coe_swapGluing i₀ hy
  refine PreservesOrientationAt.of_comp_left (g := Subtype.val) (o'' := o) hA ?_
    (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
    ((h.swapGluing i₀).mdifferentiableAt (by simp) hb)
  exact ((h.preservesOrientationAt_swapTubes o hb).comp hB
    ((h.contMDiffAt_swapTubes hb).mdifferentiableAt (by simp))
    (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))).congr he

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
include h in
/-- The closed unit tubes are compact. -/
theorem isCompact_closedTubes :
    IsCompact (⋃ i, τ i '' (univ ×ˢ Metric.closedBall (0 : ℂ) 1)) :=
  isCompact_iUnion fun i => h.isCompact_image i (isCompact_closedBall 0 1)

variable [CompactSpace M]

omit [IsManifold (𝓡 3) ∞ M] in
/-- The glued manifold is Hausdorff and compact. -/
theorem t2Space_and_compactSpace_openGluing (i₀ : Fin n) :
    T2Space (OpenGluing (h.swapGluing i₀)) ∧ CompactSpace (OpenGluing (h.swapGluing i₀)) := by
  set C : Set M := ⋃ i, τ i '' (univ ×ˢ Metric.closedBall (0 : ℂ) 1)
  set O : Set M := ⋃ i, τ i '' (univ ×ˢ Metric.ball (0 : ℂ) 1)
  have hO : IsOpen O := isOpen_iUnion fun i =>
    (h.isLocalDiffeomorph i).isLocalHomeomorph.isOpenMap _ (isOpen_univ.prod Metric.isOpen_ball)
  have hC : IsCompact C := h.isCompact_closedTubes
  have hCT : C ⊆ h.tubesUnion := iUnion_mono fun i => image_subset_range _ _
  have hcores : tubeCores τ ⊆ O := fun x hx => by
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨i, _, ⟨mem_univ _, Metric.mem_ball_self one_pos⟩, rfl⟩
  -- the exchange moves no point out of the unit tubes
  have hsw : ∀ x ∈ puncturedPart τ, x ∈ O → swapTubes τ x ∈ O := fun x hx hxO => by
    obtain ⟨i, p, ⟨-, hp⟩, rfl⟩ := mem_iUnion.1 hxO
    obtain ⟨q, -, hqn, e⟩ := h.exists_swapTubes_eq i
      (mt h.mem_tubeCores_iff.2 (h.puncturedPart_subset hx))
    exact mem_iUnion.2 ⟨i, q, ⟨mem_univ _, by
      rw [mem_ball_zero_iff, hqn]; exact mem_ball_zero_iff.1 hp⟩, e.symm⟩
  refine ⟨OpenGluing.t2Space fun a ha b hb => ?_, ?_⟩
  · have hbc : (b : M) ∈ tubeCores τ := by
      obtain ⟨i, p, hp⟩ := mem_iUnion.1 b.2
      refine hp ▸ h.mem_tubeCores_iff.2 (not_not.1 fun hp0 => hb ?_)
      exact mem_iUnion.2 ⟨i, p, hp0, hp⟩
    have haC : (a : M) ∉ C := fun hm => by
      obtain ⟨i, p, -, hp⟩ := mem_iUnion.1 hm
      exact ha (mem_iUnion.2 ⟨i, p, mt h.mem_tubeCores_iff.2 (hp.symm ▸ a.2), hp⟩)
    refine ⟨Subtype.val ⁻¹' Cᶜ, (hC.isClosed.isOpen_compl.preimage
        continuous_subtype_val).mem_nhds haC,
      Subtype.val ⁻¹' O, (hO.preimage continuous_subtype_val).mem_nhds (hcores hbc),
      fun x hx hxs hU => hU ?_⟩
    rw [h.coe_swapGluing i₀ hxs]
    exact iUnion_mono (fun i => image_mono (Set.prod_mono Subset.rfl Metric.ball_subset_closedBall))
      (hsw _ hxs hx)
  · refine OpenGluing.compactSpace (K := Subtype.val ⁻¹' Oᶜ) (K' := Subtype.val ⁻¹' C)
      (IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hO.isClosed_compl.isCompact
        (by rw [Subtype.range_coe]; exact compl_subset_compl.2 hcores))
      (IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hC
        (by rw [Subtype.range_coe]; exact hCT)) fun x => ?_
    obtain ⟨a, rfl⟩ | ⟨b, hb, rfl⟩ := OpenGluing.exists_left_or_right x
    · by_cases haO : (a : M) ∈ O
      · have haP : (a : M) ∈ puncturedPart τ := by
          obtain ⟨i, p, -, hp⟩ := mem_iUnion.1 haO
          exact mem_iUnion.2 ⟨i, p, mt h.mem_tubeCores_iff.2 (hp.symm ▸ a.2), hp⟩
        let b : h.tubesUnion := ⟨_, h.mem_tubesUnion (h.swapTubes_mem haP)⟩
        refine .inr ⟨b, ?_, ?_⟩
        · exact iUnion_mono (fun i => image_mono (Set.prod_mono Subset.rfl
            Metric.ball_subset_closedBall)) (hsw _ haP haO)
        · refine ((OpenGluing.left_eq_right_iff).2 ⟨h.swapTubes_mem haP, Subtype.ext ?_⟩).symm
          rw [h.coe_swapGluing i₀ (b := b) (h.swapTubes_mem haP)]
          exact h.swapTubes_swapTubes haP
      · exact .inl ⟨a, haO, rfl⟩
    · refine .inr ⟨b, ?_, rfl⟩
      obtain ⟨i, p, hp⟩ := mem_iUnion.1 b.2
      refine mem_iUnion.2 ⟨i, p, ⟨mem_univ _, ?_⟩, hp⟩
      rw [not_not.1 fun hp0 => hb (mem_iUnion.2 ⟨i, p, hp0, hp⟩)]
      exact Metric.mem_closedBall_self zero_le_one

include h in
open Classical in
/-- Every system of tubes in a compact oriented three-manifold has a surgery. -/
theorem exists_isSurgeryExchange (o : ManifoldOrientation (𝓡 3) M) :
    ∃ (N : ClosedOrientedManifold 3) (σ : Fin n → ℝ × ℂ → N.carrier) (ψ : M → N.carrier),
      IsSurgeryExchange o N.orientation τ σ ψ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨{ carrier := M, orientation := o }, fun i => i.elim0, id, ?_⟩
    rw [Subsingleton.elim τ fun i : Fin 0 => i.elim0]
    exact isSurgeryExchange_elim0 bijective_id
      (Diffeomorph.refl (𝓡 3) M ∞).isLocalDiffeomorph fun _ => preservesOrientationAt_id _
  let i₀ : Fin n := ⟨0, hn⟩
  let Φ := h.swapGluing i₀
  let oN := OpenGluing.orientation (Φ := Φ) (h.preservesOrientationAt_swapGluing o i₀)
  obtain ⟨hT, hK⟩ := h.t2Space_and_compactSpace_openGluing i₀
  let base : h.coresComplement := ⟨τ i₀ (0, 1), h.mem_coresComplement i₀ (by simp)⟩
  let ψ : M → OpenGluing Φ := fun x =>
    if hx : x ∈ h.coresComplement then OpenGluing.left Φ ⟨x, hx⟩ else OpenGluing.left Φ base
  let σ : Fin n → ℝ × ℂ → OpenGluing Φ := fun i p =>
    OpenGluing.right Φ ⟨τ i p, mem_iUnion.2 ⟨i, p, rfl⟩⟩
  have hψ : ∀ {x : M} (hx : x ∉ tubeCores τ), ψ x = OpenGluing.left Φ ⟨x, hx⟩ :=
    fun {x} hx => dif_pos (c := x ∈ h.coresComplement) hx
  have hψv : ψ ∘ Subtype.val = OpenGluing.left Φ := funext fun a => dif_pos a.2
  have hψd : ∀ x ∉ tubeCores τ, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ψ x := fun x hx =>
    (h.coresComplement.isLocalDiffeomorph_val ⟨x, hx⟩).of_comp_right
      (hψv ▸ OpenGluing.isLocalDiffeomorph_left _)
  have hσ : IsTubeSystem σ :=
    { isLocalDiffeomorph := fun i p =>
        ((h.tubesUnion.isLocalDiffeomorph_val ⟨τ i p, mem_iUnion.2 ⟨i, p, rfl⟩⟩).of_comp
          (g := fun p => (⟨τ i p, mem_iUnion.2 ⟨i, p, rfl⟩⟩ : h.tubesUnion))
          ((h.isLocalDiffeomorph i).contMDiff.continuous.subtype_mk _).continuousAt
          (h.isLocalDiffeomorph i p)).comp (K := 𝓡 3) (P := OpenGluing Φ)
            (OpenGluing.isLocalDiffeomorph_right _)
      periodic := fun i t z => congrArg (OpenGluing.right Φ) (Subtype.ext (h.periodic i t z))
      eq_imp := fun i j p q e =>
        h.eq_imp i j p q (congrArg Subtype.val (OpenGluing.right_injective e)) }
  refine ⟨{ carrier := OpenGluing Φ, orientation := oN }, σ, ψ,
    { source_tubes := h
      target_tubes := hσ
      isLocalDiffeomorphAt := hψd
      injOn := fun x hx y hy e => congrArg Subtype.val
        (OpenGluing.left_injective ((hψ hx).symm.trans (e.trans (hψ hy))))
      image_compl := ?_
      preservesOrientation := fun x hx => ?_
      exchange := fun i t u r hr => ?_ }⟩
  · ext w
    constructor
    · rintro ⟨x, hx, rfl⟩ hm
      obtain ⟨i, t, e⟩ := mem_iUnion.1 hm
      rw [hψ hx] at e
      obtain ⟨hs, -⟩ := OpenGluing.left_eq_right_iff.1 e.symm
      exact h.puncturedPart_subset hs (mem_iUnion.2 ⟨i, t, rfl⟩)
    · intro hw
      obtain ⟨a, rfl⟩ | ⟨b, hb, rfl⟩ := OpenGluing.exists_left_or_right w
      · exact ⟨a, a.2, hψ a.2⟩
      · obtain ⟨i, p, hp⟩ := mem_iUnion.1 b.2
        refine (hw ?_).elim
        have hp0 : p.2 = 0 := not_not.1 fun hp0 => hb (mem_iUnion.2 ⟨i, p, hp0, hp⟩)
        refine mem_iUnion.2 ⟨i, p.1, congrArg (OpenGluing.right Φ) (Subtype.ext ?_)⟩
        change τ i (p.1, 0) = (b : M)
        rw [← hp0, Prod.mk.eta, hp]
  · exact PreservesOrientationAt.of_comp_right (g := ψ) (o'' := oN)
      (f := (Subtype.val : h.coresComplement → M))
      (o.isOrientationPreserving_restrict h.coresComplement ⟨x, hx⟩)
      (PreservesOrientationAt.congr (f := OpenGluing.left Φ) (f' := ψ ∘ Subtype.val)
        (OpenGluing.isOrientationPreserving_left (h.preservesOrientationAt_swapGluing o i₀) ⟨x, hx⟩)
        (.of_forall fun a => congrFun hψv a))
      ((hψd _ hx).mdifferentiableAt (by simp))
      (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
  · have hz : ∀ s, (r : ℂ) * unitPoint s ≠ 0 := fun s =>
      mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Circle.coe_ne_zero _)
    have hmem : τ i (t, r * unitPoint u) ∈ puncturedPart τ := mem_iUnion.2 ⟨i, _, hz u, rfl⟩
    change OpenGluing.right Φ _ = ψ _
    rw [OpenGluing.right_of_mem hmem, hψ (mt h.mem_tubeCores_iff.1 (hz t))]
    exact congrArg _ (Subtype.ext ((h.coe_swapGluing i₀ hmem).trans (h.swapTubes_polar i t u hr)))

end Canon.IsTubeSystem
