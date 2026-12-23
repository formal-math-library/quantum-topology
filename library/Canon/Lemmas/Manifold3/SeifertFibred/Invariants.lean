import Canon.Lemmas.Manifold3.SeifertFibred.ExceptionalFibres
import Canon.Lemmas.Manifold3.SeifertFibred.IndexSum
import Canon.Lemmas.Manifold3.SeifertFibred.TubeSection
import Canon.Lemmas.Surface.ClosedTypesUnique
import Canon.Lemmas.Topology.SurfaceHomogeneous

/-!
# Existence and uniqueness of normalised Seifert invariants

The exceptional fibres are the cores of the tubes of index at least one, whatever the system; the
index of any section there is fixed modulo the multiplicity, so it is fixed by `0 < β < α`, and
then the index at the regular fibre is the sum of the indices over the regular part.

* `Manifold3.SeifertFibration.IsTubeSystem.mem_regularPart_iff`: the exceptional fibres.
* `Manifold3.SeifertFibration.exists_tubeSystem`, `exists_normalised_section`: existence.
* `Manifold3.SeifertFibration.IsTubeSystem.invariants_unique`: uniqueness.
-/

open Set Filter Topology Metric
open scoped Manifold

namespace Manifold3.SeifertFibration

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {S : SeifertFibration M} {r : ℕ}
  {V : Fin (r + 1) → S.FibredTube}

omit [IsManifold (𝓡 3) 1 M] in
/-- The open tube of a fibred tube lies over a chart centred at the core. -/
theorem FibredTube.exists_isTubeChart (V : S.FibredTube) :
    ∃ j, S.IsTubeChart V.p V.α V.openTube j ∧ j 0 = S.fibreMk V.centre := by
  obtain ⟨j, hj, hjφ, -⟩ := V.isTube_openTube.exists_chart
  refine ⟨j, ⟨V.isTube_openTube, hj, hjφ⟩, ?_⟩
  rw [← V.openTube_zero_one, ← hjφ]
  simp [tubeProj, V.α_pos.ne']

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M] in
/-- The core of a fibred tube is the fibre over the point of its centre. -/
theorem FibredTube.mem_core_iff (V : S.FibredTube) {x : M} :
    x ∈ V.core ↔ S.fibreMk x = S.fibreMk V.centre := by
  rw [V.core_eq_fibre_centre, eq_comm, S.fibreMk_eq_iff]
  rfl

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M] in
/-- Disjoint tubes have distinct centres. -/
theorem IsTubeSystem.injective_centre (hV : S.IsTubeSystem V) :
    Function.Injective fun i => S.fibreMk (V i).centre := by
  intro i i' h
  by_contra hne
  have hmem : (V i).centre ∈ range (V i').toFun :=
    (V i').mem_range_of_rel _ _ (S.fibreMk_eq_iff.1 h.symm) (mem_range_self _)
  exact disjoint_left.1 (hV.1 hne) (mem_range_self _) hmem

omit [IsManifold (𝓡 3) 1 M] in
/-- The exceptional fibres are the cores of the tubes after the first. -/
theorem IsTubeSystem.mem_regularPart_iff (hV : S.IsTubeSystem V) {b : Quotient S.fibres} :
    b ∈ S.regularPart ↔ ∀ i : Fin r, b ≠ S.fibreMk (V i.succ).centre := by
  constructor
  · rintro hb i rfl
    obtain ⟨φ, j, h, hj0, -⟩ := S.exists_isRegularDisc hb (univ_mem (f := 𝓝 _))
    obtain ⟨k, hk, hk0⟩ := (V i.succ).exists_isTubeChart
    have h' : S.IsTubeChart 0 1 φ j :=
      ⟨h.isTube, h.isOpenEmbedding, fun a => by simp [tubeProj, h.fibreMk_eq]⟩
    have := hk.multiplicity_eq h' (hk0.trans hj0.symm)
    have := hV.2.2.1 i
    omega
  · intro hb
    obtain ⟨x, rfl⟩ := S.fibreMk_surjective b
    obtain ⟨W, hxW, hW⟩ := FurtherNotions.exists_regular_of_isTubeSystem hV x fun i hx =>
      hb i ((V i.succ).mem_core_iff.1 hx)
    rw [W.mem_core_iff.1 hxW, ← W.openTube_zero_one]
    have h := W.isTube_openTube
    rw [hW] at h
    exact h.mem_regularPart (0, 1)

/-- An index at the centre of a positive tube is fixed modulo the multiplicity by the twist. -/
theorem IsTubeChart.exists_det_index {p : ℤ} {q : ℕ} {φ : ℂ × Circle → M}
    {j : ℂ → Quotient S.fibres} (h : S.IsTubeChart p q φ j) (hpos : IsPositiveAt o φ (0, 1))
    {F : Set (Quotient S.fibres)} {s : Quotient S.fibres → M} (hs : S.IsSectionOn univ F s)
    {d : ℤ} (hd : S.HasIndex o s (j 0) d) : ∃ a : ℤ, a * q - d * p = 1 := by
  obtain ⟨δ, c, hδ, hsub, hc, hcs, hd'⟩ := h.exists_hasIndex hpos hs univ_mem
  rw [hd.unique hd']
  exact h.exists_det hδ (hc.mono hsub) fun v hv => (hcs v (hsub hv)).1

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M] in
/-- Two normalised solutions of `a q - d p = 1` coincide. -/
theorem det_unique {p a a' d d' : ℤ} {q : ℕ} (h : a * q - d * p = 1) (h' : a' * q - d' * p = 1)
    (hd : 0 < d) (hdq : d < q) (hd' : 0 < d') (hdq' : d' < q) : d = d' := by
  have hpq : IsCoprime (q : ℤ) p := ⟨a, -d, by linarith⟩
  have hdvd : (q : ℤ) ∣ d - d' :=
    hpq.dvd_of_dvd_mul_right ⟨a - a', by linear_combination -h + h'⟩
  have := Int.eq_zero_of_abs_lt_dvd hdvd (by rw [abs_lt]; constructor <;> linarith)
  linarith

/-- Systems of positive tubes exist. -/
theorem exists_tubeSystem [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (o : Manifold.Orientation (𝓡 3) M) (S : SeifertFibration M) :
    ∃ (r : ℕ) (V : Fin (r + 1) → S.FibredTube), S.IsTubeSystem V ∧ ∀ i, (V i).IsPositive o := by
  classical
  have := S.t2Space_fibreSpace
  have hM : TopManifold.boundary 3 M = ∅ := TopManifold.boundary_eq_empty_of_chartedSpace
  have : CompactSpace (Quotient S.fibres) := Quotient.compactSpace
  have hE : (univ \ S.regularPart).Finite := S.finite_compl_regularPart_inter hM isCompact_univ
  obtain ⟨b₀, hb₀⟩ : S.regularPart.Nonempty := by
    obtain ⟨x⟩ := (inferInstance : Nonempty M)
    obtain ⟨p, q, φ, hφ, -⟩ := S.exists_isTube hM x (Filter.univ_mem)
    exact ⟨_, hφ.mem_regularPart_of_ne_zero (a := (1, 1)) one_ne_zero⟩
  obtain ⟨r, e⟩ : ∃ r, Nonempty (Fin r ≃ ↥(univ \ S.regularPart)) :=
    by
    have := hE.to_subtype
    exact ⟨_, ⟨(Finite.equivFin ↥(univ \ S.regularPart)).symm⟩⟩
  obtain ⟨e⟩ := e
  let b : Fin (r + 1) → Quotient S.fibres := Fin.cons b₀ fun i => (e i : Quotient S.fibres)
  have hbinj : Function.Injective b := Fin.cons_injective_iff.2
    ⟨fun ⟨i, hi⟩ => (e i).2.2 ((show (e i : Quotient S.fibres) = b₀ from hi).symm ▸ hb₀),
      Subtype.val_injective.comp e.injective⟩
  obtain ⟨W, hW, hWd⟩ := (finite_range b).t2_separation
  choose p q φ j h hpos hj0 using fun i => S.exists_positive_chart o (b i)
  have hrad : ∀ i, ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ closedBall 0 ρ ⊆ j i ⁻¹' W (b i) := fun i => by
    obtain ⟨ρ, hρ, hsub⟩ := nhds_basis_closedBall.mem_iff.1
      (((hW (b i)).2.preimage (h i).isOpenEmbedding.continuous).mem_nhds
        (show j i 0 ∈ W (b i) from (hj0 i).symm ▸ (hW (b i)).1))
    exact ⟨min ρ 1, lt_min hρ one_pos, min_le_right _ _,
      (closedBall_subset_closedBall (min_le_left _ _)).trans hsub⟩
  choose ρ hρ hρ1 hρW using hrad
  let V : Fin (r + 1) → S.FibredTube := fun i => (h i).isTube.toFibredTube (hρ i)
  have hVW : ∀ i, ∀ x ∈ range (V i).toFun, S.fibreMk x ∈ W (b i) := by
    rintro i _ ⟨x, rfl⟩
    show S.fibreMk (φ i ((ρ i : ℂ) * x.1, x.2)) ∈ _
    rw [← (h i).fibreMk_eq]
    refine hρW i (mem_closedBall_zero_iff.2 ?_)
    have hx : ‖(ρ i : ℂ) * x.1‖ ≤ ρ i := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ i).le]
      exact mul_le_of_le_one_right (hρ i).le (mem_closedBall_zero_iff.1 x.1.2)
    rw [norm_tubeProj]
    exact ((pow_le_of_le_one (norm_nonneg _) (hx.trans (hρ1 i))
      (h i).isTube.ne_zero)).trans hx
  have hcentre : ∀ i, S.fibreMk (V i).centre = b i := fun i => by
    show S.fibreMk (φ i ((ρ i : ℂ) * 0, 1)) = _
    rw [← (h i).fibreMk_eq, ← hj0 i]
    simp [tubeProj, (h i).isTube.ne_zero]
  refine ⟨r, V, FurtherNotions.isTubeSystem_of_forall_regular (fun i i' hne => disjoint_left.2
    fun x hx hx' => hne (hbinj (hWd.elim_set (mem_range_self i) (mem_range_self i') _ (hVW i x hx)
      (hVW i' x hx')))) ?_ (fun i => ?_) fun x hx => ?_,
    fun i => ((h i).isTube.isPositive_toFibredTube_iff (hρ i)).2 (hpos i)⟩
  · obtain ⟨ψ, k, hk, hk0, -⟩ := S.exists_isRegularDisc hb₀ (univ_mem (f := 𝓝 _))
    exact (h 0).multiplicity_eq ⟨hk.isTube, hk.isOpenEmbedding,
      fun a => by simp [tubeProj, hk.fibreMk_eq]⟩ ((hj0 0).trans hk0.symm)
  · by_contra hlt
    have h1 : q i.succ = 1 := by
      have := Nat.pos_of_ne_zero (h i.succ).isTube.ne_zero
      change ¬ 2 ≤ q i.succ at hlt
      omega
    have hreg := (h1 ▸ (h i.succ).isTube : S.IsTube (p i.succ) 1 (φ i.succ)).mem_regularPart (0, 1)
    rw [← (h i.succ).fibreMk_eq, show tubeProj (p i.succ) (q i.succ) ((0, 1) : ℂ × Circle) = 0 by
      simp [tubeProj, (h i.succ).isTube.ne_zero], hj0] at hreg
    exact (e i).2.2 (by simpa [b] using hreg)
  · have hxR : S.fibreMk x ∈ S.regularPart := by_contra fun hx' =>
      hx (e.symm ⟨_, trivial, hx'⟩) ((V _).mem_core_iff.2 (by simp [hcentre, b]))
    obtain ⟨ψ, k, hk, hk0, -⟩ := S.exists_isRegularDisc hxR (univ_mem (f := 𝓝 _))
    refine ⟨hk.isTube.toFibredTube one_pos, (FibredTube.mem_core_iff _).2 ?_, rfl⟩
    show _ = S.fibreMk (ψ (((1 : ℝ) : ℂ) * 0, 1))
    rw [hk.fibreMk_eq, ← hk0, mul_zero]

/-- For each positive system there is a section with normalised indices. -/
theorem exists_normalised_section [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (hV : S.IsTubeSystem V) (hpos : ∀ i, (V i).IsPositive o) :
    ∃ (σ : Set M) (β : Fin (r + 1) → ℤ), S.IsSectionOff V σ ∧
      (∀ i, (V i).HasBoundaryPair σ (β i)) ∧
      ∀ i : Fin r, 0 < β i.succ ∧ β i.succ < ((V i.succ).α : ℤ) ∧
        IsCoprime ((V i.succ).α : ℤ) (β i.succ) := by
  have := S.t2Space_fibreSpace
  have hM : TopManifold.boundary 3 M = ∅ := TopManifold.boundary_eq_empty_of_chartedSpace
  obtain ⟨_⟩ := S.nonempty_chartedSpace_fibreSpace hM
  have : ConnectedSpace (Quotient S.fibres) :=
    S.fibreMk_surjective.connectedSpace S.continuous_fibreMk
  choose j hj hj0 using fun i : Fin r => (V i.succ).exists_isTubeChart
  have hdet : ∀ i : Fin r, ∃ a c : ℤ, a * (V i.succ).α - c * (V i.succ).p = 1 ∧
      0 < -c ∧ -c < (V i.succ).α := by
    intro i
    obtain ⟨x, y, hxy⟩ := (V i.succ).isCoprime
    have hα : (2 : ℤ) ≤ (V i.succ).α := by exact_mod_cast hV.2.2.1 i
    refine ⟨y + (V i.succ).p * (x / (V i.succ).α), -(x % (V i.succ).α), ?_, ?_,
      (neg_neg _).trans_lt (Int.emod_lt_of_pos _ (by linarith))⟩
    · rw [Int.emod_def]
      linear_combination hxy
    · rw [neg_neg]
      refine lt_of_le_of_ne (Int.emod_nonneg _ (by linarith)) fun h => ?_
      have hx : ((V i.succ).α : ℤ) ∣ 1 := by
        obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero h.symm
        exact ⟨y + k * (V i.succ).p, by linear_combination -hxy + (V i.succ).p * hk⟩
      have := Int.le_of_dvd one_pos hx
      linarith
  choose a c hac hc0 hcα using hdet
  have hcen := hV.injective_centre
  obtain ⟨F, s, hs, hF, hmodel⟩ := S.exists_isSectionOn_univ hM
    (fun E hE => by
      rw [compl_eq_univ_sdiff]
      exact SurfaceHomogeneous.isPreconnected_diff_finite isOpen_univ isPreconnected_univ hE)
    (fun i => (hj i).isTube) (fun i => (hj i).isOpenEmbedding) (fun i => (hj i).fibreMk_eq)
    (fun i i' h => Fin.succ_injective _ (hcen (by simpa only [hj0] using h))) hac
    (fun b hb => by
      rw [hV.mem_regularPart_iff] at hb
      push Not at hb
      obtain ⟨i, hi⟩ := hb
      exact ⟨i, (hj0 i).trans hi.symm⟩)
    (x₀ := S.fibreMk (V 0).centre) fun i => by
      rw [hj0]
      exact fun h => Fin.succ_ne_zero i (hcen h)
  obtain ⟨σ, β, hσ, hβ⟩ := exists_isSectionOff_of_isSectionOn hV.1 hpos hs (hF.trans (by
    rintro b (⟨i, rfl⟩ | rfl)
    exacts [⟨i.succ, (hj0 i).symm⟩, ⟨0, rfl⟩]))
  refine ⟨σ, β, hσ, hβ.1, fun i => ?_⟩
  have hβc : β i.succ = -c i := by
    obtain ⟨δ, hδ, hδs⟩ := nhds_basis_closedBall.mem_iff.1
      (mem_nhdsWithin_iff_eventually.1 (hmodel i))
    refine neg_eq_iff_eq_neg.1 ((hβ.2 i.succ).unique (hj0 i ▸ ?_))
    have hd : ContinuousOn (fun v : ℂ => Jordan.dir v) (sphere 0 δ) :=
      Jordan.continuousOn_dir.mono fun v hv => ne_of_mem_sphere hv hδ.ne'
    refine ⟨_, _, _, j i, δ, tubeSectionPoint (V i.succ).α (a i) (c i), hj i,
      (V i.succ).isPositiveAt_openTube_iff.2 (hpos _), rfl, hδ,
      continuousOn_tubeSectionPoint.mono fun v hv => hv.2, fun v hv => ?_, ?_⟩
    · exact ⟨tubeProj_tubeSectionPoint (V i.succ).α_pos.ne' (hac i) hv.2, (hδs hv.1 hv.2).symm⟩
    · have := Circle.winding_mul_zpow (g := fun _ => (1 : Circle)) hδ.le continuousOn_const hd (c i)
      simp only [one_mul] at this
      show Circle.winding (fun v => Jordan.dir v ^ c i) 0 δ = _
      rw [this, Circle.winding_eq_zero hδ.le continuousOn_const,
        show (fun v : ℂ => Jordan.dir v) = fun v => Jordan.dir (v - 0) by simp,
        Circle.winding_dir_sub_of_mem_ball (mem_ball_self hδ)]
      ring
  rw [hβc]
  exact ⟨hc0 i, hcα i, a i, (V i.succ).p, by linear_combination hac i⟩

/-- The index at the regular fibre is the sum of the indices over the regular part. -/
theorem IsTubeSystem.finsum_sectionIndex (hV : S.IsTubeSystem V) {s : Quotient S.fibres → M}
    {β : ℤ} (hs : S.IsSectionOn univ (range fun i => S.fibreMk (V i).centre) s)
    (hβ : S.HasIndex o s (S.fibreMk (V 0).centre) β) :
    ∑ᶠ b ∈ S.regularPart, S.sectionIndex o s b = β := by
  have h0 : S.fibreMk (V 0).centre ∈ S.regularPart :=
    hV.mem_regularPart_iff.2 fun i h => Fin.succ_ne_zero i (hV.injective_centre h.symm)
  rw [finsum_mem_eq_sum_of_subset (t := {S.fibreMk (V 0).centre}) _ ?_ (by simpa using h0),
    Finset.sum_singleton, hβ.sectionIndex_eq]
  rintro b ⟨hb, hb'⟩
  obtain ⟨i, rfl⟩ := support_sectionIndex_subset hs hb'
  cases i using Fin.cases with
  | zero => simp
  | succ i => exact absurd rfl (hV.mem_regularPart_iff.1 hb i)

/-- **Normalised Seifert invariants are well defined.** -/
theorem IsTubeSystem.invariants_unique [T2Space M] [CompactSpace M] (hV : S.IsTubeSystem V)
    (hpos : ∀ i, (V i).IsPositive o) {σ : Set M} (hσ : S.IsSectionOff V σ)
    {β : Fin (r + 1) → ℤ} (hβ : ∀ i, (V i).HasBoundaryPair σ (β i))
    (hn : ∀ i : Fin r, 0 < β i.succ ∧ β i.succ < ((V i.succ).α : ℤ)) {r' : ℕ}
    {V' : Fin (r' + 1) → S.FibredTube} (hV' : S.IsTubeSystem V')
    (hpos' : ∀ i, (V' i).IsPositive o) {σ' : Set M} (hσ' : S.IsSectionOff V' σ')
    {β' : Fin (r' + 1) → ℤ} (hβ' : ∀ i, (V' i).HasBoundaryPair σ' (β' i))
    (hn' : ∀ i : Fin r', 0 < β' i.succ ∧ β' i.succ < ((V' i.succ).α : ℤ)) :
    β 0 = β' 0 ∧ (Finset.univ.val.map fun i : Fin r => ((V i.succ).α, β i.succ)) =
      Finset.univ.val.map fun i : Fin r' => ((V' i.succ).α, β' i.succ) := by
  obtain ⟨s, hs, hidx⟩ := exists_isSectionOn_of_isSectionOff hV.1 hpos hσ hβ
  obtain ⟨s', hs', hidx'⟩ := exists_isSectionOn_of_isSectionOff hV'.1 hpos' hσ' hβ'
  have hsame : ∀ i : Fin r, ∃ i' : Fin r',
      S.fibreMk (V' i'.succ).centre = S.fibreMk (V i.succ).centre := fun i => by
    by_contra hne
    push Not at hne
    exact hV.mem_regularPart_iff.1 (hV'.mem_regularPart_iff.2 fun i' h => hne i' h.symm) i rfl
  choose π hπ using hsame
  have hπbij : Function.Bijective π := by
    refine ⟨fun i i' h => Fin.succ_injective _ (hV.injective_centre ?_), fun i' => ?_⟩
    · simp only [← hπ, h]
    · by_contra hne
      push Not at hne
      refine hV'.mem_regularPart_iff.1 (hV.mem_regularPart_iff.2 fun i h => hne i ?_) i' rfl
      exact Fin.succ_injective _ (hV'.injective_centre ((hπ i).trans h.symm))
  have hpair : ∀ i, ((V i.succ).α, β i.succ) = ((V' (π i).succ).α, β' (π i).succ) := by
    intro i
    obtain ⟨j, hj, hj0⟩ := (V i.succ).exists_isTubeChart
    obtain ⟨j', hj', hj0'⟩ := (V' (π i).succ).exists_isTubeChart
    have hα := hj.multiplicity_eq hj' (by rw [hj0, hj0', hπ])
    have hposj := (V i.succ).isPositiveAt_openTube_iff.2 (hpos i.succ)
    obtain ⟨a, ha⟩ := hj.exists_det_index hposj hs (hj0.symm ▸ hidx i.succ)
    obtain ⟨a', ha'⟩ := hj.exists_det_index hposj hs'
      (hj0.symm ▸ hπ i ▸ hidx' (π i).succ)
    obtain ⟨x1, x2⟩ := hn i
    obtain ⟨y1, y2⟩ := hn' (π i)
    exact Prod.ext hα (det_unique (p := -(V i.succ).p) (a := a) (a' := a')
      (by linear_combination ha) (by linear_combination ha') x1 x2 y1 (hα ▸ y2))
  have hexc : ∀ b ∉ S.regularPart, S.sectionIndex o s b = S.sectionIndex o s' b := by
    intro b hb
    rw [hV.mem_regularPart_iff] at hb
    push Not at hb
    obtain ⟨i, rfl⟩ := hb
    rw [(hidx i.succ).sectionIndex_eq, ← hπ i, (hidx' (π i).succ).sectionIndex_eq]
    exact congrArg (fun x => -x.2) (hpair i)
  have hsum : β 0 = β' 0 := by
    rw [← neg_inj, ← hV.finsum_sectionIndex hs (hidx 0), ← hV'.finsum_sectionIndex hs' (hidx' 0)]
    exact finsum_sectionIndex_eq hs hs' hexc
  refine ⟨hsum, ?_⟩
  rw [← Multiset.map_univ_val_equiv (Equiv.ofBijective π hπbij),
    Multiset.map_map]
  exact Multiset.map_congr rfl fun i _ => hpair i

end Manifold3.SeifertFibration
