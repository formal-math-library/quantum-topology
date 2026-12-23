import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.Cells
import Canon.Other.Proofs.Lemmas.Topology.Shrinking

/-!
# Making a chart regular near a compact set

Where handles can be straightened, an open partial homeomorphism from space to a smooth
three-manifold is made a local diffeomorphism on a compact set by composing it with a homeomorphism
of space which has compact support in the source and moves every point as little as wished: the
cells of a fine grid are straightened by dimension, those with the same directions independently.
Cells along which the map is regular already are left alone, so the homeomorphism fixes the points
deep inside the regular set.

## Main results

* `Canon.Smoothing.HandleStraightens.exists_homeomorph`: one handle;
* `Canon.Smoothing.exists_regular_near_rel`: a compact set, keeping the points deep inside the set
  where the map is regular already;
* `Canon.Smoothing.exists_regular_near`: a compact set.
-/

noncomputable section

open Set Filter Topology Metric
open scoped Manifold ContDiff

namespace Canon.Smoothing

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {N : Type*} [TopologicalSpace N] [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N]

/-- A chart of the atlas is a local diffeomorphism on its domain. -/
theorem isLocalDiffeomorphAt_of_mem_atlas {c : OpenPartialHomeomorph N E3} (hc : c ∈ atlas E3 N)
    {q : N} (hq : q ∈ c.source) : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ c q :=
  ⟨{ toPartialEquiv := c.toPartialEquiv
     open_source := c.open_source
     open_target := c.open_target
     contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
     contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas
       (IsManifold.subset_maximalAtlas hc) }, hq, fun _ _ => rfl⟩

/-- A straightened handle: where the image of a handle lies in the source of a chart and the map
is regular at the end, a homeomorphism of space supported in a compact part of the handle makes
the map regular along the core. -/
theorem HandleStraightens.exists_homeomorph {k : ℕ} (H : HandleStraightens k)
    (e : OpenPartialHomeomorph E3 N) (τ : E3 ≃ₜ E3) {ψ : E3 → E3} (hψ : IsOpenEmbedding ψ)
    (hd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ψ) {p : N} (hsrc : ∀ x, τ (ψ x) ∈ e.source)
    (hp : ∀ x, e (τ (ψ x)) ∈ (chartAt E3 p).source)
    (hend : ∀ x ∈ handleEnd k, ψ x ∈ regularSet (e ∘ τ)) :
    ∃ σ : E3 ≃ₜ E3, (∃ D : Set E3, IsCompact D ∧ EqOn σ id (ψ '' D)ᶜ) ∧
      ∀ x ∈ handleCore k, ψ x ∈ regularSet (e ∘ τ ∘ σ) := by
  set χ := chartAt E3 p
  have hg : IsOpenEmbedding fun x => χ (e (τ (ψ x))) := by
    refine ((((hψ.toOpenPartialHomeomorph ψ).trans τ.toOpenPartialHomeomorph).trans e).trans
      χ).isOpenEmbedding ?_
    ext x
    simpa [OpenPartialHomeomorph.trans_source] using ⟨hsrc x, hp x⟩
  obtain ⟨g', hg', hrange, ⟨K, hK, hKeq⟩, hcore⟩ := H _ hg fun x hx =>
    ((hd x).comp (K := 𝓡 3) (P := N) (hend x hx)).comp (K := 𝓡 3) (P := E3)
      (isLocalDiffeomorphAt_of_mem_atlas (chart_mem_atlas E3 p) (hp x))
  let q : E3 ≃ₜ E3 := hg'.isEmbedding.toHomeomorph.trans
    ((Homeomorph.setCongr hrange).trans hg.isEmbedding.toHomeomorph.symm)
  have hq : ∀ x, χ (e (τ (ψ (q x)))) = g' x := fun x =>
    congrArg Subtype.val (hg.isEmbedding.toHomeomorph.apply_symm_apply
      (Homeomorph.setCongr hrange (hg'.isEmbedding.toHomeomorph x)))
  obtain ⟨σ, hσ, hσK⟩ := exists_homeomorph_extend hψ q hK fun x hx =>
    hg.injective ((hq x).trans (hKeq hx))
  refine ⟨σ, ⟨K, hK, fun y hy => hσK y hy⟩, fun x hx => ?_⟩
  have hpx : e (τ (σ (ψ x))) ∈ χ.source := by rw [hσ]; exact hp _
  refine (hd x).of_comp_right ((isLocalDiffeomorphAt_of_mem_atlas (chart_mem_atlas E3 p)
    (show ((e ∘ τ ∘ σ) ∘ ψ) x ∈ χ.source from hpx)).of_comp
    (g := (e ∘ τ ∘ σ) ∘ ψ) ?_ ?_)
  · refine (e.continuousAt ?_).comp
      ((τ.continuous.comp (σ.continuous.comp hψ.continuous)).continuousAt)
    show τ (σ (ψ x)) ∈ e.source
    rw [hσ]
    exact hsrc _
  · refine (hcore hx).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    show χ (e (τ (σ (ψ z)))) = g' z
    rw [hσ, hq]

/-- The cells with given directions are straightened independently, in their thickened open
cells. -/
theorem exists_regular_stage (e : OpenPartialHomeomorph E3 N) (τ : E3 ≃ₜ E3)
    {S : Finset (Fin 3)} (H : HandleStraightens S.card) {T : Set (Fin 3 → ℤ)} (hT : T.Finite)
    (hbd : ∀ c ∈ T, gridCell c S \ gridBox c S ⊆ regularSet (e ∘ τ))
    (hsrc : ∀ c ∈ T, ∀ y ∈ gridBox c S, τ y ∈ e.source)
    (hchart : ∀ c ∈ T, ∃ p : N, ∀ y ∈ gridBox c S, e (τ y) ∈ (chartAt E3 p).source) :
    ∃ σ : E3 ≃ₜ E3, (∃ D : Set E3, IsCompact D ∧ D ⊆ ⋃ c ∈ T, gridBox c S ∧ EqOn σ id Dᶜ) ∧
      (∀ y, σ y = y ∨ ∃ c ∈ T, y ∈ gridBox c S ∧ σ y ∈ gridBox c S) ∧
      (∀ c ∈ T, gridCell c S ⊆ regularSet (e ∘ τ ∘ σ)) ∧
      ∀ y ∈ regularSet (e ∘ τ), (∀ c ∈ T, y ∉ gridBox c S) → y ∈ regularSet (e ∘ τ ∘ σ) := by
  induction T, hT using Set.Finite.induction_on with
  | empty => exact ⟨.refl _, ⟨∅, isCompact_empty, empty_subset _, fun _ _ => rfl⟩,
      fun y => .inl rfl, fun c hc => absurd hc (notMem_empty c), fun y hy _ => hy⟩
  | @insert c T hc _ ih =>
    obtain ⟨σ, ⟨D, hD, hDT, hDeq⟩, hmove, hcells, hkeep⟩ := ih
      (fun c' h => hbd c' (mem_insert_of_mem _ h)) (fun c' h => hsrc c' (mem_insert_of_mem _ h))
      fun c' h => hchart c' (mem_insert_of_mem _ h)
    have hne : ∀ {c'}, c' ∈ T → (c', S) ≠ (c, S) := fun {c'} h e =>
      hc (Eq.mp (congrArg (· ∈ T) (congrArg Prod.fst e)) h)
    have hbd' : gridCell c S \ gridBox c S ⊆ regularSet (e ∘ τ ∘ σ) := fun y hy =>
      hkeep y (hbd c (mem_insert _ _) hy) fun c' h' hy' =>
        disjoint_left.1 (disjoint_gridBox_gridCell le_rfl (hne h').symm) hy' hy.1
    -- the new thickened cell is not touched by the cells straightened before
    have hfix : ∀ y ∈ gridBox c S, σ y = y := fun y hy => by
      rcases hmove y with h | ⟨c', h', hy', -⟩
      · exact h
      · exact absurd hy' (disjoint_left.1 (disjoint_gridBox fun e => hne h' (by rw [e])) hy)
    obtain ⟨ψ, hψ, hψd, hψr, hψend, hψcore⟩ := exists_handle_of_gridCell
      (isOpen_regularSet (e ∘ τ ∘ σ)) isOpen_univ hbd' (subset_univ _)
    have hbox : ∀ x, ψ x ∈ gridBox c S := fun x => (hψr (mem_range_self x)).1
    obtain ⟨p, hp⟩ := hchart c (mem_insert _ _)
    obtain ⟨σ', ⟨D', hD', hσ'⟩, hcore⟩ := H.exists_homeomorph e (σ.trans τ) hψ hψd
      (p := p) (fun x => by simpa [hfix _ (hbox x)] using hsrc c (mem_insert _ _) _ (hbox x))
      (fun x => by simpa [hfix _ (hbox x)] using hp _ (hbox x))
      fun x hx => hψend (mem_image_of_mem ψ hx)
    have hclosed : IsClosed (ψ '' D') := (hD'.image hψ.continuous).isClosed
    have hin : ∀ y, σ' y ≠ y → y ∈ gridBox c S ∧ σ' y ∈ gridBox c S := fun y hy => by
      have hy' : y ∈ ψ '' D' := by_contra fun h => hy (hσ' h)
      have hy'' : σ' y ∈ ψ '' D' := by_contra fun h =>
        hy (σ'.injective (hσ' h))
      exact ⟨by obtain ⟨x, -, rfl⟩ := hy'; exact hbox x,
        by obtain ⟨x, -, hx⟩ := hy''; exact hx ▸ hbox x⟩
    have keep : ∀ y ∈ regularSet (e ∘ τ ∘ σ), y ∉ gridBox c S →
        y ∈ regularSet (e ∘ τ ∘ (σ'.trans σ)) := fun y hy hne =>
      mem_regularSet_of_eqOn hclosed
        (fun z hz => congrArg (e ∘ τ ∘ σ) (hσ' hz)) hy
        fun ⟨x, _, hx⟩ => hne (hx ▸ hbox x)
    refine ⟨σ'.trans σ, ⟨D ∪ ψ '' D', hD.union (hD'.image hψ.continuous), ?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [biUnion_insert]
      refine union_subset (hDT.trans subset_union_right) ?_
      rintro _ ⟨x, -, rfl⟩
      exact .inl (hbox x)
    · intro y hy
      rw [mem_compl_iff, mem_union, not_or] at hy
      exact (congrArg σ (hσ' hy.2)).trans (hDeq hy.1)
    · intro y
      by_cases hy : σ' y = y
      · rcases hmove y with h | ⟨c', h', hy'⟩
        · exact .inl (by simpa [hy] using h)
        · exact .inr ⟨c', mem_insert_of_mem _ h', hy'.1, by simpa [hy] using hy'.2⟩
      · exact .inr ⟨c, mem_insert _ _, (hin y hy).1,
          by simpa [hfix _ (hin y hy).2] using (hin y hy).2⟩
    · refine forall_mem_insert.2 ⟨fun y hy => ?_, fun c' h' y hy => ?_⟩
      · by_cases hyb : y ∈ gridBox c S
        · obtain ⟨x, hx, rfl⟩ := hψcore ⟨hy, hyb⟩
          exact hcore x hx
        · exact keep y (hbd' ⟨hy, hyb⟩) hyb
      · exact keep y (hcells c' h' hy) fun hyb =>
          disjoint_left.1 (disjoint_gridBox_gridCell le_rfl (hne h')) hyb hy
    · intro y hy hn
      exact keep y (hkeep y hy fun c' h' => hn c' (mem_insert_of_mem _ h'))
        (hn c (mem_insert _ _))

/-- The middle of a cell lies in the cell and in its thickened open cell. -/
theorem exists_mem_gridCell_inter_gridBox (c : Fin 3 → ℤ) (S : Finset (Fin 3)) :
    ∃ m : E3, m ∈ gridCell c S ∧ m ∈ gridBox c S :=
  ⟨WithLp.toLp 2 fun i => if i ∈ S then (c i : ℝ) + 1 / 2 else c i,
    fun i => ⟨fun hi => by simp only [hi, if_true]; constructor <;> norm_num,
      fun hi => by simp [hi]⟩,
    fun i => ⟨fun hi => by simp only [hi, if_true]; constructor <;> norm_num,
      fun hi => by simp [hi]⟩⟩

/-- The cells below a finite family of cubes with room around them are straightened by
dimension, no point moving by more than sixteen units and none with forty units of room in the
regular set moving at all. -/
theorem exists_regular_cubes (H : ∀ k ≤ 3, HandleStraightens k)
    (e : OpenPartialHomeomorph E3 N) {Q : Set (Fin 3 → ℤ)} (hQ : Q.Finite)
    (hroom : ∀ q ∈ Q, ∀ y ∈ gridCell q Finset.univ, closedBall y 30 ⊆ e.source ∧
      ∃ p : N, MapsTo e (closedBall y 30) (chartAt E3 p).source) :
    ∃ τ : E3 ≃ₜ E3, (∃ D : Set E3, IsCompact D ∧ D ⊆ e.source ∧ EqOn τ id Dᶜ) ∧
      (∀ y, dist (τ y) y ≤ 16) ∧ (∀ y, closedBall y 40 ⊆ regularSet e → τ y = y) ∧
      ∀ q ∈ Q, gridCell q Finset.univ ⊆ regularSet (e ∘ τ) := by
  suffices key : ∀ 𝒮 : Finset (Finset (Fin 3)), (∀ S ∈ 𝒮, ∀ i ∈ S, S.erase i ∈ 𝒮) →
      ∃ τ : E3 ≃ₜ E3, (∃ D : Set E3, IsCompact D ∧ D ⊆ e.source ∧ EqOn τ id Dᶜ) ∧
        (∀ y, dist (τ y) y ≤ 2 * (𝒮.card : ℝ)) ∧
        (∀ y, closedBall y (5 * (𝒮.card : ℝ)) ⊆ regularSet e → τ y = y) ∧
        ∀ S ∈ 𝒮, ∀ c, (∃ q ∈ Q, gridCell c S ⊆ gridCell q Finset.univ) →
          gridCell c S ⊆ regularSet (e ∘ τ) by
    obtain ⟨τ, hτ, hd, hk, hr⟩ := key Finset.univ fun _ _ _ _ => Finset.mem_univ _
    have h8 : (Finset.univ : Finset (Finset (Fin 3))).card = 8 := rfl
    refine ⟨τ, hτ, fun y => (hd y).trans ?_,
      fun y hy => hk y ((closedBall_subset_closedBall ?_).trans hy),
      fun q hq => hr _ (Finset.mem_univ _) q ⟨q, hq, subset_rfl⟩⟩ <;> rw [h8] <;> norm_num
  intro 𝒮
  refine Finset.induction_on_max_value (α := ℕ) Finset.card 𝒮
    (fun _ => ⟨.refl _, ⟨∅, isCompact_empty, empty_subset _, fun _ _ => rfl⟩,
      fun y => by simp, fun y _ => rfl, fun S hS => absurd hS (Finset.notMem_empty S)⟩) ?_
  intro S 𝒮 hS hmax ih hdown
  have hdown' : ∀ S' ∈ 𝒮, ∀ i ∈ S', S'.erase i ∈ 𝒮 := fun S' hS' i hi => by
    refine (Finset.mem_insert.1 (hdown S' (Finset.mem_insert_of_mem hS') i hi)).resolve_left
      fun e => ?_
    have := Finset.card_erase_lt_of_mem hi
    rw [e] at this
    exact this.not_ge (hmax S' hS')
  obtain ⟨τ, ⟨D, hD, hDs, hDeq⟩, hdist, hdeep, hreg⟩ := ih hdown'
  let T : Set (Fin 3 → ℤ) :=
    {c | (∃ q ∈ Q, gridCell c S ⊆ gridCell q Finset.univ) ∧ ¬ gridCell c S ⊆ regularSet (e ∘ τ)}
  have hn : (2 * (𝒮.card : ℝ)) ≤ 16 := by
    have : 𝒮.card ≤ 8 := (Finset.card_le_univ 𝒮).trans_eq rfl
    exact_mod_cast Nat.mul_le_mul_left 2 this
  have hnear : ∀ c ∈ T, ∃ m : E3, closedBall m 30 ⊆ e.source ∧
      (∃ p : N, MapsTo e (closedBall m 30) (chartAt E3 p).source) ∧
      ∀ y ∈ gridBox c S, y ∈ closedBall m 30 ∧ τ y ∈ closedBall m 30 := by
    rintro c ⟨⟨q, hq, hsub⟩, -⟩
    obtain ⟨m, hm, hmb⟩ := exists_mem_gridCell_inter_gridBox c S
    obtain ⟨h1, h2⟩ := hroom q hq m (hsub hm)
    refine ⟨m, h1, h2, fun y hy => ?_⟩
    have h3 := dist_le_of_mem_gridBox hy hmb
    refine ⟨mem_closedBall.2 (h3.trans (by norm_num)), mem_closedBall.2 ?_⟩
    linarith [dist_triangle (τ y) y m, hdist y]
  obtain ⟨σ, ⟨D', hD', hD'T, hD'eq⟩, hmove, hcells, hkeep⟩ := exists_regular_stage e τ (S := S)
    (H _ (by simpa using S.card_le_univ)) (T := T)
    ((finite_setOf_gridCell_subset hQ S).subset fun c hc => hc.1)
    (fun c ⟨⟨q, hq, hsub⟩, _⟩ y hy => by
      obtain ⟨i, hi, c', hyc', hface⟩ := exists_face_of_notMem_gridBox hy.1 hy.2
      have hiS : S.erase i ∈ 𝒮 :=
        (Finset.mem_insert.1 (hdown S (Finset.mem_insert_self _ _) i hi)).resolve_left fun e =>
          Finset.notMem_erase i S (e.symm ▸ hi)
      exact hreg _ hiS c' ⟨q, hq, hface.trans hsub⟩ hyc')
    (fun c hc y hy => by
      obtain ⟨m, hm, -, hy'⟩ := hnear c hc
      exact hm (hy' y hy).2)
    fun c hc => by
      obtain ⟨m, -, ⟨p, hp⟩, hy'⟩ := hnear c hc
      exact ⟨p, fun y hy => hp (hy' y hy).2⟩
  refine ⟨σ.trans τ, ⟨D ∪ D', hD.union hD', union_subset hDs fun y hy => ?_, fun y hy => ?_⟩,
    fun y => ?_, fun y hy => ?_, fun S' hS' c hc => ?_⟩
  · obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.1 (hD'T hy)
    obtain ⟨m, hm, -, hy'⟩ := hnear c hc
    exact hm (hy' y hyc).1
  · rw [mem_compl_iff, mem_union, not_or] at hy
    exact (congrArg τ (hD'eq hy.2)).trans (hDeq hy.1)
  · rw [Finset.card_insert_of_notMem hS]
    push_cast
    show dist (τ (σ y)) y ≤ _
    rcases hmove y with h | ⟨c, -, hy, hy'⟩
    · rw [h]; linarith [hdist y]
    · linarith [dist_triangle (τ (σ y)) (σ y) y, hdist (σ y), dist_le_of_mem_gridBox hy' hy]
  · rw [Finset.card_insert_of_notMem hS] at hy
    push_cast at hy
    have hτy : τ y = y := hdeep y ((closedBall_subset_closedBall (by linarith)).trans hy)
    refine (congrArg τ ((hmove y).resolve_right ?_)).trans hτy
    rintro ⟨c, ⟨-, hc⟩, hyc, -⟩
    obtain ⟨z, hz, hzr⟩ := not_subset.1 hc
    obtain ⟨m, hm, hmb⟩ := exists_mem_gridCell_inter_gridBox c S
    have hzy : dist z y ≤ 4 := by
      linarith [dist_triangle z m y, dist_le_of_mem_gridCell hz hm, dist_le_of_mem_gridBox hmb hyc]
    -- near such a point the map is still the one that was regular there
    have hball : closedBall z (5 * (𝒮.card : ℝ) + 1) ⊆ regularSet e :=
      (closedBall_subset_closedBall' (by linarith)).trans hy
    refine hzr (IsLocalDiffeomorphAt.congr_of_eventuallyEq
      (hball (mem_closedBall_self (by positivity))) ?_)
    filter_upwards [closedBall_mem_nhds z one_pos] with w hw
    refine congrArg e (hdeep w ((closedBall_subset_closedBall' ?_).trans hball))
    linarith [mem_closedBall.1 hw]
  · rcases Finset.mem_insert.1 hS' with rfl | hS'
    · by_cases hcT : gridCell c S' ⊆ regularSet (e ∘ τ)
      · exact fun y hy => hkeep y (hcT hy) fun c' hc' hy' =>
          disjoint_left.1 (disjoint_gridBox_gridCell le_rfl
            (fun h => hc'.2 ((show c = c' from congrArg Prod.fst h) ▸ hcT))) hy' hy
      · exact hcells c ⟨hc, hcT⟩
    · exact fun y hy => hkeep y (hreg S' hS' c hc hy) fun c' _ hy' =>
        disjoint_left.1 (disjoint_gridBox_gridCell (hmax S' hS')
          (fun e => hS (Eq.mp (congrArg (· ∈ 𝒮) (congrArg Prod.snd e)) hS'))) hy' hy

/-- Where handles can be straightened, an open partial homeomorphism from space to a smooth
three-manifold becomes regular on a compact subset of its source after composition with a
homeomorphism with compact support in the source which moves no point further than `η` and fixes
the points of `F`, around which there is room `r` in the regular set. -/
theorem exists_regular_near_rel (H : ∀ k ≤ 3, HandleStraightens k)
    (e : OpenPartialHomeomorph E3 N) {C : Set E3} (hC : IsCompact C) (hCs : C ⊆ e.source)
    {η : ℝ} (hη : 0 < η) {F : Set E3} {r : ℝ} (hr : 0 < r)
    (hF : ∀ y ∈ F, closedBall y r ⊆ regularSet e) :
    ∃ τ : E3 ≃ₜ E3, (∃ D : Set E3, IsCompact D ∧ D ⊆ e.source ∧ EqOn τ id Dᶜ) ∧
      (∀ y, dist (τ y) y ≤ η) ∧ (∀ y ∈ F, τ y = y ∧ y ∈ regularSet (e ∘ τ)) ∧
      C ⊆ regularSet (e ∘ τ) := by
  obtain ⟨ρ, hρ, hρC⟩ := lebesgue_number_lemma_of_metric hC
    (c := fun p : N => e.source ∩ e ⁻¹' (chartAt E3 p).source)
    (fun p => e.continuousOn.isOpen_inter_preimage e.open_source (chartAt E3 p).open_source)
    fun x hx => mem_iUnion.2 ⟨e x, hCs hx, mem_chart_source E3 (e x)⟩
  obtain ⟨δ, hδ, hδρ, hδη, hδr⟩ : ∃ δ > 0, 32 * δ < ρ ∧ 16 * δ ≤ η ∧ 80 * δ ≤ r :=
    ⟨min (min (ρ / 64) (η / 16)) (r / 80), by positivity,
      by linarith [min_le_left (min (ρ / 64) (η / 16)) (r / 80), min_le_left (ρ / 64) (η / 16)],
      by linarith [min_le_left (min (ρ / 64) (η / 16)) (r / 80), min_le_right (ρ / 64) (η / 16)],
      by linarith [min_le_right (min (ρ / 64) (η / 16)) (r / 80)]⟩
  let s := Homeomorph.smulOfNeZero (α := E3) δ hδ.ne'
  let L := (ContinuousLinearEquiv.smulLeft (M₁ := E3) (R₁ := ℝ) (Units.mk0 δ hδ.ne')).toDiffeomorph
  let Q : Set (Fin 3 → ℤ) := {q | (gridCell q Finset.univ ∩ s ⁻¹' C).Nonempty}
  have hQ : Q.Finite := finite_setOf_gridCell_inter (s.isCompact_preimage.2 hC).isBounded _
  have hds : ∀ y z : E3, dist (s y) (s z) = δ * dist y z := fun y z => by
    show dist (δ • y) (δ • z) = _
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hδ]
  obtain ⟨τ, ⟨D, hD, hDs, hDeq⟩, hdist, hdeep, hreg⟩ := exists_regular_cubes H
    (s.toOpenPartialHomeomorph.trans e) hQ fun q ⟨w, hw, hwC⟩ y hy => by
      obtain ⟨p, hp⟩ := hρC (s w) hwC
      have key : ∀ z ∈ closedBall y (30 : ℝ), s z ∈ e.source ∩ e ⁻¹' (chartAt E3 p).source :=
        fun z hz => hp (mem_ball.2 (by
          rw [hds]
          nlinarith [dist_triangle z y w, mem_closedBall.1 hz, dist_le_of_mem_gridCell hy hw]))
      exact ⟨fun z hz => by simpa using (key z hz).1, p, fun z hz => (key z hz).2⟩
  have hLs : ∀ w, s w ∈ regularSet e → w ∈ regularSet (s.toOpenPartialHomeomorph.trans e) :=
    fun w hw => ((L.isLocalDiffeomorph w).comp (K := 𝓡 3) (P := N) hw).congr_of_eventuallyEq
      (Eventually.of_forall fun z => rfl)
  -- points with room in the regular set are fixed
  have hfix : ∀ y, closedBall y (r / 2) ⊆ regularSet e → s (τ (s.symm y)) = y := fun y hy => by
    rw [hdeep (s.symm y) fun w hw => hLs w (hy ?_), s.apply_symm_apply]
    rw [mem_closedBall, ← s.apply_symm_apply y, hds]
    nlinarith [mem_closedBall.1 hw]
  refine ⟨(s.symm.trans τ).trans s, ⟨s '' D, hD.image s.continuous, ?_, fun y hy => ?_⟩,
    fun y => ?_, fun y hy => ⟨hfix y ((closedBall_subset_closedBall (by linarith)).trans (hF y hy)),
      ?_⟩, fun y hy => ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    simpa using hDs hy
  · have : τ (s.symm y) = s.symm y := hDeq fun h => hy ⟨_, h, s.apply_symm_apply y⟩
    simp [this]
  · show dist (s (τ (s.symm y))) y ≤ η
    nth_rw 2 [← s.apply_symm_apply y]
    rw [hds]
    nlinarith [hdist (s.symm y)]
  · refine IsLocalDiffeomorphAt.congr_of_eventuallyEq
      (hF y hy (mem_closedBall_self (by positivity))) ?_
    filter_upwards [closedBall_mem_nhds y (half_pos hr)] with w hw
    exact congrArg e (hfix w ((closedBall_subset_closedBall'
      (by linarith [mem_closedBall.1 hw])).trans (hF y hy)))
  · obtain ⟨w, rfl⟩ := s.surjective y
    refine (L.isLocalDiffeomorph w).of_comp_right (J := 𝓡 3)
      ((hreg (fun i => ⌊w i⌋) ⟨w, mem_gridCell_floor w, hy⟩
        (mem_gridCell_floor w)).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_))
    show e (s (τ (s.symm (s z)))) = e (s (τ z))
    rw [Homeomorph.symm_apply_apply]

/-- Where handles can be straightened, an open partial homeomorphism from space to a smooth
three-manifold becomes regular on a compact subset of its source after composition with a
homeomorphism with compact support in the source which moves no point further than `η`. -/
theorem exists_regular_near (H : ∀ k ≤ 3, HandleStraightens k)
    (e : OpenPartialHomeomorph E3 N) {C : Set E3} (hC : IsCompact C) (hCs : C ⊆ e.source)
    {η : ℝ} (hη : 0 < η) :
    ∃ τ : E3 ≃ₜ E3, (∃ D : Set E3, IsCompact D ∧ D ⊆ e.source ∧ EqOn τ id Dᶜ) ∧
      (∀ y, dist (τ y) y ≤ η) ∧ C ⊆ regularSet (e ∘ τ) := by
  obtain ⟨τ, hτ, hd, -, hreg⟩ := exists_regular_near_rel H e hC hCs hη (F := ∅) one_pos
    fun y hy => absurd hy (notMem_empty y)
  exact ⟨τ, hτ, hd, hreg⟩

end Canon.Smoothing

end
