import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.CableTracks
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.ConjChart
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.SlotKernel
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.StraightBox

/-!
# A move glued into a side

The move with given data on the straight tangle, glued into a side, is a move with the same data
on the glued tangle up to heavier moves: in a straight box with cabled obstacles it inserts a
conjugate of the word times heavier trees. So through a slab map a move with given data composes
with one string link.

## Main results

* `Canon.SlabTangle.exists_glued_move`
* `Canon.SlabMap.Realises.exists_composite`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Function

namespace Canon.SlabTangle

open PlaneMotion (Homotopic rect slots slotPoint layerTracks point IsParallel parallelTracks)
open BraidGroup (IsCableLayout IsCabling heavySlots)

variable {n h N : ℕ}

/-- Tracks at rest at the obstacles keep a distance from them. -/
private theorem exists_track_distance {m : ℕ} {obst : Finset (Fin m)} {a : ℂ → ℝ → ℂ}
    (ha : PlaneMotion.IsTracks (rect m) (slots m) a)
    (hconst : ∀ p ∈ obst, ∀ z, a (slotPoint p) z = slotPoint p) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ p ∉ obst, ∀ q ∈ obst, ∀ z,
      r ≤ ‖a (slotPoint p) z - slotPoint q‖ := by
  refine eventually_all.2 fun p => ?_
  by_cases hp : p ∈ obst
  · exact Eventually.of_forall fun r h => absurd hp h
  suffices h : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ q, q ∈ obst → ∀ z,
      r ≤ ‖a (slotPoint p) z - slotPoint q‖ from h.mono fun r hr _ => hr
  refine eventually_all.2 fun q => ?_
  by_cases hq : q ∈ obst
  swap
  · exact Eventually.of_forall fun r h => absurd h hq
  have hc : Continuous fun z => ‖a (slotPoint p) z - slotPoint q‖ :=
    ((ha.contDiff _ ⟨p, rfl⟩).continuous.sub continuous_const).norm
  obtain ⟨z₀, -, hmin⟩ :=
    (isCompact_Icc (a := (-1 : ℝ)) (b := 2)).exists_isMinOn (nonempty_Icc.2 (by norm_num))
      hc.continuousOn
  have hpos : 0 < ‖a (slotPoint p) z₀ - slotPoint q‖ := norm_pos_iff.2 fun e => by
    have e' := ha.injective _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ z₀ (by rw [sub_eq_zero.1 e, hconst q hq])
    exact hp (by rwa [Fin.ext (PlaneMotion.slotPoint_injective e')])
  filter_upwards [nhdsWithin_le_nhds (eventually_le_nhds hpos)] with r hr _ z
  refine hr.trans ?_
  by_cases hz : z ∈ Icc (-1 : ℝ) 2
  · exact hmin hz
  · have hout : z ∉ Ioo (0 : ℝ) 1 := fun hm => hz
      ⟨by linarith [hm.1], by linarith [hm.2]⟩
    rw [ha.ends _ ⟨p, rfl⟩ z hout, ← ha.ends _ ⟨p, rfl⟩ (-1) (by norm_num)]
    exact hmin (show (-1 : ℝ) ∈ Icc (-1 : ℝ) 2 by norm_num)

/-- The move with given data on the straight tangle, glued into a side, is a move with the data on
the glued tangle up to heavier moves. -/
theorem exists_glued_move
    (s : SlabSide n h) {d : MoveData n h N} {γw γw' : SlabTangle n h}
    (hd : IsDataMove d γw γw') :
    ∃ δ₁ : SlabTangle n h, ∀ G γ, s.IsGlue G →
      (∀ σ : SlabTangle n h, σ.IsStraight → (G σ).IsIsotopic γ) →
      ∃ γ₀ δ₀, γ₀.IsIsotopic γ ∧ IsDataMove d γ₀ δ₀ ∧
        IsCongruent (d.weight + 1) δ₀ (G δ₁) := by
  classical
  obtain ⟨σ, hσ⟩ := exists_isStraight n h
  obtain ⟨e, he, hbox, hline, hord⟩ := exists_straight_chart hd hσ
  have ht := d.isTreeWord
  have htp := toPerm_treeWord ht
  have hne := d.obstacles_ne_univ
  obtain ⟨a, hta, hconst, hint⟩ := PlaneMotion.exists_tracks_fixing ht hne
  obtain ⟨X, hX, hXa⟩ := exists_isInsertion_of_homotopic htp hta hint hconst
  obtain ⟨η, hη, hη1, -, hpar⟩ :=
    PlaneMotion.exists_isCabling_homotopic (obst := d.obstacles) hta
  obtain ⟨r, hfar, hr, hrη⟩ := ((exists_track_distance hta.right hconst).and
    (Ioc_mem_nhdsGT (lt_min hη one_half_pos))).exists
  have hcs : CrossesStraight e d.obstacles σ := by
    have hm : ∀ x ∈ slotMargin (N + 2), x ∈ slotMargin (N + 3) := fun x hx =>
      ⟨⟨hx.1.1, by have := hx.1.2; push_cast at this ⊢; linarith⟩, hx.2⟩
    exact ⟨fun x hx => (hbox x (hm x hx)).1, fun x hx => (hbox x (hm x hx)).2.1,
      fun x hx => (hbox x (hm x hx)).2.2⟩
  obtain ⟨δ₁, hδ₁⟩ := (hcs.crosses he).exists_inserted hX htp
  refine ⟨δ₁, fun G γ hG hGγ => ?_⟩
  obtain ⟨Γ, δ, M, π, pos, o, F, e', c₀, c₁, hΓ, hδ, hL, hpos, ho, homono, hF, hFm, hFmap,
      hFslot, hins, hc₀, hc, hc₁, hslots, htime⟩ :=
    exists_straightBox he hbox htp hX hXa (fun q hq z => interior_subset (hint q hq z))
      hconst hr (hrη.trans (min_le_right _ _)) hfar hδ₁ hG
  set O := d.obstacles.image pos
  -- the braid of the cables
  have hw := BraidGroup.ofWord_treeWord_mem_slotSubgroup ht hne
  obtain ⟨g, κ, v, hcg, hg, hκ, hv⟩ := BraidGroup.exists_isCabling_eq hw hL
  set B := v * BraidGroup.inclusion hL.le (BraidGroup.ofWord d.word) * v⁻¹
  have hBp : BraidGroup.toPerm B = 1 := by
    simp only [B, map_mul, map_inv, BraidGroup.toPerm_inclusion _ _ htp, mul_one, mul_inv_cancel]
  have hgp : BraidGroup.toPerm (BraidGroup.ofWord g) = 1 := by
    rw [hg, map_mul, BraidGroup.toPerm_of_mem_slotSubgroup hκ, hBp, one_mul]
  -- the moved tracks draw it
  have hη' : r ≤ η := hrη.trans (min_le_left _ _)
  have hsub : Icc (0 : ℝ) (((N + 2 : ℕ) : ℝ) + 1 + η) ⊆ Icc 0 ((N : ℝ) + 4) :=
    Icc_subset_Icc le_rfl (by push_cast; linarith)
  have hP : IsParallel π η o F := ⟨fun m => ⟨(ho m).1, (ho m).2.trans_le hη'⟩,
    fun m m' hlt e => homono m m' e hlt, hF, hFm.strictMonoOn _, hFmap.mono_left hsub, hFslot⟩
  have hint' : ∀ q ∈ slots M, ∀ z, parallelTracks π o F a q z ∈ interior (rect M) := by
    rintro _ ⟨m, rfl⟩ z
    rw [parallelTracks, PlaneMotion.movedTracks_slot]
    have hm := hint _ ⟨π m, rfl⟩ z
    rw [show rect (N + 2) = Icc (0 : ℝ) ((N + 2 : ℕ) + 1) ×ℂ Icc (-1 : ℝ) 1 from rfl,
      Complex.interior_reProdIm, interior_Icc, interior_Icc] at hm
    rw [show rect M = Icc (0 : ℝ) (M + 1) ×ℂ Icc (-1 : ℝ) 1 from rfl, Complex.interior_reProdIm,
      interior_Icc, interior_Icc]
    obtain ⟨⟨h0, h0'⟩, h1⟩ := hm
    push_cast at h0'
    refine ⟨⟨lt_of_le_of_lt (hFmap ⟨le_rfl, by positivity⟩).1 (hFm ?_),
      lt_of_lt_of_le (hFm ?_) (hFmap ⟨by positivity, le_rfl⟩).2⟩, h1⟩
    · linarith [(ho m).1]
    · linarith [(ho m).2]
  obtain ⟨X', hX', hX'a⟩ := exists_isInsertion_of_homotopic (obst := O) hgp (hpar hcg hP) hint'
    fun m hm z => by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hm
      have e1 := hFslot (pos q)
      rw [hL.apply_pos] at e1
      rw [parallelTracks, PlaneMotion.movedTracks_slot, hL.apply_pos, hconst q hq]
      exact Complex.ext e1 rfl
  have hins' : IsInserted e' O X' Γ δ := by
    refine cast ?_ hins
    congr 1
    funext m
    rw [hX'a]
    simp [parallelTracks, PlaneMotion.movedTracks_slot]
  -- the chart of the word
  obtain ⟨j, Z, X₀, hjpos, hjslot, hZ, hX₀, hchart⟩ := exists_conjChart (n := n) (h := h) ht
    hL.le hv (obst := O) (obst₀ := d.obstacles)
    (fun p => (hL.injective.mem_finset_image).symm) hne
  obtain ⟨δ₀, hδ₀, hδ₀'⟩ := hchart e' Γ hins'.crosses
  refine ⟨Γ, δ₀, .trans _ _ _ (.symm _ _ hΓ) (hGγ σ hσ), ?_, ?_⟩
  swap
  · have hker : κ ∈ insertionKernel (IsBoxMove (n := n) (h := h) (d.weight + 1)) O :=
      slotSubgroup_le_insertionKernel (fun S hS => hS) hκ
    exact .trans _ _ _ (eqvGen_of_mem_insertionKernel hker hBp hZ (hg ▸ hX') hδ₀ hins')
      (Relation.EqvGen.mono (fun _ _ hj => Or.inr hj) _ _ (.symm _ _ hδ))
  -- the times of the ends
  set q : ℝ → ℝ := fun z => c₀ + (c₁ - c₀) * (((z + 4) / 9 + 1) / 3) with hq
  have hqm : ∀ z ∈ Icc (-1 : ℝ) 2, q z ∈ Icc (-1 : ℝ) 2 := fun z hz => by
    obtain ⟨z1, z2⟩ := hz
    constructor <;> simp only [q] <;> nlinarith
  have hends : ∀ β : Bool, (if β then (2 : ℝ) else -1) ∈ Icc (-1 : ℝ) 2 := fun β => by
    cases β <;> simp <;> norm_num
  have hslot : ∀ p, ∀ z ∈ Icc (-1 : ℝ) 2,
      (e' ∘ j) (slotLine p z) = e (slotLine p (q z)) := fun p z hz => by
    rw [comp_apply, hjslot p z hz, hslots p _ ⟨by linarith [hz.1], by linarith [hz.2]⟩]
  set τ : Fin (N + 2) × Bool → ℝ := fun b => e (slotLine b.1 (q (if b.2 then 2 else -1))) 2
  have hτm : ∀ b, τ b ∈ Ioo (0 : ℝ) 1 := fun b =>
    hcs.mem_slab _ (slotBox_subset_slotMargin (slotLine_mem_slotBox _ (hqm _ (hends b.2))))
  set φ : Fin n ⊕ Fin h → ℝ → ℝ :=
    Sum.elim (fun _ t => s.lo + (s.hi - s.lo) * t) fun _ t => t with hφ
  have hlt := sub_pos.2 s.lo_lt_hi
  have hφle : ∀ k u u', φ k u ≤ φ k u' ↔ u ≤ u' := fun k u u' => by
    rcases k with i | j'
    · simp only [hφ, Sum.elim_inl, add_le_add_iff_left]
      exact mul_le_mul_iff_right₀ hlt
    · rfl
  refine ⟨X₀, e' ∘ j, fun b => φ (d.colour b.1) (τ b), hX₀, hδ₀', fun b => ?_, fun b b' => ?_⟩
  · obtain ⟨p, β⟩ := b
    have hp := hline p _ (hqm _ (hends β))
    have htm := hτm (p, β)
    rw [show BraidWord.strand ([] : BraidWord (N + 2)) p (if β then 2 else -1) =
      slotLine p (if β then 2 else -1) from rfl, hslot p _ (hends β)]
    rcases hc' : d.colour p with i | j'
    · rw [hc'] at hp
      simp only [hc']
      have hpo : p ∉ d.obstacles := by simp [MoveData.obstacles, hc']
      have hm : φ (Sum.inl i) (τ (p, β)) = s.lo + (s.hi - s.lo) * τ (p, β) := rfl
      refine ⟨?_, ?_⟩
      · rw [hm]
        exact ⟨by nlinarith [s.zero_le_lo, htm.1], by nlinarith [s.hi_le_one, htm.2]⟩
      · show Γ.toFun i _ = _
        rw [hm, htime i _ htm p hpo _ (hqm _ (hends β)) hp]
        exact hp
    · rw [hc'] at hp
      simp only [hc', hφ, Sum.elim_inr]
      exact ⟨Ioo_subset_Icc_self htm, hp⟩
  · have hq01 : q (-1) < q 2 := by
      simp only [q]
      nlinarith
    have hcase : ∀ β : Bool, q (if β then 2 else -1) = if β then q 2 else q (-1) := fun β => by
      cases β <;> rfl
    rw [hord _ _ (hqm _ (by norm_num)) (hqm _ (by norm_num)) hq01 b b']
    refine and_congr_right fun hbb => ?_
    simp only [τ, hcase, ← hbb, hφle]

end Canon.SlabTangle

namespace Canon.SlabMap

open SlabTangle

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S] {n h : ℕ}
  {o : ManifoldOrientation (surfaceCylinderModel I) (S × unitInterval)} {x : Fin n → S}

/-- Through a slab map that realises a relation by a side, a move with given data is, up to
heavier moves, that relation with one string link. -/
theorem Realises.exists_composite {F : SlabMap o x h} {s : SlabSide n h}
    {P : SurfaceStringLink I x → SurfaceStringLink I x → SurfaceStringLink I x → Prop}
    (hs : F.Realises s P) (himage : ∀ γ, ∃ L, F.IsImage γ L)
    (N : ℕ) (d : MoveData n h N) :
    ∃ c : SurfaceStringLink I x, ∀ γ γ', IsDataMove d γ γ' →
      ∃ γ₀ δ₀ δ L L', SlabTangle.IsIsotopic γ₀ γ ∧ IsDataMove d γ₀ δ₀ ∧
        IsCongruent (d.weight + 1) δ₀ δ ∧ F.IsImage γ L ∧ F.IsImage δ L' ∧ P L c L' := by
  by_cases hd : ∃ γ γ', IsDataMove d γ γ'
  · obtain ⟨γw, γw', hd⟩ := hd
    obtain ⟨δ₁, hδ₁⟩ := exists_glued_move s hd
    obtain ⟨c, hc⟩ := himage δ₁
    refine ⟨c, fun γ γ' _ => ?_⟩
    obtain ⟨G, hG, hGσ, hGP⟩ := hs γ
    obtain ⟨γ₀, δ₀, hi, hm, hcg⟩ := hδ₁ G γ hG hGσ
    obtain ⟨L, hL⟩ := himage γ
    obtain ⟨L', hL', hP⟩ := hGP δ₁ L c hL hc
    exact ⟨γ₀, δ₀, G δ₁, L, L', hi, hm, hcg, hL, hL', hP⟩
  · obtain ⟨σ, -⟩ := exists_isStraight n h
    obtain ⟨c, -⟩ := himage σ
    exact ⟨c, fun γ γ' hm => absurd ⟨γ, γ', hm⟩ hd⟩

end Canon.SlabMap
