/-
Traces before and after a move of blocks.
-/
import Canon.Lemmas.SkeinStructure.Guts.Arcs.Split
import Canon.Lemmas.SkeinStructure.Guts.Arcs.Traces

/-!
# Traces and moves

When blocks correspond through a model of a disc cut along a chord, their marked lines agree, the
traces of a set of whole lines correspond under the model, and the crossings of the finer blocks
are those of the coarser ones and those on the pair of the chord, which come in twos.

## Main results

* `SkeinStructure.Guts.Blocks.Refines.ncard_crossings`: the crossings before and after.
* `SkeinStructure.Guts.Blocks.Refines.exists_piece`: an arc brought back to a finer block.
-/

open Set Topology Metric
open scoped unitInterval Real

noncomputable section

namespace SkeinStructure.Guts

namespace Blocks

variable {X : Type*} [TopologicalSpace X] {P W : Set X} {b k : ℕ} {K : Set X}
  {side : Bool → Fin (b + 1)} {f l : Bool → ℝ} {C : Blocks P W b k}
  {F : Blocks P W (b + 1) (k + 1)} {e : Fin (k + 1)} {M : ChordModel side f l}

/-- The map of one finer disc is injective. -/
theorem _root_.SkeinStructure.Guts.ChordModel.map_injective (M : ChordModel side f l)
    (x : Fin (b + 1)) : Function.Injective (M.map x) := fun z z' h => by
  rcases M.eq_of_map_eq x x z z' rfl h with ⟨-, h'⟩ | ⟨o, t, h1, -, h2, -⟩
  · exact h'
  · cases o
    · exact absurd (h1.symm.trans h2) M.ne
    · exact absurd (h2.symm.trans h1) M.ne

/-- The marked lines are the same. -/
theorem Refines.markedLines_eq (h : Refines C F e M) : C.markedLines = F.markedLines := by
  ext y
  simp only [markedLines, mem_iUnion, mem_image, Prod.exists, mem_prod, mem_univ, and_true]
  constructor
  · rintro ⟨r', w, s, hw, rfl⟩
    obtain ⟨x, z, rfl, rfl⟩ := M.surjective r' w
    exact ⟨x, z, turnHeight (M.turn x) s, (h.marked_iff x z).2 hw,
      by rw [← h.block_eq, turnHeight_turnHeight]⟩
  · rintro ⟨x, z, s, hz, rfl⟩
    exact ⟨M.index x, M.map x z, turnHeight (M.turn x) s, (h.marked_iff x z).1 hz, h.block_eq x z s⟩

/-- The traces correspond when the set holds whole lines of the coarser blocks. -/
theorem Refines.mem_fine_iff (h : Refines C F e M)
    (hC : ∀ r z s, C.block r (z, s) ∈ K ↔ z ∈ C.track K r) (x : Fin (b + 1))
    (z : closedBall (0 : ℂ) 1) (s : I) :
    F.block x (z, s) ∈ K ↔ M.map x z ∈ C.track K (M.index x) := by
  rw [← h.block_eq, hC]

/-- The traces correspond when the set holds whole lines of the finer blocks. -/
theorem Refines.mem_coarse_iff (h : Refines C F e M)
    (hF : ∀ x z s, F.block x (z, s) ∈ K ↔ z ∈ F.track K x) (x : Fin (b + 1))
    (z : closedBall (0 : ℂ) 1) (s : I) :
    C.block (M.index x) (M.map x z, s) ∈ K ↔ z ∈ F.track K x := by
  rw [← turnHeight_turnHeight (M.turn x) s, h.block_eq, hF]

/-- A set of whole lines of the finer blocks is one of the coarser. -/
theorem Refines.saturated_coarse (h : Refines C F e M)
    (hF : ∀ x z s, F.block x (z, s) ∈ K ↔ z ∈ F.track K x) (r : Fin b)
    (w : closedBall (0 : ℂ) 1) (s : I) : C.block r (w, s) ∈ K ↔ w ∈ C.track K r := by
  obtain ⟨x, z, rfl, rfl⟩ := M.surjective r w
  exact (h.mem_coarse_iff hF x z s).trans (h.mem_coarse_iff hF x z 0).symm

/-- The crossings off the chord are unchanged. -/
theorem Refines.crossing_iff (h : Refines C F e M)
    (hC : ∀ r z s, C.block r (z, s) ∈ K ↔ z ∈ C.track K r) (i : Fin k) (o : Bool) (t : I) :
    ((e.succAbove i, o), t) ∈ F.crossings K ↔ ((i, o), t) ∈ C.crossings K := by
  show F.block _ (_, 0) ∈ K ↔ C.block _ (_, 0) ∈ K
  rw [h.mem_fine_iff hC, hC, h.owner_succAbove, h.arc_succAbove]

/-- The crossings of the finer blocks. -/
theorem Refines.ncard_crossings (h : Refines C F e M)
    (hC : ∀ r z s, C.block r (z, s) ∈ K ↔ z ∈ C.track K r) (hfin : (F.crossings K).Finite) :
    (F.crossings K).ncard =
      (C.crossings K).ncard + {p ∈ F.crossings K | p.1.1 = e}.ncard := by
  let g : (Fin k × Bool) × I → (Fin (k + 1) × Bool) × I := fun p =>
    ((e.succAbove p.1.1, p.1.2), p.2)
  have hg : Function.Injective g := by
    rintro ⟨⟨i, o⟩, t⟩ ⟨⟨i', o'⟩, t'⟩ hp
    simp only [g, Prod.mk.injEq] at hp
    obtain ⟨⟨h1, rfl⟩, rfl⟩ := hp
    rw [Fin.succAbove_right_injective h1]
  have himg : g '' C.crossings K = {p ∈ F.crossings K | p.1.1 ≠ e} := by
    ext ⟨⟨i, o⟩, t⟩
    constructor
    · rintro ⟨⟨⟨i', o'⟩, t'⟩, hp, heq⟩
      simp only [g, Prod.mk.injEq] at heq
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq
      exact ⟨(h.crossing_iff hC i' o' t').2 hp, Fin.succAbove_ne e i'⟩
    · rintro ⟨hp, hne⟩
      obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hne
      exact ⟨((i', o), t), (h.crossing_iff hC i' o t).1 hp, rfl⟩
  rw [← ncard_image_of_injective _ hg, himg,
    ← ncard_union_eq (disjoint_left.2 fun p hp hp' => hp.2 hp'.2)
      (hfin.subset fun p hp => hp.1) (hfin.subset fun p hp => hp.1)]
  congr 1
  ext p
  simp only [mem_union, mem_ofPred_eq]
  tauto

/-- The crossings on one pair come in twos. -/
theorem ncard_crossings_pair (B : Blocks P W b k)
    (hB : ∀ r z s, B.block r (z, s) ∈ K ↔ z ∈ B.track K r) (i : Fin k)
    (hfin : (B.crossings K).Finite) (o : Bool) :
    {p ∈ B.crossings K | p.1.1 = i}.ncard =
      2 * {t : I | ((i, o), t) ∈ B.crossings K}.ncard := by
  have hswap : ∀ t, ((i, !o), t) ∈ B.crossings K ↔ ((i, o), t) ∈ B.crossings K := fun t => by
    show B.block _ (_, 0) ∈ K ↔ B.block _ (_, 0) ∈ K
    conv_rhs => rw [B.block_arc (i, o) t 0]
    exact (hB _ _ _).symm
  let T := {t : I | ((i, o), t) ∈ B.crossings K}
  have hsplit : {p ∈ B.crossings K | p.1.1 = i} =
      (fun t => ((i, o), t)) '' T ∪ (fun t => ((i, !o), t)) '' T := by
    ext ⟨⟨i', o'⟩, t⟩
    constructor
    · rintro ⟨hp, rfl⟩
      rcases eq_or_ne o' o with rfl | hne
      · exact Or.inl ⟨t, hp, rfl⟩
      · obtain rfl : o' = !o := by cases o <;> cases o' <;> simp at hne ⊢
        exact Or.inr ⟨t, (hswap t).1 hp, rfl⟩
    · rintro (⟨u, hu, heq⟩ | ⟨u, hu, heq⟩) <;> simp only [Prod.mk.injEq] at heq <;>
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq
      exacts [⟨hu, rfl⟩, ⟨(hswap _).2 hu, rfl⟩]
  have hT : T.Finite := hfin.preimage fun _ _ _ _ h => congrArg Prod.snd h
  rw [hsplit, ncard_union_eq ?_ (hT.image _) (hT.image _),
    ncard_image_of_injective _ fun _ _ h => congrArg Prod.snd h,
    ncard_image_of_injective _ fun _ _ h => congrArg Prod.snd h, two_mul]
  refine disjoint_left.2 fun p => ?_
  rintro ⟨u, -, rfl⟩ ⟨v, -, hv⟩
  simp at hv

/-- An arc in the image of one finer disc, which runs off the chord but for its ends, comes back
to a proper arc. -/
theorem _root_.SkeinStructure.Guts.ChordModel.exists_piece (M : ChordModel side f l)
    (x : Fin (b + 1)) (β : C(I, closedBall (0 : ℂ) 1)) (hβ : IsEmbedding β)
    (hsub : range β ⊆ range (M.map x))
    (hend : ∀ t, t = 0 ∨ t = 1 → ‖(β t : ℂ)‖ = 1 ∨
      ∃ o u, side o = x ∧ M.map x (rimArc (f o) (l o) u) = β t)
    (hin : ∀ t : I, t ≠ 0 → t ≠ 1 → ‖(β t : ℂ)‖ ≠ 1 ∧
      ∀ o u, side o = x → M.map x (rimArc (f o) (l o) u) ≠ β t) :
    ∃ α : C(I, closedBall (0 : ℂ) 1), IsProperArc α ∧ ∀ t, M.map x (α t) = β t := by
  have hm : IsEmbedding (M.map x) :=
    ((M.map x).continuous.isClosedEmbedding (M.map_injective x)).isEmbedding
  choose α hα using fun t => hsub (mem_range_self t)
  have hαc : Continuous α := hm.isInducing.continuous_iff.2 (by
    simpa only [Function.comp_def, hα] using β.continuous)
  refine ⟨⟨α, hαc⟩, ⟨IsEmbedding.of_comp hαc (M.map x).continuous (by
    simpa only [Function.comp_def, ContinuousMap.coe_mk, hα] using hβ), fun t => ?_⟩, hα⟩
  constructor
  · intro hn
    by_contra hne
    rw [not_or] at hne
    obtain ⟨h1, h2⟩ := hin t hne.1 hne.2
    refine h1 (hα t ▸ (M.norm_map x (α t)).2 ⟨hn, fun o u ho hu => ?_⟩)
    exact absurd (congrArg (M.map x) hu |>.trans (hα t)) (h2 o u ho.symm)
  · intro ht
    rcases hend t ht with hn | ⟨o, u, -, hu⟩
    · exact ((M.norm_map x (α t)).1 (by rw [hα]; exact hn)).1
    · have : rimArc (f o) (l o) u = α t := M.map_injective x (hu.trans (hα t).symm)
      simp only [ContinuousMap.coe_mk, ← this]
      exact norm_anglePoint _

/-- The end of a piece is a free mark or inside an arc. -/
theorem Refines.fine_end (h : Refines C F e M) {x : Fin (b + 1)} {z : closedBall (0 : ℂ) 1}
    (hw : C.IsFreeMark (M.index x) (M.map x z) ∨ C.IsArcInner (M.index x) (M.map x z) ∨
      ∃ o u, side o = x ∧ rimArc (f o) (l o) u = z)
    (hch : ∀ o u, side o = x → rimArc (f o) (l o) u = z → u ≠ 0 ∧ u ≠ 1) :
    F.IsFreeMark x z ∨ F.IsArcInner x z := by
  by_cases hc : ∃ o u, side o = x ∧ rimArc (f o) (l o) u = z
  · obtain ⟨o, u, ho, hu⟩ := hc
    exact Or.inr ⟨(e, o), u, (h.owner_chord o).trans ho, (hch o u ho hu).1, (hch o u ho hu).2,
      (h.arc_chord o u).trans hu⟩
  rcases hw with ⟨hm, hoff⟩ | ⟨⟨i, o⟩, u, hi, h0, h1, hu⟩ | hw
  · exact Or.inl ⟨(h.marked_iff x z).2 hm,
      h.notMem_arc_fine hoff fun o ho ⟨u, hu⟩ => hc ⟨o, u, ho, hu⟩⟩
  · obtain ⟨ho, ha⟩ := h.arc_eq hi hu
    exact Or.inr ⟨(e.succAbove i, o), u, ho, h0, h1, ha⟩
  · exact absurd hw hc

end Blocks

end SkeinStructure.Guts

end
