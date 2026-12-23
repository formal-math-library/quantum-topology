/-
The rational homology of a linear quotient chart.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Transfer.Local
import Canon.Lemmas.Duality.OpenInduction

/-!
# The transfer in a linear quotient chart

Let a finite group act on an open subset `Y` of a real normed space by restrictions of linear maps
and let `q : Y → X` be an open map whose fibres are the orbits, for instance a chart `Y → Y/G ⊆ X`
of an orbifold.  For every open set `V` of the range of `q` the rational homology of `V` is the
invariant part of that of its preimage: every cycle of `V` lifts, and the sums of translates
detect boundaries, in every degree.

## Main result

* `liftsCycles_and_detectsBoundaries`.
-/

open AlgebraicTopology Set

universe u

noncomputable section

namespace StableMappingClass.Moduli

variable {G : Type*} [Group G] [Fintype G] {Y X : Type u} {E : Type*} [TopologicalSpace Y]
  [TopologicalSpace X] [MulAction G Y] [ContinuousConstSMul G Y] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {ι : Y → E} {L : G → E →L[ℝ] E}

variable (G) in
/-- Cycles lift and sums of translates detect boundaries on `V`, in every degree. -/
abbrev IsTransferable (q : C(Y, X)) (V : Set X) : Prop :=
  ∀ k, LiftsCycles q V k ∧ DetectsBoundaries G q V k

/-- The transfer holds on the empty set. -/
theorem isTransferable_empty (q : C(Y, X)) : IsTransferable G q ∅ := by
  intro k
  refine ⟨fun z hz _ => ⟨1, one_ne_zero, 0, Submodule.zero_mem _, map_zero _, 0,
    Submodule.zero_mem _, ?_⟩, fun z' hz' _ c _ _ => ⟨1, one_ne_zero, 0, Submodule.zero_mem _, ?_⟩⟩
  · rw [eq_zero_of_mem_singularChainsIn_of_disjoint (disjoint_bot_left (a := (univ : Set X))) hz
      (singularChainsIn_mono (subset_univ _) _ hz)]
    simp
  · rw [preimage_empty] at hz'
    rw [eq_zero_of_mem_singularChainsIn_of_disjoint (disjoint_bot_left (a := (univ : Set Y))) hz'
      (singularChainsIn_mono (subset_univ _) _ hz')]
    simp

/-- The Mayer–Vietoris step for the transfer, in all degrees at once. -/
theorem isTransferable_union {q : C(Y, X)} (hq : ∀ (g : G) y, q (g • y) = q y) {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hrU : U ⊆ range q) (hrV : V ⊆ range q)
    (hPU : IsTransferable G q U) (hPV : IsTransferable G q V)
    (hPI : IsTransferable G q (U ∩ V)) : IsTransferable G q (U ∪ V) := by
  intro k
  refine ⟨?_, DetectsBoundaries.union hq hU hV (hPU k).2 (hPV k).2 (fun j _ => (hPI j).2)
    (hPI k).1⟩
  cases k with
  | zero => exact liftsCycles_zero q (union_subset hrU hrV)
  | succ j =>
    exact LiftsCycles.union hq hU hV (hPU (j + 1)).1 (hPV (j + 1)).1 (hPU j).2 (hPV j).2 (hPI j).1

/-- The transfer holds on a finite disjoint union of images of pieces. -/
theorem IsPieceUnion.isTransferable (hι : Topology.IsOpenEmbedding ι)
    (hL : ∀ (g : G) y, ι (g • y) = L g (ι y)) {q : C(Y, X)} (hopen : IsOpenMap q)
    (hfib : ∀ a b, q a = q b ↔ ∃ g : G, g • a = b) {W : Set X} (hW : IsPieceUnion G ι q W) :
    IsTransferable G q W := by
  have hq : ∀ (g : G) y, q (g • y) = q y := fun g y => ((hfib y _).2 ⟨g, rfl⟩).symm
  obtain ⟨F, hfin, hd, hF, rfl⟩ := hW
  induction F, hfin using Set.Finite.induction_on with
  | empty =>
    rw [sUnion_empty]
    exact isTransferable_empty q
  | @insert A F hA hfin ih =>
    obtain ⟨B, hB, rfl⟩ := hF A (mem_insert _ _)
    have hF' : ∀ C ∈ F, ∃ B, IsPiece G ι B ∧ C = q '' B := fun C hC =>
      hF C (mem_insert_of_mem _ hC)
    have hopenF : IsOpen (⋃₀ F) := isOpen_sUnion fun C hC => by
      obtain ⟨B', hB', rfl⟩ := hF' C hC
      exact hopen _ hB'.isOpen
    have hrF : ⋃₀ F ⊆ range q := sUnion_subset fun C hC => by
      obtain ⟨B', -, rfl⟩ := hF' C hC
      exact image_subset_range _ _
    have hdisj : q '' B ∩ ⋃₀ F = ∅ := by
      rw [← disjoint_iff_inter_eq_empty, disjoint_sUnion_right]
      exact fun C hC => hd (mem_insert _ _) (mem_insert_of_mem _ hC) fun h => hA (h ▸ hC)
    have hbase : IsTransferable G q (q '' B) := by
      rcases B.eq_empty_or_nonempty with rfl | hne
      · rw [image_empty]
        exact isTransferable_empty q
      intro k
      refine ⟨?_, hB.detectsBoundaries hι hfib hne k⟩
      cases k with
      | zero => exact liftsCycles_zero q (image_subset_range _ _)
      | succ j => exact hB.liftsCycles hι hL hopen hfib hne j
    rw [sUnion_insert]
    refine isTransferable_union hq (hopen _ hB.isOpen) hopenF (image_subset_range _ _) hrF hbase
      (ih (hd.subset (subset_insert _ _)) hF') ?_
    rw [hdisj]
    exact isTransferable_empty q

/-- **The transfer in a linear quotient chart.**  Let a finite group act on `Y` linearly in the
open embedding `ι` into a normed space, and let `q` be an open map whose fibres are the orbits.  In
every degree the cycles of an open subset `V` of the range of `q` lift to its preimage up to
non-zero multiples and boundaries in `V`, and the sums of translates detect boundaries. -/
theorem liftsCycles_and_detectsBoundaries (hι : Topology.IsOpenEmbedding ι)
    (hL : ∀ (g : G) y, ι (g • y) = L g (ι y)) {q : C(Y, X)} (hopen : IsOpenMap q)
    (hfib : ∀ a b, q a = q b ↔ ∃ g : G, g • a = b) {V : Set X} (hV : IsOpen V)
    (hVq : V ⊆ range q) (k : ℕ) : LiftsCycles q V k ∧ DetectsBoundaries G q V k := by
  have hq : ∀ (g : G) y, q (g • y) = q y := fun g y => ((hfib y _).2 ⟨g, rfl⟩).symm
  set 𝒲 : Set (Set X) := {W | IsPieceUnion G ι q W}
  have hopenW : ∀ W ∈ 𝒲, IsOpen W := by
    rintro _ ⟨F, -, -, hF, rfl⟩
    exact isOpen_sUnion fun A hA => by
      obtain ⟨B, hB, rfl⟩ := hF A hA
      exact hopen _ hB.isOpen
  have hrangeW : ∀ W ∈ 𝒲, W ⊆ range q := by
    rintro _ ⟨F, -, -, hF, rfl⟩
    exact sUnion_subset fun A hA => by
      obtain ⟨B, -, rfl⟩ := hF A hA
      exact image_subset_range _ _
  set P : Set X → Prop := fun W => W ⊆ range q → IsTransferable G q W
  have hcover : V = ⋃₀ {W | W ∈ 𝒲 ∧ W ⊆ V} := by
    refine subset_antisymm (fun x hx => ?_) (sUnion_subset fun W hW => hW.2)
    obtain ⟨y, rfl⟩ := hVq hx
    obtain ⟨B, hB, hyB, hBV⟩ := exists_isPiece_mem hι hL (hV.preimage q.continuous) hx
    exact ⟨q '' B, ⟨⟨{q '' B}, finite_singleton _, pairwiseDisjoint_singleton _ _,
      fun A hA => ⟨B, hB, hA⟩, (sUnion_singleton _).symm⟩, image_subset_iff.2 hBV⟩,
      mem_image_of_mem q hyB⟩
  have hPV : P V := by
    rw [hcover]
    refine Set.induction_sUnion_of_inter_mem (P := P) (B := 𝒲) hopenW
      (fun W hW W' hW' => hW.inter hι.injective hL hfib hW') (fun _ => isTransferable_empty q)
      (fun W hW _ => hW.isTransferable hι hL hopen hfib)
      (fun U U' hU hU' hPU hPU' hPI hr => ?_) (fun S hne hdir hSo hPS hr m => ?_) fun W hW => hW.1
    · exact isTransferable_union hq hU hU' (subset_union_left.trans hr)
        (subset_union_right.trans hr) (hPU (subset_union_left.trans hr))
        (hPU' (subset_union_right.trans hr))
        (hPI (inter_subset_left.trans (subset_union_left.trans hr)))
    · exact ⟨LiftsCycles.sUnion hne hdir hSo fun W hW =>
          (hPS W hW ((subset_sUnion_of_mem hW).trans hr) m).1,
        DetectsBoundaries.sUnion hne hdir hSo fun W hW =>
          (hPS W hW ((subset_sUnion_of_mem hW).trans hr) m).2⟩
  exact hPV hVq k

end StableMappingClass.Moduli
