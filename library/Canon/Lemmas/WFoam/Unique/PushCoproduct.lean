import Canon.Lemmas.WFoam.Unique.StrandsOnto
import Canon.Lemmas.WFoam.Structure.Comul
import Canon.Lemmas.WFoam.ArrowClassNeZero
import Canon.Lemmas.WFoam.SplitIdeal

/-!
# The coproduct of arrow diagrams placed on parallel strands

A linear left inverse of placing on open parallel strands carries the coproduct of arrow
diagrams on foam skeleta to the coproduct of the algebra of arrow diagrams on strands
(`WFoamB.ArrowSpace.map_split_eq_comul`). So a family of elements of the algebra whose placing
is group-like is group-like in the algebra (`WFoamB.ArrowSpace.comul_eq_sum_of_isGroupLike`).
-/

namespace WFoamB

open Diagram ArrowSpace TensorProduct

namespace StrandsPush

open ArrowWord StrandDiagram VertexPush

variable {n : ℕ}

/-- The arrow ends that survive a removal of arrows. -/
theorem arrows_restrict_map_ofEnd (cs : List ℕ) (f : ℕ → ℕ) (u : List (ℕ ⊕ ℕ)) :
    arrows (Mark.restrict cs f (u.map ofEnd)) =
      (u.filter fun x => decide (Sum.elim id id x ∉ cs)).map (Sum.map f f) := by
  have h : ∀ x : ℕ ⊕ ℕ,
      Mark.survives cs (ofEnd x) = decide (Sum.elim id id x ∉ cs) := fun x => by
    refine decide_eq_decide.2 ⟨fun h hc => h _ hc (by cases x <;> rfl), fun h c hc e => h ?_⟩
    cases x <;> cases e <;> exact hc
  unfold Mark.restrict
  rw [arrows_map, List.filter_map, arrows_map_ofEnd]
  exact congrArg (List.map _) (List.filter_congr fun x _ => h x)

/-- Removing arrows from a diagram placed on parallel strands keeps the arrows of the words. -/
theorem of_removeChords_place (K : Type*) [Field K] (o capped : Bool) (D : StrandDiagram n)
    (cs : List ℕ) :
    ArrowSpace.of K o (removeChords cs
      (StrandDiagram.place (strands capped n) (fun i : Fin n => End.tangle i) D)) =
      strandsPlace K o n capped (StrandWords.wordClass K
        (StrandWords.keep (fun a => decide (a ∉ cs))
          fun i => FreeMonoid.ofList (D.1 i))) := by
  set P := StrandDiagram.place (strands capped n) (fun i : Fin n => End.tangle i) D with hP
  have hS : IsStrands (parallel capped n) P := by
    have h := isStrands_place (sh := parallel capped n) (Function.Embedding.refl (Fin n)) D
    rwa [skeleton_parallel] at h
  have hv : P.Valid := StrandDiagram.valid_place _ _ D (valid_strands capped n)
    (bare_strands capped n) (strands_start capped (Function.Embedding.refl (Fin n)))
  have hv' := ArrowFlow.valid_removeChords hv cs
  obtain ⟨f, hf⟩ := removeChords_eq cs P
  have hw : ∀ j : Fin n, wordFrom (removeChords cs P) (End.tangle j.1) =
      Mark.restrict cs f ((D.1 j).map ofEnd) := fun j => by
    rw [hf]
    refine (wordFrom_of_strands (d := P) (Mark.restrict cs f) (Mark.restrict_nil cs f) rfl
      (End.tangle j.1)).trans (congrArg _ ?_)
    have h := wordFrom_place (sh := parallel capped n) (Function.Embedding.refl (Fin n)) D j
    rw [skeleton_parallel] at h
    refine h.trans ?_
    unfold placedWord
    have hc : collect (Function.Embedding.refl (Fin n)) j = [j] :=
      collect_apply (f := fun i : Fin n => i) Function.injective_id j
    rw [hc, List.flatMap_singleton]
  have hS' : IsStrands (parallel capped n) (removeChords cs P) := by
    rw [hf]
    exact (isStrands_mapWords (Mark.restrict cs f) P).2 hS
  have hw' : Diagram.WenFree (removeChords cs P) := fun hmem => by
    obtain ⟨j, -, hj⟩ := List.mem_flatMap.1 (hS'.marks_perm.mem_iff.1 hmem)
    rw [hw] at hj
    obtain ⟨x, hx, e⟩ := List.mem_map.1 hj
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hx).1
    cases y <;> cases e
  rw [of_eq_placeMap K o hS' hv' hw']
  congr 1
  have hval := (hS'.isValid hv').2
  have hr : strandArrows n (removeChords cs P) = ArrowWord.rename f (StrandWords.toLists
      (StrandWords.keep (fun a => decide (a ∉ cs)) fun i => FreeMonoid.ofList (D.1 i))) := by
    funext j
    exact (congrArg arrows (hw j)).trans (arrows_restrict_map_ofEnd cs f (D.1 j))
  rw [hr] at hval ⊢
  refine (StrandWords.wordClass_eq_of_rename K ?_ f hval).symm
  have hl : ∀ a, Sum.inl a ∈ ArrowWord.ends D.1 ↔ Sum.inr a ∈ ArrowWord.ends D.1 := fun a => by
    rw [D.2.mem_ends, D.2.mem_ends]
    rfl
  refine ⟨?_, fun a => ?_⟩
  · rw [StrandWords.letters_keep]
    exact D.2.nodup.filter _
  · rw [StrandWords.letters_keep, List.mem_filter, List.mem_filter]
    exact and_congr (hl a) Iff.rfl

end StrandsPush

namespace ArrowSpace

variable (K : Type*) [Field K] (o : Bool) {n : ℕ}

variable {K o}

/-- The coproduct of a placed diagram, read by a linear map that undoes placing up to
`L`. -/
theorem map_split_place {capped : Bool} {M : Type*} [AddCommGroup M] [Module K M]
    {L : ArrowAlgebra K n →ₗ[K] M} {Φ : Raw K o →ₗ[K] M}
    (hΦ : ∀ x, Φ (strandsPlace K o n capped x) = L x) (D : StrandDiagram n) :
    ∑ p ∈ Finset.range (D.degree + 1), TensorProduct.map Φ Φ
      (split K o p (StrandDiagram.place (strands capped n) (fun i : Fin n => End.tangle i) D)) =
      TensorProduct.map L L (StrandWords.comul K n (ArrowAlgebra.of K D)) := by
  rw [StrandWords.comul_of, map_sum, Finset.sum_powerset, Finset.card_range]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold split
  rw [StrandDiagram.chords_place, map_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [TensorProduct.map_tmul, TensorProduct.map_tmul, StrandsPush.of_removeChords_place,
    StrandsPush.of_removeChords_place, hΦ, hΦ]
  have hlt : ∀ x ∈ StrandWords.letters (fun i => FreeMonoid.ofList (D.1 i)),
      Sum.elim id id x < D.degree := fun x hx => (D.2.mem_ends x).1 hx
  refine congrArg₂
    (fun a b => L (StrandWords.wordClass K a) ⊗ₜ[K] L (StrandWords.wordClass K b)) ?_ ?_
  · refine StrandWords.keep_congr fun x hx => decide_eq_decide.2 ?_
    simp [hlt x hx]
  · refine StrandWords.keep_congr fun x hx => decide_eq_decide.2 ?_
    simp [hlt x hx]

/-- **A map that undoes placing up to `L` carries the coproduct to the coproduct
read by `L`.** -/
theorem map_split_eq_comul {capped : Bool} {M : Type*} [AddCommGroup M] [Module K M]
    {L : ArrowAlgebra K n →ₗ[K] M} {Φ : Raw K o →ₗ[K] M}
    (hΦ : ∀ x, Φ (strandsPlace K o n capped x) = L x) {m : ℕ} {X : ArrowAlgebra K n}
    (hX : X ∈ ArrowAlgebra.degreePart K n m) {y : Diagram Unit →₀ K}
    (hy : mk K o y = strandsPlace K o n capped X) :
    ∑ p ∈ Finset.range (m + 1), TensorProduct.map Φ Φ (y.sum fun d c => c • split K o p d) =
      TensorProduct.map L L (StrandWords.comul K n X) := by
  suffices h : ∃ y₀ : Diagram Unit →₀ K, mk K o y₀ = strandsPlace K o n capped X ∧
      ∑ p ∈ Finset.range (m + 1), TensorProduct.map Φ Φ
        (Finsupp.linearCombination K (split K o p) y₀) =
          TensorProduct.map L L (StrandWords.comul K n X) by
    obtain ⟨y₀, h₀, e⟩ := h
    rw [← e]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [sum_split_eq_of_mk_eq K o p (hy.trans h₀.symm), Finsupp.linearCombination_apply]
  clear hy y
  induction hX using Submodule.span_induction with
  | zero =>
    refine ⟨0, ?_, ?_⟩
    · rw [map_zero, map_zero]
    · simp
  | add a b _ _ ha hb =>
    obtain ⟨ya, ha1, ha2⟩ := ha
    obtain ⟨yb, hb1, hb2⟩ := hb
    refine ⟨ya + yb, by rw [map_add, map_add, ha1, hb1], ?_⟩
    simp only [map_add, Finset.sum_add_distrib, ha2, hb2]
  | smul c a _ ha =>
    obtain ⟨ya, ha1, ha2⟩ := ha
    refine ⟨c • ya, by rw [map_smul, map_smul, ha1], ?_⟩
    simp only [map_smul, ← Finset.smul_sum, ha2]
  | mem a ha =>
    obtain ⟨D, rfl, rfl⟩ := ha
    refine ⟨Finsupp.single
      (StrandDiagram.place (strands capped n) (fun i : Fin n => End.tangle i) D) 1, ?_, ?_⟩
    · exact (strandsPlace_of K o capped D).symm
    · simp only [Finsupp.linearCombination_single, one_smul]
      exact map_split_place hΦ D

/-- The part of degree zero of the algebra of arrow diagrams consists of the scalars. -/
theorem exists_eq_smul_one_of_mem_degreePart_zero {X : ArrowAlgebra K n}
    (hX : X ∈ ArrowAlgebra.degreePart K n 0) : ∃ c : K, X = c • 1 := by
  induction hX using Submodule.span_induction with
  | zero => exact ⟨0, (zero_smul _ _).symm⟩
  | add a b _ _ ha hb =>
    obtain ⟨c, rfl⟩ := ha
    obtain ⟨e, rfl⟩ := hb
    exact ⟨c + e, (add_smul _ _ _).symm⟩
  | smul c a _ ha =>
    obtain ⟨e, rfl⟩ := ha
    exact ⟨c * e, (mul_smul _ _ _).symm⟩
  | mem a ha =>
    obtain ⟨D, hD, rfl⟩ := ha
    refine ⟨1, ?_⟩
    have h1 : D = 1 := Subtype.ext (funext fun i => (StrandDiagram.degree_eq_zero_iff D).1 hD i)
    rw [one_smul, h1]
    exact map_one (ArrowAlgebra.mk K n)

/-- **A family whose placing is group-like is group-like.** -/
theorem comul_eq_sum_of_isGroupLike {s : (foamSig o).Kind} {y : ∀ m, ArrowSpace K o s m}
    (hg : IsGroupLike K o y) {X : ℕ → ArrowAlgebra K n}
    (hX : ∀ m, X m ∈ ArrowAlgebra.degreePart K n m)
    (hy : ∀ m, (y m).1 = strandsPlace K o n false (X m)) :
    X 0 = 1 ∧ ∀ m, StrandWords.comul K n (X m) =
      ∑ p ∈ Finset.range (m + 1), X p ⊗ₜ[K] X (m - p) := by
  obtain ⟨⟨d, hdv, hd0, -, hy0⟩, z, hz, -, hsplit⟩ := hg
  obtain ⟨Φ, -, hΦ⟩ := exists_leftInverse_placeMap_strands K o (n := n)
  have hmain : ∀ m, StrandWords.comul K n (X m) =
      ∑ p ∈ Finset.range (m + 1), X p ⊗ₜ[K] X (m - p) := fun m => by
    refine Eq.trans ?_ ((map_split_eq_comul (L := LinearMap.id) hΦ (hX m)
      ((hz m).trans (hy m))).symm.trans ?_)
    · rw [TensorProduct.map_id, LinearMap.id_apply]
    refine Finset.sum_congr rfl fun p hp => ?_
    have e := hsplit p (m - p)
    rw [Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hp))] at e
    rw [e, TensorProduct.map_tmul, hy, hy, hΦ, hΦ]
  refine ⟨?_, hmain⟩
  obtain ⟨c, hc⟩ := exists_eq_smul_one_of_mem_degreePart_zero (hX 0)
  have hne : c ≠ 0 := fun h => by
    refine of_ne_zero_of_chords_eq_nil K o hdv hd0 ?_
    rw [← hy0, hy 0, hc, h, zero_smul, map_zero]
  have h2 : c • ((1 : ArrowAlgebra K n) ⊗ₜ[K] (1 : ArrowAlgebra K n)) =
      (c * c) • ((1 : ArrowAlgebra K n) ⊗ₜ[K] (1 : ArrowAlgebra K n)) := by
    have e := hmain 0
    rw [Finset.sum_range_one, hc, map_smul, map_one, Algebra.TensorProduct.one_def,
      TensorProduct.smul_tmul_smul] at e
    exact e
  by_contra hne1
  have hc1 : c ≠ 1 := fun h => hne1 (by rw [hc, h, one_smul])
  have h3 : (c * c - c) • ((1 : ArrowAlgebra K n) ⊗ₜ[K] (1 : ArrowAlgebra K n)) = 0 := by
    rw [sub_smul, ← h2, sub_self]
  rcases smul_eq_zero.1 h3 with h | h
  · exact hc1 (mul_right_cancel₀ hne ((sub_eq_zero.1 h).trans (one_mul c).symm))
  · have h4 : (1 : ArrowAlgebra K n) = 0 := by
      have e := congrArg (LinearMap.mul' K (ArrowAlgebra K n)) h
      rwa [LinearMap.mul'_apply, mul_one, map_zero] at e
    refine of_ne_zero_of_chords_eq_nil K o hdv hd0 ?_
    rw [← hy0, hy 0, hc, h4, smul_zero, map_zero]

end ArrowSpace

end WFoamB
