import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.CollapseSlides
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.PureMaps

/-!
# The carriers of a collapse are pure

The chains of a tangle in a marked diagram are those on its crossings and rows with coefficients
in its marks and boundary points. So where a collapse takes the marks of one inside of a
replacement onto those of another, its carriers take the chains of either to those of the other.

## Main results

* `TangleEmbedding.exists_eq_extend_iff`;
* `DiagramMatching.Collapse.exists_isCarriage_isPure`.
-/

noncomputable section

open MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

variable {D D' : LinkDiagram} {b : ℕ} {T T' : VirtualTangleDiagram b}

namespace TangleEmbedding

variable {μ : LinkMarking D} {ν : Marking T} (ι : TangleEmbedding μ ν)

lemma eval_mem_supported (P : ν.Ring) : ι.eval P ∈ supported _ (Set.range ι.mark) := by
  induction P using MvPolynomial.induction_on with
  | C Q =>
    induction Q using MvPolynomial.induction_on with
    | C q =>
      rw [show ι.eval (C (C q)) = algebraMap ℚ μ.Ring q by simp [eval, Marking.evalMarks],
        IsScalarTower.algebraMap_apply ℚ (MvPolynomial (Fin 0) ℚ) μ.Ring]
      exact Subalgebra.algebraMap_mem _ _
    | add P Q hP hQ => rw [C_add, map_add]; exact add_mem hP hQ
    | mul_X P j hP =>
      rw [C_mul, map_mul, eval_C_X]
      exact mul_mem hP (Algebra.subset_adjoin ⟨_, ⟨_, rfl⟩, rfl⟩)
  | add P Q hP hQ => rw [map_add]; exact add_mem hP hQ
  | mul_X P m hP =>
    rw [map_mul, eval_X]
    exact mul_mem hP (Algebra.subset_adjoin ⟨_, ⟨_, rfl⟩, rfl⟩)

lemma exists_eval_eq_of_mem_supported {Q : μ.Ring}
    (hQ : Q ∈ supported (MvPolynomial (Fin 0) ℚ) (Set.range ι.mark)) : ∃ P, ι.eval P = Q := by
  induction hQ using Algebra.adjoin_induction with
  | mem _ h =>
    obtain ⟨_, ⟨i | j, rfl⟩, rfl⟩ := h
    exacts [⟨X i, ι.eval_X i⟩, ⟨C (X j), ι.eval_C_X j⟩]
  | algebraMap r =>
    obtain ⟨q, rfl⟩ := MvPolynomial.C_surjective (Fin 0) r
    exact ⟨C (C q), by simp [eval, Marking.evalMarks]⟩
  | add _ _ _ _ hP hQ =>
    obtain ⟨P, rfl⟩ := hP
    obtain ⟨Q, rfl⟩ := hQ
    exact ⟨P + Q, map_add ..⟩
  | mul _ _ _ _ hP hQ =>
    obtain ⟨P, rfl⟩ := hP
    obtain ⟨Q, rfl⟩ := hQ
    exact ⟨P * Q, map_mul ..⟩

/-- The chains of a tangle are those on its crossings and rows with coefficients in its marks. -/
theorem exists_eq_extend_iff (v : μ.Chain) :
    (∃ w, v = ι.extend w) ↔
      v ∈ μ.chainsOn (Set.range ι.mark) (Set.range ι.row) (Set.range ι.crossing) := by
  constructor
  · rintro ⟨w, rfl⟩ s S
    by_cases h : ι.extend w s S = 0
    · exact ⟨h ▸ zero_mem _, fun h' => absurd h h'⟩
    obtain ⟨⟨t, rfl⟩, U, rfl⟩ := ι.isSupported_smul_extend 1 w s S (by rwa [one_smul])
    refine ⟨?_, fun _ => ⟨by simp, by simp⟩⟩
    rw [ι.extend_apply_map, Pi.smul_apply, pushChain_apply_map, ← map_embeddingSign ι.eval,
      ← map_embeddingSign ι.eval, smul_eq_mul, ← map_mul, ← map_mul]
    exact ι.eval_mem_supported _
  · intro hv
    choose P hP using fun (t : Finset (Fin T.numCrossings)) (S : Finset (Fin ν.numRows)) =>
      ι.exists_eval_eq_of_mem_supported
      (hv (t.map ι.crossing) (S.map ι.row)).1
    refine ⟨fun t S => embeddingSign ι.crossing t * embeddingSign ι.row S * P t S, ?_⟩
    funext s S
    by_cases h : ∃ t U, Finset.map ι.crossing t = s ∧ Finset.map ι.row U = S
    · obtain ⟨t, U, rfl, rfl⟩ := h
      rw [ι.extend_apply_map, Pi.smul_apply, pushChain_apply_map, map_mul, map_mul,
        map_embeddingSign, map_embeddingSign, hP, smul_eq_mul]
      linear_combination -(v (t.map ι.crossing) (U.map ι.row) *
          embeddingSign ι.row U * embeddingSign ι.row U) *
            embeddingSign_mul_self (R := μ.Ring) ι.crossing t -
        v (t.map ι.crossing) (U.map ι.row) * embeddingSign_mul_self (R := μ.Ring) ι.row U
    · have h' : ∀ w : μ.Chain, (w s S ≠ 0 → ↑s ⊆ Set.range ι.crossing ∧ ↑S ⊆ Set.range ι.row) →
          w s S = 0 := fun w hw => by
        by_contra hne
        obtain ⟨hs, hS⟩ := hw hne
        classical
        exact h ⟨s.preimage ι.crossing ι.crossing.injective.injOn,
          S.preimage ι.row ι.row.injective.injOn,
          by rw [Finset.map_eq_image, Finset.image_preimage, Finset.filter_true_of_mem hs],
          by rw [Finset.map_eq_image, Finset.image_preimage, Finset.filter_true_of_mem hS]⟩
      refine (h' v (hv s S).2).trans (h' (ι.extend _) fun hne => ?_).symm
      obtain ⟨⟨t, rfl⟩, U, rfl⟩ := ι.isSupported_smul_extend 1 _ s S (by rwa [one_smul])
      exact absurd ⟨t, U, rfl, rfl⟩ h

end TangleEmbedding

namespace InnerTangle

variable {L : DiagramMatching D D'} {ν : Marking T} {ν' : Marking T'} (I : InnerTangle L ν ν')

lemma coe_innerRows : (↑L.innerRows : Set (Fin L.marking.numRows)) = Set.range I.source.row :=
  Set.ext fun r => L.mem_innerRows.trans (by
    rw [← not_exists, I.exists_rowsMatch_iff, not_not])

lemma coe_innerCrossings :
    (↑L.innerCrossings : Set (Fin D.numCrossings)) = Set.range I.source.crossing :=
  Set.ext fun c => L.mem_innerCrossings.trans (I.crossings_eq_none_iff c)

lemma exists_eq_extend_iff (v : L.marking.Chain) :
    (∃ w, v = I.source.extend w) ↔ v ∈ L.innerChains (Set.range I.source.mark) := by
  rw [DiagramMatching.innerChains, I.coe_innerRows, I.coe_innerCrossings]
  exact I.source.exists_eq_extend_iff v

/-- The coefficients of the inner rows use the marks of the inside only. -/
lemma hasInnerMarks (n : ℕ) : L.HasInnerMarks n (Set.range I.source.mark) := by
  classical
  intro r hr s
  obtain ⟨r, rfl⟩ := (Set.ext_iff.1 I.coe_innerRows r).1 hr
  have h : ∀ x, I.source.crossing x ∈ s ↔
      x ∈ Finset.univ.filter fun x => I.source.crossing x ∈ s := fun x => by simp
  rw [I.source.first_row_eq n h, I.source.second_row_eq h]
  exact ⟨I.source.eval_mem_supported _, I.source.eval_mem_supported _⟩

end InnerTangle

namespace DiagramMatching

variable {L₀ L : DiagramMatching D D'} {ν₀ ν : Marking T} {ν₀' ν' : Marking T'} {n : ℕ}

/-- The retraction of a collapse takes the marks of the inside onto those of the coarser. -/
lemma Collapse.image_range_mark (C : Collapse L₀ L) (I₀ : InnerTangle L₀ ν₀ ν₀')
    (I : InnerTangle L ν ν')
    (hr : ∀ m, C.left.retract (I.source.mark m) ∈ Set.range I₀.source.mark)
    (hbd : ∀ j, C.left.retract (I.source.mark (.inr j)) = I₀.source.mark (.inr j)) :
    C.left.retract '' Set.range I.source.mark = Set.range I₀.source.mark := by
  refine Set.Subset.antisymm (by rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩; exact hr m) ?_
  rintro _ ⟨i | j, rfl⟩
  · have h₀ := (I₀.marks_eq_none_iff _).2 ⟨i, rfl⟩
    obtain ⟨k, hk⟩ := (I.marks_eq_none_iff (C.left.mark (I₀.source.mark (.inl i)))).1
      (Option.eq_none_iff_forall_not_mem.2 fun x' hx' => by
        obtain ⟨-, m', rfl⟩ := C.mem_range_mark _ _ hx'
        exact Option.eq_none_iff_forall_not_mem.1 h₀ m' ((C.marks_iff _ _).1 hx'))
    exact ⟨_, ⟨.inl k, rfl⟩, (congrArg C.left.retract hk).trans (C.left.retract_mark _)⟩
  · exact ⟨_, ⟨.inr j, rfl⟩, hbd j⟩

/-- A carrier that keeps the inside is pure both ways over insides whose marks correspond. -/
lemma IsInsideCarrier.isPure {a : LinkMarking.Carrier L₀.marking L.marking}
    (ha : IsInsideCarrier n a) (I₀ : InnerTangle L₀ ν₀ ν₀') (I : InnerTangle L ν ν')
    (hA : a.retract '' Set.range I.source.mark = Set.range I₀.source.mark) :
    I.source.IsPure I₀.source a.proj ∧ I₀.source.IsPure I.source a.incl := by
  obtain ⟨-, hp, hi⟩ := ha _ (I.hasInnerMarks n)
  rw [hA] at hp hi
  exact ⟨fun w => (I₀.exists_eq_extend_iff _).2 (hp _ ((I.exists_eq_extend_iff _).1 ⟨w, rfl⟩)),
    fun w => (I.exists_eq_extend_iff _).2 (hi _ ((I₀.exists_eq_extend_iff _).1 ⟨w, rfl⟩))⟩

/-- **Along a collapse chain maps are carried by pure carriers**, where the retractions take the
marks of the insides to those of the coarser insides and boundary points to boundary points. -/
theorem Collapse.exists_isCarriage_isPure (C : Collapse L₀ L) (I₀ : InnerTangle L₀ ν₀ ν₀')
    (I : InnerTangle L ν ν')
    (hr : ∀ m, C.left.retract (I.source.mark m) ∈ Set.range I₀.source.mark)
    (hbd : ∀ j, C.left.retract (I.source.mark (.inr j)) = I₀.source.mark (.inr j))
    (hr' : ∀ m, C.right.retract (I.target.mark m) ∈ Set.range I₀.target.mark)
    (hbd' : ∀ j, C.right.retract (I.target.mark (.inr j)) = I₀.target.mark (.inr j)) (n : ℕ) :
    ∃ (a : LinkMarking.Carrier L₀.marking L.marking)
      (b : LinkMarking.Carrier L₀.marking' L.marking'),
      a.retract = C.left.retract ∧ b.retract = C.right.retract ∧ IsCarriage n a b ∧
        IsCarriage (L₀ := L₀.symm) (L := L.symm) n b a ∧
        I.source.IsPure I₀.source a.proj ∧ I₀.source.IsPure I.source a.incl ∧
        I.target.IsPure I₀.target b.proj ∧ I₀.target.IsPure I.target b.incl := by
  obtain ⟨a, b, ha, hb, h, h', hia, hib⟩ := C.exists_isCarriage n
  exact ⟨a, b, ha, hb, h, h', (and_assoc).1
    ⟨hia.isPure I₀ I (ha.symm ▸ C.image_range_mark I₀ I hr hbd),
      IsInsideCarrier.isPure (L₀ := L₀.symm) (L := L.symm) hib I₀.symm I.symm
        (hb.symm ▸ C.symm.image_range_mark I₀.symm I.symm hr' hbd')⟩⟩

end DiagramMatching

end Canon.LinkHomology.KhovanovRozansky

end
