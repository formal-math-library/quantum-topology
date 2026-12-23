/-
The matchings of two codes of pieces with coloured boundary.
-/
import Canon.Lemmas.LowDimensionalTopology.GraphSystems.Systems

/-!
# Matchings of coloured pieces

A code of a manifold lists a number for each component of its boundary, the colours, that tells
its genus, and the pieces left by cutting along discs.  Two codes match by a bijection of the
colours that keeps genus, a bijection of the pieces and one sign, when every piece corresponds to
its image under
this recolouring and sign.  The possible matchings are finitely many computed lists of questions
about pairs of pieces.

## Main definitions

* `LowDimensionalTopology.ColouredCode`, `LowDimensionalTopology.ColouredCode.IsMatched`.
* `LowDimensionalTopology.ColouredCode.matchings`.

## Main results

* `LowDimensionalTopology.ColouredCode.isMatched_iff_exists_matching`: matched codes have a good matching.
* `LowDimensionalTopology.ColouredCode.mem_of_mem_matchings`: what the questions are.
* `LowDimensionalTopology.ColouredCode.primrec_matchings`.
-/

open LowDimensionalTopology.GraphSystems

namespace LowDimensionalTopology

/-- Numbers telling the genera of the colours, and the pieces. -/
abbrev ColouredCode (X : Type) : Type := List ℕ × List X

/-- A question: two pieces, the colours of the second for those of the first, and a sign. -/
abbrev PieceQuestion (X : Type) : Type := (X × X) × List ℕ × Bool

namespace ColouredCode

variable {X : Type}

/-- The codes match under the predicate `P` on questions. -/
def IsMatched (P : PieceQuestion X → Prop) (D E : ColouredCode X) : Prop :=
  ∃ (τ : Fin D.1.length ≃ Fin E.1.length) (π : Fin D.2.length ≃ Fin E.2.length) (e : Bool),
    (∀ a, D.1[a] = E.1[τ a]) ∧
      ∀ i, P ((D.2[i], E.2[π i]), List.ofFn fun a => (τ a : ℕ), e)

/-- The listed bijection of the colours keeps the genera. -/
def keepsGenus (D E : ColouredCode X) (τ : List ℕ) : Bool :=
  decide (τ.map (fun b => E.1.getD b 0) = D.1)

/-- The questions of one matching. -/
def questions (D E : ColouredCode X) (τ p : List ℕ) (e : Bool) : List (PieceQuestion X) :=
  (List.range D.2.length).filterMap fun i =>
    D.2[i]?.bind fun x => E.2[p.getD i 0]?.map fun y => ((x, y), τ, e)

/-- **All matchings of two codes.** -/
def matchings (D E : ColouredCode X) : List (List (PieceQuestion X)) :=
  bif decide (D.1.length = E.1.length ∧ D.2.length = E.2.length) then
    ((vertexMaps D.1.length).filter (keepsGenus D E)).flatMap fun τ =>
      (vertexMaps D.2.length).flatMap fun p => [true, false].map (questions D E τ p)
  else []

/-- The questions of a matching ask about a piece of each code and a bijection of the colours. -/
theorem mem_of_mem_matchings {D E : ColouredCode X} {m : List (PieceQuestion X)}
    (hm : m ∈ matchings D E) {q : PieceQuestion X} (hq : q ∈ m) :
    q.1.1 ∈ D.2 ∧ q.1.2 ∈ E.2 ∧ q.2.1 ∈ vertexMaps D.1.length ∧ D.1.length = E.1.length := by
  by_cases h : D.1.length = E.1.length ∧ D.2.length = E.2.length
  · simp only [matchings, h.1, h.2, and_self, decide_true, cond_true, List.mem_flatMap,
      List.mem_filter, List.mem_map] at hm
    obtain ⟨τ, hτ, p, -, e, -, rfl⟩ := hm
    simp only [questions, List.mem_filterMap, List.mem_range, Option.bind_eq_some_iff,
      Option.map_eq_some_iff] at hq
    obtain ⟨i, -, x, hx, y, hy, rfl⟩ := hq
    exact ⟨List.mem_of_getElem? hx, List.mem_of_getElem? hy, h.1.symm ▸ hτ.1, h.1⟩
  · simp [matchings, h] at hm

/-- **Two codes are matched exactly when all questions of some matching hold.** -/
theorem isMatched_iff_exists_matching {P : PieceQuestion X → Prop} {D E : ColouredCode X} :
    IsMatched P D E ↔ ∃ m ∈ matchings D E, ∀ q ∈ m, P q := by
  constructor
  · rintro ⟨τ, π, e, hg, hP⟩
    have h1 : D.1.length = E.1.length := by simpa using Fintype.card_congr τ
    have h2 : D.2.length = E.2.length := by simpa using Fintype.card_congr π
    refine ⟨questions D E (List.ofFn fun a => (τ a : ℕ)) (List.ofFn fun i => (π i : ℕ)) e, ?_, ?_⟩
    · simp only [matchings, h1, h2, and_self, decide_true, cond_true, List.mem_flatMap,
        List.mem_filter, List.mem_map]
      refine ⟨_, ⟨mem_vertexMaps.2 ⟨(finCongr h1.symm).trans τ, ?_⟩, ?_⟩, _,
        mem_vertexMaps.2 ⟨(finCongr h2.symm).trans π, ?_⟩, e, by cases e <;> simp, rfl⟩
      · exact List.ext_getElem (by simp [← h1]) fun i _ _ => by simp
      · refine decide_eq_true (List.ext_getElem (by simp [h1]) fun i hi hi' => ?_)
        simpa using (hg ⟨i, hi'⟩).symm
      · exact List.ext_getElem (by simp [← h2]) fun i _ _ => by simp
    · intro q hq
      simp only [questions, List.mem_filterMap, List.mem_range, Option.bind_eq_some_iff,
        Option.map_eq_some_iff] at hq
      obtain ⟨i, hi, x, hx, y, hy, rfl⟩ := hq
      obtain ⟨-, rfl⟩ := List.getElem?_eq_some_iff.1 hx
      simp only [List.getD_eq_getElem (l := List.ofFn fun j => (π j : ℕ)) 0 (by simpa using hi),
        List.getElem_ofFn, List.getElem?_eq_getElem (π ⟨i, hi⟩).2, Option.some.injEq] at hy
      subst hy
      exact hP ⟨i, hi⟩
  · rintro ⟨m, hm, hP⟩
    by_cases h : D.1.length = E.1.length ∧ D.2.length = E.2.length
    · obtain ⟨h1, h2⟩ := h
      simp only [matchings, h1, h2, and_self, decide_true, cond_true, List.mem_flatMap,
        List.mem_filter, List.mem_map] at hm
      obtain ⟨τl, ⟨hτ, hgen⟩, pl, hp, e, -, rfl⟩ := hm
      obtain ⟨τ, rfl⟩ := mem_vertexMaps.1 hτ
      obtain ⟨π, rfl⟩ := mem_vertexMaps.1 hp
      refine ⟨(finCongr h1).trans τ, (finCongr h2).trans π, e, fun a => ?_, fun i => ?_⟩
      · have hl := List.getElem_of_eq (of_decide_eq_true hgen).symm a.2
        simp only [List.getElem_map, List.getElem_ofFn] at hl
        exact hl.trans (by simp; rfl)
      · refine hP _ (List.mem_filterMap.2 ⟨i, List.mem_range.2 i.2, ?_⟩)
        have hi : (i : ℕ) < E.2.length := h2 ▸ i.2
        have hτl : (List.ofFn fun a : Fin D.1.length => (τ (finCongr h1 a) : ℕ)) =
            List.ofFn fun a => (τ a : ℕ) :=
          List.ext_getElem (by simp [h1]) fun j _ _ => by simp
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff]
        refine ⟨D.2[i], by simp, E.2[π (finCongr h2 i)], ?_, ?_⟩
        · simp [hi]; rfl
        · exact Prod.ext rfl (Prod.ext hτl.symm rfl)
    · simp [matchings, h] at hm

section Computability

open Primrec

variable [Primcodable X]

/-- The questions of a matching are primitive recursive. -/
theorem primrec_questions :
    Primrec fun p : ((ColouredCode X × ColouredCode X) × List ℕ) × List ℕ × Bool =>
      questions p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2 := by
  let S := ((ColouredCode X × ColouredCode X) × List ℕ) × List ℕ × Bool
  have hx : Primrec₂ fun (p : S) (i : ℕ) => p.1.1.1.2[i]? :=
    (list_getElem?.comp (snd.comp (fst.comp (fst.comp (fst.comp fst)))) Primrec.snd).to₂
  have hy : Primrec fun z : (S × ℕ) × X => z.1.1.1.1.2.2[z.1.1.2.1.getD z.1.2 0]? :=
    list_getElem?.comp (snd.comp (snd.comp (fst.comp (fst.comp (fst.comp fst)))))
      ((list_getD 0).comp (fst.comp (snd.comp (fst.comp fst))) (snd.comp fst))
  have hq : Primrec₂ fun (z : (S × ℕ) × X) (y : X) => ((z.2, y), z.1.1.1.2, z.1.1.2.2) :=
    (Primrec.pair (Primrec.pair (snd.comp fst) Primrec.snd)
      (Primrec.pair (snd.comp (fst.comp (fst.comp (fst.comp fst))))
        (snd.comp (snd.comp (fst.comp (fst.comp fst)))))).to₂
  exact Primrec.listFilterMap
    (list_range.comp (list_length.comp (snd.comp (fst.comp (fst.comp fst)))))
    (option_bind hx (option_map hy hq).to₂).to₂

/-- **The matchings are primitive recursive.** -/
theorem primrec_matchings : Primrec₂ (matchings (X := X)) := by
  have hlen₁ : Primrec fun p : ColouredCode X × ColouredCode X => p.1.1.length :=
    list_length.comp (fst.comp fst)
  have hlen₂ : Primrec fun p : ColouredCode X × ColouredCode X => p.1.2.length :=
    list_length.comp (snd.comp fst)
  have hkeep : Primrec₂ fun (p : ColouredCode X × ColouredCode X) (τ : List ℕ) =>
      keepsGenus p.1 p.2 τ := by
    have hget : Primrec₂ fun (z : (ColouredCode X × ColouredCode X) × List ℕ) (b : ℕ) =>
        z.1.2.1.getD b 0 :=
      ((list_getD 0).comp (fst.comp (snd.comp (fst.comp fst))) Primrec.snd).to₂
    exact (Primrec.eq.comp (list_map Primrec.snd hget) (fst.comp (fst.comp fst))).decide.to₂
  have hinner : Primrec₂ fun (p : ColouredCode X × ColouredCode X) (τ : List ℕ) =>
      (vertexMaps p.1.2.length).flatMap fun π => [true, false].map (questions p.1 p.2 τ π) := by
    have hper : Primrec₂ fun (z : (ColouredCode X × ColouredCode X) × List ℕ) (π : List ℕ) =>
        [true, false].map (questions z.1.1 z.1.2 z.2 π) :=
      (Primrec.list_map (Primrec.const [true, false])
        (primrec_questions.comp (Primrec.pair (fst.comp fst)
          (Primrec.pair (snd.comp fst) Primrec.snd))).to₂).to₂
    exact (Primrec.list_flatMap (primrec_vertexMaps.comp (hlen₂.comp fst)) hper).to₂
  exact (Primrec.cond
    ((Primrec.eq.comp hlen₁ (list_length.comp (fst.comp snd))).and
      (Primrec.eq.comp hlen₂ (list_length.comp (snd.comp snd)))).decide
    (Primrec.list_flatMap
      (NormalSurfaces.primrec_list_filter (primrec_vertexMaps.comp hlen₁) hkeep) hinner)
    (Primrec.const [])).to₂

end Computability

end ColouredCode

end LowDimensionalTopology
