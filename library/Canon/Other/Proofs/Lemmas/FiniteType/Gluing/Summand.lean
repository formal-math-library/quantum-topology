import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.CupSlide
import Canon.Other.Proofs.Lemmas.FiniteType.Deframe.Mul

/-!
# Summands of a glued circle

If a circle runs first through the strands of one family and then through those of a second one,
then diagrams on the two families glue to the connected sum of their own glued circles.
-/

noncomputable section

namespace Canon.FiniteType

open Gluing

variable {R : Type*} [CommRing R] {m m₁ m₂ i j n : ℕ}

namespace Gluing

variable {α β : Type*}

/-- A piece of an injectively renamed word. -/
theorem piece_map (e : α → β) (v : (Skeleton.strands m).Component → List α) (x : Fin m × Bool) :
    piece (fun c => (v c).map e) x = (piece v x).map e := by
  unfold piece; split_ifs <;> simp

/-- The class of a glued family of words on one circle is that of the word along the circle. -/
theorem glueClass_circle [DecidableEq α] [Fintype α] (p : Fin 1 → List (Fin m × Bool))
    (v : (Skeleton.strands m).Component → List α) :
    glueClass R n p v = glueSign p v •
      ChordWord.classOf R n (fun _ : Skeleton.circle.Component => (p 0).flatMap (piece v)) := by
  refine congrArg (_ • ·) (congrArg _ (funext fun c => ?_))
  rcases c with c | c
  · rw [Subsingleton.elim c 0]; rfl
  · exact c.elim0

/-- The sign on one circle. -/
theorem glueSign_circle (p : Fin 1 → List (Fin m × Bool))
    (v : (Skeleton.strands m).Component → List α) :
    glueSign p v =
      ((p 0).map fun x => if x.2 then 1 else (-1) ^ (v (.inr x.1)).length).prod := by
  rw [glueSign, Fin.prod_univ_one]

end Gluing

namespace FramedChordSpace

open ChordWord

variable {p q : Fin 1 → List (Fin m × Bool)} {p₁ : Fin 1 → List (Fin m₁ × Bool)}
  {p₂ : Fin 1 → List (Fin m₂ × Bool)}

/-- Where the circle starts does not matter. -/
theorem glue_eq_of_isRotated (hp : IsGluing p) (hq : IsGluing q) (h : p 0 ~r q 0)
    (x : FramedChordSpace R (Skeleton.strands m) n) : glue hp x = glue hq x := by
  induction x using induction_on with
  | diagram D =>
    obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
    rw [glue_ofDiagram_mk, glue_ofDiagram_mk, glueClass_circle, glueClass_circle, glueSign_circle,
      glueSign_circle, (h.perm.map _).prod_eq]
    refine congrArg _ (classOf_congr_order fun c => ?_)
    rcases c with c | c
    · exact isRotated_flatMap h _
    · exact c.elim0
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | smul r x hx => simp only [map_smul, hx]

/-- Diagrams on two families of strands that follow each other along the circle glue to the
connected sum. -/
theorem glue_stack_extendStrands (hp : IsGluing p) (hp₁ : IsGluing p₁) (hp₂ : IsGluing p₂)
    (ι : Fin m₁ ↪ Fin m) (κ : Fin m₂ ↪ Fin m) (hικ : ∀ a b, ι a ≠ κ b)
    (h : p 0 ~r (p₁ 0).map (Prod.map ι id) ++ (p₂ 0).map (Prod.map κ id))
    (x : FramedChordSpace R (Skeleton.strands m₁) i)
    (y : FramedChordSpace R (Skeleton.strands m₂) j) :
    glue hp (stack (extendStrands ι x) (extendStrands κ y)) =
      connectSum (glue hp₁ x) (glue hp₂ y) := by
  induction x using induction_on with
  | diagram D =>
    induction y using induction_on with
    | diagram D' =>
      obtain ⟨u, rfl⟩ := ChordDiagram.mk_surjective D
      obtain ⟨v, rfl⟩ := ChordDiagram.mk_surjective D'
      rw [extendStrands_ofDiagram, extendStrands_ofDiagram, ChordDiagram.extendStrands_mk,
        ChordDiagram.extendStrands_mk, ← classOf_word_fin, ← classOf_word_fin,
        stack_classOf (u.extendStrands ι).count_eq_two (v.extendStrands κ).count_eq_two]
      let W : (Skeleton.strands m).Component → List (Fin i ⊕ Fin j) := fun c =>
        ((v.extendStrands κ).word c).map .inr ++ ((u.extendStrands ι).word c).map .inl
      let : BEq (Fin i ⊕ Fin j) := instBEqOfDecidableEq
      have hW : ∀ a, ∑ c, (W c).count a = 2 :=
        ((u.extendStrands ι).stack (v.extendStrands κ)).count_eq_two
      rw [glue_classOf (n := i + j) hp W (by simp) hW, glue_ofDiagram_mk, glue_ofDiagram_mk,
        glueClass_circle, glueClass_circle, glueClass_circle, map_zsmul, map_zsmul,
        LinearMap.smul_apply, smul_smul]
      have hι : ∀ s, W (.inr (ι s)) = (u.word (.inr s)).map .inl := fun s => by
        have : ¬∃ b, κ b = ι s := fun ⟨b, hb⟩ => hικ s b hb.symm
        simp [W, ChordWord.extendStrands, extendWord, ι.injective.extend_apply,
          Function.extend_apply' _ _ _ this]
      have hκ : ∀ s, W (.inr (κ s)) = (v.word (.inr s)).map .inr := fun s => by
        have : ¬∃ a, ι a = κ s := fun ⟨a, ha⟩ => hικ a s ha
        simp [W, ChordWord.extendStrands, extendWord, κ.injective.extend_apply,
          Function.extend_apply' _ _ _ this]
      have hpι : ∀ z, piece W (Prod.map ι id z) = (piece u.word z).map .inl := fun z => by
        simp only [piece, Prod.map_fst, Prod.map_snd, id, hι]; split_ifs <;> simp
      have hpκ : ∀ z, piece W (Prod.map κ id z) = (piece v.word z).map .inr := fun z => by
        simp only [piece, Prod.map_fst, Prod.map_snd, id, hκ]; split_ifs <;> simp
      have hsign : glueSign p W = glueSign p₂ v.word * glueSign p₁ u.word := by
        rw [glueSign_circle, glueSign_circle, glueSign_circle, (h.perm.map _).prod_eq,
          List.map_append, List.prod_append, List.map_map, List.map_map, mul_comm]
        simp [Function.comp_def, hι, hκ]
      have hu : ∀ a, ((p₁ 0).flatMap (piece u.word)).count a = 2 := fun a => by
        have := count_glueWord hp₁ u.word a
        rw [u.count_eq_two] at this
        simpa [glueWord] using this
      have hv : ∀ a, ((p₂ 0).flatMap (piece v.word)).count a = 2 := fun a => by
        have := count_glueWord hp₂ v.word a
        rw [v.count_eq_two] at this
        simpa [glueWord] using this
      rw [hsign, connectSum_classOf (Fintype.card_fin i) (Fintype.card_fin j) hu hv, mul_comm]
      refine congrArg _ (classOf_congr_order fun c => ?_)
      rcases c with c | c
      · refine (isRotated_flatMap h _).trans ?_
        simp only [List.flatMap_append, List.flatMap_map, hpι, hpκ, List.map_flatMap]
        exact List.isRotated_append
      · exact c.elim0
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | smul r x hx => simp only [map_smul, hx]
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | smul r x hx => simp only [map_smul, LinearMap.smul_apply, hx]

end FramedChordSpace

end Canon.FiniteType
