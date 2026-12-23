import Canon.Other.Proofs.FiniteType.ConnectSumAt
import Canon.Other.Proofs.FiniteType.LinkDeframing
import Canon.Other.Proofs.Lemmas.FiniteType.Deframe.Augmentation
import Canon.Other.Proofs.Lemmas.FiniteType.Deframe.Mul

/-!
# The constant weight system under connected sum and deframing

The weight system with value one on every diagram is multiplicative under connected sum at a
component, and on one circle it kills the deframed diagrams with chords.
-/

noncomputable section

namespace Canon.FiniteType

open ChordWord

variable {R : Type*} [CommRing R] {X : Skeleton} {n i j : ℕ}

namespace FramedChordSpace

/-- The constant weight system is one on the class of a word. -/
lemma augmentation_classOf {α : Type*} [Fintype α] [DecidableEq α] (hα : Fintype.card α = n)
    {w : X.Component → List α} (hw : ∀ a, ∑ c, (w c).count a = 2) :
    augmentation (classOf R n w) = 1 := by
  let u : ChordWord X α := ⟨w, hw⟩
  rw [show w = u.word from rfl, classOf_word u hα, augmentation_ofDiagram]

/-- The constant weight system is multiplicative under connected sum at a component. -/
theorem augmentation_connectSumAt (c : X.Component) (h : i + j = n) (a : FramedChordSpace R X i)
    (b : FramedChordSpace R Skeleton.circle j) :
    augmentation (connectSumAt c h a b) = augmentation a * augmentation b := by
  induction a using induction_on with
  | diagram D =>
    induction b using induction_on with
    | diagram E =>
      obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
      obtain ⟨v, rfl⟩ := ChordDiagram.mk_surjective E
      rw [connectSumAt_mk, augmentation_ofDiagram, augmentation_ofDiagram, one_mul]
      refine augmentation_classOf (by simpa using h) fun a => ?_
      rcases a with a | a
      · rw [count_spliceWord_inl, w.count_eq_two]
      · rw [count_spliceWord_inr]; simpa using v.count_eq_two a
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy, mul_add]
    | smul r x hx => simp only [map_smul, hx, smul_eq_mul]; ring
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy, add_mul]
  | smul r x hx => simp only [map_smul, LinearMap.smul_apply, hx, smul_eq_mul, mul_assoc]

/-- On one circle a deframed diagram has augmentation one without chords and zero with chords. -/
theorem augmentation_deframeOnComponents_ofDiagram {k : ℕ} (hk : k = 1)
    (D : ChordDiagram (Skeleton.circles k) n) :
    augmentation (ChordSpace.deframeOnComponents (ChordSpace.ofDiagram R D)) =
      if n = 0 then 1 else 0 := by
  subst hk
  obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
  rw [ChordSpace.deframeOnComponents_ofDiagram]
  show augmentation (ChordDiagram.deframeWord R w) = _
  have hall : ∀ J : Finset (Fin n), J ⊆ selfChords w.word := fun J a _ =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, .inl 0, by simpa using w.count_eq_two a⟩
  have hterm : ∀ J : Finset (Fin n),
      augmentation (shrinkTerm R n J w.word) = (-1 : R) ^ J.card := fun J => by
    rw [shrinkTerm, if_pos (hall J), map_smul, augmentation_classOf (Fintype.card_fin n)
      (fun a => (count_shrink (hall J) (fun b _ => w.count_eq_two b) a).trans (w.count_eq_two a)),
      smul_eq_mul, mul_one]
  rw [ChordDiagram.deframeWord, map_sum, Finset.sum_congr rfl fun J _ => hterm J]
  have h := congrArg (fun x : ℤ => (x : R))
    (Finset.sum_powerset_neg_one_pow_card (x := (Finset.univ : Finset (Fin n))))
  rw [Finset.powerset_univ] at h
  rcases n with _ | n
  · simp [show (default : Finset (Fin 0)) = ∅ from rfl]
  · rw [if_neg Finset.univ_nonempty.ne_empty] at h
    rw [if_neg n.succ_ne_zero]
    simpa using h

/-- On one circle a deframed series has augmentation zero in positive order. -/
theorem augmentation_deframeOnComponents {k : ℕ} (hk : k = 1) (hn : n ≠ 0)
    (x : ChordSpace R (Skeleton.circles k) n) :
    augmentation (ChordSpace.deframeOnComponents x) = 0 := by
  suffices key : augmentation ∘ₗ ChordSpace.deframeOnComponents (R := R) = 0 from
    LinearMap.congr_fun key x
  refine ChordSpace.linearMap_ext fun D => ?_
  rw [LinearMap.comp_apply, augmentation_deframeOnComponents_ofDiagram hk, if_neg hn,
    LinearMap.zero_apply]

end FramedChordSpace

end Canon.FiniteType

end
