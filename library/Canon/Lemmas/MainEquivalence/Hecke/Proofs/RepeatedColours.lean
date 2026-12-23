import Canon.Lemmas.MainEquivalence.Hecke.Proofs.SheavesAtLabels

/-!
# Colours with the same labels

Some of the colours of a tuple are joined in their order, and the others are forgotten, if all have
the same labels.  Two such colours are a pair.

## Main definitions

* `SatakeTheory.MainEquivalence.sameColours`: the tuples.
* `SatakeTheory.MainEquivalence.joinColours`: the maps.
* `SatakeTheory.MainEquivalence.toPair`: two colours are a pair.
-/

universe w

open CategoryTheory InfinityCat LanglandsTheory LanglandsStatement
  LanglandsStatement.HeckeActionOperad

namespace SatakeTheory.MainEquivalence

/-- `m` colours with the same `n + 1` labels. -/
abbrev sameColours (n m : ℕ) : FactorisationOperad.{w} :=
  ⟨FinPtd.of m, fun _ => FactorisationColour.whole n true⟩

/-- Colours with the same labels are joined in their order, or forgotten. -/
def joinColours (n : ℕ) {m m' : ℕ} (φ : Fin m → Option (Fin m')) (hφ : ∀ j, ∃ i, φ i = some j) :
    sameColours.{w} n m ⟶ sameColours n m' where
  index := φ
  label _ _ _ i := i
  reflects _ _ _ _ _ _ := trivial
  isHecke_eq_false _ _ _ h := nomatch h
  exists_eq_label b _ j :=
    have ⟨a, h⟩ := hφ b
    ⟨a, h, j, rfl, rfl⟩
  before b _ (a : Fin m) (a' : Fin m) := φ a = some b ∧ φ a' = some b ∧ a < a'
  before_congr _ _ _ _ := rfl
  meets_of_before b j a a' h := ⟨⟨rfl, h.1, j, trivial⟩, rfl, h.2.1, j, trivial⟩
  acyclic a h := by
    have : ∀ x y : Fin m, Relation.TransGen (fun x y : Fin m => ∃ (b : Fin m')
        (_ : (FactorisationColour.whole.{w} n true).Label), φ x = some b ∧ φ y = some b ∧ x < y)
        x y → x < y := fun x y h => by
      induction h with
      | single h => exact h.choose_spec.choose_spec.2.2
      | tail _ h ih => exact ih.trans h.choose_spec.choose_spec.2.2
    exact lt_irrefl _ (this a a h)
  before_trans _ _ _ _ _ h h' := ⟨h.1, h'.2.1, h.2.2.trans h'.2.2⟩
  before_total b _ (a : Fin m) (a' : Fin m) h h' hne := by
    obtain ⟨-, h, -⟩ := h
    obtain ⟨-, h', -⟩ := h'
    exact (lt_or_gt_of_ne hne).imp (⟨h, h', ·⟩) (⟨h', h, ·⟩)

/-- **Joins compose** if the first one keeps the order. -/
theorem joinColours_comp (n : ℕ) {m m' m'' : ℕ} {φ : Fin m → Option (Fin m')} {hφ}
    {ψ : Fin m' → Option (Fin m'')} {hψ} {χ : Fin m → Option (Fin m'')} {hχ}
    (h : ∀ i, (φ i).bind ψ = χ i)
    (hm : ∀ i i' j j', φ i = some j → φ i' = some j' → j < j' → i < i') :
    joinColours.{w} n φ hφ ≫ joinColours n ψ hψ = joinColours n χ hχ := by
  refine FactorisationOperad.Hom.ext_of (funext h) (fun a c hc _ i => ?_) fun c j a a' => ?_
  · obtain ⟨b, hb, hc'⟩ := FactorisationOperad.exists_of_comp_eq_some hc
    exact FactorisationOperad.compLabel_eq (joinColours.{w} n φ hφ) (joinColours n ψ hψ) hb hc' i
  · constructor
    · rintro ⟨⟨-, h₁, -⟩, ⟨-, h₂, -⟩, h₃⟩
      refine ⟨(h a).symm.trans h₁, (h a').symm.trans h₂, ?_⟩
      obtain ⟨b, -, -, -, -, -, -, -, h₃⟩ | ⟨b, b', hb, hb', -, -, h₃⟩ := h₃
      · exact h₃
      · exact hm a a' b b' hb hb' h₃
    · rintro ⟨h₁, h₂, h₃⟩
      obtain ⟨b, hb, hc⟩ := Option.bind_eq_some_iff.1 ((h a).trans h₁)
      obtain ⟨b', hb', hc'⟩ := Option.bind_eq_some_iff.1 ((h a').trans h₂)
      refine ⟨⟨rfl, (h a).trans h₁, j, trivial⟩, ⟨rfl, (h a').trans h₂, j, trivial⟩, ?_⟩
      obtain rfl | hne := eq_or_ne b b'
      · exact .inl ⟨b, hc, j, hb, hb', trivial, hb, hb', h₃⟩
      · exact .inr ⟨b, b', hb, hb', hc, hc', (lt_or_gt_of_ne hne).resolve_right fun h' =>
          (hm a' a b' b hb' hb h').not_gt h₃⟩

/-- Two colours with the same labels are a pair. -/
def toPair (n : ℕ) : sameColours.{w} n 2 ⟶ (pairObject.{w} n n).points where
  index := some
  label _ (b : Fin 2) _ i := match b with
    | 0 => i
    | 1 => i
  reflects _ (b : Fin 2) _ _ _ _ := by
    match b with
    | 0 => trivial
    | 1 => trivial
  isHecke_eq_false _ b _ h := nomatch (isHecke_pair n n b).symm.trans h
  exists_eq_label (b : Fin 2) _ j := by
    match b with
    | 0 => exact ⟨(0 : Fin 2), rfl, j, rfl, rfl⟩
    | 1 => exact ⟨(1 : Fin 2), rfl, j, rfl, rfl⟩
  before _ _ _ _ := False
  before_congr _ _ _ _ := rfl
  meets_of_before _ _ _ _ h := h.elim
  acyclic a h := (Relation.TransGen.head'_iff.1 h).elim fun _ hs => hs.1.choose_spec.choose_spec
  before_trans _ _ _ _ _ h := h.elim
  before_total b _ a a' h h' hne := by
    obtain ⟨-, h, -⟩ := h
    obtain ⟨-, h', -⟩ := h'
    exact absurd (Option.some_injective _ (h.trans h'.symm)) hne

variable {n : ℕ}

/-- Maps from a pair to one colour. -/
theorem toPair_comp {s : (pairObject.{w} n n).points ⟶ (heckeObject n).points}
    {φ : Fin 2 → Option (Fin 1)} {hφ} (hi : s.index = φ)
    (hl : ∀ (a : Fin 2) (h : s.index a = some (0 : Fin 1)) (i : Fin (n + 1)),
      s.label a (0 : Fin 1) h ((toPair n).label a a rfl i) = i)
    (hb : ∀ j (a a' : Fin 2), s.before (0 : Fin 1) j a a' → a < a') :
    toPair n ≫ s = joinColours n φ hφ := by
  refine factorisation_hom_ext hi (fun (a : Fin 2) (b : Fin 1) h h' i => ?_)
    fun (b : Fin 1) j (a : Fin 2) (a' : Fin 2) ha ha' h => ?_
  · obtain rfl := Subsingleton.elim (0 : Fin 1) b
    exact (FactorisationOperad.compLabel_eq (toPair.{w} n) s (a := a) (b := a) rfl h i).trans
      (hl a h i)
  · obtain ⟨-, h₁, -⟩ := ha
    obtain ⟨-, h₂, -⟩ := ha'
    refine ⟨h₁, h₂, ?_⟩
    obtain ⟨-, -, ⟨_, _, _, -, -, -, h⟩ | ⟨c, c', hc, hc', h⟩⟩ := h
    · exact h.elim
    · obtain rfl := Subsingleton.elim (0 : Fin 1) b
      cases hc
      cases hc'
      exact hb _ _ _ h

/-- The first one of two colours. -/
theorem toPair_comp_keepFirst : toPair.{w} n ≫ keepFirst n n = joinColours n
    ![some (0 : Fin 1), none] fun j => ⟨0, congrArg some (Subsingleton.elim _ j)⟩ := by
  refine toPair_comp (funext fun (a : Fin 2) => ?_) (fun a h i => ?_) fun _ _ _ h => h.elim
  · match a with
    | 0 => rfl
    | 1 => rfl
  · match a with
    | 0 => rfl

/-- The second one of two colours. -/
theorem toPair_comp_keepSecond : toPair.{w} n ≫ (actFirstMap n n).points = joinColours n
    ![none, some (0 : Fin 1)] fun j => ⟨1, congrArg some (Subsingleton.elim _ j)⟩ := by
  refine toPair_comp (funext fun (a : Fin 2) => ?_) (fun a h i => ?_) fun _ _ _ h => h.elim
  · match a with
    | 0 => rfl
    | 1 => rfl
  · match a with
    | 1 => rfl

/-- Both colours come together. -/
theorem toPair_comp_joinMarked :
    toPair.{w} n ≫ (NewLabels.joinMarked n).app (NewLabels.allMarked n) = joinColours n
      ![some (0 : Fin 1), some 0] fun j => ⟨0, congrArg some (Subsingleton.elim _ j)⟩ := by
  refine toPair_comp (funext fun (a : Fin 2) => ?_) (fun a h i => ?_) fun _ _ _ h => ?_
  · match a with
    | 0 => rfl
    | 1 => rfl
  · match a with
    | 0 =>
      exact (FactorisationOperad.compLabel_eq (Hom.points (convolveMap n n)) (NewLabels.colour.map
        ((NewLabels.joinMarks n).app (NewLabels.allMarked n))) (a := (0 : Fin 2)) (b := (0 : Fin 1))
          rfl rfl i).trans (congrArg (Sum.elim id id)
            (Equiv.symm_apply_apply (unionLabels n n) (.inl i)))
    | 1 =>
      exact (FactorisationOperad.compLabel_eq (Hom.points (convolveMap n n)) (NewLabels.colour.map
        ((NewLabels.joinMarks n).app (NewLabels.allMarked n))) (a := (1 : Fin 2)) (b := (0 : Fin 1))
          rfl rfl i).trans (congrArg (Sum.elim id id)
            (Equiv.symm_apply_apply (unionLabels n n) (.inr i)))
  · obtain ⟨-, -, ⟨_, _, _, -, -, -, h⟩ | ⟨b, b', -, -, h⟩⟩ := h
    · exact h.2.2
    · exact absurd h.2.2 (Subsingleton.elim (α := Fin 1) b b' ▸ lt_irrefl _)

end SatakeTheory.MainEquivalence
