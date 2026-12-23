import Canon.Lemmas.Braid.Cable.Split
import Canon.Lemmas.Soergel.Singular.SplitVariables
import Canon.Lemmas.Soergel.Singular.Split.Letters

/-!
# Joined slots beside a split crossing

In the variables of a triple and of the other slots, the variables of the slots joined along a map
that joins two neighbours of the triple are the variables of the two blocks joined, and the other
variables.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Soergel.Singular.Split.rename_mergeVar_fst`, `Soergel.Singular.Split.rename_mergeVar_snd`.
-/

open Polynomial

noncomputable section

namespace Soergel.Singular.Split

open GradedBimoduleComplex

variable (k : Type) [CommRing k] {n : ℕ}

/-- A map that joins the first two of three neighbouring slots. -/
structure JoinsFst (j : Fin (n - 1)) (q : Fin (n + 1) → Fin n) : Prop where
  fst : ∀ z, z.val = j.val ∨ z.val = j.val + 1 → q z = lo n j
  thd : ∀ z, z.val = j.val + 2 → q z = hi n j
  outer : ∀ z, z.val < j.val ∨ j.val + 2 < z.val → q z = outerSlot j z

/-- A map that joins the last two of three neighbouring slots. -/
structure JoinsSnd (j : Fin (n - 1)) (q : Fin (n + 1) → Fin n) : Prop where
  fst : ∀ z, z.val = j.val → q z = lo n j
  snd : ∀ z, z.val = j.val + 1 ∨ z.val = j.val + 2 → q z = hi n j
  outer : ∀ z, z.val < j.val ∨ j.val + 2 < z.val → q z = outerSlot j z

/-- The slot among one fewer, by its number. -/
theorem val_outerSlot (j : Fin (n - 1)) (z : Fin (n + 1)) :
    (outerSlot j z).val = if z.val < j.val + 1 then z.val else z.val - 1 := by
  unfold outerSlot
  by_cases h : z.val < j.val + 1 <;> simp [h]

/-- Joining at the first slot of a crossing. -/
theorem joinsFst_predAbove (j : Fin (n - 1)) : JoinsFst j (lo n j).predAbove := by
  constructor <;> intro z hz <;> refine Fin.ext ?_ <;>
    simp only [Braid.val_predAbove, val_outerSlot, lo, hi] <;>
    split_ifs <;> omega

/-- Joining at the second slot of a crossing. -/
theorem joinsSnd_predAbove (j : Fin (n - 1)) : JoinsSnd j (hi n j).predAbove := by
  constructor <;> intro z hz <;> refine Fin.ext ?_ <;>
    simp only [Braid.val_predAbove, val_outerSlot, lo, hi] <;>
    split_ifs <;> omega

variable {μ : Fin n → ℕ} {j : Fin (n - 1)} {ρ : Fin n → ℕ} {κ : Fin (n + 1) → ℕ} {a b c : ℕ}
  {q : Fin (n + 1) → Fin n}

/-- The first two blocks joined, and the other variables. -/
abbrev joinedFst (a b c : ℕ) (μ : Fin n → ℕ) (j : Fin (n - 1)) :
    (Fin (a + b) ⊕ Fin c) ⊕ OtherVar μ j →
      MvPolynomial (((Fin a ⊕ Fin b) ⊕ Fin c) ⊕ OtherVar μ j) k :=
  Sum.elim (fun i => MvPolynomial.rename Sum.inl (mergeFst k a b c i)) fun s =>
    MvPolynomial.X (Sum.inr s)

/-- The last two blocks joined, and the other variables. -/
abbrev joinedSnd (a b c : ℕ) (μ : Fin n → ℕ) (j : Fin (n - 1)) :
    (Fin a ⊕ Fin (b + c)) ⊕ OtherVar μ j →
      MvPolynomial (((Fin a ⊕ Fin b) ⊕ Fin c) ⊕ OtherVar μ j) k :=
  Sum.elim (fun i => MvPolynomial.rename Sum.inl (mergeSnd k a b c i)) fun s =>
    MvPolynomial.X (Sum.inr s)

theorem joinedFst_family (a b c : ℕ) (μ : Fin n → ℕ) (j : Fin (n - 1)) :
    IsHomogeneousFamily (Sum.elim (tripleWeight a b c) (otherWeight μ j))
      (Sum.elim (pairWeight (a + b) c) (otherWeight μ j)) (joinedFst k a b c μ j) := by
  rintro (i | s)
  · exact isWeightedHomogeneous_rename_of_eq (fun _ => rfl) (mergeFst_family a b c i)
  · exact MvPolynomial.isWeightedHomogeneous_X k _ (Sum.inr s)

theorem joinedSnd_family (a b c : ℕ) (μ : Fin n → ℕ) (j : Fin (n - 1)) :
    IsHomogeneousFamily (Sum.elim (tripleWeight a b c) (otherWeight μ j))
      (Sum.elim (pairWeight a (b + c)) (otherWeight μ j)) (joinedSnd k a b c μ j) := by
  rintro (i | s)
  · exact isWeightedHomogeneous_rename_of_eq (fun _ => rfl) (mergeSnd_family a b c i)
  · exact MvPolynomial.isWeightedHomogeneous_X k _ (Sum.inr s)

/-- The polynomial of one slot, the variables renamed. -/
theorem map_rename_slot {τ : Type} (T : ColourVar κ → τ) (z : Fin (n + 1)) {m : ℕ} (h : κ z = m)
    (v : Fin m → τ) (hv : ∀ r, T ⟨z, r⟩ = v (Fin.cast h r)) :
    (monicOf fun r : Fin (κ z) => MvPolynomial.X (R := k) (⟨z, r⟩ : ColourVar κ)).map
      (MvPolynomial.rename T).toRingHom = genericPoly k v := by
  subst h
  rw [map_monicOf, genericPoly]
  exact congrArg monicOf (funext fun r => by
    show MvPolynomial.rename T (MvPolynomial.X _) = _
    rw [MvPolynomial.rename_X, hv]
    rfl)

/-- A coefficient of the product over the slots joined, the variables renamed. -/
theorem rename_mergeVar {τ : Type} (T : ColourVar κ → τ) (y : ColourVar ρ) :
    MvPolynomial.rename T (mergeVar k q κ ρ y) =
      ((fibrePoly k q κ y.1).map (MvPolynomial.rename T).toRingHom).coeff y.2 :=
  (coeff_map (MvPolynomial.rename T).toRingHom _).symm

/-- The variable of an outer slot. -/
theorem rename_mergeVar_outer (H : TripleAt μ j κ a b c) 
    (hq : ∀ z, z.val < j.val ∨ j.val + 2 < z.val → q z = outerSlot j z)
    (hin : ∀ z, ¬(z.val < j.val ∨ j.val + 2 < z.val) → q z = lo n j ∨ q z = hi n j)
    {s : Fin n} (r : Fin (ρ s)) (hs : s ≠ lo n j) (hs' : s ≠ hi n j) (hρ : ρ s = μ s) :
    MvPolynomial.rename (tripleVar H) (mergeVar k q κ ρ ⟨s, r⟩) =
      MvPolynomial.X (Sum.inr ⟨⟨s, Fin.cast hρ r⟩, hs, hs'⟩) := by
  obtain ⟨h, h'⟩ := innerSlot_spec hs hs'
  have hf : Finset.univ.filter (fun z => q z = s) = {innerSlot j s} := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hz
      by_cases hzo : z.val < j.val ∨ j.val + 2 < z.val
      · rw [← innerSlot_outerSlot hzo, ← hq z hzo, hz]
      · rcases hin z hzo with he | he
        · exact absurd (hz.symm.trans he) hs
        · exact absurd (hz.symm.trans he) hs'
    · rintro rfl
      rw [hq _ h, h']
  rw [rename_mergeVar, fibrePoly, hf, Finset.prod_singleton,
    map_rename_slot k _ _ ((H.outer _ h).trans ((congrArg μ h').trans hρ.symm))
      (fun r' => Sum.inr ⟨⟨s, Fin.cast hρ r'⟩, hs, hs'⟩) fun r' => by
        rw [tripleVar_outer H h]
        exact congrArg Sum.inr (Subtype.ext (colourVar_ext h' rfl))]
  exact coeff_monicOf_fin _ r

/-- **The first two of three slots joined.** -/
theorem rename_mergeVar_fst (H : TripleAt μ j κ a b c) (P : PairAt μ j ρ (a + b) c)
    (Q : JoinsFst j q) (y : ColourVar ρ) :
    MvPolynomial.rename (tripleVar H) (mergeVar k q κ ρ y) =
      joinedFst k a b c μ j (pairVar P y) := by
  obtain ⟨s, r⟩ := y
  by_cases hs : s = lo n j
  · subst hs
    rw [show pairVar P ⟨lo n j, r⟩ = .inl (.inl (Fin.cast P.fst r)) from dif_pos rfl]
    have hf : Finset.univ.filter (fun z => q z = lo n j) =
        {⟨j.val, by omega⟩, ⟨j.val + 1, by omega⟩} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff (a := z)]
      constructor
      · intro hz
        by_contra hne
        rw [not_or] at hne
        by_cases h₂ : z.val = j.val + 2
        · rw [Q.thd z h₂] at hz
          exact absurd (congrArg Fin.val hz) (by simp [lo, hi])
        · rw [Q.outer z (by omega)] at hz
          exact (outerSlot_ne (by omega)).1 hz
      · exact fun hz => Q.fst z hz
    rw [rename_mergeVar, fibrePoly, hf, Finset.prod_pair (by simp), Polynomial.map_mul,
      map_rename_slot k _ _ (H.fst _ rfl) (fun r => Sum.inl (Sum.inl (Sum.inl r)))
        (fun r' => tripleVar_fst H rfl),
      map_rename_slot k _ _ (H.snd _ rfl) (fun r => Sum.inl (Sum.inl (Sum.inr r)))
        (fun r' => tripleVar_snd H rfl)]
    show _ = MvPolynomial.rename Sum.inl ((genericPoly k _ * genericPoly k _).coeff _)
    rw [← AlgHom.coe_toRingHom, ← coeff_map, Polynomial.map_mul, genericPoly, genericPoly,
      genericPoly, genericPoly, map_monicOf, map_monicOf]
    simp only [RingHom.coe_coe, MvPolynomial.rename_X, Fin.val_cast]
  by_cases hs' : s = hi n j
  · subst hs'
    rw [show pairVar P ⟨hi n j, r⟩ = .inl (.inr (Fin.cast P.snd r)) from
      (dif_neg hs).trans (dif_pos rfl)]
    have hf : Finset.univ.filter (fun z => q z = hi n j) = {⟨j.val + 2, by omega⟩} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff (a := z)]
      constructor
      · intro hz
        by_contra hne
        by_cases h₂ : z.val = j.val ∨ z.val = j.val + 1
        · rw [Q.fst z h₂] at hz
          exact absurd (congrArg Fin.val hz) (by simp [lo, hi])
        · rw [Q.outer z (by omega)] at hz
          exact (outerSlot_ne (by omega)).2 hz
      · exact fun hz => Q.thd z hz
    rw [rename_mergeVar, fibrePoly, hf, Finset.prod_singleton,
      map_rename_slot k _ _ (H.thd _ rfl) (fun r => Sum.inl (Sum.inr r))
        (fun r' => tripleVar_thd H rfl)]
    refine (coeff_monicOf_fin _ (Fin.cast P.snd r)).trans ?_
    exact (MvPolynomial.rename_X _ _).symm
  rw [show pairVar P ⟨s, r⟩ = .inr ⟨⟨s, Fin.cast (P.outer _ hs hs') r⟩, hs, hs'⟩ from
    (dif_neg hs).trans (dif_neg hs')]
  refine rename_mergeVar_outer k H Q.outer (fun z hz => ?_) r hs hs' (P.outer _ hs hs')
  by_cases h₂ : z.val = j.val + 2
  · exact Or.inr (Q.thd z h₂)
  · exact Or.inl (Q.fst z (by omega))

/-- **The last two of three slots joined.** -/
theorem rename_mergeVar_snd (H : TripleAt μ j κ a b c) (P : PairAt μ j ρ a (b + c))
    (Q : JoinsSnd j q) (y : ColourVar ρ) :
    MvPolynomial.rename (tripleVar H) (mergeVar k q κ ρ y) =
      joinedSnd k a b c μ j (pairVar P y) := by
  obtain ⟨s, r⟩ := y
  by_cases hs : s = lo n j
  · subst hs
    rw [show pairVar P ⟨lo n j, r⟩ = .inl (.inl (Fin.cast P.fst r)) from dif_pos rfl]
    have hf : Finset.univ.filter (fun z => q z = lo n j) = {⟨j.val, by omega⟩} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff (a := z)]
      constructor
      · intro hz
        by_contra hne
        by_cases h₂ : z.val = j.val + 1 ∨ z.val = j.val + 2
        · rw [Q.snd z h₂] at hz
          exact absurd (congrArg Fin.val hz) (by simp [lo, hi])
        · rw [Q.outer z (by omega)] at hz
          exact (outerSlot_ne (by omega)).1 hz
      · exact fun hz => Q.fst z hz
    rw [rename_mergeVar, fibrePoly, hf, Finset.prod_singleton,
      map_rename_slot k _ _ (H.fst _ rfl) (fun r => Sum.inl (Sum.inl (Sum.inl r)))
        (fun r' => tripleVar_fst H rfl)]
    refine (coeff_monicOf_fin _ (Fin.cast P.fst r)).trans ?_
    exact (MvPolynomial.rename_X _ _).symm
  by_cases hs' : s = hi n j
  · subst hs'
    rw [show pairVar P ⟨hi n j, r⟩ = .inl (.inr (Fin.cast P.snd r)) from
      (dif_neg hs).trans (dif_pos rfl)]
    have hf : Finset.univ.filter (fun z => q z = hi n j) =
        {⟨j.val + 1, by omega⟩, ⟨j.val + 2, by omega⟩} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff (a := z)]
      constructor
      · intro hz
        by_contra hne
        rw [not_or] at hne
        by_cases h₂ : z.val = j.val
        · rw [Q.fst z h₂] at hz
          exact absurd (congrArg Fin.val hz) (by simp [lo, hi])
        · rw [Q.outer z (by omega)] at hz
          exact (outerSlot_ne (by omega)).2 hz
      · exact fun hz => Q.snd z hz
    rw [rename_mergeVar, fibrePoly, hf, Finset.prod_pair (by simp), Polynomial.map_mul,
      map_rename_slot k _ _ (H.snd _ rfl) (fun r => Sum.inl (Sum.inl (Sum.inr r)))
        (fun r' => tripleVar_snd H rfl),
      map_rename_slot k _ _ (H.thd _ rfl) (fun r => Sum.inl (Sum.inr r))
        (fun r' => tripleVar_thd H rfl)]
    show _ = MvPolynomial.rename Sum.inl ((genericPoly k _ * genericPoly k _).coeff _)
    rw [← AlgHom.coe_toRingHom, ← coeff_map, Polynomial.map_mul, genericPoly, genericPoly,
      genericPoly, genericPoly, map_monicOf, map_monicOf]
    simp only [RingHom.coe_coe, MvPolynomial.rename_X, Fin.val_cast]
  rw [show pairVar P ⟨s, r⟩ = .inr ⟨⟨s, Fin.cast (P.outer _ hs hs') r⟩, hs, hs'⟩ from
    (dif_neg hs).trans (dif_neg hs')]
  refine rename_mergeVar_outer k H Q.outer (fun z hz => ?_) r hs hs' (P.outer _ hs hs')
  by_cases h₂ : z.val = j.val
  · exact Or.inl (Q.fst z h₂)
  · exact Or.inr (Q.snd z (by omega))

end Soergel.Singular.Split
