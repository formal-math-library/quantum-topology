import Canon.Lemmas.SharedLemmas.Switch.BraidConjugacy.Search
import Canon.Lemmas.SharedLemmas.Switch.BraidConjugacy.SummitSet
import Canon.Lemmas.Computability.WordPrimrec
import Mathlib.Data.Fintype.Order

/-!
# The left-canonical form of a word is primitive recursive

Let `S`, `Δ` and `ℓ` satisfy the hypotheses `Garside.Summit.Hyp S Δ ℓ`, let `φ` be a surjective
homomorphism to the group from the free group on finitely many letters, and suppose that equality
of the elements of two words is a primitive recursive predicate. Words `t i` for the simple elements
other than `1` and `Δ` describe a left-canonical form by an integer and a list of indices.

* `primrecRel_isLeftCanonicalForm`: whether such data describe the left-canonical form of the
  element of a word is primitive recursive.
* `exists_primrec_form`: the left-canonical form is a primitive recursive function of the word. It
  is found by a bounded search, because the infimum and the supremum are bounded by a multiple of
  the length of the word (`exists_abs_le`).
* `primrec_inf`, `primrec_sup`, `exists_primrec_cycling`, `exists_primrec_decycling`: the infimum,
  the supremum, the cycling and the decycling are read off the left-canonical form.
-/

namespace SharedLemmas.BraidConjugacy

open Garside Garside.Summit FreeGroup Primrec

variable {G : Type*} [Group G] {S : Set G} {Δ : G} {ℓ : G → ℤ} {ι : Type*} {φ : FreeGroup ι →* G}

/-- Every element is the element of a word. -/
theorem exists_word (hφ : Function.Surjective φ) (g : G) :
    ∃ w : List (ι × Bool), φ (FreeGroup.mk w) = g := by
  obtain ⟨x, rfl⟩ := hφ g
  obtain ⟨w, rfl⟩ := Quot.exists_rep x
  exact ⟨w, rfl⟩

/-- A finite table of words represents the simple elements other than `1` and `Δ`. -/
theorem exists_simple_words (h : Hyp S Δ ℓ) (hφ : Function.Surjective φ) :
    ∃ (N : ℕ) (t : Fin N → List (ι × Bool)), Set.range (fun i => φ (FreeGroup.mk (t i))) =
      {A : G | A ∈ simples S Δ ∧ A ≠ 1 ∧ A ≠ Δ} := by
  have : Finite {A : G | A ∈ simples S Δ ∧ A ≠ 1 ∧ A ≠ Δ} :=
    (h.finite_simples.subset fun A hA => hA.1).to_subtype
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin {A : G | A ∈ simples S Δ ∧ A ≠ 1 ∧ A ≠ Δ}
  choose t ht using exists_word (φ := φ) hφ
  refine ⟨N, fun i => t (e.symm i), ?_⟩
  simp only [ht]
  exact (e.symm.surjective.range_comp Subtype.val).trans Subtype.range_val

/-- The element of a concatenation of words is the product of their elements. -/
theorem hom_mk_flatMap {α : Type*} (t : α → List (ι × Bool)) (l : List α) :
    φ (FreeGroup.mk (l.flatMap t)) = (l.map fun i => φ (FreeGroup.mk (t i))).prod := by
  induction l with
  | nil => exact hom_mk_nil φ
  | cons i l ih => rw [List.flatMap_cons, hom_mk_append, ih, List.map_cons, List.prod_cons]

/-- The infimum is superadditive. -/
theorem inf_add_inf_le (h : Hyp S Δ ℓ) (x y : G) : inf S Δ x + inf S Δ y ≤ inf S Δ (x * y) := by
  rw [h.le_inf_iff]
  have e : (Δ ^ (inf S Δ x + inf S Δ y))⁻¹ * (x * y) =
      (Δ ^ inf S Δ y)⁻¹ * ((Δ ^ inf S Δ x)⁻¹ * x) * Δ ^ inf S Δ y * ((Δ ^ inf S Δ y)⁻¹ * y) := by
    rw [zpow_add]
    group
  rw [e]
  exact Submonoid.mul_mem _ (h.isGarside.conj_zpow_mem _ (h.inf_mem x)) (h.inf_mem y)

variable (φ) in
/-- The infimum and the supremum of the element of a word are bounded by a multiple of the length
of the word. -/
theorem exists_abs_le [Finite ι] (h : Hyp S Δ ℓ) : ∃ C : ℕ, ∀ w : List (ι × Bool),
    -((C * w.length : ℕ) : ℤ) ≤ inf S Δ (φ (FreeGroup.mk w)) ∧
      sup S Δ (φ (FreeGroup.mk w)) ≤ (C * w.length : ℕ) := by
  obtain ⟨c, hc⟩ := Finite.exists_le fun x : ι × Bool => -inf S Δ (φ (FreeGroup.mk [x]))
  have key : ∀ w : List (ι × Bool),
      -((c.toNat * w.length : ℕ) : ℤ) ≤ inf S Δ (φ (FreeGroup.mk w)) := fun w => by
    induction w with
    | nil =>
      rw [hom_mk_nil, h.le_inf_iff]
      simp
    | cons x w ih =>
      have h₁ := inf_add_inf_le h (φ (FreeGroup.mk [x])) (φ (FreeGroup.mk w))
      rw [← hom_mk_append, List.singleton_append] at h₁
      have h₂ := (hc x).trans (Int.self_le_toNat c)
      rw [List.length_cons, Nat.mul_succ]
      push_cast at ih h₂ ⊢
      linarith
  refine ⟨c.toNat, fun w => ⟨key w, ?_⟩⟩
  have := key (invRev w)
  rw [hom_mk_invRev, invRev_length] at this
  rw [sup_eq_neg_inf_inv h]
  linarith

variable {N : ℕ} {t : Fin N → List (ι × Bool)} [Primcodable ι]

/-- Whether an integer and a list of indices describe the left-canonical form of the element of a
word is primitive recursive. -/
theorem primrecRel_isLeftCanonicalForm
    (heq : PrimrecPred fun p : List (ι × Bool) × List (ι × Bool) =>
      φ (FreeGroup.mk p.1) = φ (FreeGroup.mk p.2))
    (ht : Set.range (fun i => φ (FreeGroup.mk (t i))) =
      {A : G | A ∈ simples S Δ ∧ A ≠ 1 ∧ A ≠ Δ})
    {d : List (ι × Bool)} (hd : φ (FreeGroup.mk d) = Δ) :
    PrimrecRel fun (w : List (ι × Bool)) (p : ℤ × List (Fin N)) =>
      IsLeftCanonicalForm S Δ (φ (FreeGroup.mk w)) p.1
        (p.2.map fun i => φ (FreeGroup.mk (t i))) := by
  have hword : Primrec fun p : ℤ × List (Fin N) => zpowWord d p.1 ++ p.2.flatMap t :=
    list_append.comp ((primrec_zpowWord d).comp fst)
      (list_flatMap snd ((dom_finite t).comp snd).to₂)
  refine (((primrecPred_isChain fun i j : Fin N =>
    IsLeftWeighted S Δ (φ (FreeGroup.mk (t i))) (φ (FreeGroup.mk (t j)))).comp (snd.comp snd)).and
      (heq.comp (Primrec.pair fst (hword.comp snd)))).of_eq fun q => ?_
  rw [hom_mk_append, hom_mk_zpowWord, hd, hom_mk_flatMap, ← List.isChain_map]
  refine ⟨fun hq => ⟨fun A hA => ?_, hq⟩, fun hq => hq.2⟩
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hA
  exact ht.subset ⟨i, rfl⟩

/-- **The left-canonical form is a primitive recursive function of the word.** -/
theorem exists_primrec_form [Finite ι] (h : Hyp S Δ ℓ)
    (heq : PrimrecPred fun p : List (ι × Bool) × List (ι × Bool) =>
      φ (FreeGroup.mk p.1) = φ (FreeGroup.mk p.2))
    (ht : Set.range (fun i => φ (FreeGroup.mk (t i))) =
      {A : G | A ∈ simples S Δ ∧ A ≠ 1 ∧ A ≠ Δ})
    {d : List (ι × Bool)} (hd : φ (FreeGroup.mk d) = Δ) :
    ∃ f : List (ι × Bool) → ℤ × List (Fin N), Primrec f ∧
      ∀ w, IsLeftCanonicalForm S Δ (φ (FreeGroup.mk w)) (f w).1
        ((f w).2.map fun i => φ (FreeGroup.mk (t i))) := by
  obtain ⟨C, hC⟩ := exists_abs_le φ h
  have hlen : Primrec fun w : List (ι × Bool) => C * w.length := nat_mul.comp (const C) list_length
  -- the exponents from `-k` to `k` and the lists of at most `2 * k` indices, for `k = C * w.length`
  have hL : Primrec fun w : List (ι × Bool) => (List.range (2 * (C * w.length) + 1)).flatMap
      fun m : ℕ => (BoundedSearch.wordsLE (List.finRange N) (2 * (C * w.length))).map
        fun l => ((m : ℤ) - (C * w.length : ℕ), l) := by
    have h2 := nat_mul.comp (const 2) hlen
    exact list_flatMap (list_range.comp (succ.comp h2)) (list_map
      ((BoundedSearch.primrec_wordsLE _).comp (h2.comp fst))
      (Primrec.pair (int_natCast_sub.comp (snd.comp fst) (hlen.comp (fst.comp fst))) snd).to₂).to₂
  obtain ⟨f, hf, hfs⟩ := BoundedSearch.exists_primrec_choice
    (primrecRel_isLeftCanonicalForm heq ht hd) hL fun w => by
      obtain ⟨⟨u, l⟩, hW, -⟩ := h.existsUnique_isLeftCanonicalForm (φ (FreeGroup.mk w))
      obtain ⟨l', rfl⟩ : l ∈ Set.range (List.map fun i => φ (FreeGroup.mk (t i))) := by
        rw [Set.range_list_map, ht]
        exact hW.1
      refine ⟨(u, l'), ?_, hW⟩
      have hb := hC w
      rw [h.inf_eq_of_isLeftCanonicalForm hW, h.sup_eq_of_isLeftCanonicalForm hW,
        List.length_map] at hb
      generalize C * w.length = k at hb ⊢
      refine List.mem_flatMap.2 ⟨(u + k).toNat, List.mem_range.2 (by omega), List.mem_map.2
        ⟨l', BoundedSearch.mem_wordsLE.2 ⟨by omega, fun i _ => List.mem_finRange i⟩, ?_⟩⟩
      rw [Prod.mk.injEq]
      exact ⟨by omega, rfl⟩
  exact ⟨f, hf, fun w => (hfs w).2⟩

/-- **The infimum is a primitive recursive function of the word.** -/
theorem primrec_inf [Finite ι] (h : Hyp S Δ ℓ) (hφ : Function.Surjective φ)
    (heq : PrimrecPred fun p : List (ι × Bool) × List (ι × Bool) =>
      φ (FreeGroup.mk p.1) = φ (FreeGroup.mk p.2)) :
    Primrec fun w : List (ι × Bool) => inf S Δ (φ (FreeGroup.mk w)) := by
  obtain ⟨N, t, ht⟩ := exists_simple_words h hφ
  obtain ⟨d, hd⟩ := exists_word hφ Δ
  obtain ⟨f, hf, hfs⟩ := exists_primrec_form h heq ht hd
  exact (fst.comp hf).of_eq fun w => (h.inf_eq_of_isLeftCanonicalForm (hfs w)).symm

/-- **The supremum is a primitive recursive function of the word.** -/
theorem primrec_sup [Finite ι] (h : Hyp S Δ ℓ) (hφ : Function.Surjective φ)
    (heq : PrimrecPred fun p : List (ι × Bool) × List (ι × Bool) =>
      φ (FreeGroup.mk p.1) = φ (FreeGroup.mk p.2)) :
    Primrec fun w : List (ι × Bool) => sup S Δ (φ (FreeGroup.mk w)) :=
  (int_neg.comp ((primrec_inf h hφ heq).comp primrec_invRev)).of_eq fun w => by
    rw [hom_mk_invRev, sup_eq_neg_inf_inv h]

/-- **The cycling is a primitive recursive function on words**: the exponent and the first factor of
the left-canonical form give the conjugating element. -/
theorem exists_primrec_cycling [Finite ι] (h : Hyp S Δ ℓ) (hφ : Function.Surjective φ)
    (heq : PrimrecPred fun p : List (ι × Bool) × List (ι × Bool) =>
      φ (FreeGroup.mk p.1) = φ (FreeGroup.mk p.2)) :
    ∃ c : List (ι × Bool) → List (ι × Bool), Primrec c ∧
      ∀ w, IsCycling S Δ (φ (FreeGroup.mk w)) (φ (FreeGroup.mk (c w))) := by
  obtain ⟨N, t, ht⟩ := exists_simple_words h hφ
  obtain ⟨d, hd⟩ := exists_word hφ Δ
  obtain ⟨f, hf, hfs⟩ := exists_primrec_form h heq ht hd
  have hz : Primrec fun q : List (ι × Bool) × Fin N => zpowWord d (f q.1).1 :=
    (primrec_zpowWord d).comp (fst.comp (hf.comp fst))
  have hT := list_append.comp hz
    (list_append.comp ((dom_finite t).comp snd) (primrec_invRev.comp hz))
  refine ⟨_, option_casesOn (list_head?.comp (snd.comp hf)) Primrec.id
    (list_append.comp (primrec_invRev.comp hT) (list_append.comp fst hT)).to₂, fun w => ?_⟩
  have hw := hfs w
  dsimp only [id]
  generalize f w = p at hw ⊢
  obtain ⟨u, _ | ⟨i, l⟩⟩ := p
  · exact Or.inl ⟨u, hw, rfl⟩
  · refine Or.inr ⟨u, _, _, hw, ?_⟩
    simp only [List.head?_cons, hom_mk_append, hom_mk_invRev, hom_mk_zpowWord, hd, mul_assoc]

/-- **The decycling is a primitive recursive function on words**, by its duality with the
cycling. -/
theorem exists_primrec_decycling [Finite ι] (h : Hyp S Δ ℓ) (hφ : Function.Surjective φ)
    (heq : PrimrecPred fun p : List (ι × Bool) × List (ι × Bool) =>
      φ (FreeGroup.mk p.1) = φ (FreeGroup.mk p.2)) :
    ∃ c : List (ι × Bool) → List (ι × Bool), Primrec c ∧
      ∀ w, IsDecycling S Δ (φ (FreeGroup.mk w)) (φ (FreeGroup.mk (c w))) := by
  obtain ⟨d, hd⟩ := exists_word hφ Δ
  obtain ⟨c, hc, hcs⟩ := exists_primrec_cycling h hφ heq
  refine ⟨fun w => d ++ (invRev (c (invRev w)) ++ invRev d), list_append.comp (const d)
    (list_append.comp (primrec_invRev.comp (hc.comp primrec_invRev)) (const (invRev d))),
    fun w => ?_⟩
  obtain ⟨D, hD, -⟩ := existsUnique_isDecycling h (φ (FreeGroup.mk w))
  have h₁ := hcs (invRev w)
  rw [hom_mk_invRev] at h₁
  have h₂ := (existsUnique_isCycling h _).unique h₁ (isCycling_inv_of_isDecycling h hD)
  have h₃ : φ (FreeGroup.mk (d ++ (invRev (c (invRev w)) ++ invRev d))) = D := by
    rw [hom_mk_append, hom_mk_append, hom_mk_invRev, hom_mk_invRev, h₂, hd]
    group
  rwa [h₃]

end SharedLemmas.BraidConjugacy
