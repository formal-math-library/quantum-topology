import Canon.Lemmas.SharedLemmas.Switch.BraidConjugacy.Words

/-!
# The conjugacy problem on words is decidable

Let `S`, `Δ` and `ℓ` satisfy the hypotheses `Garside.Summit.Hyp S Δ ℓ`, let `φ` be a surjective
homomorphism to the group from the free group on finitely many letters, and suppose that equality
of the elements of two words is a primitive recursive predicate. Conjugacy of the elements of two
words is recursively enumerable, because one can search for a conjugating word. So is its negation
(`rePred_not_isConj`): a finite list of words proves that `W` and `V` are not conjugate if it
represents `V`, does not represent `W`, and represents with an element each of its conjugates by
simple elements whose infimum and supremum lie within the bounds given by `W` and `V`.
-/

namespace SharedLemmas.BraidConjugacy

open Garside Garside.Summit FreeGroup Primrec

variable {G : Type*} [Group G] {S : Set G} {Δ : G} {ℓ : G → ℤ} {ι : Type*} {φ : FreeGroup ι →* G}
  [Primcodable ι] [Finite ι]

/-- **Non-conjugacy of the elements of two words is recursively enumerable.** -/
theorem rePred_not_isConj (h : Hyp S Δ ℓ) (hφ : Function.Surjective φ)
    (heq : PrimrecPred fun p : List (ι × Bool) × List (ι × Bool) =>
      φ (FreeGroup.mk p.1) = φ (FreeGroup.mk p.2)) :
    REPred fun p : List (ι × Bool) × List (ι × Bool) =>
      ¬IsConj (φ (FreeGroup.mk p.1)) (φ (FreeGroup.mk p.2)) := by
  choose wd hwd using exists_word hφ
  have hinf := primrec_inf h hφ heq
  have hsup := primrec_sup h hφ heq
  have hle : PrimrecRel ((· ≤ ·) : ℤ → ℤ → Prop) :=
    ((Primrec.eq (α := ℕ)).comp (int_toNat.comp int_sub) (const 0)).of_eq fun p => by
      rw [Int.toNat_eq_zero, sub_nonpos]
  -- the list `L` represents the element of the word `c`
  have hmem : PrimrecRel fun (L : List (List (ι × Bool))) (c : List (ι × Bool)) =>
      ∃ z ∈ L, φ (FreeGroup.mk z) = φ (FreeGroup.mk c) :=
    PrimrecRel.exists_mem_list (R := fun u v => φ (FreeGroup.mk u) = φ (FreeGroup.mk v)) heq
  -- the element of `c` respects the bounds given by those of `p.1` and `p.2`
  have hin : PrimrecRel fun (c : List (ι × Bool)) (p : List (ι × Bool) × List (ι × Bool)) =>
      min (inf S Δ (φ (FreeGroup.mk p.1))) (inf S Δ (φ (FreeGroup.mk p.2))) ≤
          inf S Δ (φ (FreeGroup.mk c)) ∧
        sup S Δ (φ (FreeGroup.mk c)) ≤
          max (sup S Δ (φ (FreeGroup.mk p.1))) (sup S Δ (φ (FreeGroup.mk p.2))) := by
    refine (((hle.comp (hinf.comp (fst.comp snd)) (hinf.comp fst)).or
      (hle.comp (hinf.comp (snd.comp snd)) (hinf.comp fst))).and
      ((hle.comp (hsup.comp fst) (hsup.comp (fst.comp snd))).or
        (hle.comp (hsup.comp fst) (hsup.comp (snd.comp snd))))).of_eq fun q => ?_
    simp only [min_le_iff, le_max_iff]
  -- the conjugates of the words of a list by words of the simple elements
  have hconj : Primrec fun L : List (List (ι × Bool)) => L.flatMap fun y =>
      (h.finite_simples.toFinset.toList.map wd).map fun x => invRev x ++ (y ++ x) :=
    list_flatMap Primrec.id (list_map (const _) (list_append.comp (primrec_invRev.comp snd)
      (list_append.comp (snd.comp fst) snd)).to₂).to₂
  have hclosed : PrimrecRel fun (c : List (ι × Bool))
      (q : (List (ι × Bool) × List (ι × Bool)) × List (List (ι × Bool))) =>
      (min (inf S Δ (φ (FreeGroup.mk q.1.1))) (inf S Δ (φ (FreeGroup.mk q.1.2))) ≤
          inf S Δ (φ (FreeGroup.mk c)) ∧
        sup S Δ (φ (FreeGroup.mk c)) ≤
          max (sup S Δ (φ (FreeGroup.mk q.1.1))) (sup S Δ (φ (FreeGroup.mk q.1.2)))) →
      ∃ z ∈ q.2, φ (FreeGroup.mk z) = φ (FreeGroup.mk c) :=
    ((hin.comp fst (fst.comp snd)).not.or (hmem.comp (snd.comp snd) fst)).of_eq fun _ =>
      imp_iff_not_or.symm
  refine (rePred_exists ((hmem.comp snd (snd.comp fst)).and ((hmem.comp snd (fst.comp fst)).not.and
    (hclosed.forall_mem_list.comp (hconj.comp snd) Primrec.id)))).of_eq fun p => ⟨?_, fun hp => ?_⟩
  · rintro ⟨L, hV, hW, hL⟩ hWV
    refine hW (mem_of_closed_of_isConj h (T := {X | ∃ z ∈ L, φ (FreeGroup.mk z) = X})
      (fun X hX t ht h₁ h₂ => ?_) hV ⟨min_le_right _ _, le_max_right _ _⟩
      ⟨min_le_left _ _, le_max_left _ _⟩ hWV.symm)
    obtain ⟨z, hz, rfl⟩ := hX
    have e : φ (FreeGroup.mk (invRev (wd t) ++ (z ++ wd t))) = t⁻¹ * φ (FreeGroup.mk z) * t := by
      rw [hom_mk_append, hom_mk_append, hom_mk_invRev, hwd, mul_assoc]
    rw [← e] at h₁ h₂ ⊢
    exact hL _ (List.mem_flatMap.2 ⟨z, hz, List.mem_map.2 ⟨wd t, List.mem_map.2 ⟨t,
      by simpa using ht, rfl⟩, rfl⟩⟩) ⟨h₁, h₂⟩
  · -- the conjugates of the second element that respect the bounds
    have hB : {X : G | IsConj (φ (FreeGroup.mk p.2)) X ∧
        min (inf S Δ (φ (FreeGroup.mk p.1))) (inf S Δ (φ (FreeGroup.mk p.2))) ≤ inf S Δ X ∧
        sup S Δ X ≤ max (sup S Δ (φ (FreeGroup.mk p.1))) (sup S Δ (φ (FreeGroup.mk p.2)))}.Finite :=
      (h.finite_between _ _).subset fun X hX => ⟨h.le_inf_iff.1 hX.2.1, h.sup_le_iff.1 hX.2.2⟩
    have hL : ∀ X, (∃ z ∈ hB.toFinset.toList.map wd, φ (FreeGroup.mk z) = X) ↔
        IsConj (φ (FreeGroup.mk p.2)) X ∧
        min (inf S Δ (φ (FreeGroup.mk p.1))) (inf S Δ (φ (FreeGroup.mk p.2))) ≤ inf S Δ X ∧
        sup S Δ X ≤ max (sup S Δ (φ (FreeGroup.mk p.1))) (sup S Δ (φ (FreeGroup.mk p.2))) :=
      fun X => by
        simp only [List.mem_map, Finset.mem_toList, Set.Finite.mem_toFinset, hwd, exists_eq_right,
          exists_exists_and_eq_and, Set.mem_ofPred_eq]
    refine ⟨hB.toFinset.toList.map wd, (hL _).2 ⟨IsConj.refl _, min_le_right _ _, le_max_right _ _⟩,
      fun hW => hp ((hL _).1 hW).1.symm, fun c hc hbound => (hL _).2 ⟨?_, hbound⟩⟩
    obtain ⟨y, hy, hc⟩ := List.mem_flatMap.1 hc
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hc
    refine ((hL _).1 ⟨y, hy, rfl⟩).1.trans (isConj_iff.2 ⟨(φ (FreeGroup.mk x))⁻¹, ?_⟩)
    rw [hom_mk_append, hom_mk_append, hom_mk_invRev, inv_inv, mul_assoc]

/-- **The conjugacy problem on words is decidable.** -/
theorem computablePred_isConj (h : Hyp S Δ ℓ) (hφ : Function.Surjective φ)
    (heq : PrimrecPred fun p : List (ι × Bool) × List (ι × Bool) =>
      φ (FreeGroup.mk p.1) = φ (FreeGroup.mk p.2)) :
    ComputablePred fun p : List (ι × Bool) × List (ι × Bool) =>
      IsConj (φ (FreeGroup.mk p.1)) (φ (FreeGroup.mk p.2)) := by
  refine ComputablePred.computable_iff_re_compl_re'.2 ⟨?_, rePred_not_isConj h hφ heq⟩
  refine (rePred_exists (heq.comp (Primrec.pair (list_append.comp snd
    (list_append.comp (fst.comp fst) (primrec_invRev.comp snd))) (snd.comp fst)))).of_eq fun p => ?_
  simp only [isConj_iff, hom_mk_append, hom_mk_invRev, ← mul_assoc]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨_, hx⟩
  · rintro ⟨g, hg⟩
    obtain ⟨x, rfl⟩ := exists_word hφ g
    exact ⟨x, hg⟩

end SharedLemmas.BraidConjugacy
