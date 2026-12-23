import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.WordTerms

/-!
# The differential of a word and its first letter

The terms of the complex of a word are products of the terms for the first letter and the terms for
the other letters. So the differential of the word comes from those of these two parts.

## Main results

* `WebsterWilliamson.IsWordTerms.levelDiff_cons`: the differential of the word.
-/

open Soergel Soergel.Singular Soergel.GradedBimoduleComplex Braid Braid.BraidGroup

noncomputable section

namespace WebsterWilliamson

variable {n N : ℕ} {μ : Fin n → ℕ} {l : Fin (n - 1) × Bool} {w : List (Fin (n - 1) × Bool)}

namespace Levels

variable {i j : Fin (min (μ (lo n l.1)) (μ (hi n l.1)) + 1)} {I J : Levels (μ ∘ adjSwap n l.1) w}

theorem sum_cons {M : Type*} [AddCommMonoid M] (g : Levels μ (l :: w) → M) :
    ∑ I, g I = ∑ i, ∑ I, g (cons i I) := by
  rw [← Fintype.sum_prod_type']
  exact ((Fin.consEquiv fun t ↦ Fin (maxLevel μ (l :: w) t + 1)).sum_comp g).symm

theorem exists_cons (I : Levels μ (l :: w)) : ∃ i J, I = cons i J :=
  ⟨I 0, I.tail, (Fin.cons_self_tail I).symm⟩

theorem isNext_zero_iff : IsNext (w := l :: w) (0 : Fin (w.length + 1)) (cons i I) (cons j J) ↔
    (j : ℕ) = i + 1 ∧ I = J := by
  refine and_congr .rfl ⟨fun h ↦ funext fun s ↦ Fin.ext (h s.succ (Fin.succ_ne_zero s)).symm, ?_⟩
  rintro rfl s hs
  obtain ⟨s, rfl⟩ := Fin.exists_succ_eq.2 hs
  rfl

theorem isNext_succ_iff {s : Fin w.length} :
    IsNext (w := l :: w) s.succ (cons i I) (cons j J) ↔ i = j ∧ I.IsNext s J := by
  refine ⟨fun h ↦ ⟨Fin.ext (h.2 (0 : Fin (w.length + 1)) (Fin.succ_ne_zero s).symm).symm, h.1,
    fun r hr ↦ h.2 r.succ ((Fin.succ_injective _).ne hr)⟩, ?_⟩
  rintro ⟨rfl, h, h'⟩
  refine ⟨h, fun r hr ↦ ?_⟩
  obtain rfl | ⟨r, rfl⟩ := (r : Fin (w.length + 1)).eq_zero_or_eq_succ
  · rfl
  · exact h' r fun h ↦ hr (h ▸ rfl)

theorem isStep_succ_iff {s : Fin w.length} :
    IsStep (w := l :: w) s.succ (cons i I) (cons j J) ↔ i = j ∧ I.IsStep s J := by
  have e : (l :: w)[s.succ] = w[s] := rfl
  rw [IsStep, IsStep, e]
  split_ifs
  · rw [isNext_succ_iff, eq_comm]
  · exact isNext_succ_iff

end Levels

variable {k : Type} [CommRing k]

theorem levelDiff_apply {X : Levels μ w → Type*} [∀ I, AddCommGroup (X I)] [∀ I, Module k (X I)]
    (f : Fin w.length → ∀ I J, X I →ₗ[k] X J) (u : ∀ I, X I) (J : Levels μ w) :
    levelDiff f u J = ∑ I, ∑ t, (-1 : k) ^ (∑ s ∈ Finset.Iio t, (I s : ℕ)) • f t I J (u I) := by
  simp [levelDiff]

theorem sum_Iio_succ {M : Type*} [AddCommMonoid M] {m : ℕ} (g : Fin (m + 1) → M) (s : Fin m) :
    ∑ r ∈ Finset.Iio s.succ, g r = g 0 + ∑ r ∈ Finset.Iio s, g r.succ := by
  have h {m : ℕ} (a : Fin m) : Finset.Iio a = Finset.univ.filter (· < a) := by ext; simp
  rw [h, h, Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succ, if_pos s.succ_pos]
  simp

section Cons

open levelWeb

variable [IsDomain k] (hN : ∑ a, μ a = N) {V : Levels μ (l :: w) → Type} [∀ I, CommRing (V I)]
  [∀ I, Algebra k (V I)] {φ : ∀ I, (levelWeb N μ (l :: w) I).ring k →ₐ[k] V I}
  {f : Fin (w.length + 1) → ∀ I J, V I →ₗ[k] V J}
  (hf : ∀ t I J, I.IsStep (w := l :: w) t J → IsLetterMap (w := l :: w) t (φ I) (φ J) (f t I J))
  (hf' : ∀ t I J, ¬ I.IsStep (w := l :: w) t J → f t I J = 0)
  (m : (letterComplex μ l.1 k l.2).carrier)
  (j : Fin (min (μ (lo n l.1)) (μ (hi n l.1)) + 1)) (J : Levels (μ ∘ adjSwap n l.1) w)

include hf hf'

/-- The differential of the first letter. -/
theorem sum_first (y : ∀ I : Levels (μ ∘ adjSwap n l.1) w, (levelWeb N _ w I).ring k) :
    ∑ i, ∑ I, f 0 (.cons i I) (.cons j J) (φ (.cons i I)
      (fromFirst k hN i I (letterTerms k μ l.1 l.2 m i) * fromRest k i I (y I))) =
        φ (.cons j J) (fromFirst k hN j J (letterTerms k μ l.1 l.2
          ((letterComplex μ l.1 k l.2).d m) j) * fromRest k j J (y J)) := by
  have h₀ {i I} (h : ¬ (Levels.cons i I).IsStep (w := l :: w) (0 : Fin (w.length + 1))
      (.cons j J)) (u) : f 0 (.cons i I) (.cons j J) u = 0 := LinearMap.congr_fun (hf' _ _ _ h) u
  have h₁ (i₁) (h : ∀ i I, (Levels.cons i I).IsStep (w := l :: w) (0 : Fin (w.length + 1))
      (.cons j J) → i = i₁ ∧ I = J) (g : ∀ i I, V (.cons i I)) :
      ∑ i, ∑ I, f 0 (.cons i I) (.cons j J) (g i I) =
        f 0 (.cons i₁ J) (.cons j J) (g i₁ J) := by
    rw [Finset.sum_eq_single i₁, Finset.sum_eq_single J]
    · exact fun I _ hI ↦ h₀ (fun h' ↦ hI (h _ _ h').2) _
    · simp
    · exact fun i _ hi ↦ Finset.sum_eq_zero fun I _ ↦ h₀ (fun h' ↦ hi (h _ _ h').1) _
    · simp
  have h₂ (h : letterTerms k μ l.1 l.2 ((letterComplex μ l.1 k l.2).d m) j = 0)
      (h' : ∀ i I, ¬ (Levels.cons i I).IsStep (w := l :: w) (0 : Fin (w.length + 1)) (.cons j J))
      (g : ∀ i I, V (.cons i I)) : ∑ i, ∑ I, f 0 (.cons i I) (.cons j J) (g i I) =
        φ (.cons j J) (fromFirst k hN j J (letterTerms k μ l.1 l.2
          ((letterComplex μ l.1 k l.2).d m) j) * fromRest k j J (y J)) := by
    rw [h, map_zero, zero_mul, map_zero]
    exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun I _ ↦ h₀ (h' i I) _
  obtain ⟨r, e⟩ := l
  cases e with
  | false =>
    have hs (i I) : (Levels.cons i I).IsStep (w := (r, false) :: w) (0 : Fin (w.length + 1))
      (.cons j J) ↔ (j : ℕ) = i + 1 ∧ I = J := Levels.isNext_zero_iff
    obtain rfl | ⟨j, rfl⟩ := j.eq_zero_or_eq_succ
    · exact h₂ (crossingTerms_negativeD_zero m) (fun i I h ↦ by simpa using ((hs i I).1 h).1) _
    · refine (h₁ j.castSucc (fun i I h ↦ ?_) _).trans ?_
      · obtain ⟨h', rfl⟩ := (hs i I).1 h
        exact ⟨Fin.ext (Nat.succ_injective h').symm, rfl⟩
      · refine ((hf _ _ _ ((hs j.castSucc J).2 ⟨rfl, rfl⟩)).apply_up hN j rfl _ _).trans ?_
        exact congrArg (fun z ↦ φ (.cons j.succ J) (fromFirst k hN j.succ J z *
          fromRest k j.succ J (y J))) (crossingTerms_negativeD_succ m j).symm
  | true =>
    have hs (i I) : (Levels.cons i I).IsStep (w := (r, true) :: w) (0 : Fin (w.length + 1))
      (.cons j J) ↔ (i : ℕ) = j + 1 ∧ J = I := Levels.isNext_zero_iff
    obtain ⟨j, rfl⟩ | rfl := j.eq_castSucc_or_eq_last
    · refine (h₁ j.succ (fun i I h ↦ ?_) _).trans ?_
      · obtain ⟨h', rfl⟩ := (hs i I).1 h
        exact ⟨Fin.ext h', rfl⟩
      · refine ((hf _ _ _ ((hs j.succ J).2 ⟨rfl, rfl⟩)).apply_down hN j rfl _ _).trans ?_
        exact congrArg (fun z ↦ φ (.cons j.castSucc J) (fromFirst k hN j.castSucc J z *
          fromRest k j.castSucc J (y J))) (crossingTerms_positiveD_castSucc m j).symm
    · refine h₂ (crossingTerms_positiveD_last m) (fun i I h ↦ ?_) _
      have h' := ((hs i I).1 h).1
      have := i.2
      rw [Fin.val_last] at h'
      omega

/-- The differentials of the other letters. -/
theorem sum_rest {e : (braidComplex k (μ ∘ adjSwap n l.1) w).carrier ≃ₗ[k]
      ∀ I, (levelWeb N (μ ∘ adjSwap n l.1) w I).ring k}
    (he : IsWordTerms (sum_adjSwap μ hN l.1) e)
    (m' : (braidComplex k (μ ∘ adjSwap n l.1) w).carrier) :
    ∑ i : Fin (min (μ (lo n l.1)) (μ (hi n l.1)) + 1), ∑ I : Levels (μ ∘ adjSwap n l.1) w,
      ∑ s : Fin w.length, (-1 : k) ^ ((i : ℕ) + ∑ r ∈ Finset.Iio s, (I r : ℕ)) •
        f s.succ (.cons i I) (.cons j J) (φ (.cons i I)
          (fromFirst k hN i I (letterTerms k μ l.1 l.2 m i) * fromRest k i I (e m' I))) =
            φ (.cons j J) (fromFirst k hN j J (letterTerms k μ l.1 l.2
              ((letterComplex μ l.1 k l.2).sign m) j) *
                fromRest k j J (e ((braidComplex k _ w).d m') J)) := by
  have h₀ {i I J} {s : Fin w.length} (h : i ≠ j ∨ ¬ I.IsStep s J) :
      f s.succ (.cons i I) (.cons j J) = 0 := hf' _ _ _ fun h' ↦ by
    rw [Levels.isStep_succ_iff] at h'
    tauto
  have h₁ := he.levelDiff_apply (V := fun I ↦ V (.cons j I))
    (φ := fun I ↦ (φ (.cons j I)).comp (fromRest k j I))
    (f := fun s I J ↦ f s.succ (.cons j I) (.cons j J))
    (fun s I J h ↦ (hf _ _ _ (Levels.isStep_succ_iff.2 ⟨rfl, h⟩)).comp_fromRest)
    (fun s I J h ↦ h₀ (.inr h)) m' J
  rw [levelDiff_apply] at h₁
  rw [Finset.sum_eq_single j]
  · have h₂ (I) (s : Fin w.length) (c : ℕ) : (-1 : k) ^ ((j : ℕ) + c) •
        f s.succ (.cons j I) (.cons j J) (φ (.cons j I)
          (fromFirst k hN j I (letterTerms k μ l.1 l.2 m j) * fromRest k j I (e m' I))) =
        φ (.cons j J) (fromFirst k hN j J ((-1 : k) ^ (j : ℕ) • letterTerms k μ l.1 l.2 m j)) *
          ((-1 : k) ^ c • f s.succ (.cons j I) (.cons j J)
            (φ (.cons j I) (fromRest k j I (e m' I)))) := by
      by_cases h : I.IsStep s J
      · have := (hf _ _ _ (Levels.isStep_succ_iff.2 ⟨rfl, h⟩)).fromFirst_mem hN
          (letterTerms k μ l.1 l.2 m j) (φ (.cons j I) (fromRest k j I (e m' I)))
        refine (congrArg ((-1 : k) ^ ((j : ℕ) + c) • f s.succ (.cons j I) (.cons j J) ·)
          (map_mul (φ (.cons j I)) _ _)).trans ((congrArg _ this).trans ?_)
        rw [map_smul, map_smul, smul_mul_assoc, mul_smul_comm, smul_smul, pow_add]
      · rw [h₀ (.inr h), LinearMap.zero_apply, LinearMap.zero_apply, smul_zero, smul_zero,
          mul_zero]
    simp only [h₂, ← Finset.mul_sum]
    rw [letterTerms_sign, map_mul (φ (.cons j J))]
    exact congrArg (_ * ·) h₁
  · exact fun i _ hi ↦ Finset.sum_eq_zero fun I _ ↦ Finset.sum_eq_zero fun s _ ↦ by
      rw [h₀ (.inl hi), LinearMap.zero_apply, smul_zero]
  · simp

/-- The differential of the word. -/
theorem levelDiff_cons {e : (braidComplex k (μ ∘ adjSwap n l.1) w).carrier ≃ₗ[k]
      ∀ I, (levelWeb N (μ ∘ adjSwap n l.1) w I).ring k}
    (he : IsWordTerms (sum_adjSwap μ hN l.1) e)
    {e' : ((letterComplex μ l.1 k l.2).tensor (braidComplex k (μ ∘ adjSwap n l.1) w)).carrier ≃ₗ[k]
      ∀ I, (levelWeb N μ (l :: w) I).ring k}
    (he' : ∀ m m' i I, e' (tmul _ _ m m') (.cons i I) =
      fromFirst k hN i I (letterTerms k μ l.1 l.2 m i) * fromRest k i I (e m' I)) (m) (J) :
    levelDiff (w := l :: w) f (fun I ↦ φ I (e' m I)) J =
      φ J (e' (((letterComplex μ l.1 k l.2).tensor
        (braidComplex k (μ ∘ adjSwap n l.1) w)).d m) J) := by
  induction m using tensor_induction with
  | tmul m m' =>
    obtain ⟨j, J, rfl⟩ := J.exists_cons
    rw [tensor_d_tmul, map_add, Pi.add_apply, map_add, he', he', ← sum_first hN hf hf',
      ← sum_rest hN hf hf' m j J he, levelDiff_apply, Levels.sum_cons, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun I _ ↦ (Fin.sum_univ_succ _).trans (congrArg₂ _ ?_ ?_)
    · rw [he']
      refine (congrArg ((-1 : k) ^ · • _) ?_).trans
        ((congrArg (· • _) (pow_zero _)).trans (one_smul k _))
      exact Finset.sum_eq_zero fun r hr ↦ (Fin.not_lt_zero r (Finset.mem_Iio.1 hr)).elim
    · refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [he']
      exact congrArg ((-1 : k) ^ · • _) (sum_Iio_succ (fun r ↦ (Levels.cons i I r : ℕ)) s)
  | add x y hx hy =>
    have h : (fun I ↦ φ I (e' (x + y) I)) = (fun I ↦ φ I (e' x I)) + fun I ↦ φ I (e' y I) :=
      funext fun I ↦ by simp
    rw [h, map_add, Pi.add_apply, hx, hy, map_add, map_add, Pi.add_apply, map_add]

end Cons

end WebsterWilliamson
