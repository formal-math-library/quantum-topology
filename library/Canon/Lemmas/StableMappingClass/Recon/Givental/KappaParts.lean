/-
The parts of positive degree of a translate are polynomials in the classes κ.
-/
import Canon.Lemmas.StableMappingClass.Recon.Assembly.Translation
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.PushPolynomial

/-!
# Translates and the classes `κ`

The part of degree `2d` of the translate of a theory of degree zero is a combination
of the products `κ_{a_1} ⋯ κ_{a_l}` with every `a_i ≥ 1` and of sum `d`; in degree two it is the
value at `T_2` times `κ_1`.

## Main definitions

* `StableMappingClass.Recon.kappaSpan M g n d`: the span of these products.

## Main results

* `StableMappingClass.Recon.degreePart_translation_mem_kappaSpan`: the parts lie there.
* `StableMappingClass.Recon.degreePart_translation_two`: the part of degree two.
-/

open DirectSum AlgebraicTopology Finset ModuliIntersectionData StableMappingClass.Moduli
open Polynomial (X)

noncomputable section

namespace StableMappingClass.Recon

variable (M : ModuliIntersectionData.{1})

/-- The span of the products of classes `κ_a`, `a ≥ 1`, with sum of the indices `d`. -/
def kappaSpan (g n d : ℕ) : Submodule ℂ (ComplexCohomology (M.space g n)) :=
  Submodule.span ℂ {x | ∃ l : List ℕ, (∀ j ∈ l, 1 ≤ j) ∧ l.sum = d ∧
    x = (l.map fun j => kappaClass M j g n).prod}

variable {M}

/-- A product of such classes times one more class is such a class. -/
theorem mul_kappaClass_mem_kappaSpan {g n d a : ℕ} (ha : 1 ≤ a)
    {x : ComplexCohomology (M.space g n)} (hx : x ∈ kappaSpan M g n d) :
    x * kappaClass M a g n ∈ kappaSpan M g n (d + a) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨l, hl, hs, rfl⟩ := hy
    exact Submodule.subset_span ⟨l ++ [a],
      fun j hj => (List.mem_append.1 hj).elim (hl j) fun h => (List.mem_singleton.1 h).symm ▸ ha,
      by simp [hs], by simp⟩
  | zero => rw [zero_mul]; exact zero_mem _
  | add y z _ _ h h' => rw [add_mul]; exact add_mem h h'
  | smul c y _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h

/-- A sum over the polynomial `X ^ a` is one class. -/
theorem kappaPoly_X_pow (g n a : ℕ) : kappaPoly M g n (X ^ a) = kappaClass M a g n := by
  rw [Polynomial.X_pow_eq_monomial, kappaPoly_monomial, one_smul]

/-- The recursion for push-forwards stays among these products. -/
theorem kappaPush_X_pow_mem_kappaSpan (g n : ℕ) : ∀ (m : ℕ) (a : Fin m → ℕ), (∀ i, 1 ≤ a i) →
    kappaPush M g n m (fun i => X ^ a i) ∈ kappaSpan M g n (∑ i, a i)
  | 0, a, _ => Submodule.subset_span ⟨[], by simp, by simp, by simp [kappaPush]⟩
  | m + 1, a, ha => by
    rw [kappaPush, Fin.sum_univ_castSucc, kappaPoly_X_pow]
    refine add_mem (mul_kappaClass_mem_kappaSpan (ha _)
      (kappaPush_X_pow_mem_kappaSpan g n m (fun i => a i.castSucc) fun i => ha _))
      (sum_mem fun i _ => ?_)
    let a' : Fin m → ℕ := Function.update (fun j => a j.castSucc) i (a i.castSucc + a (Fin.last m))
    have hW : Function.update (Fin.init fun j : Fin (m + 1) => (X : Polynomial ℂ) ^ a j) i
        (Fin.init (fun j : Fin (m + 1) => (X : Polynomial ℂ) ^ a j) i * X ^ a (Fin.last m)) =
          fun j => X ^ a' j := by
      funext j
      by_cases hj : j = i
      · subst hj; simp [a', Fin.init, pow_add]
      · simp [a', hj, Fin.init]
    have hsum : ∑ j, a' j = ∑ j : Fin m, a j.castSucc + a (Fin.last m) := by
      rw [Finset.sum_update_of_mem (Finset.mem_univ i),
        ← Finset.add_sum_erase univ (fun j => a j.castSucc) (Finset.mem_univ i),
        Finset.sdiff_singleton_eq_erase]
      ring
    rw [hW, ← hsum]
    refine kappaPush_X_pow_mem_kappaSpan g n m a' fun j => ?_
    by_cases hj : j = i
    · subst hj; simp only [a', Function.update_self]; have := ha j.castSucc; omega
    · simp only [a', Function.update_of_ne hj]; exact ha _

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {F : UnitalCohFT M V}
  (hM : M.IsDeligneMumford) (hF : PsiGluingFacts M) (hG : ForgetFacts M)
  (H : IntersectionFacts M) (pt : M.space 0 3)
  (hpush : ∀ (g n : ℕ) (h : 2 < 2 * g + n) (α : ComplexCohomology (M.space g (n + 1))),
    ∃ β, IsPushforward (M.forget h) (M.integral g (n + 1)) (M.integral g n) α β)
  {T : ℕ → V} (hT : ∀ j < 2, T j = 0) {Θ : M.ClassFamily V}
  (hΘ : M.IsTranslation T (fun g n => ⇑(F.degreeZero.omega g n)) Θ) (f : Frame F)
  {g n : ℕ}

include hM hF hG H pt hpush hT hΘ

omit hΘ in
/-- The part of a term with given forgotten points, as a combination of the recursion. -/
theorem exists_degreePart_term (h : 2 < 2 * g + n) (v : Fin n → V) {d : ℕ}
    {β : Fin (3 * g + n - 2) → ComplexCohomology (M.space g n)}
    (hβ : ∀ m : Fin (3 * g + n - 2), IsPushforward (M.forgetMany h m) (M.integral g (n + m))
        (M.integral g n) (M.translationTerm T (fun g n => ⇑(F.degreeZero.omega g n)) g n m v) (β m))
    (m : Fin (3 * g + n - 2)) :
    degreePart (M.space g n) (2 * d) (β m) =
      ∑ k : Fin (m : ℕ) → Fin (3 * g + n + m - 2),
        if (∀ j, 2 ≤ (k j : ℕ)) ∧ ∑ j, ((k j : ℕ) - 1) = d then
          f.tqftValue g (Fin.append v fun j => T (k j)) •
            kappaPush M g n m (fun j => X ^ ((k j : ℕ) - 1))
        else 0 := by
  have := H.subsingleton_zero_three
  refine H.pushforward_unique (isPushforward_degreePart H (hβ m) (2 * d)) ?_
  rw [degreePart_translationTerm]
  refine IsPushforward.sum fun k _ => ?_
  by_cases hk : ∀ j, 2 ≤ (k j : ℕ)
  · have hsum : ∑ j, (k j : ℕ) * 2 = (∑ j, ((k j : ℕ) - 1)) * 2 + 2 * (m : ℕ) := by
      have : ∀ j, (k j : ℕ) * 2 = ((k j : ℕ) - 1) * 2 + 2 := fun j => by have := hk j; omega
      simp only [this, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      omega
    by_cases hkd : ∑ j, ((k j : ℕ) - 1) = d
    · rw [if_pos (by rw [hsum, hkd]; omega), if_pos ⟨hk, hkd⟩,
        H.hasTQFTValues f g (n + (m : ℕ)) (by omega), smul_mul_assoc, one_mul]
      refine IsPushforward.smul _ ?_
      have hp : (List.ofFn fun j => M.psiClass (g := g) (Fin.natAdd n j) ^ (k j : ℕ)).prod =
          markProduct M g n (fun j => X ^ ((k j : ℕ) - 1)) := by
        refine congrArg List.prod (congrArg List.ofFn (funext fun j => ?_))
        rw [← pow_succ', map_pow, Polynomial.aeval_X]
        exact congrArg _ (by have := hk j; omega)
      rw [hp]
      exact isPushforward_markProduct hM hF hG pt hpush H.eq_zero_of_integral_mul h m _
    · rw [if_neg (by rw [hsum]; omega), if_neg fun h' => hkd h'.2]
      exact isPushforward_zero
  · obtain ⟨j, hj⟩ : ∃ j, (k j : ℕ) < 2 := by simpa using hk
    have hz : F.degreeZero.omega g (n + (m : ℕ)) (Fin.append v fun j => T (k j)) = 0 :=
      MultilinearMap.map_coord_zero _ (Fin.natAdd n j) (by rw [Fin.append_right]; exact hT _ hj)
    rw [hz, zero_mul, ite_self, if_neg fun h' => hk h'.1]
    exact isPushforward_zero

include f in
/-- **The parts are polynomials in the classes `κ`.** -/
theorem degreePart_translation_mem_kappaSpan (h : 2 < 2 * g + n) (v : Fin n → V) (d : ℕ) :
    degreePart (M.space g n) (2 * d) (Θ g n v) ∈ kappaSpan M g n d := by
  obtain ⟨β, hβ, hv⟩ := H.exists_translation_sum hT hΘ h v
  rw [hv, map_sum]
  refine sum_mem fun m _ => ?_
  rw [map_smul, exists_degreePart_term hM hF hG H pt hpush hT f h v hβ m]
  refine Submodule.smul_mem _ _ (sum_mem fun k _ => ?_)
  split_ifs with hk
  · refine Submodule.smul_mem _ _ ?_
    rw [← hk.2]
    exact kappaPush_X_pow_mem_kappaSpan g n m _ fun j => by have := hk.1 j; omega
  · exact zero_mem _

/-- **The part of degree two.** -/
theorem degreePart_translation_two (h : 2 < 2 * g + n) (hdim : 3 < 3 * g + n) (v : Fin n → V) :
    degreePart (M.space g n) 2 (Θ g n v) =
      f.tqftValue g (Fin.snoc v (T 2)) • kappaClass M 1 g n := by
  obtain ⟨β, hβ, hv⟩ := H.exists_translation_sum hT hΘ h v
  let one : Fin (3 * g + n - 2) := ⟨1, by omega⟩
  rw [hv, map_sum, Finset.sum_eq_single one]
  · have e := exists_degreePart_term hM hF hG H pt hpush hT f h v (d := 1) hβ one
    rw [mul_one] at e
    rw [map_smul, e]
    let two : Fin 1 → Fin (3 * g + n + 1 - 2) := fun _ => ⟨2, by omega⟩
    rw [Fintype.sum_eq_single two]
    · rw [if_pos ⟨fun j => le_refl 2, by simp [two]⟩]
      rw [← kappaPoly_X_pow g n 1, pow_one]
      simp [one, two, kappaPush, Fin.append_right_eq_snoc]
    · intro k hk
      refine if_neg fun h' => hk (funext fun j => Fin.ext ?_)
      have h2 := h'.1 j
      have h3 := h'.2
      rw [Fin.sum_univ_one] at h3
      rw [Subsingleton.elim (α := Fin 1) j 0] at h2 ⊢
      show (k 0 : ℕ) = 2
      omega
  · intro m _ hm
    have e := exists_degreePart_term hM hF hG H pt hpush hT f h v (d := 1) hβ m
    rw [mul_one] at e
    rw [map_smul, e]
    refine smul_eq_zero.2 (Or.inr (Finset.sum_eq_zero fun k _ => if_neg fun h' => hm (Fin.ext ?_)))
    have h2 := Finset.card_nsmul_le_sum univ (fun j => (k j : ℕ) - 1) 1 fun j _ => by
      have := h'.1 j; omega
    rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul, h'.2] at h2
    rcases Nat.eq_zero_or_pos (m : ℕ) with h0 | h0
    · exfalso
      have h3 := h'.2
      rw [Finset.sum_eq_zero fun j _ => absurd j.isLt (by omega)] at h3
      omega
    · show (m : ℕ) = 1
      omega
  · simp

end StableMappingClass.Recon
