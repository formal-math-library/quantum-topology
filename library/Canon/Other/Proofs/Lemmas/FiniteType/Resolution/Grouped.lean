import Canon.Other.Proofs.FiniteType.Vassiliev
import Canon.Other.Proofs.Lemmas.FiniteType.Resolution.Partial

/-!
# Alternating sums over groups of double points

Switching whole groups of double points of a singular knot at once gives alternating sums that
vanish on the invariants of order less than the number of groups: such a sum splits into sums over
the resolutions of singular knots with one double point in each group, the others being resolved.

## Main results

* `Canon.sum_signs_eq_zero`
* `Canon.IsVassiliev.sum_grouped_eq_zero`
-/

noncomputable section

open Finset

namespace Canon

/-- An alternating sum over signs vanishes when its terms do not feel one of the signs. -/
theorem sum_signs_eq_zero {A ι : Type*} [AddCommGroup A] [Fintype ι] [DecidableEq ι]
    (f : (ι → ℤˣ) → A) (i : ι) (h : ∀ σ, σ i = 1 → f σ = f (Function.update σ i (-1))) :
    ∑ σ : ι → ℤˣ, ((∏ l, σ l : ℤˣ) : ℤ) • f σ = 0 := by
  refine sum_involution (fun σ _ => Function.update σ i (-σ i)) (fun σ _ => ?_) (fun σ _ _ h' => ?_)
    (fun σ _ => mem_univ _) fun σ _ => by simp
  · rw [prod_update_of_mem (mem_univ i), neg_mul,
      ← prod_eq_mul_prod_sdiff_singleton_of_mem (mem_univ i), Units.val_neg, neg_smul,
      ← sub_eq_add_neg, ← smul_sub]
    suffices e : f σ = f (Function.update σ i (-σ i)) by rw [← e, sub_self, smul_zero]
    rcases Int.units_eq_one_or (σ i) with hi | hi
    · rw [hi]; exact h σ hi
    · rw [hi, neg_neg]
      have e := h (Function.update σ i 1) (by simp)
      rw [Function.update_idem, ← hi, Function.update_eq_self] at e
      exact e.symm
  · have := congrFun h' i
    simp at this

/-- An invariant of order at most `k` has alternating sum zero over the resolutions that switch
more than `k` non-empty groups of double points, whatever the signs `e` that give the resolutions
with all groups unswitched; double points in no group keep their sign. -/
theorem IsVassiliev.sum_grouped_eq_zero {A : Type*} [AddCommGroup A] {v : KnotType → A} {k m : ℕ}
    (hv : IsVassiliev k v) (hm : k < m) (S : SingularKnot)
    (g : S.doublePoints → Option (Fin m)) (hg : ∀ l, ∃ p, g p = some l)
    (e : S.doublePoints → ℤˣ) (κ : (Fin m → ℤˣ) → KnotType)
    (hκ : ∀ σ, S.IsResolution (fun p => (g p).elim 1 σ * e p) (κ σ)) :
    ∑ σ : Fin m → ℤˣ, ((∏ l, σ l : ℤˣ) : ℤ) • v (κ σ) = 0 := by
  classical
  induction hn : S.numDoublePoints using Nat.strong_induction_on generalizing S κ with
  | _ n ih =>
  choose R hR using S.exists_isResolution
  let at' : (S.doublePoints → Option (Fin m)) → (S.doublePoints → ℤˣ) → (Fin m → ℤˣ) →
      S.doublePoints → ℤˣ := fun g e σ p => (g p).elim 1 σ * e p
  let T : (S.doublePoints → Option (Fin m)) → (S.doublePoints → ℤˣ) → A := fun g e =>
    ∑ σ : Fin m → ℤˣ, ((∏ l, σ l : ℤˣ) : ℤ) • v (R (at' g e σ))
  -- a double point outside the groups is resolved
  have hnone : ∀ g e, (∀ l, ∃ p, g p = some l) → (∃ x, g x = none) → T g e = 0 := by
    rintro g e hg ⟨x₀, hx₀⟩
    obtain ⟨S', hd, hres⟩ := S.exists_partialResolution x₀ (e x₀)
    have hlift : ∀ p : S'.doublePoints, (p : EuclideanSpace ℝ (Fin 3)) ∈ S.doublePoints :=
      fun p => mem_of_mem_erase (hd.subset p.2)
    refine ih S'.numDoublePoints ?_ S' (fun p => g ⟨p, hlift p⟩) (fun l => ?_)
      (fun p => e ⟨p, hlift p⟩) (fun σ => R (at' g e σ))
      (fun σ => hres (at' g e σ) _ ?_ (hR _)) rfl
    · rw [← hn, SingularKnot.numDoublePoints, hd]
      exact card_erase_lt_of_mem x₀.2
    · obtain ⟨p, hp⟩ := hg l
      have hne : p ≠ x₀ := fun h => by simp [h, hx₀] at hp
      exact ⟨⟨p, hd.symm.subset (mem_erase.2 ⟨fun h => hne (Subtype.ext h), p.2⟩)⟩, hp⟩
    · show (g x₀).elim 1 σ * e x₀ = e x₀
      rw [hx₀]
      exact one_mul _
  suffices h : T g e = 0 by
    rw [← h]
    exact sum_congr rfl fun σ _ => by rw [(hκ σ).unique (hR _)]
  by_cases hx : ∃ x, g x = none
  · exact hnone g e hg hx
  push Not at hx
  have hsome : ∀ p, ∃ l, g p = some l := fun p => Option.ne_none_iff_exists'.1 (hx p)
  choose l hl using hsome
  by_cases hinj : Function.Injective l
  · -- the groups are single double points
    let q : S.doublePoints ≃ Fin m := Equiv.ofBijective l ⟨hinj, fun j => by
      obtain ⟨p, hp⟩ := hg j
      exact ⟨p, Option.some_injective _ ((hl p).symm.trans hp)⟩⟩
    have hcard : (k : ℤ) < S.numDoublePoints := by
      have h1 : Fintype.card S.doublePoints = m := by rw [Fintype.card_congr q, Fintype.card_fin]
      rw [Fintype.card_coe] at h1
      rw [SingularKnot.numDoublePoints, h1]
      exact_mod_cast hm
    have h0 := hv S hcard R hR
    rw [SingularKnot.resolutionSum] at h0
    let F : (Fin m → ℤˣ) ≃ (S.doublePoints → ℤˣ) :=
      (q.symm.arrowCongr (Equiv.refl ℤˣ)).trans (Equiv.mulRight e)
    have hF : ∀ σ, F σ = at' g e σ := fun σ => funext fun p => by
      simp [F, at', hl p, q, Equiv.ofBijective]
    rw [← F.sum_comp] at h0
    have hp : ∀ σ : Fin m → ℤˣ, (∏ p, F σ p) = (∏ j, σ j) * ∏ p, e p := fun σ => by
      rw [hF, ← Fintype.prod_equiv q (fun p => σ (q p)) σ fun _ => rfl, ← prod_mul_distrib]
      exact prod_congr rfl fun p _ => by simp [at', hl p, q, Equiv.ofBijective]
    simp only [hp, mul_comm _ (∏ p, e p), Units.val_mul, mul_smul, ← smul_sum] at h0
    have h1 := congrArg (fun a => ((∏ p, e p : ℤˣ) : ℤ) • a) h0
    simp only [smul_smul, smul_zero, ← Units.val_mul, Int.units_mul_self, Units.val_one,
      one_smul, hF] at h1
    exact h1
  -- the group of `x` is split into `x` and the rest
  rw [Function.Injective] at hinj
  push Not at hinj
  obtain ⟨x, y, hxy, hne⟩ := hinj
  set g₁ : S.doublePoints → Option (Fin m) := fun p => if p = x then none else g p with hg₁
  set g₂ : S.doublePoints → Option (Fin m) :=
    fun p => if g p = g x ∧ p ≠ x then none else g p with hg₂
  set e₂ : S.doublePoints → ℤˣ := fun p => if g p = g x ∧ p ≠ x then -e p else e p with he₂
  have hgxy : g y = g x := by rw [hl, hl, hxy]
  have h₁ : T g₁ e = 0 := hnone _ _ (fun j => by
    obtain ⟨p, hp⟩ := hg j
    by_cases hpx : p = x
    · exact ⟨y, by rw [hg₁]; dsimp only; rw [if_neg (Ne.symm hne), hgxy, ← hpx, hp]⟩
    · exact ⟨p, by rw [hg₁]; dsimp only; rw [if_neg hpx, hp]⟩) ⟨x, by simp [hg₁]⟩
  have h₂ : T g₂ e₂ = 0 := hnone _ _ (fun j => by
    obtain ⟨p, hp⟩ := hg j
    by_cases hpx : g p = g x
    · exact ⟨x, by simp [hg₂, ← hpx, hp]⟩
    · exact ⟨p, by rw [hg₂]; dsimp only; rw [if_neg fun h => hpx h.1, hp]⟩)
    ⟨y, by simp [hg₂, hgxy, Ne.symm hne]⟩
  have key : T g e - T g₁ e - T g₂ e₂ = 0 := by
    simp only [T, ← sum_sub_distrib, ← smul_sub]
    set i := l x
    refine sum_signs_eq_zero _ i fun τ hτ => ?_
    have hgx : g x = some i := hl x
    have a1 : at' g e τ = at' g₁ e τ := funext fun p => by
      by_cases hpx : p = x <;> simp [at', hg₁, hpx, hgx, hτ]
    have a2 : at' g e (Function.update τ i (-1)) = at' g₂ e₂ (Function.update τ i (-1)) :=
      funext fun p => by
      by_cases hpx : p = x
      · simp [at', hg₂, he₂, hpx]
      · by_cases hp : g p = g x
        · simp [at', hg₂, he₂, hpx, hp, hgx]
        · simp [at', hg₂, he₂, hpx, hp]
    have a3 : at' g₂ e₂ τ = at' g₁ e (Function.update τ i (-1)) := funext fun p => by
      by_cases hpx : p = x
      · simp [at', hg₁, hg₂, he₂, hpx, hgx, hτ]
      · by_cases hp : g p = g x
        · simp [at', hg₁, hg₂, he₂, hpx, hp, hgx]
        · have hp' : g p ≠ some i := hgx ▸ hp
          obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (hx p)
          have hji : j ≠ i := fun h => hp' (h ▸ hj)
          simp [at', hg₁, hg₂, he₂, hpx, hgx, hj, hji]
    rw [← a1, ← a2, a3]
    abel
  rwa [h₁, h₂, sub_zero, sub_zero] at key

end Canon
