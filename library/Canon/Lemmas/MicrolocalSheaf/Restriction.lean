/-
Restriction maps on the cohomology of sections of a complex of flasque sheaves, and their
behaviour along increasing sequences of open sets.
-/
import Canon.Lemmas.MicrolocalSheaf.Sections

/-!
# Restriction in cohomology

Injectivity and surjectivity of restriction from a larger to a smaller open set in the cohomology
of sections, and the passage to the union of an increasing sequence of open sets: a class on the
union is trivial as soon as it is trivial on each term, provided restriction is surjective one
degree lower, and compatible classes on the terms come from the union.

## Main definitions

* `TopCat.SheafComplex.ResInjective`, `TopCat.SheafComplex.ResSurjective`.

## Main results

* `TopCat.SheafComplex.isRelCoboundary_bot_of_iSup`: a class trivial on every term.
* `TopCat.SheafComplex.exists_cocycle_of_iSup`: compatible classes on the terms.
-/

universe u

open CategoryTheory Limits TopologicalSpace Opposite

noncomputable section

namespace TopCat.SheafComplex

variable {R : Type u} [Ring R] {X : TopCat.{u}}
variable {F : CochainComplex (TopCat.Sheaf (ModuleCat.{u} R) X) ℤ} {k : ℤ} {U V W : Opens X}

/-- The negative of a coboundary is a coboundary. -/
theorem IsRelCoboundary.neg {c : sec F k W} (hc : IsRelCoboundary U c) :
    IsRelCoboundary U (-c) := by
  obtain ⟨b, hb, rfl⟩ := hc
  refine ⟨-b, ?_, map_neg _ _⟩
  rw [IsRel, map_neg, show SheafComplex.res F _ b = 0 from hb, neg_zero]

/-- Sums of coboundaries are coboundaries. -/
theorem IsRelCoboundary.add {c c' : sec F k W} (hc : IsRelCoboundary U c)
    (hc' : IsRelCoboundary U c') : IsRelCoboundary U (c + c') := by
  obtain ⟨b, hb, rfl⟩ := hc
  obtain ⟨b', hb', rfl⟩ := hc'
  exact ⟨b + b', hb.add hb', map_add _ _ _⟩

/-- Restriction from `W` to `V` is injective on the cohomology of degree `k`. -/
def ResInjective (F : CochainComplex (TopCat.Sheaf (ModuleCat.{u} R) X) ℤ) (k : ℤ)
    (h : V ≤ W) : Prop :=
  ∀ c : sec F k W, IsRelCocycle ⊥ c → IsRelCoboundary ⊥ (SheafComplex.res F h c) →
    IsRelCoboundary ⊥ c

/-- Restriction from `W` to `V` is surjective on the cohomology of degree `k`. -/
def ResSurjective (F : CochainComplex (TopCat.Sheaf (ModuleCat.{u} R) X) ℤ) (k : ℤ)
    (h : V ≤ W) : Prop :=
  ∀ c : sec F k V, IsRelCocycle ⊥ c → ∃ c' : sec F k W, IsRelCocycle ⊥ c' ∧
    IsRelCoboundary ⊥ (SheafComplex.res F h c' - c)

variable {Vs : ℕ → Opens X}

/-- Consecutive compatible sections along an increasing sequence of open sets glue. -/
theorem exists_glue_of_monotone {i : ℤ} (hV : Monotone Vs) (hle : ∀ n, Vs n ≤ W)
    (hcov : W ≤ ⨆ n, Vs n) (s : ∀ n, sec F i (Vs n))
    (h : ∀ n : ℕ, SheafComplex.res F (hV n.le_succ) (s (n + 1)) = s n) :
    ∃ t : sec F i W, ∀ n, SheafComplex.res F (hle n) t = s n := by
  have hmn : ∀ m n (hmn : m ≤ n), SheafComplex.res F (hV hmn) (s n) = s m := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => exact res_self _ _
    | succ n hmn ih => rw [← res_res (hV hmn) (hV n.le_succ), h, ih]
  refine exists_glue hle hcov s fun a b => ?_
  rcases le_total a b with hab | hab
  · rw [← hmn a b hab, res_res]
  · rw [← hmn b a hab, res_res]

/-- A class on the union of an increasing sequence of open sets that is trivial on every term is
trivial, if restriction between consecutive terms is surjective one degree lower. -/
theorem isRelCoboundary_bot_of_iSup (hfl : ∀ i, (F.X i).IsFlasque) (hV : Monotone Vs)
    (hle : ∀ n, Vs n ≤ W) (hcov : W ≤ ⨆ n, Vs n)
    (hsurj : ∀ n : ℕ, ResSurjective F (k - 1) (hV n.le_succ)) {c : sec F k W}
    (h : ∀ n, IsRelCoboundary ⊥ (SheafComplex.res F (hle n) c)) : IsRelCoboundary ⊥ c := by
  have := hfl (k - 1 - 1)
  let P := fun n => {b : sec F (k - 1) (Vs n) //
    diff F (k - 1) k (Vs n) b = SheafComplex.res F (hle n) c}
  have hstep : ∀ (n : ℕ) (b : P n),
      ∃ b' : P (n + 1), SheafComplex.res F (hV n.le_succ) b'.1 = b.1 := by
    rintro n ⟨b, hb⟩
    obtain ⟨b₁, -, hb₁⟩ := h (n + 1)
    obtain ⟨z, hz, e, -, hze⟩ := hsurj n _ (isRelCocycle_sub (isRel_bot b) (isRel_bot
      (SheafComplex.res F (hV n.le_succ) b₁)) (by rw [hb, ← res_diff, hb₁, res_res]))
    obtain ⟨e', he'⟩ := res_surjective (i := k - 1 - 1) (F := F) (hV n.le_succ) e
    refine ⟨⟨b₁ + z - diff F (k - 1 - 1) (k - 1) _ e', ?_⟩, ?_⟩
    · rw [map_sub, map_add, diff_diff, sub_zero, hb₁, hz.1 k, add_zero]
    · rw [map_sub, map_add, res_diff, he', hze]
      abel
  choose next hnext using hstep
  obtain ⟨b₀, -, hb₀⟩ := h 0
  let B : ∀ n, P n := fun n => Nat.rec ⟨b₀, hb₀⟩ (fun m b => next m b) n
  obtain ⟨t, ht⟩ := exists_glue_of_monotone hV hle hcov (fun n => (B n).1) fun n => hnext n (B n)
  refine ⟨t, isRel_bot t, eq_of_cover hle hcov fun n => ?_⟩
  rw [res_diff, ht, (B n).2]

/-- Classes on the terms of an increasing sequence of open sets that agree on consecutive terms
come from a class on the union. -/
theorem exists_cocycle_of_iSup (hfl : ∀ i, (F.X i).IsFlasque) (hV : Monotone Vs)
    (hle : ∀ n, Vs n ≤ W) (hcov : W ≤ ⨆ n, Vs n) (c : ∀ n, sec F k (Vs n))
    (hc : ∀ n, IsRelCocycle ⊥ (c n))
    (h : ∀ n : ℕ, IsRelCoboundary ⊥ (SheafComplex.res F (hV n.le_succ) (c (n + 1)) - c n)) :
    ∃ t : sec F k W, IsRelCocycle ⊥ t ∧
      ∀ n, IsRelCoboundary ⊥ (SheafComplex.res F (hle n) t - c n) := by
  have := hfl (k - 1)
  let P := fun n => {z : sec F k (Vs n) // IsRelCocycle ⊥ z ∧ IsRelCoboundary ⊥ (z - c n)}
  have hstep : ∀ (n : ℕ) (z : P n),
      ∃ z' : P (n + 1), SheafComplex.res F (hV n.le_succ) z'.1 = z.1 := by
    rintro n ⟨z, hz, hzc⟩
    obtain ⟨e, -, he⟩ := (h n).add hzc.neg
    obtain ⟨e', he'⟩ := res_surjective (i := k - 1) (F := F) (hV n.le_succ) e
    refine ⟨⟨c (n + 1) - diff F (k - 1) k _ e', ⟨fun j => ?_, isRel_bot _⟩,
      -e', isRel_bot _, ?_⟩, ?_⟩
    · rw [map_sub, (hc (n + 1)).1, diff_diff, sub_zero]
    · rw [map_neg]
      abel
    · rw [map_sub, res_diff, he', he]
      abel
  choose next hnext using hstep
  let Z : ∀ n, P n := fun n =>
    Nat.rec ⟨c 0, hc 0, by rw [sub_self]; exact isRelCoboundary_zero⟩ (fun m z => next m z) n
  obtain ⟨t, ht⟩ := exists_glue_of_monotone hV hle hcov (fun n => (Z n).1) fun n => hnext n (Z n)
  refine ⟨t, ⟨fun j => eq_of_cover hle hcov fun n => ?_, isRel_bot t⟩, fun n => ?_⟩
  · rw [res_diff, ht, (Z n).2.1.1, map_zero]
  · rw [ht]
    exact (Z n).2.2

end TopCat.SheafComplex
