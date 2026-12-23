import Canon.Lemmas.Subfactor.OuterFixedPoints
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.SimpleRing.Basic

/-!
# Coordinates for a finite family of automorphisms of a simple ring

Let `σ` be a family of automorphisms of a simple ring `A` such that no nonzero element
intertwines two different members. The vectors `h ↦ σ h y`, `y` in `A`, span under left
multiplications every vector on a finite set of indices: for each `h₀` there are finitely many
`u i`, `v i` with `∑ i, u i * σ h (v i) = 1` at `h = h₀` and `0` at the other indices. This is
the Galois coordinate system from which the fixed points of an outer action are studied.

## Main results

* `SmallIndexSubfactors.exists_galoisCoordinates`
* `SmallIndexSubfactors.exists_galoisCoordinates_right`
-/

universe u v

namespace SmallIndexSubfactors

variable {A : Type u} [Ring A] {ι : Type v} (σ : ι → A ≃+* A)

/-- The left submodule of the vectors spanned by the values of the automorphisms. -/
abbrev valueSpan : Submodule A (ι → A) :=
  Submodule.span A (Set.range fun y h => σ h y)

variable {σ}

/-- The values of the automorphisms at one element lie in their span. -/
theorem value_mem (y : A) : (fun h => σ h y) ∈ valueSpan σ :=
  Submodule.subset_span ⟨y, rfl⟩

/-- The span is stable under multiplication on the right by the values at one element. -/
theorem mul_value_mem {w : ι → A} (hw : w ∈ valueSpan σ) (y : A) :
    (fun h => w h * σ h y) ∈ valueSpan σ := by
  induction hw using Submodule.span_induction with
  | mem w hw => obtain ⟨z, rfl⟩ := hw; simpa using value_mem (σ := σ) (z * y)
  | zero => convert (valueSpan σ).zero_mem using 1; ext h; simp
  | add w w' _ _ hw hw' => simpa [add_mul, Pi.add_def] using (valueSpan σ).add_mem hw hw'
  | smul a w _ hw => simpa [mul_assoc, Pi.smul_def] using (valueSpan σ).smul_mem a hw

variable [IsSimpleRing A]

/-- **Independence in the strong form.** On a finite set of indices the span of the values of
pairwise non-intertwined automorphisms contains a vector that is `1` at a given index and `0` at
the others. -/
theorem exists_mem_valueSpan (T : Finset ι)
    (hσ : ∀ h ∈ T, ∀ k ∈ T, h ≠ k → ∀ a : A, (∀ y, a * σ h y = σ k y * a) → a = 0) :
    ∀ h₀ ∈ T, ∃ w ∈ valueSpan σ, w h₀ = 1 ∧ ∀ h ∈ T, h ≠ h₀ → w h = 0 := by
  classical
  induction T using Finset.strongInduction with
  | _ T ih =>
    intro h₀ h₀T
    let I : TwoSidedIdeal A := TwoSidedIdeal.mk'
      {a | ∃ w ∈ valueSpan σ, w h₀ = a ∧ ∀ h ∈ T, h ≠ h₀ → w h = 0}
      ⟨0, (valueSpan σ).zero_mem, rfl, fun _ _ _ => rfl⟩
      (fun {a b} ⟨w, hw, hw₀, hw₁⟩ ⟨w', hw', hw₀', hw₁'⟩ =>
        ⟨w + w', (valueSpan σ).add_mem hw hw', by simp [hw₀, hw₀'],
          fun h hT hh => by simp [hw₁ h hT hh, hw₁' h hT hh]⟩)
      (fun {a} ⟨w, hw, hw₀, hw₁⟩ =>
        ⟨-w, (valueSpan σ).neg_mem hw, by simp [hw₀], fun h hT hh => by simp [hw₁ h hT hh]⟩)
      (fun {r a} ⟨w, hw, hw₀, hw₁⟩ =>
        ⟨r • w, (valueSpan σ).smul_mem r hw, by simp [hw₀],
          fun h hT hh => by simp [hw₁ h hT hh]⟩)
      (fun {a r} ⟨w, hw, hw₀, hw₁⟩ =>
        ⟨fun h => w h * σ h ((σ h₀).symm r), mul_value_mem hw _, by simp [hw₀],
          fun h hT hh => by simp [hw₁ h hT hh]⟩)
    suffices h1 : (1 : A) ∈ I by
      simpa only [I, TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq] using h1
    refine (IsSimpleRing.simple (R := A)).eq_bot_or_eq_top I |>.elim (fun hI => ?_) fun hI => by
      rw [hI]; trivial
    have ih' := ih (T.erase h₀) (Finset.erase_ssubset h₀T) fun a ha b hb =>
      hσ a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)
    choose w hw hw₀ hw₁ using ih'
    have zero_at : ∀ w' ∈ valueSpan σ, (∀ h ∈ T, h ≠ h₀ → w' h = 0) → w' h₀ = 0 :=
      fun w' h' h'' => by
        have : w' h₀ ∈ I := (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).2 ⟨w', h', rfl, h''⟩
        rwa [hI, TwoSidedIdeal.mem_bot] at this
    have hval : ∀ k (hk : k ∈ T.erase h₀), w k hk h₀ = 0 := fun k hk => by
      refine hσ h₀ h₀T k (Finset.mem_of_mem_erase hk) (Ne.symm (Finset.ne_of_mem_erase hk)) _
        fun y => ?_
      have := zero_at ((fun h => w k hk h * σ h y) - σ k y • w k hk)
        ((valueSpan σ).sub_mem (mul_value_mem (hw k hk) y)
          ((valueSpan σ).smul_mem _ (hw k hk))) fun h hT hh => ?_
      · exact sub_eq_zero.1 (by simpa using this)
      · rcases eq_or_ne h k with rfl | hhk
        · simp [hw₀ h hk]
        · simp [hw₁ k hk h (Finset.mem_erase.2 ⟨hh, hT⟩) hhk]
    refine (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).2
      ⟨(fun _ => (1 : A)) - ∑ k ∈ (T.erase h₀).attach, w k.1 k.2,
        (valueSpan σ).sub_mem (by simpa using value_mem (σ := σ) 1)
          (Submodule.sum_mem _ fun k _ => hw k.1 k.2), by simp [hval], fun h hT hh => ?_⟩
    have hmem : h ∈ T.erase h₀ := Finset.mem_erase.2 ⟨hh, hT⟩
    rw [Pi.sub_apply, Finset.sum_apply, Finset.sum_eq_single ⟨h, hmem⟩
      (fun k _ hk => hw₁ k.1 k.2 h hmem fun e => hk (Subtype.ext e.symm))
      (fun hk => absurd (Finset.mem_attach _ _) hk), hw₀ h hmem, sub_self]

/-- The same vectors, written as finite sums. -/
theorem exists_galoisCoordinates [DecidableEq ι] (T : Finset ι)
    (hσ : ∀ h ∈ T, ∀ k ∈ T, h ≠ k → ∀ a : A, (∀ y, a * σ h y = σ k y * a) → a = 0)
    {h₀ : ι} (h₀T : h₀ ∈ T) :
    ∃ (n : ℕ) (u v : Fin n → A), ∀ h ∈ T, ∑ i, u i * σ h (v i) = if h = h₀ then 1 else 0 := by
  obtain ⟨w, hw, hw₀, hw₁⟩ := exists_mem_valueSpan T hσ h₀ h₀T
  obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp (R := A)).1 hw
  refine ⟨c.support.card, fun i => c (c.support.equivFin.symm i),
    fun i => c.support.equivFin.symm i, fun h hT => ?_⟩
  have e : w h = ∑ y ∈ c.support, c y * σ h y := by
    rw [← hc, Finsupp.sum, Finset.sum_apply]; rfl
  rw [Equiv.sum_comp c.support.equivFin.symm (fun y => c y * σ h y),
    Finset.sum_coe_sort c.support (fun y => c y * σ h y), ← e]
  split_ifs with hh
  · rw [hh, hw₀]
  · exact hw₁ h hT hh

/-- For automorphisms of a ring with involution that commute with it, the coordinates with the
coefficients on the right. -/
theorem exists_galoisCoordinates_right [StarRing A] [DecidableEq ι] (T : Finset ι)
    (hstar : ∀ h y, σ h (star y) = star (σ h y))
    (hσ : ∀ h ∈ T, ∀ k ∈ T, h ≠ k → ∀ a : A, (∀ y, a * σ h y = σ k y * a) → a = 0)
    {h₀ : ι} (h₀T : h₀ ∈ T) :
    ∃ (n : ℕ) (u v : Fin n → A), ∀ h ∈ T, ∑ i, σ h (v i) * u i = if h = h₀ then 1 else 0 := by
  obtain ⟨n, u, v, huv⟩ := exists_galoisCoordinates T hσ h₀T
  refine ⟨n, fun i => star (u i), fun i => star (v i), fun h hT => ?_⟩
  have e := congrArg star (huv h hT)
  simp only [star_sum, star_mul, apply_ite star, star_one, star_zero] at e
  simpa only [hstar] using e

end SmallIndexSubfactors
