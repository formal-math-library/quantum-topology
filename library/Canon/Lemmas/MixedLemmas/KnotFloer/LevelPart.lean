/-
The associated graded object of a free complex filtered by the levels of its monomials.
-/
import Canon.Lemmas.FloerAnalysis.LINK.MonomialPieces
import Canon.Lemmas.FloerAnalysis.MINUS.FilteredLaws
import Canon.Lemmas.MixedLemmas.KnotFloer.GradedRoof

/-!
# The parts of a chain by the level of its monomials

Let every monomial `U^m · x` of a free module over `F₂[U_1, …, U_n]` have a level, a rational
number.  The chains of level at most `s` modulo those of lower level are represented by the chains
all whose monomials have level exactly `s`.  So a differential that respects the levels has as its
part that keeps the levels the differential of the associated graded object.

## Main definitions

* `MixedLemmas.KnotFloer.levelPart`: the parts of a chain.

## Main results

* `MixedLemmas.KnotFloer.isGradedPart_levelPart`: they represent the quotients of the levels.
-/

open MvPolynomial FloerAnalysis.Link

namespace MixedLemmas.KnotFloer

variable {G : Type*} {n : ℕ} (deg : G → (Fin n →₀ ℕ) → ℚ)

open Classical in
/-- The parts of a chain, one for every level of its monomials. -/
noncomputable def levelPart :
    (G →₀ MvPolynomial (Fin n) (ZMod 2)) →+ (ℚ →₀ (G →₀ MvPolynomial (Fin n) (ZMod 2))) :=
  AddMonoidHom.mk' (fun c => Finsupp.onFinset
    (c.support.biUnion fun x => (c x).support.image (deg x))
    (fun s => monomialFilter (fun x m => deg x m = s) c) fun s hs => by
      by_contra h
      refine hs (Finsupp.ext fun x => MvPolynomial.ext _ _ fun m => ?_)
      rw [coeff_monomialFilter, Finsupp.coe_zero, Pi.zero_apply, coeff_zero]
      split_ifs with hm
      · by_contra hc
        refine h (Finset.mem_biUnion.2 ⟨x, Finsupp.mem_support_iff.2 fun h0 => hc (by simp [h0]),
          Finset.mem_image.2 ⟨m, mem_support_iff.2 hc, hm⟩⟩)
      · rfl) fun a b => Finsupp.ext fun s => by simp

variable {deg}

/-- The coefficients of a part are those of the monomials of its level. -/
theorem coeff_levelPart (c : G →₀ MvPolynomial (Fin n) (ZMod 2)) (s : ℚ) (x : G)
    (m : Fin n →₀ ℕ) :
    coeff m (levelPart deg c s x) = if deg x m = s then coeff m (c x) else 0 :=
  (coeff_monomialFilter _ c x m).trans (by congr)

/-- The chain of the monomials of level `s` of a chain all whose monomials have level `s`. -/
theorem levelPart_apply_of_mem {s : ℚ} {c : G →₀ MvPolynomial (Fin n) (ZMod 2)}
    (hc : c ∈ monomialSpan fun x m => deg x m = s) : levelPart deg c = Finsupp.single s c := by
  refine Finsupp.ext fun t => Finsupp.ext fun x => MvPolynomial.ext _ _ fun m => ?_
  rw [coeff_levelPart, Finsupp.single_apply]
  by_cases hm : coeff m (c x) = 0
  · split_ifs <;> simp [hm]
  · have := hc x m hm
    subst this
    split_ifs <;> simp

/-- The monomials of a part have its level. -/
theorem levelPart_mem (c : G →₀ MvPolynomial (Fin n) (ZMod 2)) (s : ℚ) :
    levelPart deg c s ∈ monomialSpan fun x m => deg x m = s := fun x m hm => by
  rw [coeff_levelPart] at hm
  by_contra h
  exact hm (if_neg h)

/-- A chain is the sum of its parts. -/
theorem sum_levelPart (c : G →₀ MvPolynomial (Fin n) (ZMod 2)) :
    (levelPart deg c).sum (fun _ => id) = c := by
  refine Finsupp.ext fun x => MvPolynomial.ext _ _ fun m => ?_
  rw [Finsupp.sum, Finsupp.finsetSum_apply, coeff_sum]
  simp only [id, coeff_levelPart]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Finsupp.notMem_support_iff] at h
    have h1 := coeff_levelPart (deg := deg) c (deg x m) x m
    rw [h, if_pos rfl, Finsupp.coe_zero, Pi.zero_apply, coeff_zero] at h1
    exact h1

/-- **The parts of a chain represent the quotients of the levels**: for a differential `d` that
differs on every level from `d₀` by chains of lower level, where `d₀` keeps the levels. -/
theorem isGradedPart_levelPart
    {d d₀ : (G →₀ MvPolynomial (Fin n) (ZMod 2)) →+ (G →₀ MvPolynomial (Fin n) (ZMod 2))}
    (hd₀ : ∀ s, ∀ c ∈ monomialSpan (fun x m => deg x m = s),
      d₀ c ∈ monomialSpan fun x m => deg x m = s)
    (hd : ∀ s, ∀ c ∈ monomialSpan (fun x m => deg x m ≤ s),
      d c - d₀ c ∈ monomialSpan fun x m => deg x m < s) :
    IsGradedPart (fun s => monomialSpan fun x m => deg x m ≤ s)
      (fun s => monomialSpan fun x m => deg x m < s) d d₀ (levelPart deg) where
  sum_eq := sum_levelPart
  part_mem c s x m hm := (levelPart_mem c s x m hm).le
  part_part c s := levelPart_apply_of_mem (levelPart_mem c s)
  part_eq_zero s c hc := Finsupp.ext fun x => MvPolynomial.ext _ _ fun m => by
    rw [coeff_levelPart, Finsupp.coe_zero, Pi.zero_apply, coeff_zero]
    split_ifs with h
    · by_contra hm
      exact (hc x m hm).ne h
    · rfl
  sub_part_mem s c hc x m hm := by
    rw [Finsupp.sub_apply, coeff_sub, coeff_levelPart] at hm
    split_ifs at hm with h
    · exact absurd (sub_self _) hm
    · exact lt_of_le_of_ne (hc x m (by simpa using hm)) h
  part_map c s := by
    conv_lhs => rw [← sum_levelPart (deg := deg) c]
    rw [Finsupp.sum, map_sum, map_sum, Finsupp.finsetSum_apply]
    simp only [id, levelPart_apply_of_mem (hd₀ _ _ (levelPart_mem c _)), Finsupp.single_apply]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [Finsupp.notMem_support_iff.1 h, map_zero]
  map_sub_map_mem := hd

/-- Multiplication by a variable that lowers the level by one shifts the parts. -/
theorem levelPart_X_smul (i : Fin n) (hi : ∀ x m, deg x (Finsupp.single i 1 + m) = deg x m - 1)
    (c : G →₀ MvPolynomial (Fin n) (ZMod 2)) (s : ℚ) :
    levelPart deg ((X i : MvPolynomial (Fin n) (ZMod 2)) • c) (s - 1) =
      (X i : MvPolynomial (Fin n) (ZMod 2)) • levelPart deg c s := by
  classical
  refine Finsupp.ext fun x => MvPolynomial.ext _ _ fun m => ?_
  rw [coeff_levelPart, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul,
    coeff_X_mul', coeff_X_mul']
  by_cases h : i ∈ m.support
  · rw [if_pos h, if_pos h, coeff_levelPart]
    have h1 : Finsupp.single i 1 + (m - Finsupp.single i 1) = m :=
      add_tsub_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2
        (Finsupp.mem_support_iff.1 h)))
    have h2 := hi x (m - Finsupp.single i 1)
    rw [h1] at h2
    simp only [h2, sub_left_inj]
  · rw [if_neg h, if_neg h, ite_self]

/-- The chains below the level `s` are those of the levels `t < s`. -/
theorem mem_monomialSpan_lt_iff {s : ℚ} {c : G →₀ MvPolynomial (Fin n) (ZMod 2)} :
    c ∈ monomialSpan (fun x m => deg x m < s) ↔
      ∃ t < s, c ∈ monomialSpan fun x m => deg x m ≤ t := by
  classical
  refine ⟨fun hc => ?_, fun ⟨t, hts, hc⟩ x m hm => (hc x m hm).trans_lt hts⟩
  set T := insert (s - 1) (c.support.biUnion fun x => (c x).support.image (deg x))
  have hT : T.Nonempty := ⟨s - 1, Finset.mem_insert_self _ _⟩
  refine ⟨T.max' hT, (Finset.max'_lt_iff _ hT).2 fun t ht => ?_, fun x m hm =>
    Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_biUnion.2
      ⟨x, Finsupp.mem_support_iff.2 fun h => hm (by simp [h]),
        Finset.mem_image_of_mem _ (mem_support_iff.2 hm)⟩))⟩
  rcases Finset.mem_insert.1 ht with rfl | ht
  · exact sub_one_lt s
  · obtain ⟨x, -, hx⟩ := Finset.mem_biUnion.1 ht
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hx
    exact hc x m (mem_support_iff.1 hm)

variable {ι : Type} [DecidableEq ι] {comp : Fin n → ι} {A : G → ι → ℚ} {j : ι}

/-- The level of a product of a monomial with powers of the variables. -/
theorem monomialLevel_add (x : G) (m m' : Fin n →₀ ℕ) :
    monomialLevel comp A x (m + m') j =
      monomialLevel comp A x m' j - ∑ i ∈ Finset.univ.filter (fun i => comp i = j), (m i : ℚ) := by
  simp only [monomialLevel, Finsupp.add_apply, Nat.cast_add, Finset.sum_add_distrib]
  ring

/-- The parts of a chain represent the quotients of the levels if this can be seen on the
generators. -/
theorem isGradedPart_of_single
    {d d₀ : (G →₀ MvPolynomial (Fin n) (ZMod 2)) →ₗ[MvPolynomial (Fin n) (ZMod 2)]
      (G →₀ MvPolynomial (Fin n) (ZMod 2))}
    (hd₀ : ∀ x y, ∀ m ∈ (d₀ (Finsupp.single x 1) y).support,
      monomialLevel comp A y m j = A x j)
    (hd : ∀ x y, ∀ m ∈ ((d - d₀) (Finsupp.single x 1) y).support,
      monomialLevel comp A y m j < A x j) :
    IsGradedPart (fun s => monomialSpan fun x m => monomialLevel comp A x m j ≤ s)
      (fun s => monomialSpan fun x m => monomialLevel comp A x m j < s) d.toAddMonoidHom
      d₀.toAddMonoidHom (levelPart fun x m => monomialLevel comp A x m j) := by
  refine isGradedPart_levelPart (fun s c hc y m hm => ?_) fun s c hc y m hm => ?_
  · obtain ⟨x, m₁, h₁, m₂, h₂, rfl⟩ :=
      FloerAnalysis.MinusLaws.exists_of_mem_support_map d₀ (mem_support_iff.2 hm)
    rw [monomialLevel_add, hd₀ x y m₂ h₂]
    exact hc x m₁ (mem_support_iff.1 h₁)
  · obtain ⟨x, m₁, h₁, m₂, h₂, rfl⟩ :=
      FloerAnalysis.MinusLaws.exists_of_mem_support_map (d - d₀) (mem_support_iff.2 hm)
    rw [monomialLevel_add]
    exact (sub_lt_sub_right (hd x y m₂ h₂) _).trans_le (hc x m₁ (mem_support_iff.1 h₁))

end MixedLemmas.KnotFloer
