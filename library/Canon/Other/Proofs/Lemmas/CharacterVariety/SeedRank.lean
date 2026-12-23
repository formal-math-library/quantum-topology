import Canon.Other.Proofs.Lemmas.CharacterVariety.GenericPetals
import Canon.Other.Proofs.Lemmas.CharacterVariety.SeedKernel
import Canon.Other.Proofs.Lemmas.LinearAlgebra.BandedFamily.Limit
import Canon.Other.Proofs.Lemmas.LinearAlgebra.KernelPigeonhole
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Comb.Paths
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Comb.Tiles

/-!
# Blocks of large rank from the combs at `A = -1`

At `A = -1` a word of letters acts on the tensors of combs closed by generic rotations by the tensor
power of its image. If that image is not trivial, the kernels of the binomials in it inject into
the vectors of rows without handle, so on some cube of the lattice these binomials have rank nearly
`j` per point, and then so have the blocks of banded families tending to the letters there.

## Main results

* `Canon.CharacterVariety.exists_block_rank_seed`
-/

noncomputable section

namespace Canon.CharacterVariety

open Finset Matrix StrandShift Polynomial

variable {g : ℕ}

/-- Products of binomials at signs divide a power of `X ^ (2 * N) - 1`. -/
theorem prod_binomials_dvd {R : Type*} [Field R] (N : ℕ) : ∀ es : List ℤ,
    (es.map fun z : ℤ => (X : R[X]) ^ N - C ((-1 : R) ^ (z * (N : ℤ)))).prod ∣
      (X ^ (2 * N) - 1) ^ es.length
  | [] => by simp
  | z :: es => by
    rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    refine mul_dvd_mul ⟨X ^ N + C ((-1 : R) ^ (z * (N : ℤ))), ?_⟩ (prod_binomials_dvd N es)
    have h : ((-1 : R) ^ (z * (N : ℤ))) * (-1 : R) ^ (z * (N : ℤ)) = 1 := by
      rw [← mul_zpow, neg_one_mul, neg_neg, one_zpow]
    have h' := congrArg (C : R → R[X]) h
    rw [map_mul, map_one] at h'
    rw [pow_mul']
    linear_combination h'

/-- Some cube well inside has combs on which the binomials in a word have rank nearly `j` per
point, if the combs closed by `ρ` are independent and the image of the word has transcendental
trace. -/
theorem exists_cube_finrank {F₀ K : Type*} [Field F₀] [Field K] [Algebra ℂ K] [Algebra F₀ K]
    (hg : 2 ≤ g) (m : ℕ) (ρ : Fin g → Matrix.SpecialLinearGroup (Fin 2) K)
    (hindep : ∀ S : Set ((CombIndex g → ℤ) × Fin (m + m + 1)),
      (∀ x ∈ S, IsCombPath x.1 x.2) →
      Set.InjOn (fun x : (CombIndex g → ℤ) × Fin (m + m + 1) =>
        (petalColours x.1, combColour x.1 x.2)) S →
      LinearIndependent ℂ fun x : S => classicalCombVector ρ (m + m) x.1.1 x.1.2)
    {word : List (HandleLetter g)}
    (htr : Transcendental F₀
      (Matrix.trace (FreeGroup.lift ρ (word.map HandleLetter.freeImage).prod).1))
    {N : ℕ} (hN : 0 < N) (es : List ℤ) (w R L : ℕ) (hL : 0 < L) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : CombIndex g → ℤ,
      (∀ σ ∈ BandedFamily.cube c L, ∀ τ : CombIndex g → ℤ, (∀ u, |τ u - σ u| ≤ (R : ℤ)) →
        ∃ r, IsInterior (m + m) r w τ) ∧
      (((m + m + 1 : ℕ) : ℝ) - 1 - ε) * (L : ℝ) ^ (3 * g - 3) ≤
        Module.finrank ℂ (Submodule.span ℂ (Set.range fun v : BandedFamily.cube c L × Fin (m + m +
            1) =>
          aeval (word.map (letterAction ρ (m + m))).prod (es.map fun z : ℤ =>
              (X : ℂ[X]) ^ N - C ((-1 : ℂ) ^ (z * (N : ℤ)))).prod
            (classicalCombVector ρ (m + m) v.1 v.2))) := by
  classical
  set R' := R + word.length * m
  obtain ⟨n, 𝒞, hdvd, hin, hcount⟩ := exists_cubes hg (Even.add_self m) w L R' hL hε
  let cell : (CombIndex g → ℤ) → Finset ((CombIndex g → ℤ) × Fin (m + m + 1)) :=
    fun c => BandedFamily.cube c L ×ˢ univ
  have hself : ∀ σ : CombIndex g → ℤ, ∀ u, |σ u - σ u| ≤ (R' : ℤ) := fun σ u => by
    rw [sub_self, abs_zero]
    exact Int.natCast_nonneg _
  have hdis : (𝒞 : Set (CombIndex g → ℤ)).PairwiseDisjoint cell := fun c hc c' hc' hne => by
    refine disjoint_left.2 fun x hx hx' => hne (funext fun u => ?_)
    have h₁ := mem_Ico.1 (Fintype.mem_piFinset.1 (mem_product.1 hx).1 u)
    have h₂ := mem_Ico.1 (Fintype.mem_piFinset.1 (mem_product.1 hx').1 u)
    refine sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd (dvd_sub (hdvd c hc u) (hdvd c' hc' u)) ?_)
    rw [abs_lt]
    omega
  set S := ⋃ c ∈ 𝒞, (↑(cell c) : Set ((CombIndex g → ℤ) × Fin (m + m + 1)))
  have hS : ∀ x ∈ S, IsInterior (m + m) (2 * g * n + 2) w x.1 ∧
      ∀ i, x.1 (.inl i) + R' ≤ (n : ℤ) := fun x hx => by
    obtain ⟨c, hc, hx⟩ := Set.mem_iUnion₂.1 hx
    have hcube := (mem_product.1 hx).1
    refine ⟨(hin c hc x.1 hcube x.1 (hself x.1)).1, fun i => ?_⟩
    have h := (hin c hc x.1 hcube (Function.update x.1 (.inl i) (x.1 (.inl i) + R')) fun u =>
        ?_).2 i
    · rwa [Function.update_self] at h
    · rcases eq_or_ne u (.inl i) with rfl | hu <;> simp [*]
  let e := fun x : (CombIndex g → ℤ) × Fin (m + m + 1) => classicalCombVector ρ (m + m) x.1 x.2
  set f := aeval (word.map (letterAction ρ (m + m))).prod
    (es.map fun z : ℤ => (X : ℂ[X]) ^ N - C ((-1 : ℂ) ^ (z * (N : ℤ)))).prod
  obtain ⟨hfd, hDle⟩ := finrank_diagramRows_le (classicalPetalModel ρ 0) n (2 * g * n) le_rfl
  have hlt : (Module.finrank ℂ (diagramRows (classicalPetalModel ρ 0) n) : ℝ) <
      (1 + ε) * (L : ℝ) ^ (3 * g - 3) * 𝒞.card :=
    lt_of_le_of_lt (Nat.cast_le.2 hDle) hcount
  obtain ⟨c, hc, hrank⟩ := exists_card_sub_le_finrank_span_image 𝒞 cell hdis e
    (hindep S (fun x hx => (hS x hx).1.isCombPath hg (Even.add_self m) x.2)
      (injOn_combColour hg S fun x hx => (hS x hx).1)) f
    (axisClosure m (word.map (letterMatrix ρ)).prod) (diagramRows (classicalPetalModel ρ 0) n)
    (fun c hc x hx => by
      obtain ⟨hint, hcol⟩ := hS x (Set.mem_iUnion₂.2 ⟨c, hc, hx⟩)
      refine axisClosure_mem_diagramRows ρ (by omega) word
        (hint.isCombPath hg (Even.add_self m) x.2) fun i => ?_
      have := hint.1 i
      have := hcol i
      simp only [petalColours]
      omega)
    (fun y hy hfy hΛy => by
      refine eq_zero_of_axisClosure_eq_zero ρ htr (show 0 < 2 * N by omega) es.length ?_ ?_ hΛy
      · intro π o
        clear hfy hΛy
        induction hy using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨x, -, rfl⟩ := hy
          exact classicalCombVector_comp ρ x.1 x.2 π o
        | zero => rfl
        | add y z _ _ h h' => simp [h, h']
        | smul a y _ h => simp [h]
      · obtain ⟨q, hq⟩ := prod_binomials_dvd (R := ℂ) N es
        have h : aeval (word.map (letterAction ρ (m + m))).prod
            ((X ^ (2 * N) - 1) ^ es.length : ℂ[X]) y = 0 := by
          rw [hq, mul_comm, map_mul, Module.End.mul_apply]
          exact (congrArg _ hfy).trans (map_zero _)
        simpa using h) hlt
  refine ⟨c, fun σ hσ τ hτ => ⟨_, (hin c hc σ hσ τ fun u => (hτ u).trans ?_).1⟩, ?_⟩
  · push_cast [R']
    exact le_add_of_nonneg_right (by positivity)
  have hcard : ((cell c).card : ℝ) = ((m + m + 1 : ℕ) : ℝ) * (L : ℝ) ^ (3 * g - 3) := by
    rw [card_product, card_univ, Fintype.card_fin, BandedFamily.cube, Fintype.card_piFinset,
      prod_congr rfl fun u _ => (show (Ico (c u) (c u + L)).card = L by simp), prod_const,
      card_univ, card_combIndex hg]
    push_cast
    ring
  refine le_trans ?_ (hrank.trans (Nat.cast_le.2 (le_of_eq ?_)))
  · rw [hcard]
    linarith
  · refine congrArg (fun s : Set ((Fin (m + m) → Fin 2) → K) =>
      Module.finrank ℂ (Submodule.span ℂ s)) (Set.ext fun y => ⟨?_, ?_⟩)
    · rintro ⟨⟨x, hx⟩, rfl⟩
      exact ⟨(⟨x.1, (mem_product.1 hx).1⟩, x.2), rfl⟩
    · rintro ⟨v, rfl⟩
      exact ⟨⟨(v.1, v.2), mem_product.2 ⟨v.1.2, mem_univ _⟩⟩, rfl⟩

/-- If banded families tend at `A = -1` well inside to the letters of a word, and the combs closed
by `ρ` are independent and the image of the word has transcendental trace, the binomials in their
product have cubes with blocks of rank nearly `j` per point over the rational functions. -/
theorem exists_block_rank_of_indep {F₀ K : Type*} [Field F₀] [CommRing K] [Algebra ℂ K]
    [Algebra F₀ K] (hK : IsField K) (hg : 2 ≤ g) (m : ℕ) (ρ : Fin g →
        Matrix.SpecialLinearGroup (Fin 2) K)
    (hindep : ∀ S : Set ((CombIndex g → ℤ) × Fin (m + m + 1)),
      (∀ x ∈ S, IsCombPath x.1 x.2) →
      Set.InjOn (fun x : (CombIndex g → ℤ) × Fin (m + m + 1) =>
        (petalColours x.1, combColour x.1 x.2)) S →
      LinearIndependent ℂ fun x : S => classicalCombVector ρ (m + m) x.1.1 x.1.2)
    (letters : List (BandedFamily (CombIndex g) (Fin (m + m + 1)) × HandleLetter g))
    (hletters : ∀ p ∈ letters, ∃ w, ∀ r σ, IsInterior (m + m) r w σ →
      p.1.ActsInLimit (-1) (classicalCombVector ρ (m + m)) (letterAction ρ (m + m) p.2) σ)
    (htr : Transcendental F₀ (Matrix.trace
      (FreeGroup.lift ρ ((letters.map Prod.snd).map HandleLetter.freeImage).prod).1))
    (es : List ℤ) {N : ℕ} (hN : 0 < N) {ε : ℝ} (hε : 0 < ε) (L₀ : ℕ) :
    ∃ (σ₀ : CombIndex g → ℤ) (L : ℕ), L₀ ≤ L ∧
      (∀ σ ∈ BandedFamily.cube σ₀ L, MvPolynomial.aeval
        (BandedFamily.point (RatFunc.X : RatFunc ℂ) σ)
        (BandedFamily.binomialFamily (BandedFamily.wordFamily (letters.map Prod.fst)) N es).den ≠ 0)
            ∧
      (((m + m + 1 : ℕ) : ℝ) - 1 - ε) * (L : ℝ) ^ Fintype.card (CombIndex g) ≤
        ((BandedFamily.binomialFamily (BandedFamily.wordFamily (letters.map Prod.fst)) N es).block
          σ₀ L).rank := by
  obtain ⟨w, hw⟩ : ∃ w, ∀ p ∈ letters, ∀ r σ, IsInterior (m + m) r w σ →
      p.1.ActsInLimit (-1) (classicalCombVector ρ (m + m)) (letterAction ρ (m + m) p.2) σ := by
    clear htr
    induction letters with
    | nil => exact ⟨0, by simp⟩
    | cons q l ih =>
      obtain ⟨w₁, h₁⟩ := hletters q List.mem_cons_self
      obtain ⟨w₂, h₂⟩ := ih fun p hp => hletters p (List.mem_cons_of_mem _ hp)
      refine ⟨max w₁ w₂, fun p hp r σ hσ => ?_⟩
      rcases List.mem_cons.1 hp with rfl | hp
      exacts [h₁ r σ (hσ.mono (le_max_left _ _)), h₂ p hp r σ (hσ.mono (le_max_right _ _))]
  let _ := hK.toField
  obtain ⟨c, hin, hrank⟩ := exists_cube_finrank hg m ρ hindep htr hN es w
    ((es.length + 1) * (N + 1) * BandedFamily.wordRadius (letters.map Prod.fst)) (L₀ + 1)
    (Nat.succ_pos _) hε
  have hblock := BandedFamily.finrank_span_le_rank_block (a := (-1 : ℂ))
    (e := classicalCombVector ρ (m + m)) (neg_ne_zero.2 one_ne_zero)
    (letters.map fun p => (p.1, letterAction ρ (m + m) p.2)) N es c (L₀ + 1)
    fun p hp σ hσ τ hτ => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      simp only [List.map_map, Function.comp_def] at hτ
      obtain ⟨r, hr⟩ := hin σ hσ τ hτ
      exact hw q hq r τ hr
  have e₁ : (letters.map fun p => (p.1, letterAction ρ (m + m) p.2)).map Prod.fst =
      letters.map Prod.fst := by simp [List.map_map, Function.comp_def]
  have e₂ : (letters.map fun p => (p.1, letterAction ρ (m + m) p.2)).map Prod.snd =
      (letters.map Prod.snd).map (letterAction ρ (m + m)) := by
    simp [List.map_map, Function.comp_def]
  rw [e₁, e₂] at hblock
  refine ⟨c, L₀ + 1, L₀.le_succ, hblock.1, le_trans ?_ (Nat.cast_le.2 hblock.2)⟩
  rwa [card_combIndex hg]

/-- If banded families tend at `A = -1` well inside to the letters of a word whose image in the
free group is not trivial, the binomials in their product have cubes with blocks of rank nearly `j`
per point over the rational functions. -/
theorem exists_block_rank_seed (hg : 2 ≤ g) {j : ℕ} (hj : Even j)
    (letters : List (BandedFamily (CombIndex g) (Fin (j + 1)) × HandleLetter g))
    (hletters : ∀ p ∈ letters, ∃ w, ∀ r σ, IsInterior j r w σ →
      p.1.ActsInLimit (-1) (classicalCombVector rotationSL j) (letterAction rotationSL j p.2) σ)
    (hne : (letters.map fun p => p.2.freeImage).prod ≠ 1) (es : List ℤ) :
    ∀ N > 0, ∀ ε > 0, ∀ L₀ : ℕ, ∃ (σ₀ : CombIndex g → ℤ) (L : ℕ), L₀ ≤ L ∧
      (∀ σ ∈ BandedFamily.cube σ₀ L, MvPolynomial.aeval
        (BandedFamily.point (RatFunc.X : RatFunc ℂ) σ)
        (BandedFamily.binomialFamily (BandedFamily.wordFamily (letters.map Prod.fst)) N es).den ≠ 0)
            ∧
      (((j + 1 : ℕ) : ℝ) - 1 - ε) * (L : ℝ) ^ Fintype.card (CombIndex g) ≤
        ((BandedFamily.binomialFamily (BandedFamily.wordFamily (letters.map Prod.fst)) N es).block
          σ₀ L).rank := by
  intro N hN ε hε L₀
  obtain ⟨m, rfl⟩ := hj
  have hne' : ((letters.map Prod.snd).map HandleLetter.freeImage).prod ≠ 1 := by
    simpa [List.map_map, Function.comp_def] using hne
  exact exists_block_rank_of_indep (F₀ := RotationField (Fin g))
    (K := RatFunc (RotationField (Fin g))) (Field.toIsField _) hg m rotationSL
    (fun S hp hi => linearIndependent_petalVectors (by omega) ((-1 : ℂˣ) ^ 2) S hp hi) letters
    hletters (transcendental_trace_genericRotations hne') es hN hε L₀

end Canon.CharacterVariety

end
