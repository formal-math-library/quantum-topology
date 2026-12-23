import Canon.Other.Proofs.Lemmas.LinearAlgebra.BandedFamily.Comp
import Canon.Other.Proofs.Lemmas.LinearAlgebra.BandedFamily.ZeroSet
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The rank of a banded operator at large roots of unity

A cube of the lattice on which the matrix of a banded operator over rational functions has rank `k`
gives, for every `ε > 0`, the lower bound `k / P ^ d * I - ε r ^ d` (`I` the number of interior
points) for the rank of an operator acting as the family at a primitive `4 r`-th root of unity,
`P` being the side of the cube plus twice the width of the band: the translates of the cube by
`P ℤ ^ d` give independent blocks, and the minor vanishes on few of them.

## Main results

* `Canon.BandedFamily.exists_minor`: the polynomial certifying the blocks;
* `Canon.BandedFamily.den_ne_zero_and_rank_translatedBlock_le_rank_block`: specialisation lowers
  the rank;
* `Canon.BandedFamily.exists_sub_le_finrank_range`: the lower bound of the rank.
-/

noncomputable section

open MvPolynomial Finset Matrix

namespace Canon.BandedFamily

universe u

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  (Q : BandedFamily ι κ) (σ₀ : ι → ℤ) (L : ℕ)

/-- The block of the translate by `b` of the cube, at the parameter `A`. -/
def translatedBlock {K : Type*} [Field K] [Algebra ℂ K] (A : K) (b : ι → ℤ) :
    Matrix (Q.cubeTargets σ₀ L × κ) (cube σ₀ L × κ) K := fun y x =>
  if ((y.1 : ι → ℤ) - (x.1 : ι → ℤ)) ∈ Q.shifts then
    Q.coeff A (b + x.1) ((y.1 : ι → ℤ) - (x.1 : ι → ℤ)) x.2 y.2
  else 0

omit [Fintype κ] [DecidableEq κ] in
/-- The block of the untranslated cube is `block`. -/
lemma translatedBlock_zero :
    Q.translatedBlock σ₀ L (RatFunc.X : RatFunc ℂ) 0 = Q.block σ₀ L := by
  funext y x
  simp [translatedBlock, block]

omit [DecidableEq κ] in
/-- The rank of a translated block is certified by one polynomial: where it does not vanish the
denominators do not either and as many columns of the block are independent. -/
lemma exists_minor {K : Type} [Field K] [Algebra ℂ K] {A₁ : K} (hA₁ : A₁ ≠ 0) (b₁ : ι → ℤ)
    (hden : ∀ σ ∈ cube σ₀ L, aeval (point A₁ (b₁ + σ)) Q.den ≠ 0) :
    ∃ (C : Fin (Q.translatedBlock σ₀ L A₁ b₁).rank → cube σ₀ L × κ)
      (G : MvPolynomial (Option ι) ℂ), aeval (point A₁ b₁) G ≠ 0 ∧
        ∀ {K' : Type} [Field K'] [Algebra ℂ K'] (A : K'), A ≠ 0 → ∀ b : ι → ℤ,
          aeval (point A b) G ≠ 0 → (∀ σ ∈ cube σ₀ L, aeval (point A (b + σ)) Q.den ≠ 0) ∧
            LinearIndependent K' fun j => (Q.translatedBlock σ₀ L A b).col (C j) := by
  classical
  set k := ((Q.translatedBlock σ₀ L A₁ b₁)).rank with hk
  set T : cube σ₀ L → MvPolynomial (Option ι) ℂ := fun u => Q.shifted (u : ι → ℤ) Q.den with hT
  set Nm : Matrix (Q.cubeTargets σ₀ L × κ) (cube σ₀ L × κ) (MvPolynomial (Option ι) ℂ) :=
    fun y x => if ((y.1 : ι → ℤ) - (x.1 : ι → ℤ)) ∈ Q.shifts then
      Q.shifted (x.1 : ι → ℤ) (Q.num ((y.1 : ι → ℤ) - (x.1 : ι → ℤ)) x.2 y.2) else 0 with hNm
  -- columns of the block
  obtain ⟨κ', a, ha, hspan, hli⟩ :=
    exists_linearIndependent' K ((Q.translatedBlock σ₀ L A₁ b₁)).col
  have : Fintype κ' := Fintype.ofInjective a ha
  have hκ' : Fintype.card κ' = k := by
    rw [← finrank_span_eq_card hli, hspan, hk, rank_eq_finrank_span_cols]
  set C : Fin k → cube σ₀ L × κ := a ∘ (Fintype.equivFinOfCardEq hκ').symm with hC
  have hCli : LinearIndependent K fun j => ((Q.translatedBlock σ₀ L A₁ b₁)).col (C j) :=
    hli.comp _ (Fintype.equivFinOfCardEq hκ').symm.injective
  -- rows of a square minor
  set Mc : Matrix (Q.cubeTargets σ₀ L × κ) (Fin k) K := fun y j =>
    (Q.translatedBlock σ₀ L A₁ b₁) y (C j) with hMc
  obtain ⟨ρ, a', ha', hspan', hli'⟩ := exists_linearIndependent' K Mc.row
  have : Fintype ρ := Fintype.ofInjective a' ha'
  have hρ : Fintype.card ρ = k := by
    rw [← finrank_span_eq_card hli', hspan', ← rank_eq_finrank_span_row, ← rank_transpose,
      LinearIndependent.rank_matrix (M := Mcᵀ) hCli, Fintype.card_fin]
  set F : Fin k → Q.cubeTargets σ₀ L × κ := a' ∘ (Fintype.equivFinOfCardEq hρ).symm with hF
  have hFli : LinearIndependent K fun i => Mc.row (F i) :=
    hli'.comp _ (Fintype.equivFinOfCardEq hρ).symm.injective
  set Sq : Matrix (Fin k) (Fin k) K := fun i j => Q.translatedBlock σ₀ L A₁ b₁ (F i) (C j) with hSq
  have hdet : Sq.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det Sq).1 (Matrix.linearIndependent_rows_iff_isUnit.1 hFli)).ne_zero
  set Minor : Matrix (Fin k) (Fin k) (MvPolynomial (Option ι) ℂ) := fun i j => Nm (F i) (C j)
    with hMinor
  -- the scaling that clears the denominators
  have hscale : ∀ {K : Type} [Field K] [Algebra ℂ K] (A : K), A ≠ 0 → ∀ b : ι → ℤ,
      (∀ σ ∈ cube σ₀ L, aeval (point A (b + σ)) Q.den ≠ 0) →
      aeval (point A b) Minor.det =
        (Matrix.of fun i j => Q.translatedBlock σ₀ L A b (F i) (C j)).det *
          ∏ j, A ^ translationExponent Q.degree ((C j).1 : ι → ℤ) *
            aeval (point A (b + ((C j).1 : ι → ℤ))) Q.den := by
    intro K _ _ A hA b hd
    set c : Fin k → K := fun j => A ^ translationExponent Q.degree ((C j).1 : ι → ℤ) *
      aeval (point A (b + ((C j).1 : ι → ℤ))) Q.den with hc
    rw [AlgHom.map_det, mul_comm, ← Matrix.det_mul_row]
    congr 1
    funext i j
    change aeval (point A b) (Minor i j) = c j * Q.translatedBlock σ₀ L A b (F i) (C j)
    simp only [hMinor, hNm, translatedBlock]
    split
    next h =>
      rw [aeval_translate hA b _ (totalDegree_num_le Q h _ _)]
      simp only [hc, coeff]
      field_simp [hd _ (C j).1.2]
    next h => simp
  refine ⟨C, Minor.det * ∏ u : cube σ₀ L, T u, ?_, fun {K'} _ _ A hA b hb => ?_⟩
  · rw [map_mul, map_prod]
    refine mul_ne_zero ?_ (prod_ne_zero_iff.2 fun u _ => ?_)
    · rw [hscale _ hA₁ b₁ hden]
      exact mul_ne_zero hdet
        (prod_ne_zero_iff.2 fun j _ => mul_ne_zero (pow_ne_zero _ hA₁) (hden _ (C j).1.2))
    · simp only [hT]
      rw [aeval_translate hA₁ b₁ _ (d := Q.degree) (p := Q.den) (le_max_left _ _)]
      exact mul_ne_zero (pow_ne_zero _ hA₁) (hden _ u.2)
  · rw [map_mul, map_prod, mul_ne_zero_iff, prod_ne_zero_iff] at hb
    have hd : ∀ σ ∈ cube σ₀ L, aeval (point A (b + σ)) Q.den ≠ 0 := fun σ hσ h => by
      have := hb.2 ⟨σ, hσ⟩ (mem_univ _)
      simp only [hT] at this
      rw [aeval_translate hA b _ (d := Q.degree) (p := Q.den) (le_max_left _ _), h, mul_zero]
        at this
      exact this rfl
    refine ⟨hd, ?_⟩
    have hdetA : (Matrix.of fun i j => Q.translatedBlock σ₀ L A b (F i) (C j)).det ≠ 0 := fun h =>
      hb.1 (by rw [hscale A hA b hd]; exact mul_eq_zero_of_left h _)
    have hcols : LinearIndependent K'
        (Matrix.of fun i j => Q.translatedBlock σ₀ L A b (F i) (C j)).col :=
      Matrix.linearIndependent_cols_iff_isUnit.2
        ((Matrix.isUnit_iff_isUnit_det _).2 hdetA.isUnit)
    exact LinearIndependent.of_comp (LinearMap.funLeft K' K' F) hcols

omit [DecidableEq κ] in
/-- Where the denominators do not vanish at a complex parameter they do not over rational
functions, and there the rank of the block is at least that at the parameter. -/
lemma den_ne_zero_and_rank_translatedBlock_le_rank_block {A : ℂ} (hA : A ≠ 0)
    (hden : ∀ σ ∈ cube σ₀ L, aeval (point A σ) Q.den ≠ 0) :
    (∀ σ ∈ cube σ₀ L, aeval (point (RatFunc.X : RatFunc ℂ) σ) Q.den ≠ 0) ∧
      (Q.translatedBlock σ₀ L A 0).rank ≤ (Q.block σ₀ L).rank := by
  obtain ⟨C, G, hG, hblock⟩ := Q.exists_minor σ₀ L hA 0 (by simpa using hden)
  have hX : aeval (point (RatFunc.X : RatFunc ℂ) (0 : ι → ℤ)) G ≠ 0 := fun h => hG <| by
    set g : Polynomial ℂ :=
      aeval (fun v : Option ι => v.elim Polynomial.X fun _ => (1 : Polynomial ℂ)) G with hg
    have hcomp : ∀ {K' : Type} [Field K'] [Algebra ℂ K'] (x : K'),
        Polynomial.aeval x g = aeval (point x (0 : ι → ℤ)) G := fun x => by
      rw [hg, ← AlgHom.comp_apply]
      refine DFunLike.congr_fun (MvPolynomial.algHom_ext fun v => ?_) G
      cases v <;> simp [point]
    rw [← hcomp, RatFunc.aeval_X_left_eq_algebraMap,
      map_eq_zero_iff _ (RatFunc.algebraMap_injective ℂ)] at h
    rw [← hcomp, h, map_zero]
  obtain ⟨hdenX, hli⟩ := hblock (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero 0 hX
  refine ⟨by simpa using hdenX, ?_⟩
  rw [translatedBlock_zero] at hli
  rw [rank_eq_finrank_span_cols (Q.block σ₀ L)]
  refine le_trans ?_ (Submodule.finrank_mono (Submodule.span_mono
    (Set.range_comp_subset_range C (Q.block σ₀ L).col)))
  exact le_of_eq ((finrank_span_eq_card hli).trans (Fintype.card_fin _)).symm

omit [DecidableEq κ] in
/-- The images of the vectors of a cube span a space of dimension at most the rank of the block. -/
lemma finrank_span_image_le_rank {W : Type*} [AddCommGroup W] [Module ℂ W]
    {e : (ι → ℤ) → κ → W} {f : W →ₗ[ℂ] W} {A : ℂ} (b : ι → ℤ)
    (hact : ∀ σ ∈ cube σ₀ L, Q.ActsAt e f A (b + σ))
    (hden : ∀ σ ∈ cube σ₀ L, aeval (point A (b + σ)) Q.den ≠ 0) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range fun x : cube σ₀ L × κ => f (e (b + x.1) x.2))) ≤
      (Q.translatedBlock σ₀ L A b).rank := by
  classical
  set Φ : (Q.cubeTargets σ₀ L × κ → ℂ) →ₗ[ℂ] W :=
    Fintype.linearCombination ℂ fun y : Q.cubeTargets σ₀ L × κ => e (b + y.1) y.2 with hΦ
  have himage : (fun x : cube σ₀ L × κ => f (e (b + x.1) x.2)) =
      Φ ∘ (Q.translatedBlock σ₀ L A b).col := funext fun x => by
    rw [Function.comp_apply, hact _ x.1.2 (hden _ x.1.2), hΦ, Fintype.linearCombination_apply,
      Fintype.sum_prod_type]
    simp only [Matrix.col, Matrix.transpose_apply, translatedBlock, ite_smul, zero_smul,
      sum_ite_irrel, sum_const_zero]
    rw [← Finset.sum_filter]
    refine Finset.sum_bij' (fun s hs => ⟨(x.1 : ι → ℤ) + s, mem_image₂_of_mem x.1.2 hs⟩)
      (fun y _ => (y : ι → ℤ) - x.1) (fun s hs => mem_filter.2 ⟨mem_univ _, by simpa using hs⟩)
      (fun y hy => (mem_filter.1 hy).2) (fun s _ => by simp) (fun y _ => Subtype.ext (by simp))
      fun s _ => by simp [add_assoc]
  rw [himage, Set.range_comp, ← Submodule.map_span, rank_eq_finrank_span_cols]
  exact Submodule.finrank_map_le Φ _

variable {Q σ₀ L}

omit [DecidableEq κ] in
/-- Selected vectors of translated cubes whose certificates do not vanish have independent
images: different translates reach disjoint sets of points. -/
lemma linearIndependent_images {w P : ℕ} (hP : P = L + 2 * w)
    (hw : ∀ s ∈ Q.shifts, ∀ i, |s i| ≤ w) {n : ℕ} {C : Fin n → cube σ₀ L × κ} {A : ℂ}
    {W : Type u} [AddCommGroup W] [Module ℂ W] {e : (ι → ℤ) → κ → W} {f : W →ₗ[ℂ] W}
    {R : Finset (ι → ℤ)} (he : LinearIndependent ℂ fun x : R × κ => e x.1 x.2)
    (o : ι → ℤ) (S : Finset ((ι → ℤ) × Fin n))
    (hdiv : ∀ p ∈ S, ∀ i, (P : ℤ) ∣ p.1 i - ((C p.2).1 : ι → ℤ) i - o i)
    (hR : ∀ p ∈ S, ∀ s ∈ Q.shifts, p.1 + s ∈ R) (hact : ∀ p ∈ S, Q.ActsAt e f A p.1)
    (hden : ∀ p ∈ S, aeval (point A p.1) Q.den ≠ 0)
    (hblock : ∀ p ∈ S, LinearIndependent ℂ fun j =>
      (Q.translatedBlock σ₀ L A (p.1 - ((C p.2).1 : ι → ℤ))).col (C j)) :
    LinearIndependent ℂ fun p : S => f (e p.1.1 (C p.1.2).2) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  -- the coefficient of a point in the combination
  set h : (ι → ℤ) → κ → ℂ := fun τ l' => ∑ p : S, g p *
    if τ - p.1.1 ∈ Q.shifts then Q.coeff A p.1.1 (τ - p.1.1) (C p.1.2).2 l' else 0 with hh
  have hout : ∀ τ ∉ R, ∀ l', h τ l' = 0 := fun τ hτ l' => Finset.sum_eq_zero fun p _ => by
    rw [if_neg fun hs => hτ (by simpa using hR p.1 p.2 _ hs), mul_zero]
  have hexp : ∀ p : S, f (e p.1.1 (C p.1.2).2) = ∑ x : R × κ,
      (if (x.1 : ι → ℤ) - p.1.1 ∈ Q.shifts then
        Q.coeff A p.1.1 ((x.1 : ι → ℤ) - p.1.1) (C p.1.2).2 x.2 else 0) • e x.1 x.2 := by
    intro p
    rw [hact p.1 p.2 (hden p.1 p.2), Fintype.sum_prod_type, Finset.sum_coe_sort R
      fun τ => ∑ l', (if τ - p.1.1 ∈ Q.shifts then
        Q.coeff A p.1.1 (τ - p.1.1) (C p.1.2).2 l' else 0) • e τ l']
    simp only [ite_smul, zero_smul, sum_ite_irrel, sum_const_zero]
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij' (fun s => p.1.1 + s) (fun τ => τ - p.1.1) (fun s hs => ?_)
      (fun τ hτ => (mem_filter.1 hτ).2) (fun s _ => add_sub_cancel_left _ _)
      (fun τ _ => add_sub_cancel _ _) fun s _ => by simp
    exact mem_filter.2 ⟨hR p.1 p.2 s hs, by simpa using hs⟩
  have hzero : ∀ τ l', h τ l' = 0 := by
    intro τ l'
    by_cases hτ : τ ∈ R
    · refine Fintype.linearIndependent_iff.1 he (fun x => h x.1 x.2) ?_ (⟨τ, hτ⟩, l')
      simp only [hexp, smul_sum, smul_smul] at hg
      rw [sum_comm] at hg
      simpa only [hh, sum_smul] using hg
    · exact hout τ hτ l'
  -- restrict to one translate
  intro p₀
  set b := p₀.1.1 - ((C p₀.1.2).1 : ι → ℤ) with hb
  set v : Fin n → ℂ := fun j =>
    if hj : (b + ((C j).1 : ι → ℤ), j) ∈ S then g ⟨_, hj⟩ else 0 with hv
  have hkey : ∀ y : Q.cubeTargets σ₀ L × κ,
      ∑ j, v j * Q.translatedBlock σ₀ L A b y (C j) = 0 := by
    intro y
    obtain ⟨c, hc, s, hs, hcs⟩ := mem_image₂.1 y.1.2
    rw [← hzero (b + (y.1 : ι → ℤ)) y.2, hh]
    simp only [translatedBlock, mul_ite, mul_zero]
    refine (Finset.sum_bij_ne_zero (fun p _ _ => p.1.2) (fun p _ _ => mem_univ _) ?_ ?_ ?_).symm
    · intro p _ hp q _ hq hpq
      refine Subtype.ext (Prod.ext ?_ hpq)
      have hbase : ∀ p : S, b + (y.1 : ι → ℤ) - p.1.1 ∈ Q.shifts →
          p.1.1 = b + ((C p.1.2).1 : ι → ℤ) := fun p hp' => funext fun i => by
        have h₁ := hdiv p.1 p.2 i
        have h₂ := hdiv p₀.1 p₀.2 i
        have h₃ := abs_le.1 (hw _ hp' i)
        have h₄ := abs_le.1 (hw _ hs i)
        have h₅ := mem_Ico.1 (Fintype.mem_piFinset.1 hc i)
        have h₆ := mem_Ico.1 (Fintype.mem_piFinset.1 (C p.1.2).1.2 i)
        simp only [Pi.sub_apply, Pi.add_apply, hb, ← hcs] at h₃ ⊢
        have := Int.eq_zero_of_abs_lt_dvd (dvd_sub h₁ h₂) (abs_lt.2 ⟨by omega, by omega⟩)
        omega
      rw [hbase p (by by_contra h'; exact hp (if_neg h')),
        hbase q (by by_contra h'; exact hq (if_neg h')), hpq]
    · intro j _ hj
      have hjv : v j ≠ 0 := fun h0 => hj (by simp [h0])
      simp only [hv] at hjv hj
      split at hjv
      next hS =>
        refine ⟨⟨_, hS⟩, mem_univ _, ?_, rfl⟩
        simpa [hS, add_sub_add_left_eq_sub] using hj
      next => exact absurd rfl hjv
    · intro p _ hp
      have hmem : b + (y.1 : ι → ℤ) - p.1.1 ∈ Q.shifts := by by_contra h'; exact hp (if_neg h')
      have hbase : p.1.1 = b + ((C p.1.2).1 : ι → ℤ) := funext fun i => by
        have h₁ := hdiv p.1 p.2 i
        have h₂ := hdiv p₀.1 p₀.2 i
        have h₃ := abs_le.1 (hw _ hmem i)
        have h₄ := abs_le.1 (hw _ hs i)
        have h₅ := mem_Ico.1 (Fintype.mem_piFinset.1 hc i)
        have h₆ := mem_Ico.1 (Fintype.mem_piFinset.1 (C p.1.2).1.2 i)
        simp only [Pi.sub_apply, Pi.add_apply, hb, ← hcs] at h₃ ⊢
        have := Int.eq_zero_of_abs_lt_dvd (dvd_sub h₁ h₂) (abs_lt.2 ⟨by omega, by omega⟩)
        omega
      have hS : (b + ((C p.1.2).1 : ι → ℤ), p.1.2) ∈ S := by rw [← hbase]; exact p.2
      simp only [hv, dif_pos hS, ← hbase]
      rw [show (y.1 : ι → ℤ) - ((C p.1.2).1 : ι → ℤ) = b + (y.1 : ι → ℤ) - p.1.1 by
        rw [hbase, add_sub_add_left_eq_sub]]
  have hv0 : v = 0 := funext (Fintype.linearIndependent_iff.1 (hblock p₀.1 p₀.2) v
    (funext fun y => by simpa [Matrix.col, hb] using hkey y))
  have hS₀ : (b + ((C p₀.1.2).1 : ι → ℤ), p₀.1.2) ∈ S := by simp [hb]
  have := congr_fun hv0 p₀.1.2
  simp only [hv, dif_pos hS₀, Pi.zero_apply] at this
  convert this using 2
  exact Subtype.ext (by simp [hb])

variable (Q σ₀ L)

omit [DecidableEq κ] in
/-- The rank of an operator acting as a banded family at a large root of unity is at least the
density of the rank of a block times the number of interior points, up to `ε r ^ d`. -/
theorem exists_sub_le_finrank_range (hL : 0 < L)
    (hden : ∀ σ ∈ cube σ₀ L, aeval (point (RatFunc.X : RatFunc ℂ) σ) Q.den ≠ 0)
    (w : ℕ) (hw : ∀ s ∈ Q.shifts, ∀ i, |s i| ≤ w) {ε : ℝ} (hε : 0 < ε) (B : ℕ) :
    ∃ M r₀ : ℕ, ∀ r ≥ r₀, ∀ A : ℂ, IsPrimitiveRoot A (4 * r) →
      ∀ (W : Type u) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
        (e : (ι → ℤ) → κ → W) (f : W →ₗ[ℂ] W) (R : Finset (ι → ℤ)),
        (∀ σ ∈ R, ∀ i, |σ i| ≤ B * r) → LinearIndependent ℂ (fun x : R × κ => e x.1 x.2) →
        (∀ σ : ι → ℤ, (∀ τ : ι → ℤ, (∀ i, |τ i - σ i| ≤ M) → τ ∈ R) → Q.ActsAt e f A σ) →
          ((Q.block σ₀ L).rank : ℝ) / ((L + 2 * w : ℕ) : ℝ) ^ Fintype.card ι *
            Nat.card {σ : R // ∀ τ : ι → ℤ, (∀ i, |τ i - (σ : ι → ℤ) i| ≤ M) → τ ∈ R} -
            ε * (r : ℝ) ^ Fintype.card ι ≤ Module.finrank ℂ (LinearMap.range f) := by
  classical
  set k := (Q.block σ₀ L).rank with hk
  set P := L + 2 * w with hP
  set d := Fintype.card ι with hd
  obtain ⟨C', G, hG, hblock'⟩ := Q.exists_minor σ₀ L (A₁ := (RatFunc.X : RatFunc ℂ))
    RatFunc.X_ne_zero 0 (by simpa using hden)
  have hk' : k = (Q.translatedBlock σ₀ L (RatFunc.X : RatFunc ℂ) 0).rank := by
    rw [translatedBlock_zero]
  set C : Fin k → cube σ₀ L × κ := C' ∘ Fin.cast hk' with hC
  have hblock : ∀ A : ℂ, A ≠ 0 → ∀ b, aeval (point A b) G ≠ 0 →
      (∀ σ ∈ cube σ₀ L, aeval (point A (b + σ)) Q.den ≠ 0) ∧
        LinearIndependent ℂ fun j => (Q.translatedBlock σ₀ L A b).col (C j) := fun A hA b hb =>
    ⟨(hblock' A hA b hb).1, (hblock' A hA b hb).2.comp _ (Fin.cast_injective hk')⟩
  set K₀ := ∑ i, (σ₀ i).natAbs + L with hK₀
  obtain ⟨r₁, hr₁⟩ := card_zero_points_le G hG (B + 1)
  set c : ℕ := k * ((2 * (B + 1) + 3) ^ d * G.totalDegree) * 4 ^ d with hc
  obtain ⟨r₂, hr₂⟩ := exists_nat_gt ((c : ℝ) / ε)
  refine ⟨w, r₁ + r₂ + K₀ + 1, fun r hr A hA W _ _ _ e f R hR he hact => ?_⟩
  have hA0 : A ≠ 0 := hA.ne_zero (by omega)
  set T := R.filter fun σ => ∀ τ : ι → ℤ, (∀ i, |τ i - σ i| ≤ w) → τ ∈ R with hT
  have hcardT : Nat.card {σ : R // ∀ τ : ι → ℤ, (∀ i, |τ i - (σ : ι → ℤ) i| ≤ w) → τ ∈ R} =
      T.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hT, Finset.univ_eq_attach]
    rw [Finset.filter_attach (fun σ => ∀ τ : ι → ℤ, (∀ i, |τ i - σ i| ≤ w) → τ ∈ R) R,
      card_map, card_attach]
  rw [hcardT]
  -- the offset of the translates
  have hP0 : (0 : ℤ) < P := by omega
  set φ : (ι → ℤ) × Fin k → ι → ℤ := fun p i => (p.1 i - ((C p.2).1 : ι → ℤ) i) % P with hφ
  set O := Fintype.piFinset fun _ : ι => Finset.Ico (0 : ℤ) P with hO
  have hmaps : ∀ p ∈ T ×ˢ (univ : Finset (Fin k)), φ p ∈ O := fun p _ =>
    Fintype.mem_piFinset.2 fun i =>
      mem_Ico.2 ⟨Int.emod_nonneg _ hP0.ne', Int.emod_lt_of_pos _ hP0⟩
  have hOcard : O.card = P ^ d := by simp [hO, Fintype.card_piFinset, hd]
  obtain ⟨o, -, ho⟩ := Finset.exists_le_of_sum_le
    (f := fun _ => Finset.card (T ×ˢ (univ : Finset (Fin k))))
    (g := fun o => P ^ d * Finset.card ((T ×ˢ (univ : Finset (Fin k))).filter fun p => φ p = o))
    (show O.Nonempty from card_pos.1 (hOcard ▸ pow_pos (by omega) d))
    (by rw [← mul_sum, ← card_eq_sum_card_fiberwise hmaps, sum_const, hOcard, smul_eq_mul])
  set S₀ := (T ×ˢ (univ : Finset (Fin k))).filter fun p => φ p = o with hS₀
  set S := S₀.filter fun p => aeval (point A (p.1 - ((C p.2).1 : ι → ℤ))) G ≠ 0 with hS
  -- selected images are independent
  have hmemT : ∀ p ∈ S, p.1 ∈ T := fun p hp =>
    (mem_product.1 (mem_filter.1 (mem_filter.1 hp).1).1).1
  have hli : LinearIndependent ℂ fun p : S => f (e p.1.1 (C p.1.2).2) := by
    refine linearIndependent_images rfl hw he o S (fun p hp i => ?_) (fun p hp s hs => ?_)
      (fun p hp => hact p.1 (mem_filter.1 (hmemT p hp)).2) (fun p hp => ?_)
      fun p hp => (hblock A hA0 _ (mem_filter.1 hp).2).2
    · have := congr_fun (mem_filter.1 (mem_filter.1 hp).1).2 i
      rw [← this]
      exact Int.dvd_self_sub_emod
    · exact (mem_filter.1 (hmemT p hp)).2 _ fun i => by simpa using hw s hs i
    · simpa using (hblock A hA0 _ (mem_filter.1 hp).2).1 _ (C p.2).1.2
  have hrank : S.card ≤ Module.finrank ℂ (LinearMap.range f) := by
    have := (LinearIndependent.of_comp (LinearMap.range f).subtype
      (v := fun p : S => f.rangeRestrict (e p.1.1 (C p.1.2).2)) hli).fintype_card_le_finrank
    simpa using this
  -- the translates whose certificate vanishes
  set Z := (S₀.filter fun p => ¬ aeval (point A (p.1 - ((C p.2).1 : ι → ℤ))) G ≠ 0).image
    fun p => p.1 - ((C p.2).1 : ι → ℤ) with hZ
  have hZ' : Z.card * (4 * r) ≤ (2 * (B + 1) + 3) ^ d * G.totalDegree * (4 * r) ^ d := by
    refine hr₁ r (by omega) A hA Z fun b hb => ?_
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hb
    obtain ⟨hp₀, hp'⟩ := mem_filter.1 hp
    refine ⟨fun i => ?_, not_ne_iff.1 hp'⟩
    have h₁ := abs_le.1
      (hR p.1 (mem_filter.1 (mem_product.1 (mem_filter.1 hp₀).1).1).1 i)
    have h₂ := mem_Ico.1 (Fintype.mem_piFinset.1 (C p.2).1.2 i)
    have h₃ : (σ₀ i).natAbs ≤ ∑ i, (σ₀ i).natAbs :=
      Finset.single_le_sum (f := fun i => (σ₀ i).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)
    have h₄ : ((B + 1 : ℕ) : ℤ) * r = B * r + r := by push_cast; ring
    rw [h₄, abs_le, Pi.sub_apply]
    omega
  have hbad : Finset.card (S₀.filter fun p => ¬ aeval (point A (p.1 - ((C p.2).1 : ι → ℤ))) G ≠ 0) ≤
      k * Z.card := by
    refine (card_le_mul_card_image _ k fun b _ => ?_).trans_eq rfl
    refine (card_le_card_of_injOn (fun p => p.2) (fun p _ => mem_univ _) ?_).trans_eq
      (Finset.card_fin k)
    intro p hp q hq (hpq : p.2 = q.2)
    refine Prod.ext ?_ hpq
    have h := (mem_filter.1 hp).2.trans (mem_filter.1 hq).2.symm
    rw [hpq] at h
    exact sub_left_inj.1 h
  have hsplit : S₀.card = S.card + Finset.card (S₀.filter fun p =>
      ¬ aeval (point A (p.1 - ((C p.2).1 : ι → ℤ))) G ≠ 0) :=
    (card_filter_add_card_filter_not _).symm
  -- the real inequality
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hPd : (0 : ℝ) < (P : ℝ) ^ d := pow_pos (by exact_mod_cast (show 0 < P by omega)) d
  have h₁ : (k : ℝ) / (P : ℝ) ^ d * T.card ≤ S.card + k * Z.card := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hPd]
    have hle : k * T.card ≤ P ^ d * (S.card + k * Z.card) := by
      rw [card_product, card_fin, mul_comm] at ho
      exact ho.trans (Nat.mul_le_mul_left _ (hsplit.trans_le (Nat.add_le_add_left hbad _)))
    have : (k : ℝ) * T.card ≤ (P : ℝ) ^ d * (S.card + k * Z.card) := by exact_mod_cast hle
    linarith
  have h₂ : (k : ℝ) * Z.card ≤ ε * (r : ℝ) ^ d := by
    have h : k * (Z.card * (4 * r)) ≤ c * r ^ d :=
      (Nat.mul_le_mul_left k hZ').trans_eq (by rw [hc, mul_pow]; ring)
    have h' : (k : ℝ) * Z.card * (4 * r) ≤ c * (r : ℝ) ^ d := by
      rw [mul_assoc]; exact_mod_cast h
    have hcr : (c : ℝ) ≤ ε * (4 * r) := by
      have : (c : ℝ) / ε ≤ r := hr₂.le.trans (by exact_mod_cast (show r₂ ≤ r by omega))
      rw [div_le_iff₀ hε] at this
      nlinarith
    have hfin : (c : ℝ) * (r : ℝ) ^ d ≤ ε * (r : ℝ) ^ d * (4 * r) := by
      nlinarith [mul_le_mul_of_nonneg_right hcr (pow_nonneg hrpos.le d)]
    exact le_of_mul_le_mul_right (h'.trans hfin) (by linarith)
  have h₃ : (S.card : ℝ) ≤ Module.finrank ℂ (LinearMap.range f) := by exact_mod_cast hrank
  linarith

end Canon.BandedFamily

end
