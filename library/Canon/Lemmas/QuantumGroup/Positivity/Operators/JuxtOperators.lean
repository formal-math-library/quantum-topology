import Canon.Lemmas.QuantumGroup.Positivity.Operators.JuxtSpan
import Canon.Lemmas.QuantumGroup.Positivity.Operators.Closure

/-!
# Juxtapositions of operators between words

Juxtapositions of operators are operators between concatenated words, the degrees add, and the
spans of juxtapositions are the maps linear over the polynomials symmetric in both parts that are
operators.  The degrees of operators are independent.

* `QuantumGroup.PositivityRoute.juxtHom`: the juxtapositions of a given degree.
* `QuantumGroup.PositivityRoute.juxt_mem_gradedOperators`, `mul_mem_juxtHom`.
* `QuantumGroup.PositivityRoute.mem_juxtOperators_iff`.
* `QuantumGroup.PositivityRoute.eq_zero_of_mem_shiftMaps_of_mem_iSup`.
-/

open MvPolynomial

noncomputable section

namespace QuantumGroup

namespace PositivityRoute

variable {I : Type} [Fintype I] [LinearOrder I] (C : CartanDatum I) {ν' ν'' : I → ℕ}

/-- A map of given degree in `q` is zero or shifts the polynomial degree by the matching
integer. -/
theorem exists_shiftsDegree_of_mem_shiftMaps {ν : I → ℕ} {w w' : Word ν} {N : ℤ}
    {f : Module.End ℝ (Pol ν)} (hf : f ∈ shiftMaps C ν w w' N) :
    f = 0 ∨ ∃ m, operatorDegree C ν w w' m = N ∧ ShiftsDegree f m := by
  classical
  by_cases hN : ∃ m, operatorDegree C ν w w' m = N
  · obtain ⟨m, hm⟩ := hN
    refine Or.inr ⟨m, hm, fun k p hp => ?_⟩
    have huniq : ∀ l : ℕ, operatorDegree C ν w w' ((l : ℤ) - k) = N → (l : ℤ) = k + m :=
      fun l hl => by
        simp only [operatorDegree] at hl hm
        omega
    by_cases hl : ∃ l : ℕ, (l : ℤ) = k + m
    · obtain ⟨l, hl⟩ := hl
      refine Or.inr ⟨l, hl, ?_⟩
      have hle : (⨆ (l' : ℕ) (_ : operatorDegree C ν w w' ((l' : ℤ) - k) = N),
          MvPolynomial.homogeneousSubmodule (Var ν) ℝ l') ≤
            MvPolynomial.homogeneousSubmodule (Var ν) ℝ l :=
        iSup₂_le fun l' h => by rw [show l' = l by have := huniq l' h; omega]
      exact hle (hf k p hp)
    · refine Or.inl ?_
      have hle : (⨆ (l' : ℕ) (_ : operatorDegree C ν w w' ((l' : ℤ) - k) = N),
          MvPolynomial.homogeneousSubmodule (Var ν) ℝ l') ≤ ⊥ :=
        iSup₂_le fun l' h => absurd ⟨l', huniq l' h⟩ hl
      exact (Submodule.mem_bot ℝ).1 (hle (hf k p hp))
  · refine Or.inl (LinearMap.ext fun p => ?_)
    rw [← MvPolynomial.sum_homogeneousComponent p, map_sum, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hle : (⨆ (l' : ℕ) (_ : operatorDegree C ν w w' ((l' : ℤ) - k) = N),
        MvPolynomial.homogeneousSubmodule (Var ν) ℝ l') ≤ ⊥ :=
      iSup₂_le fun l' h => absurd ⟨_, h⟩ hN
    exact (Submodule.mem_bot ℝ).1
      (hle (hf k _ (MvPolynomial.homogeneousComponent_isHomogeneous k p)))

/-- Maps of different degrees in `q` are independent. -/
theorem eq_zero_of_mem_shiftMaps_of_mem_iSup {ν : I → ℕ} {w w' : Word ν} {N : ℤ}
    {f : Module.End ℝ (Pol ν)} (hf : f ∈ shiftMaps C ν w w' N)
    (hf' : f ∈ ⨆ (M : ℤ) (_ : M ≠ N), shiftMaps C ν w w' M) : f = 0 := by
  rcases exists_shiftsDegree_of_mem_shiftMaps C hf with h | ⟨m, hm, hs⟩
  · exact h
  refine LinearMap.ext fun p => ?_
  rw [← MvPolynomial.sum_homogeneousComponent p, map_sum, LinearMap.zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  have hp := MvPolynomial.homogeneousComponent_isHomogeneous k p
  rcases hs k _ hp with h | ⟨l, hl, h⟩
  · exact h
  let Z : Submodule ℝ (Module.End ℝ (Pol ν)) :=
    LinearMap.ker ((MvPolynomial.homogeneousComponent l).comp
      (LinearMap.applyₗ (MvPolynomial.homogeneousComponent k p)))
  have hle : (⨆ (M : ℤ) (_ : M ≠ N), shiftMaps C ν w w' M) ≤ Z := by
    refine iSup₂_le fun M hM g hg => ?_
    change MvPolynomial.homogeneousComponent l (g (MvPolynomial.homogeneousComponent k p)) = 0
    rcases exists_shiftsDegree_of_mem_shiftMaps C hg with h' | ⟨m', hm', hs'⟩
    · rw [h', LinearMap.zero_apply, map_zero]
    rcases hs' k _ hp with h' | ⟨l', hl', h'⟩
    · rw [h', map_zero]
    · rw [MvPolynomial.homogeneousComponent_of_mem h', if_neg]
      intro e
      apply hM
      rw [← hm, ← hm', show m' = m by omega]
  have h0 : MvPolynomial.homogeneousComponent l (f (MvPolynomial.homogeneousComponent k p)) = 0 :=
    hle hf'
  rwa [MvPolynomial.homogeneousComponent_of_mem h, if_pos rfl] at h0

omit [Fintype I] [LinearOrder I] in
/-- A monomial splits into monomials of the two parts. -/
theorem exists_monomial_eq_mul (d : Var (ν' + ν'') →₀ ℕ) :
    ∃ (a : Pol ν') (b : Pol ν'') (k k' : ℕ), a.IsHomogeneous k ∧ b.IsHomogeneous k' ∧
      k + k' = Finsupp.degree d ∧
      monomial d (1 : ℝ) = leftInj ν' ν'' a * rightInj ν' ν'' b := by
  induction d using Finsupp.induction with
  | zero => exact ⟨1, 1, 0, 0, isHomogeneous_one _ _, isHomogeneous_one _ _, by simp, by simp⟩
  | single_add v m d _ _ ih =>
    obtain ⟨a, b, k, k', ha, hb, hk, he⟩ := ih
    rw [show monomial (Finsupp.single v m + d) (1 : ℝ) = X v ^ m * monomial d 1 by
      rw [X_pow_eq_monomial, monomial_mul, mul_one], he, map_add, Finsupp.degree_single, ← hk]
    obtain ⟨x | x, rfl⟩ := (levelEquiv ν' ν'').surjective v
    · refine ⟨X x ^ m * a, b, m + k, k', ?_, hb, by ring, ?_⟩
      · simpa using ((isHomogeneous_X ℝ x).pow m).mul ha
      · rw [map_mul, map_pow, mul_assoc]
        simp [leftInj]
    · refine ⟨a, X x ^ m * b, k, m + k', ha, ?_, by ring, ?_⟩
      · simpa using ((isHomogeneous_X ℝ x).pow m).mul hb
      · rw [map_mul, map_pow, mul_left_comm]
        simp [rightInj]

omit [Fintype I] [LinearOrder I] in
/-- Juxtaposition adds the shifts of the degree. -/
theorem ShiftsDegree.juxt {f : Module.End ℝ (Pol ν')} {g : Module.End ℝ (Pol ν'')} {m m' : ℤ}
    (hf : ShiftsDegree f m) (hg : ShiftsDegree g m') :
    ShiftsDegree (juxt ν' ν'' f g) (m + m') := by
  classical
  intro k x hx
  have key : ∀ d, Finsupp.degree d = k →
      PositivityRoute.juxt ν' ν'' f g (monomial d (1 : ℝ)) = 0 ∨ ∃ l : ℕ, (l : ℤ) = k + (m + m') ∧
        (PositivityRoute.juxt ν' ν'' f g (monomial d (1 : ℝ))).IsHomogeneous l := by
    intro d hd
    obtain ⟨a, b, i, j, ha, hb, hij, he⟩ := exists_monomial_eq_mul d
    rw [he, juxt_apply_mul]
    rcases hf i a ha with h | ⟨l, hl, h⟩
    · exact Or.inl (by rw [h, map_zero, zero_mul])
    rcases hg j b hb with h' | ⟨l', hl', h'⟩
    · exact Or.inl (by rw [h', map_zero, mul_zero])
    refine Or.inr ⟨l + l', by omega, ?_⟩
    exact h.rename_isHomogeneous.mul h'.rename_isHomogeneous
  by_cases hl : ∃ l : ℕ, (l : ℤ) = k + (m + m')
  · obtain ⟨l, hl⟩ := hl
    refine Or.inr ⟨l, hl, ?_⟩
    rw [x.as_sum, map_sum]
    refine IsHomogeneous.sum _ _ _ fun d hd => ?_
    rw [show monomial d (coeff d x) = coeff d x • monomial d (1 : ℝ) by
      rw [smul_monomial, smul_eq_mul, mul_one], map_smul]
    refine Submodule.smul_mem (homogeneousSubmodule _ _ l) _ ?_
    have hd' : Finsupp.degree d = k := by
      rw [Finsupp.degree_eq_weight_one]
      exact hx (mem_support_iff.1 hd)
    rcases key d hd' with h | ⟨l', hl', h⟩
    · rw [h]; exact zero_mem _
    · rwa [show l = l' by omega]
  · refine Or.inl ?_
    rw [x.as_sum, map_sum]
    refine Finset.sum_eq_zero fun d hd => ?_
    rw [show monomial d (coeff d x) = coeff d x • monomial d (1 : ℝ) by
      rw [smul_monomial, smul_eq_mul, mul_one], map_smul]
    have hd' : Finsupp.degree d = k := by
      rw [Finsupp.degree_eq_weight_one]
      exact hx (mem_support_iff.1 hd)
    rcases key d hd' with h | ⟨l', hl', -⟩
    · rw [h, smul_zero]
    · exact absurd ⟨l', hl'⟩ hl

/-- The product of the pairs of a low and a high level at `h = 0`. -/
def crossRoots : Pol (ν' + ν'') := (crossProduct ν' ν'' C Polynomial.X).coeff 0

/-- The entry product of a word is monic. -/
theorem monic_entryProduct {ν : I → ℕ} (w : Word ν) :
    (entryProduct C ν w Polynomial.X).Monic := by
  rw [entryProduct_eq_lineProduct, lineProduct]
  exact Polynomial.monic_prod_of_monic _ _ fun z _ => (Polynomial.monic_X_add_C _).pow _

/-- The product of the pairs of a low and a high level is monic. -/
theorem monic_crossProduct : (crossProduct ν' ν'' C Polynomial.X).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_prod_of_monic _ _ fun _ _ =>
    (Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_prod_of_monic _ _ fun _ _ =>
      Polynomial.monic_X_add_C _).pow _

/-- The degrees in `q` of operators between concatenations add. -/
theorem operatorDegree_appendWord (u v : Word ν') (u' v' : Word ν'') (m m' : ℤ) :
    operatorDegree C (ν' + ν'') (appendWord ν' ν'' u u') (appendWord ν' ν'' v v') (m + m') =
      operatorDegree C ν' u v m + operatorDegree C ν'' u' v' m' := by
  have h : ∀ (a : Word ν') (b : Word ν''),
      (entryProduct C (ν' + ν'') (appendWord ν' ν'' a b) Polynomial.X).natDegree =
        (entryProduct C ν' a Polynomial.X).natDegree +
          (entryProduct C ν'' b Polynomial.X).natDegree +
            (crossProduct ν' ν'' C Polynomial.X).natDegree := fun a b => by
    rw [entryProduct_appendWord, (((monic_entryProduct C a).map _).mul
      ((monic_entryProduct C b).map _)).natDegree_mul (monic_crossProduct C),
      ((monic_entryProduct C a).map _).natDegree_mul ((monic_entryProduct C b).map _),
      (monic_entryProduct C a).natDegree_map, (monic_entryProduct C b).natDegree_map]
  simp only [operatorDegree, h]
  push_cast
  ring

/-- The roots of a concatenation. -/
theorem entryRoots_appendWord (u : Word ν') (u' : Word ν'') :
    entryRoots C (ν' + ν'') (appendWord ν' ν'' u u') =
      leftInj ν' ν'' (entryRoots C ν' u) * rightInj ν' ν'' (entryRoots C ν'' u') *
        crossRoots C := by
  simp [entryRoots, crossRoots, entryProduct_appendWord, Polynomial.mul_coeff_zero,
    Polynomial.coeff_map]

/-- The roots of a word are not zero. -/
theorem entryRoots_ne_zero {ν : I → ℕ} (w : Word ν) : entryRoots C ν w ≠ 0 := by
  classical
  rw [entryRoots, entryProduct_eq_lineProduct, coeff_zero_lineProduct, rootProduct,
    Finset.prod_ne_zero_iff]
  exact fun z hz => pow_ne_zero _ (prime_X_sub_X (R := ℝ) fun e =>
    absurd (congrArg Sigma.fst e) (mem_entries.1 hz).1.ne).ne_zero

/-- The product of the pairs of a low and a high level is not zero. -/
theorem crossRoots_ne_zero : crossRoots C (ν' := ν') (ν'' := ν'') ≠ 0 := by
  classical
  simp only [crossRoots, crossProduct, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod,
    Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add,
    Finset.prod_ne_zero_iff]
  exact fun i _ k _ => pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun r _ =>
    Finset.prod_ne_zero_iff.2 fun s _ => (prime_X_sub_X (R := ℝ) fun e =>
      Sum.inr_ne_inl ((levelEquiv ν' ν'').injective e)).ne_zero)

/-- The product of the pairs of a low and a high level is symmetric in both parts. -/
theorem permLevels_crossRoots (σ : ∀ i, Equiv.Perm (Fin (ν' i)))
    (τ : ∀ i, Equiv.Perm (Fin (ν'' i))) :
    permLevels (glueLevels ν' ν'' σ τ) (crossRoots C (ν' := ν') (ν'' := ν'')) = crossRoots C := by
  have hl : ∀ k (s : Fin (ν' k)), permLevels (glueLevels ν' ν'' σ τ)
      (X (levelEquiv ν' ν'' (Sum.inl ⟨k, s⟩)) : Pol (ν' + ν'')) =
        X (levelEquiv ν' ν'' (Sum.inl ⟨k, σ k s⟩)) := fun k s => by
    simpa [leftInj, rightInj, permLevels] using permLevels_glueLevels ν' ν'' σ τ (X ⟨k, s⟩) 1
  have hr : ∀ k (s : Fin (ν'' k)), permLevels (glueLevels ν' ν'' σ τ)
      (X (levelEquiv ν' ν'' (Sum.inr ⟨k, s⟩)) : Pol (ν' + ν'')) =
        X (levelEquiv ν' ν'' (Sum.inr ⟨k, τ k s⟩)) := fun k s => by
    simpa [leftInj, rightInj, permLevels] using permLevels_glueLevels ν' ν'' σ τ 1 (X ⟨k, s⟩)
  simp only [crossRoots, crossProduct, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod,
    Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add,
    map_prod, map_pow]
  simp only [map_sub, hl, hr]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun k _ => congrArg (· ^ _) ?_
  refine Fintype.prod_equiv (τ i) _ _ fun r => ?_
  exact Fintype.prod_equiv (σ k) _ _ fun s => rfl

/-- The operators between words are the maps of divisibility of their roots. -/
theorem operators_eq_divOperators (hC : ∀ i, C.pairing i i = 2) {ν : I → ℕ} (u v : Word ν) :
    operators C ν u v = divOperators ν (entryRoots C ν u) (entryRoots C ν v) :=
  Submodule.ext fun _ => mem_operators_iff C hC

variable (ν' ν'') in
/-- The span of the juxtapositions of operators between two pairs of words. -/
def juxtOperators (u v : Word ν' × Word ν'') : Submodule ℝ (Module.End ℝ (Pol (ν' + ν''))) :=
  Submodule.span ℝ (Set.image2 (fun f g => juxt ν' ν'' f g)
    (operators C ν' u.1 v.1 : Set (Module.End ℝ (Pol ν')))
    (operators C ν'' u.2 v.2 : Set (Module.End ℝ (Pol ν''))))

variable (ν' ν'') in
/-- The sums of juxtapositions of operators whose degrees add up to a given one. -/
def juxtHom (u v : Word ν' × Word ν'') (N : ℤ) : Submodule ℝ (Module.End ℝ (Pol (ν' + ν''))) :=
  Submodule.span ℝ {X | ∃ (M M' : ℤ) (f : Module.End ℝ (Pol ν')) (g : Module.End ℝ (Pol ν'')),
    M + M' = N ∧ f ∈ gradedOperators C ν' u.1 v.1 M ∧ g ∈ gradedOperators C ν'' u.2 v.2 M' ∧
      X = juxt ν' ν'' f g}

/-- The juxtaposition of two operators is an operator between the concatenations. -/
theorem juxt_mem_operators (hC : ∀ i, C.pairing i i = 2) {u v : Word ν'} {u' v' : Word ν''}
    {f : Module.End ℝ (Pol ν')} {g : Module.End ℝ (Pol ν'')} (hf : f ∈ operators C ν' u v)
    (hg : g ∈ operators C ν'' u' v') :
    juxt ν' ν'' f g ∈
      operators C (ν' + ν'') (appendWord ν' ν'' u u') (appendWord ν' ν'' v v') := by
  rw [mem_operators_iff C hC] at hf hg ⊢
  refine ⟨fun s hs x => juxt_mul_symmetricPart ν' ν'' hf.1 hg.1 hs x, fun x => ?_⟩
  rw [entryRoots_appendWord, entryRoots_appendWord, mul_right_comm _ (crossRoots C) x,
    mul_comm (_ * x) (crossRoots C), juxt_mul ν' ν'' hf.1 hg.1 (permLevels_crossRoots C),
    mul_comm _ (crossRoots C)]
  exact mul_dvd_mul_left _ (juxt_dvd ν' ν'' hf.2 hg.2 x)

/-- The juxtaposition of graded operators has the sum of the degrees. -/
theorem juxt_mem_gradedOperators (hC : ∀ i, C.pairing i i = 2) {u v : Word ν'}
    {u' v' : Word ν''} {M M' : ℤ} {f : Module.End ℝ (Pol ν')} {g : Module.End ℝ (Pol ν'')}
    (hf : f ∈ gradedOperators C ν' u v M) (hg : g ∈ gradedOperators C ν'' u' v' M') :
    juxt ν' ν'' f g ∈
      gradedOperators C (ν' + ν'') (appendWord ν' ν'' u u') (appendWord ν' ν'' v v') (M + M') := by
  refine ⟨juxt_mem_operators C hC hf.1 hg.1, ?_⟩
  rcases exists_shiftsDegree_of_mem_shiftMaps C hf.2 with rfl | ⟨m, rfl, hm⟩
  · rw [map_zero, LinearMap.zero_apply]; exact zero_mem _
  rcases exists_shiftsDegree_of_mem_shiftMaps C hg.2 with rfl | ⟨m', rfl, hm'⟩
  · rw [map_zero]; exact zero_mem _
  rw [← operatorDegree_appendWord]
  exact mem_shiftMaps_of_shiftsDegree C _ _ (hm.juxt hm')

/-- Juxtapositions are graded operators between concatenations. -/
theorem juxtHom_le_gradedOperators (hC : ∀ i, C.pairing i i = 2) (u v : Word ν' × Word ν'')
    (N : ℤ) :
    juxtHom C ν' ν'' u v N ≤
      gradedOperators C (ν' + ν'') (appendWord ν' ν'' u.1 u.2) (appendWord ν' ν'' v.1 v.2) N :=
  Submodule.span_le.2 fun _ ⟨_, _, _, _, h, hf, hg, e⟩ =>
    e ▸ h ▸ juxt_mem_gradedOperators C hC hf hg

/-- Composites of juxtapositions are juxtapositions. -/
theorem mul_mem_juxtHom (hC : ∀ i, C.pairing i i = 2) {u v w : Word ν' × Word ν''} {N M : ℤ}
    {X Y : Module.End ℝ (Pol (ν' + ν''))} (hX : X ∈ juxtHom C ν' ν'' u v N)
    (hY : Y ∈ juxtHom C ν' ν'' v w M) : Y * X ∈ juxtHom C ν' ν'' u w (N + M) := by
  induction hX using Submodule.span_induction with
  | mem X hX =>
    obtain ⟨a, b, f, g, h, hf, hg, rfl⟩ := hX
    induction hY using Submodule.span_induction with
    | mem Y hY =>
      obtain ⟨a', b', f', g', h', hf', hg', rfl⟩ := hY
      rw [juxt_mul_juxt]
      exact Submodule.subset_span ⟨a + a', b + b', _, _, by omega,
        mul_mem_gradedOperators C hC hf hf', mul_mem_gradedOperators C hC hg hg', rfl⟩
    | zero => simp
    | add Y Y' _ _ h1 h2 => rw [add_mul]; exact add_mem h1 h2
    | smul r Y _ h1 => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r h1
  | zero => simp
  | add X X' _ _ h1 h2 => rw [mul_add]; exact add_mem h1 h2
  | smul r X _ h1 => rw [mul_smul_comm]; exact Submodule.smul_mem _ r h1

/-- The span of the juxtapositions is the space of operators between concatenations linear over
the polynomials symmetric in both parts. -/
theorem mem_juxtOperators_iff (hC : ∀ i, C.pairing i i = 2) {u v : Word ν' × Word ν''}
    {X : Module.End ℝ (Pol (ν' + ν''))} :
    X ∈ juxtOperators C ν' ν'' u v ↔
      (∀ s, (∀ σ τ, permLevels (glueLevels ν' ν'' σ τ) s = s) → ∀ x, X (s * x) = s * X x) ∧
        ∀ x, entryRoots C (ν' + ν'') (appendWord ν' ν'' v.1 v.2) ∣
          X (entryRoots C (ν' + ν'') (appendWord ν' ν'' u.1 u.2) * x) := by
  rw [juxtOperators, operators_eq_divOperators C hC, operators_eq_divOperators C hC,
    mem_span_juxt_iff ν' ν'' (entryRoots_ne_zero C _) (entryRoots_ne_zero C _)]
  refine and_congr_right fun hlin => forall_congr' fun x => ?_
  rw [entryRoots_appendWord, entryRoots_appendWord, mul_right_comm _ (crossRoots C) x,
    mul_comm (_ * x) (crossRoots C), hlin _ (permLevels_crossRoots C),
    mul_comm _ (crossRoots C)]
  exact (mul_dvd_mul_iff_left (crossRoots_ne_zero C)).symm

/-- Every sum of juxtapositions is a sum of homogeneous ones. -/
theorem juxtOperators_le_iSup_juxtHom (hC : ∀ i, C.pairing i i = 2)
    (u v : Word ν' × Word ν'') :
    juxtOperators C ν' ν'' u v ≤ ⨆ N, juxtHom C ν' ν'' u v N := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨f, hf, g, hg, rfl⟩
  have hf' := operators_le_iSup_gradedOperators C hC u.1 v.1 hf
  have hg' := operators_le_iSup_gradedOperators C hC u.2 v.2 hg
  induction hf' using Submodule.iSup_induction' with
  | mem M f hf' =>
    induction hg' using Submodule.iSup_induction' with
    | mem M' g hg' =>
      exact Submodule.mem_iSup_of_mem (M + M')
        (Submodule.subset_span ⟨M, M', f, g, rfl, hf', hg', rfl⟩)
    | zero => simp
    | add g g' hg₁ hg₂ h1 h2 =>
      simp only [map_add, SetLike.mem_coe]
      exact add_mem (h1 ((iSup_le fun _ => inf_le_left :
          (⨆ N, gradedOperators C ν'' u.2 v.2 N) ≤ operators C ν'' u.2 v.2) hg₁))
        (h2 ((iSup_le fun _ => inf_le_left :
          (⨆ N, gradedOperators C ν'' u.2 v.2 N) ≤ operators C ν'' u.2 v.2) hg₂))
  | zero => simp
  | add f f' hf₁ hf₂ h1 h2 =>
    simp only [map_add, LinearMap.add_apply, SetLike.mem_coe]
    exact add_mem (h1 ((iSup_le fun _ => inf_le_left :
        (⨆ N, gradedOperators C ν' u.1 v.1 N) ≤ operators C ν' u.1 v.1) hf₁))
      (h2 ((iSup_le fun _ => inf_le_left :
        (⨆ N, gradedOperators C ν' u.1 v.1 N) ≤ operators C ν' u.1 v.1) hf₂))

/-- Juxtapositions of a given degree are juxtapositions of operators. -/
theorem juxtHom_le_juxtOperators (u v : Word ν' × Word ν'') (N : ℤ) :
    juxtHom C ν' ν'' u v N ≤ juxtOperators C ν' ν'' u v :=
  Submodule.span_le.2 fun _ ⟨_, _, _, _, _, hf, hg, e⟩ =>
    e ▸ Submodule.subset_span (Set.mem_image2_of_mem hf.1 hg.1)

end PositivityRoute

end QuantumGroup

end
