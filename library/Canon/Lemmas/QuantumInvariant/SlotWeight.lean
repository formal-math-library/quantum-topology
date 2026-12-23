/-
The colours of the states of a closed braid are constant along its components.
-/
import Canon.QuantumInvariant.LinkValue

/-!
# Colours along the components of a closed braid

Let the basis `ι` of a module be coloured by `col`, and let the matrix in the place of the
braiding send the block of colours `(μ, ν)` of the tensor square to the block `(ν, μ)`, as the
braiding of a sum of modules does.  Then the operator of a braid word carries a state to states
whose colours are those of the first, permuted by the permutation of the word.  If moreover the
matrix applied to every factor preserves the colours, a state with a diagonal entry that is not
zero has a constant colour on each component of the closure, and the weight that the state sum
`QuantumInvariant.IsLinkValue.braidValue` gives to a component may be read at any of its slots.
-/

namespace QuantumInvariant

open IsLinkValue

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K]
  {W : Type*} (col : ι → W)

omit [Fintype ι] in
/-- A matrix that exchanges the colours, applied in the slots `i` and `i + 1`, carries a state
to states with the colours of these two slots exchanged. -/
theorem col_comp_eq_of_siteOp_ne_zero {X : Matrix (ι × ι) (ι × ι) K}
    (hX : ∀ p q, X p q ≠ 0 → col p.1 = col q.2 ∧ col p.2 = col q.1) (i : Fin (n - 1))
    (f g : Fin n → ι) (h : siteOp i X f g ≠ 0) :
    col ∘ g = col ∘ f ∘ Braid.BraidGroup.adjSwap n i := by
  set a : Fin n := ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ with ha
  set b : Fin n := ⟨i.val.succ, Nat.add_lt_of_lt_sub i.isLt⟩ with hb
  have hswap : Braid.BraidGroup.adjSwap n i = Equiv.swap a b := rfl
  have hval : siteOp i X f g =
      if ∀ j : Fin n, j.val ≠ i.val → j.val ≠ i.val.succ → f j = g j then
        X (f a, f b) (g a, g b) else 0 := rfl
  rw [hval] at h
  split_ifs at h with h1
  · obtain ⟨h2, h3⟩ := hX _ _ h
    funext j
    rw [hswap]
    by_cases hja : j = a
    · subst hja
      simpa using h3.symm
    · by_cases hjb : j = b
      · subst hjb
        simpa using h2.symm
      · have h4 : j.val ≠ i.val := fun hh => hja (Fin.ext hh)
        have h5 : j.val ≠ i.val.succ := fun hh => hjb (Fin.ext hh)
        simp [Equiv.swap_apply_of_ne_of_ne hja hjb, h1 j h4 h5]
  · exact absurd rfl h

/-- The inverse of a matrix that exchanges the colours exchanges the colours. -/
theorem col_eq_of_inv_ne_zero {c : Matrix (ι × ι) (ι × ι) K}
    (hc : ∀ p q, c p q ≠ 0 → col p.1 = col q.2 ∧ col p.2 = col q.1) (p q : ι × ι)
    (h : c⁻¹ p q ≠ 0) : col p.1 = col q.2 ∧ col p.2 = col q.1 := by
  classical
  by_cases hdet : IsUnit c.det
  · -- the diagonal matrix of a function of the pair of colours
    let T : ι × ι → W × W := fun p => (col p.1, col p.2)
    let D : (W × W → K) → Matrix (ι × ι) (ι × ι) K := fun φ => Matrix.diagonal fun p => φ (T p)
    have h1 : ∀ φ : W × W → K, D φ * c = c * D (φ ∘ Prod.swap) := by
      intro φ
      ext x y
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases hxy : c x y = 0
      · rw [hxy, mul_zero, zero_mul]
      · obtain ⟨h2, h3⟩ := hc x y hxy
        have : T x = Prod.swap (T y) := Prod.ext h2 h3
        rw [Function.comp_apply, ← this, mul_comm]
    have h2 : ∀ φ : W × W → K, c⁻¹ * D φ = D (φ ∘ Prod.swap) * c⁻¹ := by
      intro φ
      calc c⁻¹ * D φ = c⁻¹ * (D φ * c) * c⁻¹ := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
        _ = D (φ ∘ Prod.swap) * c⁻¹ := by
            rw [h1, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
    have h3 : c⁻¹ p q * (if T q = T q then (1 : K) else 0) =
        (if Prod.swap (T p) = T q then (1 : K) else 0) * c⁻¹ p q := by
      have h4 := congrFun (congrFun (h2 fun t => if t = T q then 1 else 0) p) q
      rwa [Matrix.mul_diagonal, Matrix.diagonal_mul] at h4
    rw [if_pos rfl, mul_one] at h3
    by_cases h4 : Prod.swap (T p) = T q
    · exact ⟨congrArg Prod.snd h4, congrArg Prod.fst h4⟩
    · rw [if_neg h4, zero_mul] at h3
      exact absurd h3 h
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ hdet] at h
    exact absurd rfl h

/-- The operator of a braid word, for a matrix that exchanges the colours, carries a state to
states whose colours are those of the first, permuted by the permutation of the word. -/
theorem col_comp_eq_of_wordOp_ne_zero {c : Matrix (ι × ι) (ι × ι) K}
    (hc : ∀ p q, c p q ≠ 0 → col p.1 = col q.2 ∧ col p.2 = col q.1)
    (w : List (Fin (n - 1) × Bool)) (f g : Fin n → ι) (h : wordOp c w f g ≠ 0) :
    col ∘ g = col ∘ f ∘ Braid.strandPerm w := by
  induction w generalizing f g with
  | nil =>
    have h1 : wordOp c ([] : List (Fin (n - 1) × Bool)) = 1 := rfl
    rw [h1, Matrix.one_apply] at h
    split_ifs at h with h2
    · rw [h2, Braid.strandPerm_nil, Equiv.Perm.coe_one, Function.comp_id]
    · exact absurd rfl h
  | cons l w ih =>
    have h1 : wordOp c (l :: w) = wordOp c w * siteOp l.1 (if l.2 then c else c⁻¹) := rfl
    have hs : Braid.strandPerm (l :: w) = Braid.strandPerm w * Braid.BraidGroup.adjSwap n l.1 :=
      rfl
    rw [h1, Matrix.mul_apply] at h
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h2 := ih f k (left_ne_zero_of_mul hk)
    have hX : ∀ p q, (if l.2 then c else c⁻¹ : Matrix (ι × ι) (ι × ι) K) p q ≠ 0 →
        col p.1 = col q.2 ∧ col p.2 = col q.1 := by
      split_ifs
      · exact hc
      · exact col_eq_of_inv_ne_zero col hc
    have h3 := col_comp_eq_of_siteOp_ne_zero col hX l.1 k g (right_ne_zero_of_mul hk)
    funext x
    have h4 := congrFun h3 x
    have h5 := congrFun h2 (Braid.BraidGroup.adjSwap n l.1 x)
    simp only [Function.comp_apply] at h4 h5 ⊢
    rw [h4, h5, hs, Equiv.Perm.coe_mul, Function.comp_apply]

/-- A state with a diagonal entry that is not zero, for the operator of a braid word followed
by a matrix on every factor that preserves the colours, has the same colour at two slots of one
component of the closure. -/
theorem col_eq_of_powOp_mul_wordOp_ne_zero {G : Matrix ι ι K}
    (hG : ∀ a b, G a b ≠ 0 → col a = col b) {c : Matrix (ι × ι) (ι × ι) K}
    (hc : ∀ p q, c p q ≠ 0 → col p.1 = col q.2 ∧ col p.2 = col q.1)
    (w : List (Fin (n - 1) × Bool)) (f : Fin n → ι)
    (h : (powOp G * wordOp c w : Matrix (Fin n → ι) (Fin n → ι) K) f f ≠ 0) (j j' : Fin n)
    (hj : ReshetikhinTuraev.Component.mk w j = ReshetikhinTuraev.Component.mk w j') :
    col (f j) = col (f j') := by
  rw [Matrix.mul_apply] at h
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h1 : col ∘ f = col ∘ k := by
    funext x
    have h2 : powOp G f k ≠ 0 := left_ne_zero_of_mul hk
    have h3 : ∏ y, G (f y) (k y) ≠ 0 := h2
    exact hG _ _ (Finset.prod_ne_zero_iff.1 h3 x (Finset.mem_univ x))
  have h2 : col ∘ f = col ∘ f ∘ Braid.strandPerm w := by
    have h3 := col_comp_eq_of_wordOp_ne_zero col hc w k f (right_ne_zero_of_mul hk)
    funext x
    have h4 := congrFun h3 x
    have h5 := congrFun h1 (Braid.strandPerm w x)
    simp only [Function.comp_apply] at h4 h5 ⊢
    rw [h4, h5]
  have h3 : ∀ (m : ℕ) (x : Fin n), col (f ((Braid.strandPerm w ^ m) x)) = col (f x) := by
    intro m
    induction m with
    | zero => intro x; simp
    | succ m ih =>
      intro x
      rw [pow_succ, Equiv.Perm.coe_mul, Function.comp_apply, ih]
      exact (congrFun h2 x).symm
  obtain ⟨m, hm⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq (Quotient.exact hj)
  rw [← hm, h3]

omit [Fintype ι] [DecidableEq ι] in
/-- Each component of the closure of a braid word has exactly one first slot, a slot with no
slot of the same component before it: a product over the first slots of a function of their
components is the product over the components. -/
theorem prod_first_slot (w : List (Fin (n - 1) × Bool))
    (θ : ReshetikhinTuraev.Component w → K) :
    (∏ j : Fin n,
        if ∀ i : Fin j.val, ReshetikhinTuraev.Component.mk w (Fin.castLE j.isLt.le i) ≠
            ReshetikhinTuraev.Component.mk w j then
          θ (ReshetikhinTuraev.Component.mk w j)
        else 1) = ∏ k, θ k := by
  classical
  set mk := ReshetikhinTuraev.Component.mk w with hmk
  rw [← Finset.prod_filter]
  refine Finset.prod_nbij mk ?_ ?_ ?_ ?_
  · intro j _
    exact Finset.mem_univ _
  · intro j hj j' hj' h
    have hj1 := (Finset.mem_filter.1 hj).2
    have hj2 := (Finset.mem_filter.1 hj').2
    rcases lt_trichotomy j j' with hlt | heq | hgt
    · exact absurd (by simpa using h) (hj2 ⟨j.val, hlt⟩)
    · exact heq
    · exact absurd (by simpa using h.symm) (hj1 ⟨j'.val, hgt⟩)
  · intro k _
    obtain ⟨a, rfl⟩ := Quotient.exists_rep k
    have hne : (Finset.univ.filter fun j : Fin n => mk j = mk a).Nonempty :=
      ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
    set j := (Finset.univ.filter fun j : Fin n => mk j = mk a).min' hne with hj
    have hjmem : mk j = mk a := (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2
    refine ⟨j, ?_, hjmem⟩
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
    intro i hi
    have hmem : Fin.castLE j.isLt.le i ∈ Finset.univ.filter fun j : Fin n => mk j = mk a :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hi.trans hjmem⟩
    have hle := Finset.min'_le _ _ hmem
    have hlt : (Fin.castLE j.isLt.le i) < j := i.isLt
    exact absurd hle (not_le.2 hlt)
  · intro j _
    rfl

/-- The weight of a component of the closure may be read at any of its slots: if the matrix on
every factor preserves the colours and the matrix in the place of the braiding exchanges them,
the weighted trace of the state sum, where the weight of a component is read at its first slot,
is the same sum with the weight of each component `k` read at a slot `σ k` of it. -/
theorem sum_first_slot_mul_eq_sum_section {G : Matrix ι ι K}
    (hG : ∀ a b, G a b ≠ 0 → col a = col b) {c : Matrix (ι × ι) (ι × ι) K}
    (hc : ∀ p q, c p q ≠ 0 → col p.1 = col q.2 ∧ col p.2 = col q.1)
    (w : List (Fin (n - 1) × Bool)) (ω : ReshetikhinTuraev.Component w → W → K)
    (σ : ReshetikhinTuraev.Component w → Fin n)
    (hσ : ∀ k, ReshetikhinTuraev.Component.mk w (σ k) = k) :
    ∑ f : Fin n → ι,
      (∏ j : Fin n,
          if ∀ i : Fin j.val, ReshetikhinTuraev.Component.mk w (Fin.castLE j.isLt.le i) ≠
              ReshetikhinTuraev.Component.mk w j then
            ω (ReshetikhinTuraev.Component.mk w j) (col (f j))
          else 1) *
        (powOp G * wordOp c w : Matrix (Fin n → ι) (Fin n → ι) K) f f =
      ∑ f : Fin n → ι, (∏ k, ω k (col (f (σ k)))) *
        (powOp G * wordOp c w : Matrix (Fin n → ι) (Fin n → ι) K) f f := by
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases h : (powOp G * wordOp c w : Matrix (Fin n → ι) (Fin n → ι) K) f f = 0
  · rw [h, mul_zero, mul_zero]
  · congr 1
    rw [← prod_first_slot w fun k => ω k (col (f (σ k)))]
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs
    · rw [col_eq_of_powOp_mul_wordOp_ne_zero col hG hc w f h j
        (σ (ReshetikhinTuraev.Component.mk w j)) (hσ _).symm]
    · rfl

end QuantumInvariant
