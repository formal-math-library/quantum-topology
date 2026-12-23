import Canon.Lemmas.SUnitEquation.Gauge

/-!
# The subspace theorem for the unit equation

Reduction of the subspace theorem for the `S`-unit equation `x_1 + ⋯ + x_N = 1` to the parametric
subspace theorem for systems of linear forms with integer coefficients.

For a solution `x` put `x_0 = 1` and, for every place `v` in `S` or infinite, let `i v` be an index
in `{0, …, N}` for which `|x_j|_v` is largest. The product `Q` of these largest values bounds the
heights of the coordinates, so by Northcott's theorem only finitely many solutions have `Q` below
a given bound. For the others the `N` numbers `x_j`, `j ≠ i v`, are the values at `x` of the forms
of the system `unitForm (i v)` (the coordinates, with the coordinate `i v` replaced by the sum of
all coordinates), and their absolute values are `Q ^ e v j` with exponents of sum `-1` over all
places. Rounding the exponents up on a grid leaves finitely many systems of exponents, each of
negative sum, and the parametric theorem applies to each of them.
-/

open NumberField

namespace SUnitEquation

variable {K : Type*} [Field K] [NumberField K] {S : Finset (FinitePlace K)}

section Abv

/-- The absolute value at a place of a non-zero number is positive. -/
private theorem abv_pos_aux (v : Place K S) {x : K} (hx : x ≠ 0) : 0 < abv v x := by
  rcases v with w | w
  · exact pow_pos (w.pos_iff.mpr hx) _
  · exact FinitePlace.pos_iff.mpr hx

/-- The absolute value of `1` at a place is `1`. -/
private theorem abv_one_aux (v : Place K S) : abv v (1 : K) = 1 := by
  rcases v with w | w
  · show w (1 : K) ^ w.mult = 1
    rw [map_one, one_pow]
  · exact map_one (w : FinitePlace K)

/-- An `S`-unit is an `S`-integer. -/
private theorem IsSUnit.isSInteger_aux {x : K} (hx : IsSUnit K S x) : IsSInteger K S x :=
  fun w hw => (hx.2 w hw).le

/-- The product formula for an `S`-unit: the product of its absolute values at the infinite
places and at the places of `S` is `1`. -/
private theorem prod_abv_eq_one_aux {x : K} (hx : IsSUnit K S x) :
    ∏ v : Place K S, abv v x = 1 := by
  have h := prod_abs_eq_one hx.1
  have hfin : ∏ᶠ w : FinitePlace K, w x = ∏ w ∈ S, w x :=
    finprod_eq_prod_of_mulSupport_subset _ fun w hw => by
      by_contra hwS
      exact hw (hx.2 w hwS)
  rw [hfin] at h
  rw [Fintype.prod_sum_type, ← h]
  congr 1
  exact Finset.prod_coe_sort S fun w => w x

/-- The height of an `S`-unit is the product over the infinite places and the places of `S` of
the larger of `1` and its absolute value. -/
private theorem mulHeight₁_eq_prod_aux {x : K} (hx : IsSUnit K S x) :
    Height.mulHeight₁ x = ∏ v : Place K S, max (abv v x) 1 := by
  have hfin : ∏ᶠ w : FinitePlace K, max (w x) 1 = ∏ w ∈ S, max (w x) 1 :=
    finprod_eq_prod_of_mulSupport_subset _ fun w hw => by
      by_contra hwS
      exact hw (show max (w x) 1 = 1 by rw [hx.2 w hwS, max_self])
  rw [mulHeight₁_eq, hfin, Fintype.prod_sum_type]
  congr 1
  · refine Finset.prod_congr rfl fun w _ => ?_
    show max (w x) 1 ^ w.mult = max (w x ^ w.mult) 1
    rcases le_total (w x) 1 with h | h
    · rw [max_eq_right h, max_eq_right (pow_le_one₀ (apply_nonneg w x) h), one_pow]
    · rw [max_eq_left h, max_eq_left (one_le_pow₀ h)]
  · exact (Finset.prod_coe_sort S fun w => max (w x) 1).symm

end Abv

section Forms

variable {N : ℕ}

/-- The system of forms for the choice `i` of a coordinate of `x_0 = 1, x_1, …, x_N`: the
coordinates `X_j`, with `X_i` replaced by the sum of all coordinates when `i` is not `0`
(`none` stands for the index `0`). -/
def unitForm (i : Option (Fin N)) : Matrix (Fin N) (Fin N) ℤ :=
  fun j k => if some j = i then 1 else if j = k then 1 else 0

/-- The systems `unitForm i` have determinant `1`. -/
theorem det_unitForm (i : Option (Fin N)) : (unitForm i).det = 1 := by
  rcases i with _ | j₀
  · have h : unitForm (none : Option (Fin N)) = 1 := by
      ext j k
      simp [unitForm, Matrix.one_apply]
    rw [h, Matrix.det_one]
  · have h : unitForm (some j₀) = (1 : Matrix (Fin N) (Fin N) ℤ).updateRow j₀
        (∑ k, (1 : ℤ) • (1 : Matrix (Fin N) (Fin N) ℤ) k) := by
      ext j k
      by_cases hj : j = j₀
      · subst hj
        rw [Matrix.updateRow_self, Finset.sum_apply]
        simp [unitForm, Matrix.one_apply]
      · simp [unitForm, Matrix.updateRow_apply, hj, Matrix.one_apply]
    rw [h, Matrix.det_updateRow_sum, Matrix.det_one, one_smul]

omit [NumberField K] in
/-- The value of the `j`-th form of `unitForm i`: the sum of the coordinates if `j = i`, the
`j`-th coordinate otherwise. -/
theorem sum_unitForm_mul (i : Option (Fin N)) (j : Fin N) (x : Fin N → K) :
    ∑ k, ((unitForm i j k : ℤ) : K) * x k = if some j = i then ∑ k, x k else x j := by
  unfold unitForm
  split_ifs with h
  · simp
  · simp

/-- The absolute values of the forms of `unitForm (i v)` at a point whose coordinates have the
sum `1`. -/
theorem formAbv_unitForm (i : Place K S → Option (Fin N)) (v : Place K S) (j : Fin N)
    {x : Fin N → K} (hx : ∑ k, x k = 1) :
    formAbv (fun v => unitForm (i v)) v j x = if some j = i v then 1 else abv v (x j) := by
  unfold formAbv
  rw [sum_unitForm_mul, hx]
  split_ifs
  · exact abv_one_aux v
  · rfl

end Forms

section Analysis

variable {N : ℕ}

/-- Analysis of one solution `x` of the unit equation. There is a real `Q ≥ 1` bounding the
heights of the coordinates; if `Q > 1`, there are a choice `i v` of an index for every place and
exponents `e v j` in `[-1, 1]` of sum `-1` such that the forms of the systems `unitForm (i v)`
have the absolute values `Q ^ e v j` at `x`. -/
theorem exists_exponents_of_sum_eq_one {x : Fin N → K} (hu : ∀ j, IsSUnit K S (x j))
    (hsum : ∑ j, x j = 1) :
    ∃ Q : ℝ, 1 ≤ Q ∧ (∀ j, Height.mulHeight₁ (x j) ≤ Q) ∧
      (1 < Q → ∃ (i : Place K S → Option (Fin N)) (e : Place K S → Fin N → ℝ),
        (∀ v j, -1 ≤ e v j ∧ e v j ≤ 1) ∧ ∑ v, ∑ j, e v j = -1 ∧
        ∀ v j, formAbv (fun v => unitForm (i v)) v j x = Q ^ e v j) := by
  classical
  -- the vector `x_0 = 1, x_1, …, x_N`
  set x' : Option (Fin N) → K := fun o => o.elim 1 x with hx'
  have hx'0 : ∀ o, x' o ≠ 0 := by
    rintro (_ | j)
    · exact one_ne_zero
    · exact (hu j).1
  have hmax : ∀ v : Place K S, ∃ o₀, ∀ o, abv v (x' o) ≤ abv v (x' o₀) :=
    fun v => Finite.exists_max _
  choose i hi using hmax
  have h1 : ∀ v : Place K S, 1 ≤ abv v (x' (i v)) := fun v => by
    have h := hi v none
    rwa [show x' none = 1 from rfl, abv_one_aux] at h
  have hpos : ∀ (v : Place K S) (o : Option (Fin N)), 0 < abv v (x' o) :=
    fun v o => abv_pos_aux v (hx'0 o)
  refine ⟨∏ v, abv v (x' (i v)), ?_, fun j => ?_, fun hQ => ?_⟩
  · simpa using Finset.prod_le_prod (s := Finset.univ) (f := fun _ : Place K S => (1 : ℝ))
      (fun _ _ => zero_le_one) (fun v _ => h1 v)
  · rw [mulHeight₁_eq_prod_aux (hu j)]
    exact Finset.prod_le_prod (fun v _ => le_max_of_le_right zero_le_one)
      (fun v _ => max_le (hi v (some j)) (h1 v))
  · set Q := ∏ v, abv v (x' (i v)) with hQdef
    have hℓ : 0 < Real.log Q := Real.log_pos hQ
    set γ : Place K S → Option (Fin N) → ℝ :=
      fun v o => Real.log (abv v (x' o)) / Real.log Q with hγ
    have hb : ∀ v o, γ v o ≤ γ v (i v) := fun v o =>
      div_le_div_of_nonneg_right (Real.log_le_log (hpos v o) (hi v o)) hℓ.le
    have hc : ∀ v, 0 ≤ γ v (i v) := fun v => div_nonneg (Real.log_nonneg (h1 v)) hℓ.le
    have hd : ∑ v, γ v (i v) = 1 := by
      rw [← Finset.sum_div, ← Real.log_prod fun v _ => (hpos v (i v)).ne', div_self hℓ.ne']
    have he : ∀ j, ∑ v, γ v (some j) = 0 := fun j => by
      rw [← Finset.sum_div, ← Real.log_prod fun v _ => (hpos v (some j)).ne',
        show ∏ v, abv v (x' (some j)) = 1 from prod_abv_eq_one_aux (hu j), Real.log_one, zero_div]
    have hnone : ∀ v, γ v none = 0 := fun v => by
      show Real.log (abv v (1 : K)) / Real.log Q = 0
      rw [abv_one_aux, Real.log_one, zero_div]
    have hg1 : ∀ v o, γ v o ≤ 1 := fun v o =>
      (hb v o).trans (hd ▸ Finset.single_le_sum (fun w _ => hc w) (Finset.mem_univ v))
    have hf : ∀ v j, -1 ≤ γ v (some j) := fun v j => by
      have h2 := Finset.add_sum_erase Finset.univ (fun w => γ w (some j)) (Finset.mem_univ v)
      have h3 : ∑ w ∈ Finset.univ.erase v, γ w (some j) ≤
          ∑ w ∈ Finset.univ.erase v, γ w (i w) := Finset.sum_le_sum fun w _ => hb w _
      have h4 : ∑ w ∈ Finset.univ.erase v, γ w (i w) ≤ ∑ w, γ w (i w) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun w _ _ => hc w
      rw [he j] at h2
      linarith
    refine ⟨i, fun v j => if some j = i v then 0 else γ v (some j), fun v j => ?_, ?_,
      fun v j => ?_⟩
    · beta_reduce
      split_ifs
      · constructor <;> norm_num
      · exact ⟨hf v j, hg1 v _⟩
    · have hrow : ∀ v, ∑ j, (if some j = i v then 0 else γ v (some j)) =
          ∑ j, γ v (some j) - γ v (i v) := by
        intro v
        rcases hiv : i v with _ | j₀
        · simp [hnone]
        · have h : ∀ j, (if some j = some j₀ then 0 else γ v (some j)) =
              γ v (some j) - (if j = j₀ then γ v (some j₀) else 0) := by
            intro j
            by_cases h : j = j₀
            · simp [h]
            · simp [h]
          rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_sub_distrib,
            Finset.sum_ite_eq' Finset.univ j₀]
          simp
      rw [Finset.sum_congr rfl fun v _ => hrow v, Finset.sum_sub_distrib, Finset.sum_comm,
        Finset.sum_congr rfl fun j _ => he j, hd]
      simp
    · rw [formAbv_unitForm i v j hsum]
      beta_reduce
      split_ifs with h
      · rw [Real.rpow_zero]
      · have hQ0 : 0 < Q := lt_trans zero_lt_one hQ
        have hlog : Real.log Q * (Real.log (abv v (x' (some j))) / Real.log Q) =
            Real.log (abv v (x' (some j))) := by
          field_simp
        show abv v (x' (some j)) = Q ^ (Real.log (abv v (x' (some j))) / Real.log Q)
        rw [Real.rpow_def_of_pos hQ0, hlog, Real.exp_log (hpos v _)]

end Analysis

section Reduction

variable {N : ℕ}

/-- Rounding a real of `[-1, 1]` up on the grid of mesh `1 / G`. -/
private theorem exists_int_round (G : ℕ) (hG : 0 < G) {e : ℝ} (he : -1 ≤ e ∧ e ≤ 1) :
    ∃ m : ℤ, m ∈ Finset.Icc (-(G : ℤ)) G ∧ e ≤ (m : ℝ) / G ∧ (m : ℝ) / G ≤ e + 1 / G := by
  have hG' : (0 : ℝ) < G := Nat.cast_pos.mpr hG
  have h1 := Int.le_ceil ((G : ℝ) * e)
  have h2 := Int.ceil_lt_add_one ((G : ℝ) * e)
  refine ⟨⌈(G : ℝ) * e⌉, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_, ?_⟩
  · have h3 : ((-(G : ℤ) : ℤ) : ℝ) ≤ ⌈(G : ℝ) * e⌉ := by
      push_cast
      nlinarith [he.1]
    exact Int.cast_le.mp h3
  · refine Int.ceil_le.mpr ?_
    push_cast
    nlinarith [he.2]
  · rw [le_div_iff₀ hG']
    linarith
  · rw [div_le_iff₀ hG', add_mul, one_div, inv_mul_cancel₀ hG'.ne']
    linarith

variable (K S) in
/-- **The subspace theorem for the unit equation, from the parametric subspace theorem.** If the
parametric subspace theorem holds for the systems of integer forms in `N ≥ 2` variables, then
finitely many proper subspaces of `K ^ N` contain every point with `S`-unit coordinates of
sum `1`. -/
theorem exists_finset_submodule_of_sum_eq_one_of_parametric (hN : 2 ≤ N)
    (hPAR : ∀ L : Place K S → Matrix (Fin N) (Fin N) ℤ, (∀ v, (L v).det ≠ 0) →
      ∀ c : Place K S → Fin N → ℝ, ∑ v, ∑ i, c v i = 0 → ∀ θ : ℝ, 0 < θ →
        ∃ Q₀ : ℝ, ∃ 𝒯 : Finset (Submodule K (Fin N → K)), (∀ T ∈ 𝒯, T ≠ ⊤) ∧
          ∀ Q : ℝ, Q₀ ≤ Q → ∀ x : Fin N → K, x ≠ 0 →
            InBox L (fun v i => Q ^ (c v i - θ)) 1 x → ∃ T ∈ 𝒯, x ∈ T) :
    ∃ 𝒯 : Finset (Submodule K (Fin N → K)), (∀ T ∈ 𝒯, T ≠ ⊤) ∧
      ∀ x : Fin N → K, (∀ i, IsSUnit K S (x i)) → ∑ i, x i = 1 → ∃ T ∈ 𝒯, x ∈ T := by
  classical
  have hN0 : 0 < N := by omega
  have hs : 0 < Fintype.card (Place K S) := Fintype.card_pos
  set s := Fintype.card (Place K S) with hsdef
  set G : ℕ := 4 * N * s with hGdef
  have hG : 0 < G := by positivity
  have hG' : (0 : ℝ) < G := Nat.cast_pos.mpr hG
  -- the sum of the rounded exponents `m / G`
  set σ : (Place K S → Fin N → ℤ) → ℝ := fun m => ∑ v, ∑ j, (m v j : ℝ) / G with hσ
  -- the parametric theorem for each choice of indices and each system of rounded exponents
  have key : ∀ d : (Place K S → Option (Fin N)) × (Place K S → Fin N → ℤ),
      ∃ Q₀ : ℝ, ∃ 𝒯 : Finset (Submodule K (Fin N → K)), (∀ T ∈ 𝒯, T ≠ ⊤) ∧
        (σ d.2 < 0 → ∀ Q : ℝ, Q₀ ≤ Q → ∀ x : Fin N → K, x ≠ 0 →
          InBox (fun v => unitForm (d.1 v)) (fun v j => Q ^ ((d.2 v j : ℝ) / G)) 1 x →
          ∃ T ∈ 𝒯, x ∈ T) := by
    rintro ⟨i, m⟩
    by_cases hσm : σ m < 0
    · have hNs : (0 : ℝ) < N * s := by positivity
      set θ : ℝ := -σ m / (N * s) with hθ
      have hθ0 : 0 < θ := div_pos (neg_pos.mpr hσm) hNs
      have hc : ∑ v : Place K S, ∑ j : Fin N, ((m v j : ℝ) / G + θ) = 0 := by
        have h1 : ∑ v : Place K S, ∑ j : Fin N, ((m v j : ℝ) / G + θ) = σ m + s * (N * θ) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, hσ, ← hsdef]
        rw [h1, hθ]
        field_simp
        ring
      obtain ⟨Q₀, 𝒯, h𝒯, h⟩ := hPAR (fun v => unitForm (i v))
        (fun v => by rw [det_unitForm]; exact one_ne_zero)
        (fun v j => (m v j : ℝ) / G + θ) hc θ hθ0
      refine ⟨Q₀, 𝒯, h𝒯, fun _ Q hQ x hx hbox => h Q hQ x hx ?_⟩
      simpa only [add_sub_cancel_right] using hbox
    · exact ⟨0, ∅, fun T hT => absurd hT (Finset.notMem_empty T), fun h => absurd h hσm⟩
  choose Q₀ 𝒯 h𝒯 hbox using key
  set D : Finset ((Place K S → Option (Fin N)) × (Place K S → Fin N → ℤ)) :=
    Finset.univ ×ˢ Fintype.piFinset fun _ => Fintype.piFinset fun _ => Finset.Icc (-(G : ℤ)) G
    with hD
  obtain ⟨B₀, hB₀⟩ := (D.image Q₀).exists_le
  have hBQ : ∀ d ∈ D, Q₀ d ≤ max 1 B₀ := fun d hd =>
    (hB₀ _ (Finset.mem_image_of_mem _ hd)).trans (le_max_right _ _)
  -- the solutions of small height
  have hfin := NumberField.finite_setOfPred_mulHeight₁_le K (max 1 B₀)
  refine ⟨(Fintype.piFinset fun _ : Fin N => hfin.toFinset).image
    (fun x => Submodule.span K {x}) ∪ D.biUnion 𝒯, ?_, ?_⟩
  · intro T hT
    rcases Finset.mem_union.mp hT with hT | hT
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hT
      intro htop
      have h1 : Module.finrank K (Submodule.span K {x}) ≤ 1 := by
        simpa using finrank_span_le_card (R := K) ({x} : Set (Fin N → K))
      rw [htop, finrank_top, Module.finrank_fin_fun] at h1
      omega
    · obtain ⟨d, -, hTd⟩ := Finset.mem_biUnion.mp hT
      exact h𝒯 d T hTd
  · intro x hu hsum
    obtain ⟨Q, hQ1, hht, hlarge⟩ := exists_exponents_of_sum_eq_one hu hsum
    by_cases hQB : Q ≤ max 1 B₀
    · refine ⟨Submodule.span K {x}, Finset.mem_union_left _ (Finset.mem_image_of_mem _ ?_),
        Submodule.mem_span_singleton_self x⟩
      exact Fintype.mem_piFinset.mpr fun j => hfin.mem_toFinset.mpr ((hht j).trans hQB)
    · rw [not_le] at hQB
      have hQgt : 1 < Q := lt_of_le_of_lt (le_max_left _ _) hQB
      obtain ⟨i, e, he, hesum, hform⟩ := hlarge hQgt
      have hround : ∀ v j, ∃ m : ℤ, m ∈ Finset.Icc (-(G : ℤ)) G ∧ e v j ≤ (m : ℝ) / G ∧
          (m : ℝ) / G ≤ e v j + 1 / G := fun v j => exists_int_round G hG (he v j)
      choose m hmI hm1 hm2 using hround
      have hmD : (i, m) ∈ D := Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Fintype.mem_piFinset.mpr fun v => Fintype.mem_piFinset.mpr fun j => hmI v j⟩
      have hσm : σ m < 0 := by
        have h1 : σ m ≤ ∑ v : Place K S, ∑ j : Fin N, (e v j + 1 / (G : ℝ)) :=
          Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun j _ => hm2 v j
        have h2 : ∑ v : Place K S, ∑ j : Fin N, (e v j + 1 / (G : ℝ)) = -1 + 1 / 4 := by
          have hNs : (0 : ℝ) < N * s := by positivity
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, ← hsdef]
          rw [hesum, hGdef]
          push_cast
          field_simp
        linarith
      have hx0 : x ≠ 0 := by
        rintro rfl
        simp at hsum
      obtain ⟨T, hT, hxT⟩ := hbox (i, m) hσm Q ((hBQ _ hmD).trans hQB.le) x hx0
        ⟨fun j => (hu j).isSInteger_aux, fun v j => by
          rw [one_mul, hform v j]
          exact Real.rpow_le_rpow_of_exponent_le hQ1 (hm1 v j)⟩
      exact ⟨T, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_, hmD, hT⟩), hxT⟩

end Reduction

end SUnitEquation
