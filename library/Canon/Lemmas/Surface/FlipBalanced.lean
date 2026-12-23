import Canon.Lemmas.Surface.FlipSide

/-!
# Balanced weights under a diagonal exchange

Let `side' = Surface.flipSide side f₁ k₁ f₂ k₂` be the labelling after the diagonal exchange at
the edge `i = side f₁ k₁ = side f₂ k₂`, the faces `f₁ ≠ f₂` having the sides `i, a, b` and
`i, c, d` counterclockwise, and let `i` be a side at these two places only.  This file packages
the lattice data of the coordinate change of the square root algebras:

* the value `x a - x b + x c - x d` of the edge form of a weight `x` against the basis weight of
  the diagonal, and its half on balanced weights;
* the exponent map as an isomorphism from the balanced weights of `side'` onto those of `side`.
-/

namespace Surface

variable {F E : Type*} [DecidableEq E] (side : F → Fin 3 → E) (f₁ : F) (k₁ : Fin 3) (f₂ : F)
  (k₂ : Fin 3)

/-- The edge form of a weight `x` against the basis weight of the diagonal of the square is
`x a - x b + x c - x d`. -/
theorem edgeForm_single_diag [Fintype F] (hf : f₁ ≠ f₂) (h₁₂ : side f₁ k₁ = side f₂ k₂)
    (hi : ∀ f k, side f k = side f₁ k₁ → (f = f₁ ∧ k = k₁) ∨ (f = f₂ ∧ k = k₂))
    (x : E → ℤ) :
    edgeForm side x (Pi.single (side f₁ k₁) 1) =
      x (side f₁ (k₁ + 1)) - x (side f₁ (k₁ + 2)) + x (side f₂ (k₂ + 1)) -
        x (side f₂ (k₂ + 2)) := by
  classical
  obtain ⟨ha, hb, hc, hd, hrest⟩ := side_ne_diag_of_only side f₁ k₁ f₂ k₂ hf hi
  rw [edgeForm_apply]
  have hmem₂ : f₂ ∈ (Finset.univ : Finset F).erase f₁ :=
    Finset.mem_erase.mpr ⟨hf.symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ f₁), ← Finset.add_sum_erase _ _ hmem₂]
  have hrest' : ∀ f ∈ ((Finset.univ : Finset F).erase f₁).erase f₂,
      ∑ k : Fin 3, (x (side f (k + 1)) * (Pi.single (side f₁ k₁) 1 : E → ℤ) (side f k) -
        x (side f k) * (Pi.single (side f₁ k₁) 1 : E → ℤ) (side f (k + 1))) = 0 := by
    intro f hfm
    have h₂ : f ≠ f₂ := (Finset.mem_erase.mp hfm).1
    have h₁ : f ≠ f₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hfm).2).1
    have hz : ∀ k, (Pi.single (side f₁ k₁) 1 : E → ℤ) (side f k) = 0 :=
      fun k => Pi.single_eq_of_ne (hrest f h₁ h₂ k) _
    simp only [hz, mul_zero, sub_zero, Finset.sum_const_zero]
  rw [Finset.sum_eq_zero hrest', add_zero, sum_fin_three_from _ k₁, sum_fin_three_from _ k₂]
  simp only [fin_three_add_one_add_one, fin_three_add_two_add_one]
  rw [← h₁₂, Pi.single_eq_same, Pi.single_eq_of_ne ha, Pi.single_eq_of_ne hb,
    Pi.single_eq_of_ne hc, Pi.single_eq_of_ne hd]
  ring

/-- On a balanced weight the edge form against the basis weight of the diagonal is even. -/
theorem even_edgeForm_single_diag [Fintype F] (hf : f₁ ≠ f₂) (h₁₂ : side f₁ k₁ = side f₂ k₂)
    (hi : ∀ f k, side f k = side f₁ k₁ → (f = f₁ ∧ k = k₁) ∨ (f = f₂ ∧ k = k₂))
    {x : E → ℤ} (hx : x ∈ balancedExponents side) :
    Even (edgeForm side x (Pi.single (side f₁ k₁) 1)) := by
  rw [edgeForm_single_diag side f₁ k₁ f₂ k₂ hf h₁₂ hi]
  have h1 := (even_sum_sides_iff x (side f₁) k₁).mp (hx f₁)
  have h2 := (even_sum_sides_iff x (side f₂) k₂).mp (hx f₂)
  rw [← h₁₂] at h2
  rw [Int.even_iff] at h1 h2 ⊢
  omega

omit [DecidableEq E] in
/-- Twice a weight is balanced. -/
theorem two_nsmul_mem_balancedExponents (x : E → ℤ) : 2 • x ∈ balancedExponents side := by
  intro f
  refine ⟨x (side f 0) + x (side f 1) + x (side f 2), ?_⟩
  simp only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- Twice the basis weight of the diagonal, as a balanced weight: the exponent of the square of
the generator of the diagonal. -/
def flipDirection : balancedExponents side :=
  ⟨2 • Pi.single (side f₁ k₁) 1, two_nsmul_mem_balancedExponents side _⟩

/-- The underlying weight of `flipDirection` is twice the basis weight of the diagonal. -/
theorem coe_flipDirection :
    (flipDirection side f₁ k₁ : E → ℤ) = 2 • Pi.single (side f₁ k₁) 1 :=
  rfl

/-- The edge form of a weight against twice the basis weight of the diagonal. -/
theorem edgeForm_flipDirection_right [Fintype F] (x : E → ℤ) :
    edgeForm side x (flipDirection side f₁ k₁ : E → ℤ) =
      2 * edgeForm side x (Pi.single (side f₁ k₁) 1) := by
  rw [coe_flipDirection, map_nsmul, nsmul_eq_mul, Nat.cast_ofNat]

/-- The edge form of twice the basis weight of the diagonal against a weight. -/
theorem edgeForm_flipDirection_left [Fintype F] (x : E → ℤ) :
    edgeForm side (flipDirection side f₁ k₁ : E → ℤ) x =
      -(2 * edgeForm side x (Pi.single (side f₁ k₁) 1)) := by
  rw [edgeForm_antisymm, edgeForm_flipDirection_right]

/-- The value of a balanced weight at the diagonal, as an additive map. -/
def flipHeight : balancedExponents side →+ ℤ :=
  (Pi.evalAddMonoidHom (fun _ : E => ℤ) (side f₁ k₁)).comp (balancedExponents side).subtype

/-- Twice the basis weight of the diagonal has the positive value `2` at the diagonal. -/
theorem flipHeight_flipDirection_pos :
    0 < flipHeight side f₁ k₁ (flipDirection side f₁ k₁) := by
  have h : flipHeight side f₁ k₁ (flipDirection side f₁ k₁) = 2 := by
    change (2 • Pi.single (side f₁ k₁) (1 : ℤ) : E → ℤ) (side f₁ k₁) = 2
    rw [Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul, Nat.cast_ofNat, mul_one]
  rw [h]
  exact two_pos

/-- The half of the edge form against the basis weight of the diagonal, as an additive map on
the balanced weights: `x ↦ (x a - x b + x c - x d) / 2`. -/
def flipShift [Fintype F] (hf : f₁ ≠ f₂) (h₁₂ : side f₁ k₁ = side f₂ k₂)
    (hi : ∀ f k, side f k = side f₁ k₁ → (f = f₁ ∧ k = k₁) ∨ (f = f₂ ∧ k = k₂)) :
    balancedExponents side →+ ℤ :=
  AddMonoidHom.mk' (fun x => edgeForm side x (Pi.single (side f₁ k₁) 1) / 2) fun x y => by
    rw [AddSubgroup.coe_add, map_add, AddMonoidHom.add_apply]
    exact Int.add_ediv_of_dvd_left
      (even_iff_two_dvd.mp (even_edgeForm_single_diag side f₁ k₁ f₂ k₂ hf h₁₂ hi x.2))

/-- The value of the half: `(x a - x b + x c - x d) / 2`. -/
theorem flipShift_apply [Fintype F] (hf : f₁ ≠ f₂) (h₁₂ : side f₁ k₁ = side f₂ k₂)
    (hi : ∀ f k, side f k = side f₁ k₁ → (f = f₁ ∧ k = k₁) ∨ (f = f₂ ∧ k = k₂))
    (x : balancedExponents side) :
    flipShift side f₁ k₁ f₂ k₂ hf h₁₂ hi x =
      ((x : E → ℤ) (side f₁ (k₁ + 1)) - (x : E → ℤ) (side f₁ (k₁ + 2)) +
        (x : E → ℤ) (side f₂ (k₂ + 1)) - (x : E → ℤ) (side f₂ (k₂ + 2))) / 2 := by
  rw [← edgeForm_single_diag side f₁ k₁ f₂ k₂ hf h₁₂ hi]
  rfl

/-- Twice the half is the edge form against the basis weight of the diagonal. -/
theorem two_mul_flipShift [Fintype F] (hf : f₁ ≠ f₂) (h₁₂ : side f₁ k₁ = side f₂ k₂)
    (hi : ∀ f k, side f k = side f₁ k₁ → (f = f₁ ∧ k = k₁) ∨ (f = f₂ ∧ k = k₂))
    (x : balancedExponents side) :
    2 * flipShift side f₁ k₁ f₂ k₂ hf h₁₂ hi x =
      edgeForm side x (Pi.single (side f₁ k₁) 1) :=
  Int.mul_ediv_cancel'
    (even_iff_two_dvd.mp (even_edgeForm_single_diag side f₁ k₁ f₂ k₂ hf h₁₂ hi x.2))

/-- The half vanishes on twice the basis weight of the diagonal. -/
theorem flipShift_flipDirection [Fintype F] (hf : f₁ ≠ f₂) (h₁₂ : side f₁ k₁ = side f₂ k₂)
    (hi : ∀ f k, side f k = side f₁ k₁ → (f = f₁ ∧ k = k₁) ∨ (f = f₂ ∧ k = k₂)) :
    flipShift side f₁ k₁ f₂ k₂ hf h₁₂ hi (flipDirection side f₁ k₁) = 0 := by
  have h := two_mul_flipShift side f₁ k₁ f₂ k₂ hf h₁₂ hi (flipDirection side f₁ k₁)
  have h0 : edgeForm side (flipDirection side f₁ k₁ : E → ℤ) (Pi.single (side f₁ k₁) 1) = 0 := by
    rw [edgeForm_flipDirection_left, edgeForm_self, mul_zero, neg_zero]
  rw [h0] at h
  omega

/-- The exponent map of the diagonal exchange, as an isomorphism from the balanced weights of
the labelling after the exchange onto the balanced weights of `side`. -/
def flipExponentEquiv [DecidableEq F] (hf : f₁ ≠ f₂) (h₁₂ : side f₁ k₁ = side f₂ k₂)
    (hi : ∀ f k, side f k = side f₁ k₁ → (f = f₁ ∧ k = k₁) ∨ (f = f₂ ∧ k = k₂)) :
    balancedExponents (flipSide side f₁ k₁ f₂ k₂) ≃+ balancedExponents side where
  toFun x := ⟨flipExponent side f₁ k₁ f₂ k₂ x,
    (flipExponent_mem_balancedExponents_iff side f₁ k₁ f₂ k₂ hf h₁₂ hi x).2 x.2⟩
  invFun y := ⟨flipExponent side f₁ k₁ f₂ k₂ y,
    (flipExponent_mem_balancedExponents_iff side f₁ k₁ f₂ k₂ hf h₁₂ hi _).1 (by
      rw [flipExponent_flipExponent side f₁ k₁ f₂ k₂
        (side_ne_diag_of_only side f₁ k₁ f₂ k₂ hf hi).2.1
        (side_ne_diag_of_only side f₁ k₁ f₂ k₂ hf hi).2.2.2.1]
      exact y.2)⟩
  left_inv x := Subtype.ext (flipExponent_flipExponent side f₁ k₁ f₂ k₂
    (side_ne_diag_of_only side f₁ k₁ f₂ k₂ hf hi).2.1
    (side_ne_diag_of_only side f₁ k₁ f₂ k₂ hf hi).2.2.2.1 x)
  right_inv y := Subtype.ext (flipExponent_flipExponent side f₁ k₁ f₂ k₂
    (side_ne_diag_of_only side f₁ k₁ f₂ k₂ hf hi).2.1
    (side_ne_diag_of_only side f₁ k₁ f₂ k₂ hf hi).2.2.2.1 y)
  map_add' x y := Subtype.ext
    (map_add (flipExponent side f₁ k₁ f₂ k₂) (x : E → ℤ) (y : E → ℤ))

/-- The underlying weight of the image under the exponent isomorphism. -/
theorem coe_flipExponentEquiv [DecidableEq F] (hf : f₁ ≠ f₂) (h₁₂ : side f₁ k₁ = side f₂ k₂)
    (hi : ∀ f k, side f k = side f₁ k₁ → (f = f₁ ∧ k = k₁) ∨ (f = f₂ ∧ k = k₂))
    (x : balancedExponents (flipSide side f₁ k₁ f₂ k₂)) :
    (flipExponentEquiv side f₁ k₁ f₂ k₂ hf h₁₂ hi x : E → ℤ) =
      flipExponent side f₁ k₁ f₂ k₂ x :=
  rfl

end Surface
