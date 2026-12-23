/-
Tests of the coloured Jones polynomials with a colour on each component.
-/
import Canon.LinkPoly.ColoredJonesColors
import Canon.LinkPoly.ColoredJones.Sanity
import Canon.LinkPoly.MultiColoredJones.Sanity
import Canon.Diagram.Linking.Sanity

/-!
# Tests of the coloured Jones polynomials with a colour on each component

* One common colour: the polynomial is `LinkPoly.coloredJones`, for every diagram and every
  colour; so for a diagram of a knot only the colour of its one component matters.
* The indexing: the colour `1` on every component gives `1`; the colour `2` on every component of
  a diagram with `n ≥ 1` components gives `(-1) ^ (n - 1) * (A ^ 2 + A ^ (-2))` times the Jones
  polynomial; a colour `0` on some component gives `0`.
* The normalisation: on the round circle the colour `i` gives the quantum integer
  `[i] = (A ^ (2 * i) - A ^ (-2 * i)) / (A ^ 2 - A ^ (-2))`.
* The framing factor: the product over the crossings is a product over the pairs of components
  with the linking numbers as exponents, so the colours of the strands passing under give the
  same polynomial; and the polynomial is `LinkPoly.multiColoredJones`, which gives every
  component the framing zero, times a sign and the factors of the pairs of different components.
* The first Reidemeister move and knots: the two diagrams of the unknot with one crossing have
  the value `[n]` of the round circle, and two diagrams of isotopic knots have the same
  polynomials.
* Two different colours on the Hopf link: the colours `3` and `2` give minus `A ^ (-11)` times
  the sum of six powers of `A` that belongs to the product `3 * 2`, and the colours `3` and `1`
  give `A ^ (-8)` times the value `A ^ 4 + 1 + A ^ (-4)` of the round circle: the component of
  colour `1` is seen through the framing alone.  Reversing one component gives the same sums with
  `A ^ 11` and `A ^ 8`.  The colour `3` on both components is the value of
  `LinkPoly.coloredJones`.
* What is told apart: the colourings `(3, 2)`, `(3, 1)` and `(3, 3)` of the Hopf link, the two
  orientations, and the colouring `(3, 1)` from the round circle of colour `3`, which the zero
  framing would give.
-/

namespace LinkPoly

namespace ColoredJonesColorsSanity

open Diagram LaurentPolynomial

/-! ### One common colour -/

/-- With one common colour `n` on all components the polynomial is the coloured Jones polynomial
`LinkPoly.coloredJones` of colour `n`, in which the framing is corrected by the total writhe. -/
theorem coloredJonesOfColors_const (D : PD) (o : D.Orientation) (n : ℕ) :
    coloredJonesOfColors D o (fun _ => n) = coloredJones D o n := by
  rw [coloredJones_eq_multiBracket]
  unfold coloredJonesOfColors
  rw [prod_zpow_eq_zpow_sum, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    mul_comm (Fintype.card _)]
  rfl

/-- On a diagram with one component only the colour of that component matters: the polynomial is
the coloured Jones polynomial of the knot diagram for that colour. -/
theorem coloredJonesOfColors_of_card_component_eq_one (D : PD) (o : D.Orientation)
    (h : Fintype.card D.Component = 1) (c : D.Component → ℕ) (k : D.Component) :
    coloredJonesOfColors D o c = coloredJones D o (c k) := by
  have hs : Subsingleton D.Component := Fintype.card_le_one_iff_subsingleton.mp h.le
  have hc : c = fun _ => c k := funext fun j => congrArg c (Subsingleton.elim j k)
  rw [hc, coloredJonesOfColors_const]

/-! ### The indexing -/

/-- The colour `1` on every component gives `1`. -/
theorem coloredJonesOfColors_one (D : PD) (o : D.Orientation) :
    coloredJonesOfColors D o (fun _ => 1) = 1 :=
  (coloredJonesOfColors_const D o 1).trans (ColoredJonesSanity.coloredJones_one D o)

/-- A diagram with a crossing or a circle has a component. -/
theorem card_component_pos (D : PD) (h : 0 < D.numCrossings ∨ 0 < D.loops) :
    0 < Fintype.card D.Component := by
  rcases h with h | h
  · exact Fintype.card_pos_iff.mpr ⟨D.overComponent ⟨0, h⟩⟩
  · exact Fintype.card_pos_iff.mpr ⟨D.loopComponent ⟨0, h⟩⟩

/-- The colour `2` on every component of a diagram with `n ≥ 1` components gives
`(-1) ^ (n - 1) * (A ^ 2 + A ^ (-2))` times the Jones polynomial of the diagram, which has the
value `1` on the unknot, with `A ^ (-2)` put for its variable `t ^ (1 / 2)`. -/
theorem coloredJonesOfColors_two (D : PD) (o : D.Orientation)
    (h : 0 < D.numCrossings ∨ 0 < D.loops) :
    coloredJonesOfColors D o (fun _ => 2) =
      (-1) ^ (Fintype.card D.Component - 1) * ((T 2 + T (-2)) *
        eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (-2)).unit (jones D o)) := by
  rw [coloredJonesOfColors_const, ColoredJonesSanity.coloredJones_two_eq_mul_eval₂_jones D o h]
  have hk := card_component_pos D h
  have : Fintype.card D.Component + 1 = (Fintype.card D.Component - 1) + 2 := by omega
  rw [this, pow_add, neg_one_sq, mul_one]

/-- A colour `0` on some component gives `0`. -/
theorem coloredJonesOfColors_eq_zero (D : PD) (o : D.Orientation) (c : D.Component → ℕ)
    (k : D.Component) (hk : c k = 0) : coloredJonesOfColors D o c = 0 := by
  have hp : (fun j => Polynomial.Chebyshev.S ℤ[T;T⁻¹] ((c j : ℤ) - 1)) =
      Function.update (fun j => Polynomial.Chebyshev.S ℤ[T;T⁻¹] ((c j : ℤ) - 1)) k 0 := by
    refine (Function.update_eq_self_iff.mpr ?_).symm
    rw [hk, Nat.cast_zero, zero_sub, Polynomial.Chebyshev.S_neg_one]
  unfold coloredJonesOfColors
  rw [hp, MultiBracketSanity.multiBracket_update_zero, mul_zero]

/-! ### The normalisation -/

/-- The sum of `n` powers of `A` with exponents `2 * (n - 1), 2 * (n - 1) - 4, …, -2 * (n - 1)`
is the quantum integer `[n]`: multiplied by `A ^ 2 - A ^ (-2)` it is `A ^ (2 * n) - A ^ (-2 * n)`.
-/
theorem sub_mul_sum_T (n : ℕ) :
    (T 2 - T (-2) : ℤ[T;T⁻¹]) * ∑ k ∈ Finset.range n, T (2 * ((n : ℤ) - 1) - 4 * (k : ℤ)) =
      T (2 * (n : ℤ)) - T (-2 * (n : ℤ)) := by
  have key : ∀ m : ℕ, m ≤ n →
      (T 2 - T (-2) : ℤ[T;T⁻¹]) * ∑ k ∈ Finset.range m, T (2 * ((n : ℤ) - 1) - 4 * (k : ℤ)) =
        T (2 * (n : ℤ)) - T (2 * (n : ℤ) - 4 * (m : ℤ)) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ, mul_add, ih (Nat.le_of_succ_le hm), sub_mul, ← T_add, ← T_add]
      have e1 : (2 : ℤ) + (2 * ((n : ℤ) - 1) - 4 * (m : ℤ)) = 2 * (n : ℤ) - 4 * (m : ℤ) := by ring
      have e2 : (-2 : ℤ) + (2 * ((n : ℤ) - 1) - 4 * (m : ℤ)) =
          2 * (n : ℤ) - 4 * ((m + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [e1, e2]
      abel
  rw [key n le_rfl]
  congr 2
  ring

/-- On the round circle the colour `i` gives the quantum integer
`[i] = (A ^ (2 * i) - A ^ (-2 * i)) / (A ^ 2 - A ^ (-2))`: the sum
`A ^ (2 * (i - 1)) + A ^ (2 * (i - 1) - 4) + ⋯ + A ^ (-2 * (i - 1))`. -/
theorem coloredJonesOfColors_unknot (o : Example.unknot.Orientation) (i : ℕ) :
    coloredJonesOfColors Example.unknot o (fun _ => i) =
        ∑ k ∈ Finset.range i, T (2 * ((i : ℤ) - 1) - 4 * (k : ℤ)) ∧
      (T 2 - T (-2) : ℤ[T;T⁻¹]) * coloredJonesOfColors Example.unknot o (fun _ => i) =
        T (2 * (i : ℤ)) - T (-2 * (i : ℤ)) := by
  have h := (coloredJonesOfColors_const Example.unknot o i).trans
    (ColoredJonesSanity.coloredJones_unknot o i)
  exact ⟨h, by rw [h, sub_mul_sum_T]⟩

/-! ### The framing factor and the linking numbers -/

/-- A product over the crossings of integer powers, with the signs of the crossings as
exponents, of elements attached to the components passing over: the product over the ordered
pairs of components of the powers with the linking numbers as exponents. -/
theorem prod_zpow_sign_overComponent {G : Type*} [CommGroup G] (D : PD) (o : D.Orientation)
    (g : D.Component → G) :
    ∏ x : D.Crossing, g (D.overComponent x) ^ D.sign o x = ∏ a, ∏ b, g a ^ D.linking o a b := by
  have h : ∀ a b, g a ^ D.linking o a b =
      ∏ x ∈ (Finset.univ.filter fun x => D.overComponent x = a).filter
        fun x => D.underComponent x = b, g (D.overComponent x) ^ D.sign o x := by
    intro a b
    rw [Finset.filter_filter, PD.linking, ← prod_zpow_eq_zpow_sum]
    exact Finset.prod_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2.1]
  simp_rw [h, Finset.prod_fiberwise]

/-- The same product with the elements attached to the components passing under. -/
theorem prod_zpow_sign_underComponent {G : Type*} [CommGroup G] (D : PD) (o : D.Orientation)
    (g : D.Component → G) :
    ∏ x : D.Crossing, g (D.underComponent x) ^ D.sign o x = ∏ a, ∏ b, g b ^ D.linking o a b := by
  have h : ∀ a b, g b ^ D.linking o a b =
      ∏ x ∈ (Finset.univ.filter fun x => D.overComponent x = a).filter
        fun x => D.underComponent x = b, g (D.underComponent x) ^ D.sign o x := by
    intro a b
    rw [Finset.filter_filter, PD.linking, ← prod_zpow_eq_zpow_sum]
    exact Finset.prod_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2.2]
  simp_rw [h, Finset.prod_fiberwise]

/-- The two products agree, because the linking number of two components is symmetric. -/
theorem prod_zpow_sign_underComponent_eq {G : Type*} [CommGroup G] (D : PD) (o : D.Orientation)
    (g : D.Component → G) :
    ∏ x : D.Crossing, g (D.underComponent x) ^ D.sign o x =
      ∏ x : D.Crossing, g (D.overComponent x) ^ D.sign o x := by
  rw [prod_zpow_sign_overComponent, prod_zpow_sign_underComponent, Finset.prod_comm]
  exact Finset.prod_congr rfl fun b _ => Finset.prod_congr rfl fun a _ => by
    rw [PD.LinkingSanity.linking_symm D o a b]

/-- The framing factor does not depend on the choice of the strand at a crossing: with the
colour of the component passing under, in place of the one passing over, the polynomial is the
same. -/
theorem coloredJonesOfColors_eq_underComponent (D : PD) (o : D.Orientation)
    (c : D.Component → ℕ) :
    coloredJonesOfColors D o c =
      ((∏ x : D.Crossing, ((-1 : ℤ[T;T⁻¹]ˣ) ^ (c (D.underComponent x) - 1) *
          (isUnit_T 1).unit⁻¹ ^ (c (D.underComponent x) ^ 2 - 1)) ^ D.sign o x : ℤ[T;T⁻¹]ˣ) :
          ℤ[T;T⁻¹]) *
        (-1) ^ (∑ k, (c k - 1)) *
        multiBracket D fun k => Polynomial.Chebyshev.S ℤ[T;T⁻¹] ((c k : ℤ) - 1) :=
  congrArg (fun u : ℤ[T;T⁻¹]ˣ => (u : ℤ[T;T⁻¹]) * (-1) ^ (∑ k, (c k - 1)) *
      multiBracket D fun k => Polynomial.Chebyshev.S ℤ[T;T⁻¹] ((c k : ℤ) - 1))
    (prod_zpow_sign_underComponent_eq D o fun k =>
      (-1 : ℤ[T;T⁻¹]ˣ) ^ (c k - 1) * (isUnit_T 1).unit⁻¹ ^ (c k ^ 2 - 1)).symm

/-- The relation with `LinkPoly.multiColoredJones`, in which the framing of every component is
corrected by its own writhe, so that every component has the framing zero, and which has the
value `(-1) ^ i * [i + 1]` on the round circle: the polynomial with the colours `i_k + 1` is
the sign `(-1) ^ ∑ k, i_k` times that polynomial times the factors
`((-1) ^ i_a * A ^ (i_a ^ 2 + 2 * i_a)) ^ (-lk (a, b))` of the pairs of different components. -/
theorem coloredJonesOfColors_succ_eq_mul_multiColoredJones (D : PD) (o : D.Orientation)
    (i : D.Component → ℕ) :
    coloredJonesOfColors D o (fun k => i k + 1) =
      ((∏ a, ∏ b ∈ Finset.univ.erase a,
          ((-1) ^ i a * (isUnit_T 1).unit ^ (i a ^ 2 + 2 * i a)) ^ (-D.linking o a b) :
          ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) *
        (-1) ^ (∑ k, i k) * multiColoredJones D o i := by
  have hg : ∀ a, ((-1 : ℤ[T;T⁻¹]ˣ) ^ (i a + 1 - 1) * (isUnit_T 1).unit⁻¹ ^ ((i a + 1) ^ 2 - 1)) =
      ((-1 : ℤ[T;T⁻¹]ˣ) ^ i a * (isUnit_T 1).unit ^ (i a ^ 2 + 2 * i a))⁻¹ := by
    intro a
    have e : (i a + 1) ^ 2 - 1 = i a ^ 2 + 2 * i a := Nat.sub_eq_of_eq_add (by ring)
    rw [Nat.add_sub_cancel, e, mul_inv, inv_pow, ← inv_pow (-1 : ℤ[T;T⁻¹]ˣ), inv_neg_one]
  have hS : (fun k => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (((i k + 1 : ℕ) : ℤ) - 1)) =
      fun k => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (i k) := by
    funext k
    rw [Nat.cast_succ, add_sub_cancel_right]
  have hsum : ∑ k, (i k + 1 - 1) = ∑ k, i k :=
    Finset.sum_congr rfl fun k _ => Nat.add_sub_cancel (i k) 1
  have hprod : (∏ x : D.Crossing, ((-1 : ℤ[T;T⁻¹]ˣ) ^ (i (D.overComponent x) + 1 - 1) *
        (isUnit_T 1).unit⁻¹ ^ ((i (D.overComponent x) + 1) ^ 2 - 1)) ^ D.sign o x) =
      (∏ a, ∏ b ∈ Finset.univ.erase a,
          ((-1 : ℤ[T;T⁻¹]ˣ) ^ i a * (isUnit_T 1).unit ^ (i a ^ 2 + 2 * i a)) ^
            (-D.linking o a b)) *
        ∏ k, ((-1 : ℤ[T;T⁻¹]ˣ) ^ i k * (isUnit_T 1).unit ^ (i k ^ 2 + 2 * i k)) ^
          (-D.linking o k k) := by
    have h1 := prod_zpow_sign_overComponent D o fun a =>
      ((-1 : ℤ[T;T⁻¹]ˣ) ^ i a * (isUnit_T 1).unit ^ (i a ^ 2 + 2 * i a))⁻¹
    simp only [hg]
    refine h1.trans ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a), mul_comm]
    simp only [inv_zpow']
  unfold coloredJonesOfColors multiColoredJones
  rw [hS, hsum, hprod, Units.val_mul]
  ring

/-! ### The first Reidemeister move and knots -/

/-- The two diagrams of the unknot with one crossing have, for every orientation and every
colour `n`, the value of the round circle: the quantum integer `[n]`.  The framing factor of the
crossing makes up for the curl. -/
theorem coloredJonesOfColors_kinkCode (b : Bool) (o : (Example.kinkCode b).Orientation) (n : ℕ) :
    coloredJonesOfColors (Example.kinkCode b) o (fun _ => n) =
      ∑ k ∈ Finset.range n, T (2 * ((n : ℤ) - 1) - 4 * (k : ℤ)) := by
  obtain ⟨hU⟩ := Fintype.card_eq_one_iff_nonempty_unique.1 (PD.card_component_kinkCode b)
  cases n with
  | zero => rw [coloredJonesOfColors_eq_zero _ o _ default rfl, Finset.sum_range_zero]
  | succ m =>
    rw [coloredJonesOfColors_succ_eq_mul_multiColoredJones (Example.kinkCode b) o fun _ => m,
      MultiColoredJonesSanity.multiColoredJones_kinkCode, Fintype.prod_unique,
      Fintype.sum_unique, Finset.univ_unique, Finset.erase_singleton, Finset.prod_empty,
      Units.val_one, one_mul, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
      one_mul, Nat.cast_succ, add_sub_cancel_right]

open scoped Manifold in
/-- Two diagrams of isotopic knots of the 3-sphere have the same polynomial, for every colour:
the polynomial does not depend on the diagram chosen for the knot. -/
theorem coloredJonesOfColors_invariant
    {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : K.IsotopicB K') {P P' : PD} {o : P.Orientation} {o' : P'.Orientation}
    (hP : P.IsDiagramOfSphere o K) (hP' : P'.IsDiagramOfSphere o' K') (n : ℕ) :
    coloredJonesOfColors P o (fun _ => n) = coloredJonesOfColors P' o' (fun _ => n) := by
  rw [coloredJonesOfColors_const, coloredJonesOfColors_const,
    coloredJones_eq_of_isDiagramOfSphere hK hP hP']

/-! ### Two different colours on the Hopf link -/

/-- The colouring of the Hopf link diagram with the colour `a` on the component through the dart
`0` of its first crossing and the colour `b` on the other component. -/
def hopfColors (a b : ℕ) : Example.hopf.Component → ℕ :=
  fun i => if i = Example.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4)) then a else b

/-- The two crossings of the Hopf link diagram: at the first the second component passes over,
at the second the first component. -/
theorem hopf_overComponent :
    Example.hopf.overComponent (0 : Fin 2) ≠ Example.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4)) ∧
      Example.hopf.overComponent (1 : Fin 2) =
        Example.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4)) := by
  decide

/-- The framing factor of the Hopf link diagram: the product of the factors of the two colours,
each to the power of the common sign of the two crossings. -/
theorem prod_hopf (o : Example.hopf.Orientation) (ε : ℤ)
    (hε : ∀ x, Example.hopf.sign o x = ε) (a b : ℕ) :
    (∏ x : Example.hopf.Crossing,
      ((-1 : ℤ[T;T⁻¹]ˣ) ^ (hopfColors a b (Example.hopf.overComponent x) - 1) *
        (isUnit_T 1).unit⁻¹ ^ (hopfColors a b (Example.hopf.overComponent x) ^ 2 - 1)) ^
          Example.hopf.sign o x) =
      (((-1 : ℤ[T;T⁻¹]ˣ) ^ (b - 1) * (isUnit_T 1).unit⁻¹ ^ (b ^ 2 - 1)) *
        ((-1 : ℤ[T;T⁻¹]ˣ) ^ (a - 1) * (isUnit_T 1).unit⁻¹ ^ (a ^ 2 - 1))) ^ ε := by
  have s0 : Example.hopf.sign o (0 : Fin 2) = ε := hε (0 : Fin 2)
  have s1 : Example.hopf.sign o (1 : Fin 2) = ε := hε (1 : Fin 2)
  have c0 : hopfColors a b (Example.hopf.overComponent (0 : Fin 2)) = b :=
    if_neg hopf_overComponent.1
  have c1 : hopfColors a b (Example.hopf.overComponent (1 : Fin 2)) = a :=
    if_pos hopf_overComponent.2
  refine (Fin.prod_univ_two _).trans ?_
  rw [s0, s1, c0, c1]
  exact (mul_zpow _ _ _).symm

/-- The Chebyshev polynomials of the colours `3` and `2` on the two components. -/
theorem chebyshev_hopfColors_three_two :
    (fun k => Polynomial.Chebyshev.S ℤ[T;T⁻¹] ((hopfColors 3 2 k : ℤ) - 1)) =
      fun i => if i = Example.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4))
        then Polynomial.X ^ 2 - 1 else Polynomial.X := by
  funext i
  unfold hopfColors
  by_cases h : i = Example.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4))
  · rw [if_pos h, if_pos h]
    have : (((3 : ℕ) : ℤ) - 1) = 2 := by norm_num
    rw [this, Polynomial.Chebyshev.S_two]
  · rw [if_neg h, if_neg h]
    have : (((2 : ℕ) : ℤ) - 1) = 1 := by norm_num
    rw [this, Polynomial.Chebyshev.S_one]

/-- The sum of the colours `3` and `2`, each lowered by one. -/
theorem sum_hopfColors_three_two : ∑ k, (hopfColors 3 2 k - 1) = 3 := by
  decide

/-- The Hopf link with two positive crossings and the colours `3` and `2`: minus `A ^ (-11)`
times the sum `A ^ 10 + A ^ 6 + ⋯ + A ^ (-10)` of six powers of `A`, which belongs to the
product `3 * 2` of the colours. -/
theorem coloredJonesOfColors_hopf_three_two :
    coloredJonesOfColors Example.hopf Example.hopfOrientation (hopfColors 3 2) =
      -(T (-1) + T (-5) + T (-9) + T (-13) + T (-17) + T (-21)) := by
  unfold coloredJonesOfColors
  rw [prod_hopf _ 1 (by decide), chebyshev_hopfColors_three_two,
    MultiBracketSanity.multiBracket_hopf_chebyshev, sum_hopfColors_three_two, zpow_one]
  have h : ((((-1 : ℤ[T;T⁻¹]ˣ) ^ (2 - 1) * (isUnit_T 1).unit⁻¹ ^ (2 ^ 2 - 1)) *
      ((-1 : ℤ[T;T⁻¹]ˣ) ^ (3 - 1) * (isUnit_T 1).unit⁻¹ ^ (3 ^ 2 - 1)) : ℤ[T;T⁻¹]ˣ) :
      ℤ[T;T⁻¹]) = -T (-11) := by
    rw [show 2 - 1 = 1 from rfl, show 3 - 1 = 2 from rfl, show 2 ^ 2 - 1 = 3 from rfl,
      show 3 ^ 2 - 1 = 8 from rfl, neg_one_sq, one_mul, pow_one, neg_mul, one_mul, neg_mul,
      ← pow_add, Units.val_neg, Units.val_pow_eq_pow_val, MultiBracketSanity.inv_unit_T, T_pow]
    norm_num
  rw [h]
  have e : (-T (-11) : ℤ[T;T⁻¹]) * (-1) ^ 3 *
        -(T 10 + T 6 + T 2 + T (-2) + T (-6) + T (-10)) =
      -(T (-11) * T 10 + T (-11) * T 6 + T (-11) * T 2 + T (-11) * T (-2) + T (-11) * T (-6) +
        T (-11) * T (-10)) := by
    ring
  rw [e]
  simp only [← T_add]
  norm_num

/-- The Hopf link with two negative crossings and the colours `3` and `2`: minus `A ^ 11` times
the same sum of six powers of `A`. -/
theorem coloredJonesOfColors_hopf_three_two_neg :
    coloredJonesOfColors Example.hopf Example.hopfOrientationNeg (hopfColors 3 2) =
      -(T 21 + T 17 + T 13 + T 9 + T 5 + T 1) := by
  unfold coloredJonesOfColors
  rw [prod_hopf _ (-1) (by decide), chebyshev_hopfColors_three_two,
    MultiBracketSanity.multiBracket_hopf_chebyshev, sum_hopfColors_three_two, zpow_neg_one]
  have h : (((((-1 : ℤ[T;T⁻¹]ˣ) ^ (2 - 1) * (isUnit_T 1).unit⁻¹ ^ (2 ^ 2 - 1)) *
      ((-1 : ℤ[T;T⁻¹]ˣ) ^ (3 - 1) * (isUnit_T 1).unit⁻¹ ^ (3 ^ 2 - 1)))⁻¹ : ℤ[T;T⁻¹]ˣ) :
      ℤ[T;T⁻¹]) = -T 11 := by
    rw [show 2 - 1 = 1 from rfl, show 3 - 1 = 2 from rfl, show 2 ^ 2 - 1 = 3 from rfl,
      show 3 ^ 2 - 1 = 8 from rfl, neg_one_sq, one_mul, pow_one, neg_mul, one_mul, neg_mul,
      ← pow_add, inv_neg, inv_pow, inv_inv, Units.val_neg, Units.val_pow_eq_pow_val,
      IsUnit.unit_spec, T_pow]
    norm_num
  rw [h]
  have e : (-T 11 : ℤ[T;T⁻¹]) * (-1) ^ 3 *
        -(T 10 + T 6 + T 2 + T (-2) + T (-6) + T (-10)) =
      -(T 11 * T 10 + T 11 * T 6 + T 11 * T 2 + T 11 * T (-2) + T 11 * T (-6) +
        T 11 * T (-10)) := by
    ring
  rw [e]
  simp only [← T_add]
  norm_num

/-- The Hopf link diagram with `S_2 = z ^ 2 - 1` on one component and `S_0 = 1` on the other:
the second component is removed, and the value is `δ ^ 2 - 1` for the value `δ` of a circle. -/
theorem multiBracket_hopf_chebyshev_two_zero :
    multiBracket Example.hopf
        (fun i => if i = Example.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4))
          then Polynomial.X ^ 2 - 1 else 1) =
      (-T 2 - T (-2)) ^ 2 - 1 := by
  have e1 : (fun i => if i = Example.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4))
        then (Polynomial.X : Polynomial ℤ[T;T⁻¹]) ^ 2 - 1 else 1) =
      Function.update
        (fun i => (Polynomial.X : Polynomial ℤ[T;T⁻¹]) ^ CableWitness.hopfCopies 2 0 i)
        (Example.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4)))
        (Polynomial.X ^ 2 + (-1 : ℤ[T;T⁻¹]) • 1) := by
    funext i
    by_cases h : i = Example.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4))
    · subst h
      simp [sub_eq_add_neg]
    · simp [CableWitness.hopfCopies, h]
  have e2 : Function.update
        (fun i => (Polynomial.X : Polynomial ℤ[T;T⁻¹]) ^ CableWitness.hopfCopies 2 0 i)
        (Example.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4))) (Polynomial.X ^ 2) =
      fun i => Polynomial.X ^ CableWitness.hopfCopies 2 0 i := by
    funext i
    by_cases h : i = Example.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4))
    · subst h
      simp [CableWitness.hopfCopies]
    · simp [Function.update_of_ne h]
  have e3 : Function.update
        (fun i => (Polynomial.X : Polynomial ℤ[T;T⁻¹]) ^ CableWitness.hopfCopies 2 0 i)
        (Example.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4))) 1 =
      fun _ => 1 := by
    funext i
    by_cases h : i = Example.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4))
    · subst h
      simp
    · simp [CableWitness.hopfCopies, h]
  rw [e1, MultiBracketSanity.multiBracket_update_add, MultiBracketSanity.multiBracket_update_smul,
    e2, e3, MultiBracketSanity.multiBracket_hopf_two_zero, MultiBracketSanity.multiBracket_one]
  ring

/-- The Chebyshev polynomials of the colours `3` and `1` on the two components. -/
theorem chebyshev_hopfColors_three_one :
    (fun k => Polynomial.Chebyshev.S ℤ[T;T⁻¹] ((hopfColors 3 1 k : ℤ) - 1)) =
      fun i => if i = Example.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4))
        then Polynomial.X ^ 2 - 1 else 1 := by
  funext i
  unfold hopfColors
  by_cases h : i = Example.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4))
  · rw [if_pos h, if_pos h]
    have : (((3 : ℕ) : ℤ) - 1) = 2 := by norm_num
    rw [this, Polynomial.Chebyshev.S_two]
  · rw [if_neg h, if_neg h]
    have : (((1 : ℕ) : ℤ) - 1) = 0 := by norm_num
    rw [this, Polynomial.Chebyshev.S_zero]

/-- The sum of the colours `3` and `1`, each lowered by one. -/
theorem sum_hopfColors_three_one : ∑ k, (hopfColors 3 1 k - 1) = 2 := by
  decide

/-- The Hopf link with two positive crossings and the colours `3` and `1`: `A ^ (-8)` times the
value `A ^ 4 + 1 + A ^ (-4)` of the round circle for the colour `3`.  The component of colour
`1` is removed from the bracket, and is still seen through the framing: at one of the two
crossings the component of colour `3` passes over it. -/
theorem coloredJonesOfColors_hopf_three_one :
    coloredJonesOfColors Example.hopf Example.hopfOrientation (hopfColors 3 1) =
      T (-4) + T (-8) + T (-12) := by
  unfold coloredJonesOfColors
  rw [prod_hopf _ 1 (by decide), chebyshev_hopfColors_three_one,
    multiBracket_hopf_chebyshev_two_zero, sum_hopfColors_three_one, zpow_one]
  have h : ((((-1 : ℤ[T;T⁻¹]ˣ) ^ (1 - 1) * (isUnit_T 1).unit⁻¹ ^ (1 ^ 2 - 1)) *
      ((-1 : ℤ[T;T⁻¹]ˣ) ^ (3 - 1) * (isUnit_T 1).unit⁻¹ ^ (3 ^ 2 - 1)) : ℤ[T;T⁻¹]ˣ) :
      ℤ[T;T⁻¹]) = T (-8) := by
    rw [show 1 - 1 = 0 from rfl, show 3 - 1 = 2 from rfl, show 1 ^ 2 - 1 = 0 from rfl,
      show 3 ^ 2 - 1 = 8 from rfl, neg_one_sq, one_mul, pow_zero, pow_zero, one_mul, one_mul,
      Units.val_pow_eq_pow_val, MultiBracketSanity.inv_unit_T, T_pow]
    norm_num
  rw [h]
  have e : (T (-8) : ℤ[T;T⁻¹]) * (-1) ^ 2 * ((-T 2 - T (-2)) ^ 2 - 1) =
      T (-8) * T 2 * T 2 + 2 * (T (-8) * T 2 * T (-2)) + T (-8) * T (-2) * T (-2) - T (-8) := by
    ring
  rw [e]
  simp only [← T_add]
  norm_num
  ring

/-- The Hopf link with two negative crossings and the colours `3` and `1`: `A ^ 8` times the
value of the round circle for the colour `3`. -/
theorem coloredJonesOfColors_hopf_three_one_neg :
    coloredJonesOfColors Example.hopf Example.hopfOrientationNeg (hopfColors 3 1) =
      T 4 + T 8 + T 12 := by
  unfold coloredJonesOfColors
  rw [prod_hopf _ (-1) (by decide), chebyshev_hopfColors_three_one,
    multiBracket_hopf_chebyshev_two_zero, sum_hopfColors_three_one, zpow_neg_one]
  have h : (((((-1 : ℤ[T;T⁻¹]ˣ) ^ (1 - 1) * (isUnit_T 1).unit⁻¹ ^ (1 ^ 2 - 1)) *
      ((-1 : ℤ[T;T⁻¹]ˣ) ^ (3 - 1) * (isUnit_T 1).unit⁻¹ ^ (3 ^ 2 - 1)))⁻¹ : ℤ[T;T⁻¹]ˣ) :
      ℤ[T;T⁻¹]) = T 8 := by
    rw [show 1 - 1 = 0 from rfl, show 3 - 1 = 2 from rfl, show 1 ^ 2 - 1 = 0 from rfl,
      show 3 ^ 2 - 1 = 8 from rfl, neg_one_sq, one_mul, pow_zero, pow_zero, one_mul, one_mul,
      inv_pow, inv_inv, Units.val_pow_eq_pow_val, IsUnit.unit_spec, T_pow]
    norm_num
  rw [h]
  have e : (T 8 : ℤ[T;T⁻¹]) * (-1) ^ 2 * ((-T 2 - T (-2)) ^ 2 - 1) =
      T 8 * T 2 * T 2 + 2 * (T 8 * T 2 * T (-2)) + T 8 * T (-2) * T (-2) - T 8 := by
    ring
  rw [e]
  simp only [← T_add]
  norm_num
  ring

/-- The same colour `3` on both components of the Hopf link: the colouring is constant, and the
value is that of `LinkPoly.coloredJones`, `A ^ (-16)` times a sum of nine powers of `A`. -/
theorem coloredJonesOfColors_hopf_three_three :
    coloredJonesOfColors Example.hopf Example.hopfOrientation (hopfColors 3 3) =
      1 + T (-4) + T (-8) + T (-12) + T (-16) + T (-20) + T (-24) + T (-28) + T (-32) := by
  have hc : hopfColors 3 3 = fun _ => 3 := funext fun _ => ite_self _
  rw [hc, coloredJonesOfColors_const, ColoredJonesSanity.coloredJones_hopf_three]

/-! ### What the colours and the framing correction tell apart -/

/-- The two colourings `(3, 2)` and `(3, 1)` of the Hopf link have different polynomials, and
neither is the polynomial of the common colour `3`. -/
theorem coloredJonesOfColors_hopf_ne :
    coloredJonesOfColors Example.hopf Example.hopfOrientation (hopfColors 3 2) ≠
        coloredJonesOfColors Example.hopf Example.hopfOrientation (hopfColors 3 1) ∧
      coloredJonesOfColors Example.hopf Example.hopfOrientation (hopfColors 3 1) ≠
        coloredJonesOfColors Example.hopf Example.hopfOrientation (hopfColors 3 3) := by
  rw [coloredJonesOfColors_hopf_three_two, coloredJonesOfColors_hopf_three_one,
    coloredJonesOfColors_hopf_three_three]
  constructor
  · intro h
    have h2 := congrArg (fun p => eval₂ (Int.castRingHom (ZMod 101)) ColoredJonesSanity.two p) h
    simp only [map_neg, map_add, eval₂_T] at h2
    revert h2
    decide
  · intro h
    have h2 := congrArg (fun p => eval₂ (Int.castRingHom (ZMod 101)) ColoredJonesSanity.two p) h
    simp only [map_add, map_one, eval₂_T] at h2
    revert h2
    decide

/-- The framing correction is not the one of the zero framing: with the colours `3` and `1` on
the Hopf link the polynomial is not the value `A ^ 4 + 1 + A ^ (-4)` of the round circle, which
the component of colour `3` has on its own, and it depends on the orientation. -/
theorem coloredJonesOfColors_hopf_three_one_ne (o : Example.unknot.Orientation) :
    coloredJonesOfColors Example.hopf Example.hopfOrientation (hopfColors 3 1) ≠
        coloredJonesOfColors Example.unknot o (fun _ => 3) ∧
      coloredJonesOfColors Example.hopf Example.hopfOrientation (hopfColors 3 1) ≠
        coloredJonesOfColors Example.hopf Example.hopfOrientationNeg (hopfColors 3 1) := by
  rw [coloredJonesOfColors_hopf_three_one, coloredJonesOfColors_hopf_three_one_neg,
    coloredJonesOfColors_const, ColoredJonesSanity.coloredJones_unknot_three]
  constructor
  · intro h
    have h2 := congrArg (fun p => eval₂ (Int.castRingHom (ZMod 101)) ColoredJonesSanity.two p) h
    simp only [map_add, map_one, eval₂_T] at h2
    revert h2
    decide
  · intro h
    have h2 := congrArg (fun p => eval₂ (Int.castRingHom (ZMod 101)) ColoredJonesSanity.two p) h
    simp only [map_add, eval₂_T] at h2
    revert h2
    decide

end ColoredJonesColorsSanity

end LinkPoly
