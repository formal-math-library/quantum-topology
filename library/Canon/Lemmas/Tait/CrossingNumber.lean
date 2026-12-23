/-
The number of crossings of a reduced alternating diagram is an invariant of the link.
-/
import Canon.Lemmas.Diagram.AlternatingStateGraph
import Canon.Lemmas.Graph.TutteDeletionContraction
import Canon.Lemmas.Tait.Writhe
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The number of crossings of reduced alternating diagrams

The first Tait conjecture for links with any number of components, for the codes of link
diagrams, up to Reidemeister's theorem: two reduced alternating diagrams that are joined by a
chain of Reidemeister moves through planar diagrams have the same number of crossings.

The span of the Kauffman bracket of a reduced alternating diagram with `n` crossings is
`4 n + 4 p`, where `p` is the number of components of its all-`B` state graph, that is, the number
of pieces of the diagram.  To see that `p` is determined by the bracket, the bracket of an
alternating planar diagram is written through the Tutte polynomial `χ` of that graph,
`⟨D⟩ = A ^ m * δ ^ p * χ(-A⁻⁴, -A⁴)`.  At a primitive eighth root of unity `δ` vanishes and
`χ(-A⁻⁴, -A⁴)` becomes `χ(1, 1)`, the number of maximal spanning forests, which is positive.  So
`p` is the exact power of `δ` that divides the bracket, and a factor `± A ^ k` does not change it.

* `Graph.eval_one_one_tuttePolynomial_pos`: the Tutte polynomial of a finite multigraph is
  positive at `(1, 1)`.
* `LinkPoly.kauffmanBracket_eq_tuttePolynomial_stateGraph`: the bracket of an alternating planar
  diagram, connected or not, through the Tutte polynomial of its all-`B` state graph.
* `Tait.Linked.numComponents_stateGraph_eq`: linked alternating planar diagrams have all-`B` state
  graphs with the same number of components.
* `Tait.numCrossings_eq_of_planarChain`: two reduced alternating diagrams joined by a chain of
  moves through planar diagrams have the same number of crossings.
-/

namespace Graph

variable {α β : Type*}

/-- The Tutte polynomial of a finite multigraph is positive at `(1, 1)`: its coefficients are
non-negative and it does not vanish, its value at `(2, 2)` being a power of two. -/
theorem eval_one_one_tuttePolynomial_pos {G : Graph α β} (hV : V(G).Finite) (hE : E(G).Finite) :
    0 < MvPolynomial.eval ![1, 1] G.tuttePolynomialB := by
  have h0 : G.tuttePolynomialB ≠ 0 := by
    intro h
    have h2 := eval_two_two_tuttePolynomial hV hE
    rw [h, map_zero] at h2
    exact absurd h2.symm (pow_ne_zero _ two_ne_zero)
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp h0
  rw [MvPolynomial.eval_eq]
  have h1 : ∀ d ∈ G.tuttePolynomialB.support,
      MvPolynomial.coeff d G.tuttePolynomialB * ∏ i ∈ d.support, (![1, 1] : Fin 2 → ℤ) i ^ d i =
        MvPolynomial.coeff d G.tuttePolynomialB := by
    intro d _
    have h2 : ∀ i ∈ d.support, (![1, 1] : Fin 2 → ℤ) i ^ d i = 1 := by
      intro i _
      fin_cases i <;> simp
    rw [Finset.prod_eq_one h2, mul_one]
  rw [Finset.sum_congr rfl h1]
  refine Finset.sum_pos' (fun d _ => coeff_tuttePolynomial_nonneg G d) ⟨m, ?_, ?_⟩
  · exact MvPolynomial.mem_support_iff.mpr hm
  · exact lt_of_le_of_ne (coeff_tuttePolynomial_nonneg G m) (Ne.symm hm)

end Graph

namespace LinkPoly

open Diagram LaurentPolynomial

/-! ### The power of `δ` in a Laurent polynomial -/

/-- There is a ring homomorphism from the Laurent polynomials to the complex numbers, the
evaluation at a primitive eighth root of unity, that sends `δ = -A ^ 2 - A ^ (-2)` to `0` and
both `-A⁻⁴` and `-A⁴` to `1`. -/
theorem exists_ringHom_delta_eq_zero :
    ∃ φ : ℤ[T;T⁻¹] →+* ℂ, φ (-T 2 - T (-2)) = 0 ∧ φ (-T (-4)) = 1 ∧ φ (-T 4) = 1 := by
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq Complex.I (n := 2) (by norm_num)
  have hζ0 : ζ ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero] at hζ
    exact Complex.I_ne_zero hζ.symm
  have h2 : ((Units.mk0 ζ hζ0 ^ (2 : ℤ) : ℂˣ) : ℂ) = Complex.I := by
    rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, zpow_ofNat, hζ]
  have hn2 : ((Units.mk0 ζ hζ0 ^ (-2 : ℤ) : ℂˣ) : ℂ) = -Complex.I := by
    rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, zpow_neg, zpow_ofNat, hζ, Complex.inv_I]
  have h4 : ((Units.mk0 ζ hζ0 ^ (4 : ℤ) : ℂˣ) : ℂ) = -1 := by
    rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, zpow_ofNat, show ζ ^ 4 = (ζ ^ 2) ^ 2 by ring,
      hζ, Complex.I_sq]
  have hn4 : ((Units.mk0 ζ hζ0 ^ (-4 : ℤ) : ℂˣ) : ℂ) = -1 := by
    rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, zpow_neg, zpow_ofNat,
      show ζ ^ 4 = (ζ ^ 2) ^ 2 by ring, hζ, Complex.I_sq]
    norm_num
  refine ⟨eval₂ (Int.castRingHom ℂ) (Units.mk0 ζ hζ0), ?_, ?_, ?_⟩
  · rw [map_sub, map_neg, eval₂_T, eval₂_T, h2, hn2]
    ring
  · rw [map_neg, eval₂_T, hn4, neg_neg]
  · rw [map_neg, eval₂_T, h4, neg_neg]

/-- `δ = -A ^ 2 - A ^ (-2)` is not zero. -/
theorem neg_T_two_sub_T_neg_two_ne_zero : (-T 2 - T (-2) : ℤ[T;T⁻¹]) ≠ 0 := by
  intro h
  have h1 := congrArg (eval₂ (RingHom.id ℤ) (1 : ℤˣ)) h
  rw [map_sub, map_neg, eval₂_T, eval₂_T, map_zero] at h1
  simp at h1

/-- If a ring homomorphism `φ` sends `δ` to zero and `φ P ≠ 0`, then a unit times `δ ^ c * P`
is not a multiple of `δ ^ (c + 1)`. -/
theorem false_of_pow_succ_mul_eq {P Q u w : ℤ[T;T⁻¹]} {S : Type*} [CommRing S] [IsDomain S]
    (φ : ℤ[T;T⁻¹] →+* S) (hφ : φ (-T 2 - T (-2)) = 0) (hw : IsUnit w) (hP : φ P ≠ 0) (c j : ℕ)
    (h : u * (-T 2 - T (-2)) ^ (c + j + 1) * Q = w * (-T 2 - T (-2)) ^ c * P) : False := by
  have h1 : (-T 2 - T (-2) : ℤ[T;T⁻¹]) ^ c * (u * (-T 2 - T (-2)) ^ (j + 1) * Q) =
      (-T 2 - T (-2)) ^ c * (w * P) := by
    rw [show (-T 2 - T (-2) : ℤ[T;T⁻¹]) ^ c * (w * P) = w * (-T 2 - T (-2)) ^ c * P by ring, ← h]
    ring
  have h2 := mul_left_cancel₀ (pow_ne_zero c neg_T_two_sub_T_neg_two_ne_zero) h1
  have h3 := congrArg φ h2
  rw [map_mul, map_mul, map_pow, hφ, zero_pow (Nat.succ_ne_zero j), mul_zero, zero_mul,
    map_mul] at h3
  exact mul_ne_zero (hw.map φ).ne_zero hP h3.symm

/-- **The power of `δ` in a Laurent polynomial.**  If `A ^ m' * δ ^ c' * Q = ± A ^ m * δ ^ c * P`
and neither `P` nor `Q` vanishes under a ring homomorphism that sends `δ` to zero, then
`c = c'`. -/
theorem eq_of_pow_delta_mul_eq {P Q : ℤ[T;T⁻¹]} {S : Type*} [CommRing S] [IsDomain S]
    (φ : ℤ[T;T⁻¹] →+* S) (hφ : φ (-T 2 - T (-2)) = 0) (hP : φ P ≠ 0) (hQ : φ Q ≠ 0) {c c' : ℕ}
    {m m' : ℤ}
    (h : T m' * (-T 2 - T (-2)) ^ c' * Q = T m * (-T 2 - T (-2)) ^ c * P ∨
      T m' * (-T 2 - T (-2)) ^ c' * Q = -(T m * (-T 2 - T (-2)) ^ c * P)) : c = c' := by
  rcases lt_trichotomy c c' with hlt | heq | hgt
  · exfalso
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    rcases h with h | h
    · exact false_of_pow_succ_mul_eq φ hφ (isUnit_T m) hP c j h
    · refine false_of_pow_succ_mul_eq (u := T m') (Q := Q) (w := -T m) φ hφ (isUnit_T m).neg hP
        c j ?_
      rw [h]
      ring
  · exact heq
  · exfalso
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hgt
    rcases h with h | h
    · exact false_of_pow_succ_mul_eq φ hφ (isUnit_T m') hQ c' j h.symm
    · refine false_of_pow_succ_mul_eq (u := -T m) (Q := P) (w := T m') φ hφ (isUnit_T m') hQ
        c' j ?_
      rw [h]
      ring

/-! ### The bracket of an alternating diagram through the Tutte polynomial -/

/-- **The Kauffman bracket of an alternating diagram and the Tutte polynomial.**  For an
alternating planar diagram `D` with `n` crossings, whose all-`B` state has `v` circles and whose
all-`B` state graph `G` has `p` components, `⟨D⟩ = A ^ (2 v - 2 p - n) * δ ^ p * χ(-A⁻⁴, -A⁴)`,
where `χ` is the Tutte polynomial of `G` and `δ = -A ^ 2 - A ^ (-2)`.  The diagram need not be
connected. -/
theorem kauffmanBracket_eq_tuttePolynomial_stateGraph (D : PD) (hp : D.IsPlanar)
    (ha : D.IsAlternating) :
    kauffmanBracket D =
      T (2 * (Nat.card (D.Circle fun _ => true) : ℤ) -
          2 * (D.stateGraph fun _ => true).numComponentsB - D.numCrossings) *
        (-T 2 - T (-2)) ^ (D.stateGraph fun _ => true).numComponentsB *
        MvPolynomial.aeval ![-T (-4), -T 4]
          (D.stateGraph fun _ : Fin D.numCrossings => true).tuttePolynomialB := by
  have hfin : (D.stateGraph fun _ => true).vertexSet.Finite := Set.toFinite _
  rw [Graph.tuttePolynomial_eq_sum_univ _ hfin rfl, map_sum, Finset.mul_sum]
  unfold kauffmanBracket bracketAt
  rw [inv_unit_T, IsUnit.unit_spec, ← (D.aSetEquiv).sum_comp]
  refine Finset.sum_congr rfl fun s _ => ?_
  obtain ⟨k, hk1, hkc, hN, hr, hn⟩ := D.rank_nullity_stateGraph_of_alternating hp ha s
  simp only [map_mul, map_pow, map_sub, map_one, MvPolynomial.aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  rw [hr, hn, D.card_filter_true_aSet s]
  exact bracket_term_eq_tutte_term D.numCrossings (D.aSetEquiv s).card (D.numCircles s) k
    (Nat.card (D.Circle fun _ => true)) _
    (by simpa using Finset.card_le_univ (D.aSetEquiv s)) hk1 hkc hN

/-- A ring homomorphism that sends `-A⁻⁴` and `-A⁴` to `1` sends the value of a polynomial in two
variables at `(-A⁻⁴, -A⁴)` to its value at `(1, 1)`. -/
theorem map_aeval_eq_intCast_eval {S : Type*} [CommRing S] (φ : ℤ[T;T⁻¹] →+* S)
    (hx : φ (-T (-4)) = 1) (hy : φ (-T 4) = 1) (p : MvPolynomial (Fin 2) ℤ) :
    φ (MvPolynomial.aeval ![-T (-4), -T 4] p) = ((MvPolynomial.eval ![1, 1] p : ℤ) : S) := by
  have h1 : φ (MvPolynomial.aeval ![-T (-4), -T 4] p) =
      MvPolynomial.eval₂ (Int.castRingHom S) ![1, 1] p := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left]
    congr 1
    · exact RingHom.ext_int _ _
    · funext i
      fin_cases i
      · exact hx
      · exact hy
  have h2 : ((MvPolynomial.eval ![1, 1] p : ℤ) : S) =
      MvPolynomial.eval₂ (Int.castRingHom S) ![1, 1] p := by
    have h3 := MvPolynomial.eval₂_comp_left (Int.castRingHom S) (RingHom.id ℤ) ![1, 1] p
    rw [RingHom.comp_id] at h3
    rw [MvPolynomial.eval, MvPolynomial.coe_eval₂Hom]
    refine h3.trans ?_
    congr 1
    funext i
    fin_cases i <;> simp
  rw [h1, h2]

/-- The bracket of an alternating planar diagram whose all-`B` state graph has `p` components is
`A ^ m * δ ^ p * P`, where `P` does not vanish under any ring homomorphism into a domain of
characteristic zero that sends `-A⁻⁴` and `-A⁴` to `1`. -/
theorem exists_kauffmanBracket_eq_pow_delta_mul {S : Type*} [CommRing S] [IsDomain S] [CharZero S]
    (φ : ℤ[T;T⁻¹] →+* S) (hx : φ (-T (-4)) = 1) (hy : φ (-T 4) = 1) (D : PD) (hp : D.IsPlanar)
    (ha : D.IsAlternating) :
    ∃ (m : ℤ) (P : ℤ[T;T⁻¹]), kauffmanBracket D =
      T m * (-T 2 - T (-2)) ^ (D.stateGraph fun _ => true).numComponentsB * P ∧ φ P ≠ 0 := by
  refine ⟨_, _, kauffmanBracket_eq_tuttePolynomial_stateGraph D hp ha, ?_⟩
  rw [map_aeval_eq_intCast_eval φ hx hy]
  have h := Graph.eval_one_one_tuttePolynomial_pos (G := D.stateGraph fun _ => true)
    (Set.toFinite _) (Set.toFinite _)
  exact Int.cast_ne_zero.mpr h.ne'

end LinkPoly

namespace Tait

open Diagram LinkPoly LaurentPolynomial

/-- **The number of pieces of an alternating diagram is read off its bracket.**  If the brackets
of two alternating planar diagrams differ by a factor `± A ^ k`, as they do for linked diagrams,
their all-`B` state graphs have the same number of components. -/
theorem Linked.numComponents_stateGraph_eq {X Y : Σ D : PD, D.Orientation} (h : Linked X Y)
    (hp : X.1.IsPlanar) (ha : X.1.IsAlternating) (hp' : Y.1.IsPlanar) (ha' : Y.1.IsAlternating) :
    (X.1.stateGraph fun _ => true).numComponentsB =
      (Y.1.stateGraph fun _ => true).numComponentsB := by
  obtain ⟨k, -, -, hb⟩ := h
  obtain ⟨φ, hφ, hx, hy⟩ := exists_ringHom_delta_eq_zero
  obtain ⟨m, P, hP, hP0⟩ := exists_kauffmanBracket_eq_pow_delta_mul φ hx hy X.1 hp ha
  obtain ⟨m', Q, hQ, hQ0⟩ := exists_kauffmanBracket_eq_pow_delta_mul φ hx hy Y.1 hp' ha'
  refine eq_of_pow_delta_mul_eq φ hφ hP0 hQ0 (m := 3 * k + m) (m' := m') ?_
  rw [hP, hQ] at hb
  rcases hb with hb | hb
  · left
    rw [hb, T_add]
    ring
  · right
    rw [hb, T_add]
    ring

/-- **Linked reduced alternating diagrams have the same number of crossings.**  The extreme
powers of the bracket of an alternating planar diagram with `n` crossings, none of them nugatory,
are `4 n + 4 p` apart, where `p` is the number of components of its all-`B` state graph, and both
the distance and `p` are the same for two linked diagrams. -/
theorem Linked.numCrossings_eq {X Y : Σ D : PD, D.Orientation} (h : Linked X Y)
    (hp : X.1.IsPlanar) (ha : X.1.IsAlternating) (hr : X.1.IsReduced) (hp' : Y.1.IsPlanar)
    (ha' : Y.1.IsAlternating) (hr' : Y.1.IsReduced) : X.1.numCrossings = Y.1.numCrossings := by
  have hc := h.numComponents_stateGraph_eq hp ha hp' ha'
  obtain ⟨k, -, -, hb⟩ := h
  have hE := (extremes_kauffmanBracket ha hr).T_mul (3 * k)
  have hE' := extremes_kauffmanBracket ha' hr'
  have hEY : StateSum.Extremes (kauffmanBracket Y.1)
      (-(X.1.numCrossings : ℤ) - 2 * (X.1.numCircles fun _ => true : ℤ) + 3 * k)
      ((X.1.numCrossings : ℤ) + 2 * (X.1.numCircles fun _ => false : ℤ) + 3 * k) := by
    rcases hb with hb | hb
    · rw [hb]; exact hE
    · rw [hb]; exact hE.neg
  obtain ⟨h1, h2⟩ := hE'.unique hEY
  have h3 := X.1.numCircles_add_numCircles_eq_numComponents hp ha
  have h4 := Y.1.numCircles_add_numCircles_eq_numComponents hp' ha'
  omega

/-- **The number of crossings of reduced alternating diagrams.**  If two oriented diagrams, both
alternating and without nugatory crossings, are joined by a chain of relabellings and oriented
Reidemeister moves through planar diagrams, they have the same number of crossings. -/
theorem numCrossings_eq_of_planarChain {X Y : Σ D : PD, D.Orientation} (h : PD.PlanarChain X Y)
    (ha : X.1.IsAlternating) (hr : X.1.IsReduced) (ha' : Y.1.IsAlternating)
    (hr' : Y.1.IsReduced) : X.1.numCrossings = Y.1.numCrossings := by
  rcases Relation.ReflTransGen.cases_head h with rfl | ⟨Z, hs, -⟩
  · rfl
  · exact (linked_of_planarChain h).numCrossings_eq hs.1 ha hr (h.isPlanar hs.1) ha' hr'

end Tait
