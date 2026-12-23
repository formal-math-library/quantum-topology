import Canon.Other.Proofs.Lemmas.Knot.DiagramLinkingMatrix
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ColoredJonesDegree
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ColoredJonesInvariance
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.SplitDiagram

/-!
# Congruences between the colours of the coloured Jones function of a knot

Write `X n = A ^ (4n) + A ^ (-4n)`. By the cyclotomic expansion the coloured Jones polynomial of a
knot in the colour `n` is `[n]` times the value at `X n` of `∑ a p ∏ (X - X i)`, over `i ≤ p < K`
for any `K ≥ n`. So the reduced polynomials in the colours `n` and `i` agree modulo `X n - X i`.

## Main definitions

* `Canon.colourVariable`

## Main results

* `Canon.LinkDiagram.exists_coloredJones_eq_mul_congr`
-/

noncomputable section

open Finset LaurentPolynomial

namespace Canon

/-- `A ^ (4n) + A ^ (-4n)`, the variable of the cyclotomic expansion at the colour `n`. -/
def colourVariable (n : ℤ) : ℤ[T;T⁻¹] := T (4 * n) + T (-(4 * n))

section Brace

variable {R : Type*} [CommRing R] (v : Rˣ)

/-- `{x + k}_(2k+1) = {x} ∏ ({x + i}{x - i})` over `1 ≤ i ≤ k`. -/
theorem qBraceProd_add_eq_mul_prod (x : ℤ) :
    ∀ k : ℕ, qBraceProd v (x + k) (2 * k + 1) =
      qBrace v x * ∏ i ∈ range k, (qSymmPow v (2 * x) - qSymmPow v (2 * ((i : ℤ) + 1)))
  | 0 => by simp [qBraceProd]
  | k + 1 => by
    rw [prod_range_succ, ← mul_assoc, ← qBraceProd_add_eq_mul_prod x k,
      show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring, qBraceProd_succ v _ (2 * k + 1 + 1),
      qBraceProd_succ' v _ (2 * k + 1)]
    push_cast
    rw [show x + ((k : ℤ) + 1) - 1 = x + k by ring,
      show x + ((k : ℤ) + 1) - (2 * k + 1 + 1) = x - (k + 1) by ring,
      mul_right_comm, qBrace_mul_qBrace]
    ring_nf

/-- A product of brackets splits in two. -/
theorem qBraceProd_add_right (a : ℤ) (m k : ℕ) :
    qBraceProd v a (m + k) = qBraceProd v a m * qBraceProd v (a - m) k := by
  simp only [qBraceProd, prod_range_add]
  congr 1
  exact prod_congr rfl fun i _ => by push_cast; ring_nf

/-- The divisor of a coefficient times `s_p(n)` is `[n + 1]` times a product of differences. -/
theorem qBraceProd_mul_qNat_mul_cyclotomicBasis [IsDomain R] (hv : qBrace v 1 ≠ 0) (p n : ℕ) :
    qBraceProd v (2 * p + 1 : ℕ) p * qNat v (p + 1) * cyclotomicBasis v p n =
      qNat v (n + 1) *
        ∏ i ∈ range p, (qSymmPow v (2 * ((n : ℤ) + 1)) - qSymmPow v (2 * ((i : ℤ) + 1))) := by
  have hu : qBrace v 1 = (v : R) - ((v⁻¹ : Rˣ) : R) := by simp [qBrace]
  refine mul_left_cancel₀ (hu ▸ hv) ?_
  have hsplit : qBraceProd v (2 * p + 1 : ℕ) (2 * p + 1) =
      qBraceProd v (2 * p + 1 : ℕ) p * (qBrace v (p + 1 : ℕ) * qBraceProd v p p) := by
    conv_lhs => arg 3; rw [show 2 * p + 1 = p + (p + 1) by ring]
    rw [qBraceProd_add_right, qBraceProd_succ']
    push_cast
    ring_nf
  have h := qBraceProd_add_eq_mul_prod v ((n : ℤ) + 1) p
  rw [show (n : ℤ) + 1 + p = ((n + p + 1 : ℕ) : ℤ) by push_cast; ring,
    qBraceProd_eq_qBinom_mul, hsplit] at h
  have hn := qBrace_natCast v (n + 1)
  rw [Nat.cast_add_one] at hn
  rw [← mul_assoc _ (qNat v (n + 1)), ← hn, ← h, qBrace_natCast, cyclotomicBasis]
  ring

end Brace

/-- `v ↦ A²` takes `v ^ (2x) + v ^ (-2x)` to the colour variable. -/
theorem quantumSquare_qSymmPow (x : ℤ) :
    quantumSquare (qSymmPow (isUnit_T (R := ℤ) 1).unit (2 * x)) = colourVariable x := by
  simp only [qSymmPow, colourVariable, T_unit_zpow, map_add, quantumSquare, eval₂_T]
  ring_nf

namespace LinkDiagram

/-- A knot diagram has self-writhe its writhe. -/
theorem selfWrithe_eq_writhe_of_subsingleton (D : LinkDiagram) [Subsingleton D.Component]
    (x : D.Component) : D.selfWrithe x = D.writhe :=
  Finset.sum_congr (filter_true_of_mem fun _ _ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩)
    fun _ _ => rfl

/-- The coloured Jones polynomials of a knot are quantum integers times polynomials that agree in
the colours `n` and `i` modulo `X n - X i`. -/
theorem exists_coloredJones_eq_mul_congr {K : Knot} {D : LinkDiagram} (hD : D.Represents K.1) :
    ∃ P : ℕ → ℤ[T;T⁻¹], (∀ n : ℕ, 1 ≤ n → D.coloredJones n = bracketQInt n * P n) ∧
      ∀ i n : ℕ, 1 ≤ i → 1 ≤ n → colourVariable n - colourVariable i ∣ P n - P i := by
  classical
  obtain ⟨F, hF, h0⟩ := SpatialFramedLink.exists_toLink_eq_framingNumber K.1 0
  have hone : F.numComponents = 1 := by
    have := congrArg Link.numComponents hF
    exact this.trans K.2
  obtain ⟨m, b, hb, hshape⟩ := SpatialFramedLink.exists_isAscending_representsFramed F h0 (by omega)
  set E := b.closureDiagram with hEdef
  have hrep : E.Represents K.1 := hF ▸ hb.represents
  obtain ⟨κ, hlk, -⟩ := hb.exists_evalAt_coloredBracket_eq (isUnit_T (R := ℤ) 1).unit
  have : Subsingleton (Fin F.numComponents) := hone ▸ inferInstance
  have : Subsingleton E.Component := κ.subsingleton
  have hE0 : E.doubledLinkingMatrix = 0 := Matrix.ext fun x y => by
    rw [hlk, Subsingleton.elim y x]
    simp [SpatialFramedLink.linkingMatrix, h0 (κ x)]
  let _ : Unique E.Component := uniqueOfSubsingleton (κ.symm ⟨0, by omega⟩)
  have hw0 : E.writhe = 0 := by
    have h := (E.doubledLinkingMatrix_self default).symm.trans (congrFun₂ hE0 _ _)
    rw [selfWrithe_eq_writhe_of_subsingleton] at h
    simpa using h
  obtain ⟨c, hdiv, hc⟩ : ∃ c : (E.Component → ℕ) → ℤ[T;T⁻¹],
      (∀ p x, qBraceProd (isUnit_T (R := ℤ) 1).unit (2 * p x + 1 : ℕ) (p x) *
        qNat (isUnit_T (R := ℤ) 1).unit (p x + 1) ∣ c p) ∧
      ∀ (N : ℕ) (n : E.Component → ℕ), (∀ x, n x < N) →
        E.framedColoredJones (fun x => n x + 1) =
            quantumSquare (∑ p ∈ Fintype.piFinset fun _ => range N,
              c p * ∏ x, cyclotomicBasis (isUnit_T (R := ℤ) 1).unit (p x) (n x)) ∧
          negateVariable (∑ p ∈ Fintype.piFinset fun _ => range N,
              c p * ∏ x, cyclotomicBasis (isUnit_T (R := ℤ) 1).unit (p x) (n x)) =
            (-1) ^ (∑ x, n x) * ∑ p ∈ Fintype.piFinset fun _ => range N,
              c p * ∏ x, cyclotomicBasis (isUnit_T (R := ℤ) 1).unit (p x) (n x) := by
    rcases hshape with ⟨rfl, rfl⟩ | ⟨hm, hasc, ht⟩
    · exact BraidWord.exists_cyclotomicExpansion_nil
    · exact BraidWord.exists_cyclotomicExpansion ht (Nat.succ_pos m) hasc hE0
  choose a ha using fun k : ℕ => hdiv (fun _ => k) default
  set v := (isUnit_T (R := ℤ) 1).unit with hv
  have hv1 : qBrace v 1 ≠ 0 := by
    intro h
    rw [hv, qBrace, T_unit_zpow, T_unit_zpow, sub_eq_zero] at h
    have := congrArg (fun f : ℤ[T;T⁻¹] => f.coeff 1) h
    simp [LaurentPolynomial.T_apply] at this
  let H : ℕ → ℤ → ℤ[T;T⁻¹] := fun N x => ∑ p ∈ range N, quantumSquare (a p) *
    ∏ i ∈ range p, (colourVariable x - colourVariable ((i : ℤ) + 1))
  have key : ∀ n N : ℕ, n < N →
      D.coloredJones (n + 1 : ℕ) = bracketQInt (n + 1 : ℕ) * H N (n + 1 : ℕ) := fun n N hn => by
    have hfcj : D.coloredJones (n + 1 : ℕ) = E.framedColoredJones fun _ => n + 1 := by
      rw [coloredJones_eq_of_isIsotopic hD hrep (Link.isIsotopic_refl _)
        (hD.isKnotDiagram_iff.2 K.2), coloredJones, framedColoredJones, Fintype.prod_unique,
        selfWrithe_eq_writhe_of_subsingleton, hw0]
      simp
    rw [hfcj, (hc N (fun _ => n) fun _ => hn).1,
      sum_nbij' (t := range N) (fun p => p default) (fun k _ => k)
        (fun p hp => by simpa using Fintype.mem_piFinset.1 hp default)
        (fun k hk => Fintype.mem_piFinset.2 fun _ => hk)
        (fun p _ => funext fun x => by rw [Unique.eq_default x]) (fun _ _ => rfl)
        (g := fun k => c (fun _ => k) * cyclotomicBasis v k n)
        (fun p _ => by
          rw [Fintype.prod_unique, show (fun _ => p default) = p from
            funext fun x => by rw [Unique.eq_default x]]),
      map_sum, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [ha, mul_right_comm, qBraceProd_mul_qNat_mul_cyclotomicBasis v hv1, map_mul, map_mul,
      map_prod, map_qNat, bracketQInt, qInt_natCast]
    have : Units.map (quantumSquare : ℤ[T;T⁻¹] →* ℤ[T;T⁻¹]) v = (isUnit_T (R := ℤ) 2).unit :=
      Units.ext (by simp [hv, quantumSquare])
    have hX : ∀ x : ℤ, quantumSquare (qSymmPow v (2 * x)) = colourVariable x :=
      quantumSquare_qSymmPow
    simp only [map_sub, hX, this, Nat.cast_add_one]
    ring
  have hne : ∀ n : ℕ, 1 ≤ n → bracketQInt n ≠ 0 := fun n hn => bracketQInt_ne_zero hn
  refine ⟨fun n => H n n, fun n hn => ?_, fun i n hi hn => ?_⟩
  · obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    exact key n _ n.lt_succ_self
  have hstable : ∀ (j N : ℕ), 1 ≤ j → j ≤ N → H N j = H j j := fun j N hj hN => by
    obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    exact mul_left_cancel₀ (hne _ hj) ((key j N (by omega)).symm.trans (key j _ j.lt_succ_self))
  dsimp only
  rw [← hstable n (max i n) hn (le_max_right _ _), ← hstable i (max i n) hi (le_max_left _ _)]
  let q : Polynomial ℤ[T;T⁻¹] := ∑ p ∈ range (max i n), Polynomial.C (quantumSquare (a p)) *
    ∏ j ∈ range p, (Polynomial.X - Polynomial.C (colourVariable ((j : ℤ) + 1)))
  have hq : ∀ x : ℤ, H (max i n) x = q.eval (colourVariable x) := fun x => by
    simp [H, q, Polynomial.eval_finsetSum, Polynomial.eval_prod]
  rw [hq, hq]
  exact Polynomial.sub_dvd_eval_sub _ _ q

end LinkDiagram

end Canon

end
