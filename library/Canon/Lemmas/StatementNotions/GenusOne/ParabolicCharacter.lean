/-
Characters of the parabolic subgroups of a split reductive group.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Opposite
import Canon.Lemmas.ClassicalLanglands.Representation.WeightFunctions
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.Radical

/-!
# Characters of parabolic subgroups

A dominant weight `μ` is a character of the parabolic subgroup that the torus, the positive root
subgroups and the root subgroups of the roots orthogonal to `μ` generate.  It extends to a function
on the group.

* `HopfAlgebra.CellDatum.apply_mul_x_eq`: root points that are orthogonal to a weight.
* `HopfAlgebra.CellDatum.exists_parabolicCharacter`: the function.
-/

noncomputable section

open Multiplicative (ofAdd)
open scoped Polynomial LaurentPolynomial

universe u

/-- A polynomial in `T` that is a polynomial in `T⁻¹` is constant. -/
private theorem coeff_succ_eq_zero {A : Type*} [CommRing A] {f h : A[X]}
    (e : f.toLaurent = LaurentPolynomial.invert h.toLaurent) (n : ℕ) : f.coeff (n + 1) = 0 := by
  have h1 : f * .X ^ h.natDegree = h.reverse := Polynomial.toLaurent_injective (by
    rw [map_mul, Polynomial.toLaurent_X_pow, e, LaurentPolynomial.toLaurent_reverse])
  rw [← f.coeff_mul_X_pow h.natDegree, h1]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (h.reverse_natDegree_le.trans_lt (by omega))

namespace HopfAlgebra

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι X Y : Type u}
  [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y)

/-- A function of weight `μ` for the torus on the right that the root points of `-α` do not change
is not changed by those of `α` if `μ` is orthogonal to `α`. -/
theorem CellDatum.apply_mul_x_eq {d : H} {μ : X} {i : ι} (hi : D.P.coroot' i μ = 0)
    (hd : ∀ {A : Type u} [CommRing A] [Algebra k A] (g : Points k H A),
      (∀ t, (g * D.tor t).toAlgHom d = g.toAlgHom d * t (ofAdd μ)) ∧
      ∀ c, (g * D.x (D.opp i) c).toAlgHom d = g.toAlgHom d)
    {A : Type u} [CommRing A] [Algebra k A] (g : Points k H A) (c : A) :
    (g * D.x i c).toAlgHom d = g.toAlgHom d := by
  let j := D.opp i
  have hj : D.opp j = i := D.P.root.injective (by
    rw [CellDatum.opp, RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self,
      RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, neg_neg])
  let φ : A →ₐ[k] A[X] := IsScalarTower.toAlgHom k A A[X]
  let P : A[X] →ₐ[k] A[T;T⁻¹] := (Polynomial.toLaurentAlg (R := A)).restrictScalars k
  let I : A[T;T⁻¹] →ₐ[k] A[T;T⁻¹] :=
    (LaurentPolynomial.invert (R := A)).toAlgHom.restrictScalars k
  let f := (pointsMap k H φ g * D.x i Polynomial.X).toAlgHom d
  let h := (pointsMap k H φ g * D.x j Polynomial.X * D.w j).toAlgHom d
  have e : P f = I (P h) := by
    let b := (LaurentPolynomial.isUnit_T (R := A) 1).unit
    let G := pointsMap k H (P.comp φ) g
    have e1 : P f = (G * D.x i (b : A[T;T⁻¹])).toAlgHom d := by
      change (pointsMap k H P (_ * _)).toAlgHom d = _
      rw [map_mul, pointsMap_pointsMap, D.map_x]
      congr 4
      exact Polynomial.toLaurent_X
    have e2 : I (P h) = (G * D.x j (↑b⁻¹ : A[T;T⁻¹]) * D.w j).toAlgHom d := by
      change (pointsMap k H (I.comp P) (_ * _ * _)).toAlgHom d = _
      have hφ : (I.comp P).comp φ = P.comp φ := AlgHom.ext fun a =>
        (congrArg _ (Polynomial.toLaurent_C a)).trans
          ((LaurentPolynomial.invert_C a).trans (Polynomial.toLaurent_C a).symm)
      have hX : (I.comp P) Polynomial.X = (↑b⁻¹ : A[T;T⁻¹]) := by
        refine ((congrArg _ Polynomial.toLaurent_X).trans (LaurentPolynomial.invert_T 1)).trans
          (Units.inv_eq_of_mul_eq_one_right ?_).symm
        exact (LaurentPolynomial.T_add 1 (-1)).symm
      rw [map_mul, map_mul, pointsMap_pointsMap, D.map_x, D.map_w, hφ, hX]
    have e3 : D.cotor j (-b⁻¹) * D.w j = D.w j * D.cotor j (-b⁻¹)⁻¹ := by
      rw [D.w_cotor, inv_inv]
    rw [e1, e2, ← hj, D.x_neg_eq, mul_assoc _ (D.cotor j _), e3, ← mul_assoc, ← mul_assoc,
      ← mul_assoc, (hd _).2, CellDatum.cotor, (hd _).1]
    have h0 : D.P.coroot' j μ = 0 := by
      simpa [j, CellDatum.opp] using hi
    simp [cocharacterPoint, h0]
  have h1 : f = Polynomial.C (f.coeff 0) := by
    ext n
    rcases n with - | n
    · simp
    · rw [coeff_succ_eq_zero e, Polynomial.coeff_C_succ]
  have h2 (a : A) : Polynomial.aeval a f = (g * D.x i a).toAlgHom d := by
    let E : A[X] →ₐ[k] A := (Polynomial.aeval (R := A) a).restrictScalars k
    have h3 : pointsMap k H (E.comp φ) g = g := Points.toAlgHom_injective
      (AlgHom.ext fun r => Polynomial.aeval_C a _)
    change (pointsMap k H E (_ * _)).toAlgHom d = _
    rw [map_mul, pointsMap_pointsMap, D.map_x, h3, show E .X = a from Polynomial.aeval_X a]
  rw [← h2, h1, Polynomial.aeval_C, ← Polynomial.aeval_C (x := (0 : A)), ← h1, h2, D.x_zero,
    mul_one]

/-- **Characters of parabolic subgroups**: a function of dominant weight `μ` is an eigenfunction of
the torus, the positive root points and those that are orthogonal to `μ`. -/
theorem CellDatum.exists_parabolicCharacter [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] [Module.Free ℤ X] [Finite ι] [D.P.IsReduced]
    (F : RootDecomposition D.torus D.P) {b : D.P.Base} {μ : X}
    (hμ : ∀ i ∈ b.support, 0 ≤ D.P.coroot' i μ) :
    ∃ d : H, Coalgebra.counit (R := k) d = 1 ∧
      ∀ {A : Type u} [CommRing A] [Algebra k A] (g : Points k H A),
        (∀ t, (g * D.tor t).toAlgHom d = g.toAlgHom d * t (ofAdd μ)) ∧
        ∀ i c, b.IsPos i ∨ D.P.coroot' i μ = 0 → (g * D.x i c).toAlgHom d = g.toAlgHom d := by
  obtain ⟨b', hb, -⟩ := b.exists_opposite
  obtain ⟨d, hd⟩ := F.exists_isWeightFunction hb hμ
  have h0 (b₀ : D.P.Base) {A : Type u} [CommRing A] [Algebra k A] (a) (ha : a ∈ F.radicalIdeal b₀) :
      (1 : Points k H A).val.ofConv a = 0 := by
    change algebraMap k A (Coalgebra.counit a) = 0
    rw [show Coalgebra.counit (R := k) a = 0 from generatedIdeal_le_ker_counit _ ha, map_zero]
  have h1 {A : Type u} [CommRing A] [Algebra k A] (g : Points k H A) :
      (∀ t, (g * D.tor t).toAlgHom d = g.toAlgHom d * t (ofAdd μ)) ∧
        ∀ i c, b.IsPos i → (g * D.x i c).toAlgHom d = g.toAlgHom d := by
    refine ⟨fun t => ?_, fun i c hi => ?_⟩
    · exact (congrArg (fun g : Points k H A => g.toAlgHom d) (mul_one _).symm).trans
        (hd.2 g 1 t (h0 b))
    · refine (congrArg (fun g : Points k H A => g.toAlgHom d) ?_).trans
        ((hd.2 g (D.x i c) 1 fun a => D.x_apply_eq_zero F rfl b hi c).trans (mul_one _))
      rw [torusPoint_one, mul_one]
  refine ⟨d, (hd (A := k)).1 1 (h0 b'), fun g => ⟨(h1 g).1, fun i c hi => ?_⟩⟩
  by_cases hi' : b.IsPos i
  · exact (h1 g).2 i c hi'
  · exact D.apply_mul_x_eq (hi.resolve_left hi') (fun g => ⟨(h1 g).1, fun c =>
      (h1 g).2 _ c ((RootPairing.Base.IsPos.neg_iff_not b i).2 hi')⟩) g c

end HopfAlgebra

end
