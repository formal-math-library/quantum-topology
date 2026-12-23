import Canon.Lemmas.FurtherTheory.SingularSoergel.SquareRing
import Canon.Soergel.Singular.SquareMaps

/-!
# The maps of a crossing in other rings

The maps between the bimodules `M_i` and `M_(i+1)` of a crossing are defined by means of a
correspondence, in which one root is split off. This file contains criteria for the same maps in
rings that receive homomorphisms from these bimodules.

## Main results

* `WebsterWilliamson.apply_eq_squareUp`: the map `M_i → M_(i+1)`.
* `WebsterWilliamson.apply_eq_squareDown`: the map `M_(i+1) → M_i`.
-/

open Polynomial Soergel.Singular Soergel.RootCoefficient FurtherTheory.SingularSoergel

noncomputable section

namespace WebsterWilliamson

variable {k : Type} [CommRing k] {a b i : ℕ} {S V : Type*} [CommRing S] [CommRing V] [Algebra k S]
  [Algebra k V]

section Root

variable {A : Type*} [CommRing A] [Algebra k A] {P : A[X]} {n : ℕ}

/-- The values of a linear map on the ring with an additional root, in terms of the powers of the
root. -/
theorem apply_liftAlgHom_eq_sum (hn : 0 < n) (hP : HasTop n P) (u : A →ₐ[k] S) (g : S →ₐ[k] V)
    {h : V} (hh : P.eval₂ (g.comp u) h = 0) {c : V →+ S} (hc : ∀ s y, c (g s * y) = s * c y)
    (y : AdjoinRoot P) : c (AdjoinRoot.liftAlgHom P (g.comp u) h hh y) =
      ∑ j ∈ Finset.range n, u (rootCoeff hP.monic j y) * c (h ^ j) := by
  induction y using AdjoinRoot.induction_on with
  | ih f =>
    nontriviality S
    have := u.toRingHom.domain_nontrivial
    have hf : AdjoinRoot.mk P f = AdjoinRoot.mk P (f %ₘ P) := by
      rw [AdjoinRoot.mk_eq_mk, modByMonic_eq_sub_mul_div]
      simp
    have hdeg : (f %ₘ P).natDegree < n := by
      have := natDegree_modByMonic_lt f hP.monic fun h ↦
        hn.ne' (hP.natDegree_eq.symm.trans (h ▸ natDegree_one))
      rwa [hP.natDegree_eq] at this
    rw [hf, AdjoinRoot.liftAlgHom_mk, eval₂_eq_sum_range' _ hdeg, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← hf, rootCoeff_mk]
    exact hc _ _

variable {B : Type*} [CommRing B] [Algebra k B] {φ : A →ₐ[k] B} {h : B} (hh : P.eval₂ φ h = 0)

/-- The map to another ring with a root, on polynomials with coefficients in the ground ring. -/
theorem map_liftAlgHom (F : A[X]) : (F.map (algebraMap A (AdjoinRoot P))).map
    (AdjoinRoot.liftAlgHom P φ h hh).toRingHom = F.map φ.toRingHom := by
  rw [Polynomial.map_map]
  exact congrArg (F.map ·) (RingHom.ext fun r ↦ AdjoinRoot.liftAlgHom_of P φ h hh r)

theorem map_liftAlgHom_X_sub_C : (X - C (AdjoinRoot.root P)).map
    (AdjoinRoot.liftAlgHom P φ h hh).toRingHom = X - C h := by
  rw [Polynomial.map_sub, map_X, map_C]
  exact congrArg (fun y ↦ X - C y) (AdjoinRoot.liftAlgHom_root P φ h hh)

end Root

/-- Homomorphisms from the bimodules `M_i` and `M_(i+1)` of a crossing to a ring agree, except that
the root `z` belongs to the common alphabet only for `M_(i+1)`. For `M_i`, it belongs to the rests
of the two alphabets that contain it. -/
structure AgreeExcept (v : SquareRing k a b i →ₐ[k] V) (v' : SquareRing k a b (i + 1) →ₐ[k] V)
    (z : V) : Prop where
  common : (squarePoly k a b (i + 1) .common).map v'.toRingHom =
    (X - C z) * (squarePoly k a b i .common).map v.toRingHom
  leftFirst : (squarePoly k a b i .leftFirst).map v.toRingHom =
    (X - C z) * (squarePoly k a b (i + 1) .leftFirst).map v'.toRingHom
  leftSecond : (squarePoly k a b i .leftSecond).map v.toRingHom =
    (squarePoly k a b (i + 1) .leftSecond).map v'.toRingHom
  rightFirst : (squarePoly k a b i .rightFirst).map v.toRingHom =
    (X - C z) * (squarePoly k a b (i + 1) .rightFirst).map v'.toRingHom
  rightSecond : (squarePoly k a b i .rightSecond).map v.toRingHom =
    (squarePoly k a b (i + 1) .rightSecond).map v'.toRingHom

/-- **The map** `M_i → M_(i+1)` in other rings: one root of the common alphabet is split off, and
the coefficient of its highest power is taken. -/
theorem apply_eq_squareUp (ha : i < a) (hb : i < b) (u : SquareRing k a b (i + 1) →ₐ[k] S)
    (g : S →ₐ[k] V) {h : V} {v : SquareRing k a b i →ₐ[k] V} {c : V →+ S}
    (hc : ∀ s y, c (g s * y) = s * c y) (hc' : ∀ j < i + 1, c (h ^ j) = if j = i then 1 else 0)
    (hv : AgreeExcept v (g.comp u) h) (x : SquareRing k a b i) :
    c (v x) = u (squareUp k ha hb x) := by
  have hh : (squarePoly k a b (i + 1) .common).eval₂ (g.comp u) h = 0 := by
    rw [← eval_map]
    exact (congrArg (eval h) hv.common).trans (by simp)
  have key : (AdjoinRoot.liftAlgHom _ (g.comp u) h hh).comp (upHom k ha hb) = v := by
    have hm {n : ℕ} (g' : Fin n → SquareGen a b i) : (squarePoly k a b i g').map
        ((AdjoinRoot.liftAlgHom _ (g.comp u) h hh).comp (upHom k ha hb)).toRingHom =
          (monicOf fun r ↦ upGen k (g' r)).map (AdjoinRoot.liftAlgHom _ _ h hh).toRingHom := by
      rw [← map_upHom k ha hb, Polynomial.map_map]
      rfl
    refine squareHom_ext ?_ ?_ ?_ ?_ ?_ <;> rw [hm]
    · rw [monicOf_upGen_common, map_divByMonic _ (monic_X_sub_C _), map_liftAlgHom_X_sub_C, upPoly,
        map_liftAlgHom, hv.common, mul_divByMonic_cancel_left _ (monic_X_sub_C _)]
    · rw [monicOf_upGen_leftFirst k ha, Polynomial.map_mul, map_liftAlgHom_X_sub_C, upPoly,
        map_liftAlgHom, hv.leftFirst]
    · rw [monicOf_upGen_leftSecond, upPoly, map_liftAlgHom, hv.leftSecond]
    · rw [monicOf_upGen_rightFirst k hb, Polynomial.map_mul, map_liftAlgHom_X_sub_C, upPoly,
        map_liftAlgHom, hv.rightFirst]
    · rw [monicOf_upGen_rightSecond, upPoly, map_liftAlgHom, hv.rightSecond]
  rw [← key, squareUp_apply]
  refine (apply_liftAlgHom_eq_sum i.succ_pos (hasTop_squarePoly k _) u g hh hc _).trans
    ((Finset.sum_eq_single i (fun j hj hij ↦ ?_) fun h ↦ ?_).trans ?_)
  · rw [hc' j (Finset.mem_range.1 hj), if_neg hij, mul_zero]
  · exact (h (Finset.self_mem_range_succ i)).elim
  · rw [hc' i i.lt_succ_self, if_pos rfl, mul_one]
    rfl

/-- The value of a quotient by `X - h` at a root of one of two factors. -/
theorem eval_eq_of_X_sub_C_mul_eq {F Q E : V[X]} {h h' : V} (hE : (X - C h) * E = F * Q)
    (hF : F.eval h' = 0) : E.eval h' = (F /ₘ (X - C h)).eval h' * Q.eval h := by
  have key (P : V[X]) : C (P.eval h) + (X - C h) * (P /ₘ (X - C h)) = P := by
    rw [← modByMonic_X_sub_C_eq_C_eval, modByMonic_add_div]
  have h₀ : C (F.eval h) * C (Q.eval h) = 0 := by
    rw [← C_mul, ← eval_mul, ← hE]
    simp
  have : (X - C h) * (E - (F /ₘ (X - C h) * C (Q.eval h) + F * (Q /ₘ (X - C h)))) = 0 := by
    linear_combination hE - C (Q.eval h) * key F - F * key Q + h₀
  rw [congrArg (eval h') (sub_eq_zero.1 ((monic_X_sub_C h).mul_right_eq_zero_iff.1 this))]
  simp [hF]

/-- **The map** `M_(i+1) → M_i` in other rings: a root `h` of the rest of the left alphabet and a
root `h'` of the rest of the right one are split off. There, the elements of `M_(i+1)` are known up
to annihilators of the class of the correspondence. They are multiplied with this class, and the
coefficient of the highest powers of the roots is taken. -/
theorem apply_eq_squareDown (ha : i < a) (hb : i < b) (u : SquareRing k a b i →ₐ[k] S)
    (g : S →ₐ[k] V) {K : Type*} [CommRing K] [Algebra k K] (ρ : V →ₐ[k] K) {h h' : V}
    {v : SquareRing k a b (i + 1) →ₐ[k] K} {c : V →+ S} (hc : ∀ s y, c (g s * y) = s * c y)
    (hc' : ∀ j < a - i, ∀ l < b - i,
      c (h ^ j * h' ^ l) = if j = a - i - 1 ∧ l = b - i - 1 then 1 else 0)
    (hA : ((squarePoly k a b i .leftFirst).map (g.comp u).toRingHom).eval h = 0)
    (hC : ((squarePoly k a b i .rightFirst).map (g.comp u).toRingHom).eval h' = 0)
    (hv : AgreeExcept (ρ.comp (g.comp u)) v (ρ h)) {E : V[X]}
    (hE : (X - C h) * E = (squarePoly k a b i .leftFirst).map (g.comp u).toRingHom *
      (squarePoly k a b i .leftSecond).map (g.comp u).toRingHom) {γ : K →+ V}
    (hγ : ∀ y, γ (ρ y) = y * E.eval h') (x : SquareRing k a b (i + 1)) :
    c (γ (v x)) = u (squareDown k ha hb x) := by
  have hh : (squarePoly k a b i .leftFirst).eval₂ (g.comp u) h = 0 := (eval_map _ _).symm.trans hA
  set ψ := AdjoinRoot.liftAlgHom _ (g.comp u) h hh with hψ
  have hX : (X - C (AdjoinRoot.root _) : (DownRing k a b i)[X]).map (ρ.comp ψ).toRingHom =
      X - C (ρ h) := by
    refine (Polynomial.map_map ..).symm.trans
      ((congrArg _ (map_liftAlgHom_X_sub_C hh)).trans ?_)
    rw [Polynomial.map_sub, map_X, map_C]
    rfl
  have hm {n : ℕ} (g' : Fin n → SquareGen a b i) : (downPoly k g').map (ρ.comp ψ).toRingHom =
      (squarePoly k a b i g').map (ρ.comp (g.comp u)).toRingHom :=
    (Polynomial.map_map ..).symm.trans
      ((congrArg _ (map_liftAlgHom hh _)).trans (Polynomial.map_map ..))
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  have key : v (Ideal.Quotient.mk _ f) = ρ (ψ (MvPolynomial.aeval (downGen k) f)) := by
    have hgen {n : ℕ} {g' : Fin n → SquareGen a b (i + 1)}
        (h : (squarePoly k a b (i + 1) g').map v.toRingHom =
          (monicOf fun r ↦ downGen k (g' r)).map (ρ.comp ψ).toRingHom) (r : Fin n) :
        v (Ideal.Quotient.mk _ (MvPolynomial.X (g' r))) = ρ (ψ (downGen k (g' r))) := by
      have := congrArg (fun F ↦ F.coeff r) h
      simp only [coeff_map, coeff_squarePoly, coeff_monicOf_fin] at this
      exact this
    refine DFunLike.congr_fun (f := v.comp (Ideal.Quotient.mkₐ k _)) (g := (ρ.comp ψ).comp
      (MvPolynomial.aeval (downGen k))) (MvPolynomial.algHom_ext fun g' ↦ ?_) f
    refine Eq.trans ?_ (congrArg (ρ.comp ψ) (MvPolynomial.aeval_X _ _).symm)
    rcases g' with r | r | r | r | r
    · refine hgen (g' := .common) ?_ r
      rw [monicOf_downGen_common, Polynomial.map_mul, hX, hm, hv.common]
    · refine hgen (g' := .leftFirst) ?_ r
      rw [monicOf_downGen_leftFirst k ha, map_divByMonic _ (monic_X_sub_C _), hX, hm,
        hv.leftFirst, mul_divByMonic_cancel_left _ (monic_X_sub_C _)]
    · refine hgen (g' := .leftSecond) ?_ r
      rw [monicOf_downGen_leftSecond, hm, hv.leftSecond]
    · refine hgen (g' := .rightFirst) ?_ r
      rw [monicOf_downGen_rightFirst k hb, map_divByMonic _ (monic_X_sub_C _), hX, hm,
        hv.rightFirst, mul_divByMonic_cancel_left _ (monic_X_sub_C _)]
    · refine hgen (g' := .rightSecond) ?_ r
      rw [monicOf_downGen_rightSecond, hm, hv.rightSecond]
  let G : (DownRing k a b i)[X] := downPoly k .rightFirst /ₘ (X - C (AdjoinRoot.root _))
  have hG : HasTop (b - i - 1) G := HasTop.divByMonic_X_sub_C (by
    have h := hasTop_downPoly k (SquareGen.rightFirst : Fin (b - i) → SquareGen a b i)
    rwa [show b - i - 1 + 1 = b - i by omega]) _
  have hE' : E.eval h' = (G.map ψ.toRingHom).eval h' * ψ (downClass k a b i) := by
    have hD : ψ (downClass k a b i) =
        ((squarePoly k a b i .rightSecond).map (g.comp u).toRingHom).eval h := by
      rw [← map_liftAlgHom hh, eval_map, ← hψ]
      refine (eval₂_at_apply ψ.toRingHom _).symm.trans (congrArg (eval₂ _ · _) ?_)
      exact AdjoinRoot.liftAlgHom_root _ _ h hh
    rw [hD, map_divByMonic _ (monic_X_sub_C _), hψ, map_liftAlgHom_X_sub_C, downPoly,
      map_liftAlgHom]
    refine eval_eq_of_X_sub_C_mul_eq (hE.trans ?_) hC
    rw [← Polynomial.map_mul, squarePoly_relation, Polynomial.map_mul]
  have hdeg : (G.map ψ.toRingHom).natDegree < b - i :=
    (natDegree_map_le.trans hG.1).trans_lt (by omega)
  have hl (l : ℕ) (hl : l < b - i) (y : DownRing k a b i) : c (ψ y * h' ^ l) =
      if l = b - i - 1 then u (rootCoeff (hasTop_squarePoly k _).monic (a - i - 1) y) else 0 := by
    refine (apply_liftAlgHom_eq_sum (c := c.comp (AddMonoidHom.mulRight (h' ^ l)))
      (by omega : 0 < a - i) (hasTop_squarePoly k _) u g hh
        (fun s y ↦ (congrArg c (mul_assoc ..)).trans (hc s _)) y).trans ?_
    refine (Finset.sum_congr rfl fun j hj ↦
      congrArg _ (hc' j (Finset.mem_range.1 hj) l hl)).trans ?_
    split_ifs with hl'
    · rw [Finset.sum_eq_single (a - i - 1) (fun j _ hj ↦ by rw [if_neg fun h ↦ hj h.1, mul_zero])
        fun h ↦ (h (Finset.mem_range.2 (by omega))).elim, if_pos ⟨rfl, hl'⟩, mul_one]
    · exact Finset.sum_eq_zero fun j _ ↦ by rw [if_neg fun h ↦ hl' h.2, mul_zero]
  rw [key, hγ, squareDown_mk, hE', eval_eq_sum_range' hdeg, Finset.sum_mul, Finset.mul_sum, map_sum]
  refine (Finset.sum_congr rfl fun l h ↦ ?_).trans ((Finset.sum_congr rfl fun l h ↦
    hl l (Finset.mem_range.1 h) (downClass k a b i * MvPolynomial.aeval (downGen k) f *
      G.coeff l)).trans ?_)
  · rw [coeff_map, map_mul ψ, map_mul ψ]
    refine congrArg c ?_
    change _ * (ψ (G.coeff l) * _ * _) = _
    ring
  · rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.2 (by omega)), hG.2, mul_one]

end WebsterWilliamson
