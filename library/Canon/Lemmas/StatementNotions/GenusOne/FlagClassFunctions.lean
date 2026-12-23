/-
Class functions of a split reductive group at the points with a flag.
-/
import Canon.Lemmas.SatakeCategory.DualGroup.ClassFunctions
import Canon.Lemmas.StatementNotions.GenusOne.FlagPoint

/-!
# Class functions at points with a flag

Lemmas only.  A point of a Borel subgroup can be contracted to its part in the torus by conjugation,
so that class functions take the same values at both.

## Main result

* `StatementNotions.GenusOne.apply_flagPt_of_mem_classFunctions`
-/

noncomputable section

open HopfAlgebra Polynomial SatakeCategory WithConv

universe u

namespace StatementNotions.GenusOne

section Points

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {f : H}
  (hf : f ∈ classFunctions k H)

include hf

/-- A class function takes the same value at conjugate points. -/
private theorem toAlgHom_conj (g x : Points k H k) :
    (g * x * g⁻¹).toAlgHom f = x.toAlgHom f := by
  have h : ((g⁻¹ : Points k H k) : WithConv (H →ₐ[k] k)) = toConv (pointInv g.toAlgHom) :=
    Units.val_inv_eq_inv_val g
  conv_rhs => rw [← mem_classFunctions.1 hf g.toAlgHom]
  rw [pointConjugation, AlgHom.comp_apply, apply_leftShift, apply_rightShift, ← h]
  rfl

variable [Infinite k] {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y)
  {r : Y} (hr : ∀ i ∈ D.lpos, 0 < D.P.root' i r)

include hr

/-- Points of the Borel subgroup can be contracted to the torus. -/
private theorem toAlgHom_borelPt (t : Multiplicative X →* k) (a : ι → k) :
    (D.borelPt t a).toAlgHom f = (D.tor t).toAlgHom f := by
  have hc {a a' : ι → k} (h : ∀ i ∈ D.lpos, D.x i (a i) = D.x (R := k) i (a' i)) :
      D.borelPt t a = D.borelPt t a' :=
    congrArg (_ * ·) (congrArg List.prod (List.map_congr_left h))
  obtain ⟨q, hq⟩ : ∃ q : k[X], ∀ z : k, q.eval z =
      (D.borelPt t fun i => a i * z ^ (D.P.root' i r).toNat).toAlgHom f := by
    refine ⟨(D.borelPt ((Algebra.ofId k k[X] : k →* k[X]).comp t)
      fun i => C (a i) * Polynomial.X ^ (D.P.root' i r).toNat).toAlgHom f, fun z => ?_⟩
    have h := congrArg (fun g => g.toAlgHom f) (D.map_borelPt (aeval z : k[X] →ₐ[k] k)
      ((Algebra.ofId k k[X] : k →* k[X]).comp t)
      fun i => C (a i) * Polynomial.X ^ (D.P.root' i r).toNat)
    have h1 : ((aeval z : k[X] →ₐ[k] k) : k[X] →* k).comp ((Algebra.ofId k k[X] : k →* k[X]).comp t)
        = t := MonoidHom.ext fun x => (aeval z : k[X] →ₐ[k] k).commutes (t x)
    rw [h1] at h
    simpa [Points.toAlgHom_pointsMap, aeval_def] using h
  have h1 (z : k) (hz : z ≠ 0) : q.eval z = (D.borelPt t a).toAlgHom f := by
    rw [hq, ← toAlgHom_conj hf (D.tor (cocharacterPoint (D.P.toLinearMap.flip r) (Units.mk0 z hz)))
      (D.borelPt t a)]
    refine congrArg (fun g : Points k H k => g.toAlgHom f) ?_
    rw [CellDatum.borelPt, CellDatum.borelPt, ← MulAut.conj_apply, map_mul, map_list_prod,
      List.map_map]
    refine congrArg₂ (· * ·) ?_ (congrArg List.prod (List.map_congr_left fun i hi => ?_))
    · rw [MulAut.conj_apply, D.tor_comm, mul_inv_cancel_right]
    · have h : ((D.P.root' i r).toNat : ℤ) = D.P.root' i r := Int.toNat_of_nonneg (hr i hi).le
      refine Eq.trans (congrArg (D.x i) ?_) (D.tor_x _ i (a i)).symm
      rw [mul_comm, ← zpow_natCast, h]
      simp [cocharacterPoint]
  have h2 : q = C ((D.borelPt t a).toAlgHom f) := by
    refine eq_of_infinite_eval_eq q _ ((Set.finite_singleton (0 : k)).infinite_compl.mono
      fun z hz => ?_)
    rw [Set.mem_ofPred_eq, h1 z hz, eval_C]
  have h3 := hq 0
  rw [h2, eval_C] at h3
  rw [h3, hc (a' := 0) fun i hi => by
    rw [zero_pow (by have := hr i hi; omega), mul_zero, Pi.zero_apply]]
  rw [CellDatum.borelPt, List.prod_eq_one fun g hg => ?_, mul_one]
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hg
  exact D.x_zero i

end Points

/-- The universal point of the torus. -/
private def universalTorus (k ι X : Type*) [Field k] [AddCommGroup X] :
    Multiplicative X →* MvPolynomial ι (AddMonoidAlgebra k X) :=
  ((MvPolynomial.C : AddMonoidAlgebra k X →+* MvPolynomial ι (AddMonoidAlgebra k X)) : _ →* _).comp
    (AddMonoidAlgebra.of k X)

/-- The values at all points come from the universal one. -/
private theorem cellEval_sub {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
    {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y) (f : H) {R : Type*}
    [CommRing R] [Algebra k R] (t : Multiplicative X →* R) (a : ι → R) :
    cellEval (k := k) t a ((D.flagPt (universalTorus k ι X) MvPolynomial.X).toAlgHom f -
      (D.tor (universalTorus k ι X)).toAlgHom f) =
        (D.flagPt t a).toAlgHom f - (D.tor t).toAlgHom f := by
  have h1 : (cellEval (k := k) t a : _ →* R).comp (universalTorus k ι X) = t :=
    MonoidHom.ext fun x => by simp [universalTorus]
  have h2 := congrArg (fun g => g.toAlgHom f)
    (D.map_flagPt (cellEval t a) (universalTorus k ι X) MvPolynomial.X)
  have h3 := congrArg (fun g => g.toAlgHom f) (D.map_tor (cellEval t a) (universalTorus k ι X))
  rw [h1] at h2 h3
  simp only [cellEval_X, Points.toAlgHom_pointsMap, AlgHom.comp_apply] at h2 h3
  rw [map_sub, h2, h3]

/-- **Class functions see the torus part** of a point with a flag only. -/
theorem apply_flagPt_of_mem_classFunctions {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {H : Type u} [CommRing H] [HopfAlgebra k H] {ι X Y : Type*} [Finite ι] [AddCommGroup X]
    [Module.Free ℤ X] [Module.Finite ℤ X] [AddCommGroup Y] (D : CellDatum k H ι X Y) {b : D.P.Base}
    (hb : ∀ i, i ∈ D.lpos ↔ b.IsPos i) {r : Y} (hr : ∀ i, b.IsPos i → 0 < D.P.root' i r) {f : H}
    (hf : f ∈ classFunctions k H) {T : Type*} [CommRing T] [Algebra k T] (t : Multiplicative X →* T)
    (a : ι → T) : (D.flagPt t a).toAlgHom f = (D.tor t).toAlgHom f := by
  have hsep (x : X) (hx : x ≠ 0) : ∃ φ : X →+ ℤ, φ x ≠ 0 := by
    obtain ⟨φ, hφ⟩ := not_forall.1 ((Module.forall_dual_apply_eq_zero_iff ℤ x).not.2 hx)
    exact ⟨φ.toAddMonoidHom, hφ⟩
  have h2 : (D.flagPt (universalTorus k ι X) MvPolynomial.X).toAlgHom f -
      (D.tor (universalTorus k ι X)).toAlgHom f = 0 :=
    eq_zero_of_forall_eval hsep fun t a => (cellEval_sub D f t a).trans (sub_eq_zero.2
      ((toAlgHom_conj hf _ _).trans (toAlgHom_borelPt hf D (fun i hi => hr i ((hb i).1 hi)) t a)))
  exact sub_eq_zero.1 ((cellEval_sub D f t a).symm.trans (by rw [h2, map_zero]))

end StatementNotions.GenusOne
