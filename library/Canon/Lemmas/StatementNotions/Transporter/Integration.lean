/-
Horizontal polynomial maps move along a polynomial family of points of the group.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Section.PointFamily
import Canon.Lemmas.StatementNotions.Transporter.Flow
import Canon.Lemmas.StatementNotions.Transporter.FormalPath
import Canon.Lemmas.StatementNotions.Transporter.Time

/-!
# The integration of a connection

Let `a` be a polynomial map from `k × V` to the Lie algebra of a connected semisimple group.  It is
a connection on the maps `m` of this kind: `m` is horizontal if its derivative along `k` is the
bracket of `a` and `m`.  There is a formal path of points over the functions on `V` that moves the
horizontal maps along `k`.  If enough horizontal maps are given, also over a covering of `V`, this
path is polynomial.

## Main results

* `StatementNotions.exists_formalPath`: the formal path.
* `StatementNotions.exists_polynomialFamily`: its value at one.
-/

noncomputable section

open HopfAlgebra LieAlgebra Module TensorProduct WithConv
open scoped Polynomial PowerSeries

universe u

namespace StatementNotions

open FurtherTheory.GinzburgKazhdan FurtherTheory.KostantSection

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The pairing of a horizontal path with a linear form that moves against it is constant. -/
theorem sum_mul_eq_C {k L : Type*} [Field k] [CharZero k] [LieRing L] [LieAlgebra k L] {n : Type*}
    [Fintype n] (b : Basis n k L) {c : L →ₗ[k] k⟦X⟧} {q p : n → k⟦X⟧}
    (hc : ∀ x, PowerSeries.derivative k (c x) = -∑ i, c ⁅b i, x⁆ * q i)
    (hp : ∀ t, PowerSeries.derivative k (p t) = ∑ j, ∑ i, b.repr ⁅b i, b j⁆ t • (q i * p j)) :
    ∑ t, c (b t) * p t = .C (∑ t, c (b t) * p t).constantCoeff := by
  have h1 : ∑ t, c (b t) * PowerSeries.derivative k (p t) = ∑ j, ∑ i, c ⁅b i, b j⁆ * q i * p j := by
    simp only [hp, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_rhs => rw [← b.sum_repr ⁅b i, b j⁆, map_sum, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun t _ ↦ by
      rw [map_smul, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, mul_assoc]
  refine PowerSeries.derivative.ext ?_ (by simp)
  rw [PowerSeries.derivative_C]
  simp only [map_sum, Derivation.leibniz, hc, smul_eq_mul, Finset.sum_add_distrib, mul_neg,
    Finset.sum_neg_distrib, h1]
  rw [add_neg_eq_zero]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_mul, mul_comm]

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]

theorem counit_adjointCoord (η : Dual k (PointDerivation k H)) (x : PointDerivation k H) :
    Coalgebra.counit (R := k) (adjointCoord k H η x) = η x :=
  FDComod.counit_coeffMap ..

theorem invariantDerivation_adjointCoord (η : Dual k (PointDerivation k H))
    (x y : PointDerivation k H) :
    invariantDerivation k H x (adjointCoord k H η y) = adjointCoord k H η ⁅x, y⁆ :=
  (FDComod.coeffMap_act (adjointComodule k H) η (PointDerivation.toForm k H x) y).symm.trans
    (congrArg _ (lieAction_adjointComodule x y))

theorem sum_antipode_mul_adjointCoord {n : ℕ} (b : Basis (Fin n) k (PointDerivation k H))
    (i j : Fin n) : ∑ l, antipode k (adjointCoord k H (b.coord i) (b l)) *
      adjointCoord k H (b.coord l) (b j) = if i = j then 1 else 0 :=
  (FDComod.isComatrix_coeff (adjointComodule k H) b).sum_antipode_mul i j

variable [CharZero k] {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- The restrictions of a polynomial map to the lines, in coordinates. -/
theorem exists_forall_eval_eq_repr {L : Type*} [AddCommGroup L] [Module k L] {n : Type*}
    (b : Basis n k L) (m : FunctionRing k (k × V) ⊗[k] L) :
    ∃ q : n → (FunctionRing k V)[X], ∀ i s v,
      ((q i).map (evalAt (K := k) v).toRingHom).eval s = b.repr (valueAt (s, v) m) i ∧
        ((q i).map (evalAt (K := k) v).toRingHom).derivative.eval s =
          b.repr (valueAt (s, v) (derive L (timeDerivation k V) m)) i := by
  choose q hq using fun i ↦ exists_forall_eval_eq (K := k) (V := V) ((b.baseChange _).repr m i)
  refine ⟨q, fun i s v ↦ ⟨(hq i s v).1.trans (repr_valueAt ..).symm, ?_⟩⟩
  rw [Polynomial.derivative_map, (hq i s v).2, repr_valueAt, repr_derive]

/-- **The formal path of a connection.** -/
theorem exists_formalPath {n : ℕ} (b : Basis (Fin n) k (PointDerivation k H))
    (a : FunctionRing k (k × V) ⊗[k] PointDerivation k H) :
    ∃ U : H →ₐ[k] (FunctionRing k V)⟦X⟧, ∀ (y : V) (p : Fin n → k[X]),
      (∀ s i, (p i).derivative.eval s =
        b.repr ⁅valueAt (s, y) a, ∑ j, (p j).eval s • b j⁆ i) →
      ∀ i, (p i : k⟦X⟧) = ∑ j, (p j).eval 0 • PowerSeries.mapAlgHom (evalAt y)
        (U (adjointCoord k H (b.coord i) (b j))) := by
  obtain ⟨q, hq⟩ := exists_forall_eval_eq_repr b a
  obtain ⟨W, hW⟩ := exists_flow ((Algebra.ofId k (FunctionRing k V)).comp
    (Bialgebra.counitAlgHom k H)) (fun i ↦ -invariantDerivation k H (b i)) fun i ↦ (q i : _⟦X⟧)
  refine ⟨W.comp (antipodeAlgHom k H), fun y p hp l ↦ ?_⟩
  let q' (i) := (q i).map (evalAt (K := k) y).toRingHom
  let W' : H →ₐ[k] k⟦X⟧ := (PowerSeries.mapAlgHom (evalAt y)).comp W
  let c (i) : PointDerivation k H →ₗ[k] k⟦X⟧ := W'.toLinearMap ∘ₗ adjointCoord k H (b.coord i)
  have hc0 (i x) : (c i x).constantCoeff = b.repr x i :=
    (congrArg (evalAt y) (hW _).1).trans ((AlgHom.commutes (evalAt y) _).trans
      (counit_adjointCoord (b.coord i) x))
  have hc (i x) : PowerSeries.derivative k (c i x) = -∑ j, c i ⁅b j, x⁆ * q' j := by
    have h (f : (FunctionRing k V)⟦X⟧) :
        PowerSeries.derivative k (PowerSeries.mapAlgHom (evalAt y) f) =
          PowerSeries.mapAlgHom (evalAt y) (PowerSeries.derivative _ f) :=
      PowerSeries.ext fun n ↦ by simp [PowerSeries.coeff_derivative, PowerSeries.mapAlgHom_apply]
    refine (h _).trans ((congrArg _ (hW _).2).trans ?_)
    rw [← Finset.sum_neg_distrib, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, Derivation.neg_apply, map_neg, map_neg, neg_mul, invariantDerivation_adjointCoord]
    exact congrArg (fun r ↦ -(c i ⁅b j, x⁆ * r)) Polynomial.polynomial_map_coe.symm
  have hp' (t) : PowerSeries.derivative k (p t : k⟦X⟧) =
      ∑ j, ∑ i, b.repr ⁅b i, b j⁆ t • ((q' i : k⟦X⟧) * p j) := by
    have h : (p t).derivative = ∑ j, ∑ i, b.repr ⁅b i, b j⁆ t • (q' i * p j) :=
      Polynomial.funext fun s ↦ by
        rw [hp, ← b.sum_repr (valueAt (s, y) a)]
        simp only [← (hq _ s y).1]
        simp [sum_lie, lie_sum, Polynomial.eval_finsetSum, Finset.mul_sum, mul_assoc, mul_comm, q']
    rw [PowerSeries.derivative_coe, h, ← Polynomial.coeToPowerSeries.ringHom_apply]
    simp
  have h1 (i) : ∑ t, c i (b t) * (p t : k⟦X⟧) = .C ((p i).eval 0) := by
    rw [sum_mul_eq_C b (hc i) hp', map_sum]
    simp [hc0, Finsupp.single_apply, Polynomial.coeff_zero_eq_eval_zero]
  calc (p l : k⟦X⟧) = ∑ t, W' (∑ i, antipode k (adjointCoord k H (b.coord l) (b i)) *
        adjointCoord k H (b.coord i) (b t)) * p t := by
        simp [sum_antipode_mul_adjointCoord, apply_ite W', ite_mul]
    _ = ∑ i, W' (antipode k (adjointCoord k H (b.coord l) (b i))) * ∑ t, c i (b t) * p t := by
        simp only [map_sum, Finset.sum_mul, map_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun i _ ↦ by
        rw [h1, mul_comm, PowerSeries.smul_eq_C_mul]
        rfl

variable [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] [IsKilling k (PointDerivation k H)]
  {T : Type*} [AddCommGroup T] [Module k T] [FiniteDimensional k T]

/-- **Horizontal maps move along a polynomial family of points**, if there are enough of them. -/
theorem exists_polynomialFamily (a : FunctionRing k (k × V) ⊗[k] PointDerivation k H)
    {τ : T → V} (hτ : IsPolynomialMap k τ)
    (hτ0 : ∀ p ∈ polynomialFunctions k V, (∀ x, p (τ x) = 0) → p = 0) {J : Type*} [Finite J]
    (v : J → FunctionRing k (k × T) ⊗[k] PointDerivation k H)
    (hv : ∀ j s x, valueAt (s, x) (derive _ (timeDerivation k T) (v j)) =
      ⁅valueAt (s, τ x) a, valueAt (s, x) (v j)⁆) {x₀ : T}
    (hx₀ : Submodule.span k (Set.range fun j ↦ valueAt (0, x₀) (v j)) = ⊤) :
    ∃ g : V → WithConv (H →ₐ[k] k), IsPolynomialFamily g ∧
      ∀ m, derive _ (timeDerivation k V) m = ⁅a, m⁆ →
        ∀ y, lieAdjointRepresentation k H (g y) (valueAt (0, y) m) = valueAt (1, y) m := by
  have := Fintype.ofFinite J
  let b := finBasis k (PointDerivation k H)
  obtain ⟨U, hU⟩ := exists_formalPath b a
  -- horizontal maps that are the basis at the point
  choose r hr using fun i ↦ (Submodule.mem_span_range_iff_exists_fun k).1
    (hx₀ ▸ Submodule.mem_top : b i ∈ Submodule.span k _)
  choose q hq using fun l ↦ exists_forall_eval_eq_repr b (∑ j, r l j • v j)
  have hq0 (l j x) : evalAt x ((q l j).coeff 0) =
      b.repr (valueAt (0, x) (∑ j, r l j • v j)) j := by
    rw [← (hq ..).1, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map]
    rfl
  have h1 (l i x) : (((q l i).map (evalAt (K := k) x).toRingHom : k[X]) : k⟦X⟧) =
      ∑ j, evalAt x ((q l j).coeff 0) • PowerSeries.mapAlgHom (evalAt (τ x))
        (U (adjointCoord k H (b.coord i) (b j))) := by
    rw [hU (τ x) (fun i ↦ (q l i).map (evalAt (K := k) x).toRingHom) fun s i ↦ ?_]
    · simp only [hq0, (hq ..).1]
    · simp only [(hq ..).1, (hq ..).2, b.sum_repr]
      simp [hv, lie_sum]
  have h2 (i j) : ∃ p : (FunctionRing k V)[X],
      (p : (FunctionRing k V)⟦X⟧) = U (adjointCoord k H (b.coord i) (b j)) := by
    let N := Finset.univ.sup fun l ↦ (q l i).natDegree + 1
    refine ⟨(U (adjointCoord k H (b.coord i) (b j))).trunc N, PowerSeries.ext fun n ↦ ?_⟩
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    split_ifs with hn
    · rfl
    let z (j) : FunctionRing k V := PowerSeries.coeff n (U (adjointCoord k H (b.coord i) (b j)))
    let z' (j) : FunctionRing k T := ⟨fun x ↦ z j (τ x), hτ.comp_mem (z j).2⟩
    have h3 : z' = 0 := by
      refine Matrix.eq_zero_of_mulVec_eq_zero (M := .of fun l j ↦ (q l j).coeff 0) (fun h ↦ ?_)
        (funext fun l ↦ ext_evalAt fun x ↦ ?_)
      · have h4 : (evalAt x₀).mapMatrix (.of fun l j ↦ (q l j).coeff 0) =
            (1 : Matrix (Fin _) (Fin _) k) := Matrix.ext fun l j ↦ by
          rw [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, hq0]
          simp [hr, Finsupp.single_apply, Matrix.one_apply]
        have h5 := congrArg (evalAt x₀) h
        rw [AlgHom.map_det, h4, Matrix.det_one, map_zero] at h5
        exact one_ne_zero h5
      · have h6 := congrArg (PowerSeries.coeff n) (h1 l i x)
        have h7 : (q l i).natDegree < n := Nat.lt_of_succ_le
          ((Finset.le_sup (f := fun l ↦ (q l i).natDegree + 1) (Finset.mem_univ l)).trans
            (not_lt.1 hn))
        rw [Polynomial.coeff_coe, Polynomial.coeff_map, Polynomial.coeff_eq_zero_of_natDegree_lt h7,
          map_zero] at h6
        rw [Pi.zero_apply, map_zero, h6]
        simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, map_smul, smul_eq_mul]
        rfl
    refine (FunctionRing.ext fun y ↦ ?_ : 0 = z j)
    have h8 := hτ0 _ (z j).2 fun x ↦ congrArg (evalAt x) (congrFun h3 j)
    exact congrFun h8.symm y
  obtain ⟨P, hP⟩ := exists_algHom_polynomial b U h2
  let g (y : V) : H →ₐ[k] k :=
    (evalAt y).comp (((Polynomial.aeval (1 : FunctionRing k V)).restrictScalars k).comp P)
  refine ⟨fun y ↦ toConv (g y), fun f ↦ ((P f).aeval (1 : FunctionRing k V)).2, fun m hm y ↦ ?_⟩
  obtain ⟨p, hp⟩ := exists_forall_eval_eq_repr b m
  have h (i) := hU y (fun i ↦ (p i).map (evalAt (K := k) y).toRingHom) (fun s i ↦ by
    simp only [(hp ..).1, (hp ..).2, b.sum_repr, hm, valueAt_lie]) i
  have h' (i) : (p i).map (evalAt (K := k) y).toRingHom = ∑ j, b.repr (valueAt (0, y) m) j •
      (P (adjointCoord k H (b.coord i) (b j))).map (evalAt (K := k) y).toRingHom := by
    refine Polynomial.coe_injective k ((h i).trans ?_)
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(hp ..).1, ← hP]
    exact PowerSeries.ext fun n ↦ by simp [PowerSeries.mapAlgHom_apply]
  refine b.ext_elem fun i ↦ (apply_adjointCoord (g y) (b.coord i) _).symm.trans ?_
  conv_lhs => rw [← b.sum_repr (valueAt (0, y) m)]
  rw [← (hp i 1 y).1, h', map_sum, map_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, map_smul, Polynomial.eval_smul]
  simp [g]

end StatementNotions
