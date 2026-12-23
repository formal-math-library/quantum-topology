import Canon.Other.Proofs.Lemmas.QuantumGroup.Family.SingularTrace
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Evaluation
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralLattice.Braid
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.TopologicalPBW
import Canon.Other.Proofs.Lemmas.QuantumGroup.GenericSpecialisation
import Canon.Other.Proofs.Lemmas.QuantumGroup.ParameterChange
import Canon.Other.Proofs.QuantumGroup.FormalQuantumGroup.StandardData
import Mathlib.RingTheory.TensorProduct.IsBaseChangeHom

/-!
# From the quantum group over `ℚ(q)` to `U_ℏ`

With `q ↦ v = exp (ℏ / 2)` the quantum group over `ℚ(q)` of a datum maps into the extension of
`U_ℏ` at the symmetrisers to Laurent series, generators going to generators, root vectors to root
vectors. For standard data `U_ℏ` embeds in the extension, so identities over `ℚ(q)` between the
PBW monomials hold in `U_ℏ`.

## Main definitions

* `Canon.FormalQuantumGroup.toLaurent`: `U_ℏ` in its extension to Laurent series.
* `Canon.FormalQuantumGroup.genericHom`: the map from the quantum group over `ℚ(q)`.

## Main statements

* `Canon.FormalQuantumGroup.IsStandardData.toLaurent_injective`.
* `Canon.FormalQuantumGroup.genericHom_rootVectorE`, `genericHom_rootVectorF`.
-/

noncomputable section

open PowerSeries
open Finsupp (single)
open scoped TensorProduct

namespace Canon

/-- A module with a topological basis has no torsion. -/
theorem IsTopologicalBasis.eq_zero_of_smul_eq_zero {k : Type*} [CommRing k] [IsDomain k]
    {M : Type*} [AddCommGroup M] [Module (PowerSeries k) M] {ι : Type*} {b : ι → M}
    (hb : IsTopologicalBasis (k := k) b) {s : PowerSeries k} (hs : s ≠ 0) {x : M}
    (hx : s • x = 0) : x = 0 := by
  classical
  obtain ⟨c, hc, -⟩ := hb.existsUnique x
  obtain ⟨e, he, huniq⟩ := hb.existsUnique (s • x)
  have h1 : (fun σ => s * c σ) = e := huniq _ fun N => by
    obtain ⟨t, ht, y, hy⟩ := hc N
    refine ⟨t, fun σ hσ => dvd_mul_of_dvd_right (ht σ hσ) _, s • y, ?_⟩
    rw [smul_comm, ← hy, smul_sub, Finset.smul_sum]
    simp [mul_smul]
  have h2 : (0 : ι → PowerSeries k) = e := huniq _ fun N =>
    ⟨∅, fun σ _ => by simp, 0, by simp [hx]⟩
  have hc0 : ∀ σ, c σ = 0 := fun σ =>
    (mul_eq_zero.1 (show s * c σ = 0 from congrFun (h1.trans h2.symm) σ)).resolve_left hs
  have := hb.isAdicComplete
  refine IsHausdorff.haus (I := Ideal.span {(PowerSeries.X : PowerSeries k)})
    (IsAdicComplete.toIsHausdorff) x fun N => ?_
  obtain ⟨t, -, y, hy⟩ := hc N
  simp only [hc0, zero_smul, Finset.sum_const_zero, sub_zero] at hy
  rw [SModEq.zero, Ideal.span_singleton_pow, hy]
  exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) trivial

namespace FormalQuantumGroup

variable {I : Type*} {k : Type*} [Field k] [Algebra ℚ k]

section Laurent

variable {a : I → I → ℤ} {d : I → kˣ}

variable (a d) in
/-- The extension of `U_ℏ` to Laurent series. -/
abbrev LaurentExtension : Type _ :=
  LaurentSeries k ⊗[PowerSeries k] FormalQuantumGroup a d

variable (a d) in
/-- `U_ℏ` in its extension to Laurent series. -/
def toLaurent : FormalQuantumGroup a d →ₐ[PowerSeries k] LaurentExtension a d :=
  Algebra.TensorProduct.includeRight

/-- `toLaurent` carries scalar series to scalars. -/
lemma toLaurent_smul (s : PowerSeries k) (x : FormalQuantumGroup a d) :
    toLaurent a d (s • x) =
      algebraMap (PowerSeries k) (LaurentSeries k) s • toLaurent a d x := by
  rw [map_smul, algebraMap_smul]

variable (a d) in
/-- A series of symbols over a series of classes of symbols. -/
def symbolLift (u : PowerSeries (constClass a d).range) : PowerSeries (Free I k) :=
  PowerSeries.mk fun n => (coeff n u).2.choose

/-- The lift has the given classes. -/
lemma mapAlgHom_symbolLift (u : PowerSeries (constClass a d).range) :
    mapAlgHom (constClass a d).rangeRestrict (symbolLift a d u) = u :=
  PowerSeries.ext fun n => Subtype.ext (by
    simpa [mapAlgHom_apply, symbolLift] using (coeff n u).2.choose_spec)

/-- Series of symbols with the same classes of coefficients have the same class. -/
lemma mk_eq_of_rangeRestrict {x y : PowerSeries (Free I k)}
    (h : mapAlgHom (constClass a d).rangeRestrict x = mapAlgHom (constClass a d).rangeRestrict y) :
    mk a d x = mk a d y :=
  mk_congr <| PowerSeries.ext fun n => by
    simpa [mapAlgHom_apply, Subtype.ext_iff] using congrArg (coeff n) h

variable (a d) in
/-- A series of classes of symbols in the extension. -/
def classesToLaurent : PowerSeries (constClass a d).range →+* LaurentExtension a d where
  toFun u := toLaurent a d (mk a d (symbolLift a d u))
  map_one' := by
    rw [mk_eq_of_rangeRestrict (y := 1) (by rw [mapAlgHom_symbolLift, map_one]), map_one, map_one]
  map_mul' u v := by
    rw [mk_eq_of_rangeRestrict (y := symbolLift a d u * symbolLift a d v)
      (by simp [mapAlgHom_symbolLift]), map_mul, map_mul]
  map_zero' := by
    rw [mk_eq_of_rangeRestrict (y := 0) (by rw [mapAlgHom_symbolLift, map_zero]), map_zero,
      map_zero]
  map_add' u v := by
    rw [mk_eq_of_rangeRestrict (y := symbolLift a d u + symbolLift a d v)
      (by simp [mapAlgHom_symbolLift]), map_add, map_add]

/-- The value at the classes of a series of symbols. -/
lemma classesToLaurent_mapAlgHom (x : PowerSeries (Free I k)) :
    classesToLaurent a d (mapAlgHom (constClass a d).rangeRestrict x) =
      toLaurent a d (mk a d x) :=
  congrArg (toLaurent a d) (mk_eq_of_rangeRestrict (mapAlgHom_symbolLift _))

end Laurent

variable (k) in
/-- The parameter `v = exp (ℏ / 2)` as a unit of the Laurent series. -/
abbrev genericParam : (LaurentSeries k)ˣ := laurentParam (1 : k)

variable [CharZero k]

local instance charZero_laurentSeries : CharZero (LaurentSeries k) :=
  charZero_of_injective_algebraMap (algebraMap k (LaurentSeries k)).injective

/-- `exp (c ℏ / 2)` is transcendental for non-zero `c`. -/
theorem evalLaurent_laurentParam_injective {c : k} (hc₀ : c ≠ 0) :
    Function.Injective (evalLaurent (laurentParam c)) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  obtain ⟨n, p, hp⟩ := f.exists_T_pow
  have hc : algebraMap ℚ k (1 / 2) * c ≠ 0 := mul_ne_zero (by simp) hc₀
  have h0 : algebraMap (PowerSeries k) (LaurentSeries k)
      (Polynomial.aeval (QuantumGroup.formalExp (algebraMap ℚ k (1 / 2) * c) : PowerSeries k) p) =
        0 := by
    have e := congrArg (evalLaurent (laurentParam c)) hp
    rw [map_mul, hf, zero_mul] at e
    rw [← e, evalLaurent, LaurentPolynomial.eval₂_toLaurent, Polynomial.aeval_def,
      Polynomial.hom_eval₂]
    rw [Subsingleton.elim ((algebraMap (PowerSeries k) (LaurentSeries k)).comp
      (algebraMap ℚ (PowerSeries k))) (algebraMap ℚ (LaurentSeries k))]
    rfl
  rw [map_eq_zero_iff _ (IsFractionRing.injective (PowerSeries k) (LaurentSeries k))] at h0
  have hinj : Function.Injective (Polynomial.aeval
      (QuantumGroup.formalExp (algebraMap ℚ k (1 / 2) * c) : PowerSeries k) :
      Polynomial ℚ → PowerSeries k) := by
    convert QuantumGroup.aeval_formalExp_injective hc
    all_goals exact Subsingleton.elim _ _
  have hp0 : p = 0 := hinj (h0.trans (map_zero _).symm)
  rw [hp0, map_zero] at hp
  exact ((LaurentPolynomial.isUnit_T (n : ℤ)).mul_left_eq_zero).1 hp.symm

variable (k) in
/-- `v` is transcendental. -/
theorem evalLaurent_genericParam_injective :
    Function.Injective (evalLaurent (genericParam k)) :=
  evalLaurent_laurentParam_injective one_ne_zero

variable [Fintype I] [DecidableEq I] {D : CartanDatum I} {d : I → kˣ}
  (hd : ∀ i, (d i : k) = D.d i)

omit [CharZero k] [Fintype I] [DecidableEq I] in
include hd in
/-- The parameters `q_i` in the Laurent series. -/
lemma map_q_zpow_eq (i : I) (z : ℤ) :
    algebraMap (PowerSeries k) (LaurentSeries k)
        ((q d i ^ z : (PowerSeries k)ˣ) : PowerSeries k) =
      (((genericParam k ^ D.d i) ^ z : (LaurentSeries k)ˣ) : LaurentSeries k) := by
  rw [← map_q_eq_laurentParam_pow (show (d i : k) = 1 * (D.d i : k) by rw [one_mul, hd]),
    ← map_zpow]
  rfl

omit [CharZero k] [Fintype I] [DecidableEq I] in
include hd in
/-- The quantum Serre element of the generators vanishes in the extension. -/
lemma quantumSerre_toLaurent (x : I → Free I k) {i j : I}
    (h : mk D.a d (serre d D.a (fun l => PowerSeries.C (x l)) i j) = 0) :
    D.quantumSerre (genericParam k)
        (fun l => toLaurent D.a d (mk D.a d (PowerSeries.C (x l)))) i j = 0 := by
  have e := congrArg (toLaurent D.a d) h
  rw [map_zero, serre, map_sum, map_sum] at e
  rw [← e, CartanDatum.quantumSerre]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [mk_scalarSeries_mul, toLaurent_smul]
  simp only [map_mul, map_pow, map_neg, map_one, map_qBinom]
  rw [show Units.map (algebraMap (PowerSeries k) (LaurentSeries k) :
      PowerSeries k →* LaurentSeries k) (q d i) = genericParam k ^ D.d i from
    map_q_eq_laurentParam_pow (show (d i : k) = 1 * (D.d i : k) by rw [one_mul, hd])]

/-- The quantum group at `v` acts in the extension of `U_ℏ`. -/
def laurentHom : QuantumGroup D.rootLattice (genericParam k) →ₐ[LaurentSeries k]
    LaurentExtension D.a d :=
  QuantumGroup.lift (fun i => toLaurent D.a d (E D.a d i)) (fun i => toLaurent D.a d (F D.a d i))
    (fun γ => toLaurent D.a d (K D.a d γ)) fun x y h => by
      have hform : ∀ (γ : I →₀ ℤ) (i : I),
          (D.d i : ℤ) * D.rootLattice.coroot i γ = D.form γ (single i 1) := fun γ i => by
        rw [form_single_eq_sum, ← Finsupp.univ_sum_single γ, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [D.rootLattice_coroot_single, Finsupp.univ_sum_single, D.symmetrizable j i]
        ring
      have hv : ∀ z : ℤ, algebraMap (PowerSeries k) (LaurentSeries k)
          ((QuantumGroup.formalExp (algebraMap ℚ k (1 / 2)) ^ z : (PowerSeries k)ˣ) :
            PowerSeries k) = ((genericParam k ^ z : (LaurentSeries k)ˣ) : LaurentSeries k) :=
        fun z => by
          rw [genericParam, laurentParam, mul_one, ← map_zpow]
          rfl
      cases h with
      | K_zero => rw [K_zero_eq_one, map_one]
      | K_add γ δ => rw [← map_mul, K_mul_K]
      | K_mul_E γ i =>
        rw [← map_mul, K_mul_E hd, toLaurent_smul, hform, hv, map_mul]
      | K_mul_F γ i =>
        rw [← map_mul, K_mul_F hd, toLaurent_smul, hform, hv, map_mul]
      | E_mul_F_self i =>
        have hrel : mk D.a d (PowerSeries.C (freeE i * freeF i - freeF i * freeE i)) =
            mk D.a d (kRatio d i (freeH i)) := by
          refine mk_eq_mk_iff.2 (HAdic.subset_closedSpan _ ?_)
          simpa using Rel.E_F (a := D.a) (d := d) i i
        have hne : ((genericParam k ^ D.d i : (LaurentSeries k)ˣ) : LaurentSeries k) -
            ((genericParam k ^ D.d i)⁻¹ : (LaurentSeries k)ˣ) ≠ 0 := by
          rw [sub_ne_zero]
          intro e
          apply laurentParam_pow_ne_one (one_ne_zero (α := k)) (D.d i + D.d i)
            (by have := D.d_pos i; omega)
          nth_rw 1 [pow_add, Units.ext e, inv_mul_cancel]
        rw [eq_inv_smul_iff₀ hne, ← map_mul, ← map_mul, ← map_sub, E, F, ← map_mul, ← map_mul,
          ← map_sub, ← map_mul, ← map_mul, ← map_sub, ← map_sub, hrel,
          show D.rootLattice.root i = single i 1 from rfl, ← Finsupp.single_neg, K_single_one,
          K_single_neg_one, ← map_sub, ← qDiff_mul_kRatio, mk_scalarSeries_mul,
          toLaurent_smul, qDiff, map_sub]
        have h1 := map_q_zpow_eq hd i 1
        have h2 := map_q_zpow_eq hd i (-1)
        rw [zpow_one, zpow_one] at h1
        rw [zpow_neg_one, zpow_neg_one] at h2
        rw [h1, h2]
      | E_mul_F_ne i j hij =>
        have hrel : mk D.a d (PowerSeries.C (freeE i * freeF j - freeF j * freeE i)) = 0 := by
          refine (mk_eq_mk_iff.2 ?_).trans (map_zero _)
          rw [sub_zero]
          refine HAdic.subset_closedSpan _ ?_
          simpa [hij] using Rel.E_F (a := D.a) (d := d) i j
        rw [map_sub, map_mul, map_mul, map_sub, map_mul, map_mul, sub_eq_zero] at hrel
        rw [← map_mul, ← map_mul]
        exact congrArg _ hrel
      | serre_E i j hij =>
        refine quantumSerre_toLaurent hd _ ((mk_eq_mk_iff.2 ?_).trans (map_zero _))
        rw [sub_zero]
        exact HAdic.subset_closedSpan _ (Rel.serre_E i j hij)
      | serre_F i j hij =>
        refine quantumSerre_toLaurent hd _ ((mk_eq_mk_iff.2 ?_).trans (map_zero _))
        rw [sub_zero]
        exact HAdic.subset_closedSpan _ (Rel.serre_F i j hij)

/-- The classes of symbols evaluate in the extension as the generators of the quantum group at
`v`. -/
theorem evaluates_laurentHom :
    Evaluates D d (genericParam k) (algebraMap (PowerSeries k) (LaurentSeries k))
      (classesToLaurent D.a d)
      ((constSeries k _).comp (constClass D.a d).rangeRestrict) (laurentHom hd)
      (fun i => (constClass D.a d).rangeRestrict (freeH i)) where
  map_scalar s u := by
    obtain ⟨x, rfl⟩ := (⟨_, mapAlgHom_symbolLift u⟩ :
      ∃ x, mapAlgHom (constClass D.a d).rangeRestrict x = u)
    rw [← mapAlgHom_scalarSeries (constClass D.a d).rangeRestrict, ← map_mul,
      classesToLaurent_mapAlgHom, classesToLaurent_mapAlgHom, mk_scalarSeries_mul, toLaurent_smul]
  map_q i := by simpa using map_q_zpow_eq hd i 1
  symm i j := by
    have h := congrArg (fun m : ℤ => (m : k)) (D.symmetrizable i j)
    push_cast at h
    rw [half, half, hd, hd, mul_assoc, mul_assoc, h]
  action_H i := rfl
  commute_H i j := Subtype.ext (commute_constClass_H i j).eq
  map_E i := by
    refine Eq.trans ?_ (QuantumGroup.lift_E _ _ _ _ i).symm
    rw [E, ← classesToLaurent_mapAlgHom]
    simp [mapAlgHom_apply, constSeries]
  map_F i := by
    refine Eq.trans ?_ (QuantumGroup.lift_F _ _ _ _ i).symm
    rw [F, ← classesToLaurent_mapAlgHom]
    simp [mapAlgHom_apply, constSeries]
  map_Ki i := by
    refine Eq.trans ?_ (QuantumGroup.lift_K _ _ _ _ _).symm
    rw [show D.rootLattice.root i = single i 1 from rfl, K_single_one, kSeries,
      ← classesToLaurent_mapAlgHom, mapAlgHom_expSeries_apply, map_smul]

variable (k) in
/-- The map `ℚ(q) → k((ℏ))`, `q ↦ exp (ℏ / 2)`. -/
def genericScalar : RatFunc ℚ →+* LaurentSeries k :=
  ratHom (evalLaurent_genericParam_injective k)

/-- `q` goes to `v`. -/
lemma genericScalar_qVar :
    genericScalar k (qVar : RatFunc ℚ) = (genericParam k : LaurentSeries k) := by
  rw [genericScalar, ratHom_qVar]

/-- The map from the quantum group over `ℚ(q)` to the extension of `U_ℏ`. -/
def genericHom : QuantumGroup D.rootLattice qVar →+* LaurentExtension D.a d :=
  (laurentHom hd).toRingHom.comp
    (QuantumGroup.mapParameter (genericScalar k) genericScalar_qVar)

/-- The map is semilinear along `q ↦ v`. -/
lemma genericHom_smul (c : RatFunc ℚ) (x : QuantumGroup D.rootLattice qVar) :
    genericHom hd (c • x) = genericScalar k c • genericHom hd x := by
  simp [genericHom, QuantumGroup.mapParameter_smul]

@[simp] lemma genericHom_E (i : I) :
    genericHom hd (QuantumGroup.E i) = toLaurent D.a d (E D.a d i) := by
  simp [genericHom, laurentHom]

@[simp] lemma genericHom_F (i : I) :
    genericHom hd (QuantumGroup.F i) = toLaurent D.a d (F D.a d i) := by
  simp [genericHom, laurentHom]

@[simp] lemma genericHom_K (γ : I →₀ ℤ) :
    genericHom hd (QuantumGroup.K γ) = toLaurent D.a d (K D.a d γ) := by
  simp [genericHom, laurentHom]

/-- The root vectors in the `E i` go to those of `U_ℏ`. -/
theorem genericHom_rootVectorE (w : List I) (r : Fin w.length) :
    genericHom hd (QuantumGroup.rootVectorE D.rootLattice qVar w r) =
      toLaurent D.a d (rootVectorE D.a d w r) := by
  have hq := laurentParam_pow_ne_one (one_ne_zero (α := k))
  rw [genericHom, RingHom.comp_apply, QuantumGroup.mapParameter_rootVectorE _ _
    NegativeHalf.qVar_pow_ne_one hq, rootVectorE, ← classesToLaurent_mapAlgHom,
    ← HAdic.extend_constSeries_comp]
  exact ((evaluates_laurentHom hd).map_rootVectorE hq w r).symm

/-- The root vectors in the `F i` go to those of `U_ℏ`. -/
theorem genericHom_rootVectorF (w : List I) (r : Fin w.length) :
    genericHom hd (QuantumGroup.rootVectorF D.rootLattice qVar w r) =
      toLaurent D.a d (rootVectorF D.a d w r) := by
  have hq := laurentParam_pow_ne_one (one_ne_zero (α := k))
  rw [genericHom, RingHom.comp_apply, QuantumGroup.mapParameter_rootVectorF _ _
    NegativeHalf.qVar_pow_ne_one hq, rootVectorF, ← classesToLaurent_mapAlgHom,
    ← HAdic.extend_constSeries_comp]
  exact ((evaluates_laurentHom hd).map_rootVectorF hq w r).symm

/-- A Laurent polynomial in `q` goes to the series in `v`. -/
theorem genericScalar_integralLaurentHom (c : LaurentPolynomial ℤ) :
    genericScalar k (integralLaurentHom c) = algebraMap (PowerSeries k) (LaurentSeries k)
      (LaurentPolynomial.eval₂ (Int.castRingHom _) (vParam k) c) := by
  induction c using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | C_mul_T n z =>
    have hu : Units.map (genericScalar k : RatFunc ℚ →* LaurentSeries k) qVar =
        Units.map (algebraMap (PowerSeries k) (LaurentSeries k) :
          PowerSeries k →* LaurentSeries k) (vParam k) :=
      Units.ext (genericScalar_qVar.trans (by rw [genericParam, laurentParam, mul_one]; rfl))
    have hz := congrArg (fun u : (LaurentSeries k)ˣ => ((u ^ n : (LaurentSeries k)ˣ) :
      LaurentSeries k)) hu
    simp only [← map_zpow, Units.coe_map, MonoidHom.coe_coe] at hz
    simp only [map_mul, integralLaurentHom_T, hz, LaurentPolynomial.eval₂_T]
    simp

include hd in
/-- The inverse factorials go to those of `U_ℏ`. -/
theorem genericScalar_inv_qFactorial (i : I) (n : ℕ) :
    genericScalar k (qFactorial (qVar ^ D.d i) n)⁻¹ =
      algebraMap (PowerSeries k) (LaurentSeries k) (invFactorial d i n) := by
  rw [(evaluates_laurentHom hd).map_invFactorial i n, map_inv₀, map_qFactorial, map_pow]
  congr 4
  exact Units.ext genericScalar_qVar

/-- The divided powers of the generators `E i` go to those of `U_ℏ`. -/
theorem genericHom_dividedE (i : I) (n : ℕ) :
    genericHom hd (QuantumGroup.dividedE i n) = toLaurent D.a d (dividedE D.a d i n) := by
  rw [QuantumGroup.dividedE, genericHom_smul, map_pow, genericHom_E,
    genericScalar_inv_qFactorial hd, dividedE, toLaurent_smul, map_pow]

/-- The divided powers of the generators `F i` go to those of `U_ℏ`. -/
theorem genericHom_dividedF (i : I) (n : ℕ) :
    genericHom hd (QuantumGroup.dividedF i n) = toLaurent D.a d (dividedF D.a d i n) := by
  rw [QuantumGroup.dividedF, genericHom_smul, map_pow, genericHom_F,
    genericScalar_inv_qFactorial hd, dividedF, toLaurent_smul, map_pow]

/-- The divided powers of the root vectors in the `E i` go to the PBW monomials of `U_ℏ`. -/
theorem genericHom_pbwDividedE {w : List I} (n : Fin w.length → ℕ) :
    genericHom hd (QuantumGroup.pbwDividedE D.rootLattice qVar w n) =
      toLaurent D.a d (pbwMonomial D d w 0 0 n) := by
  have h0 : (List.ofFn fun r : Fin w.length =>
      algebraMap (PowerSeries k) (FormalQuantumGroup D.a d) (invFactorial d (w.get r) 0) *
        rootVectorF D.a d w r ^ 0).reverse.prod = 1 :=
    List.prod_eq_one fun x hx => by
      obtain ⟨r, rfl⟩ := List.mem_ofFn.1 (List.mem_reverse.1 hx)
      simp [invFactorial, qFactorial_zero]
  simp only [pbwMonomial, Pi.zero_apply, h0, zero_smul, Finset.sum_const_zero, K_zero_eq_one,
    cartanMonomial_zero,
    one_mul, QuantumGroup.pbwDividedE, map_list_prod, List.map_reverse, List.map_ofFn,
    Function.comp_def, genericHom_smul, map_pow, genericHom_rootVectorE, map_mul,
    genericScalar_inv_qFactorial hd, AlgHom.commutes]
  congr 2
  exact List.ofFn_inj.2 (funext fun r => by rw [algebraMap_smul, ← Algebra.smul_def])

/-- The divided powers of the root vectors in the `F i`, times `K_m`, go to the PBW monomials of
`U_ℏ`. -/
theorem genericHom_pbwDividedF {w : List I} (m : Fin w.length → ℕ) :
    genericHom hd (QuantumGroup.pbwDividedF D.rootLattice qVar w m *
      QuantumGroup.K (∑ r, m r • D.wordRoot w r)) =
      toLaurent D.a d (pbwMonomial D d w m 0 0) := by
  have h0 : (List.ofFn fun r : Fin w.length =>
      algebraMap (PowerSeries k) (FormalQuantumGroup D.a d) (invFactorial d (w.get r) 0) *
        rootVectorE D.a d w r ^ 0).reverse.prod = 1 :=
    List.prod_eq_one fun x hx => by
      obtain ⟨r, rfl⟩ := List.mem_ofFn.1 (List.mem_reverse.1 hx)
      simp [invFactorial, qFactorial_zero]
  simp only [pbwMonomial, Pi.zero_apply, h0, cartanMonomial_zero, mul_one,
    QuantumGroup.pbwDividedF, map_list_prod, List.map_reverse, List.map_ofFn, genericHom_K,
    Function.comp_def, genericHom_smul, map_pow, genericHom_rootVectorF, map_mul,
    genericScalar_inv_qFactorial hd, AlgHom.commutes]
  congr 3
  exact List.ofFn_inj.2 (funext fun r => by rw [algebraMap_smul, ← Algebra.smul_def])

/-- For standard data `U_ℏ` embeds in its extension to Laurent series. -/
theorem IsStandardData.toLaurent_injective {w : List I} (h : IsStandardData D d w) :
    Function.Injective (toLaurent D.a d) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  have hloc : IsLocalizedModule (Submonoid.powers (PowerSeries.X : PowerSeries k))
      (TensorProduct.mk (PowerSeries k) (LaurentSeries k) (FormalQuantumGroup D.a d) 1) :=
    (isLocalizedModule_iff_isBaseChange (Submonoid.powers _) (LaurentSeries k) _).2
      (TensorProduct.isBaseChange _ _ _)
  obtain ⟨⟨s, n, rfl⟩, hs⟩ := (IsLocalizedModule.eq_zero_iff
    (Submonoid.powers (PowerSeries.X : PowerSeries k))
    (TensorProduct.mk (PowerSeries k) (LaurentSeries k) (FormalQuantumGroup D.a d) 1)).1 hx
  exact (isTopologicalBasis_pbwMonomial h.isFiniteType h.isLongestWord one_ne_zero
    (fun i => by rw [one_mul, h.coe_scaling] : ∀ i, (d i : k) = 1 * D.d i)).eq_zero_of_smul_eq_zero
      (pow_ne_zero n PowerSeries.X_ne_zero) hs

end FormalQuantumGroup

end Canon

end
