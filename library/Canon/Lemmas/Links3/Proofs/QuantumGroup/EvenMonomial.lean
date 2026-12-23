import Canon.Lemmas.Links3.Proofs.QuantumGroup.EvenBinomial
import Canon.Lemmas.Links3.Proofs.QuantumGroup.RootVector
import Canon.Lemmas.QuantumGroup.SimplyConnected
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.GramMatrix
import Canon.Published3.QuantumGroup.EvenDualElement
import Canon.QuantumGroup.PBWDividedElement

/-!
# The even monomials of the integral form

The elements `e^ev(n)` of a quantum group over the field of rational functions in `v`, and the dual
elements of the simply connected quantum group, become the even monomials of the quantum group over
formal power series in `ℏ` when `v = exp (ℏ / 2)`.  The generator `K̆_i` of the simply connected
quantum group becomes the exponential of the `i`-th fundamental weight, whose coordinates are a row
of the inverse of the Gram matrix of the coroots.

## Main results

* `Published3.Links.EvenMonomial.exists_map_evenMonomial`: the elements `e^ev(n)`.
* `Published3.Links.EvenMonomial.exists_map_evenDualMonomial`: the dual elements.
-/

noncomputable section

open PowerSeries Canon.FormalQuantumGroup
open AddMonoidAlgebra (single)
open Canon.QuantumGroup (formalExp)
open QuantumGroup (CartanDatum LatticeDatum Uq genericParameter)

namespace Published3.Links.EvenMonomial

/-- A map from the quantum group of the root lattice extends to a larger lattice when the elements
of the lattice act in the target with the right weights. -/
theorem exists_extend {I Λ k B : Type*} [AddCommGroup Λ] [Field k] [Ring B] [Algebra k B]
    {C : CartanDatum I} {q : kˣ} (R : LatticeDatum C Λ)
    (φ : Uq k q (QuantumGroup.RootDatum.rootLattice C) →ₐ[k] B) (g : Multiplicative Λ →* B)
    (hg : ∀ γ, g (.ofAdd (Uq.rootSum R γ)) = φ (Uq.K _ _ _ γ))
    (hE : ∀ μ i, g (.ofAdd μ) * φ (Uq.E _ _ _ i) =
      ((q ^ R.pairing i μ : kˣ) : k) • (φ (Uq.E _ _ _ i) * g (.ofAdd μ)))
    (hF : ∀ μ i, g (.ofAdd μ) * φ (Uq.F _ _ _ i) =
      ((q ^ (-R.pairing i μ) : kˣ) : k) • (φ (Uq.F _ _ _ i) * g (.ofAdd μ))) :
    ∃ ψ : Uq k q R →ₐ[k] B, (∀ x, ψ (Uq.ofRootLattice q R x) = φ x) ∧
      ∀ μ, ψ (Uq.K _ _ _ μ) = g (.ofAdd μ) := by
  let ψ : Uq k q R →ₐ[k] B :=
    Uq.lift (fun i => φ (Uq.E _ _ _ i)) (fun i => φ (Uq.F _ _ _ i)) (fun μ => g (.ofAdd μ))
      (map_one g) (fun μ ν => (map_mul g _ _).symm) hE hF
      (fun i => by
        rw [← Uq.rootSum_root R i, ← map_neg, hg, hg, ← map_mul, ← map_mul, ← map_sub, ← map_sub,
          ← map_smul, Uq.E_mul_F_sub])
      (fun i j hij => by rw [← map_mul, ← map_mul, Uq.E_mul_F_comm hij])
      (fun i j hij => by rw [← QuantumGroup.map_qSerre, Uq.qSerre_E hij, map_zero])
      (fun i j hij => by rw [← QuantumGroup.map_qSerre, Uq.qSerre_F hij, map_zero])
  refine ⟨ψ, fun x => ?_, fun μ => Uq.lift_K ..⟩
  refine DFunLike.congr_fun (f := ψ.comp (Uq.ofRootLattice q R)) (Uq.hom_ext (fun i => ?_)
    (fun i => ?_) fun μ => ?_) x
  · exact (congrArg ψ (Uq.ofRootLattice_E q R i)).trans (Uq.lift_E ..)
  · exact (congrArg ψ (Uq.ofRootLattice_F q R i)).trans (Uq.lift_F ..)
  · exact ((congrArg ψ (Uq.ofRootLattice_K q R μ)).trans (Uq.lift_K ..)).trans (hg μ)

variable {k : Type*} [Field k] [CharZero k] [Algebra ℚ k] {I : Type*} [Fintype I] [DecidableEq I]
  {C : CartanDatum I} {d : I → kˣ}

section Root

variable (hd : ∀ i, (d i : k) = C.d i)

/-- The map from the official quantum group of the root lattice over `ℚ(v)` to the quantum group
over formal power series, extended to Laurent series, with `v ↦ exp (ℏ / 2)`. -/
def seriesHom : Uq (RatFunc ℚ) (genericParameter ℚ) (QuantumGroup.RootDatum.rootLattice C) →+*
    LaurentExtension C.toOther.a d :=
  (genericHom (D := C.toOther) hd).comp (Uq.genericEquiv C : _ →+* _)

/-- The map is semilinear along `v ↦ exp (ℏ / 2)`. -/
theorem seriesHom_smul (c : RatFunc ℚ)
    (x : Uq (RatFunc ℚ) (genericParameter ℚ) (QuantumGroup.RootDatum.rootLattice C)) :
    seriesHom hd (c • x) = genericScalar k c • seriesHom hd x :=
  (congrArg (genericHom (D := C.toOther) hd) (map_smul (Uq.genericEquiv C) c x)).trans
    (genericHom_smul (D := C.toOther) hd _ _)

/-- The generators `E_i`. -/
theorem seriesHom_E (i : I) : seriesHom hd (Uq.E _ _ _ i) = toLaurent _ d (E _ d i) :=
  (congrArg (genericHom (D := C.toOther) hd) (Uq.genericEquiv_E C i)).trans
    (genericHom_E (D := C.toOther) hd i)

/-- The generators `F_i`. -/
theorem seriesHom_F (i : I) : seriesHom hd (Uq.F _ _ _ i) = toLaurent _ d (F _ d i) :=
  (congrArg (genericHom (D := C.toOther) hd) (Uq.genericEquiv_F C i)).trans
    (genericHom_F (D := C.toOther) hd i)

/-- The generators `K_γ`. -/
theorem seriesHom_K (γ : I →₀ ℤ) : seriesHom hd (Uq.K _ _ _ γ) = toLaurent _ d (K _ d γ) :=
  (congrArg (genericHom (D := C.toOther) hd) (Uq.genericEquiv_K C γ)).trans
    (genericHom_K (D := C.toOther) hd γ)

/-- The monomials in the divided powers of the root vectors `F_γ`, with their factors `K_n`. -/
theorem seriesHom_neg (w : List I) (n : Fin w.length → ℕ) :
    seriesHom hd (Uq.negDividedMonomial _ _ C w n * Uq.pbwCartan _ _ C w n) =
      toLaurent _ d (pbwMonomial C.toOther d w n 0 0) := by
  refine (congrArg (genericHom (D := C.toOther) hd) ?_).trans
    (genericHom_pbwDividedF (D := C.toOther) hd n)
  refine (map_mul (Uq.genericEquiv C) _ _).trans (congrArg₂ (· * ·)
    (RootVector.otherEquiv_negDividedMonomial C _ w n)
    ((RootVector.otherEquiv_pbwCartan C _ w n).trans ?_))
  refine congrArg Canon.QuantumGroup.K (Finset.sum_congr rfl fun r _ => congrArg (n r • ·) ?_)
  simp [Canon.RootDatum.rootHom, Canon.CartanDatum.rootLattice, Finsupp.linearCombination_apply]

/-- The monomials in the divided powers of the root vectors `E_γ`. -/
theorem seriesHom_pos (w : List I) (n : Fin w.length → ℕ) :
    seriesHom hd (Uq.posDividedMonomial _ _ C w n) =
      toLaurent _ d (pbwMonomial C.toOther d w 0 0 n) :=
  (congrArg (genericHom (D := C.toOther) hd)
    (RootVector.otherEquiv_posDividedMonomial C _ w n)).trans
      (genericHom_pbwDividedE (D := C.toOther) hd n)

end Root

/-- **The even monomials.**  There is a map from the official quantum group over `ℚ(v)` to the one
over formal power series, extended to Laurent series, with `v ↦ exp (ℏ / 2)` and generators going to
generators, and it sends the official element `e^ev(n)` of every word to the even monomial. -/
theorem exists_map_evenMonomial (hd : ∀ i, (d i : k) = C.d i) :
    ∃ φ : Uq (RatFunc ℚ) (genericParameter ℚ) (QuantumGroup.RootDatum.rootLattice C) →+*
        LaurentExtension C.toOther.a d,
      (∀ c, φ (algebraMap _ _ c) = algebraMap (LaurentSeries k) _ (genericScalar k c)) ∧
      (∀ i, φ (Uq.E _ _ _ i) = toLaurent _ d (E _ d i)) ∧
      (∀ i, φ (Uq.F _ _ _ i) = toLaurent _ d (F _ d i)) ∧
      (∀ γ, φ (Uq.K _ _ _ γ) = toLaurent _ d (K _ d γ)) ∧
      ∀ (w : List I) (J : PBWIndex w),
        φ (Uq.pbwDividedElementEv ℚ C w J) = toLaurent _ d (evenMonomial C.toOther d w J) := by
  refine ⟨seriesHom hd, fun c => ?_, seriesHom_E hd, seriesHom_F hd, seriesHom_K hd, fun w J => ?_⟩
  · rw [Algebra.algebraMap_eq_smul_one, seriesHom_smul, map_one, Algebra.algebraMap_eq_smul_one]
  let χ : AddMonoidAlgebra (RatFunc ℚ) (I → ℤ) →+* LaurentExtension C.toOther.a d :=
    (seriesHom hd).comp (Uq.ofLaurent (RatFunc ℚ) (genericParameter ℚ) C : _ →+* _)
  have hχ (μ : I → ℤ) (c : RatFunc ℚ) : χ (single μ c) = genericScalar k c •
      toLaurent _ d (K _ d ((Finsupp.linearEquivFunOnFinite ℤ ℤ I).symm μ)) := by
    rw [← seriesHom_K hd, ← seriesHom_smul]
    exact congrArg (seriesHom hd) (AddMonoidAlgebra.lift_single _ _ _)
  have hv : χ (single 0 RatFunc.X) = algebraMap (LaurentSeries k) _ (genericParam k) := by
    rw [hχ, map_zero, K_zero_eq_one, map_one, ← genericScalar_qVar, Algebra.algebraMap_eq_smul_one]
    rfl
  have hK (i : I) : χ (single (Pi.single i 2) 1) = toLaurent _ d (mk _ d
      (expSeries (k := k) (cartanRow (Matrix.diagonal fun i => (d i : k)) i))) := by
    rw [hχ, map_one, one_smul, K, cartanRow]
    refine congrArg (fun x => toLaurent _ d (mk _ d (expSeries (k := k) x)))
      (Finset.sum_congr rfl fun j _ => congrArg (· • freeH j) ?_)
    by_cases hj : i = j
    · subst hj
      simp [half]
    · simp [hj, Ne.symm hj]
  rw [evenMonomial, map_mul (toLaurent _ d), map_mul (toLaurent _ d), ← seriesHom_neg hd,
    ← seriesHom_pos hd, ← EvenBinomial.map_cartanQEv hd _ χ hv hK]
  exact (map_mul (seriesHom hd) _ _).trans (congrArg (· * _) (map_mul (seriesHom hd) _ _))

section Weight

omit [CharZero k] [Fintype I] [DecidableEq I] in
/-- An exponential of Cartan elements moved past an element of weight `s`. -/
theorem exp_mul_C {a : I → I → ℤ} {z x : Free I k} {s : k}
    (h : constClass a d z * constClass a d x = constClass a d x * constClass a d z +
      s • constClass a d x) :
    mk a d (expSeries (k := k) z) * mk a d (PowerSeries.C x) =
      (formalExp s : k⟦X⟧) •
        (mk a d (PowerSeries.C x) * mk a d (expSeries (k := k) z)) := by
  rw [← map_mul, ← map_mul, ← mk_scalarSeries_mul]
  refine mk_congr ?_
  have hC : mapAlgHom (constClass a d) (PowerSeries.C x) = PowerSeries.C (constClass a d x) := by
    simp [mapAlgHom_apply]
  rw [map_mul, map_mul, map_mul, mapAlgHom_scalarSeries, mapAlgHom_expSeries_apply, hC]
  exact expSeries_mul_C h

omit [CharZero k] [Algebra ℚ k] [Fintype I] [DecidableEq I] in
/-- The Cartan matrix in terms of the Gram matrix of the coroots. -/
theorem cartan_eq (hd : ∀ i, (d i : k) = C.d i) (l i : I) :
    (C.cartan l i : k) = gramMatrix C.toOther.a d i l * d i ∧
      (C.cartan l i : k) = gramMatrix C.toOther.a d l i * d i := by
  have h := congrArg (fun n : ℤ => (n : k)) (C.symm l i)
  beta_reduce at h
  rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ← hd, ← hd] at h
  constructor
  · exact ((mul_assoc _ _ _).trans (by rw [Units.inv_mul, mul_one]; rfl)).symm
  · refine mul_left_cancel₀ (d l).ne_zero (h.trans ?_)
    change _ = (d l : k) * ((C.cartan i l : k) * ↑(d l)⁻¹ * d i)
    rw [mul_comm (C.cartan i l : k), mul_assoc, ← mul_assoc, Units.mul_inv, one_mul, mul_comm]

omit [CharZero k] in
/-- The product of the inverse Gram matrix with the Cartan matrix. -/
theorem sum_gramMatrix_inv_mul (hC : C.IsFiniteType) (hd : ∀ i, (d i : k) = C.d i) (i j : I) :
    ∑ l, (gramMatrix C.toOther.a d)⁻¹ j l * (C.cartan l i : k) =
      if j = i then (d i : k) else 0 := by
  simp_rw [fun l => (cartan_eq hd l i).2, ← mul_assoc]
  rw [← Finset.sum_mul, ← Matrix.mul_apply,
    Matrix.nonsing_inv_mul _ (isUnit_det_gramMatrix (C.isFiniteType_toOther hC) d),
    Matrix.one_apply, ite_mul, one_mul, zero_mul]

omit [CharZero k] in
/-- The product of the Cartan matrix with the inverse Gram matrix. -/
theorem sum_mul_gramMatrix_inv (hC : C.IsFiniteType) (hd : ∀ i, (d i : k) = C.d i) (i j : I) :
    ∑ l, (C.cartan l i : k) * (gramMatrix C.toOther.a d)⁻¹ l j =
      if i = j then (d i : k) else 0 := by
  simp_rw [fun l => (cartan_eq hd l i).1, mul_right_comm _ (d i : k)]
  rw [← Finset.sum_mul, ← Matrix.mul_apply,
    Matrix.mul_nonsing_inv _ (isUnit_det_gramMatrix (C.isFiniteType_toOther hC) d),
    Matrix.one_apply, ite_mul, one_mul, zero_mul]

omit [CharZero k] in
/-- The coordinates of an element of the root lattice against the inverse Gram matrix. -/
theorem sum_rootSum_mul (hC : C.IsFiniteType) (hd : ∀ i, (d i : k) = C.d i) (γ : I →₀ ℤ) (l : I) :
    ∑ j, ((Uq.rootSum C.weightDatum γ j : ℤ) : k) * (gramMatrix C.toOther.a d)⁻¹ j l =
      γ l * d l := by
  have h (j : I) : ((Uq.rootSum C.weightDatum γ j : ℤ) : k) =
      ∑ i, (C.cartan j i : k) * (γ i : k) := by
    refine (congrArg Int.cast (congrFun (Uq.rootSum_weightLattice_eq_mulVec C γ) j)).trans ?_
    simp [Matrix.mulVec, dotProduct]
  simp_rw [h, Finset.sum_mul, mul_right_comm _ (γ _ : k)]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, sum_mul_gramMatrix_inv hC hd]
  simp [mul_comm]

omit [CharZero k] [DecidableEq I] in
/-- The weight of an element under a combination of the rows of a matrix. -/
theorem sum_cartanRow_mul {a : I → I → ℤ} (M : Matrix I I k) {x : Free I k} {e : I → k}
    (h : ∀ l, constClass a d (freeH l) * constClass a d x =
      constClass a d x * constClass a d (freeH l) + e l • constClass a d x) (μ : I → k) :
    constClass a d (∑ j, μ j • cartanRow M j) * constClass a d x =
      constClass a d x * constClass a d (∑ j, μ j • cartanRow M j) +
        (∑ j, μ j * ∑ l, M j l * e l) • constClass a d x := by
  simp only [cartanRow, map_sum, map_smul, Finset.sum_mul, Finset.mul_sum, Finset.sum_smul,
    Finset.smul_sum, smul_mul_assoc, mul_smul_comm, h, smul_add, smul_smul,
    Finset.sum_add_distrib, mul_assoc]

/-- The powers of `v` as exponentials. -/
theorem genericScalar_zpow (z : ℤ) :
    genericScalar k ((genericParameter ℚ ^ z : (RatFunc ℚ)ˣ) : RatFunc ℚ) =
      algebraMap k⟦X⟧ (LaurentSeries k) (formalExp ((z : k) * (1 / 2)) : k⟦X⟧) := by
  have := charZero_laurentSeries (k := k)
  refine (Canon.map_qVar_zpow (evalLaurent_genericParam_injective k) z).trans ?_
  rw [genericParam, laurentParam, ← map_zpow, ← Canon.QuantumGroup.formalExp_intCast_mul, mul_one,
    map_div₀, map_one, map_ofNat]
  rfl

/-- The exponential of a combination of fundamental weights moved past an element whose weight is
plus or minus a simple root. -/
theorem exp_mul_toLaurent (hC : C.IsFiniteType) (hd : ∀ i, (d i : k) = C.d i) {x : Free I k} {i : I}
    {ε : ℤ} (h : ∀ l, constClass C.toOther.a d (freeH l) * constClass C.toOther.a d x =
      constClass C.toOther.a d x * constClass C.toOther.a d (freeH l) +
        (ε * C.cartan l i : k) • constClass C.toOther.a d x)
    {g : Multiplicative (I → ℤ) →* LaurentExtension C.toOther.a d}
    (hg : ∀ μ : I → ℤ, g (.ofAdd μ) = toLaurent _ d (mk _ d (expSeries (k := k)
      (∑ j, (μ j : k) • (1 / 2 : k) • cartanRow (gramMatrix C.toOther.a d)⁻¹ j)))) (μ : I → ℤ) :
    g (.ofAdd μ) * toLaurent _ d (mk _ d (PowerSeries.C x)) =
      genericScalar k ((genericParameter ℚ ^ (ε * C.weightDatum.pairing i μ) : (RatFunc ℚ)ˣ) :
        RatFunc ℚ) • (toLaurent _ d (mk _ d (PowerSeries.C x)) * g (.ofAdd μ)) := by
  simp_rw [smul_smul] at hg
  rw [hg, ← map_mul, exp_mul_C (sum_cartanRow_mul _ h _), toLaurent_smul, map_mul,
    genericScalar_zpow]
  congr 5
  simp_rw [mul_left_comm _ (ε : k), ← Finset.mul_sum, sum_gramMatrix_inv_mul hC hd]
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj])
    (fun h => (h (Finset.mem_univ i)).elim), if_pos rfl, hd]
  change _ = ((ε * ((C.d i : ℤ) * μ i) : ℤ) : k) * _
  push_cast
  ring

/-- **The dual even monomials.**  In finite type there is a map from the official simply connected
quantum group over `ℚ(v)` to the one over formal power series, extended to Laurent series, with
`v ↦ exp (ℏ / 2)`, with `E_i` and `F_i` going to `E_i` and `F_i` and with `K̆_i` going to
`exp (ℏ ϖ_i / 2)` for the `i`-th fundamental weight `ϖ_i`, and it sends the official dual element of
every word to the dual even monomial. -/
theorem exists_map_evenDualMonomial (hC : C.IsFiniteType) (hd : ∀ i, (d i : k) = C.d i) :
    ∃ φ : C.simplyConnectedQuantumGroup (RatFunc ℚ) (genericParameter ℚ) →+*
        LaurentExtension C.toOther.a d,
      (∀ c, φ (algebraMap _ _ c) = algebraMap (LaurentSeries k) _ (genericScalar k c)) ∧
      (∀ i, φ (Uq.E _ _ _ i) = toLaurent _ d (E _ d i)) ∧
      (∀ i, φ (Uq.F _ _ _ i) = toLaurent _ d (F _ d i)) ∧
      (∀ i, φ (Uq.K _ _ _ (Pi.single i 1)) = toLaurent _ d (mk _ d
        (expSeries (k := k) ((1 / 2 : k) • cartanRow (gramMatrix C.toOther.a d)⁻¹ i)))) ∧
      ∀ (w : List I) (J : PBWIndex w), φ (EvenDual.basisElement ℚ C w J) =
        toLaurent _ d (evenDualMonomial C.toOther d w J) := by
  let B := LaurentExtension C.toOther.a d
  let : Algebra (RatFunc ℚ) B := Algebra.compHom B (genericScalar k)
  have hsmul (c : RatFunc ℚ) (x : B) : c • x = genericScalar k c • x := rfl
  obtain ⟨g, hg⟩ := EvenBinomial.exists_cartanHom (a := C.toOther.a) (d := d)
    (gramMatrix C.toOther.a d)⁻¹
  let φ : Uq (RatFunc ℚ) (genericParameter ℚ) (QuantumGroup.RootDatum.rootLattice C) →ₐ[RatFunc ℚ]
      B := AlgHom.mk (seriesHom hd) fun c => by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, hsmul]
      exact (seriesHom_smul hd c 1).trans (congrArg _ (map_one _))
  have hφ (x) : φ x = seriesHom hd x := rfl
  have hroot (γ : I →₀ ℤ) : g (.ofAdd (Uq.rootSum C.weightDatum γ)) = φ (Uq.K _ _ _ γ) := by
    rw [hφ, seriesHom_K, hg, K]
    refine congrArg (fun x => toLaurent _ d (mk _ d (expSeries (k := k) x))) ?_
    simp only [cartanRow, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_smul]
    refine congrArg (· • freeH l) ?_
    simp_rw [mul_left_comm _ (1 / 2 : k), ← Finset.mul_sum]
    rw [sum_rootSum_mul hC hd]
    simp [half]
    ring
  have hE (μ : I → ℤ) (i : I) : g (.ofAdd μ) * φ (Uq.E _ _ _ i) =
      ((genericParameter ℚ ^ C.weightDatum.pairing i μ : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
        (φ (Uq.E _ _ _ i) * g (.ofAdd μ)) := by
    rw [hφ, seriesHom_E, hsmul, E, exp_mul_toLaurent (ε := 1) hC hd (fun l => ?_) hg, one_mul]
    rw [Int.cast_one, one_mul]
    exact constClass_H_mul_E l i
  have hF (μ : I → ℤ) (i : I) : g (.ofAdd μ) * φ (Uq.F _ _ _ i) =
      ((genericParameter ℚ ^ (-C.weightDatum.pairing i μ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
        (φ (Uq.F _ _ _ i) * g (.ofAdd μ)) := by
    rw [hφ, seriesHom_F, hsmul, F, exp_mul_toLaurent (ε := -1) hC hd (fun l => ?_) hg, neg_one_mul]
    rw [Int.cast_neg, Int.cast_one, neg_one_mul]
    exact constClass_H_mul_F l i
  obtain ⟨ψ, hψ, hψK⟩ := exists_extend C.weightDatum φ g hroot hE hF
  have hψE (i : I) : ψ (Uq.E _ _ _ i) = toLaurent _ d (E _ d i) := by
    rw [← Uq.ofRootLattice_E, hψ, hφ, seriesHom_E]
  have hψF (i : I) : ψ (Uq.F _ _ _ i) = toLaurent _ d (F _ d i) := by
    rw [← Uq.ofRootLattice_F, hψ, hφ, seriesHom_F]
  have hK (i : I) (z : ℤ) : g (.ofAdd (Pi.single i z)) =
      toLaurent _ d (mk _ d (expSeries (k := k) ((z : k) • (1 / 2 : k) •
        cartanRow (gramMatrix C.toOther.a d)⁻¹ i))) := by
    rw [hg, Finset.sum_eq_single i
      (fun j _ hj => by rw [Pi.single_eq_of_ne hj, Int.cast_zero, zero_smul])
      (fun h => (h (Finset.mem_univ i)).elim), Pi.single_eq_same]
  refine ⟨ψ, fun c => ψ.commutes c, hψE, hψF,
    fun i => (hψK _).trans ((hK i 1).trans (by rw [Int.cast_one, one_smul])), fun w J => ?_⟩
  let χ : AddMonoidAlgebra (RatFunc ℚ) (I → ℤ) →+* LaurentExtension C.toOther.a d :=
    (ψ.comp (AddMonoidAlgebra.lift (RatFunc ℚ) _ (I → ℤ)
      { toFun := fun μ => Uq.K (RatFunc ℚ) _ C.weightDatum μ.toAdd
        map_one' := Uq.K_zero
        map_mul' := fun μ ν => (Uq.K_mul_K μ.toAdd ν.toAdd).symm })).toRingHom
  have hχ (μ : I → ℤ) (c : RatFunc ℚ) : χ (single μ c) = genericScalar k c • g (.ofAdd μ) := by
    rw [← hsmul, ← hψK, ← map_smul]
    exact congrArg ψ (AddMonoidAlgebra.lift_single _ _ _)
  have hv : χ (single 0 RatFunc.X) = algebraMap (LaurentSeries k) _ (genericParam k) := by
    rw [hχ, ofAdd_zero, map_one, ← genericScalar_qVar, Algebra.algebraMap_eq_smul_one]
    rfl
  have hχK (i : I) : χ (single (Pi.single i 2) 1) = toLaurent _ d (mk _ d
      (expSeries (k := k) (cartanRow (gramMatrix C.toOther.a d)⁻¹ i))) := by
    rw [hχ, map_one, one_smul, hK, smul_smul, Int.cast_ofNat, mul_one_div_cancel two_ne_zero,
      one_smul]
  rw [evenDualMonomial, map_mul (toLaurent _ d), map_mul (toLaurent _ d), ← seriesHom_neg hd,
    ← seriesHom_pos hd, ← EvenBinomial.map_cartanQEv hd _ χ hv hχK, ← hφ, ← hφ, ← hψ, ← hψ]
  exact (map_mul ψ _ _).trans (congrArg (· * _) (map_mul ψ _ _))

end Weight

end Published3.Links.EvenMonomial
