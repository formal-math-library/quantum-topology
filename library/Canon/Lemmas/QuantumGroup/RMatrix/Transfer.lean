/-
The comparison between the quantum group over the field of fractions of a power series ring
and the h-adic quantum group.
-/
import Canon.Lemmas.Hadic.Fraction
import Canon.Lemmas.QuantumGroup.HadicPBW.Family
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Lemmas.QuantumGroup.RootLatticePresentation
import Canon.Lemmas.QuantumGroup.RootVectorMap
import Canon.Lemmas.QuantumGroup.UhRelations

/-!
# From `U_q(𝔤)` over the field of fractions of `k⟦X⟧` to `U_h(𝔤)`

Let `k` be a field of characteristic zero, `K` the field of fractions of `k⟦X⟧` and
`U_h = UhB k C t` the `h`-adic quantum group at `q = e^{t h}`, where the constant coefficient of
`t` is not zero.  The elements `E i`, `F i` and `K i = e^{d_i t h H_i}` of `U_h` satisfy the
relations of the quantum group `U_q(𝔤)` over `K` with torus the root lattice, once
`q_i - q_i⁻¹` is inverted; so there is a comparison map `U_q(𝔤) → K ⊗ U_h` of `K`-algebras.
Identities between elements of `U_h`, or of its completed tensor powers, that are images of
elements of `U_q(𝔤)` and its tensor powers can be checked in `U_q(𝔤)`, because `U_h` and its
completed tensor powers embed into their extensions of scalars (`Hadic.fracMk_injective`).

## Main definitions and results

* `QuantumGroup.UhB.fracLift`: the comparison map for a unit `u` of `k⟦X⟧` and units `κ i` of
  `U_h` that satisfy the relations of the `K i` at `u`.
* `QuantumGroup.UhB.ofUq k C t ht`: the comparison map at `q`, with `K_i ↦ 1 ⊗ K i`.
* `QuantumGroup.map_rootVectorE_eq_fracMk`, `QuantumGroup.map_rootVectorF_eq_fracMk`: a
  comparison map carries root vectors to root vectors; `UhB.ofUq_rootVectorE_inv` and
  `UhB.ofUq_rootVectorF_inv` are the cases of the root vectors in the universal R-matrix.
-/

open PowerSeries TensorProduct

namespace QuantumGroup

/-- The quantum Serre element of two elements of an algebra `B` over `K` does not change when
it is computed over a ring `A` of which `K` is an algebra, at a unit of `A`. -/
theorem qSerre_units_map {A K B : Type*} [CommRing A] [CommRing K] [Algebra A K] [Ring B]
    [Algebra A B] [Algebra K B] [IsScalarTower A K B] (v : Aˣ) (n : ℕ) (x y : B) :
    qSerre K (Units.map (algebraMap A K).toMonoidHom v) n x y = qSerre A v n x y := by
  unfold qSerre
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← algebraMap_smul K ((-1 : A) ^ l * qBinomial v n l), map_mul, map_pow, map_neg, map_one,
    map_qBinomial]
  rfl

section RootVectors

variable {I : Type*} [DecidableEq I] (k : Type*) [Field k] {U A : Type*} [Ring U]
  [Algebra (FractionRing k⟦X⟧) U] [Ring A] [Algebra k⟦X⟧ A]

/-- A comparison map `ψ : U → K ⊗ A`, from an algebra over the field of fractions `K` of
`k⟦X⟧` to the extension of scalars of a `k⟦X⟧`-algebra `A`, carries the root vectors `E_γ` of
four families of `U` at the image of a unit `v` of `k⟦X⟧` to those of four families of `A` at
`v`, when it carries the families to each other and the quantum factorials at the `v ^ d i`
are units of `k⟦X⟧`. -/
theorem map_rootVectorE_eq_fracMk
    (ψ : U →ₐ[FractionRing k⟦X⟧] FractionRing k⟦X⟧ ⊗[k⟦X⟧] A) (v : (k⟦X⟧)ˣ)
    (C : CartanDatum I) (hv : ∀ (i : I) (n : ℕ), IsUnit (qFactorial (v ^ C.d i) n))
    {e' f' g' ginv' : I → U} {e f g ginv : I → A}
    (he : ∀ i, ψ (e' i) = Hadic.fracMk k A (e i)) (hf : ∀ i, ψ (f' i) = Hadic.fracMk k A (f i))
    (hg : ∀ i, ψ (g' i) = Hadic.fracMk k A (g i))
    (hginv : ∀ i, ψ (ginv' i) = Hadic.fracMk k A (ginv i)) (w : List I) (r : Fin w.length) :
    ψ (rootVectorE (Units.map (algebraMap k⟦X⟧ (FractionRing k⟦X⟧)).toMonoidHom v) C
        e' f' g' ginv' w r) =
      Hadic.fracMk k A (rootVectorE v C e f g ginv w r) := by
  rw [map_rootVectorE ψ, map_rootVectorE (Hadic.fracMk k A) v, funext he, funext hf, funext hg,
    funext hginv]
  exact rootVectorE_baseChange v C hv _ _ _ _ w r

/-- A comparison map `ψ : U → K ⊗ A` carries the root vectors `F_γ` of four families of `U` at
the image of a unit `v` of `k⟦X⟧` to those of four families of `A` at `v`, when it carries the
families to each other and the quantum factorials at the `v ^ d i` are units of `k⟦X⟧`. -/
theorem map_rootVectorF_eq_fracMk
    (ψ : U →ₐ[FractionRing k⟦X⟧] FractionRing k⟦X⟧ ⊗[k⟦X⟧] A) (v : (k⟦X⟧)ˣ)
    (C : CartanDatum I) (hv : ∀ (i : I) (n : ℕ), IsUnit (qFactorial (v ^ C.d i) n))
    {e' f' g' ginv' : I → U} {e f g ginv : I → A}
    (he : ∀ i, ψ (e' i) = Hadic.fracMk k A (e i)) (hf : ∀ i, ψ (f' i) = Hadic.fracMk k A (f i))
    (hg : ∀ i, ψ (g' i) = Hadic.fracMk k A (g i))
    (hginv : ∀ i, ψ (ginv' i) = Hadic.fracMk k A (ginv i)) (w : List I) (r : Fin w.length) :
    ψ (rootVectorF (Units.map (algebraMap k⟦X⟧ (FractionRing k⟦X⟧)).toMonoidHom v) C
        e' f' g' ginv' w r) =
      Hadic.fracMk k A (rootVectorF v C e f g ginv w r) := by
  rw [map_rootVectorF ψ, map_rootVectorF (Hadic.fracMk k A) v, funext he, funext hf, funext hg,
    funext hginv]
  exact rootVectorF_baseChange v C hv _ _ _ _ w r

end RootVectors

namespace UhB

variable {I : Type*} [DecidableEq I] (k : Type*) [Field k] [Algebra ℚ k] (C : CartanDatum I)
  (t : k⟦X⟧)

/-- The image in the extension of scalars of `U_h(𝔤)` of a unit. -/
noncomputable def fracUnit (κ : (UhB k C t)ˣ) : (FractionRing k⟦X⟧ ⊗[k⟦X⟧] UhB k C t)ˣ :=
  Units.map (Hadic.fracMk k (UhB k C t)).toMonoidHom κ

omit [DecidableEq I] in
/-- The image of a unit is `1 ⊗ κ`. -/
theorem fracUnit_val (κ : (UhB k C t)ˣ) :
    (fracUnit k C t κ : FractionRing k⟦X⟧ ⊗[k⟦X⟧] UhB k C t) =
      Hadic.fracMk k (UhB k C t) (κ : UhB k C t) := rfl

omit [DecidableEq I] in
/-- The inverse of the image of a unit is `1 ⊗ κ⁻¹`. -/
theorem fracUnit_inv_val (κ : (UhB k C t)ˣ) :
    (((fracUnit k C t κ)⁻¹ : (FractionRing k⟦X⟧ ⊗[k⟦X⟧] UhB k C t)ˣ) :
        FractionRing k⟦X⟧ ⊗[k⟦X⟧] UhB k C t) =
      Hadic.fracMk k (UhB k C t) ((κ⁻¹ : (UhB k C t)ˣ) : UhB k C t) := by
  rw [fracUnit, ← map_inv]
  rfl

/-- The comparison map from the quantum group over the field of fractions of `k⟦X⟧`, at the
image of a unit `u` of `k⟦X⟧`, to the extension of scalars of `U_h(𝔤)`, for units `κ i` of
`U_h(𝔤)` that satisfy with the `E i`, `F i` the relations of the `K i` at the parameter `u`. -/
noncomputable def fracLift (u : (k⟦X⟧)ˣ) (κ : I → (UhB k C t)ˣ)
    (hκ : ∀ i j, κ i * κ j = κ j * κ i)
    (hκE : ∀ i j, (κ i : UhB k C t) * E k C t j =
      (((u ^ C.d i) ^ C.cartan i j : (k⟦X⟧)ˣ) : k⟦X⟧) • (E k C t j * κ i))
    (hκF : ∀ i j, (κ i : UhB k C t) * F k C t j =
      (((u ^ C.d i) ^ (-C.cartan i j) : (k⟦X⟧)ˣ) : k⟦X⟧) • (F k C t j * κ i))
    (hEF : ∀ i, (((u ^ C.d i : (k⟦X⟧)ˣ) : k⟦X⟧) - (((u ^ C.d i)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧)) •
        (E k C t i * F k C t i - F k C t i * E k C t i) =
      (κ i : UhB k C t) - (((κ i)⁻¹ : (UhB k C t)ˣ) : UhB k C t))
    (hu : ∀ i, ((u ^ C.d i : (k⟦X⟧)ˣ) : k⟦X⟧) - (((u ^ C.d i)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧) ≠ 0)
    (hSE : ∀ i j, i ≠ j →
      qSerre k⟦X⟧ (u ^ C.d i) (C.serreExp i j) (E k C t i) (E k C t j) = 0)
    (hSF : ∀ i j, i ≠ j →
      qSerre k⟦X⟧ (u ^ C.d i) (C.serreExp i j) (F k C t i) (F k C t j) = 0) :
    Uq (FractionRing k⟦X⟧) (Units.map (algebraMap k⟦X⟧ (FractionRing k⟦X⟧)).toMonoidHom u)
        (RootDatum.rootLattice C) →ₐ[FractionRing k⟦X⟧]
      FractionRing k⟦X⟧ ⊗[k⟦X⟧] UhB k C t :=
  Uq.liftRootLattice (fun i => Hadic.fracMk k (UhB k C t) (E k C t i))
    (fun i => Hadic.fracMk k (UhB k C t) (F k C t i)) (fun i => fracUnit k C t (κ i))
    (fun i j => by
      rw [fracUnit, fracUnit, ← map_mul, ← map_mul, hκ])
    (fun i j => by
      rw [fracUnit_val, fracUnit_inv_val, ← map_mul, ← map_mul, hκE, smul_mul_assoc, mul_assoc,
        ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one, ← Hadic.algebraMap_smul_fracMk,
        ← map_pow, ← map_zpow]
      rfl)
    (fun i j => by
      rw [fracUnit_val, fracUnit_inv_val, ← map_mul, ← map_mul, hκF, smul_mul_assoc, mul_assoc,
        ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one, ← Hadic.algebraMap_smul_fracMk,
        ← map_pow, ← map_zpow]
      rfl)
    (fun i => by
      rw [fracUnit_val, fracUnit_inv_val, ← map_mul, ← map_mul, ← map_sub, ← map_sub, ← hEF,
        ← Hadic.algebraMap_smul_fracMk, smul_smul]
      have h0 : algebraMap k⟦X⟧ (FractionRing k⟦X⟧)
          (((u ^ C.d i : (k⟦X⟧)ˣ) : k⟦X⟧) - (((u ^ C.d i)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧)) ≠ 0 :=
        fun h => hu i ((IsFractionRing.injective k⟦X⟧ (FractionRing k⟦X⟧)) (by rw [h, map_zero]))
      have h1 : (((Units.map (algebraMap k⟦X⟧ (FractionRing k⟦X⟧)).toMonoidHom u ^ C.d i :
            (FractionRing k⟦X⟧)ˣ) : FractionRing k⟦X⟧) -
          (((Units.map (algebraMap k⟦X⟧ (FractionRing k⟦X⟧)).toMonoidHom u ^ C.d i)⁻¹ :
            (FractionRing k⟦X⟧)ˣ) : FractionRing k⟦X⟧)) =
          algebraMap k⟦X⟧ (FractionRing k⟦X⟧)
            (((u ^ C.d i : (k⟦X⟧)ˣ) : k⟦X⟧) - (((u ^ C.d i)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧)) := by
        rw [map_sub, ← map_pow, ← map_inv]
        rfl
      rw [h1, inv_mul_cancel₀ h0, one_smul])
    (fun i j hij => by
      rw [← map_mul, ← map_mul, E_mul_F_of_ne k C t hij])
    (fun i j hij => by
      rw [← map_pow, qSerre_units_map, ← map_qSerre, hSE i j hij, map_zero])
    (fun i j hij => by
      rw [← map_pow, qSerre_units_map, ← map_qSerre, hSF i j hij, map_zero])

variable {k C t}

omit [DecidableEq I] in
/-- The comparison map sends `E i` to `1 ⊗ E i`. -/
theorem fracLift_E (u : (k⟦X⟧)ˣ) (κ : I → (UhB k C t)ˣ) hκ hκE hκF hEF hu hSE hSF (i : I) :
    fracLift k C t u κ hκ hκE hκF hEF hu hSE hSF (Uq.E _ _ (RootDatum.rootLattice C) i) =
      Hadic.fracMk k (UhB k C t) (E k C t i) :=
  Uq.liftRootLattice_E ..

omit [DecidableEq I] in
/-- The comparison map sends `F i` to `1 ⊗ F i`. -/
theorem fracLift_F (u : (k⟦X⟧)ˣ) (κ : I → (UhB k C t)ˣ) hκ hκE hκF hEF hu hSE hSF (i : I) :
    fracLift k C t u κ hκ hκE hκF hEF hu hSE hSF (Uq.F _ _ (RootDatum.rootLattice C) i) =
      Hadic.fracMk k (UhB k C t) (F k C t i) :=
  Uq.liftRootLattice_F ..

omit [DecidableEq I] in
/-- The comparison map sends `K_i` to `1 ⊗ κ i`. -/
theorem fracLift_K_single (u : (k⟦X⟧)ˣ) (κ : I → (UhB k C t)ˣ) hκ hκE hκF hEF hu hSE hSF
    (i : I) :
    fracLift k C t u κ hκ hκE hκF hEF hu hSE hSF
        (Uq.K _ _ (RootDatum.rootLattice C) (Finsupp.single i 1)) =
      Hadic.fracMk k (UhB k C t) (κ i : UhB k C t) :=
  Uq.liftRootLattice_K_single ..

omit [DecidableEq I] in
/-- The comparison map sends `K_i⁻¹` to `1 ⊗ (κ i)⁻¹`. -/
theorem fracLift_K_single_neg (u : (k⟦X⟧)ˣ) (κ : I → (UhB k C t)ˣ) hκ hκE hκF hEF hu hSE hSF
    (i : I) :
    fracLift k C t u κ hκ hκE hκF hEF hu hSE hSF
        (Uq.K _ _ (RootDatum.rootLattice C) (Finsupp.single i (-1))) =
      Hadic.fracMk k (UhB k C t) (((κ i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) := by
  have h1 : (Finsupp.single i (-1) : I →₀ ℤ) = -Finsupp.single i 1 := by
    rw [← Finsupp.single_neg]
  rw [h1]
  unfold fracLift
  rw [Uq.liftRootLattice_K, ofAdd_neg, map_inv, Uq.torusHom_single, fracUnit_inv_val]

variable (k C t)

omit [DecidableEq I] in
/-- For `t` with nonzero constant coefficient, `q_i - q_i⁻¹` is not zero in `k⟦X⟧`. -/
theorem q_pow_sub_inv_ne_zero (ht : constantCoeff t ≠ 0) (i : I) :
    ((q k t ^ C.d i : (k⟦X⟧)ˣ) : k⟦X⟧) - (((q k t ^ C.d i)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧) ≠ 0 := by
  intro h
  have h1 : (q k t ^ C.d i : (k⟦X⟧)ˣ) = (q k t ^ C.d i)⁻¹ := Units.ext (sub_eq_zero.mp h)
  have h2 : q k t ^ (2 * C.d i) = 1 := by
    rw [mul_comm, pow_mul, pow_two]
    nth_rewrite 2 [h1]
    exact mul_inv_cancel _
  refine qFrac_pow_ne_one k t ht (2 * C.d i) (by have := C.d_pos i; omega) ?_
  rw [qFrac, ← map_pow, h2, map_one]

/-- The comparison map from the quantum group over the field of fractions of `k⟦X⟧`, at the
image of `q = e^{t h}`, to the extension of scalars of `U_h(𝔤)`: it sends `E i`, `F i`, `K_i`
to `1 ⊗ E i`, `1 ⊗ F i`, `1 ⊗ K i`. -/
noncomputable def ofUq (ht : constantCoeff t ≠ 0) :
    Uq (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C) →ₐ[FractionRing k⟦X⟧]
      FractionRing k⟦X⟧ ⊗[k⟦X⟧] UhB k C t :=
  fracLift k C t (q k t) (K k C t) (fun i j => Units.ext (K_commute_K k C t i j))
    (K_mul_E k C t) (K_mul_F k C t) (smul_E_mul_F_sub k C t) (q_pow_sub_inv_ne_zero k C t ht)
    (fun _ _ hij => qSerre_E k C t hij) (fun _ _ hij => qSerre_F k C t hij)

variable {k C t}

omit [DecidableEq I] in
/-- The comparison map at `q` sends `E i` to `1 ⊗ E i`. -/
theorem ofUq_E (ht : constantCoeff t ≠ 0) (i : I) :
    ofUq k C t ht (Uq.E _ _ (RootDatum.rootLattice C) i) =
      Hadic.fracMk k (UhB k C t) (E k C t i) :=
  fracLift_E ..

omit [DecidableEq I] in
/-- The comparison map at `q` sends `F i` to `1 ⊗ F i`. -/
theorem ofUq_F (ht : constantCoeff t ≠ 0) (i : I) :
    ofUq k C t ht (Uq.F _ _ (RootDatum.rootLattice C) i) =
      Hadic.fracMk k (UhB k C t) (F k C t i) :=
  fracLift_F ..

omit [DecidableEq I] in
/-- The comparison map at `q` sends `K_i` to `1 ⊗ K i`. -/
theorem ofUq_K_single (ht : constantCoeff t ≠ 0) (i : I) :
    ofUq k C t ht (Uq.K _ _ (RootDatum.rootLattice C) (Finsupp.single i 1)) =
      Hadic.fracMk k (UhB k C t) (K k C t i : UhB k C t) :=
  fracLift_K_single ..

omit [DecidableEq I] in
/-- The comparison map at `q` sends `K_i⁻¹` to `1 ⊗ K i⁻¹`. -/
theorem ofUq_K_single_neg (ht : constantCoeff t ≠ 0) (i : I) :
    ofUq k C t ht (Uq.K _ _ (RootDatum.rootLattice C) (Finsupp.single i (-1))) =
      Hadic.fracMk k (UhB k C t) (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) :=
  fracLift_K_single_neg ..

omit [DecidableEq I] in
/-- The image of `e^{-t h}` in the field of fractions is the inverse of the image of
`q = e^{t h}`. -/
theorem qFrac_neg : qFrac k (-t) = (qFrac k t)⁻¹ := by
  rw [qFrac, qFrac, q_neg_eq, map_inv]

/-- The comparison map at `q` carries the root vectors `E_γ` formed in the quantum group over
the field of fractions at the parameter `q⁻¹` with the `K_i⁻¹` in the place of the `K_i` to the
root vectors of `U_h(𝔤)` that occur in the universal R-matrix. -/
theorem ofUq_rootVectorE_inv (ht : constantCoeff t ≠ 0) (w : List I) (r : Fin w.length) :
    ofUq k C t ht (rootVectorE (qFrac k t)⁻¹ C (Uq.E _ _ (RootDatum.rootLattice C))
        (Uq.F _ _ (RootDatum.rootLattice C))
        (fun i => Uq.K _ _ (RootDatum.rootLattice C) (Finsupp.single i (-1)))
        (fun i => Uq.K _ _ (RootDatum.rootLattice C) (Finsupp.single i 1)) w r) =
      Hadic.fracMk k (UhB k C t) (rootVectorE (q k (-t)) C (E k C t) (F k C t)
        (fun i => (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t))
        (fun i => ((K k C t i : (UhB k C t)ˣ) : UhB k C t)) w r) := by
  rw [← qFrac_neg]
  exact map_rootVectorE_eq_fracMk k _ _ C (fun i n => isUnit_qFactorial_q_pow k (-t) (C.d i) n)
    (ofUq_E ht) (ofUq_F ht) (ofUq_K_single_neg ht) (ofUq_K_single ht) w r

/-- The comparison map at `q` carries the root vectors `F_γ` formed in the quantum group over
the field of fractions at the parameter `q⁻¹` with the `K_i⁻¹` in the place of the `K_i` to the
root vectors of `U_h(𝔤)` that occur in the universal R-matrix. -/
theorem ofUq_rootVectorF_inv (ht : constantCoeff t ≠ 0) (w : List I) (r : Fin w.length) :
    ofUq k C t ht (rootVectorF (qFrac k t)⁻¹ C (Uq.E _ _ (RootDatum.rootLattice C))
        (Uq.F _ _ (RootDatum.rootLattice C))
        (fun i => Uq.K _ _ (RootDatum.rootLattice C) (Finsupp.single i (-1)))
        (fun i => Uq.K _ _ (RootDatum.rootLattice C) (Finsupp.single i 1)) w r) =
      Hadic.fracMk k (UhB k C t) (rootVectorF (q k (-t)) C (E k C t) (F k C t)
        (fun i => (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t))
        (fun i => ((K k C t i : (UhB k C t)ˣ) : UhB k C t)) w r) := by
  rw [← qFrac_neg]
  exact map_rootVectorF_eq_fracMk k _ _ C (fun i n => isUnit_qFactorial_q_pow k (-t) (C.d i) n)
    (ofUq_E ht) (ofUq_F ht) (ofUq_K_single_neg ht) (ofUq_K_single ht) w r

end UhB

end QuantumGroup
