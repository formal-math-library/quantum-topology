import Canon.Lemmas.FurtherTheory.QuantumDModule.PresentedAction
import Canon.Lemmas.Supplements.QuantumGroup.ExteriorAlgebra.Powers
import Mathlib.Algebra.DirectSum.Module

/-!
# The quantum exterior algebra as a quotient of the tensor algebra

The quantum exterior algebra of the natural module of `U_q(sl_n)` is its tensor algebra modulo the
quantum symmetric square.  `U_q(sl_n)` acts on it, and the quantum exterior powers are its parts of
the single degrees.

## Main definitions

* `QuantumGroup.exteriorPower.SymmetricSquare`: the relations.

## Main results

* `QuantumGroup.exteriorPower.exists_linearEquiv_quotient`
-/

open TensorProduct DirectSum Coalgebra Supplements.ExteriorAlgebra WithConv

noncomputable section

namespace QuantumGroup.exteriorPower

variable {K : Type} [Field K] (n : ℕ) (q : Kˣ)

/-- The elements `x_i ⊗ x_j + q x_j ⊗ x_i`, `i < j`, and `x_i ⊗ x_i`, which span the quantum
symmetric square, are zero. -/
inductive SymmetricSquare :
    TensorAlgebra K (Subsets n 1 →₀ K) → TensorAlgebra K (Subsets n 1 →₀ K) → Prop
  | mixed {i j : Fin n} (h : i < j) : SymmetricSquare
      (TensorAlgebra.ι K (letter i) * TensorAlgebra.ι K (letter j) +
        (q : K) • (TensorAlgebra.ι K (letter j) * TensorAlgebra.ι K (letter i))) 0
  | square (i : Fin n) :
      SymmetricSquare (TensorAlgebra.ι K (letter i) * TensorAlgebra.ι K (letter i)) 0

variable {n}

/-- Linear maps on the vectors of degree one that agree on the letters are equal. -/
theorem hom_ext_letter {M : Type*} [AddCommMonoid M] [Module K M]
    {f g : (Subsets n 1 →₀ K) →ₗ[K] M} (h : ∀ i, f (letter i) = g (letter i)) : f = g := by
  refine Finsupp.lhom_ext' fun S => LinearMap.ext_ring ?_
  obtain ⟨i, hi⟩ := Finset.card_eq_one.1 S.2
  obtain rfl : S = ⟨{i}, Finset.card_singleton i⟩ := Subtype.ext hi
  exact h i

/-- Elements of an algebra that satisfy the relations. -/
theorem exists_powers {A : Type*} [Ring A] [Algebra K A] (f : (Subsets n 1 →₀ K) →ₗ[K] A)
    (h : ∀ ⦃s t⦄, SymmetricSquare n q s t → TensorAlgebra.lift K f s = TensorAlgebra.lift K f t) :
    ∃! φ : (k : ℕ) → (Subsets n k →₀ K) →ₗ[K] A,
      φ 0 (Finsupp.single ⟨∅, Finset.card_empty⟩ 1) = 1 ∧ φ 1 = f ∧
        ∀ k l x y, φ (k + l) (wedge q k l (x ⊗ₜ y)) = φ k x * φ l y := by
  have h₁ : ∀ i j : Fin n, i < j →
      f (letter i) * f (letter j) = -(q : K) • (f (letter j) * f (letter i)) := fun i j hij => by
    have := h (.mixed hij)
    simp only [map_add, map_smul, map_mul, TensorAlgebra.lift_ι_apply, map_zero] at this
    rw [neg_smul, eq_neg_iff_add_eq_zero, this]
  have h₂ : ∀ i : Fin n, f (letter i) * f (letter i) = 0 := fun i => by
    simpa using h (.square i)
  refine (existsUnique_congr fun φ => ?_).1 (existsUnique_powersLift q h₁ h₂)
  exact and_congr_right' (and_congr_left' ⟨fun h => hom_ext_letter h, fun h i => by rw [h]⟩)

/-- Multiplication by a vector of degree `k` from the left. -/
def leftWedge (k : ℕ) : (Subsets n k →₀ K) →ₗ[K] Module.End K (Finset (Fin n) →₀ K) :=
  TensorProduct.curry (ExteriorWebs.mul q) ∘ₗ toWedge k

theorem leftWedge_wedge (k l : ℕ) (x : Subsets n k →₀ K) (y : Subsets n l →₀ K) :
    leftWedge q (k + l) (wedge q k l (x ⊗ₜ y)) = leftWedge q k x * leftWedge q l y := by
  refine LinearMap.ext fun w => ?_
  change ExteriorWebs.mul q (toWedge (k + l) (wedge q k l (x ⊗ₜ y)) ⊗ₜ w) = _
  rw [toWedge_wedge]
  exact LinearMap.congr_fun (ExteriorWebs.mul_comp_rTensor q) ((toWedge k x ⊗ₜ toWedge l y) ⊗ₜ w)

theorem lift_leftWedge ⦃s t : TensorAlgebra K (Subsets n 1 →₀ K)⦄ (h : SymmetricSquare n q s t) :
    TensorAlgebra.lift K (leftWedge q 1) s = TensorAlgebra.lift K (leftWedge q 1) t := by
  cases h with
  | mixed h =>
    simp only [map_add, map_smul, map_mul, TensorAlgebra.lift_ι_apply, map_zero]
    rw [← leftWedge_wedge, ← leftWedge_wedge, (wedge_letters q _ _).1 h, map_smul, ← add_smul,
      neg_add_cancel, zero_smul]
  | square i =>
    rw [map_mul, TensorAlgebra.lift_ι_apply, ← leftWedge_wedge, (wedge_letters q i i).2, map_zero,
      map_zero]

/-- The quantum exterior algebra acts on the vectors of all degrees. -/
def leftMul : RingQuot (SymmetricSquare n q) →ₐ[K] Module.End K (Finset (Fin n) →₀ K) :=
  RingQuot.liftAlgHom K ⟨TensorAlgebra.lift K (leftWedge q 1), lift_leftWedge q⟩

/-- The class of a vector of degree one. -/
def ofLetters : (Subsets n 1 →₀ K) →ₗ[K] RingQuot (SymmetricSquare n q) :=
  (RingQuot.mkAlgHom K (SymmetricSquare n q)).toLinearMap ∘ₗ TensorAlgebra.ι K

theorem lift_ofLetters :
    TensorAlgebra.lift K (ofLetters (n := n) q) = RingQuot.mkAlgHom K (SymmetricSquare n q) :=
  TensorAlgebra.hom_ext (LinearMap.ext fun x => by simp [ofLetters])

/-- The quantum exterior powers are mapped to the quantum exterior algebra. -/
theorem existsUnique_powers :
    ∃! φ : (k : ℕ) → (Subsets n k →₀ K) →ₗ[K] RingQuot (SymmetricSquare n q),
      φ 0 (Finsupp.single ⟨∅, Finset.card_empty⟩ 1) = 1 ∧ φ 1 = ofLetters q ∧
        ∀ k l x y, φ (k + l) (wedge q k l (x ⊗ₜ y)) = φ k x * φ l y :=
  exists_powers q _ fun s t h => by
    rw [lift_ofLetters]
    exact RingQuot.mkAlgHom_rel K h

variable {q} {φ : (k : ℕ) → (Subsets n k →₀ K) →ₗ[K] RingQuot (SymmetricSquare n q)}
  (h₀ : φ 0 (Finsupp.single ⟨∅, Finset.card_empty⟩ 1) = 1) (h₁ : φ 1 = ofLetters q)
  (h : ∀ k l x y, φ (k + l) (wedge q k l (x ⊗ₜ y)) = φ k x * φ l y)
include h₀ h₁ h

/-- A homomorphism from the quantum exterior algebra is determined by its values on the letters. -/
theorem algHom_apply {B : Type*} [Semiring B] [Algebra K B]
    (Θ : RingQuot (SymmetricSquare n q) →ₐ[K] B) {ψ : (k : ℕ) → (Subsets n k →₀ K) →ₗ[K] B}
    (ψ₀ : ψ 0 (Finsupp.single ⟨∅, Finset.card_empty⟩ 1) = 1) (ψ₁ : ∀ x, Θ (ofLetters q x) = ψ 1 x)
    (hψ : ∀ k l x y, ψ (k + l) (wedge q k l (x ⊗ₜ y)) = ψ k x * ψ l y) (k : ℕ)
    (x : Subsets n k →₀ K) : Θ (φ k x) = ψ k x := by
  revert x
  refine LinearMap.congr_fun (f := Θ.toLinearMap ∘ₗ φ k)
    (Finsupp.lhom_ext' fun S => LinearMap.ext_ring ?_)
  obtain ⟨S, hS⟩ := S
  change Θ (φ k (Finsupp.single ⟨S, hS⟩ 1)) = ψ k (Finsupp.single ⟨S, hS⟩ 1)
  induction S using Finset.induction_on_max generalizing k with
  | empty =>
    obtain rfl : 0 = k := hS
    rw [h₀, map_one, ψ₀]
  | insert a S ha ih =>
    obtain rfl : k = 1 + S.card := by
      rw [← hS, Finset.card_insert_of_notMem fun hS => (ha a hS).false, add_comm]
    rw [← wedge_letter_single q ha rfl hS, h, map_mul, ih _ rfl, hψ, h₁, ψ₁]

/-- A vector of degree `k` acts by multiplication from the left. -/
theorem leftMul_apply (k : ℕ) (x : Subsets n k →₀ K) :
    leftMul (n := n) q (φ k x) = leftWedge q k x := by
  refine algHom_apply h₀ h₁ h (leftMul q) ?_ (fun x => ?_) (leftWedge_wedge q) k x
  · refine ExteriorWebs.hom_ext fun S => ?_
    change ExteriorWebs.mul q (toWedge 0 (Finsupp.single ⟨∅, _⟩ 1) ⊗ₜ ExteriorWebs.bas S) = _
    rw [toWedge_single]
    change ExteriorWebs.mul q (ExteriorWebs.bas ∅ ⊗ₜ ExteriorWebs.bas S) = ExteriorWebs.bas S
    simp [ExteriorWebs.mulBas]
  · exact (RingQuot.liftAlgHom_mkAlgHom_apply ..).trans (TensorAlgebra.lift_ι_apply ..)

omit h₀ h₁ h in
/-- The coordinates of a sum of vectors of several degrees. -/
theorem toModule_toWedge_apply (z : ⨁ k, (Subsets n k →₀ K)) (k : ℕ) (S : Subsets n k) :
    DirectSum.toModule K ℕ (Finset (Fin n) →₀ K) toWedge z S.1 = z k S := by
  induction z using DirectSum.induction_on with
  | zero => simp
  | add z z' hz hz' => rw [map_add, Finsupp.add_apply, hz, hz', DirectSum.add_apply,
      Finsupp.add_apply]
  | of l x =>
    rw [← DirectSum.lof_eq_of K, DirectSum.toModule_lof]
    by_cases hl : l = k
    · subst hl
      rw [toWedge_apply, DirectSum.lof_apply]
    · rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hl)]
      exact Finsupp.mapDomain_of_notMem_range x S.1 fun ⟨T, hT⟩ => hl (T.2.symm.trans (hT ▸ S.2))

/-- The quantum exterior algebra is the direct sum of the quantum exterior powers. -/
theorem toModule_bijective :
    Function.Bijective (DirectSum.toModule K ℕ (RingQuot (SymmetricSquare n q)) φ) := by
  set e := DirectSum.toModule K ℕ (RingQuot (SymmetricSquare n q)) φ with he
  have he' (k x) : e (DirectSum.lof K ℕ (fun k => Subsets n k →₀ K) k x) = φ k x :=
    DirectSum.toModule_lof ..
  constructor
  · have key (z) : leftMul q (e z) (ExteriorWebs.bas ∅) =
        DirectSum.toModule K ℕ (Finset (Fin n) →₀ K) toWedge z := by
      induction z using DirectSum.induction_on with
      | zero => simp
      | add z z' hz hz' => rw [map_add, map_add, LinearMap.add_apply, hz, hz', map_add]
      | of k x =>
        rw [← DirectSum.lof_eq_of K, he', DirectSum.toModule_lof, leftMul_apply h₀ h₁ h]
        refine LinearMap.congr_fun (f := (TensorProduct.curry (ExteriorWebs.mul q)).flip
          (ExteriorWebs.bas ∅)) (g := LinearMap.id) (ExteriorWebs.hom_ext fun S => ?_) (toWedge k x)
        change ExteriorWebs.mul q (ExteriorWebs.bas S ⊗ₜ ExteriorWebs.bas ∅) = ExteriorWebs.bas S
        simp [ExteriorWebs.mulBas]
    intro z z' hz
    refine DFinsupp.ext fun k => Finsupp.ext fun S => ?_
    rw [← toModule_toWedge_apply z k S, ← toModule_toWedge_apply z' k S, ← key, ← key, hz]
  · have hmul (z z') : ∃ w, e w = e z * e z' := by
      induction z using DirectSum.induction_on with
      | zero => exact ⟨0, by simp⟩
      | add z₁ z₂ h₁ h₂ =>
        obtain ⟨⟨w₁, e₁⟩, ⟨w₂, e₂⟩⟩ := h₁, h₂
        exact ⟨w₁ + w₂, by rw [map_add, e₁, e₂, map_add, add_mul]⟩
      | of k x =>
        induction z' using DirectSum.induction_on with
        | zero => exact ⟨0, by simp⟩
        | add z₁ z₂ h₁ h₂ =>
          obtain ⟨⟨w₁, e₁⟩, ⟨w₂, e₂⟩⟩ := h₁, h₂
          exact ⟨w₁ + w₂, by rw [map_add, e₁, e₂, map_add, mul_add]⟩
        | of l y =>
          refine ⟨DirectSum.lof K ℕ (fun k => Subsets n k →₀ K) (k + l) (wedge q k l (x ⊗ₜ y)), ?_⟩
          rw [← DirectSum.lof_eq_of K, ← DirectSum.lof_eq_of K, he', he', he', h]
    intro t
    obtain ⟨t, rfl⟩ := RingQuot.mkAlgHom_surjective K (SymmetricSquare n q) t
    induction t using TensorAlgebra.induction with
    | algebraMap r =>
      refine ⟨r • DirectSum.lof K ℕ (fun k => Subsets n k →₀ K) 0
        (Finsupp.single ⟨∅, Finset.card_empty⟩ 1), ?_⟩
      rw [map_smul, he', h₀, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    | ι x => exact ⟨DirectSum.lof K ℕ (fun k => Subsets n k →₀ K) 1 x, by rw [he', h₁]; rfl⟩
    | mul a b ha hb =>
      obtain ⟨⟨z, hz⟩, ⟨z', hz'⟩⟩ := ha, hb
      rw [map_mul, ← hz, ← hz']
      exact hmul z z'
    | add a b ha hb =>
      obtain ⟨⟨z, hz⟩, ⟨z', hz'⟩⟩ := ha, hb
      exact ⟨z + z', by rw [map_add, map_add, hz, hz']⟩

variable [hq : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]

variable (φ) in
omit h₀ h₁ h in
/-- The orbit of a vector of degree `k` in the quantum exterior algebra. -/
def orbit (k : ℕ) : (Subsets n k →₀ K) →ₗ[K] WithConv
    (Uq K q (RootDatum.rootLattice (glCartan n)) →ₗ[K] RingQuot (SymmetricSquare n q)) where
  toFun x := toConv (φ k ∘ₗ (rep n k q hq.out).toLinearMap.flip x)
  map_add' x y := by ext; simp
  map_smul' c x := by ext; simp

omit h₀ h₁ in
theorem orbit_wedge (k l : ℕ) (x : Subsets n k →₀ K) (y : Subsets n l →₀ K) :
    orbit φ (k + l) (wedge q k l (x ⊗ₜ y)) = orbit φ k x * orbit φ l y := by
  refine WithConv.ext (LinearMap.ext fun u => ?_)
  rw [(ℛ K u).convMul_apply]
  change φ (k + l) (rep n (k + l) q hq.out u (wedge q k l (x ⊗ₜ y))) = ∑ i ∈ _, φ k _ * φ l _
  rw [← (isRepHom_wedge k l q).apply, Hopf.tensorRep_eq_sum, LinearMap.sum_apply, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => h k l _ _

omit h₀ h₁ h in
variable (n q) in
/-- The wedge of no letters is invariant. -/
theorem isRepHom_empty :
    Hopf.IsRepHom (Hopf.trivialRep K (Uq K q (RootDatum.rootLattice (glCartan n))))
      (rep n 0 q hq.out)
      (LinearMap.toSpanSingleton K _ (Finsupp.single ⟨∅, Finset.card_empty⟩ (1 : K))) := by
  refine isRepHom_of_generators q (fun i c => ?_) (fun i c => ?_) (fun i c => ?_) <;>
    refine toWedge_injective 0 ?_
  · rw [toWedge_rep_E]
    simp [Uq.counit_apply, ExteriorWebs.move, ExteriorWebs.moveBas]
  · rw [toWedge_rep_F]
    simp [Uq.counit_apply, ExteriorWebs.move, ExteriorWebs.moveBas]
  · rw [toWedge_rep_K]
    simp [Uq.counit_apply, ExteriorWebs.torus, ExteriorWebs.torusWeight, ExteriorWebs.bas]

omit h₁ h in
theorem orbit_empty : orbit φ 0 (Finsupp.single ⟨∅, Finset.card_empty⟩ 1) = 1 := by
  refine WithConv.ext (LinearMap.ext fun u => ?_)
  change φ 0 (rep n 0 q hq.out u (Finsupp.single ⟨∅, Finset.card_empty⟩ 1)) = _
  have e := (isRepHom_empty n q).apply u 1
  rw [LinearMap.toSpanSingleton_apply, LinearMap.toSpanSingleton_apply, one_smul] at e
  rw [← e, map_smul, h₀]
  simp [Algebra.algebraMap_eq_smul_one]

omit h₀ h in
theorem orbitHom_ι_eq (x : Subsets n 1 →₀ K) :
    FurtherTheory.orbitHom (rep n 1 q hq.out) (SymmetricSquare n q) (TensorAlgebra.ι K x) =
      orbit φ 1 x := by
  refine WithConv.ext (LinearMap.ext fun u => ?_)
  rw [FurtherTheory.orbitHom_ι]
  exact (LinearMap.congr_fun h₁ _).symm

omit h₀ in
/-- The action of `U_q(sl_n)` on the tensor algebra respects the relations. -/
theorem orbitHom_eq ⦃s t : TensorAlgebra K (Subsets n 1 →₀ K)⦄ (hst : SymmetricSquare n q s t) :
    FurtherTheory.orbitHom (rep n 1 q hq.out) (SymmetricSquare n q) s =
      FurtherTheory.orbitHom (rep n 1 q hq.out) (SymmetricSquare n q) t := by
  cases hst with
  | mixed hij =>
    simp only [map_add, map_smul, map_mul, orbitHom_ι_eq h₁, map_zero]
    rw [← orbit_wedge h, ← orbit_wedge h, (wedge_letters q _ _).1 hij, map_smul, ← add_smul,
      neg_add_cancel, zero_smul]
  | square i =>
    rw [map_mul, orbitHom_ι_eq h₁, ← orbit_wedge h, (wedge_letters q i i).2, map_zero, map_zero]

omit h₀ h₁ h in
variable (n q) in
/-- **The quantum exterior powers** are the parts of the single degrees of the tensor algebra of the
natural module modulo the quantum symmetric square, with the wedge as the product and with the
action of `U_q(sl_n)` that makes this quotient a module algebra. -/
theorem exists_linearEquiv_quotient :
    ∃ (A : Bialgebra.ModuleAlgebra K (Uq K q (RootDatum.rootLattice (glCartan n)))
        (RingQuot (SymmetricSquare n q)))
      (e : (⨁ k, (exteriorPower n q k).V) ≃ₗ[K] RingQuot (SymmetricSquare n q)),
      (∀ x, e (DirectSum.lof K ℕ _ 1 x) =
        RingQuot.mkAlgHom K (SymmetricSquare n q) (TensorAlgebra.ι K x)) ∧
      (∀ k l x y, e (DirectSum.lof K ℕ _ (k + l) (wedge q k l (x ⊗ₜ y))) =
        e (DirectSum.lof K ℕ _ k x) * e (DirectSum.lof K ℕ _ l y)) ∧
      ∀ u k x, e (DirectSum.lof K ℕ _ k ((exteriorPower n q k).ρ u x)) =
        A.act u (e (DirectSum.lof K ℕ _ k x)) := by
  obtain ⟨φ, ⟨h₀, h₁, h⟩, -⟩ := existsUnique_powers (n := n) q
  have he (k x) : DirectSum.toModule K ℕ (RingQuot (SymmetricSquare n q)) φ
      (DirectSum.lof K ℕ (fun k => Subsets n k →₀ K) k x) = φ k x := DirectSum.toModule_lof ..
  refine ⟨FurtherTheory.presentedAction (rep n 1 q hq.out) (orbitHom_eq h₁ h),
    LinearEquiv.ofBijective _ (toModule_bijective h₀ h₁ h), fun x => ?_, fun k l x y => ?_,
    fun u k x => ?_⟩
  · exact (he 1 x).trans (LinearMap.congr_fun h₁ x)
  · exact (he _ _).trans ((h k l x y).trans (congrArg₂ _ (he k x) (he l y)).symm)
  · let Θ := RingQuot.liftAlgHom K ⟨FurtherTheory.orbitHom (rep n 1 q hq.out) (SymmetricSquare n q),
      orbitHom_eq h₁ h⟩
    have hΘ : Θ (φ k x) = orbit φ k x := algHom_apply h₀ h₁ h Θ (orbit_empty h₀)
      (fun x => (RingQuot.liftAlgHom_mkAlgHom_apply ..).trans (orbitHom_ι_eq h₁ x)) (orbit_wedge h)
      k x
    exact (he _ _).trans (congrArg (fun a => a.ofConv u) ((congrArg Θ (he k x)).trans hΘ)).symm

end QuantumGroup.exteriorPower
