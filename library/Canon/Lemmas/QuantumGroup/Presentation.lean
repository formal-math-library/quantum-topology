/-
The presentation of the quantum group `U_q(𝔤)`: relations, universal property, extensionality.
-/
import Canon.QuantumGroup.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-!
# The presentation of `U_q(𝔤)`

This file unfolds the definition of `QuantumGroup.Uq` as a quotient of a free algebra into the
statements one works with:

* the defining relations between the generators `Uq.E`, `Uq.F`, `Uq.K`
  (`Uq.K_zero`, `Uq.K_mul_K`, `Uq.K_mul_E`, `Uq.K_mul_F`, `Uq.E_mul_F_sub`, `Uq.E_mul_F_comm`,
  `Uq.qSerre_E`, `Uq.qSerre_F`);
* the universal property `Uq.lift`, with `Uq.lift_E`, `Uq.lift_F`, `Uq.lift_K`;
* extensionality of algebra maps (`Uq.hom_ext`), an induction principle (`Uq.induction_on`) and
  the fact that the generators generate (`Uq.adjoin_generators`).
-/

namespace QuantumGroup

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ]

section qSerre

variable {k : Type*} [CommRing k] {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]

/-- Algebra maps carry quantum Serre elements to quantum Serre elements. -/
theorem map_qSerre (f : A →ₐ[k] B) (v : kˣ) (n : ℕ) (x y : A) :
    f (qSerre k v n x y) = qSerre k v n (f x) (f y) := by
  simp [qSerre, map_sum, map_smul, map_mul, map_pow]

end qSerre

namespace Uq

variable {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I} {R : LatticeDatum C Λ}

/-- The action of a commutative semiring `S` with an algebra map to the ground field `k` on
`U_q(𝔤)` is the restriction of the action of `k`. -/
instance instIsScalarTower {S : Type*} [CommSemiring S] [Algebra S k] :
    IsScalarTower S k (Uq k q R) :=
  inferInstanceAs (IsScalarTower S k (RingQuot (Uq.Rel k q R)))

section relations

/-- The quotient map from the free algebra on the generators onto `U_q(𝔤)`. -/
noncomputable def mk (k : Type*) [Field k] (q : kˣ) {C : CartanDatum I} (R : LatticeDatum C Λ) :
    FreeAlgebra k (I ⊕ I ⊕ Λ) →ₐ[k] Uq k q R :=
  RingQuot.mkAlgHom k (Uq.Rel k q R)

/-- The quotient map sends the free generator of `E_i` to `E i`. -/
@[simp]
theorem mk_ι_inl (i : I) : mk k q R (FreeAlgebra.ι k (Sum.inl i)) = E k q R i :=
  rfl

/-- The quotient map sends the free generator of `F_i` to `F i`. -/
@[simp]
theorem mk_ι_inr_inl (i : I) : mk k q R (FreeAlgebra.ι k (Sum.inr (Sum.inl i))) = F k q R i :=
  rfl

/-- The quotient map sends the free generator of `K_μ` to `K μ`. -/
@[simp]
theorem mk_ι_inr_inr (μ : Λ) : mk k q R (FreeAlgebra.ι k (Sum.inr (Sum.inr μ))) = K k q R μ :=
  rfl

/-- The quotient map onto `U_q(𝔤)` is surjective. -/
theorem mk_surjective : Function.Surjective (mk k q R) :=
  RingQuot.mkAlgHom_surjective k _

/-- Related elements of the free algebra have the same image in `U_q(𝔤)`. -/
theorem mk_rel {x y : FreeAlgebra k (I ⊕ I ⊕ Λ)} (h : Uq.Rel k q R x y) :
    mk k q R x = mk k q R y :=
  RingQuot.mkAlgHom_rel k h

/-- `K_0 = 1`. -/
@[simp]
theorem K_zero : K k q R 0 = 1 := by
  have h := mk_rel (k := k) (q := q) (R := R) (Or.inl ⟨rfl, rfl⟩)
  simpa using h

/-- `K_μ K_ν = K_(μ + ν)`. -/
theorem K_mul_K (μ ν : Λ) : K k q R μ * K k q R ν = K k q R (μ + ν) := by
  have h := mk_rel (k := k) (q := q) (R := R) (Or.inr (Or.inl ⟨μ, ν, rfl, rfl⟩))
  simpa using h

/-- `K_μ E_i = q ^ (pairing i μ) E_i K_μ`. -/
theorem K_mul_E (μ : Λ) (i : I) :
    K k q R μ * E k q R i = ((q ^ R.pairing i μ : kˣ) : k) • (E k q R i * K k q R μ) := by
  have h := mk_rel (k := k) (q := q) (R := R) (Or.inr (Or.inr (Or.inl ⟨μ, i, rfl, rfl⟩)))
  simpa using h

/-- `K_μ F_i = q ^ (-pairing i μ) F_i K_μ`. -/
theorem K_mul_F (μ : Λ) (i : I) :
    K k q R μ * F k q R i = ((q ^ (-R.pairing i μ) : kˣ) : k) • (F k q R i * K k q R μ) := by
  have h := mk_rel (k := k) (q := q) (R := R)
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨μ, i, rfl, rfl⟩))))
  simpa using h

/-- `E_i F_i - F_i E_i = (K_i - K_i⁻¹) / (q_i - q_i⁻¹)`, with `K_i = K (root i)` and
`q_i = q ^ (d i)`. -/
theorem E_mul_F_sub (i : I) :
    E k q R i * F k q R i - F k q R i * E k q R i =
      (((q ^ C.d i : kˣ) : k) - ((q ^ C.d i)⁻¹ : kˣ))⁻¹ •
        (K k q R (R.root i) - K k q R (-R.root i)) := by
  have h := mk_rel (k := k) (q := q) (R := R)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl⟩)))))
  simpa using h

/-- `E_i` and `F_j` commute for `i ≠ j`. -/
theorem E_mul_F_comm {i j : I} (hij : i ≠ j) :
    E k q R i * F k q R j = F k q R j * E k q R i := by
  have h := mk_rel (k := k) (q := q) (R := R)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, hij, rfl, rfl⟩))))))
  simp only [map_sub, map_mul, mk_ι_inl, mk_ι_inr_inl, map_zero] at h
  exact sub_eq_zero.mp h

/-- The quantum Serre relation between `E_i` and `E_j`, `i ≠ j`. -/
theorem qSerre_E {i j : I} (hij : i ≠ j) :
    qSerre k (q ^ C.d i) (C.serreExp i j) (E k q R i) (E k q R j) = 0 := by
  have h := mk_rel (k := k) (q := q) (R := R)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, hij, rfl, rfl⟩)))))))
  simpa [map_qSerre] using h

/-- The quantum Serre relation between `F_i` and `F_j`, `i ≠ j`. -/
theorem qSerre_F {i j : I} (hij : i ≠ j) :
    qSerre k (q ^ C.d i) (C.serreExp i j) (F k q R i) (F k q R j) = 0 := by
  have h := mk_rel (k := k) (q := q) (R := R)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, j, hij, rfl, rfl⟩)))))))
  simpa [map_qSerre] using h

/-- `K_μ K_(-μ) = 1`. -/
@[simp]
theorem K_mul_K_neg (μ : Λ) : K k q R μ * K k q R (-μ) = 1 := by
  rw [K_mul_K, add_neg_cancel, K_zero]

/-- `K_(-μ) K_μ = 1`. -/
@[simp]
theorem K_neg_mul_K (μ : Λ) : K k q R (-μ) * K k q R μ = 1 := by
  rw [K_mul_K, neg_add_cancel, K_zero]

/-- The generators `K_μ` are units. -/
theorem isUnit_K (μ : Λ) : IsUnit (K k q R μ) :=
  ⟨⟨K k q R μ, K k q R (-μ), K_mul_K_neg μ, K_neg_mul_K μ⟩, rfl⟩

/-- The generators `K_μ` commute with each other. -/
theorem K_comm (μ ν : Λ) : K k q R μ * K k q R ν = K k q R ν * K k q R μ := by
  rw [K_mul_K, K_mul_K, add_comm]

/-- `K_(n • μ) = K_μ ^ n`. -/
theorem K_nsmul (n : ℕ) (μ : Λ) : K k q R (n • μ) = K k q R μ ^ n := by
  induction n with
  | zero => rw [zero_nsmul, K_zero, pow_zero]
  | succ n ih => rw [succ_nsmul, ← K_mul_K, ih, pow_succ]

end relations

section lift

variable {B : Type*} [Ring B] [Algebra k B]

/-- The universal property of `U_q(𝔤)`: elements `fE i`, `fF i`, `fK μ` of a `k`-algebra `B`
that satisfy the Drinfeld–Jimbo relations determine an algebra map `U_q(𝔤) → B` sending
`E i`, `F i`, `K μ` to them. -/
noncomputable def lift (fE fF : I → B) (fK : Λ → B) (hK0 : fK 0 = 1)
    (hKK : ∀ μ ν, fK μ * fK ν = fK (μ + ν))
    (hKE : ∀ μ i, fK μ * fE i = ((q ^ R.pairing i μ : kˣ) : k) • (fE i * fK μ))
    (hKF : ∀ μ i, fK μ * fF i = ((q ^ (-R.pairing i μ) : kˣ) : k) • (fF i * fK μ))
    (hEF : ∀ i, fE i * fF i - fF i * fE i =
      (((q ^ C.d i : kˣ) : k) - ((q ^ C.d i)⁻¹ : kˣ))⁻¹ • (fK (R.root i) - fK (-R.root i)))
    (hEF' : ∀ i j, i ≠ j → fE i * fF j = fF j * fE i)
    (hSE : ∀ i j, i ≠ j → qSerre k (q ^ C.d i) (C.serreExp i j) (fE i) (fE j) = 0)
    (hSF : ∀ i j, i ≠ j → qSerre k (q ^ C.d i) (C.serreExp i j) (fF i) (fF j) = 0) :
    Uq k q R →ₐ[k] B :=
  RingQuot.liftAlgHom k
    ⟨FreeAlgebra.lift k (Sum.elim fE (Sum.elim fF fK)), by
      rintro x y (⟨rfl, rfl⟩ | ⟨μ, ν, rfl, rfl⟩ | ⟨μ, i, rfl, rfl⟩ | ⟨μ, i, rfl, rfl⟩ |
        ⟨i, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩)
      · simpa using hK0
      · simpa using hKK μ ν
      · simpa using hKE μ i
      · simpa using hKF μ i
      · simpa using hEF i
      · simpa [sub_eq_zero] using hEF' i j hij
      · simpa [map_qSerre] using hSE i j hij
      · simpa [map_qSerre] using hSF i j hij⟩

variable (fE fF : I → B) (fK : Λ → B) (hK0 : fK 0 = 1)
  (hKK : ∀ μ ν, fK μ * fK ν = fK (μ + ν))
  (hKE : ∀ μ i, fK μ * fE i = ((q ^ R.pairing i μ : kˣ) : k) • (fE i * fK μ))
  (hKF : ∀ μ i, fK μ * fF i = ((q ^ (-R.pairing i μ) : kˣ) : k) • (fF i * fK μ))
  (hEF : ∀ i, fE i * fF i - fF i * fE i =
    (((q ^ C.d i : kˣ) : k) - ((q ^ C.d i)⁻¹ : kˣ))⁻¹ • (fK (R.root i) - fK (-R.root i)))
  (hEF' : ∀ i j, i ≠ j → fE i * fF j = fF j * fE i)
  (hSE : ∀ i j, i ≠ j → qSerre k (q ^ C.d i) (C.serreExp i j) (fE i) (fE j) = 0)
  (hSF : ∀ i j, i ≠ j → qSerre k (q ^ C.d i) (C.serreExp i j) (fF i) (fF j) = 0)

/-- The lifted map sends `E i` to the prescribed element. -/
@[simp]
theorem lift_E (i : I) : lift fE fF fK hK0 hKK hKE hKF hEF hEF' hSE hSF (E k q R i) = fE i :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (by simp)

/-- The lifted map sends `F i` to the prescribed element. -/
@[simp]
theorem lift_F (i : I) : lift fE fF fK hK0 hKK hKE hKF hEF hEF' hSE hSF (F k q R i) = fF i :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (by simp)

/-- The lifted map sends `K μ` to the prescribed element. -/
@[simp]
theorem lift_K (μ : Λ) : lift fE fF fK hK0 hKK hKE hKF hEF hEF' hSE hSF (K k q R μ) = fK μ :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (by simp)

end lift

section ext

/-- Two algebra maps out of `U_q(𝔤)` that agree on the generators `E i`, `F i`, `K μ` are
equal. -/
theorem hom_ext {B : Type*} [Semiring B] [Algebra k B] {f g : Uq k q R →ₐ[k] B}
    (hE : ∀ i, f (E k q R i) = g (E k q R i)) (hF : ∀ i, f (F k q R i) = g (F k q R i))
    (hK : ∀ μ, f (K k q R μ) = g (K k q R μ)) : f = g := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  funext x
  rcases x with i | i | μ
  · exact hE i
  · exact hF i
  · exact hK μ

/-- Induction principle for `U_q(𝔤)`: a property that holds for the scalars and the generators
and is stable under sums and products holds for every element. -/
theorem induction_on {P : Uq k q R → Prop} (x : Uq k q R)
    (algebraMap : ∀ r : k, P (algebraMap k (Uq k q R) r))
    (E : ∀ i, P (E k q R i)) (F : ∀ i, P (F k q R i)) (K : ∀ μ, P (K k q R μ))
    (add : ∀ x y, P x → P y → P (x + y)) (mul : ∀ x y, P x → P y → P (x * y)) : P x := by
  obtain ⟨a, rfl⟩ := mk_surjective (k := k) (q := q) (R := R) x
  induction a using FreeAlgebra.induction with
  | grade0 r => simpa using algebraMap r
  | grade1 x =>
    rcases x with i | i | μ
    · exact E i
    · exact F i
    · exact K μ
  | mul a b ha hb => simpa using mul _ _ ha hb
  | add a b ha hb => simpa using add _ _ ha hb

/-- `U_q(𝔤)` is generated as an algebra by the `E i`, the `F i` and the `K μ`. -/
theorem adjoin_generators :
    Algebra.adjoin k (Set.range (E k q R) ∪ Set.range (F k q R) ∪ Set.range (K k q R)) = ⊤ := by
  refine eq_top_iff.mpr fun x _ => ?_
  refine induction_on x (fun r => Subalgebra.algebraMap_mem _ r)
    (fun i => Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, rfl⟩)))
    (fun i => Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩)))
    (fun μ => Algebra.subset_adjoin (Or.inr ⟨μ, rfl⟩))
    (fun x y hx hy => Subalgebra.add_mem _ hx hy) (fun x y hx hy => Subalgebra.mul_mem _ hx hy)

end ext

end Uq

end QuantumGroup
