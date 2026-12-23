import Canon.Other.Proofs.LinkHomology.KhovanovRozansky.KoszulFactorization
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Data.Finsupp.Interval

/-!
# Finite-dimensional cohomology of Koszul factorizations

Multiplication by each entry of the two columns is null-homotopic, so modulo the external
variables the cohomology is a module over the quotient by the entries. It is finite-dimensional as
soon as that quotient is, and then so is that of a finite sum of shifts.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

open MvPolynomial

section Homology

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

/-- The homology of an endomorphism is finite-dimensional. -/
abbrev FiniteHomology (d : V →ₗ[ℚ] V) : Prop :=
  Module.Finite ℚ (LinearMap.ker d ⧸ (LinearMap.range d).comap (LinearMap.ker d).subtype)

lemma finiteHomology_of_equiv (φ : V ≃ₗ[ℚ] W) {d : V →ₗ[ℚ] V} {d' : W →ₗ[ℚ] W}
    (h : ∀ v, φ (d v) = d' (φ v)) (hd' : FiniteHomology d') : FiniteHomology d := by
  let f : LinearMap.ker d →ₗ[ℚ] LinearMap.ker d' :=
    (φ.toLinearMap.comp (LinearMap.ker d).subtype).codRestrict _ fun v => by
      rw [LinearMap.mem_ker]
      exact (h v.1).symm.trans (by rw [LinearMap.mem_ker.1 v.2, map_zero])
  have hle : (LinearMap.range d).comap (LinearMap.ker d).subtype ≤
      ((LinearMap.range d').comap (LinearMap.ker d').subtype).comap f := by
    rintro v ⟨u, hu⟩
    exact ⟨φ u, (h u).symm.trans (congrArg φ hu)⟩
  refine Module.Finite.of_injective (Submodule.mapQ _ _ f hle) ?_
  rw [← LinearMap.ker_eq_bot, Submodule.ker_mapQ, eq_bot_iff]
  rintro _ ⟨v, ⟨u, hu⟩, rfl⟩
  rw [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  obtain ⟨u, rfl⟩ := φ.surjective u
  exact ⟨u, φ.injective ((h u).trans hu)⟩

lemma finiteHomology_pi {ι : Type*} [Finite ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)]
    [∀ i, Module ℚ (V i)] (d : ∀ i, V i →ₗ[ℚ] V i) (hd : ∀ i, FiniteHomology (d i)) :
    FiniteHomology (LinearMap.pi fun i => d i ∘ₗ LinearMap.proj i) := by
  let D := LinearMap.pi fun i => d i ∘ₗ (LinearMap.proj i : (∀ i, V i) →ₗ[ℚ] V i)
  let f : LinearMap.ker D →ₗ[ℚ]
      ∀ i, LinearMap.ker (d i) ⧸ (LinearMap.range (d i)).comap (LinearMap.ker (d i)).subtype :=
    LinearMap.pi fun i => (Submodule.mkQ _).comp
      (((LinearMap.proj i).comp (LinearMap.ker D).subtype).codRestrict _ fun v =>
        congrFun (LinearMap.mem_ker.1 v.2) i)
  have hker : LinearMap.ker f = (LinearMap.range D).comap (LinearMap.ker D).subtype := by
    ext v
    simp only [LinearMap.mem_ker, f, funext_iff, LinearMap.pi_apply, LinearMap.comp_apply,
      Submodule.mkQ_apply, Pi.zero_apply, Submodule.Quotient.mk_eq_zero]
    constructor
    · intro h
      choose u hu using h
      exact ⟨u, funext fun i => hu i⟩
    · rintro ⟨u, hu⟩ i
      exact ⟨u i, congrFun hu i⟩
  have := hd
  exact Module.Finite.of_injective (Submodule.liftQ _ f hker.ge)
    (LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ hker.le))

lemma finiteHomology_of_nullHomotopic {A M : Type*} [CommRing A] [Algebra ℚ A] [IsNoetherianRing A]
    [AddCommGroup M] [Module A M] [Module ℚ M] [IsScalarTower ℚ A M] [Module.Finite A M]
    (D : M →ₗ[A] M) (s : Set A) [Module.Finite ℚ (A ⧸ Ideal.span s)]
    (h : ∀ x ∈ s, ∃ k : M →ₗ[A] M, ∀ v, D (k v) + k (D v) = x • v) :
    FiniteHomology (D.restrictScalars ℚ) := by
  let P := (LinearMap.range D).comap (LinearMap.ker D).subtype
  let Q := LinearMap.ker D ⧸ P
  have htor : Module.IsTorsionBySet A Q (Ideal.span s : Set A) := by
    refine (Module.isTorsionBySet_iff_is_torsion_by_span s).1 ?_
    intro q x
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective P q
    obtain ⟨k, hk⟩ := h x.1 x.2
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    refine ⟨k v.1, ?_⟩
    have := hk v.1
    rw [LinearMap.mem_ker.1 v.2, map_zero, add_zero] at this
    exact this
  let : Module (A ⧸ Ideal.span s) Q := htor.module
  have : IsScalarTower A (A ⧸ Ideal.span s) Q :=
    htor.isScalarTower
  have : IsScalarTower ℚ (A ⧸ Ideal.span s) Q := htor.isScalarTower
  have : Module.Finite (A ⧸ Ideal.span s) Q :=
    Module.Finite.of_restrictScalars_finite A _ _
  have : Module.Finite ℚ Q := Module.Finite.trans (A ⧸ Ideal.span s) Q
  let g : Q →ₗ[ℚ] LinearMap.ker (D.restrictScalars ℚ) ⧸
      (LinearMap.range (D.restrictScalars ℚ)).comap (LinearMap.ker (D.restrictScalars ℚ)).subtype :=
    { toFun := Quotient.map' (fun v => ⟨v.1, v.2⟩) fun v v' hv => by
        rw [Submodule.quotientRel_def] at hv ⊢
        exact hv
      map_add' := by rintro ⟨v⟩ ⟨v'⟩; rfl
      map_smul' := by rintro c ⟨v⟩; rfl }
  refine Module.Finite.of_surjective g ?_
  rintro ⟨v⟩
  exact ⟨Submodule.Quotient.mk ⟨v.1, v.2⟩, rfl⟩

end Homology

lemma map_koszulDifferential {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {m : ℕ}
    (a b : Fin m → R) (f : Finset (Fin m) → R) (T : Finset (Fin m)) :
    φ (koszulDifferential a b f T) = koszulDifferential (φ ∘ a) (φ ∘ b) (φ ∘ f) T := by
  simp [koszulDifferential, koszulSign, map_sum]

/-- The differential and the term with entries `1` and `0` at one row anticommute to
multiplication by the entry of the second column there. -/
lemma koszulDifferential_koszulTerm_single {R : Type*} [CommRing R] {m : ℕ} (a b : Fin m → R)
    (i : Fin m) (v : Finset (Fin m) → R) :
    koszulDifferential a b (koszulTerm (Pi.single i 1) 0 i v) +
      koszulTerm (Pi.single i 1) 0 i (koszulDifferential a b v) = b i • v := by
  classical
  have hsum : koszulDifferential (a + Pi.single i 1) b =
      koszulDifferential a b + koszulTerm (Pi.single i 1) 0 i := by
    refine LinearMap.ext fun f => funext fun S => ?_
    simp only [koszulDifferential_eq_sum, LinearMap.add_apply, LinearMap.sum_apply, Pi.add_apply,
      Finset.sum_apply]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase
      Finset.univ (fun j => koszulTerm a b j f S) (Finset.mem_univ i)]
    rw [Finset.sum_congr rfl fun j hj => show koszulTerm (a + Pi.single i 1) b j f S =
      koszulTerm a b j f S by
        simp [koszulTerm, Pi.add_apply, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj)]]
    simp only [koszulTerm, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.single_eq_same,
      Pi.zero_apply]
    split <;> ring
  have h₁ := koszulDifferential_sq (a + Pi.single i 1) b v
  have h₂ := koszulDifferential_sq a b v
  have h₃ := koszulTerm_comp_self (Pi.single i 1) 0 i v
  rw [hsum] at h₁
  simp only [LinearMap.add_apply, map_add, h₂, h₃, Pi.zero_apply, mul_zero, zero_smul,
    add_zero, Pi.add_apply, add_mul, Finset.sum_add_distrib, add_smul] at h₁
  rw [show ∑ j, (Pi.single i 1 : Fin m → R) j * b j = b i by simp [Pi.single_apply]] at h₁
  rw [add_comm]
  exact add_left_cancel ((add_assoc _ _ _).symm.trans h₁)

/-- Multiplication by an entry of the second column is null-homotopic. -/
lemma exists_homotopy_second {R : Type*} [CommRing R] {m : ℕ} (a b : Fin m → R) (i : Fin m) :
    ∃ k : (Finset (Fin m) → R) →ₗ[R] (Finset (Fin m) → R),
      ∀ v, koszulDifferential a b (k v) + k (koszulDifferential a b v) = b i • v :=
  ⟨_, koszulDifferential_koszulTerm_single a b i⟩

/-- Multiplication by an entry of the first column is null-homotopic. -/
lemma exists_homotopy_first {R : Type*} [CommRing R] {m : ℕ} (a b : Fin m → R) (i : Fin m) :
    ∃ k : (Finset (Fin m) → R) →ₗ[R] (Finset (Fin m) → R),
      ∀ v, koszulDifferential a b (k v) + k (koszulDifferential a b v) = a i • v := by
  classical
  refine ⟨koszulTerm 0 (Pi.single i 1) i, fun v => ?_⟩
  have hsum : koszulDifferential a (b + Pi.single i 1) =
      koszulDifferential a b + koszulTerm 0 (Pi.single i 1) i := by
    refine LinearMap.ext fun f => funext fun S => ?_
    simp only [koszulDifferential_eq_sum, LinearMap.add_apply, LinearMap.sum_apply, Pi.add_apply,
      Finset.sum_apply]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase
      Finset.univ (fun j => koszulTerm a b j f S) (Finset.mem_univ i)]
    rw [Finset.sum_congr rfl fun j hj => show koszulTerm a (b + Pi.single i 1) j f S =
      koszulTerm a b j f S by
        simp [koszulTerm, Pi.add_apply, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj)]]
    simp only [koszulTerm, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.single_eq_same,
      Pi.zero_apply]
    split <;> ring
  have h₁ := koszulDifferential_sq a (b + Pi.single i 1) v
  have h₂ := koszulDifferential_sq a b v
  have h₃ := koszulTerm_comp_self 0 (Pi.single i 1) i v
  rw [hsum] at h₁
  simp only [LinearMap.add_apply, map_add, h₂, h₃, Pi.zero_apply, zero_mul, zero_smul,
    add_zero, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_smul] at h₁
  rw [show ∑ j, a j * (Pi.single i 1 : Fin m → R) j = a i by simp [Pi.single_apply]] at h₁
  rw [add_comm]
  exact add_left_cancel ((add_assoc _ _ _).symm.trans h₁)

lemma constantCoeff_koszul_entry {ι σ : Type} {m : ℕ}
    (a b : Fin m → MvPolynomial ι (MvPolynomial σ ℚ)) (S T : Finset (Fin m)) (e c : ι →₀ ℕ) :
    constantCoeff ((Pi.basis fun _ : Finset (Fin m) => basisMonomials ι (MvPolynomial σ ℚ)).repr
      (koszulDifferential a b
        ((Pi.basis fun _ : Finset (Fin m) => basisMonomials ι (MvPolynomial σ ℚ)) ⟨S, e⟩)) ⟨T, c⟩) =
      (Pi.basis fun _ : Finset (Fin m) => basisMonomials ι ℚ).repr
        (koszulDifferential (MvPolynomial.map constantCoeff ∘ a)
          (MvPolynomial.map constantCoeff ∘ b)
          ((Pi.basis fun _ : Finset (Fin m) => basisMonomials ι ℚ) ⟨S, e⟩)) ⟨T, c⟩ := by
  classical
  rw [Pi.basis_repr, Pi.basis_repr, Pi.basis_apply, Pi.basis_apply, coe_basisMonomials,
    coe_basisMonomials]
  change constantCoeff ((koszulDifferential a b (Pi.single S (monomial e 1)) T).coeff c) =
    (koszulDifferential _ _ (Pi.single S (monomial e (1 : ℚ))) T).coeff c
  rw [← coeff_map, map_koszulDifferential]
  refine congrArg (fun g : Finset (Fin m) → MvPolynomial ι ℚ => coeff c (koszulDifferential
    (MvPolynomial.map constantCoeff ∘ a) (MvPolynomial.map constantCoeff ∘ b) g T))
    (funext fun U => ?_)
  simp only [Function.comp_apply, Pi.single_apply]
  split <;> simp

/-- A quotient of a polynomial ring in which a power of each variable vanishes is
finite-dimensional. -/
lemma finite_quotient_of_pow_mem {ι : Type*} [Finite ι] (J : Ideal (MvPolynomial ι ℚ)) (k : ℕ)
    (h : ∀ i, X i ^ k ∈ J) : Module.Finite ℚ (MvPolynomial ι ℚ ⧸ J) := by
  classical
  let f := Finsupp.equivFunOnFinite.symm (fun _ : ι => k)
  refine ⟨⟨((Set.finite_Iic f).image
    fun e => Ideal.Quotient.mk J (monomial e (1 : ℚ))).toFinset, ?_⟩⟩
  rw [Set.Finite.coe_toFinset, eq_top_iff]
  rintro q -
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial e c =>
    rw [show monomial e c = c • monomial e (1 : ℚ) by rw [smul_monomial]; simp]
    rw [show Ideal.Quotient.mk J (c • monomial e (1 : ℚ)) = c • Ideal.Quotient.mk J (monomial e 1)
      from rfl]
    refine Submodule.smul_mem _ c ?_
    by_cases he : e ≤ f
    · exact Submodule.subset_span ⟨e, he, rfl⟩
    · rw [Finsupp.le_def, not_forall] at he
      obtain ⟨i, hi⟩ := he
      replace hi : k ≤ e i := (not_le.1 hi).le
      have hmem : monomial e (1 : ℚ) ∈ J := by
        have hle : Finsupp.single i k ≤ e := Finsupp.single_le_iff.2 hi
        rw [← tsub_add_cancel_of_le hle, ← mul_one (1 : ℚ), ← monomial_mul,
          ← X_pow_eq_monomial]
        exact J.mul_mem_left _ (h i)
      rw [Ideal.Quotient.eq_zero_iff_mem.2 hmem]
      exact zero_mem _

namespace MatrixFactorization

variable {ι σ : Type} {m n : ℕ} {w : MvPolynomial σ ℚ}

lemma hasFiniteCohomology_pi {α : Type} [Fintype α] (M : α → MatrixFactorization n w)
    (h : ∀ i, (M i).HasFiniteCohomology) : (pi M).HasFiniteCohomology := by
  classical
  let B := Pi.basis fun i => Finsupp.basisSingleOne (R := ℚ) (ι := (M i).Index)
  let D := LinearMap.pi fun i => (M i).reducedDifferential ∘ₗ
    (LinearMap.proj i : (∀ i, (M i).Index →₀ ℚ) →ₗ[ℚ] _)
  have key : ∀ x y : Σ i, (M i).Index,
      constantCoeff ((pi M).basis.repr ((pi M).differential ((pi M).basis x)) y) =
        B.repr (D (B x)) y := by
    intro x y
    obtain ⟨i, a⟩ := x
    obtain ⟨j, c⟩ := y
    show constantCoeff ((M j).basis.repr ((M j).differential
      ((Pi.basis fun i => (M i).basis) ⟨i, a⟩ j)) c) =
        (M j).reducedDifferential (B ⟨i, a⟩ j) c
    simp only [B, Pi.basis_apply, Finsupp.coe_basisSingleOne]
    by_cases hij : j = i
    · subst hij
      rw [Pi.single_eq_same, Pi.single_eq_same, reducedDifferential,
        Finsupp.linearCombination_single, one_smul]
      rfl
    · rw [Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij, map_zero, map_zero, map_zero]
      simp
  refine finiteHomology_of_equiv B.repr.symm (fun v => ?_)
    (finiteHomology_pi (fun i => (M i).reducedDifferential) h)
  suffices H : B.repr.symm.toLinearMap ∘ₗ (pi M).reducedDifferential =
      D ∘ₗ B.repr.symm.toLinearMap from LinearMap.congr_fun H v
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring (B.repr.injective ?_)
  refine (B.repr.apply_symm_apply _).trans ?_
  show (Finsupp.linearCombination ℚ _ (Finsupp.single _ (1 : ℚ))) =
    B.repr (D (B.repr.symm (Finsupp.single x 1)))
  refine ((Finsupp.linearCombination_single ℚ _ _).trans (one_smul ℚ _)).trans ?_
  refine Eq.trans ?_ (congrArg (fun u => B.repr (D u)) (B.repr_symm_single_one _).symm)
  exact Finsupp.ext fun y => key x y

variable [Finite ι] {a b : Fin m → MvPolynomial ι (MvPolynomial σ ℚ)} {shift : Fin m → ℤ}
  {offset : ℤ} {hw : ∑ i, a i * b i = C w} {ha : ∀ i, HasTotalDegree (a i) (n + 1 - shift i)}
  {hb : ∀ i, HasTotalDegree (b i) (n + 1 + shift i)}

/-- A Koszul factorization has finite-dimensional cohomology if a power of each internal variable
lies in the ideal of its entries modulo the external variables. -/
lemma hasFiniteCohomology_koszul (k : ℕ)
    (h : ∀ i, (X i : MvPolynomial ι ℚ) ^ k ∈
      Ideal.span (Set.range (MvPolynomial.map constantCoeff ∘ a) ∪
        Set.range (MvPolynomial.map constantCoeff ∘ b))) :
    (koszulFactorization a b shift offset hw ha hb).HasFiniteCohomology := by
  classical
  have := finite_quotient_of_pow_mem _ k h
  have := Fintype.ofFinite ι
  let K := koszulDifferential (MvPolynomial.map constantCoeff ∘ a)
    (MvPolynomial.map constantCoeff ∘ b)
  let B := Pi.basis fun _ : Finset (Fin m) => basisMonomials ι ℚ
  refine finiteHomology_of_equiv (B.repr.symm) (fun v => ?_)
    (finiteHomology_of_nullHomotopic K (Set.range (MvPolynomial.map constantCoeff ∘ a) ∪
      Set.range (MvPolynomial.map constantCoeff ∘ b)) ?_)
  · suffices H : B.repr.symm.toLinearMap ∘ₗ
        (koszulFactorization a b shift offset hw ha hb).reducedDifferential =
        K.restrictScalars ℚ ∘ₗ B.repr.symm.toLinearMap from LinearMap.congr_fun H v
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring (B.repr.injective ?_)
    obtain ⟨S, e⟩ := x
    refine (B.repr.apply_symm_apply _).trans ?_
    show (Finsupp.linearCombination ℚ _ (Finsupp.single _ (1 : ℚ))) =
      B.repr (K (B.repr.symm (Finsupp.single ⟨S, e⟩ 1)))
    refine ((Finsupp.linearCombination_single ℚ _ _).trans (one_smul ℚ _)).trans ?_
    refine Eq.trans ?_ (congrArg (fun u => B.repr (K u)) (B.repr_symm_single_one _).symm)
    refine Finsupp.ext fun ⟨T, c⟩ => ?_
    exact constantCoeff_koszul_entry a b S T e c
  · rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact exists_homotopy_first _ _ i
    · exact exists_homotopy_second _ _ i

end MatrixFactorization

end Canon.LinkHomology.KhovanovRozansky
