import Canon.Lemmas.QuantumTorus.OreDomain
import Canon.Lemmas.RingTheory.RankOverCenter
import Canon.Lemmas.Skein.QuantumTorusRank
import Mathlib.Algebra.Algebra.Subalgebra.Centralizer
import Mathlib.Algebra.Central.Matrix
import Mathlib.Algebra.FreeAlgebra
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.FreeAlgebra
import Mathlib.RingTheory.FiniteType

/-!
# Algebras that are, or are not, finite over their centre

Families of algebras with their centres.

Orders in matrix algebras over a commutative domain are a third family, with zero divisors: a
subalgebra of the matrix algebra that contains all the multiples of one nonzero scalar has only
the scalars in its centre and has the rank of the whole matrix algebra.

The free algebra on a set with at least two elements has only the scalars in its centre, and it
is not a finitely generated module over its centre.

The rank two quantum torus `Skein.QuantumTorus R q Skein.detForm` is generated as an algebra by
the four elements `e (1, 0)`, `e (-1, 0)`, `e (0, 1)`, `e (0, -1)`.  When the square of `q` has
finite order it is a finitely generated module over its centre; when the square of `q` has
infinite order and `R` is a domain its centre consists of the scalars and it is not a finitely
generated module over it.

## Main results

* `Module.Finite.of_subalgebraCenter_eq_bot`: an algebra with centre `⊥` that is finite over its
  centre is finite over the scalars.
* `Module.Finite.subalgebraCenter_of_subringCenter`,
  `Module.Finite.subringCenter_of_subalgebraCenter`: finiteness over the centre as a subring
  and finiteness over the centre as a subalgebra are the same.
* `FreeAlgebra.center_eq_bot`: the centre of `FreeAlgebra k X` is `⊥` when `X` has two distinct
  elements.
* `FreeAlgebra.not_finite`: `FreeAlgebra k X` is not a finitely generated `k`-module when `X` is
  nonempty and `k` is nontrivial.
* `FreeAlgebra.not_finite_center`: `FreeAlgebra k X` is not a finitely generated module over its
  centre when `X` has two distinct elements and `k` is nontrivial.
* `Skein.QuantumTorus.adjoin_detForm_eq_top`, `Skein.QuantumTorus.finiteType_detForm`
* `Skein.QuantumTorus.finite_subringCenter_detForm`,
  `Skein.QuantumTorus.finite_subalgebraCenter_detForm`
* `Skein.QuantumTorus.center_detForm_eq_bot`,
  `Skein.QuantumTorus.not_finite_subalgebraCenter_detForm`
* `Skein.QuantumTorus.orderOf_le_finrank_of_algHom_end`,
  `Skein.QuantumTorus.orderOf_le_of_algHom_matrix`: over an algebraically closed field, a nonzero
  representation of finite dimension of the rank two quantum torus has dimension at least the
  order of the square of the parameter.
* `Subalgebra.isCentral_of_smul_mem`, `Subalgebra.rank_eq_of_smul_mem`,
  `Subalgebra.rankOverCenter_eq_of_smul_mem`: an order in a matrix algebra over a commutative
  domain `S`, that is a subalgebra containing all the multiples of one nonzero element of `S`,
  has centre `S`, and the same rank over it as the matrix algebra.
-/

/-- An algebra whose centre consists of the scalars only, and which is a finitely generated
module over its centre, is a finitely generated module over the scalars. -/
theorem Module.Finite.of_subalgebraCenter_eq_bot (k : Type*) (A : Type*) [CommSemiring k]
    [Ring A] [Algebra k A] (h : Subalgebra.center k A = ⊥)
    [hfin : Module.Finite (Subalgebra.center k A) A] : Module.Finite k A := by
  obtain ⟨s, hs⟩ := hfin
  refine ⟨s, ?_⟩
  rw [eq_top_iff]
  rintro a -
  have ha : a ∈ Submodule.span (Subalgebra.center k A) (s : Set A) := by
    rw [hs]
    trivial
  induction ha using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul z x _ hx =>
    have hz : (z : A) ∈ (⊥ : Subalgebra k A) := by
      rw [← h]
      exact z.2
    obtain ⟨c, hc⟩ := Algebra.mem_bot.mp hz
    have : z • x = c • x := by
      change (z : A) * x = c • x
      rw [← hc, Algebra.smul_def]
    rw [this]
    exact Submodule.smul_mem _ c hx

open MonoidAlgebra in
/-- In the monoid algebra of the free monoid on a type with at least two elements, an element
that commutes with every generator has no coefficient outside the empty word. -/
theorem MonoidAlgebra.coeff_eq_zero_of_commute_freeMonoid {k X : Type*} [CommSemiring k]
    [Nontrivial X] (z : MonoidAlgebra k (FreeMonoid X))
    (hz : ∀ y : X, z * single (FreeMonoid.of y) 1 = single (FreeMonoid.of y) 1 * z)
    (w : FreeMonoid X) (hw : w ≠ 1) : z.coeff w = 0 := by
  induction w using FreeMonoid.casesOn with
  | one => exact absurd rfl hw
  | of_mul a w' =>
    obtain ⟨y, hy⟩ := exists_ne a
    have h1 : (z * single (FreeMonoid.of y) 1).coeff (FreeMonoid.of a * w' * FreeMonoid.of y) =
        z.coeff (FreeMonoid.of a * w') * 1 :=
      coeff_mul_single_eq_coeff_mul _ (fun m' _ => mul_left_inj _)
    have h2 : (single (FreeMonoid.of y) 1 * z).coeff (FreeMonoid.of a * w' * FreeMonoid.of y) =
        0 := by
      apply coeff_single_mul_of_forall_mul_ne
      intro d hd
      have := congrArg FreeMonoid.toList hd
      simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.cons_append] at this
      exact hy (List.cons.inj this).1
    rw [hz y, h2, mul_one] at h1
    exact h1.symm

namespace FreeAlgebra

variable (k : Type*) (X : Type*) [CommRing k]

/-- An element of the free algebra on a set with at least two elements that commutes with every
generator is a scalar. -/
theorem exists_algebraMap_eq_of_commute [Nontrivial X] (z : FreeAlgebra k X)
    (hz : ∀ y : X, z * ι k y = ι k y * z) : ∃ c : k, algebraMap k (FreeAlgebra k X) c = z := by
  classical
  set e := equivMonoidAlgebraFreeMonoid (R := k) (X := X) with he
  have hcomm : ∀ y : X, e z * MonoidAlgebra.single (FreeMonoid.of y) 1 =
      MonoidAlgebra.single (FreeMonoid.of y) 1 * e z := by
    intro y
    have hy : e (ι k y) = MonoidAlgebra.single (FreeMonoid.of y) 1 := by
      simp [he, equivMonoidAlgebraFreeMonoid]
    rw [← hy, ← map_mul, ← map_mul, hz y]
  refine ⟨(e z).coeff 1, e.injective ?_⟩
  rw [AlgEquiv.commutes]
  ext w
  by_cases hw : w = 1
  · subst hw
    simp [MonoidAlgebra.coe_algebraMap]
  · rw [MonoidAlgebra.coeff_eq_zero_of_commute_freeMonoid (e z) hcomm w hw]
    simp [MonoidAlgebra.coe_algebraMap, Ne.symm hw]

/-- The centre of the free algebra on a set with at least two elements consists of the scalars
only. -/
theorem center_eq_bot [Nontrivial X] : Subalgebra.center k (FreeAlgebra k X) = ⊥ := by
  refine le_antisymm (fun z hz => ?_) bot_le
  obtain ⟨c, hc⟩ := exists_algebraMap_eq_of_commute k X z
    (fun y => ((Subalgebra.mem_center_iff.mp hz) (ι k y)).symm)
  exact Algebra.mem_bot.mpr ⟨c, hc⟩

/-- The free algebra on a nonempty set is not a finitely generated module over a nontrivial ring
of scalars. -/
theorem not_finite [Nonempty X] [Nontrivial k] : ¬ Module.Finite k (FreeAlgebra k X) := by
  intro h
  have h1 := Module.rank_lt_aleph0 k (FreeAlgebra k X)
  rw [rank_eq, Cardinal.lift_lt_aleph0] at h1
  exact (Cardinal.aleph0_le_mk (List X)).not_gt h1

/-- The free algebra on a set with at least two elements is not a finitely generated module over
its centre. -/
theorem not_finite_center [Nontrivial X] [Nontrivial k] :
    ¬ Module.Finite (Subalgebra.center k (FreeAlgebra k X)) (FreeAlgebra k X) := fun _ =>
  not_finite k X (Module.Finite.of_subalgebraCenter_eq_bot k _ (center_eq_bot k X))

end FreeAlgebra

/-- A ring that is a finitely generated module over its centre, taken as a subring, is a
finitely generated module over its centre taken as a subalgebra. -/
theorem Module.Finite.subalgebraCenter_of_subringCenter (k : Type*) (A : Type*) [CommSemiring k]
    [Ring A] [Algebra k A] [Module.Finite (Subring.center A) A] :
    Module.Finite (Subalgebra.center k A) A := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := Subring.center A) (M := A)
  refine ⟨⟨s, ?_⟩⟩
  rw [eq_top_iff]
  rintro a -
  have ha : a ∈ Submodule.span (Subring.center A) (s : Set A) := by
    rw [hs]
    trivial
  induction ha using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    have hc : (c : A) ∈ Subalgebra.center k A :=
      Subalgebra.mem_center_iff.mpr fun b => Subring.mem_center_iff.mp c.2 b
    have : c • x = (⟨(c : A), hc⟩ : Subalgebra.center k A) • x := rfl
    rw [this]
    exact Submodule.smul_mem _ _ hx

/-- A ring that is a finitely generated module over its centre, taken as a subalgebra, is a
finitely generated module over its centre taken as a subring. -/
theorem Module.Finite.subringCenter_of_subalgebraCenter (k : Type*) (A : Type*) [CommSemiring k]
    [Ring A] [Algebra k A] [Module.Finite (Subalgebra.center k A) A] :
    Module.Finite (Subring.center A) A := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := Subalgebra.center k A) (M := A)
  refine ⟨⟨s, ?_⟩⟩
  rw [eq_top_iff]
  rintro a -
  have ha : a ∈ Submodule.span (Subalgebra.center k A) (s : Set A) := by
    rw [hs]
    trivial
  induction ha using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    have hc : (c : A) ∈ Subring.center A :=
      Subring.mem_center_iff.mpr fun b => Subalgebra.mem_center_iff.mp c.2 b
    have : c • x = (⟨(c : A), hc⟩ : Subring.center A) • x := rfl
    rw [this]
    exact Submodule.smul_mem _ _ hx

/-- An integer power of a unit lies in a subalgebra that contains the unit and its inverse. -/
theorem Subalgebra.coe_units_zpow_mem {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A]
    (S : Subalgebra R A) (u : Aˣ) (hu : (u : A) ∈ S) (hu' : ((u⁻¹ : Aˣ) : A) ∈ S) (n : ℤ) :
    ((u ^ n : Aˣ) : A) ∈ S := by
  cases n with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val]
    exact S.pow_mem hu m
  | negSucc m =>
    rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val]
    exact S.pow_mem hu' (m + 1)

namespace Skein

namespace QuantumTorus

variable {R : Type*} [CommRing R]

/-- The rank two quantum torus is generated as an algebra by `e (1, 0)`, `e (-1, 0)`, `e (0, 1)`
and `e (0, -1)`. -/
theorem adjoin_detForm_eq_top (q : Rˣ) :
    Algebra.adjoin R ({e q detForm (1, 0), e q detForm (-1, 0), e q detForm (0, 1),
      e q detForm (0, -1)} : Set (QuantumTorus R q detForm)) = ⊤ := by
  set S := Algebra.adjoin R ({e q detForm (1, 0), e q detForm (-1, 0), e q detForm (0, 1),
      e q detForm (0, -1)} : Set (QuantumTorus R q detForm)) with hS
  have h10 : e q detForm (1, 0) ∈ S := Algebra.subset_adjoin (by simp)
  have h10' : e q detForm (-1, 0) ∈ S := Algebra.subset_adjoin (by simp)
  have h01 : e q detForm (0, 1) ∈ S := Algebra.subset_adjoin (by simp)
  have h01' : e q detForm (0, -1) ∈ S := Algebra.subset_adjoin (by simp)
  have hl : ∀ p : ℤ, ((eUnit q detForm (1, 0) ^ p : (QuantumTorus R q detForm)ˣ) :
      QuantumTorus R q detForm) ∈ S := fun p =>
    S.coe_units_zpow_mem _ h10 (S.smul_mem (by simpa using h10') _) p
  have hm : ∀ r : ℤ, ((eUnit q detForm (0, 1) ^ r : (QuantumTorus R q detForm)ˣ) :
      QuantumTorus R q detForm) ∈ S := fun r =>
    S.coe_units_zpow_mem _ h01 (S.smul_mem (by simpa using h01') _) r
  rw [eq_top_iff]
  rintro x -
  have hx : x ∈ Submodule.span R (Set.range (e q detForm : ℤ × ℤ → QuantumTorus R q detForm)) := by
    rw [span_e]
    trivial
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨p, r⟩, rfl⟩ := hy
    rw [e_eq_smul_zpow_mul_zpow, Units.val_mul]
    exact S.smul_mem (S.mul_mem (hl p) (hm r)) _
  | zero => exact S.zero_mem
  | add y z _ _ hy hz => exact S.add_mem hy hz
  | smul c y _ hy => exact S.smul_mem hy c

/-- The rank two quantum torus is finitely generated as an algebra. -/
theorem finiteType_detForm (q : Rˣ) : Algebra.FiniteType R (QuantumTorus R q detForm) := by
  classical
  refine ⟨⟨{e q detForm (1, 0), e q detForm (-1, 0), e q detForm (0, 1), e q detForm (0, -1)},
    ?_⟩⟩
  rw [← adjoin_detForm_eq_top q]
  congr 1
  simp

/-- The rank two quantum torus at a parameter whose square has finite order is a finitely
generated module over its centre. -/
theorem finite_subringCenter_detForm (q : Rˣ) (hN : 0 < orderOf (q ^ 2)) :
    Module.Finite (Subring.center (QuantumTorus R q detForm)) (QuantumTorus R q detForm) := by
  classical
  refine ⟨⟨Finset.univ.image (fun r : Fin (orderOf (q ^ 2)) × Fin (orderOf (q ^ 2)) =>
    basis q detForm (((r.1 : ℕ) : ℤ), ((r.2 : ℕ) : ℤ))), ?_⟩⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  exact TorusCenter.span_center_eq_top (basis q detForm) q
    (fun a b => by simp only [basis_apply, e_mul_e]) hN

/-- The rank two quantum torus over a ring of scalars `R`, at a parameter whose square has
finite order, is a finitely generated module over its centre as an `R`-algebra. -/
theorem finite_subalgebraCenter_detForm (q : Rˣ) (hN : 0 < orderOf (q ^ 2)) :
    Module.Finite (Subalgebra.center R (QuantumTorus R q detForm)) (QuantumTorus R q detForm) :=
  have := finite_subringCenter_detForm q hN
  Module.Finite.subalgebraCenter_of_subringCenter R _

/-- At a parameter whose square has infinite order, the centre of the rank two quantum torus
over a domain consists of the scalars only. -/
theorem center_detForm_eq_bot [IsDomain R] (q : Rˣ) (hN : orderOf (q ^ 2) = 0) :
    Subalgebra.center R (QuantumTorus R q detForm) = ⊥ := by
  refine le_antisymm (fun x hx => ?_) bot_le
  have hx' : x ∈ Subring.center (QuantumTorus R q detForm) :=
    Subring.mem_center_iff.mpr fun b => Subalgebra.mem_center_iff.mp hx b
  have hsupp : ∀ a : ℤ × ℤ, a ≠ 0 → (basis q detForm).repr x a = 0 := by
    intro a ha
    by_contra hne
    obtain ⟨h1, h2⟩ := TorusCenter.dvd_of_repr_ne_zero (basis q detForm) q
      (fun a b => by simp only [basis_apply, e_mul_e]) hx' hne
    rw [hN, Nat.cast_zero, zero_dvd_iff] at h1 h2
    exact ha (Prod.ext h1 h2)
  refine Algebra.mem_bot.mpr ⟨(basis q detForm).repr x 0, ?_⟩
  apply (basis q detForm).repr.injective
  ext a
  rw [Algebra.algebraMap_eq_smul_one, map_smul, ← e_zero (q := q) (ω := detForm),
    ← basis_apply, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
  by_cases ha : a = 0
  · subst ha
    simp
  · rw [hsupp a ha, if_neg (Ne.symm ha), smul_zero]

/-- At a parameter whose square has infinite order, the rank two quantum torus over a domain is
not a finitely generated module over its centre. -/
theorem not_finite_subalgebraCenter_detForm [IsDomain R] (q : Rˣ) (hN : orderOf (q ^ 2) = 0) :
    ¬ Module.Finite (Subalgebra.center R (QuantumTorus R q detForm))
      (QuantumTorus R q detForm) := fun _ =>
  Module.not_finite_of_infinite_basis (basis q detForm)
    (Module.Finite.of_subalgebraCenter_eq_bot R _ (center_detForm_eq_bot q hN))

section Representations

variable {k : Type*} [Field k] [IsAlgClosed k] (q : kˣ)

/-- A representation of the rank two quantum torus over an algebraically closed field on a
nonzero space of finite dimension has dimension at least the order of the square of the
parameter: the images of an eigenvector of `e (1, 0)` under the powers of `e (0, 1)` are
eigenvectors with distinct eigenvalues. -/
theorem orderOf_le_finrank_of_algHom_end {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] [Nontrivial V]
    (ρ : QuantumTorus k q detForm →ₐ[k] Module.End k V) :
    orderOf (q ^ 2) ≤ Module.finrank k V := by
  set U := ρ (e q detForm (1, 0)) with hU
  set W := ρ (e q detForm (0, 1)) with hW
  have hrel : U * W = ((q ^ 2 : kˣ) : k) • (W * U) := by
    rw [hU, hW, ← map_mul, ← map_mul, ← map_smul, e_mul_e_comm]
    congr 2
  have hWinj : Function.Injective W :=
    ((Module.End.isUnit_iff _).mp ((isUnit_e (q := q) (ω := detForm) (0, 1)).map ρ)).1
  have hUinj : Function.Injective U :=
    ((Module.End.isUnit_iff _).mp ((isUnit_e (q := q) (ω := detForm) (1, 0)).map ρ)).1
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue U
  obtain ⟨w, hw⟩ := hc.exists_hasEigenvector
  have hc0 : c ≠ 0 := by
    rintro rfl
    have := hw.apply_eq_smul
    rw [zero_smul] at this
    exact hw.2 (hUinj (this.trans (map_zero U).symm))
  have key : ∀ i : ℕ, U ((W ^ i) w) = ((((q ^ 2) ^ i : kˣ) : k) * c) • (W ^ i) w := by
    intro i
    induction i with
    | zero => simpa using hw.apply_eq_smul
    | succ i ih =>
      have h1 : U ((W ^ (i + 1)) w) = (U * W) ((W ^ i) w) := by
        rw [pow_succ']
        rfl
      have h2 : (W ^ (i + 1)) w = W ((W ^ i) w) := by
        rw [pow_succ']
        rfl
      rw [h1, hrel, LinearMap.smul_apply, Module.End.mul_apply, ih, map_smul, smul_smul, h2,
        pow_succ' (q ^ 2) i, Units.val_mul, mul_assoc]
  have hWpow : ∀ i : ℕ, (W ^ i) w ≠ 0 := by
    intro i h0
    have hinj : Function.Injective (W ^ i) := by
      rw [Module.End.coe_pow]
      exact hWinj.iterate i
    exact hw.2 (hinj (h0.trans (map_zero _).symm))
  have hli := Module.End.eigenvectors_linearIndependent' U
    (fun i : Fin (orderOf (q ^ 2)) => (((q ^ 2) ^ (i : ℕ) : kˣ) : k) * c)
    (fun i j hij => by
      have h1 : (((q ^ 2) ^ (i : ℕ) : kˣ) : k) = (((q ^ 2) ^ (j : ℕ) : kˣ) : k) :=
        mul_right_cancel₀ hc0 hij
      exact Fin.ext (pow_injOn_Iio_orderOf i.2 j.2 (Units.ext h1)))
    (fun i => (W ^ (i : ℕ)) w)
    (fun i => ⟨Module.End.mem_eigenspace_iff.mpr (key i), hWpow i⟩)
  simpa using hli.fintype_card_le_finrank

/-- A homomorphism from the rank two quantum torus over an algebraically closed field to an
algebra of square matrices of positive size `n` has `n` at least the order of the square of the
parameter. -/
theorem orderOf_le_of_algHom_matrix {n : ℕ} (hn : 0 < n)
    (ρ : QuantumTorus k q detForm →ₐ[k] Matrix (Fin n) (Fin n) k) : orderOf (q ^ 2) ≤ n := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h := orderOf_le_finrank_of_algHom_end q
    ((Matrix.toLinAlgEquiv' : Matrix (Fin n) (Fin n) k ≃ₐ[k] _).toAlgHom.comp ρ)
  simpa using h

end Representations

end QuantumTorus

end Skein

section Orders

variable {S : Type*} [CommRing S] [IsDomain S] {ι : Type*} [Fintype ι] [DecidableEq ι]
  (L : Subalgebra S (Matrix ι ι S)) {d : S} (hd : d ≠ 0) (h : ∀ m : Matrix ι ι S, d • m ∈ L)

include hd h

/-- A subalgebra of a matrix algebra over a commutative domain `S` that contains all the
multiples of one nonzero element of `S` has only the scalars in its centre. -/
theorem Subalgebra.isCentral_of_smul_mem : Algebra.IsCentral S L := by
  refine ⟨fun z hz => ?_⟩
  have hcomm : ∀ m : Matrix ι ι S, m * (z : Matrix ι ι S) = (z : Matrix ι ι S) * m := by
    intro m
    have h1 := congrArg Subtype.val (Subalgebra.mem_center_iff.mp hz ⟨d • m, h m⟩)
    have h2 : d • (m * (z : Matrix ι ι S)) = d • ((z : Matrix ι ι S) * m) := by
      simpa using h1
    exact smul_right_injective _ hd h2
  have hz' : (z : Matrix ι ι S) ∈ Subalgebra.center S (Matrix ι ι S) :=
    Subalgebra.mem_center_iff.mpr hcomm
  obtain ⟨s, hs⟩ := (Algebra.IsCentral.mem_center_iff S).mp hz'
  exact ⟨s, Subtype.ext hs.symm⟩

/-- A subalgebra of a matrix algebra over a commutative domain `S` that contains all the
multiples of one nonzero element of `S` has the same rank over `S` as the matrix algebra. -/
theorem Subalgebra.rank_eq_of_smul_mem :
    Module.rank S L = ((Fintype.card ι ^ 2 : ℕ) : Cardinal) := by
  have h1 : Module.rank S L ≤ Module.rank S (Matrix ι ι S) :=
    (Subalgebra.toSubmodule L).rank_le
  let f : Matrix ι ι S →ₗ[S] L :=
    { toFun := fun m => ⟨d • m, h m⟩
      map_add' := fun m m' => Subtype.ext (smul_add d m m')
      map_smul' := fun c m => Subtype.ext (smul_comm d c m) }
  have hf : Function.Injective f := fun m m' hmm' =>
    smul_right_injective _ hd (congrArg Subtype.val hmm')
  have h2 := LinearMap.rank_le_of_injective f hf
  rw [rank_matrix] at h1 h2
  have h3 := le_antisymm h1 h2
  rw [h3]
  simp [sq]

/-- The rank over its centre of a subalgebra of a matrix algebra of positive size over a
commutative domain `S` that contains all the multiples of one nonzero element of `S` is the
square of the size. -/
theorem Subalgebra.rankOverCenter_eq_of_smul_mem [Nonempty ι] :
    Ring.rankOverCenterB L = ((Fintype.card ι ^ 2 : ℕ) : Cardinal) := by
  have := Subalgebra.isCentral_of_smul_mem L hd h
  rw [Ring.rankOverCenter_eq_rank_of_isCentral S L, Subalgebra.rank_eq_of_smul_mem L hd h]
  intro a b hab
  have h1 := congrArg Subtype.val hab
  have h2 := congrFun (congrFun h1 (Classical.arbitrary ι)) (Classical.arbitrary ι)
  simpa [Matrix.algebraMap_matrix_apply] using h2

end Orders
