/-
A point of a reductive group that generates the Lie algebra together with a torus.
-/
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.RootReflection
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Sl2Points
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.TorusWeights
import Canon.Lemmas.ClassicalLanglands.Representation.HighestWeight.Frame
import Canon.Lemmas.RootDatum.HighestWeight.PositiveRoots
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Lagrange

/-!
# A point that generates the Lie algebra together with a torus

Let a group have a torus with root vectors of the simple roots and their negatives.  The sum `e` of
the simple root vectors belongs to an `sl₂`-triple `(e, h, f)` with `h` in the Lie algebra of the
torus, where no coefficient of `f` is zero.  The exponential of a nilpotent combination of the three
takes `h` to a combination in which `e` and `f` occur.  So an algebra that contains this point and
the Lie algebra of the torus contains the whole Lie algebra.

## Main results

* `StatementNotions.CentreHigher.exists_triple`: the `sl₂`-triple.
* `StatementNotions.CentreHigher.exists_forall_mem`: the point.
* `StatementNotions.CentreHigher.exists_injOn`: a separating map to the real numbers.
-/

open HopfAlgebra WithConv

noncomputable section

namespace StatementNotions.CentreHigher

section LinearAlgebra

open Polynomial

/-- Vectors whose combinations with the powers of different numbers lie in a subspace lie in it. -/
theorem mem_of_forall_sum_pow_smul_mem {K M J : Type*} [Field K] [AddCommGroup M] [Module K M]
    [Fintype J] {W : Submodule K M} {b : J → M} {κ : J → K} (hκ : Function.Injective κ)
    (h : ∀ n : ℕ, ∑ j, κ j ^ n • b j ∈ W) (i : J) : b i ∈ W := by
  classical
  have key (p : K[X]) : ∑ j, p.eval (κ j) • b j ∈ W := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simpa only [eval_add, add_smul, Finset.sum_add_distrib] using W.add_mem hp hq
    | monomial n c =>
      simpa only [eval_monomial, mul_smul, Finset.smul_sum] using W.smul_mem c (h n)
  have h1 := key (Lagrange.basis Finset.univ κ i)
  rwa [Finset.sum_eq_single i (fun j _ hj ↦ by
    rw [Lagrange.eval_basis_of_ne hj.symm (Finset.mem_univ j), zero_smul]) (by simp),
    Lagrange.eval_basis_self hκ.injOn (Finset.mem_univ i), one_smul] at h1

/-- The value of a polynomial at an endomorphism on an eigenvector. -/
theorem aeval_apply_of_eq {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    {t : Module.End K M} {v : M} {κ : K} (h : t v = κ • v) (p : K[X]) :
    aeval t p v = p.eval κ • v := by
  obtain rfl | hv := eq_or_ne v 0
  · simp
  · exact Module.End.aeval_apply_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 h, hv⟩

/-- A subalgebra of finite dimension contains the inverses of its elements. -/
theorem mem_of_mul_eq_one {K E : Type*} [Field K] [Ring E] [Algebra K E] [Module.Finite K E]
    {A : Subalgebra K E} {g g' : E} (hg : g ∈ A) (h : g' * g = 1) : g' ∈ A := by
  have h1 : Function.Injective (LinearMap.mulLeft K (⟨g, hg⟩ : A)) := fun x y hxy ↦ Subtype.ext (by
    have h2 : g * x = g * y := congrArg Subtype.val hxy
    rw [← one_mul (x : E), ← h, mul_assoc, h2, ← mul_assoc, h, one_mul])
  obtain ⟨x, hx⟩ := LinearMap.injective_iff_surjective.1 h1 1
  have h3 : g * x = 1 := congrArg Subtype.val hx
  rw [← mul_one g', ← h3, ← mul_assoc, h, one_mul]
  exact x.2

/-- An additive map to the real numbers that separates the elements of a finite set. -/
theorem exists_injOn {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ] {S : Set Λ} (hS : S.Finite) :
    ∃ c : Λ →+ ℝ, Set.InjOn c S := by
  have := hS.to_subtype
  let J := {p : S × S // p.1 ≠ p.2}
  let f (p : J) : Module.Dual ℝ (Λ →+ ℝ) :=
    { toFun := fun c ↦ c (p.1.1 - p.1.2)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  obtain ⟨c, hc⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists f fun p ↦ by
    by_contra! h
    refine p.2 (Subtype.ext (sub_eq_zero.1
      ((Module.forall_dual_apply_eq_zero_iff ℤ _).1 fun ψ ↦ ?_)))
    have h1 : ((ψ (p.1.1 - p.1.2) : ℤ) : ℝ) = 0 :=
      h ((Int.castAddHom ℝ).comp ψ.toAddMonoidHom)
    exact_mod_cast h1
  refine ⟨c, fun x hx y hy h ↦ ?_⟩
  by_contra hxy
  refine hc ⟨(⟨x, hx⟩, ⟨y, hy⟩), fun h ↦ hxy (congrArg Subtype.val h)⟩ ?_
  change c (x - y) = 0
  rw [map_sub, h, sub_self]

end LinearAlgebra

/-- A sum of simple coroots with positive coefficients has the value two on the simple roots. -/
theorem exists_sum_coroot_eq_two {ι X Y : Type*} [Fintype ι] [AddCommGroup X] [AddCommGroup Y]
    {P : RootDatum ι X Y} [P.IsReduced] (b : P.Base) : ∃ m : b.support → ℕ, (∀ i, 0 < m i) ∧
      ∀ j ∈ b.support, ∑ i, m i * P.pairing j i = 2 := by
  classical
  have h1 : b.support ⊆ Finset.univ.filter b.flip.IsPos := fun i hi ↦ by
    simpa using b.flip.isPos_of_mem_support hi
  have h2 : ∑ i ∈ Finset.univ.filter b.flip.IsPos \ b.support, P.coroot i ∈
      Submodule.span ℕ (Set.range fun i : b.support ↦ P.coroot i) := by
    refine sum_mem fun i hi ↦ ?_
    have h := b.flip.root_mem_closure_of_isPos (j := i) (by simp at hi; exact hi.1)
    rw [← Submodule.span_nat_eq_addSubmonoidClosure, Set.image_eq_range] at h
    exact h
  obtain ⟨m, hm⟩ := (Submodule.mem_span_range_iff_exists_fun ℕ).1 h2
  have h3 : b.flip.twoRho = ∑ i : b.support, (m i + 1) • P.coroot i := by
    simp only [add_smul, one_smul, Finset.sum_add_distrib, hm]
    rw [Finset.sum_coe_sort b.support fun i ↦ P.coroot i, Finset.sum_sdiff h1]
    rfl
  refine ⟨fun i ↦ m i + 1, fun i ↦ Nat.succ_pos _, fun j hj ↦ ?_⟩
  rw [← b.toLinearMap_root_twoRho_flip hj, h3, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_nsmul, nsmul_eq_mul]; rfl

variable {H : Type*} [CommRing H] [HopfAlgebra ℂ H]

/-- A point that takes the vector `h` of an `sl₂`-triple to a combination of all three vectors. -/
theorem exists_adjoint_eq [Algebra.FiniteType ℂ H] {h e f : PointDerivation ℂ H}
    (he : ⁅h, e⁆ = (2 : ℂ) • e) (hf : ⁅h, f⁆ = -((2 : ℂ) • f)) (hef : ⁅e, f⁆ = h) :
    ∃ x : H →ₐ[ℂ] ℂ, PointDerivation.adjoint x h =
      (4 : ℂ) • f - (12 : ℂ) • e - (7 : ℂ) • h := by
  have h1 : ⁅e, h⁆ = -((2 : ℂ) • e) := by rw [← lie_skew, he]
  have h2 : ⁅f, h⁆ = (2 : ℂ) • f := by rw [← lie_skew, hf, neg_neg]
  have h3 : ⁅f, e⁆ = -h := by rw [← lie_skew, hef]
  -- a nilpotent element of the triple
  have hn : ⁅-h - (2 : ℂ) • e, h + e - f⁆ = (2 : ℂ) • (h + e - f) := by
    simp only [sub_lie, neg_lie, lie_sub, lie_add, smul_lie, lie_self, he, hf, hef, h1]
    module
  have h4 : ⁅h + e - f, h⁆ = (-2 : ℂ) • (e + f) := by
    simp only [sub_lie, add_lie, lie_self, h1, h2]
    module
  have h5 : ⁅h + e - f, ⁅h + e - f, h⁆⁆ = (-4 : ℂ) • (h + e - f) := by
    rw [h4]
    simp only [lie_smul, lie_add, sub_lie, add_lie, lie_self, he, hf, hef, h3]
    module
  refine ⟨expPoint _ (exists_iterate_invariantDerivation_eq_zero two_ne_zero hn) 2, ?_⟩
  rw [adjoint_expPoint_of_lie_lie_lie_eq_zero _ _ (by rw [h5, lie_smul, lie_self, smul_zero]), h5,
    h4]
  module

/-- The sum of the simple root vectors, a vector of the torus and a combination with nonzero
coefficients of the vectors of the negatives form an `sl₂`-triple. -/
theorem exists_triple {X ι Y : Type*} [Fintype ι] [AddCommGroup X] [AddCommGroup Y]
    {P : RootDatum ι X Y} [P.IsReduced] {b : P.Base} {φ : H →ₐc[ℂ] AddMonoidAlgebra ℂ X}
    (F : TriangularFrame φ b) : ∃ (l : X →+ ℂ) (m : b.support → ℂ), (∀ i, m i ≠ 0) ∧
      ⁅torusLie φ l, ∑ i, F.e i⁆ = (2 : ℂ) • ∑ i, F.e i ∧
      ⁅torusLie φ l, ∑ i, m i • F.f i⁆ = -((2 : ℂ) • ∑ i, m i • F.f i) ∧
      ⁅∑ i, F.e i, ∑ i, m i • F.f i⁆ = torusLie φ l := by
  classical
  obtain ⟨m, hm, hm'⟩ := exists_sum_coroot_eq_two b
  let l : X →+ ℂ := ∑ i, (m i : ℂ) • corootMap ℂ P i
  have hl (j : b.support) : l (P.root j) = 2 := by
    rw [AddMonoidHom.finsetSum_apply]
    refine Eq.trans ?_ (congrArg (Int.cast : ℤ → ℂ) (hm' j j.2))
    push_cast
    exact Finset.sum_congr rfl fun i _ ↦ rfl
  refine ⟨l, fun i ↦ m i, fun i ↦ Nat.cast_ne_zero.2 (hm i).ne', ?_, ?_, ?_⟩
  · simp only [lie_sum, F.lie_torus_e, hl, Finset.smul_sum]
  · simp only [lie_sum, lie_smul, F.lie_torus_f, hl, Finset.smul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by module
  · rw [← torusLieHom_apply, map_sum, sum_lie]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [lie_sum, Finset.sum_eq_single i (fun j _ hj ↦ by
      rw [lie_smul, F.lie_e_f, if_neg (Ne.symm hj), smul_zero]) (by simp), lie_smul, F.lie_e_f,
      if_pos rfl, map_smul, torusLieHom_apply]

/-- **A point that generates the Lie algebra together with the torus.** A subalgebra of an algebra
of finite dimension to which the linear forms map contains the images of all tangent vectors if it
contains those of the point and of the tangent vectors of the torus. -/
theorem exists_forall_mem [Algebra.FiniteType ℂ H] {X ι Y : Type*} [Fintype ι] [AddCommGroup X]
    [Module.Free ℤ X] [AddCommGroup Y] {P : RootDatum ι X Y} [P.IsReduced] {b : P.Base}
    {φ : H →ₐc[ℂ] AddMonoidAlgebra ℂ X} (F : TriangularFrame φ b) :
    ∃ g : H →ₐ[ℂ] ℂ, ∀ {E : Type*} [Ring E] [Algebra ℂ E] [Module.Finite ℂ E]
      (R : WithConv (H →ₗ[ℂ] ℂ) →ₐ[ℂ] E) (A : Subalgebra ℂ E),
      (∀ l, R (toConv (PointDerivation.toForm ℂ H (torusLie φ l))) ∈ A) →
        R (toConv g.toLinearMap) ∈ A → ∀ ξ, R (toConv (PointDerivation.toForm ℂ H ξ)) ∈ A := by
  obtain ⟨l, m, hm, he, hf, hef⟩ := exists_triple F
  obtain ⟨g, hg⟩ := exists_adjoint_eq he hf hef
  refine ⟨g, fun {E} _ _ _ R A hT hgA ↦ ?_⟩
  let r : PointDerivation ℂ H →ₗ[ℂ] E :=
    R.toLinearMap ∘ₗ (WithConv.linearEquiv ℂ _).symm.toLinearMap ∘ₗ PointDerivation.toForm ℂ H
  have hr (ξ η) : r ⁅ξ, η⁆ = r ξ * r η - r η * r ξ := by
    change R (toConv _) = R (toConv _) * R (toConv _) - R (toConv _) * R (toConv _)
    rw [← map_mul, ← map_mul, ← map_sub]
    exact congrArg R (ofConv_injective (LinearMap.ext fun f ↦ PointDerivation.toForm_lie ξ η f))
  have hlie {ξ η} (hξ : r ξ ∈ A) (hη : r η ∈ A) : r ⁅ξ, η⁆ ∈ A := by
    rw [hr]
    exact sub_mem (mul_mem hξ hη) (mul_mem hη hξ)
  change ∀ l, r (torusLie φ l) ∈ A at hT
  -- the vectors of the triple
  have h1 : r ((4 : ℂ) • ∑ i, m i • F.f i - (12 : ℂ) • ∑ i, F.e i - (7 : ℂ) • torusLie φ l) ∈
      A := by
    rw [← hg]
    change R (toConv _) ∈ A
    rw [PointDerivation.toConv_toForm_adjoint, map_mul, map_mul]
    refine mul_mem (mul_mem hgA (hT l)) (mem_of_mul_eq_one hgA ?_)
    rw [← map_mul, toConv_pointInv_mul_toLinearMap, map_one]
  have h2 := hlie (hT l) h1
  rw [lie_sub, lie_sub, lie_smul, lie_smul, lie_smul, he, hf, lie_self] at h2
  have h3 : r (∑ i, F.e i) ∈ A := by
    have h := A.smul_mem (add_mem (add_mem h2 (A.smul_mem h1 2)) (A.smul_mem (hT l) 14)) (-1 / 48)
    rw [← map_smul, ← map_smul, ← map_add, ← map_add, ← map_smul] at h
    convert h using 2
    module
  have h4 : r (∑ i, m i • F.f i) ∈ A := by
    have h := A.smul_mem (add_mem (add_mem h1 (A.smul_mem h3 12)) (A.smul_mem (hT l) 7)) (1 / 4)
    rw [← map_smul, ← map_smul, ← map_add, ← map_add, ← map_smul] at h
    convert h using 2
    module
  -- the root vectors
  obtain ⟨c, hc⟩ := exists_injOn (Set.finite_range P.root)
  let c' : X →+ ℂ := Complex.ofRealHom.toAddMonoidHom.comp c
  have hinj : Function.Injective fun i : b.support ↦ c' (P.root i) := fun i j h ↦
    Subtype.ext (P.root.injective (hc ⟨_, rfl⟩ ⟨_, rfl⟩ (Complex.ofReal_injective h)))
  have h5 (i) : r (F.e i) ∈ A := by
    refine mem_of_forall_sum_pow_smul_mem (W := A.toSubmodule) (b := fun i ↦ r (F.e i)) hinj
      (fun n ↦ ?_) i
    simp only [← map_smul, ← map_sum]
    induction n with
    | zero => simpa using h3
    | succ n ih =>
      have h := hlie (hT c') ih
      simp only [lie_sum, lie_smul, F.lie_torus_e, smul_smul, ← pow_succ] at h
      exact h
  have h6 (i) : r (F.f i) ∈ A := by
    have h := mem_of_forall_sum_pow_smul_mem (W := A.toSubmodule)
      (b := fun i ↦ r (m i • F.f i)) (neg_injective.comp hinj) (fun n ↦ ?_) i
    · have h' := A.smul_mem h (m i)⁻¹
      rwa [← map_smul, smul_smul, inv_mul_cancel₀ (hm i), one_smul] at h'
    simp only [← map_smul, ← map_sum]
    induction n with
    | zero => simpa using h4
    | succ n ih =>
      have h := hlie (hT c') ih
      simp only [lie_sum, lie_smul, F.lie_torus_f, smul_smul, mul_right_comm _ _ (-c' _)] at h
      simp only [smul_smul]
      exact h
  let S : LieSubalgebra ℂ (PointDerivation ℂ H) :=
    { A.toSubmodule.comap r with lie_mem' := fun hξ hη ↦ hlie hξ hη }
  have h7 : LieSubalgebra.lieSpan ℂ (PointDerivation ℂ H)
      (Set.range (torusLie φ) ∪ Set.range F.e ∪ Set.range F.f) ≤ S := by
    rw [LieSubalgebra.lieSpan_le]
    rintro _ ((⟨l, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    exacts [hT l, h5 i, h6 i]
  rw [F.lieSpan_eq_top] at h7
  exact fun ξ ↦ h7 (LieSubalgebra.mem_top ξ)

end StatementNotions.CentreHigher
