/-
The quasi-R-matrix of the h-adic quantum group commutes with the Cartan elements.
-/
import Mathlib.Algebra.GradedMonoid
import Mathlib.Tactic.NoncommRing
import Canon.QuantumGroup.UhRMatrix
import Canon.QuantumGroup.UhLift
import Canon.Lemmas.Hadic.Completion
import Canon.Lemmas.Hadic.ExpSeries
import Canon.Lemmas.QuantumGroup.UhRelations
import Canon.Lemmas.RootSystem.ReducedWord

/-!
# The factor `R̃` of the universal R-matrix has weight zero

The factor `R̃ = ∏_r exp_{p_r⁻²} ((p_r - p_r⁻¹) • E_r ⊗̂ F_r)` of the universal R-matrix of
`U_h(𝔤)` (`QuantumGroup.UhB.rMatrix.quasi`) commutes with the elements `H_i ⊗̂ 1 + 1 ⊗̂ H_i` of
the completed tensor square, for every word and every parameter: the root vectors `E_r` and
`F_r` have opposite weights for the adjoint action of the `H_i`.

## Main results

* `Hadic.commute_tsum`, `Hadic.commute_qExp`: an element that commutes with the members of a
  family commutes with its sum, and an element that commutes with `x` commutes with the
  `q`-exponentials of `x`, in a separated algebra.
* `QuantumGroup.rootVectorE_mem_graded`, `QuantumGroup.rootVectorF_mem_graded`: in an algebra
  with a family of submodules indexed by the root lattice and compatible with products, the root
  vectors of four families of degrees `α_j`, `-α_j`, `0`, `0` have degrees `γ_r` and `-γ_r`.
* `QuantumGroup.UhB.H_mul_rootVectorE_sub`, `QuantumGroup.UhB.H_mul_rootVectorF_sub`: the weights
  of the root vectors of `U_h(𝔤)` under the `H_i`.
* `QuantumGroup.UhB.rMatrix.quasi_mul_H`: `R̃` commutes with `H_i ⊗̂ 1 + 1 ⊗̂ H_i`.
-/

open PowerSeries

namespace Hadic

variable (k : Type*) [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]
  [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) A]

/-- In a separated algebra, an element that commutes with every member of a family commutes
with the sum of the family. -/
theorem commute_tsum {ι : Type*} {a : A} {x : ι → A} (h : ∀ i, Commute a (x i)) :
    Commute a (tsum k x) := by
  by_cases hx : ∃ s : A, HasSum k x s
  · obtain ⟨s, hs⟩ := hx
    rw [tsum_eq_of_hasSum k hs]
    have h1 : HasSum k (fun i => a * x i) (a * s) := hs.map k (LinearMap.mulLeft k⟦X⟧ a)
    have h2 : HasSum k (fun i => x i * a) (s * a) := hs.map k (LinearMap.mulRight k⟦X⟧ a)
    have h3 : (fun i => a * x i) = fun i => x i * a := funext fun i => (h i).eq
    rw [h3] at h1
    exact h1.unique k h2
  · rw [tsum_eq_zero_of_forall_not_hasSum k fun s hs => hx ⟨s, hs⟩]
    exact Commute.zero_right a

/-- In a separated algebra, an element that commutes with `x` commutes with the
`q`-exponentials of `x`. -/
theorem commute_qExp {a x : A} (h : Commute a x) (p : k⟦X⟧) : Commute a (qExp k p x) := by
  rw [qExp_eq_tsum]
  exact commute_tsum k fun m => (commute_ringInverse_algebraMap k _ a).mul_right (h.pow_right m)

end Hadic

namespace QuantumGroup

section degrees

variable {I : Type*} {k : Type*} [CommRing k] {B : Type*} [Ring B] [Algebra k B]
  (v : kˣ) (C : CartanDatum I) (𝒜 : (I →₀ ℤ) → Submodule k B) [SetLike.GradedMonoid 𝒜]
  (t : (I →₀ ℤ) →+ (I →₀ ℤ)) (e f g ginv : I → B)

/-- Divided powers of a homogeneous element are homogeneous. -/
theorem dividedPower_mem_graded {a : I →₀ ℤ} {x : B} (hx : x ∈ 𝒜 a) (n : ℕ) :
    dividedPowerB v x n ∈ 𝒜 (n • a) :=
  Submodule.smul_mem _ _ (SetLike.pow_mem_graded n hx)

/-- Evaluation of symbols commutes with divided powers. -/
theorem lift_dividedPower_symbols (x : FreeAlgebra k (I ⊕ I ⊕ I ⊕ I)) (n : ℕ) :
    FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv))) (dividedPowerB v x n)
      = dividedPowerB v (FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv))) x) n := by
  simp [dividedPowerB]

/-- For `j ≠ i`, the image of the simple root `α_j` under `s_i`, followed by an additive map
`t`, is `r • t α_i + t α_j` with `r = -a i j`. -/
theorem map_rootLatticeReflection_single_of_ne {i j : I} (hj : j ≠ i) :
    t (C.rootLatticeReflection i (Finsupp.single j 1))
      = (-C.cartan i j).toNat • t (Finsupp.single i 1) + t (Finsupp.single j 1) := by
  have h := C.cartan_nonpos i j (Ne.symm hj)
  have h2 : C.cartan i j = -(((-C.cartan i j).toNat : ℕ) : ℤ) := by omega
  rw [CartanDatum.rootLatticeReflection_single, one_mul, map_sub]
  conv_lhs => rw [h2]
  rw [Finsupp.single_neg, map_neg, sub_neg_eq_add, add_comm, ← map_nsmul, Finsupp.smul_single,
    nsmul_one]

variable [DecidableEq I]

/-- Evaluating after a braid substitution is evaluating at the substituted elements. -/
theorem lift_braidSubst_symbols (i : I) (x : FreeAlgebra k (I ⊕ I ⊕ I ⊕ I)) :
    FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv))) (braidSubst k v C i x) =
      FreeAlgebra.lift k (Sum.elim
        (fun j => FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv)))
          (braidSubst k v C i (FreeAlgebra.ι k (Sum.inl j))))
        (Sum.elim
          (fun j => FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv)))
            (braidSubst k v C i (FreeAlgebra.ι k (Sum.inr (Sum.inl j)))))
          (Sum.elim
            (fun j => FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv)))
              (braidSubst k v C i (FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inl j))))))
            (fun j => FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv)))
              (braidSubst k v C i (FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inr j))))))))) x := by
  rw [← AlgHom.comp_apply]
  congr 1
  apply FreeAlgebra.hom_ext
  funext s
  rcases s with j | j | j | j <;> simp

/-- If the four families are homogeneous for a family of submodules twisted by an additive map
`t` of the root lattice (`e j` of degree `t α_j`, `f j` of degree `-t α_j`, `g j` and `ginv j`
of degree `0`), then the value of `T_i (E_j)` is homogeneous of degree `t (s_i α_j)`. -/
theorem lift_braidSubst_symbolE_mem_graded (he : ∀ j, e j ∈ 𝒜 (t (Finsupp.single j 1)))
    (hf : ∀ j, f j ∈ 𝒜 (-t (Finsupp.single j 1))) (hg : ∀ j, g j ∈ 𝒜 0) (i j : I) :
    FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv)))
        (braidSubst k v C i (FreeAlgebra.ι k (Sum.inl j)))
      ∈ 𝒜 (t (C.rootLatticeReflection i (Finsupp.single j 1))) := by
  by_cases hj : j = i
  · subst hj
    have h0 : braidSubst k v C j (FreeAlgebra.ι k (Sum.inl j)) =
        -(FreeAlgebra.ι k (Sum.inr (Sum.inl j)) *
          FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inl j)))) := by
      simp [braidSubst]
    rw [h0, C.rootLatticeReflection_single_self, Finsupp.single_neg,
      map_neg, map_neg, map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
    refine neg_mem ?_
    have h := SetLike.mul_mem_graded (hf j) (hg j)
    rwa [add_zero] at h
  · rw [map_rootLatticeReflection_single_of_ne C t hj]
    simp only [braidSubst, FreeAlgebra.lift_ι_apply, Sum.elim_inl, if_neg hj, map_sum, map_smul,
      map_mul, lift_dividedPower_symbols]
    refine Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ _ ?_
    have hs' : s ≤ (-C.cartan i j).toNat := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have h := SetLike.mul_mem_graded (SetLike.mul_mem_graded
      (dividedPower_mem_graded (v ^ C.d i) 𝒜 (he i) ((-C.cartan i j).toNat - s)) (he j))
      (dividedPower_mem_graded (v ^ C.d i) 𝒜 (he i) s)
    rwa [add_right_comm, ← add_nsmul, Nat.sub_add_cancel hs'] at h

/-- Under the same hypotheses the value of `T_i (F_j)` is homogeneous of degree
`-t (s_i α_j)`. -/
theorem lift_braidSubst_symbolF_mem_graded (he : ∀ j, e j ∈ 𝒜 (t (Finsupp.single j 1)))
    (hf : ∀ j, f j ∈ 𝒜 (-t (Finsupp.single j 1))) (hginv : ∀ j, ginv j ∈ 𝒜 0) (i j : I) :
    FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv)))
        (braidSubst k v C i (FreeAlgebra.ι k (Sum.inr (Sum.inl j))))
      ∈ 𝒜 (-t (C.rootLatticeReflection i (Finsupp.single j 1))) := by
  by_cases hj : j = i
  · subst hj
    have h0 : braidSubst k v C j (FreeAlgebra.ι k (Sum.inr (Sum.inl j))) =
        -(FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inr j))) * FreeAlgebra.ι k (Sum.inl j)) := by
      simp [braidSubst]
    rw [h0, C.rootLatticeReflection_single_self, Finsupp.single_neg,
      map_neg, map_neg, neg_neg, map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
    refine neg_mem ?_
    have h := SetLike.mul_mem_graded (hginv j) (he j)
    rwa [zero_add] at h
  · rw [map_rootLatticeReflection_single_of_ne C t hj]
    simp only [braidSubst, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr, if_neg hj,
      map_sum, map_smul, map_mul, lift_dividedPower_symbols]
    refine Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ _ ?_
    have hs' : s ≤ (-C.cartan i j).toNat := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have h := SetLike.mul_mem_graded (SetLike.mul_mem_graded
      (dividedPower_mem_graded (v ^ C.d i) 𝒜 (hf i) s) (hf j))
      (dividedPower_mem_graded (v ^ C.d i) 𝒜 (hf i) ((-C.cartan i j).toNat - s))
    have hdeg : s • -t (Finsupp.single i 1) + -t (Finsupp.single j 1) +
        ((-C.cartan i j).toNat - s) • -t (Finsupp.single i 1)
        = -((-C.cartan i j).toNat • t (Finsupp.single i 1) + t (Finsupp.single j 1)) := by
      rw [add_right_comm, ← add_nsmul, Nat.add_sub_cancel' hs', smul_neg, neg_add]
    rwa [hdeg] at h

/-- If `g j` and `ginv j` have degree `0`, so has the value of `T_i (K_j)`. -/
theorem lift_braidSubst_symbolK_mem_graded (hg : ∀ j, g j ∈ 𝒜 0) (hginv : ∀ j, ginv j ∈ 𝒜 0)
    (i j : I) :
    FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv)))
        (braidSubst k v C i (FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inl j))))) ∈ 𝒜 0 := by
  have h0 : braidSubst k v C i (FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inl j)))) =
      FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inl j))) *
        FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inl i))) ^ (-C.cartan i j).toNat *
        FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inr i))) ^ (C.cartan i j).toNat := by
    simp [braidSubst]
  rw [h0, map_mul, map_mul, map_pow, map_pow, FreeAlgebra.lift_ι_apply,
    FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
  have h := SetLike.mul_mem_graded (SetLike.mul_mem_graded (hg j)
    (SetLike.pow_mem_graded (-C.cartan i j).toNat (hg i)))
    (SetLike.pow_mem_graded (C.cartan i j).toNat (hginv i))
  rwa [smul_zero, smul_zero, add_zero, add_zero] at h

/-- If `g j` and `ginv j` have degree `0`, so has the value of `T_i (K_j⁻¹)`. -/
theorem lift_braidSubst_symbolKinv_mem_graded (hg : ∀ j, g j ∈ 𝒜 0)
    (hginv : ∀ j, ginv j ∈ 𝒜 0) (i j : I) :
    FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv)))
        (braidSubst k v C i (FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inr j))))) ∈ 𝒜 0 := by
  have h0 : braidSubst k v C i (FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inr j)))) =
      FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inr j))) *
        FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inr i))) ^ (-C.cartan i j).toNat *
        FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inl i))) ^ (C.cartan i j).toNat := by
    simp [braidSubst]
  rw [h0, map_mul, map_mul, map_pow, map_pow, FreeAlgebra.lift_ι_apply,
    FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
  have h := SetLike.mul_mem_graded (SetLike.mul_mem_graded (hginv j)
    (SetLike.pow_mem_graded (-C.cartan i j).toNat (hginv i)))
    (SetLike.pow_mem_graded (C.cartan i j).toNat (hg i))
  rwa [smul_zero, smul_zero, add_zero, add_zero] at h

/-- Iterated braid substitutions along a word `l` send the symbols of `E_j` and `F_j` to
elements whose values at homogeneous families are homogeneous of degrees `t (l α_j)` and
`-t (l α_j)`, where `l` acts on the root lattice by the product of its simple reflections. -/
theorem lift_foldr_braidSubst_mem_graded (l : List I) :
    ∀ (t : (I →₀ ℤ) →+ (I →₀ ℤ)) (e f g ginv : I → B),
      (∀ j, e j ∈ 𝒜 (t (Finsupp.single j 1))) → (∀ j, f j ∈ 𝒜 (-t (Finsupp.single j 1))) →
      (∀ j, g j ∈ 𝒜 0) → (∀ j, ginv j ∈ 𝒜 0) → ∀ j : I,
      FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv)))
          (l.foldr (fun i x => braidSubst k v C i x) (FreeAlgebra.ι k (Sum.inl j)))
        ∈ 𝒜 (t (C.wordProd l (Finsupp.single j 1))) ∧
      FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv)))
          (l.foldr (fun i x => braidSubst k v C i x) (FreeAlgebra.ι k (Sum.inr (Sum.inl j))))
        ∈ 𝒜 (-t (C.wordProd l (Finsupp.single j 1))) := by
  induction l with
  | nil =>
    intro t e f g ginv he hf _ _ j
    simpa using ⟨he j, hf j⟩
  | cons i l ih =>
    intro t e f g ginv he hf hg hginv j
    rw [List.foldr_cons, List.foldr_cons, lift_braidSubst_symbols, lift_braidSubst_symbols]
    exact ih (t.comp (C.rootLatticeReflection i)) _ _ _ _
      (fun j => lift_braidSubst_symbolE_mem_graded v C 𝒜 t e f g ginv he hf hg i j)
      (fun j => lift_braidSubst_symbolF_mem_graded v C 𝒜 t e f g ginv he hf hginv i j)
      (fun j => lift_braidSubst_symbolK_mem_graded v C 𝒜 e f g ginv hg hginv i j)
      (fun j => lift_braidSubst_symbolKinv_mem_graded v C 𝒜 e f g ginv hg hginv i j) j

/-- In an algebra with a family of submodules indexed by the root lattice and compatible with
products, in which `e j` has degree the simple root `α_j`, `f j` degree `-α_j` and `g j`,
`ginv j` degree `0`, the root vector `E_γ` at position `r` of any word is homogeneous of degree
the root `γ_r` of that position. -/
theorem rootVectorE_mem_graded (he : ∀ j, e j ∈ 𝒜 (Finsupp.single j 1))
    (hf : ∀ j, f j ∈ 𝒜 (-Finsupp.single j 1)) (hg : ∀ j, g j ∈ 𝒜 0)
    (hginv : ∀ j, ginv j ∈ 𝒜 0) (w : List I) (r : Fin w.length) :
    rootVectorE v C e f g ginv w r ∈ 𝒜 (C.wordRoot w r) :=
  (lift_foldr_braidSubst_mem_graded v C 𝒜 (w.take r) (AddMonoidHom.id _) e f g ginv he hf hg
    hginv (w.get r)).1

/-- Under the same hypotheses the root vector `F_γ` at position `r` is homogeneous of degree
`-γ_r`. -/
theorem rootVectorF_mem_graded (he : ∀ j, e j ∈ 𝒜 (Finsupp.single j 1))
    (hf : ∀ j, f j ∈ 𝒜 (-Finsupp.single j 1)) (hg : ∀ j, g j ∈ 𝒜 0)
    (hginv : ∀ j, ginv j ∈ 𝒜 0) (w : List I) (r : Fin w.length) :
    rootVectorF v C e f g ginv w r ∈ 𝒜 (-C.wordRoot w r) :=
  (lift_foldr_braidSubst_mem_graded v C 𝒜 (w.take r) (AddMonoidHom.id _) e f g ginv he hf hg
    hginv (w.get r)).2

end degrees

section commutator

variable {k : Type*} [CommRing k] {B : Type*} [Ring B] [Algebra k B] {M : Type*}
  [AddCommGroup M]

/-- The elements `x` of an algebra with `h * x - x * h = c μ • x`, for an element `h` and an
additive map `c` to the integers: the elements of weight `c μ` for the adjoint action of `h`. -/
def adWeight (k : Type*) [CommRing k] {B : Type*} [Ring B] [Algebra k B] {M : Type*}
    [AddCommGroup M] (h : B) (c : M →+ ℤ) (μ : M) : Submodule k B where
  carrier := {x | h * x - x * h = c μ • x}
  add_mem' := fun {x y} hx hy => by
    change h * (x + y) - (x + y) * h = c μ • (x + y)
    have hx' : h * x - x * h = c μ • x := hx
    have hy' : h * y - y * h = c μ • y := hy
    rw [mul_add, add_mul, add_sub_add_comm, hx', hy', smul_add]
  zero_mem' := by
    change h * 0 - 0 * h = c μ • (0 : B)
    rw [mul_zero, zero_mul, sub_zero, smul_zero]
  smul_mem' := fun a x hx => by
    change h * (a • x) - a • x * h = c μ • a • x
    have hx' : h * x - x * h = c μ • x := hx
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, hx', smul_comm]

theorem mem_adWeight {h : B} {c : M →+ ℤ} {μ : M} {x : B} :
    x ∈ adWeight k h c μ ↔ h * x - x * h = c μ • x :=
  Iff.rfl

instance adWeight.gradedMonoid (h : B) (c : M →+ ℤ) : SetLike.GradedMonoid (adWeight k h c) where
  one_mem := by
    rw [mem_adWeight, mul_one, one_mul, sub_self, map_zero, zero_smul]
  mul_mem := fun {μ ν x y} hx hy => by
    rw [mem_adWeight] at hx hy ⊢
    have h1 : h * (x * y) - x * y * h = (h * x - x * h) * y + x * (h * y - y * h) := by
      noncomm_ring
    rw [h1, hx, hy, map_add, add_smul, smul_mul_assoc, mul_smul_comm]

end commutator

namespace UhB

variable {I : Type*} [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k]
  (C : CartanDatum I) (t : k⟦X⟧)

/-- The weight of the root lattice under `H_i`: the additive map `μ ↦ ∑_j μ_j a_ij`. -/
noncomputable def cartanWeight (i : I) : (I →₀ ℤ) →+ ℤ :=
  Finsupp.liftAddHom fun j => AddMonoidHom.mulRight (C.cartan i j)

omit [DecidableEq I] in
theorem cartanWeight_single (i j : I) (n : ℤ) :
    cartanWeight C i (Finsupp.single j n) = n * C.cartan i j := by
  simp [cartanWeight]

/-- The root vector `E_r` of a word in `U_h(𝔤)`, for either choice of the elements in the place
of `K_j` and `K_j⁻¹` among the `K_j` and their inverses and for every braid parameter, has the
weight of its root under the `H_i`: `H_i E_r - E_r H_i = ⟨γ_r, α_i^∨⟩ • E_r`. -/
theorem H_mul_rootVectorE_sub (v : k⟦X⟧ˣ) (g ginv : I → UhB k C t)
    (hg : ∀ i j, Commute (H k C t i) (g j)) (hginv : ∀ i j, Commute (H k C t i) (ginv j))
    (w : List I) (r : Fin w.length) (i : I) :
    H k C t i * rootVectorE v C (E k C t) (F k C t) g ginv w r -
        rootVectorE v C (E k C t) (F k C t) g ginv w r * H k C t i =
      cartanWeight C i (C.wordRoot w r) • rootVectorE v C (E k C t) (F k C t) g ginv w r := by
  refine mem_adWeight.mp (rootVectorE_mem_graded v C
    (adWeight k⟦X⟧ (H k C t i) (cartanWeight C i)) _ _ _ _ (fun j => ?_) (fun j => ?_)
    (fun j => ?_) (fun j => ?_) w r)
  · rw [mem_adWeight, cartanWeight_single, one_mul, H_mul_E_sub]
  · rw [mem_adWeight, map_neg, cartanWeight_single, one_mul, H_mul_F_sub, neg_smul]
  · rw [mem_adWeight, map_zero, zero_smul, sub_eq_zero]
    exact (hg i j).eq
  · rw [mem_adWeight, map_zero, zero_smul, sub_eq_zero]
    exact (hginv i j).eq

/-- The root vector `F_r` of a word in `U_h(𝔤)` has the opposite weight:
`H_i F_r - F_r H_i = -⟨γ_r, α_i^∨⟩ • F_r`. -/
theorem H_mul_rootVectorF_sub (v : k⟦X⟧ˣ) (g ginv : I → UhB k C t)
    (hg : ∀ i j, Commute (H k C t i) (g j)) (hginv : ∀ i j, Commute (H k C t i) (ginv j))
    (w : List I) (r : Fin w.length) (i : I) :
    H k C t i * rootVectorF v C (E k C t) (F k C t) g ginv w r -
        rootVectorF v C (E k C t) (F k C t) g ginv w r * H k C t i =
      -(cartanWeight C i (C.wordRoot w r) • rootVectorF v C (E k C t) (F k C t) g ginv w r) := by
  have h := mem_adWeight.mp (rootVectorF_mem_graded v C
    (adWeight k⟦X⟧ (H k C t i) (cartanWeight C i)) (E k C t) (F k C t) g ginv (fun j => ?_)
    (fun j => ?_) (fun j => ?_) (fun j => ?_) w r)
  · rw [h, map_neg, neg_smul]
  · rw [mem_adWeight, cartanWeight_single, one_mul, H_mul_E_sub]
  · rw [mem_adWeight, map_neg, cartanWeight_single, one_mul, H_mul_F_sub, neg_smul]
  · rw [mem_adWeight, map_zero, zero_smul, sub_eq_zero]
    exact (hg i j).eq
  · rw [mem_adWeight, map_zero, zero_smul, sub_eq_zero]
    exact (hginv i j).eq

/-- The factor `R̃ = ∏_r exp_{p_r⁻²} ((p_r - p_r⁻¹) • E_r ⊗̂ F_r)` of the universal R-matrix of
`U_h(𝔤)` along any word commutes with `H_i ⊗̂ 1 + 1 ⊗̂ H_i`: each `E_r ⊗̂ F_r` has weight zero. -/
theorem rMatrix.quasi_mul_H (w : List I) (i : I) :
    rMatrix.quasi k C t w * (Hadic.tmul k (H k C t i) 1 + Hadic.tmul k 1 (H k C t i)) =
      (Hadic.tmul k (H k C t i) 1 + Hadic.tmul k 1 (H k C t i)) * rMatrix.quasi k C t w := by
  refine (Commute.list_prod_right _ _ fun y hy => ?_).eq.symm
  obtain ⟨r, rfl⟩ := (List.mem_ofFn' _ _).mp hy
  refine Hadic.commute_qExp k (Commute.smul_right ?_ _) _
  unfold posRootVectorInv negRootVectorInv
  have hg : ∀ i j, Commute (H k C t i) (((K k C t j)⁻¹ : (UhB k C t)ˣ) : UhB k C t) :=
    fun i j => (K_commute_H k C t j i).symm.units_inv_right
  have hginv : ∀ i j, Commute (H k C t i) ((K k C t j : (UhB k C t)ˣ) : UhB k C t) :=
    fun i j => (K_commute_H k C t j i).symm
  have hE := H_mul_rootVectorE_sub k C t (q k (-t)) _ _ hg hginv w r i
  have hF := H_mul_rootVectorF_sub k C t (q k (-t)) _ _ hg hginv w r i
  rw [sub_eq_iff_eq_add] at hE hF
  rw [← neg_smul] at hF
  rw [commute_iff_eq, add_mul, mul_add, Hadic.tmul_mul_tmul, Hadic.tmul_mul_tmul,
    Hadic.tmul_mul_tmul, Hadic.tmul_mul_tmul, one_mul, one_mul, mul_one, mul_one, hE, hF,
    Hadic.add_tmul, Hadic.tmul_add, ← Int.cast_smul_eq_zsmul k⟦X⟧, ← Int.cast_smul_eq_zsmul k⟦X⟧,
    Hadic.smul_tmul, Hadic.tmul_smul, Int.cast_neg, neg_smul]
  abel

end UhB

end QuantumGroup
