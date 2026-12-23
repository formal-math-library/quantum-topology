import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Algebra.DirectSum.Internal
import Canon.Lemmas.Soergel.Singular.TwoRoots

/-!
# Homogeneous polynomials in a root of degree two over a graded ring

A polynomial over a graded ring `R` in a variable of degree two is homogeneous of degree `d` when
its coefficient of `T ^ t` has degree `d - 2 t`.  Adjoining a root of a homogeneous monic
polynomial gives a graded ring, and the coefficient of `z ^ c` of an element of degree `d` has
degree `d - 2 c`.

## Main results

* `Soergel.Singular.rootCoeff_mem`: the degree of a coefficient after adjoining a root.
* `Soergel.Singular.IsHomogeneousPoly.divByMonic_X_sub_C`: dividing by `T - z` lowers the degree
  by two.
* `Soergel.Singular.aeval_mem`: evaluation at homogeneous elements respects weighted degrees.
-/

open Polynomial

noncomputable section

namespace Soergel.Singular

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R] (𝒜 : ℤ → Submodule k R)

/-- The coefficient of `T ^ t` has degree `d - 2 t`. -/
def IsHomogeneousPoly (d : ℤ) (F : R[X]) : Prop :=
  ∀ t : ℕ, F.coeff t ∈ 𝒜 (d - 2 * t)

variable {𝒜}

/-- A member of a piece is a member of an equal piece. -/
theorem mem_of_eq {a b : ℤ} {x : R} (h : x ∈ 𝒜 a) (e : a = b) : x ∈ 𝒜 b := e ▸ h

namespace IsHomogeneousPoly

/-- A sum of homogeneous polynomials is homogeneous. -/
theorem add {d : ℤ} {F G : R[X]} (hF : IsHomogeneousPoly 𝒜 d F)
    (hG : IsHomogeneousPoly 𝒜 d G) : IsHomogeneousPoly 𝒜 d (F + G) := fun t => by
  rw [coeff_add]
  exact add_mem (hF t) (hG t)

/-- A difference of homogeneous polynomials is homogeneous. -/
theorem sub {d : ℤ} {F G : R[X]} (hF : IsHomogeneousPoly 𝒜 d F)
    (hG : IsHomogeneousPoly 𝒜 d G) : IsHomogeneousPoly 𝒜 d (F - G) := fun t => by
  rw [coeff_sub]
  exact sub_mem (hF t) (hG t)

/-- A homogeneous constant. -/
theorem C_of_mem {d : ℤ} {r : R} (hr : r ∈ 𝒜 d) : IsHomogeneousPoly 𝒜 d (C r) := fun t => by
  rw [coeff_C]
  split_ifs with h
  · subst h
    simpa using hr
  · exact zero_mem _

/-- A monomial with coefficient one. -/
theorem X_pow [SetLike.GradedMonoid 𝒜] (n : ℕ) :
    IsHomogeneousPoly 𝒜 (2 * n) (X ^ n : R[X]) := fun t => by
  rw [coeff_X_pow]
  split_ifs with h
  · subst h
    simpa using SetLike.GradedOne.one_mem
  · exact zero_mem _

/-- A product of homogeneous polynomials is homogeneous. -/
theorem mul [SetLike.GradedMonoid 𝒜] {d e : ℤ} {F G : R[X]} (hF : IsHomogeneousPoly 𝒜 d F)
    (hG : IsHomogeneousPoly 𝒜 e G) : IsHomogeneousPoly 𝒜 (d + e) (F * G) := fun t => by
  rw [coeff_mul]
  refine Submodule.sum_mem _ fun x hx => mem_of_eq (SetLike.GradedMul.mul_mem (hF _) (hG _)) ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [← hx]
  push_cast
  ring

/-- The difference `T - z` for `z` of degree two. -/
theorem X_sub_C [SetLike.GradedMonoid 𝒜] {z : R} (hz : z ∈ 𝒜 2) :
    IsHomogeneousPoly 𝒜 2 (X - C z) :=
  (show IsHomogeneousPoly 𝒜 2 (X : R[X]) by simpa using X_pow (𝒜 := 𝒜) 1).sub (C_of_mem hz)

/-- Dividing by `T - z` lowers the degree by two. -/
theorem divByMonic_X_sub_C [SetLike.GradedMonoid 𝒜] {d : ℤ} {F : R[X]} {z : R}
    (hF : IsHomogeneousPoly 𝒜 d F) (hz : z ∈ 𝒜 2) :
    IsHomogeneousPoly 𝒜 (d - 2) (F /ₘ (X - C z)) := fun t => by
  rw [coeff_divByMonic_X_sub_C]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [Finset.mem_Icc] at hi
  have hpow := SetLike.pow_mem_graded (A := 𝒜) (i - (t + 1)) hz
  refine mem_of_eq (SetLike.GradedMul.mul_mem hpow (hF i)) ?_
  rw [nsmul_eq_mul, Nat.cast_sub hi.1]
  push_cast
  ring

/-- The value at an element of degree two. -/
theorem eval_mem [SetLike.GradedMonoid 𝒜] {d : ℤ} {F : R[X]} {z : R}
    (hF : IsHomogeneousPoly 𝒜 d F) (hz : z ∈ 𝒜 2) : F.eval z ∈ 𝒜 d := by
  rw [eval_eq_sum_range]
  refine Submodule.sum_mem _ fun i _ => ?_
  refine mem_of_eq (SetLike.GradedMul.mul_mem (hF i) (SetLike.pow_mem_graded (A := 𝒜) i hz)) ?_
  rw [nsmul_eq_mul]
  ring

/-- An additive ring map that respects the degrees keeps homogeneity. -/
theorem map {S : Type*} [CommRing S] [Algebra k S] {ℬ : ℤ → Submodule k S} {φ : R →+* S}
    {d : ℤ} {F : R[X]} (hF : IsHomogeneousPoly 𝒜 d F)
    (hφ : ∀ a, ∀ r ∈ 𝒜 a, φ r ∈ ℬ a) : IsHomogeneousPoly ℬ d (F.map φ) := fun t => by
  rw [coeff_map]
  exact hφ _ _ (hF t)

/-- Remainders by a homogeneous monic polynomial of powers of the variable are homogeneous. -/
theorem X_pow_modByMonic [SetLike.GradedMonoid 𝒜] {P : R[X]} (hP : P.Monic)
    (hPhom : IsHomogeneousPoly 𝒜 (2 * P.natDegree) P) (t : ℕ) :
    IsHomogeneousPoly 𝒜 (2 * t) (X ^ t %ₘ P) := by
  rcases subsingleton_or_nontrivial R with hs | hs
  · intro s
    rw [Subsingleton.elim ((X ^ t %ₘ P).coeff s) 0]
    exact zero_mem _
  induction t with
  | zero =>
    rcases Nat.eq_zero_or_pos P.natDegree with h | h
    · rw [hP.natDegree_eq_zero.mp h, modByMonic_one]
      exact fun _ => by simp
    · rw [pow_zero, (modByMonic_eq_self_iff hP).mpr]
      · simpa using X_pow (𝒜 := 𝒜) 0
      · rw [degree_one, degree_eq_natDegree hP.ne_zero]
        exact_mod_cast h
  | succ t ih =>
    rcases eq_or_ne P 1 with rfl | hP1
    · rw [modByMonic_one]
      exact fun _ => by simp
    set r := X ^ t %ₘ P
    have h1 : X ^ (t + 1) %ₘ P = (X * r) %ₘ P := by
      have hr : r %ₘ P = r := by
        rw [modByMonic_eq_self_iff hP]
        exact degree_modByMonic_lt _ hP
      rw [pow_succ', mul_modByMonic, mul_modByMonic X r, hr]
    have hlt : r.natDegree < P.natDegree := natDegree_modByMonic_lt _ hP hP1
    have hdiv := div_modByMonic_unique (f := X * r) (C (r.coeff (P.natDegree - 1)))
      (X * r - C (r.coeff (P.natDegree - 1)) * P) hP ⟨by ring, ?_⟩
    · rw [h1, hdiv.2]
      have hXr : IsHomogeneousPoly 𝒜 (2 * ((t + 1 : ℕ) : ℤ)) (X * r) := by
        have := (by simpa using X_pow (𝒜 := 𝒜) 1 : IsHomogeneousPoly 𝒜 2 (X : R[X])).mul ih
        convert this using 1
        push_cast
        ring
      refine hXr.sub ?_
      have := (C_of_mem (ih (P.natDegree - 1))).mul hPhom
      convert this using 1
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    · rw [degree_eq_natDegree hP.ne_zero, degree_lt_iff_coeff_zero]
      intro m hm
      obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rcases eq_or_lt_of_le hm with he | hlt'
      · rw [coeff_sub, coeff_X_mul, coeff_C_mul,
          show P.natDegree - 1 = m by omega, ← he, hP.coeff_natDegree, mul_one, sub_self]
      · rw [coeff_sub, coeff_X_mul, coeff_C_mul, coeff_eq_zero_of_natDegree_lt (p := r) (n := m)
          (by omega), coeff_eq_zero_of_natDegree_lt (p := P) (n := m + 1) (by omega), mul_zero,
          sub_zero]

end IsHomogeneousPoly

variable (𝒜) in
/-- The part of degree `d` of `R[z]/(P z)`: the combinations of `r z ^ t` with `r` of degree
`d - 2 t`. -/
def rootPiece (P : R[X]) (d : ℤ) : Submodule k (AdjoinRoot P) :=
  Submodule.span k {x | ∃ (t : ℕ) (r : R), r ∈ 𝒜 (d - 2 * t) ∧
    algebraMap R (AdjoinRoot P) r * AdjoinRoot.root P ^ t = x}

/-- The products `r z ^ t` are in their degree. -/
theorem algebraMap_mul_root_pow_mem (P : R[X]) {d e : ℤ} {r : R} (hr : r ∈ 𝒜 d) (t : ℕ)
    (h : d + 2 * t = e) :
    algebraMap R (AdjoinRoot P) r * AdjoinRoot.root P ^ t ∈ rootPiece 𝒜 P e :=
  Submodule.subset_span ⟨t, r, mem_of_eq hr (by omega), rfl⟩

/-- Scalars keep their degree. -/
theorem algebraMap_mem_rootPiece (P : R[X]) {d : ℤ} {r : R} (hr : r ∈ 𝒜 d) :
    algebraMap R (AdjoinRoot P) r ∈ rootPiece 𝒜 P d := by
  simpa using algebraMap_mul_root_pow_mem P hr 0 (e := d) (by simp)

/-- The root has degree two. -/
theorem root_mem_rootPiece [SetLike.GradedMonoid 𝒜] (P : R[X]) :
    AdjoinRoot.root P ∈ rootPiece 𝒜 P 2 := by
  simpa using algebraMap_mul_root_pow_mem P (SetLike.GradedOne.one_mem (A := 𝒜)) 1 (e := 2)
    (by simp)

instance gradedMonoid_rootPiece [SetLike.GradedMonoid 𝒜] (P : R[X]) :
    SetLike.GradedMonoid (rootPiece 𝒜 P) where
  one_mem := by
    simpa using algebraMap_mem_rootPiece P (SetLike.GradedOne.one_mem (A := 𝒜))
  mul_mem := by
    intro i j x y hx hy
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨t, r, hr, rfl⟩ := hx
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨u, s, hs, rfl⟩ := hy
        have := algebraMap_mul_root_pow_mem P (SetLike.GradedMul.mul_mem hr hs) (t + u)
          (e := i + j) (by push_cast; ring)
        rw [map_mul, pow_add] at this
        rwa [mul_mul_mul_comm]
      | zero => simp
      | add y y' _ _ h h' => rw [mul_add]; exact add_mem h h'
      | smul c y _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h
    | zero => simp
    | add x x' _ _ h h' => rw [add_mul]; exact add_mem h h'
    | smul c x _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h

/-- The coefficient of `z ^ c` of an element of degree `d` has degree `d - 2 c`. -/
theorem rootCoeff_mem [SetLike.GradedMonoid 𝒜] {P : R[X]} (hP : P.Monic)
    (hPhom : IsHomogeneousPoly 𝒜 (2 * P.natDegree) P) {d : ℤ} {c : ℕ} {x : AdjoinRoot P}
    (hx : x ∈ rootPiece 𝒜 P d) : RootCoefficient.rootCoeff hP c x ∈ 𝒜 (d - 2 * c) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨t, r, hr, rfl⟩ := hx
    rw [RootCoefficient.rootCoeff_algebraMap_mul, ← AdjoinRoot.mk_X, ← map_pow,
      RootCoefficient.rootCoeff_mk]
    exact mem_of_eq (SetLike.GradedMul.mul_mem hr
      (IsHomogeneousPoly.X_pow_modByMonic hP hPhom t c)) (by ring)
  | zero => simp
  | add x y _ _ h h' => rw [map_add]; exact add_mem h h'
  | smul a x _ h => rw [LinearMap.map_smul_of_tower]; exact Submodule.smul_mem _ a h

/-- Evaluation at elements of the degrees of the variables respects weighted degrees. -/
theorem aeval_mem [SetLike.GradedMonoid 𝒜] {σ : Type*} {w : σ → ℤ} {g : σ → R}
    (hg : ∀ i, g i ∈ 𝒜 (w i)) {a : ℤ} {f : MvPolynomial σ k}
    (hf : MvPolynomial.IsWeightedHomogeneous w f a) : MvPolynomial.aeval g f ∈ 𝒜 a := by
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  rw [MvPolynomial.aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  have ha : Finsupp.weight w m = a := hf (MvPolynomial.mem_support_iff.mp hm)
  refine mem_of_eq (SetLike.prod_pow_mem_graded 𝒜 w g m (fun i _ => hg i)) ?_
  rw [← ha, Finsupp.weight_apply, Finsupp.sum]

end Soergel.Singular
