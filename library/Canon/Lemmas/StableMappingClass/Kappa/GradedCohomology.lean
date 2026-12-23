/-
The cohomology of a group with trivial ring coefficients as a graded algebra.
-/
import Canon.Lemmas.EilenbergMacLane.Comparison
import Canon.Lemmas.GroupCohomology.TrivialCup.Reversal
import Mathlib.Algebra.DirectSum.Algebra
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# The graded algebra of the cohomology of a group

The cup product makes the direct sum of the groups `H^n(G, k)` an algebra over `k`.  Reversal of
cochains shows that the classes of even degree are central, so polynomials can be evaluated at
families of classes of even degree.

## Main definitions

* `StableMappingClass.Graded k G`: the family of the groups `H^n(G, k)`, a graded algebra.
* `StableMappingClass.Graded.evenEval`: evaluation of polynomials at classes of even degree.

## Main results

* `StableMappingClass.Graded.mk_π_eq`: equality of classes of cocycles in equal degrees.
* `StableMappingClass.Graded.of_mem_center`: classes of even degree are central.
* `StableMappingClass.Graded.exists_evenHom`: the homomorphism of graded rings defined by classes of
  even degree.
-/

universe u

open CategoryTheory DirectSum EilenbergMacLane groupCohomology

noncomputable section

namespace StableMappingClass

variable (k G : Type u) [CommRing k] [Group G]

/-- The groups of cohomology with trivial coefficients in `k`, as a family over the degrees. -/
def Graded (n : ℕ) : Type u := groupCohomology (Rep.trivial k G k) n

namespace Graded

instance (n : ℕ) : AddCommGroup (Graded k G n) :=
  inferInstanceAs (AddCommGroup (groupCohomology (Rep.trivial k G k) n))

instance (n : ℕ) : Module k (Graded k G n) :=
  inferInstanceAs (Module k (groupCohomology (Rep.trivial k G k) n))

variable {k G}

/-- A class as an element of the family. -/
def cls {n : ℕ} : groupCohomology (Rep.trivial k G k) n →ₗ[k] Graded k G n := LinearMap.id

/-- The class of a cocycle as a homogeneous element. -/
def mkπ {n : ℕ} (z : cocycles (Rep.trivial k G k) n) : GradedMonoid (Graded k G) :=
  GradedMonoid.mk n (π (Rep.trivial k G k) n z)

/-- Cocycles with the same values in equal degrees have the same class. -/
theorem mk_π_eq {m n : ℕ} (h : m = n) (z : cocycles (Rep.trivial k G k) m)
    (w : cocycles (Rep.trivial k G k) n)
    (hw : ∀ x : Fin n → G, iCocycles (Rep.trivial k G k) n w x =
      iCocycles (Rep.trivial k G k) m z (x ∘ Fin.cast h)) : mkπ z = mkπ w := by
  subst h
  rw [(ModuleCat.mono_iff_injective (iCocycles _ m)).1 inferInstance
    (funext fun x => hw x : iCocycles (Rep.trivial k G k) m w = iCocycles _ m z)]

instance : GradedMonoid.GMul (Graded k G) where
  mul {i j} a b := (trivialCup i j a b : groupCohomology (Rep.trivial k G k) (i + j))

instance : GradedMonoid.GOne (Graded k G) where
  one := π (Rep.trivial k G k) 0 (cocyclesMk (A := Rep.trivial k G k) (fun _ => (1 : k))
    (TrivialCup.d_const k G 1))

/-- The product of the classes of two cocycles. -/
theorem mkπ_mul {p q : ℕ} (z : cocycles (Rep.trivial k G k) p)
    (w : cocycles (Rep.trivial k G k) q) : mkπ z * mkπ w = mkπ (cocycleMul z w) :=
  congrArg (GradedMonoid.mk (A := Graded k G) (p + q)) (trivialCup_π_cocycles z w)

/-- The values of a product of cocycles, on the first and on the last arguments. -/
theorem cocycleMul_values {p q : ℕ} (z : cocycles (Rep.trivial k G k) p)
    (w : cocycles (Rep.trivial k G k) q) (x : Fin (p + q) → G) :
    iCocycles _ (p + q) (cocycleMul z w) x =
      iCocycles (Rep.trivial k G k) p z (fun i => x ⟨i, by omega⟩) *
        iCocycles (Rep.trivial k G k) q w (fun i => x ⟨p + i, by omega⟩) :=
  congrFun (iCocycles_cocycleMul z w) x

/-- Every homogeneous element is the class of a cocycle. -/
theorem exists_mkπ (a : GradedMonoid (Graded k G)) :
    ∃ (n : ℕ) (z : cocycles (Rep.trivial k G k) n), a = mkπ z := by
  obtain ⟨n, a⟩ := a
  change groupCohomology (Rep.trivial k G k) n at a
  induction a using groupCohomology_induction_on with
  | h z => exact ⟨n, z, rfl⟩

instance : GradedMonoid.GMonoid (Graded k G) where
  one_mul a := by
    obtain ⟨n, z, rfl⟩ := exists_mkπ a
    change mkπ (cocyclesMk (A := Rep.trivial k G k) (fun _ => (1 : k))
      (TrivialCup.d_const k G 1)) * mkπ z = mkπ z
    rw [mkπ_mul]
    refine mk_π_eq (zero_add n) _ _ fun x => ?_
    rw [iCocycles_cocycleMul, TrivialCup.mulAt, iCocycles_mk]
    refine ((one_mul _).trans (congrArg _ (funext fun i => ?_))).symm
    exact congrArg x (Fin.ext (by simp))
  mul_one a := by
    obtain ⟨p, a⟩ := a
    exact congrArg (GradedMonoid.mk (A := Graded k G) p) (trivialCup_π_const a)
  mul_assoc a b c := by
    obtain ⟨p, z, rfl⟩ := exists_mkπ a
    obtain ⟨q, w, rfl⟩ := exists_mkπ b
    obtain ⟨r, v, rfl⟩ := exists_mkπ c
    simp only [mkπ_mul]
    refine mk_π_eq (add_assoc p q r) _ _ fun x => ?_
    rw [cocycleMul_values, cocycleMul_values, cocycleMul_values, cocycleMul_values, mul_assoc]
    refine congrArg₂ (· * ·) rfl (congrArg₂ (· * ·) rfl (congrArg _ (funext fun i => ?_)))
    exact congrArg x (Fin.ext (by simp; omega))

instance : DirectSum.GRing (Graded k G) where
  mul_zero {i j} a := (trivialCup i j a).map_zero
  zero_mul {i j} b := LinearMap.map_zero₂ (trivialCup i j) b
  mul_add {i j} a b c := (trivialCup i j a).map_add b c
  add_mul {i j} a b c := LinearMap.map_add₂ (trivialCup i j) a b c
  natCast n := n • GradedMonoid.GOne.one
  natCast_zero := zero_nsmul _
  natCast_succ n := succ_nsmul _ n
  intCast n := n • GradedMonoid.GOne.one
  intCast_ofNat n := natCast_zsmul _ n
  intCast_negSucc_ofNat n := negSucc_zsmul _ n

/-- The scalars in degree zero. -/
def scalar : k →+ Graded k G 0 where
  toFun r := r • GradedMonoid.GOne.one
  map_zero' := zero_smul k _
  map_add' r s := add_smul r s _

/-- Multiplication by a scalar on the left. -/
theorem mk_scalar_mul (r : k) (x : GradedMonoid (Graded k G)) :
    GradedMonoid.mk 0 (scalar r) * x = r • x := by
  obtain ⟨n, z, rfl⟩ := exists_mkπ x
  have h : GradedMonoid.mk 0 (scalar (G := G) r) = mkπ (r • cocyclesMk (A := Rep.trivial k G k)
      (fun _ => (1 : k)) (TrivialCup.d_const k G 1)) :=
    congrArg (GradedMonoid.mk (A := Graded k G) 0) ((map_smul (π _ 0).hom r _).symm)
  have h' : r • mkπ z = mkπ (r • z) :=
    congrArg (GradedMonoid.mk (A := Graded k G) n) ((map_smul (π _ n).hom r z).symm)
  rw [h, h', mkπ_mul]
  refine mk_π_eq (zero_add n) _ _ fun x => ?_
  rw [map_smul, iCocycles_cocycleMul, map_smul, iCocycles_mk, TrivialCup.mulAt]
  simp only [Pi.smul_apply, smul_eq_mul, mul_one]
  exact congrArg (fun t => r * iCocycles (Rep.trivial k G k) n z t)
    (funext fun i => congrArg x (Fin.ext (by simp)))

/-- Multiplication by a scalar on the right. -/
theorem mul_mk_scalar (r : k) (x : GradedMonoid (Graded k G)) :
    x * GradedMonoid.mk 0 (scalar r) = r • x := by
  obtain ⟨n, a⟩ := x
  exact congrArg (GradedMonoid.mk (A := Graded k G) n)
    (((trivialCup n 0 a).map_smul r _).trans (congrArg (r • ·) (trivialCup_π_const a)))

instance : DirectSum.GAlgebra k (Graded k G) where
  toFun := scalar
  map_one := one_smul k _
  map_mul r s := by
    rw [show GradedMonoid.mk (0 + 0) (GradedMonoid.GMul.mul (scalar (G := G) r) (scalar s)) =
      GradedMonoid.mk 0 (scalar r) * GradedMonoid.mk 0 (scalar s) from rfl, mk_scalar_mul]
    exact congrArg (GradedMonoid.mk (A := Graded k G) 0) (mul_smul r s _)
  commutes r x := (mk_scalar_mul r x).trans (mul_mk_scalar r x).symm
  smul_def r x := (mk_scalar_mul r x).symm

/-- A cocycle has the class of its reversal. -/
theorem exists_mkπ_reverse {n : ℕ} (z : cocycles (Rep.trivial k G k) n) :
    ∃ z' : cocycles (Rep.trivial k G k) n, mkπ z' = mkπ z ∧
      iCocycles _ n z' = TrivialCup.reverse n (iCocycles (Rep.trivial k G k) n z) := by
  cases n with
  | zero => exact ⟨z, rfl, (TrivialCup.reverse_zero _).symm⟩
  | succ n =>
    obtain ⟨h, hh⟩ := TrivialCup.exists_d_eq_reverse_sub (TrivialCup.d_iCocycles z)
    let b := toCocycles (Rep.trivial k G k) n (n + 1) h
    have hb : π (Rep.trivial k G k) (n + 1) b = 0 := ConcreteCategory.congr_hom
      ((inhomogeneousCochains (Rep.trivial k G k)).toCycles_comp_homologyπ n (n + 1)) h
    refine ⟨z + b, congrArg (GradedMonoid.mk (A := Graded k G) (n + 1)) ?_, funext fun x => ?_⟩
    · exact ((π _ (n + 1)).hom.map_add z b).trans (by rw [hb]; exact add_zero _)
    · rw [map_add, iCocycles_toCocycles, inhomogeneousCochains.d_def]
      exact (congrArg (iCocycles (Rep.trivial k G k) (n + 1) z x + ·) (hh x)).trans
        (add_sub_cancel _ _)

/-- **Classes of even degree commute with all classes.** -/
theorem mk_commute {p : ℕ} (hp : Even p) (a : Graded k G p) (x : GradedMonoid (Graded k G)) :
    Commute (GradedMonoid.mk p a) x := by
  obtain ⟨q, w, rfl⟩ := exists_mkπ x
  change groupCohomology (Rep.trivial k G k) p at a
  induction a using groupCohomology_induction_on with
  | h z =>
    change mkπ z * mkπ w = mkπ w * mkπ z
    obtain ⟨z', hz, hz'⟩ := exists_mkπ_reverse z
    obtain ⟨w', hw, hw'⟩ := exists_mkπ_reverse w
    obtain ⟨t, ht, ht'⟩ := exists_mkπ_reverse (cocycleMul w z)
    rw [← hz, ← hw, mkπ_mul, hz, hw, mkπ_mul, ← ht]
    refine mk_π_eq (add_comm p q) _ _ fun x => ?_
    rw [ht', iCocycles_cocycleMul, iCocycles_cocycleMul, hz', hw',
      congrFun (TrivialCup.reverse_mulAt rfl _ _) x, (hp.mul_left q).neg_one_pow, one_smul]
    rfl

/-- The homogeneous elements of even degree are central. -/
theorem of_mem_center {p : ℕ} (hp : Even p) (a : Graded k G p) :
    of (Graded k G) p a ∈ Subalgebra.center k (⨁ n, Graded k G n) := by
  rw [Subalgebra.mem_center_iff]
  intro b
  induction b using DirectSum.induction_on with
  | zero => simp
  | of q c =>
    rw [of_mul_of, of_mul_of]
    exact of_eq_of_gradedMonoid_eq (mk_commute hp a (GradedMonoid.mk q c)).symm
  | add b c hb hc => simp [add_mul, mul_add, hb, hc]

/-- The classes of a family of even degree as central elements. -/
def central {σ : Type*} {w : σ → ℕ}
    (κ : (j : σ) → groupCohomology (Rep.trivial k G k) (2 * w j)) (j : σ) :
    Subalgebra.center k (⨁ n, Graded k G n) :=
  ⟨of (Graded k G) (2 * w j) (cls (κ j)), of_mem_center (even_two_mul _) _⟩

/-- **Evaluation of polynomials at classes of even degree.** -/
def evenEval {σ : Type*} {w : σ → ℕ}
    (κ : (j : σ) → groupCohomology (Rep.trivial k G k) (2 * w j)) :
    MvPolynomial σ k →ₐ[k] ⨁ n, Graded k G n :=
  (Subalgebra.center k _).val.comp (MvPolynomial.aeval (central κ))

section evenEval

open MvPolynomial

variable {σ : Type*} {w : σ → ℕ} (κ : (j : σ) → groupCohomology (Rep.trivial k G k) (2 * w j))

/-- The value at a variable. -/
theorem evenEval_X (j : σ) : evenEval κ (X j) = of (Graded k G) (2 * w j) (cls (κ j)) := by
  simp [evenEval, central]

/-- The value at a monomial is homogeneous, of the weight of the monomial. -/
theorem exists_evenEval_monomial (ν : σ →₀ ℕ) (c : k) {d : ℕ}
    (hd : Finsupp.weight (fun j => 2 * w j) ν = d) :
    ∃ a, evenEval κ (monomial ν c) = of (Graded k G) d a := by
  subst hd
  induction ν using Finsupp.induction generalizing c with
  | zero =>
    rw [map_zero]
    refine ⟨c • GradedMonoid.GOne.one, ?_⟩
    rw [monomial_zero', ← algebraMap_eq, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
      DirectSum.one_def]
    exact (map_smul (lof k ℕ (Graded k G) 0) c _).symm
  | single_add j e ν hj he ih =>
    obtain ⟨a, ha⟩ := ih c
    rw [monomial_single_add, map_mul, map_pow, evenEval_X, ha, ofPow, of_mul_of, map_add,
      Finsupp.weight_single]
    exact ⟨_, rfl⟩

/-- **A homogeneous polynomial has a homogeneous value.** -/
theorem of_component_evenEval {p : MvPolynomial σ k} {d : ℕ}
    (hp : IsWeightedHomogeneous (fun j => 2 * w j) p d) :
    of (Graded k G) d (component k ℕ (Graded k G) d (evenEval κ p)) = evenEval κ p := by
  classical
  conv_rhs => rw [p.as_sum, map_sum]
  conv_lhs => rw [p.as_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun ν hν => ?_
  obtain ⟨a, ha⟩ := exists_evenEval_monomial κ ν (coeff ν p) (hp (mem_support_iff.1 hν))
  rw [ha]
  exact congrArg (of (Graded k G) d) (component.lof_self k d _)

/-- **The homomorphism of graded rings defined by classes of even degree**, given by its
components on the homogeneous polynomials. -/
theorem exists_evenHom :
    ∃ Φ : (d : ℕ) → weightedHomogeneousSubmodule k (fun j => 2 * w j) d →ₗ[k]
        groupCohomology (Rep.trivial k G k) d,
      (∀ (p : ℕ) (a : groupCohomology (Rep.trivial k G k) p),
          trivialCup p 0 a (Φ 0 ⟨1, isWeightedHomogeneous_one k _⟩) = a) ∧
        (∀ j, Φ (2 * w j) ⟨X j, isWeightedHomogeneous_X k (fun j => 2 * w j) j⟩ = κ j) ∧
        (∀ (m n : ℕ) (p : weightedHomogeneousSubmodule k (fun j => 2 * w j) m)
            (q : weightedHomogeneousSubmodule k (fun j => 2 * w j) n),
          Φ (m + n) ⟨(p : MvPolynomial σ k) * q, IsWeightedHomogeneous.mul p.2 q.2⟩ =
            trivialCup m n (Φ m p) (Φ n q)) ∧
        ∀ (d : ℕ) (p : weightedHomogeneousSubmodule k (fun j => 2 * w j) d),
          evenEval κ (p : MvPolynomial σ k) = of (Graded k G) d (Φ d p) := by
  refine ⟨fun d => (component k ℕ (Graded k G) d).comp
      ((evenEval κ).toLinearMap.comp (Submodule.subtype _)),
    fun p a => ?_, fun j => ?_, fun m n p q => ?_, fun d p => (of_component_evenEval κ p.2).symm⟩
  · refine Eq.trans ?_ (trivialCup_π_const a)
    refine congrArg (trivialCup p 0 a) ?_
    change component k ℕ (Graded k G) 0 (evenEval κ 1) = _
    rw [map_one, DirectSum.one_def]
    exact component.lof_self k 0 _
  · change component k ℕ (Graded k G) (2 * w j) (evenEval κ (X j)) = _
    rw [evenEval_X]
    exact component.lof_self k _ _
  · change component k ℕ (Graded k G) (m + n) (evenEval κ (p.1 * q.1)) = _
    rw [map_mul, ← of_component_evenEval κ p.2, ← of_component_evenEval κ q.2, of_mul_of]
    exact component.lof_self k _ _

end evenEval

end Graded

end StableMappingClass
