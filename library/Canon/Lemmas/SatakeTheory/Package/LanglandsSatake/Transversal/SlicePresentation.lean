import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Transversal.SliceSpan
import Mathlib.Tactic.Clean

/-!
# Presentations by the relations of a slice

On a chart that is a product of an orbit and a slice let sections `s` killed by the derivatives
along the orbit generate a module with the presentation over the slice of generators `m₀`. Then
the relations among the `s` over all operators are generated, modulo the derivatives along the
orbit, by those of the `m₀`, and so are those among their restrictions to a basic open.

## Main results

* `LanglandsSatake.Transversal.mem_span_relations`: the presentation on the chart.
* `LanglandsSatake.Transversal.mem_span_relations_restrict`: the presentation on a basic open.
-/

attribute [local instance low] Pi.nonAssocSemiring Pi.nonAssocRing

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry Opposite ClassicalLanglands
  SatakePackage.ClassicalLanglands Semipurity SatakePackage.Semipurity

namespace SatakePackage.LanglandsSatake.Transversal

open _root_.LanglandsSatake.Transversal

attribute [local instance] sectionsAlgebra opRing

attribute [local instance low] SubmonoidClass.instPow OneMemClass.one ZeroMemClass.zero
  AddSubgroupClass.sub

/-- The kernel of a map out of a module on which a triangular family acts locally nilpotently is
spanned by its killed vectors. -/
theorem mem_span_killed {k R D N N' : Type*} [Field k] [CharZero k] [CommRing R] [Algebra k R]
    [Ring D] [Algebra k D] [AddCommGroup N] [Module D N] [AddCommGroup N'] [Module D N']
    {ψ : R →+* D} {d : ℕ} {v : Fin d → D} {θ : Fin d → Derivation k R R} {z : Fin d → R}
    (hk : ∀ c, ψ (algebraMap k R c) = algebraMap k D c)
    (hv : ∀ a f, v a * ψ f = ψ f * v a + ψ (θ a f))
    (hbr : ∀ a b, a < b → v b * v a - v a * v b ∈ Submodule.span k (v '' Set.Ioi a))
    (hz : ∀ a, θ a (z a) = 1) (hz' : ∀ a b, b < a → θ a (z b) = 0)
    (hnil : ∀ a, ∀ m : N, ∃ n : ℕ, v a ^ n • m = 0) (φ : N →ₗ[D] N') (T : Set N)
    (hT : ∀ h, (∀ a, v a • h = 0) → φ h = 0 → h ∈ T) {m : N} (hm : φ m = 0) :
    m ∈ Submodule.span D T := by
  have hclosure := mem_closure_smul_killed (k := k) (N := LinearMap.ker φ) (ψ := ψ) hk hv hbr hz
    hz' (fun a x => (hnil a x).imp fun n hn => Subtype.ext hn) ⟨m, hm⟩
  suffices h : ∀ x : LinearMap.ker φ, x ∈ AddSubgroup.closure {x : LinearMap.ker φ |
      ∃ (f : R) (h : LinearMap.ker φ), (∀ a, v a • h = 0) ∧ ψ f • h = x} →
      (x : N) ∈ Submodule.span D T from h _ hclosure
  intro x hx
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨f, h, hh, rfl⟩ := hx
    exact Submodule.smul_mem _ (ψ f)
      (Submodule.subset_span (hT h (fun a => congrArg Subtype.val (hh a)) h.2))
  | zero => exact zero_mem _
  | add x y _ _ h h' => exact add_mem h h'
  | neg x _ h => exact neg_mem h

/-- A map of rings respects spans of classes of vectors modulo left ideals of families. -/
theorem mk_map_mem_span {D D' : Type u} [Ring D] [Ring D'] (f : D →+* D') {d r : ℕ}
    {v : Fin d → D} {v' : Fin d → D'} (hv : ∀ a, v' a = f (v a)) {ι : Type*} (P : ι → Fin r → D)
    {x : Fin r → D} (t : D') {y : Fin r → D'} (hy : ∀ a, y a = t * f (x a))
    (hx : (fun a => (Submodule.Quotient.mk (x a) : orbitQuotient v)) ∈ Submodule.span D
      (Set.range fun i a => (Submodule.Quotient.mk (P i a) : orbitQuotient v))) :
    (fun a => (Submodule.Quotient.mk (y a) : orbitQuotient v')) ∈ Submodule.span D'
      (Set.range fun i a => (Submodule.Quotient.mk (f (P i a)) : orbitQuotient v')) := by
  classical
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hx
  suffices h : (fun a => (Submodule.Quotient.mk (f (x a)) : orbitQuotient v')) =
      ∑ i ∈ c.support, f (c i) • fun a => (Submodule.Quotient.mk (f (P i a)) : orbitQuotient v') by
    rw [show (fun a => (Submodule.Quotient.mk (y a) : orbitQuotient v')) =
      t • fun a => (Submodule.Quotient.mk (f (x a)) : orbitQuotient v') from funext fun a => by
        rw [hy, Pi.smul_apply, ← Submodule.Quotient.mk_smul, smul_eq_mul], h]
    exact Submodule.smul_mem _ t
      (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  funext a
  have ha : x a - ∑ i ∈ c.support, c i * P i a ∈ Submodule.span D (Set.range v) := by
    refine (Submodule.Quotient.eq _).1 ((congrFun hc a).symm.trans ?_)
    rw [Finsupp.sum, Finset.sum_apply, ← Submodule.mkQ_apply, map_sum]
    rfl
  obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ha
  rw [Finset.sum_apply]
  refine Eq.trans ?_ (map_sum (Submodule.mkQ _) (fun i => f (c i) * f (P i a)) c.support)
  refine (Submodule.Quotient.eq _).2 ?_
  simp only [← map_mul, ← map_sum, ← map_sub, ← hb, smul_eq_mul]
  rw [map_sum]
  refine sum_mem fun l _ => ?_
  rw [map_mul, ← hv]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)

/-- A relation multiplied on the left is a relation. -/
theorem sum_mul_smul_eq_zero {D N : Type*} [Ring D] [AddCommGroup N] [Module D N] {r : ℕ} (c : D)
    {q y : Fin r → D} {m : Fin r → N} (hq : ∀ a, q a = c * y a) (hy : ∑ a, y a • m a = 0) :
    ∑ a, q a • m a = 0 := by
  simp only [hq, mul_smul, ← Finset.smul_sum, hy, smul_zero]

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {U : X.left.Opens} (hU : IsAffineOpen U) {d p : ℕ}
  (e : MvPolynomial (Fin d ⊕ Fin p) k ≃ₐ[k] Γ(X.left, U))
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)} {r : ℕ}
  {s : Fin r → sectionsModule X M U}
  (hkill : ∀ a i, (sliceField e hU (Sum.inl a)).1 • s i = 0)
  {M₀ : Type u} [AddCommGroup M₀] [Module (WeylAlgebra k (Fin p)) M₀] {m₀ : Fin r → M₀}
  (hiff : ∀ P : Fin r → WeylAlgebra k (Fin p),
    ∑ a, P a • m₀ a = 0 ↔ ∑ a, sliceWeylHom e hU (P a) • s a = 0)

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1000000 in
-- Modules over the ring of operators are slow to find.
include hkill hiff in
/-- **The presentation on the chart.** -/
theorem mem_span_relations (y : Fin r → differentialOperatorsOn X U)
    (hy : ∑ a, y a • s a = 0) :
    (fun a => (Submodule.Quotient.mk (y a) : orbitQuotient (orbitFields hU e))) ∈
      Submodule.span (differentialOperatorsOn X U) (Set.range fun P : LinearMap.ker
          (Fintype.linearCombination (WeylAlgebra k (Fin p)) m₀) =>
        fun a => (Submodule.Quotient.mk
            (sliceWeylHom e hU ((P : Fin r → WeylAlgebra k (Fin p)) a)) :
          orbitQuotient (orbitFields hU e))) := zeta% reduceProj% clean% by
  classical
  let φ : (Fin r → orbitQuotient (orbitFields hU e)) →ₗ[differentialOperatorsOn X U]
      sectionsModule X M U :=
    ∑ a, (Submodule.liftQ _ (LinearMap.toSpanSingleton (differentialOperatorsOn X U)
      (sectionsModule X M U) (s a)) (Submodule.span_le.2 (by
        rintro _ ⟨j, rfl⟩
        exact hkill j a))) ∘ₗ LinearMap.proj a
  have hφ : ∀ x : Fin r → differentialOperatorsOn X U,
      φ (fun a => Submodule.Quotient.mk (x a)) = ∑ a, x a • s a := fun x => by
    simp only [φ, LinearMap.coe_sum, Finset.sum_apply]
    rfl
  have hnil : ∀ a (m : Fin r → orbitQuotient (orbitFields hU e)),
      ∃ j : ℕ, orbitFields hU e a ^ j • m = 0 := fun a m =>
    exists_pow_smul_eq_zero_of_killed (k := k)
      (D := differentialOperatorsOn X U) (N := Fin r → orbitQuotient (orbitFields hU e))
      (ψ := mulOn X U) (w := orbitFields hU e)
      (δ := fun a => vectorFieldDerivation (sliceField e hU (Sum.inl a)))
      (z := fun a => e (MvPolynomial.X (Sum.inl a))) (σ := fun l => e (MvPolynomial.X (Sum.inr l)))
      (E := fun l => (sliceField e hU (Sum.inr l)).1)
      (fun c => functionOperators_algebraMap (U := U) c)
      (fun a => sliceField_mul_mulOn e hU (Sum.inl a)) (fun a b => sliceField_commute e hU _ _)
      (fun l a => sliceField_commute e hU _ _)
      (fun a b => (vectorFieldDerivation_sliceField_coord e hU _ _).trans
        (if_congr Sum.inl_injective.eq_iff rfl rfl))
      (fun a l => (vectorFieldDerivation_sliceField_coord e hU _ _).trans (if_neg (by simp)))
      (adjoin_slice_eq_top e) (smul_mem_orbitPower hU e r) (span_sliceVector_single hU e r)
      (fun a i => orbitFields_smul_sliceVector hU e _ a) a m
  refine mem_span_killed (k := k) (ψ := mulOn X U) (v := orbitFields hU e)
    (θ := fun a => vectorFieldDerivation (sliceField e hU (Sum.inl a)))
    (z := fun a => e (MvPolynomial.X (Sum.inl a)))
    (fun c => functionOperators_algebraMap (U := U) c)
    (fun a => sliceField_mul_mulOn e hU (Sum.inl a))
    (fun a b _ => by rw [(sliceField_commute e hU _ _).eq, sub_self]; exact zero_mem _)
    (fun a => (vectorFieldDerivation_sliceField_coord e hU _ _).trans (if_pos rfl))
    (fun a b h => (vectorFieldDerivation_sliceField_coord e hU _ _).trans
      (if_neg fun he => h.ne' (Sum.inl_injective he)))
    hnil φ _ (fun h hh h0 => ?_) ((hφ y).trans hy)
  obtain ⟨P, rfl⟩ := exists_sliceVector_eq hU e hh
  exact ⟨⟨P, (hiff P).2 ((hφ fun a => sliceWeylHom e hU (P a)).symm.trans h0)⟩, rfl⟩

variable [Smooth X.hom]

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1000000 in
-- Modules over the ring of operators are slow to find.
/-- Clearing the denominators of a relation on a basic open. -/
theorem exists_relation_lift {hU : IsAffineOpen U} {s : Fin r → sectionsModule X M U}
    (hM : ((forgetAction X).obj M).IsLocalizingOn U) (g : Γ(X.left, U))
    (y : Fin r → differentialOperatorsOn X (X.left.basicOpen g))
    (hy : ∑ a, y a • restrictModule X M (X.left.basicOpen_le g) (s a) = 0) :
    ∃ (x : Fin r → differentialOperatorsOn X U)
        (t : differentialOperatorsOn X (X.left.basicOpen g)),
      ∑ a, x a • s a = 0 ∧
        ∀ a, y a = t * restrictOperators X (X.left.basicOpen_le g) (x a) := by
  let hle := X.left.basicOpen_le g
  let γ := restrictSections X hle g
  choose j Q hQ using fun a => exists_restrictOperators_eq_pow_mul_of_isAffineOpen hU g (y a)
  let J := Finset.univ.sup j
  let Q' := fun a => mulOn X U (g ^ (J - j a)) * Q a
  have hQ' : ∀ a, restrictOperators X hle (Q' a) = mulOn X _ (γ ^ J) * y a := fun a => by
    rw [map_mul, restrictOperators_mulOn, hQ, ← mul_assoc, ← map_mul, map_pow, ← pow_add,
      Nat.sub_add_cancel (Finset.le_sup (f := j) (Finset.mem_univ a))]
  have hsum : restrictModule X M hle (∑ a, Q' a • s a) = 0 := by
    rw [map_sum]
    refine (Finset.sum_congr rfl fun a _ => restrictModule_smul X M hle (Q' a) (s a)).trans ?_
    exact sum_mul_smul_eq_zero (mulOn X _ (γ ^ J)) hQ' hy
  obtain ⟨i, hi⟩ := LanglandsStatement.exists_torsion_of_isLocalizingOn U hM g _ hsum
  obtain ⟨t, ht⟩ := exists_mul_pow_restrictSections_eq_one hU g (i + J)
  refine ⟨fun a => mulOn X U (g ^ i) * Q' a, mulOn X _ t, ?_, fun a => ?_⟩
  · exact (Finset.sum_congr rfl fun a _ => mul_smul _ _ _).trans
      ((Finset.smul_sum (r := mulOn X U (g ^ i))).symm.trans hi)
  · rw [map_mul, restrictOperators_mulOn, hQ', map_pow, ← mul_assoc, ← mul_assoc, ← map_mul,
      ← map_mul, mul_assoc, ← pow_add, ht, map_one, one_mul]

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1000000 in
-- Modules over the ring of operators are slow to find.
include hkill hiff in
/-- **The presentation on a basic open.** -/
theorem mem_span_relations_restrict (hM : ((forgetAction X).obj M).IsLocalizingOn U)
    (g : Γ(X.left, U)) (y : Fin r → differentialOperatorsOn X (X.left.basicOpen g))
    (hy : ∑ a, y a • restrictModule X M (X.left.basicOpen_le g) (s a) = 0) :
    (fun a => (Submodule.Quotient.mk (y a) : orbitQuotient fun a => (restrictVectorField
        (X.left.basicOpen_le g) (sliceField e hU (Sum.inl a))).1)) ∈
      Submodule.span (differentialOperatorsOn X (X.left.basicOpen g)) (Set.range fun P :
          LinearMap.ker (Fintype.linearCombination (WeylAlgebra k (Fin p)) m₀) =>
        fun a => (Submodule.Quotient.mk (restrictOperators X (X.left.basicOpen_le g)
          (sliceWeylHom e hU ((P : Fin r → WeylAlgebra k (Fin p)) a))) :
            orbitQuotient fun a => (restrictVectorField (X.left.basicOpen_le g)
              (sliceField e hU (Sum.inl a))).1)) := by
  classical
  obtain ⟨x, t, hx, hxy⟩ := exists_relation_lift (hU := hU) hM g y hy
  exact mk_map_mem_span (v := orbitFields hU e)
    (v' := fun a => (restrictVectorField (X.left.basicOpen_le g) (sliceField e hU (Sum.inl a))).1)
    (restrictOperators X (X.left.basicOpen_le g) : differentialOperatorsOn X U →+* _) (fun _ => rfl)
    (fun (P : LinearMap.ker (Fintype.linearCombination (WeylAlgebra k (Fin p)) m₀)) a =>
      sliceWeylHom e hU ((P : Fin r → WeylAlgebra k (Fin p)) a))
    t hxy (mem_span_relations hU e hkill hiff x hx)

end SatakePackage.LanglandsSatake.Transversal
