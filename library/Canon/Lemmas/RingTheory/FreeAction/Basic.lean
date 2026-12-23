import Mathlib.RingTheory.Invariant.Basic
import Mathlib.RingTheory.TensorProduct.Pi
import Mathlib.RingTheory.Etale.Descent
import Mathlib.RingTheory.Etale.Pi
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Spectrum.Prime.RingHom

/-!
# Finite groups acting freely on commutative rings

Let a finite group `G` act on a commutative ring `B` with invariants `A`. The action is free when
the elements `g • b - b` generate the unit ideal for every `g ≠ 1`, that is, when no point of the
spectrum is fixed with trivial action on its residue field. Then `B` is a finite étale faithfully
flat `A`-algebra, and `B ⊗[A] B` is the product of copies of `B` indexed by `G`.

The proofs rest on an element `Σ xᵢ ⊗ yᵢ` of `B ⊗[A] B` with `Σ xᵢ (g • yᵢ) = 1` for `g = 1` and
`0` otherwise, which is a dual basis of `B` for the sum over the orbit.

## Main results

* `Algebra.IsInvariant.exists_finset_sum_mul_smul`: the element `Σ xᵢ ⊗ yᵢ`.
* `Algebra.IsInvariant.bijective_tensorEval`: `B ⊗[A] B` is the product of copies of `B`.
* `Algebra.IsInvariant.finite_of_free`, `Algebra.IsInvariant.projective_of_free`,
  `Algebra.IsInvariant.faithfullyFlat_of_free`, `Algebra.IsInvariant.etale_of_free`.
* `Algebra.IsInvariant.exists_orbitSum_eq_one`: some element has orbit sum `1`.
* `Algebra.IsInvariant.exists_forall_eq_apply_smul`: points with the same restriction to the
  invariants differ by a group element.
-/

open TensorProduct

namespace Algebra.IsInvariant

variable (A B G : Type*) [CommRing A] [CommRing B] [Algebra A B] [Group G] [MulSemiringAction G B]
  [SMulCommClass G A B]

/-- The map sending `b ⊗ c` to the family `g ↦ b * g • c`. -/
noncomputable def tensorEval : B ⊗[A] B →ₐ[B] (G → B) :=
  AlgHom.pi fun g => Algebra.TensorProduct.lift (Algebra.ofId B B)
    (MulSemiringAction.toAlgHom A B g) fun _ _ => Commute.all _ _

@[simp]
theorem tensorEval_tmul (b c : B) (g : G) : tensorEval A B G (b ⊗ₜ c) g = b * g • c := by
  simp [tensorEval]

variable {B G}

theorem exists_tensorEval_eq_one_eq_zero {g : G}
    (hg : Ideal.span (Set.range fun b : B => g • b - b) = ⊤) :
    ∃ t : B ⊗[A] B, tensorEval A B G t 1 = 1 ∧ tensorEval A B G t g = 0 := by
  suffices h : ∀ z ∈ Ideal.span (Set.range fun b : B => g • b - b),
      ∃ t : B ⊗[A] B, tensorEval A B G t 1 = z ∧ tensorEval A B G t g = 0 from
    h 1 (hg ▸ Submodule.mem_top)
  intro z hz
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, rfl⟩ := hx
    exact ⟨(g • b) ⊗ₜ 1 - (1 : B) ⊗ₜ b, by simp⟩
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨s, hs, hs'⟩ := hx
    obtain ⟨t, ht, ht'⟩ := hy
    exact ⟨s + t, by simp [hs, ht], by simp [hs', ht']⟩
  | smul c x _ hx =>
    obtain ⟨s, hs, hs'⟩ := hx
    exact ⟨c • s, by simp [hs], by simp [hs']⟩

variable [Finite G]

/-- For a free action some `Σ xᵢ ⊗ yᵢ` has `Σ xᵢ (g • yᵢ)` equal to `1` at `g = 1` and to `0`
elsewhere. -/
theorem exists_finset_sum_mul_smul
    (hfree : ∀ g : G, g ≠ 1 → Ideal.span (Set.range fun b : B => g • b - b) = ⊤) :
    ∃ s : Finset (B × B), (∑ p ∈ s, p.1 * p.2 = 1) ∧
      ∀ g : G, g ≠ 1 → ∑ p ∈ s, p.1 * g • p.2 = 0 := by
  classical
  cases nonempty_fintype G
  choose! t ht ht' using fun g hg => exists_tensorEval_eq_one_eq_zero ℤ (hfree g hg)
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset (∏ g ∈ Finset.univ.erase 1, t g)
  have key (h : G) : ∑ p ∈ s, p.1 * h • p.2 = ∏ g ∈ Finset.univ.erase 1, tensorEval ℤ B G (t g) h :=
    by simpa [map_sum, Finset.sum_apply, Finset.prod_apply] using
      (congrArg (fun z => tensorEval ℤ B G z h) hs).symm
  refine ⟨s, ?_, fun g hg => ?_⟩
  · simpa [Finset.prod_eq_one fun g hg => ht g (Finset.ne_of_mem_erase hg)] using key 1
  · rw [key]
    exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hg, Finset.mem_univ g⟩) (ht' g hg)

variable [Algebra.IsInvariant A B G]

omit [SMulCommClass G A B] [Finite G] in
/-- The sum over the group of the translates of an element lies in the invariant ring. -/
theorem exists_algebraMap_eq_sum_smul [Fintype G] (b : B) :
    ∃ a : A, algebraMap A B a = ∑ g : G, g • b :=
  Algebra.IsInvariant.isInvariant (G := G) _ fun h => by
    rw [Finset.smul_sum]
    simp_rw [smul_smul]
    exact Fintype.sum_bijective _ (Group.mulLeft_bijective h) _ _ fun _ => rfl

section OrbitSum

variable [FaithfulSMul A B] [Fintype G]

variable (G) in
/-- The sum over the orbit, as a linear map to the invariant ring. -/
noncomputable def orbitSum : B →ₗ[A] A where
  toFun b := (exists_algebraMap_eq_sum_smul A (G := G) b).choose
  map_add' b c := FaithfulSMul.algebraMap_injective A B <| by
    rw [map_add, (exists_algebraMap_eq_sum_smul A (G := G) (b + c)).choose_spec,
      (exists_algebraMap_eq_sum_smul A (G := G) b).choose_spec,
      (exists_algebraMap_eq_sum_smul A (G := G) c).choose_spec, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun g _ => smul_add g b c
  map_smul' a b := FaithfulSMul.algebraMap_injective A B <| by
    rw [RingHom.id_apply, smul_eq_mul, map_mul,
      (exists_algebraMap_eq_sum_smul A (G := G) (a • b)).choose_spec,
      (exists_algebraMap_eq_sum_smul A (G := G) b).choose_spec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun g _ => by rw [Algebra.smul_def, smul_mul', smul_algebraMap]

omit [Finite G] in
@[simp]
theorem algebraMap_orbitSum (b : B) : algebraMap A B (orbitSum A G b) = ∑ g : G, g • b :=
  (exists_algebraMap_eq_sum_smul A b).choose_spec

variable {A} {s : Finset (B × B)} (h₁ : ∑ p ∈ s, p.1 * p.2 = 1)
  (h₀ : ∀ g : G, g ≠ 1 → ∑ p ∈ s, p.1 * g • p.2 = 0)

omit [Finite G] in
include h₁ h₀ in
/-- The components of `Σ xᵢ ⊗ yᵢ` form a dual basis of `B` for the sum over the orbit. -/
theorem sum_orbitSum_smul_fst (b : B) : ∑ p ∈ s, orbitSum A G (p.2 * b) • p.1 = b := by
  classical
  calc ∑ p ∈ s, orbitSum A G (p.2 * b) • p.1
      = ∑ g : G, g • b * ∑ p ∈ s, p.1 * g • p.2 := by
        simp only [Algebra.smul_def, algebraMap_orbitSum, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun p _ => by
          rw [smul_mul']; ring
    _ = b := by
        rw [Fintype.sum_eq_single 1 fun g hg => by rw [h₀ g hg, mul_zero]]
        simp [h₁]

omit [Finite G] in
include h₁ h₀ in
/-- The components of `Σ yᵢ ⊗ xᵢ` form a dual basis of `B` for the sum over the orbit as well. -/
theorem sum_orbitSum_smul_snd (b : B) : ∑ p ∈ s, orbitSum A G (p.1 * b) • p.2 = b := by
  classical
  calc ∑ p ∈ s, orbitSum A G (p.1 * b) • p.2
      = ∑ g : G, g • b * g • ∑ p ∈ s, p.1 * g⁻¹ • p.2 := by
        simp only [Algebra.smul_def, algebraMap_orbitSum, Finset.sum_mul, Finset.mul_sum,
          Finset.smul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun p _ => by
          rw [smul_mul', smul_mul', smul_inv_smul]; ring
    _ = b := by
        rw [Fintype.sum_eq_single 1 fun g hg => by
          rw [h₀ g⁻¹ (inv_ne_one.2 hg), smul_zero, mul_zero]]
        simp [h₁]

end OrbitSum

variable [FaithfulSMul A B]
  (hfree : ∀ g : G, g ≠ 1 → Ideal.span (Set.range fun b : B => g • b - b) = ⊤)

include hfree

/-- For a free action `B ⊗[A] B` is the product of copies of `B` indexed by the group. -/
theorem bijective_tensorEval : Function.Bijective (tensorEval A B G) := by
  classical
  cases nonempty_fintype G
  obtain ⟨s, h₁, h₀⟩ := exists_finset_sum_mul_smul hfree
  let inv : (G → B) →+ B ⊗[A] B :=
    { toFun := fun f => ∑ p ∈ s, (∑ g : G, f g * g • p.1) ⊗ₜ p.2
      map_zero' := by simp
      map_add' := fun f f' => by
        simp [add_mul, Finset.sum_add_distrib, TensorProduct.add_tmul] }
  refine Function.bijective_iff_has_inverse.2 ⟨inv, fun z => ?_, fun f => ?_⟩
  · induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul b c =>
      have hsum (p : B × B) :
          ∑ g : G, tensorEval A B G (b ⊗ₜ c) g * g • p.1 = orbitSum A G (p.1 * c) • b := by
        simp only [tensorEval_tmul, Algebra.smul_def, algebraMap_orbitSum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun g _ => by rw [smul_mul']; ring
      change ∑ p ∈ s, (∑ g : G, tensorEval A B G (b ⊗ₜ c) g * g • p.1) ⊗ₜ p.2 = b ⊗ₜ c
      simp only [hsum, TensorProduct.smul_tmul, ← TensorProduct.tmul_sum,
        sum_orbitSum_smul_snd h₁ h₀]
  · ext h
    change tensorEval A B G (∑ p ∈ s, (∑ g : G, f g * g • p.1) ⊗ₜ p.2) h = f h
    simp only [map_sum, Finset.sum_apply, tensorEval_tmul, Finset.sum_mul]
    rw [Finset.sum_comm]
    rw [Fintype.sum_eq_single h]
    · calc ∑ p ∈ s, f h * h • p.1 * h • p.2 = f h * h • ∑ p ∈ s, p.1 * p.2 := by
            simp [Finset.mul_sum, Finset.smul_sum, smul_mul', mul_assoc]
        _ = f h := by simp [h₁]
    · intro g hg
      calc ∑ p ∈ s, f g * g • p.1 * h • p.2 = f g * g • ∑ p ∈ s, p.1 * (g⁻¹ * h) • p.2 := by
            simp [Finset.mul_sum, Finset.smul_sum, smul_mul', mul_assoc, smul_smul]
        _ = 0 := by rw [h₀ _ fun e => hg (inv_mul_eq_one.1 e), smul_zero, mul_zero]

/-- A ring with a free action of a finite group is finite over the invariants. -/
theorem finite_of_free : Module.Finite A B := by
  cases nonempty_fintype G
  obtain ⟨s, h₁, h₀⟩ := exists_finset_sum_mul_smul hfree
  classical
  refine ⟨⟨s.image Prod.fst, Submodule.eq_top_iff'.2 fun b => ?_⟩⟩
  rw [← sum_orbitSum_smul_fst (A := A) h₁ h₀ b]
  exact Submodule.sum_mem _ fun p hp => Submodule.smul_mem _ _
    (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hp)))

/-- A ring with a free action of a finite group is projective over the invariants. -/
theorem projective_of_free : Module.Projective A B := by
  cases nonempty_fintype G
  obtain ⟨s, h₁, h₀⟩ := exists_finset_sum_mul_smul hfree
  classical
  refine Module.Projective.of_split
    (LinearMap.pi fun p : s => orbitSum A G ∘ₗ LinearMap.mulLeft A p.1.2)
    (Fintype.linearCombination A fun p : s => p.1.1) (LinearMap.ext fun b => ?_)
  rw [LinearMap.comp_apply, Fintype.linearCombination_apply, LinearMap.id_apply]
  exact (Finset.sum_coe_sort s fun p => orbitSum A G (p.2 * b) • p.1).trans
    (sum_orbitSum_smul_fst h₁ h₀ b)

/-- A ring with a free action of a finite group is faithfully flat over the invariants. -/
theorem faithfullyFlat_of_free : Module.FaithfullyFlat A B := by
  have := projective_of_free A hfree
  have := Algebra.IsInvariant.isIntegral A B G
  exact .of_comap_surjective (Algebra.IsIntegral.comap_surjective A B)

/-- A ring with a free action of a finite group is étale over the invariants. -/
theorem etale_of_free : Algebra.Etale A B := by
  have := faithfullyFlat_of_free A hfree
  have : Algebra.Etale B (B ⊗[A] B) :=
    .of_equiv (AlgEquiv.ofBijective (tensorEval A B G) (bijective_tensorEval A hfree)).symm
  exact .of_etale_tensorProduct_of_faithfullyFlat B

/-- For a free action some element has orbit sum `1`. -/
theorem exists_orbitSum_eq_one [Fintype G] : ∃ c : B, orbitSum A G c = 1 := by
  obtain ⟨s, h₁, h₀⟩ := exists_finset_sum_mul_smul hfree
  have := faithfullyFlat_of_free A hfree
  have hone : (1 : B) ∈ Ideal.map (algebraMap A B) (LinearMap.range (orbitSum A G (B := B))) := by
    rw [← sum_orbitSum_smul_fst (A := A) h₁ h₀ 1]
    exact Ideal.sum_mem _ fun p _ => by
      rw [Algebra.smul_def]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (LinearMap.mem_range_self _ _))
  have htop : LinearMap.range (orbitSum A G (B := B)) = ⊤ := by
    refine Ideal.map_injective_of_faithfullyFlat (B := B) ?_
    rw [Ideal.map_top, Ideal.eq_top_iff_one]
    exact hone
  exact LinearMap.range_eq_top.1 htop 1

/-- For a free action two points with values in a domain that agree on the invariants differ by a
group element. -/
theorem exists_forall_eq_apply_smul {K : Type*} [CommRing K] [IsDomain K] (φ ψ : B →+* K)
    (h : φ.comp (algebraMap A B) = ψ.comp (algebraMap A B)) :
    ∃ g : G, ∀ b : B, ψ b = φ (g • b) := by
  classical
  cases nonempty_fintype G
  obtain ⟨s, h₁, h₀⟩ := exists_finset_sum_mul_smul hfree
  let c : G → K := fun g => ∑ p ∈ s, φ (g • p.1) * ψ p.2
  have hc : ∀ (g : G) (b : B), c g * ψ b = c g * φ (g • b) := by
    intro g b
    have hψ (p : B × B) : ψ p.2 * ψ b = ψ (p.2 * b) := (map_mul ψ _ _).symm
    calc c g * ψ b = ∑ p ∈ s, φ (g • p.1) * ψ (p.2 * b) := by
          simp only [c, Finset.sum_mul, mul_assoc, hψ]
      _ = ∑ p ∈ s, ∑ r ∈ s, φ (g • p.1) * φ (algebraMap A B (orbitSum A G (r.1 * (p.2 * b)))) *
            ψ r.2 := by
          refine Finset.sum_congr rfl fun p _ => ?_
          conv_lhs => rw [← sum_orbitSum_smul_snd (A := A) h₁ h₀ (p.2 * b)]
          simp only [map_sum, Algebra.smul_def, map_mul, Finset.mul_sum, mul_assoc]
          exact Finset.sum_congr rfl fun r _ => by
            rw [show φ (algebraMap A B _) = ψ (algebraMap A B _) from RingHom.congr_fun h _]
      _ = ∑ r ∈ s, φ (g • r.1 * g • b) * ψ r.2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [← Finset.sum_mul]
          congr 1
          rw [← smul_mul']
          conv_rhs => rw [← sum_orbitSum_smul_fst (A := A) h₁ h₀ (r.1 * b)]
          simp only [Finset.smul_sum, map_sum, Algebra.smul_def, smul_mul', smul_algebraMap,
            map_mul]
          exact Finset.sum_congr rfl fun p _ => by rw [mul_left_comm p.2 r.1 b, mul_comm]
      _ = c g * φ (g • b) := by
          simp only [c, Finset.sum_mul, map_mul]
          exact Finset.sum_congr rfl fun r _ => by ring
  obtain ⟨g, hg⟩ : ∃ g : G, c g ≠ 0 := by
    by_contra hne
    push Not at hne
    refine one_ne_zero (α := K) ?_
    calc (1 : K) = ψ (∑ p ∈ s, orbitSum A G (p.1 * 1) • p.2) := by
          rw [sum_orbitSum_smul_snd h₁ h₀, map_one]
      _ = ∑ p ∈ s, φ (algebraMap A B (orbitSum A G (p.1 * 1))) * ψ p.2 := by
          simp only [map_sum, Algebra.smul_def, map_mul]
          exact Finset.sum_congr rfl fun p _ => by
            rw [show φ (algebraMap A B _) = ψ (algebraMap A B _) from RingHom.congr_fun h _]
      _ = ∑ g : G, c g := by
          simp only [c, algebraMap_orbitSum, map_sum, Finset.sum_mul, mul_one]
          exact Finset.sum_comm
      _ = 0 := Finset.sum_eq_zero fun g _ => hne g
  exact ⟨g, fun b => mul_left_cancel₀ hg (hc g b)⟩

end Algebra.IsInvariant
