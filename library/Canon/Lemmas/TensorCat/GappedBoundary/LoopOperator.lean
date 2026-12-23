/-
Plaquette projectors from operators indexed by colourings of the plaquettes.
-/
import Canon.Lemmas.StringNet.LoopAlgebra
import Canon.Lemmas.StringNet.Projector
import Canon.Lemmas.TensorCat.PositiveSpherical
import Canon.StringNet.Loop
import Mathlib.Analysis.Complex.Order
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Plaquette projectors

Let operators `J s` be given for the colourings `s` of a set of plaquettes by objects of a
spherical fusion category, multiplicative for the tensor product, invariant under isomorphism and
additive in the colour of each plaquette. Then the operators `B p`, the regular element of the
colours at `p` divided by the dimension of the category, are commuting idempotents, the sum of
the `1 - B p` has natural numbers as eigenvalues, and a positivity condition makes the common
fixed space nonzero.

* `TensorCat.GappedBoundary.plaquetteProjector`: the operator `B p`.
* `TensorCat.GappedBoundary.isIdempotentElem_plaquetteProjector`.
* `TensorCat.GappedBoundary.commute_plaquetteProjector`.
* `TensorCat.GappedBoundary.exists_natCast_of_sum_one_sub_apply`: the eigenvalues of a sum of
  complements of commuting idempotents.
* `TensorCat.GappedBoundary.exists_ne_zero_plaquetteProjector_fixed`: the common fixed vector.
-/

universe w v u

open CategoryTheory MonoidalCategory

noncomputable section

namespace TensorCat.GappedBoundary

section Spectrum

variable {k : Type*} [Field k] {Q : Type*} [AddCommGroup Q] [Module k Q] {P : Type*}
  {B : P → Module.End k Q}

/-- An eigenvalue of a sum of complements of commuting idempotents is a natural number. -/
theorem exists_natCast_of_sum_one_sub_apply (hB : ∀ p, IsIdempotentElem (B p))
    (hc : ∀ p q, Commute (B p) (B q)) (s : Finset P) {μ : k} {v : Q} (hv : v ≠ 0)
    (h : (∑ p ∈ s, (1 - B p)) v = μ • v) : ∃ n : ℕ, μ = n := by
  classical
  induction s using Finset.induction_on generalizing μ v with
  | empty =>
    refine ⟨0, ?_⟩
    rw [Finset.sum_empty, LinearMap.zero_apply, eq_comm, smul_eq_zero] at h
    simpa [hv] using h
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, LinearMap.add_apply] at h
    by_cases hw : B a v = 0
    · rw [LinearMap.sub_apply, Module.End.one_apply, hw, sub_zero] at h
      have h' : (∑ p ∈ s, (1 - B p)) v = (μ - 1) • v := by
        rw [sub_smul, one_smul, ← h, add_sub_cancel_left]
      obtain ⟨n, hn⟩ := ih hv h'
      exact ⟨n + 1, by rw [Nat.cast_add, Nat.cast_one, ← hn, sub_add_cancel]⟩
    · refine ih hw ?_
      have hcs : Commute (B a) (∑ p ∈ s, (1 - B p)) :=
        Commute.sum_right _ _ _ fun p _ => (Commute.one_right _).sub_right (hc a p)
      have hfix : B a ((1 - B a) v) = 0 := by
        rw [LinearMap.sub_apply, Module.End.one_apply, map_sub, ← Module.End.mul_apply (B a) (B a),
          (hB a).eq, sub_self]
      rw [← Module.End.mul_apply, ← hcs.eq, Module.End.mul_apply, ← map_smul, ← h, map_add, hfix,
        zero_add]

end Spectrum

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C]
  {Q : Type*} [AddCommGroup Q] [Module k Q] {P : Type*} (J : (P → C) → Module.End k Q)

/-- The operator of a plaquette: the regular element of the colours at the plaquette, divided by
the dimension of the category. -/
def plaquetteProjector (p : P) : Module.End k Q :=
  StringNet.loopProjector k fun X : C => J fun q => open Classical in if q = p then X else 𝟙_ C

variable {k J}

omit [Preadditive C] [RigidCategory C] [PivotalCategoryB C] in
/-- The product of the colourings of two single plaquettes, in either order. -/
theorem nonempty_iso_tensor_swap {p q : P} (h : p ≠ q) (X Y : C) (r : P) [DecidableEq P] :
    Nonempty ((if r = p then X else 𝟙_ C) ⊗ (if r = q then Y else 𝟙_ C) ≅
      (if r = q then Y else 𝟙_ C) ⊗ (if r = p then X else 𝟙_ C)) := by
  by_cases hp : r = p
  · subst hp
    rw [if_pos rfl, if_neg h]
    exact ⟨ρ_ X ≪≫ (λ_ X).symm⟩
  · rw [if_neg hp]
    exact ⟨λ_ _ ≪≫ (ρ_ _).symm⟩

/-- The plaquette operators commute. -/
theorem commute_plaquetteProjector [Finite (SimpleClass C)]
    (hmul : ∀ s t, J s * J t = J fun p => s p ⊗ t p)
    (hiso : ∀ s t, (∀ p, Nonempty (s p ≅ t p)) → J s = J t) (p q : P) :
    Commute (plaquetteProjector k J p) (plaquetteProjector k J q) := by
  classical
  by_cases hpq : p = q
  · rw [hpq]
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  simp only [plaquetteProjector, StringNet.loopProjector, finsum_eq_sum_of_fintype]
  refine (Commute.smul_right ?_ _).smul_left _
  refine Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => ?_
  refine (Commute.smul_right ?_ _).smul_left _
  rw [Commute, SemiconjBy, hmul, hmul]
  exact hiso _ _ fun r => nonempty_iso_tensor_swap hpq _ _ r

section Fusion

variable [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsSpherical C]
  [IsFusion k C]

/-- The plaquette operators are idempotent. -/
theorem isIdempotentElem_plaquetteProjector [CharZero k]
    (hmul : ∀ s t, J s * J t = J fun p => s p ⊗ t p)
    (hiso : ∀ s t, (∀ p, Nonempty (s p ≅ t p)) → J s = J t) (p : P)
    (hadd : ∀ X : C, J (fun q => open Classical in if q = p then X else 𝟙_ C) =
      ∑ᶠ b : SimpleClass C, Module.finrank k (b.out ⟶ X) •
        J fun q => open Classical in if q = p then b.out else 𝟙_ C) :
    IsIdempotentElem (plaquetteProjector k J p) := by
  classical
  refine StringNet.isIdempotentElem_loopProjector_of_forall k _ fun a =>
    StringNet.mul_loopProjector_of_forall k _ hadd _ (Or.inl fun b => ?_)
  rw [hmul]
  refine hiso _ _ fun q => ?_
  by_cases h : q = p
  · subst h
    simpa using ⟨Iso.refl _⟩
  · simpa [h] using ⟨λ_ (𝟙_ C)⟩

end Fusion

section Positive

open scoped ComplexOrder

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [IsSpherical C] [IsFusion ℂ C] {Q : Type*} [AddCommGroup Q] [Module ℂ Q] {P : Type*}
  [Fintype P] {J : (P → C) → Module.End ℂ Q}

/-- **A common fixed vector.** If a functional is nonnegative on the images of a vector under the
operators of all colourings by simple objects and positive for the trivial colouring, and the
dimensions are nonnegative, then the plaquette operators fix a nonzero vector. -/
theorem exists_ne_zero_plaquetteProjector_fixed
    (hmul : ∀ s t, J s * J t = J fun p => s p ⊗ t p)
    (hiso : ∀ s t, (∀ p, Nonempty (s p ≅ t p)) → J s = J t)
    (hadd : ∀ (p : P) (X : C), J (fun q => open Classical in if q = p then X else 𝟙_ C) =
      ∑ᶠ b : SimpleClass C, Module.finrank ℂ (b.out ⟶ X) •
        J fun q => open Classical in if q = p then b.out else 𝟙_ C)
    (hd : ∀ a : SimpleClass C, 0 ≤ PivotalCategoryB.scalarDim ℂ a.out)
    (φ : Q →ₗ[ℂ] ℂ) (x : Q) (hnn : ∀ f : P → C, (∀ p, Simple (f p)) → 0 ≤ φ (J f x))
    (hpos : 0 < φ (J (fun _ => 𝟙_ C) x)) :
    ∃ y : Q, y ≠ 0 ∧ ∀ p, plaquetteProjector ℂ J p y = y := by
  classical
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hc : ∀ p q, Commute (plaquetteProjector ℂ J p) (plaquetteProjector ℂ J q) :=
    commute_plaquetteProjector hmul hiso
  have hP : ∀ s : Finset P, (s : Set P).Pairwise
      (Function.onFun Commute (plaquetteProjector ℂ J)) := fun s p _ q _ _ => hc p q
  have hu : PivotalCategoryB.scalarDim ℂ (SimpleClass.unit ℂ C).out = 1 :=
    scalarDim_unit_out
  have hD : 0 < PivotalCategoryB.categoryDim ℂ fun a : SimpleClass C => a.out := by
    rw [PivotalCategoryB.categoryDim, finsum_eq_sum_of_fintype]
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun a _ => pow_nonneg (hd a) 2)
      (Finset.mem_univ (SimpleClass.unit ℂ C)))
    rw [hu, one_pow]
    exact zero_lt_one
  suffices ∀ (s : Finset P) (f : P → C), (∀ p, Simple (f p)) →
      (∀ p ∈ s, Nonempty (f p ≅ 𝟙_ C)) →
      0 ≤ φ ((J f * s.noncommProd (plaquetteProjector ℂ J) (hP s)) x) ∧
        ((∀ p, Nonempty (f p ≅ 𝟙_ C)) →
          0 < φ ((J f * s.noncommProd (plaquetteProjector ℂ J) (hP s)) x)) by
    obtain ⟨-, h⟩ := this Finset.univ (fun _ => 𝟙_ C) (fun _ => IsFusion.simple_unit ℂ C)
      fun _ _ => ⟨Iso.refl _⟩
    refine ⟨Finset.univ.noncommProd (plaquetteProjector ℂ J) (hP Finset.univ) x,
      fun h0 => (h fun _ => ⟨Iso.refl _⟩).ne' ?_, fun p => ?_⟩
    · rw [Module.End.mul_apply, h0, map_zero, map_zero]
    · have hi : ∀ q, IsIdempotentElem (plaquetteProjector ℂ J q) := fun q =>
        isIdempotentElem_plaquetteProjector hmul hiso q (hadd q)
      refine (StringNet.noncommProd_apply_eq_self_iff _ hi Finset.univ (hP _) _).1 ?_ p
        (Finset.mem_univ p)
      rw [← Module.End.mul_apply,
        (StringNet.isIdempotentElem_noncommProd _ hi Finset.univ _).eq]
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro f hf _
    simp only [Finset.noncommProd_empty, mul_one]
    exact ⟨hnn f hf, fun h => by rwa [hiso f (fun _ => 𝟙_ C) h]⟩
  | insert a s ha ih =>
    intro f hf hfs
    have key : ∀ b : SimpleClass C,
        J f * J (fun q => if q = a then b.out else 𝟙_ C) = J (Function.update f a b.out) :=
      fun b => by
        rw [hmul]
        refine hiso _ _ fun q => ?_
        by_cases h : q = a
        · subst h
          obtain ⟨e⟩ := hfs q (Finset.mem_insert_self q s)
          simpa using ⟨whiskerRightIso e _ ≪≫ λ_ b.out⟩
        · simpa [h] using ⟨ρ_ (f q)⟩
    have hexp : φ ((J f * (insert a s).noncommProd (plaquetteProjector ℂ J)
          (hP (insert a s))) x) =
        (PivotalCategoryB.categoryDim ℂ fun a : SimpleClass C => a.out)⁻¹ *
          ∑ b : SimpleClass C, PivotalCategoryB.scalarDim ℂ b.out *
            φ ((J (Function.update f a b.out) *
              s.noncommProd (plaquetteProjector ℂ J) (hP s)) x) := by
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, ← mul_assoc]
      simp only [plaquetteProjector, StringNet.loopProjector, finsum_eq_sum_of_fintype,
        mul_smul_comm, Finset.mul_sum, key, smul_mul_assoc, Finset.sum_mul, LinearMap.smul_apply,
        LinearMap.sum_apply, map_smul, map_sum, smul_eq_mul]
    have hsim : ∀ (b : SimpleClass C) p, Simple (Function.update f a b.out p) := fun b p => by
      rcases eq_or_ne p a with rfl | h
      · rw [Function.update_self]; infer_instance
      · rw [Function.update_of_ne h]; exact hf p
    have hone : ∀ (b : SimpleClass C), ∀ p ∈ s,
        Nonempty (Function.update f a b.out p ≅ 𝟙_ C) := fun b p hp => by
      rw [Function.update_of_ne (fun h : p = a => ha (h ▸ hp))]
      exact hfs p (Finset.mem_insert_of_mem hp)
    have hnn' := fun b => (ih _ (hsim b) (hone b)).1
    rw [hexp]
    refine ⟨mul_nonneg (inv_nonneg.2 hD.le)
      (Finset.sum_nonneg fun b _ => mul_nonneg (hd b) (hnn' b)), fun h1 => ?_⟩
    refine mul_pos (inv_pos.2 hD) (Finset.sum_pos' (fun b _ => mul_nonneg (hd b) (hnn' b))
      ⟨SimpleClass.unit ℂ C, Finset.mem_univ _, ?_⟩)
    rw [hu, one_mul]
    refine (ih _ (hsim _) (hone _)).2 fun p => ?_
    rcases eq_or_ne p a with rfl | h
    · rw [Function.update_self]
      exact Quotient.exact (Quotient.out_eq (SimpleClass.unit ℂ C))
    · rw [Function.update_of_ne h]; exact h1 p

end Positive

end TensorCat.GappedBoundary
