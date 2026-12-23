/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StateSum.Bridge
import Canon.Lemmas.TensorCat.SemisimpleSpherical
import Canon.Lemmas.TensorCat.PivotalDim
import Canon.Lemmas.Semisimple.Fusion
import Mathlib.LinearAlgebra.PerfectPairing.Basic
import Mathlib.LinearAlgebra.Trace

/-!
# What the hypotheses of the Barrett–Westbury theorem provide

The state sum of a finite semisimple spherical category is computed from the trace
`StateSum.scalarTraceForm`, dual pairs of families of morphisms for its trace pairing, and the
dimensions of the chosen simple objects.  This file derives the inputs of that computation from
the hypotheses on the category.

## Main results

* `TensorNetwork.exists_isDualPair_of_nondegenerate`, `TensorNetwork.IsDualPair.extend`: a
  non-degenerate pairing of finite-dimensional spaces has a dual pair of families, and a dual
  pair may be padded with zeros.
* `CategoryTheory.IsSplittingFamily.finrank_hom_eq_sum`,
  `CategoryTheory.IsSplittingFamily.tr_id_eq_sum`: dimensions of spaces of morphisms into the
  members of a splitting family, read off from a decomposition of an identity, and the value of
  a cyclic family of linear forms on an identity.
* `StateSum.scalarTraceForm_comp_comm`: the trace is cyclic.
* `StateSum.exists_isDualPair_scalarTraceForm`: in a non-degenerate category there are dual pairs
  for the trace pairings of all triples of members of a finite family, indexed by one type.
* `StateSum.scalarDim_ne_zero_of_isSimpleObject`: simple objects of a non-degenerate category
  have non-zero dimension.
* `StateSum.exists_equiv_rightDual_of_exists`, `StateSum.exists_equiv_rightDual`: the duals of the members of a complete system of simple
  objects are, up to isomorphism, a permutation of the system.
* `StateSum.sum_scalarTraceForm_id_mul_finrank`: the bubble identity
  `∑ a, dim (S a) * dim Hom(S b, S c ⊗ S a) = dim (S c) * dim (S b)` for a splitting family of a
  spherical category.
-/

open CategoryTheory MonoidalCategory TensorNetwork

universe w v u

namespace TensorNetwork

variable {k : Type*} [Field k] {X Y : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y]
  [Module k Y]

/-- A pairing of finite-dimensional spaces that is non-degenerate in both arguments has a dual
pair of families: a basis of the vectors and the family of covectors dual to it. -/
theorem exists_isDualPair_of_nondegenerate [FiniteDimensional k X] (p : X →ₗ[k] Y →ₗ[k] k)
    (hl : ∀ x, (∀ y, p x y = 0) → x = 0) (hr : ∀ y, (∀ x, p x y = 0) → y = 0) :
    ∃ (b : Fin (Module.finrank k X) → X) (b' : Fin (Module.finrank k X) → Y),
      IsDualPair p b b' := by
  have hp : Function.Injective p := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun x hx => hl x fun y => by rw [hx]; rfl
  have hp' : Function.Injective p.flip := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun y hy => hr y fun x => by
      have := congrArg (fun φ : X →ₗ[k] k => φ x) hy
      simpa using this
  have hperf : p.IsPerfPair := LinearMap.IsPerfPair.of_injective hp hp'
  let b := Module.finBasis k X
  have hsurj : ∀ φ : Module.Dual k X, ∃ y : Y, p.flip y = φ :=
    fun φ => (LinearMap.IsPerfPair.bijective_right p).2 φ
  choose b' hb' using fun i => hsurj (b.dualBasis i)
  have key : ∀ x i, p x (b' i) = b.repr x i := fun x i => by
    have h1 := congrArg (fun φ : Module.Dual k X => φ x) (hb' i)
    simpa [Module.Basis.dualBasis_apply] using h1
  refine ⟨b, b', fun x => ?_, fun y => ?_⟩
  · simp_rw [key]
    exact b.sum_repr x
  · apply hp'
    ext x
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.flip_apply, key]
    conv_rhs => rw [← b.sum_repr x]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- A dual pair of families stays a dual pair when it is extended by zero along an injection of
index types. -/
theorem IsDualPair.extend {ι κ : Type*} [Fintype ι] [Fintype κ] {p : X →ₗ[k] Y →ₗ[k] k}
    {b : ι → X} {b' : ι → Y} (h : IsDualPair p b b') {e : ι → κ} (he : Function.Injective e) :
    IsDualPair p (Function.extend e b 0) (Function.extend e b' 0) := by
  refine ⟨fun x => ?_, fun y => ?_⟩
  · refine Eq.trans ?_ (h.1 x)
    refine (Fintype.sum_of_injective e he _ _ (fun j hj => ?_) fun i => ?_).symm
    · rw [Function.extend_apply' b (0 : κ → X) j (by simpa using hj)]
      simp
    · rw [he.extend_apply, he.extend_apply]
  · refine Eq.trans ?_ (h.2 y)
    refine (Fintype.sum_of_injective e he _ _ (fun j hj => ?_) fun i => ?_).symm
    · rw [Function.extend_apply' b' (0 : κ → Y) j (by simpa using hj)]
      simp
    · rw [he.extend_apply, he.extend_apply]

end TensorNetwork

namespace CategoryTheory.IsSplittingFamily

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [∀ X Y : C, Module.Finite k (X ⟶ Y)] {J : Type*} {S : J → C}

omit [∀ X Y : C, Module.Finite k (X ⟶ Y)] in
/-- The space of morphisms between two members of a splitting family has dimension one when the
members coincide and zero otherwise. -/
theorem finrank_hom [DecidableEq J] (hS : IsSplittingFamily k S) (i j : J) :
    Module.finrank k (S i ⟶ S j) = if i = j then 1 else 0 := by
  split_ifs with h
  · subst h
    exact (isSimpleObject_iff_finrank (S i)).1 (hS.isSimpleObject i)
  · have : Subsingleton (S i ⟶ S j) :=
      ⟨fun f g => by rw [hS.eq_zero_of_ne h f, hS.eq_zero_of_ne h g]⟩
    exact Module.finrank_zero_of_subsingleton

/-- Let the identity of `Y` be a sum of composites `p m ≫ q m` through members of a splitting
family, and let `c m` be the scalar with `q m ≫ p m = c m • 𝟙`.  Then the dimension of the space
of morphisms from `Y` to a member `S j₀` is, as an element of `k`, the sum of the `c m` over
those `m` for which the composite passes through `S j₀`. -/
theorem finrank_hom_eq_sum [DecidableEq J] (hS : IsSplittingFamily k S)
    {Y : C} {n : ℕ} (a : Fin n → Σ j, (Y ⟶ S j) × (S j ⟶ Y))
    (ha : ∑ m, (a m).2.1 ≫ (a m).2.2 = 𝟙 Y) (c : Fin n → k)
    (hc : ∀ m, c m • 𝟙 (S (a m).1) = (a m).2.2 ≫ (a m).2.1) (j₀ : J) :
    (Module.finrank k (Y ⟶ S j₀) : k) = ∑ m, if (a m).1 = j₀ then c m else 0 := by
  rw [← LinearMap.trace_id k (Y ⟶ S j₀)]
  have hid : (LinearMap.id : (Y ⟶ S j₀) →ₗ[k] (Y ⟶ S j₀)) =
      ∑ m, Linear.leftComp k (S j₀) (a m).2.1 ∘ₗ Linear.leftComp k (S j₀) (a m).2.2 := by
    ext f
    simp only [LinearMap.id_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      Linear.leftComp_apply]
    conv_lhs => rw [← Category.id_comp f, ← ha, Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun m _ => Category.assoc _ _ _
  rw [hid, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [LinearMap.trace_comp_comm']
  have hcm : Linear.leftComp k (S j₀) (a m).2.2 ∘ₗ Linear.leftComp k (S j₀) (a m).2.1 =
      c m • LinearMap.id := by
    ext g
    simp only [LinearMap.comp_apply, Linear.leftComp_apply, LinearMap.smul_apply,
      LinearMap.id_apply]
    rw [← Category.assoc, ← hc m, Linear.smul_comp, Category.id_comp]
  rw [hcm, map_smul, LinearMap.trace_id, hS.finrank_hom, smul_eq_mul]
  split_ifs <;> simp

/-- For a cyclic family `tr` of linear forms on the endomorphisms of the objects and a finite
splitting family `S`, the value of `tr` on the identity of an object `Y` is the sum over the
members `S j` of the value on the identity of `S j` times the dimension of the space of
morphisms from `Y` to `S j`. -/
theorem tr_id_eq_sum [Fintype J] (hS : IsSplittingFamily k S)
    (tr : ∀ X : C, (X ⟶ X) →ₗ[k] k)
    (hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f)) (Y : C) :
    tr Y (𝟙 Y) = ∑ j, tr (S j) (𝟙 (S j)) * (Module.finrank k (Y ⟶ S j) : k) := by
  classical
  obtain ⟨n, a, ha⟩ := hS.exists_sum_comp_eq_id Y
  choose c hc using fun m => hS.exists_smul_id_eq (a m).1 ((a m).2.2 ≫ (a m).2.1)
  simp_rw [hS.finrank_hom_eq_sum a ha c hc, Finset.mul_sum]
  rw [Finset.sum_comm, ← ha, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hcyc, ← hc m, map_smul, smul_eq_mul]
  simp [mul_comm]

end CategoryTheory.IsSplittingFamily

namespace StateSum

section Trace

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The trace of a linear pivotal category is cyclic. -/
theorem scalarTraceForm_comp_comm {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X) :
    scalarTraceForm k X (f ≫ g) = scalarTraceForm k Y (g ≫ f) := by
  unfold scalarTraceForm
  split_ifs with h
  · exact PivotalCategoryB.scalarTrace_comp_comm k f g
  · rfl

variable (hunit : Function.Bijective (algebraMap k (End (𝟙_ C))))

include hunit

/-- In a non-degenerate category a morphism whose composites with all morphisms in the opposite
direction have trace zero is zero. -/
theorem eq_zero_of_scalarTraceForm_comp_eq_zero (hC : IsNonDegenerate C) {X Y : C} (f : X ⟶ Y)
    (h : ∀ g : Y ⟶ X, scalarTraceForm k X (f ≫ g) = 0) : f = 0 :=
  (hC X Y).1 f fun g => (TensorCat.endScalar_eq_zero_iff hunit _).1
    ((scalarTraceForm_apply k hunit (f ≫ g)).symm.trans (h g))

/-- In a non-degenerate category a morphism whose composites with all morphisms in the opposite
direction, taken in the other order, have trace zero is zero. -/
theorem eq_zero_of_scalarTraceForm_comp_eq_zero' (hC : IsNonDegenerate C) {X Y : C} (g : Y ⟶ X)
    (h : ∀ f : X ⟶ Y, scalarTraceForm k X (f ≫ g) = 0) : g = 0 :=
  (hC X Y).2 g fun f => (TensorCat.endScalar_eq_zero_iff hunit _).1
    ((scalarTraceForm_apply k hunit (f ≫ g)).symm.trans (h f))

/-- In a non-degenerate category with finite-dimensional spaces of morphisms, the trace pairing
of the morphisms `X ⟶ Y` with the morphisms `Y ⟶ X` has a dual pair of families. -/
theorem exists_isDualPair_tracePairing (hC : IsNonDegenerate C)
    [∀ X Y : C, Module.Finite k (X ⟶ Y)] (X Y : C) :
    ∃ (b : Fin (Module.finrank k (X ⟶ Y)) → (X ⟶ Y))
      (b' : Fin (Module.finrank k (X ⟶ Y)) → (Y ⟶ X)),
      IsDualPair (tracePairing (scalarTraceForm k) X Y) b b' :=
  exists_isDualPair_of_nondegenerate _
    (fun f hf => eq_zero_of_scalarTraceForm_comp_eq_zero k hunit hC f hf)
    (fun g hg => eq_zero_of_scalarTraceForm_comp_eq_zero' k hunit hC g hg)

/-- In a non-degenerate category with finite-dimensional spaces of morphisms there are, for a
finite family `S` of objects, dual pairs of families of morphisms `S b ⟶ S a ⊗ S c` and
`S a ⊗ S c ⟶ S b` for the trace pairing, for all `a`, `b`, `c` at once and indexed by one finite
type: a basis with its dual basis, padded with zeros. -/
theorem exists_isDualPair_scalarTraceForm (hC : IsNonDegenerate C)
    [∀ X Y : C, Module.Finite k (X ⟶ Y)] {J : Type*} [Finite J] (S : J → C) :
    ∃ (N : ℕ) (B : ∀ a b c : J, Fin N → (S b ⟶ S a ⊗ S c))
      (B' : ∀ a b c : J, Fin N → (S a ⊗ S c ⟶ S b)),
      ∀ a b c, IsDualPair (tracePairing (scalarTraceForm k) (S b) (S a ⊗ S c)) (B a b c)
        (B' a b c) := by
  cases nonempty_fintype J
  let r : J × J × J → ℕ := fun t => Module.finrank k (S t.2.1 ⟶ S t.1 ⊗ S t.2.2)
  have hN : ∀ a b c : J, Module.finrank k (S b ⟶ S a ⊗ S c) ≤ Finset.univ.sup r :=
    fun a b c => Finset.le_sup (f := r) (Finset.mem_univ (a, b, c))
  choose B B' hB using fun a b c : J =>
    exists_isDualPair_tracePairing k hunit hC (S b) (S a ⊗ S c)
  exact ⟨Finset.univ.sup r, fun a b c => Function.extend (Fin.castLE (hN a b c)) (B a b c) 0,
    fun a b c => Function.extend (Fin.castLE (hN a b c)) (B' a b c) 0,
    fun a b c => (hB a b c).extend (Fin.castLE_injective _)⟩

/-- A simple object of a non-degenerate category has non-zero dimension. -/
theorem scalarDim_ne_zero_of_isSimpleObject (hC : IsNonDegenerate C) {X : C}
    (hX : IsSimpleObject k X) : PivotalCategoryB.scalarDim k X ≠ 0 := by
  intro h0
  have h1 : PivotalCategoryB.leftTrace (𝟙 X) = 0 := (TensorCat.endScalar_eq_zero_iff hunit _).1 h0
  refine hX.id_ne_zero ((hC X X).1 (𝟙 X) fun g => ?_)
  obtain ⟨a, rfl⟩ := hX.exists_smul_id_eq g
  rw [Category.id_comp, PivotalCategoryB.leftTrace_smul, h1, smul_zero]

end Trace

section Dual

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- The right dual of a simple object is simple. -/
theorem isSimpleObject_rightDual {X : C} (hX : IsSimpleObject k X) :
    IsSimpleObject k (Xᘁ : C) :=
  (isSimpleObject_iff_finrank _).2
    ((Semisimple.finrank_end_eq_of_exactPairing X (Xᘁ : C)).trans
      ((isSimpleObject_iff_finrank X).1 hX))

omit [Preadditive C] [MonoidalPreadditive C] in
/-- If the right dual of every member of a family of pairwise non-isomorphic objects of a pivotal
category is isomorphic to a member, the right duals are the members again, up to isomorphism and
a permutation of the indices. -/
theorem exists_equiv_rightDual_of_exists [PivotalCategoryB C] {J : Type*} {S : J → C}
    (hSinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (h : ∀ j, ∃ j', Nonempty (((S j)ᘁ : C) ≅ S j')) :
    ∃ star : J ≃ J, ∀ j, Nonempty (S (star j) ≅ ((S j)ᘁ : C)) := by
  choose star hstar using h
  have hinv : Function.Involutive star := fun j => by
    obtain ⟨e⟩ := hstar j
    obtain ⟨e'⟩ := hstar (star j)
    let p : ExactPairing (S (star j)) (((S j)ᘁ : C)ᘁ : C) := exactPairingCongrLeft e.symm
    exact hSinj _ _
      ⟨e'.symm ≪≫ rightDualIso inferInstance p ≪≫ (PivotalCategoryB.pivotalIso (S j)).symm⟩
  exact ⟨hinv.toPerm star, fun j => ⟨(Classical.choice (hstar j)).symm⟩⟩

/-- For a complete system of pairwise non-isomorphic simple objects of a pivotal category, the
right duals of the members are the members again, up to isomorphism and a permutation of the
indices. -/
theorem exists_equiv_rightDual [PivotalCategoryB C] {J : Type*} {S : J → C}
    (hS : ∀ j, IsSimpleObject k (S j)) (hSinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hSall : ∀ X : C, IsSimpleObject k X → ∃ j, Nonempty (X ≅ S j)) :
    ∃ star : J ≃ J, ∀ j, Nonempty (S (star j) ≅ ((S j)ᘁ : C)) :=
  exists_equiv_rightDual_of_exists hSinj fun j => hSall _ (isSimpleObject_rightDual (hS j))

end Dual

section Bubble

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [∀ X Y : C, Module.Finite k (X ⟶ Y)]

/-- **The bubble identity.**  For a finite splitting family `S` of a spherical category and
members `S b`, `S c`, the sum over the members `S a` of the dimension of `S a` times the
dimension of the space of morphisms `S b ⟶ S c ⊗ S a` is the product of the dimensions of `S c`
and `S b`. -/
theorem sum_scalarTraceForm_id_mul_finrank [IsSpherical C]
    (hunit : Function.Bijective (algebraMap k (End (𝟙_ C)))) {J : Type*} [Fintype J] {S : J → C}
    (hS : IsSplittingFamily k S) (b c : J) :
    ∑ a, scalarTraceForm k (S a) (𝟙 (S a)) * (Module.finrank k (S b ⟶ S c ⊗ S a) : k) =
      scalarTraceForm k (S c) (𝟙 (S c)) * scalarTraceForm k (S b) (𝟙 (S b)) := by
  have h1 : ∀ a, Module.finrank k (S b ⟶ S c ⊗ S a) =
      Module.finrank k (((S c)ᘁ : C) ⊗ S b ⟶ S a) := fun a =>
    (Semisimple.tensorLeftHomLinearEquiv (k := k) (S b) (S c) ((S c)ᘁ : C) (S a)).finrank_eq.symm
  simp_rw [h1]
  rw [← hS.tr_id_eq_sum (scalarTraceForm k)
      (fun X Y f g => scalarTraceForm_comp_comm k f g) (((S c)ᘁ : C) ⊗ S b),
    scalarTraceForm_id k hunit, scalarTraceForm_id k hunit, scalarTraceForm_id k hunit,
    PivotalCategoryB.scalarDim_tensor k hunit,
    PivotalCategoryB.scalarDim_rightDual_of_isSpherical k hunit]

end Bubble

end StateSum
