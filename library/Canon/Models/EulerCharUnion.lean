import Canon.Models.EulerCharOfFamilies
import Canon.Models.EulerSumExact
import Canon.Models.MayerVietorisExact
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.DirectSum.Finite

open CategoryTheory Limits AlgebraicTopology MayerVietorisExact Module

noncomputable section

namespace EulerCharModels

/-- `X` has finite rational homology vanishing from degree `n` on: every `H_k(X; ℚ)` is
finite-dimensional, and `H_k(X; ℚ)` has rank `0` for every `k ≥ n`. -/
def HasFiniteHomology (X : Type) [TopologicalSpace X] (n : ℕ) : Prop :=
  (∀ k, Module.Finite ℚ (HR k X)) ∧ ∀ k, n ≤ k → finrank ℚ (HR k X) = 0

namespace HasFiniteHomology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

/-- Vanishing from degree `n` on implies vanishing from any later degree `m ≥ n` on. -/
theorem mono (h : HasFiniteHomology X n) {m : ℕ} (hm : n ≤ m) : HasFiniteHomology X m :=
  ⟨h.1, fun k hk => h.2 k (hm.trans hk)⟩

/-- Under `HasFiniteHomology X n`, `H_k(X; ULift ℚ)` (the summand of `eulerChar`) has rank `0`
for every `k ≥ n`. -/
theorem finrank_HQ (h : HasFiniteHomology X n) (k : ℕ) (hk : n ≤ k) :
    finrank ℚ (HQ k X) = 0 :=
  (finrank_HQ_eq_finrank_HR k X).trans (h.2 k hk)

/-- A homotopy equivalence `X ≃ₕ Y` induces `H_k(X; ℚ) ≅ H_k(Y; ℚ)` (coefficients `ℚ`). -/
def isoHR (e : ContinuousMap.HomotopyEquiv X Y) (k : ℕ) : HR k X ≅ HR k Y :=
  (isoHQHR k X).symm ≪≫ isoHQOfHomotopyEquiv e k ≪≫ isoHQHR k Y

/-- `HasFiniteHomology` is invariant under homotopy equivalence. -/
theorem of_homotopyEquiv (h : HasFiniteHomology X n) (e : ContinuousMap.HomotopyEquiv X Y) :
    HasFiniteHomology Y n :=
  ⟨fun k => have := h.1 k
    Module.Finite.equiv (isoHR e k).toLinearEquiv,
   fun k hk => (LinearEquiv.finrank_eq (isoHR e k).toLinearEquiv).symm.trans (h.2 k hk)⟩

/-- `HasFiniteHomology` is invariant under homeomorphism. -/
theorem of_homeomorph (h : HasFiniteHomology X n) (e : X ≃ₜ Y) : HasFiniteHomology Y n :=
  h.of_homotopyEquiv e.toHomotopyEquiv

end HasFiniteHomology

section Union

variable {X : Type} [TopologicalSpace X] {A B : Set X}

/-- The rational Mayer–Vietoris sequence of a cover whose interiors cover `X`,
`⋯ → H_k(A ∩ B) → H_k(A) × H_k(B) → H_k(X) → H_{k-1}(A ∩ B) → ⋯ → H_0(X) → 0`,
is a `LongExact` sequence in the sense of `Canon/Models/EulerSumExact.lean`. -/
theorem mvLongExact (h : interior A ∪ interior B = Set.univ) :
    LongExact (A := fun k => H ℚ k ↥(A ∩ B)) (B := fun k => H ℚ k A × H ℚ k B)
      (C := fun k => H ℚ k X) (mvDiff ℚ A B) (mvSum ℚ A B) (mvδ ℚ A B h) :=
  ⟨mv_exact_mid ℚ A B h, mv_exact_space ℚ A B h, mv_exact_inter ℚ A B h,
    mvSum_zero_surjective ℚ A B h⟩

/-- The rank of `H_k(A; ℚ) × H_k(B; ℚ)` is the sum of the ranks. -/
theorem finrank_H_prod (k : ℕ) [Module.Finite ℚ (HR k A)] [Module.Finite ℚ (HR k B)] :
    finrank ℚ (H ℚ k A × H ℚ k B) = finrank ℚ (HR k A) + finrank ℚ (HR k B) :=
  Module.finrank_prod

/-- Sharp form. Let the interiors of `A` and `B` cover `X`. If `H_k(A ∩ B; ℚ)` is
finite-dimensional and vanishes for `k ≥ n`, and `H_k(A; ℚ)`, `H_k(B; ℚ)` are
finite-dimensional and vanish for `k ≥ n + 1`, then `H_k(X; ℚ)` is finite-dimensional and
vanishes for `k ≥ n + 1`. -/
theorem hasFiniteHomology_union_succ (h : interior A ∪ interior B = Set.univ) {n : ℕ}
    (fI : HasFiniteHomology ↥(A ∩ B) n) (fA : HasFiniteHomology A (n + 1))
    (fB : HasFiniteHomology B (n + 1)) : HasFiniteHomology X (n + 1) := by
  have hL := mvLongExact h
  have : ∀ k, Module.Finite ℚ (H ℚ k ↥(A ∩ B)) := fI.1
  have : ∀ k, Module.Finite ℚ (H ℚ k A × H ℚ k B) := fun k =>
    have := fA.1 k
    have := fB.1 k
    inferInstance
  have hC : ∀ k, Module.Finite ℚ (H ℚ k X) := hL.module_finite_C
  refine ⟨hC, fun k hk => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have e : finrank ℚ (H ℚ (j + 1) X) = finrank ℚ (LinearMap.range (mvδ ℚ A B h j)) +
      finrank ℚ (LinearMap.range (mvSum ℚ A B (j + 1))) := hL.finrank_C_succ j
  have e₁ := Submodule.finrank_le (LinearMap.range (mvδ ℚ A B h j))
  have e₂ := LinearMap.finrank_range_le (mvSum ℚ A B (j + 1))
  have e₃ : finrank ℚ (H ℚ j ↥(A ∩ B)) = 0 := fI.2 j (by omega)
  have := fA.1 (j + 1)
  have := fB.1 (j + 1)
  have e₄ : finrank ℚ (H ℚ (j + 1) A × H ℚ (j + 1) B) = 0 := by
    rw [finrank_H_prod, fA.2 (j + 1) hk, fB.2 (j + 1) hk]
  have e₅ : finrank ℚ (HR (j + 1) X) = finrank ℚ (H ℚ (j + 1) X) := rfl
  omega

/-- Let the interiors of `A` and `B` cover `X`. If `H_k(A; ℚ)`, `H_k(B; ℚ)` and
`H_k(A ∩ B; ℚ)` are finite-dimensional and vanish for `k ≥ n`, then `H_k(X; ℚ)` is
finite-dimensional and vanishes for `k ≥ n + 1`. -/
theorem hasFiniteHomology_union (h : interior A ∪ interior B = Set.univ) {n : ℕ}
    (fA : HasFiniteHomology A n) (fB : HasFiniteHomology B n)
    (fI : HasFiniteHomology ↥(A ∩ B) n) : HasFiniteHomology X (n + 1) :=
  hasFiniteHomology_union_succ h fI (fA.mono n.le_succ) (fB.mono n.le_succ)

/-- Let `A`, `B` be open subsets of `X` with `A ∪ B = X`. If `H_k(A; ℚ)`,
`H_k(B; ℚ)` and `H_k(A ∩ B; ℚ)` are finite-dimensional and vanish for `k ≥ n`, then
`χ(X) + χ(A ∩ B) = χ(A) + χ(B)`, for the library's `AlgebraicTopology.eulerChar`. -/
theorem eulerChar_union (hA : IsOpen A) (hB : IsOpen B) (hU : A ∪ B = Set.univ) {n : ℕ}
    (fA : HasFiniteHomology A n) (fB : HasFiniteHomology B n)
    (fI : HasFiniteHomology ↥(A ∩ B) n) :
    eulerChar X + eulerChar ↥(A ∩ B) = eulerChar A + eulerChar B := by
  have h := interior_union_of_isOpen hA hB hU
  have hL := mvLongExact h
  have fX := hasFiniteHomology_union h fA fB fI
  have : ∀ k, Module.Finite ℚ (H ℚ k ↥(A ∩ B)) := fI.1
  have := fA.1
  have := fB.1
  have : ∀ k, Module.Finite ℚ (H ℚ k A × H ℚ k B) := fun k => inferInstance
  have key := hL.sum_C_add_sum_A n fI.2 fun k hk => by
    rw [finrank_H_prod, fA.2 k hk, fB.2 k hk]
  rw [eulerChar_eq_sum_range X (n + 1) (fX.finrank_HQ),
    eulerChar_eq_sum_range ↥(A ∩ B) (n + 1) ((fI.mono n.le_succ).finrank_HQ),
    eulerChar_eq_sum_range ↥A (n + 1) ((fA.mono n.le_succ).finrank_HQ),
    eulerChar_eq_sum_range ↥B (n + 1) ((fB.mono n.le_succ).finrank_HQ)]
  simp only [finrank_HQ_eq_finrank_HR]
  simp only [finrank_H_prod, H_rat, Nat.cast_add, mul_add, Finset.sum_add_distrib] at key
  exact key

end Union

section Closure

variable (X : Type) [TopologicalSpace X]

/-- If `H_k(X; ULift ℚ)` is zero, then `H_k(X; ℚ)` is finite-dimensional of rank `0`. -/
theorem finite_and_finrank_of_isZero {k : ℕ} (h : IsZero (HQ k X)) :
    Module.Finite ℚ (HR k X) ∧ finrank ℚ (HR k X) = 0 :=
  have := ModuleCat.isZero_iff_subsingleton.1 ((isZero_HQ_iff k X).1 h)
  ⟨inferInstance, Module.finrank_zero_of_subsingleton⟩

/-- A contractible space has finite rational homology vanishing from degree `1` on. -/
theorem hasFiniteHomology_of_contractible [ContractibleSpace X] : HasFiniteHomology X 1 := by
  have h0 : finrank ℚ (HR 0 X) = 1 :=
    (finrank_HQ_eq_finrank_HR 0 X).symm.trans (finrank_HQ_zero X)
  refine ⟨fun k => ?_, fun k hk =>
    (finite_and_finrank_of_isZero X (isZero_HQ_of_contractible X (by omega))).2⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Module.finite_of_finrank_pos (h0 ▸ Nat.one_pos)
  · exact (finite_and_finrank_of_isZero X (isZero_HQ_of_contractible X hk.ne')).1

/-- For a finite totally disconnected space, `H_0(X; ℚ)` is finite-dimensional and its rank is
the number of points. -/
theorem finite_finrank_HR_zero [TotallyDisconnectedSpace X] [Fintype X] :
    Module.Finite ℚ (HR 0 X) ∧ finrank ℚ (HR 0 X) = Fintype.card X := by
  classical
  let e := (singularHomologyFunctorZeroOfTotallyDisconnectedSpace (ModuleCat.{0} ℚ) QQ
    (TopCat.of X) ≪≫ ModuleCat.coprodIsoDirectSum (fun _ : X => QQ)).toLinearEquiv
  have : Module.Finite ℚ (ULift.{0} ℚ) := Module.Finite.equiv ULift.moduleEquiv.symm
  have : Module.Finite ℚ (DirectSum X fun _ => ULift.{0} ℚ) := inferInstance
  have : Module.Finite ℚ (HQ 0 X) := Module.Finite.equiv e.symm
  refine ⟨Module.Finite.equiv (isoHQHR 0 X).toLinearEquiv, ?_⟩
  rw [← finrank_HQ_eq_finrank_HR, LinearEquiv.finrank_eq e, Module.finrank_directSum]
  simp only [finrank_ulift, Module.finrank_self, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_one]

/-- A finite totally disconnected space has finite rational homology vanishing from degree `1`
on. -/
theorem hasFiniteHomology_of_fintype [TotallyDisconnectedSpace X] [Fintype X] :
    HasFiniteHomology X 1 := by
  have hz : ∀ k, k ≠ 0 → IsZero (HQ k X) := fun k hk =>
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat.{0} ℚ) k QQ
      (TopCat.of X) hk
  refine ⟨fun k => ?_, fun k hk => (finite_and_finrank_of_isZero X (hz k (by omega))).2⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact (finite_finrank_HR_zero X).1
  · exact (finite_and_finrank_of_isZero X (hz k hk.ne')).1

/-- The empty space has rational homology zero in every degree. -/
theorem hasFiniteHomology_of_isEmpty [IsEmpty X] : HasFiniteHomology X 0 := by
  have : TotallyDisconnectedSpace X := ⟨fun _ _ _ => Set.subsingleton_of_subsingleton⟩
  have : Fintype X := Fintype.ofIsEmpty
  refine ⟨(hasFiniteHomology_of_fintype X).1, fun k _ => ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [(finite_finrank_HR_zero X).2, Fintype.card_eq_zero]
  · exact (hasFiniteHomology_of_fintype X).2 k hk

/-- The empty space has Euler characteristic `0`. -/
theorem eulerChar_of_isEmpty [IsEmpty X] : eulerChar X = 0 := by
  have : TotallyDisconnectedSpace X := ⟨fun _ _ _ => Set.subsingleton_of_subsingleton⟩
  have : Fintype X := Fintype.ofIsEmpty
  rw [eulerChar_eq_card, Fintype.card_eq_zero, Nat.cast_zero]

end Closure

section Ambient

variable {Y : Type} [TopologicalSpace Y]

/-- For `S ⊆ T ⊆ Y`, the subspace `{x : T | ↑x ∈ S}` of `T` is homeomorphic to the subspace `S`
of `Y`. -/
def preimageValHomeo {S T : Set Y} (h : S ⊆ T) : ↥((Subtype.val : T → Y) ⁻¹' S) ≃ₜ S where
  toFun x := ⟨x.1.1, x.2⟩
  invFun y := ⟨⟨y.1, h y.2⟩, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- For two open subsets of an ambient space. Let `U`, `V` be open in `Y`. If
`H_k(U; ℚ)`, `H_k(V; ℚ)` and `H_k(U ∩ V; ℚ)` are finite-dimensional and vanish for `k ≥ n`,
then `χ(U ∪ V) + χ(U ∩ V) = χ(U) + χ(V)`. -/
theorem eulerChar_union_of_isOpen {U V : Set Y} (hU : IsOpen U) (hV : IsOpen V) {n : ℕ}
    (fU : HasFiniteHomology U n) (fV : HasFiniteHomology V n)
    (fI : HasFiniteHomology ↥(U ∩ V) n) :
    eulerChar ↥(U ∪ V) + eulerChar ↥(U ∩ V) = eulerChar U + eulerChar V := by
  let eU := preimageValHomeo (T := U ∪ V) Set.subset_union_left
  let eV := preimageValHomeo (T := U ∪ V) Set.subset_union_right
  let eI : ↥(((Subtype.val : ↥(U ∪ V) → Y) ⁻¹' U) ∩ (Subtype.val ⁻¹' V)) ≃ₜ ↥(U ∩ V) :=
    preimageValHomeo (T := U ∪ V) (Set.inter_subset_left.trans Set.subset_union_left)
  have h := eulerChar_union (hU.preimage continuous_subtype_val)
    (hV.preimage continuous_subtype_val) (Set.eq_univ_of_forall fun x => x.2)
    (fU.of_homeomorph eU.symm) (fV.of_homeomorph eV.symm) (fI.of_homeomorph eI.symm)
  rwa [eulerChar_congr_of_homeomorph eU, eulerChar_congr_of_homeomorph eV,
    eulerChar_congr_of_homeomorph eI] at h

/-- For `U, V ⊆ Y`, the subspace `{x : U ∪ V | ↑x ∈ U ∩ V}` is homeomorphic to `U ∩ V`. -/
def interPreimageHomeo (U V : Set Y) :
    ↥(((Subtype.val : ↥(U ∪ V) → Y) ⁻¹' U) ∩ (Subtype.val ⁻¹' V)) ≃ₜ ↥(U ∩ V) :=
  preimageValHomeo (Set.inter_subset_left.trans Set.subset_union_left)

/-- For two open subsets of an ambient space. Let `U`, `V` be open in `Y`. If
`H_k(U ∩ V; ℚ)` is finite-dimensional and vanishes for `k ≥ n`, and `H_k(U; ℚ)`, `H_k(V; ℚ)`
are finite-dimensional and vanish for `k ≥ n + 1`, then so does `H_k(U ∪ V; ℚ)`. -/
theorem hasFiniteHomology_union_of_isOpen {U V : Set Y} (hU : IsOpen U) (hV : IsOpen V)
    {n : ℕ} (fI : HasFiniteHomology ↥(U ∩ V) n) (fU : HasFiniteHomology U (n + 1))
    (fV : HasFiniteHomology V (n + 1)) : HasFiniteHomology ↥(U ∪ V) (n + 1) :=
  hasFiniteHomology_union_succ (interior_union_of_isOpen (hU.preimage continuous_subtype_val)
      (hV.preimage continuous_subtype_val) (Set.eq_univ_of_forall fun x => x.2))
    (fI.of_homeomorph (interPreimageHomeo U V).symm)
    (fU.of_homeomorph (preimageValHomeo (T := U ∪ V) Set.subset_union_left).symm)
    (fV.of_homeomorph (preimageValHomeo (T := U ∪ V) Set.subset_union_right).symm)

end Ambient

section Sanity

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Sanity, disjoint union.** If `X` and `Y` have finite rational homology vanishing from
degree `n` on, then `χ(X ⊕ Y) = χ(X) + χ(Y)`; proved by `eulerChar_union` for the cover of
`X ⊕ Y` by the two open summands, whose intersection is empty. -/
theorem eulerChar_sum {n : ℕ} (fX : HasFiniteHomology X n) (fY : HasFiniteHomology Y n) :
    eulerChar (X ⊕ Y) = eulerChar X + eulerChar Y := by
  have eX := (Topology.IsEmbedding.inl (X := X) (Y := Y)).toHomeomorph
  have eY := (Topology.IsEmbedding.inr (X := X) (Y := Y)).toHomeomorph
  have : IsEmpty ↥(Set.range (Sum.inl : X → X ⊕ Y) ∩ Set.range Sum.inr) := by
    rw [Set.range_inl_inter_range_inr]
    exact Set.isEmpty_coe_sort.2 rfl
  have h := eulerChar_union isOpen_range_inl isOpen_range_inr Set.range_inl_union_range_inr
    (fX.of_homeomorph eX) (fY.of_homeomorph eY) ((hasFiniteHomology_of_isEmpty _).mono n.zero_le)
  rwa [eulerChar_of_isEmpty ↥(Set.range (Sum.inl : X → X ⊕ Y) ∩ Set.range Sum.inr), add_zero,
    ← eulerChar_congr_of_homeomorph eX,
    ← eulerChar_congr_of_homeomorph eY] at h

end Sanity

section Circle

open Real

/-- The open arc `{z ∈ S¹ | a < arg z < b}` of the unit circle. -/
def arc (a b : ℝ) : Set Circle := {z | a < Complex.arg z ∧ Complex.arg z < b}

/-- On the circle, `z ↦ arg z` is continuous at every `z` with `arg z < π`, i.e. away
from `-1`. -/
theorem continuousAt_arg_coe {z : Circle} (h : Complex.arg z < π) :
    ContinuousAt (fun w : Circle => Complex.arg w) z :=
  (Complex.continuousAt_arg (Complex.mem_slitPlane_iff_arg.2 ⟨h.ne, Circle.coe_ne_zero z⟩)).comp
    continuous_subtype_val.continuousAt

/-- An arc `{a < arg z < b}` with `b ≤ π` is open in the circle. -/
theorem isOpen_arc {a b : ℝ} (hb : b ≤ π) : IsOpen (arc a b) :=
  isOpen_iff_mem_nhds.2 fun _ hz =>
    (continuousAt_arg_coe (hz.2.trans_le hb)).preimage_mem_nhds (isOpen_Ioo.mem_nhds hz)

/-- For `-π ≤ a` and `b ≤ π`, `arg` is a homeomorphism from the arc `{a < arg z < b}` onto the
interval `(a, b)`; its inverse is `t ↦ exp(it)`. -/
def arcHomeo {a b : ℝ} (ha : -π ≤ a) (hb : b ≤ π) : arc a b ≃ₜ Set.Ioo a b where
  toFun z := ⟨Complex.arg z.1, z.2⟩
  invFun t := ⟨Circle.exp t.1, by
    change a < _ ∧ _ < b
    rw [Circle.arg_exp (ha.trans_lt t.2.1) (t.2.2.le.trans hb)]
    exact t.2⟩
  left_inv z := Subtype.ext (Circle.exp_arg z.1)
  right_inv t := Subtype.ext (Circle.arg_exp (ha.trans_lt t.2.1) (t.2.2.le.trans hb))
  continuous_toFun := (continuous_iff_continuousAt.2 fun z =>
    (continuousAt_arg_coe (z.2.2.trans_le hb)).comp
      continuous_subtype_val.continuousAt).subtype_mk _
  continuous_invFun := (Circle.exp.continuous.comp continuous_subtype_val).subtype_mk _

/-- A non-empty arc `{a < arg z < b}` with `-π ≤ a < b ≤ π` is contractible. -/
theorem contractibleSpace_arc {a b : ℝ} (ha : -π ≤ a) (hab : a < b) (hb : b ≤ π) :
    ContractibleSpace (arc a b) :=
  have : ContractibleSpace (Set.Ioo a b) :=
    (convex_Ioo a b).contractibleSpace (Set.nonempty_Ioo.2 hab)
  (arcHomeo ha hb).contractibleSpace

/-- On the circle, `arg z = π` exactly at `z = -1`. -/
theorem arg_eq_pi_iff {z : Circle} : Complex.arg z = π ↔ z = -1 := by
  have h : Complex.arg ((-1 : Circle) : ℂ) = π := by
    rw [Circle.coe_neg, Circle.coe_one, Complex.arg_neg_one]
  rw [← h]
  exact Circle.arg_eq_arg

/-- The arc `{-π < arg z < π}` is the circle without the point `-1`. -/
theorem mem_arc_iff_ne {z : Circle} : z ∈ arc (-π) π ↔ z ≠ -1 := by
  rw [Ne, ← arg_eq_pi_iff]
  exact ⟨fun h => h.2.ne, fun h => ⟨Complex.neg_pi_lt_arg _, (Complex.arg_le_pi _).lt_of_ne h⟩⟩

/-- The first arc of the cover of the circle: the circle without `-1`. -/
def arcA : Set Circle := arc (-π) π

/-- The second arc of the cover of the circle: the circle without `1`, i.e. `-arcA`. -/
def arcB : Set Circle := {z | -z ∈ arcA}

/-- `z ↦ -z` is a homeomorphism from `arcB` onto `arcA`. -/
def arcBHomeo : arcB ≃ₜ arcA := (Homeomorph.neg Circle).sets rfl

/-- `arcA` is contractible. -/
theorem contractibleSpace_arcA : ContractibleSpace arcA :=
  contractibleSpace_arc le_rfl (neg_lt_self pi_pos) le_rfl

/-- `arcB` is contractible. -/
theorem contractibleSpace_arcB : ContractibleSpace arcB :=
  have := contractibleSpace_arcA
  arcBHomeo.contractibleSpace

/-- `arcA` is open. -/
theorem isOpen_arcA : IsOpen arcA := isOpen_arc le_rfl

/-- `arcB` is open. -/
theorem isOpen_arcB : IsOpen arcB := isOpen_arcA.preimage continuous_neg

/-- The two arcs cover the circle. -/
theorem arcA_union_arcB : arcA ∪ arcB = Set.univ := by
  refine Set.eq_univ_of_forall fun z => ?_
  by_cases h : z = -1
  · refine Or.inr (mem_arc_iff_ne.2 ?_)
    rw [h, neg_neg]
    exact (Circle.neg_ne_self 1).symm
  · exact Or.inl (mem_arc_iff_ne.2 h)

/-- The two arcs meet in two arcs: `arcA ∩ arcB` is the union of the open upper half circle
`{0 < arg z < π}` and the open lower half circle `{-π < arg z < 0}`. -/
theorem arcA_inter_arcB : arcA ∩ arcB = arc 0 π ∪ arc (-π) 0 := by
  ext z
  have h₁ := Complex.neg_pi_lt_arg (z : ℂ)
  have h₂ := Complex.arg_le_pi (z : ℂ)
  have e₁ : z ∈ arcA ↔ Complex.arg z ≠ π := mem_arc_iff_ne.trans (not_congr arg_eq_pi_iff.symm)
  have e₂ : z ∈ arcB ↔ Complex.arg z ≠ 0 :=
    (mem_arc_iff_ne (z := -z)).trans (not_congr (neg_inj.trans Circle.arg_eq_zero.symm))
  rw [Set.mem_inter_iff, e₁, e₂, Set.mem_union]
  change _ ↔ (0 < Complex.arg z ∧ Complex.arg z < π) ∨ (-π < Complex.arg z ∧ Complex.arg z < 0)
  constructor
  · rintro ⟨hπ, h0⟩
    rcases h0.lt_or_gt with h | h
    · exact Or.inr ⟨h₁, h⟩
    · exact Or.inl ⟨h, h₂.lt_of_ne hπ⟩
  · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
    · exact ⟨h'.ne, h.ne'⟩
    · exact ⟨(h'.trans pi_pos).ne, h'.ne⟩

/-- The upper and lower open half circles are disjoint. -/
instance isEmpty_halves : IsEmpty ↥(arc 0 π ∩ arc (-π) 0) :=
  ⟨fun z => lt_irrefl _ (z.2.1.1.trans z.2.2.2)⟩

/-- The upper half circle `{0 < arg z < π}` is contractible. -/
theorem contractibleSpace_upper : ContractibleSpace (arc 0 π) :=
  contractibleSpace_arc (neg_nonpos.2 pi_pos.le) pi_pos le_rfl

/-- The lower half circle `{-π < arg z < 0}` is contractible. -/
theorem contractibleSpace_lower : ContractibleSpace (arc (-π) 0) :=
  contractibleSpace_arc le_rfl (neg_lt_zero.2 pi_pos) pi_pos.le

/-- The union of the two open half circles has finite rational homology vanishing from
degree `1` on (by `hasFiniteHomology_union_of_isOpen`, over the empty intersection). -/
theorem hasFiniteHomology_halves : HasFiniteHomology ↥(arc 0 π ∪ arc (-π) 0) 1 :=
  have := contractibleSpace_upper
  have := contractibleSpace_lower
  hasFiniteHomology_union_of_isOpen (n := 0) (isOpen_arc le_rfl) (isOpen_arc pi_pos.le)
    (hasFiniteHomology_of_isEmpty ↥(arc 0 π ∩ arc (-π) 0)) (hasFiniteHomology_of_contractible _)
    (hasFiniteHomology_of_contractible _)

/-- The union of the two open half circles has Euler characteristic `2 = 1 + 1`: the disjoint
case of `eulerChar_union_of_isOpen`. -/
theorem eulerChar_halves : eulerChar ↥(arc 0 π ∪ arc (-π) 0) = 2 := by
  have := contractibleSpace_upper
  have := contractibleSpace_lower
  have h := eulerChar_union_of_isOpen (U := arc 0 π) (V := arc (-π) 0) (n := 1)
    (isOpen_arc le_rfl) (isOpen_arc pi_pos.le)
    (hasFiniteHomology_of_contractible _) (hasFiniteHomology_of_contractible _)
    ((hasFiniteHomology_of_isEmpty _).mono zero_le_one)
  rw [eulerChar_of_isEmpty ↥(arc 0 π ∩ arc (-π) 0), add_zero,
    eulerChar_of_contractible ↥(arc 0 π), eulerChar_of_contractible ↥(arc (-π) 0)] at h
  rw [h]
  norm_num

/-- The circle has finite rational homology vanishing from degree `2` on: the two contractible
arcs `arcA`, `arcB` meet in the two half circles (`hasFiniteHomology_union_succ`). -/
theorem hasFiniteHomology_circle : HasFiniteHomology Circle 2 :=
  have := contractibleSpace_arcA
  have := contractibleSpace_arcB
  hasFiniteHomology_union_succ (n := 1)
    (interior_union_of_isOpen isOpen_arcA isOpen_arcB arcA_union_arcB)
    (by rw [arcA_inter_arcB]; exact hasFiniteHomology_halves)
    ((hasFiniteHomology_of_contractible _).mono one_le_two)
    ((hasFiniteHomology_of_contractible _).mono one_le_two)

/-- **Sanity, a computed example with a non-empty intersection.** The circle has Euler
characteristic `0`, from `eulerChar_union` for the cover by the arcs `arcA`, `arcB`
(each `χ = 1`) meeting in two arcs (`χ = 2`): `χ(S¹) + 2 = 1 + 1`. -/
theorem eulerChar_circle_of_arcs : eulerChar Circle = 0 := by
  have := contractibleSpace_arcA
  have := contractibleSpace_arcB
  have h := eulerChar_union isOpen_arcA isOpen_arcB arcA_union_arcB (n := 1)
    (hasFiniteHomology_of_contractible _) (hasFiniteHomology_of_contractible _)
    (by rw [arcA_inter_arcB]; exact hasFiniteHomology_halves)
  rw [arcA_inter_arcB, eulerChar_halves, eulerChar_of_contractible ↥arcA,
    eulerChar_of_contractible ↥arcB] at h
  omega

end Circle

end EulerCharModels
