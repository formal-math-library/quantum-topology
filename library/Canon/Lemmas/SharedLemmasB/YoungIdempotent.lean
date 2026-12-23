/-
The Young idempotents of the Hecke algebra and the Young morphisms of a braided category.
-/
import Canon.Homfly.YoungIdempotent
import Canon.Skein.Hecke.MarkovTrace
import Canon.Lemmas.Braid.SortBraid
import Canon.Lemmas.Burau.Transposed
import Canon.Lemmas.Hecke.PermBraid
import Canon.Lemmas.Hecke.SkeinBridge
import Canon.Lemmas.Homfly.SUNSkein.YoungLink
import Canon.Lemmas.QuantumGroup.QNumber

/-!
# Young idempotents in the Hecke algebra and on tensor powers

The Young idempotent of a diagram `μ` is formed twice: `HeckeAlgebra.youngIdempotent` is an element
of the Hecke algebra on `|μ|` strands, and `Homfly.youngMorphism` an endomorphism of the tensor
power `X^(⊗|μ|)` of an object of a linear braided category.  When the Hecke algebra acts on the
tensor power, the generators by the braiding and a product `a b` by `a` followed by `b`, the first
acts as the second.

## Main results

* `SharedLemmasB.YoungIdempotent.existsUnique_action`: there is one such action where the braiding
  of `X` satisfies the crossing relation.
* `SharedLemmasB.YoungIdempotent.map_youngIdempotent`: the Young idempotent acts as the Young
  morphism.
-/

universe w v u

open CategoryTheory MonoidalCategory MulOpposite HeckeAlgebra

namespace SharedLemmasB.YoungIdempotent

variable {k : Type w} [Field k] (x : kˣ) (N : ℕ)

/-- The two quantum integers agree. -/
theorem quantumInt_eq_qInt (j : ℕ) : quantumInt x N j = QuantumGroup.qInt (x ^ N) (j : ℤ) := by
  rw [quantumInt, QuantumGroup.qInt_natCast]
  exact Finset.sum_congr rfl fun i _ => by rw [← zpow_natCast x N, ← zpow_mul]

/-- The two products of the quantum hook lengths agree. -/
theorem hookNumber_eq_hookProduct (μ : YoungDiagram) :
    hookNumber x N μ = Homfly.hookProduct (x ^ N) μ := by
  refine Finset.prod_congr rfl fun c hc => ?_
  rw [quantumInt_eq_qInt]
  have h1 : c.2 < μ.rowLen c.1 := YoungDiagram.mem_iff_lt_rowLen.1 hc
  have h2 : c.1 < μ.colLen c.2 := YoungDiagram.mem_iff_lt_colLen.1 hc
  congr 2
  rw [YoungDiagram.hookLength]
  omega

/-- In the order of the columns the cells are read as those of the transposed diagram. -/
theorem toLex_swap_readingCell (μ : YoungDiagram) (b : Fin μ.cells.card) :
    toLex (readingCell μ ((μ.transposeReading rfl)⁻¹ b)).swap =
      (μ.transpose.readingEquiv (YoungDiagram.card_cells_transpose μ) b : ℕ ×ₗ ℕ) := by
  have h : ∀ a, (readingCell μ a).swap = ofLex
      (μ.transpose.readingEquiv (YoungDiagram.card_cells_transpose μ)
        (μ.transposeReading rfl a) : ℕ ×ₗ ℕ) := fun a => by
    simp [YoungDiagram.transposeReading, readingCell, YoungDiagram.readingEquiv]
  rw [h]
  simp

/-- The column reading is the inverse of the passage to the reading of the transposed diagram. -/
theorem columnReading_eq (μ : YoungDiagram) :
    columnReading μ = (μ.transposeReading rfl)⁻¹ := by
  have h : StrictMono fun b => toLex (readingCell μ ((μ.transposeReading rfl)⁻¹ b)).swap :=
    fun a b hab => by
      simp only [toLex_swap_readingCell]
      exact (μ.transpose.readingEquiv (YoungDiagram.card_cells_transpose μ)).lt_iff_lt.2 hab
  exact (Tuple.eq_sort_iff.2 ⟨h.monotone, fun i j hij he => absurd he (h hij).ne⟩).symm

section Action

variable {x N} {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] {X : C} {n : ℕ}
  {ψ : SlNParam x N n →ₐ[k] (End (BraidRep.tensorPow X n))ᵐᵒᵖ}

/-- The element of a permutation acts as the positive braid of the inverse permutation. -/
theorem map_permBraid
    (hψ : ∀ i, ψ (generator x N n i) = op (Homfly.braidEnd X n (Braid.BraidGroup.σ i)))
    (π : Equiv.Perm (Fin n)) :
    ψ (permBraid x N n π) = op (Homfly.braidEnd X n (Hecke.positivePermBraid π⁻¹)) := by
  rcases n with _ | m
  · rw [Subsingleton.elim π 1, permBraid_one, map_one, inv_one]
    exact (congrArg op (map_one (Homfly.braidEnd X 0))).symm
  · obtain ⟨w, hw, hr⟩ := Garside.Perm.exists_isReduced π
    have hrev : Garside.Perm.wordPerm w.reverse = π⁻¹ := by
      rw [← hw, Garside.Perm.wordPerm, Garside.Perm.wordPerm, List.prod_inv_reverse,
        List.map_reverse, List.map_map]
      exact congrArg (fun l => (List.reverse l).prod) (List.map_congr_left fun i _ =>
        eq_inv_of_mul_eq_one_left (Garside.Perm.adjSwap_mul_self i))
    have hr' : Garside.Perm.IsReduced w.reverse := by
      rw [Garside.Perm.IsReduced, hrev, Garside.Perm.invCount_inv, ← hw, hr, List.length_reverse]
    rw [permBraid_eq_prod (n := m + 1) (w := w) x N hw
        (by rw [permLength_eq_invCount, ← hw]; exact hr.symm),
      map_list_prod, List.map_map, Hecke.positivePermBraid, ← hrev,
      Garside.Perm.permBraid_wordPerm (Braid.braidRel_σ m) hr', map_list_prod, op_list_prod,
      List.map_map, List.map_map, ← List.map_reverse, List.reverse_reverse]
    exact congrArg List.prod (List.map_congr_left fun i _ => hψ i)

/-- The sum over a Young subgroup acts as the same sum of braids. -/
theorem map_sum_permBraid
    (hψ : ∀ i, ψ (generator x N n i) = op (Homfly.braidEnd X n (Braid.BraidGroup.σ i)))
    {ν : YoungDiagram} (h : ν.cells.card = n) (c : k) {F : Finset (Equiv.Perm (Fin n))}
    (hF : ∀ π, π ∈ F ↔ π ∈ ν.rowStabilizer h) :
    ψ (∑ π ∈ F, c ^ permLength π • permBraid x N n π) =
      op (Homfly.braidSumEnd k X n (Homfly.rowSum c ν h)) := by
  rw [map_sum, Homfly.rowSum, map_sum, Finset.op_sum]
  refine Finset.sum_equiv (Equiv.inv _) (fun π => by simp [hF]) fun π _ => ?_
  rw [map_smul, map_permBraid hψ, permLength_eq_invCount, Homfly.braidSumEnd,
    MonoidAlgebra.lift_single, Equiv.inv_apply, Garside.Perm.invCount_inv, op_smul]

/-- The symmetriser of the rows acts as that of the tensor power. -/
theorem map_youngRowSymmetrizer {μ : YoungDiagram}
    {ψ : SlNParam x N μ.cells.card →ₐ[k] (End (BraidRep.tensorPow X μ.cells.card))ᵐᵒᵖ}
    (hψ : ∀ i, ψ (generator x N _ i) = op (Homfly.braidEnd X _ (Braid.BraidGroup.σ i))) :
    ψ (youngRowSymmetrizer x N μ) = op (Homfly.youngRows x⁻¹ (x ^ N) X μ) := by
  have h := map_sum_permBraid hψ (ν := μ) rfl ((x : k) ^ (N + 1))
    (F := Finset.univ.filter fun π => ∀ a, (readingCell μ (π a)).1 = (readingCell μ a).1)
    fun π => by simp only [Finset.mem_filter_univ]; rfl
  rw [youngRowSymmetrizer, map_smul, Homfly.youngRows, op_smul]
  simp only [pow_mul]
  rw [h]
  congr 2
  · rw [← zpow_natCast x N, ← zpow_mul]
    push_cast
    rw [mul_neg]
  · rw [inv_inv, Units.val_mul, Units.val_pow_eq_pow_val, pow_succ']

/-- The antisymmetriser of the columns acts as that of the tensor power. -/
theorem map_youngColumnAntisymmetrizer {μ : YoungDiagram}
    {ψ : SlNParam x N μ.cells.card →ₐ[k] (End (BraidRep.tensorPow X μ.cells.card))ᵐᵒᵖ}
    (hψ : ∀ i, ψ (generator x N _ i) = op (Homfly.braidEnd X _ (Braid.BraidGroup.σ i))) :
    ψ (youngColumnAntisymmetrizer x N μ) = op (Homfly.youngColumns x⁻¹ (x ^ N) X μ) := by
  have hF : ∀ π : Equiv.Perm (Fin μ.cells.card),
      (π ∈ Finset.univ.filter fun π => ∀ c, (readingCell μ (columnReading μ (π c))).2 =
        (readingCell μ (columnReading μ c)).2) ↔
      π ∈ μ.transpose.rowStabilizer (YoungDiagram.card_cells_transpose μ) := fun π => by
    have h : ∀ c, (readingCell μ (columnReading μ c)).2 = (ofLex (μ.transpose.readingEquiv
        (YoungDiagram.card_cells_transpose μ) c : ℕ ×ₗ ℕ)).1 := fun c => by
      rw [← toLex_swap_readingCell, columnReading_eq]
      rfl
    simp only [Finset.mem_filter_univ, h]
    rfl
  have h := map_sum_permBraid hψ (YoungDiagram.card_cells_transpose μ)
    (-((x ^ (1 - (N : ℤ)) : kˣ) : k)) hF
  have hP : ψ (permBraid x N _ (columnReading μ)) =
      op (BraidRep.rep X _ (Hecke.positivePermBraid (μ.transposeReading rfl))).hom := by
    rw [map_permBraid hψ, columnReading_eq, inv_inv]
    rfl
  have hI : ψ (Ring.inverse (permBraid x N _ (columnReading μ))) =
      op (BraidRep.rep X _ (Hecke.positivePermBraid (μ.transposeReading rfl))).inv := by
    have h1 := congrArg ψ (permBraid_mul_inverse x N (columnReading μ)).1
    rw [map_mul, hP, map_one] at h1
    exact (left_inv_eq_right_inv (congrArg op (Iso.inv_hom_id _)) h1).symm
  rw [youngColumnAntisymmetrizer, map_mul, map_mul, hP, hI, map_smul, h, Homfly.youngColumns,
    mul_smul_comm, smul_mul_assoc, op_smul]
  congr 1
  · rw [← Nat.cast_sum, ← Units.val_pow_eq_pow_val, zpow_natCast, ← pow_mul]
  · have e : (-((x ^ (1 - (N : ℤ)) : kˣ) : k)) = -(↑(x⁻¹ * x ^ N)⁻¹ : k) := by
      rw [mul_inv_rev, inv_inv, zpow_sub, zpow_one, zpow_natCast, mul_comm]
    rw [e]
    exact congrArg op (Category.assoc _ _ _)

/-- **The Young idempotent acts as the Young morphism.** -/
theorem map_youngIdempotent {μ : YoungDiagram}
    {ψ : SlNParam x N μ.cells.card →ₐ[k] (End (BraidRep.tensorPow X μ.cells.card))ᵐᵒᵖ}
    (hψ : ∀ i, ψ (generator x N _ i) = op (Homfly.braidEnd X _ (Braid.BraidGroup.σ i))) :
    ψ (youngIdempotent x N μ) = op (Homfly.youngMorphism x⁻¹ (x ^ N) X μ) := by
  rw [youngIdempotent, youngQuasiIdempotent, map_smul, map_mul, map_youngRowSymmetrizer hψ,
    map_youngColumnAntisymmetrizer hψ, ← op_mul, Homfly.youngMorphism, hookNumber_eq_hookProduct,
    op_smul]
  rfl

variable (x N) in
/-- Where the braiding of `X` satisfies the crossing relation, there is exactly one such action of
the Hecke algebra. -/
theorem existsUnique_action [MonoidalPreadditive C] [MonoidalLinear k C]
    (hX : (x : k) • (β_ X X).hom - (↑x⁻¹ : k) • (β_ X X).inv =
      ((x : k) ^ N - ((x : k) ^ N)⁻¹) • 𝟙 (X ⊗ X)) (n : ℕ) :
    ∃! ψ : SlNParam x N n →ₐ[k] (End (BraidRep.tensorPow X n))ᵐᵒᵖ,
      ∀ i, ψ (generator x N n i) = op (Homfly.braidEnd X n (Braid.BraidGroup.σ i)) := by
  have hσ : ∀ i, (MonoidHom.op (Homfly.braidEnd X n)).comp (Braid.BraidGroup.reverse n)
      (Braid.BraidGroup.σ i) = op (Homfly.braidEnd X n (Braid.BraidGroup.σ i)) := fun i => by
    rw [MonoidHom.comp_apply, Braid.BraidGroup.reverse_σ]
    rfl
  refine ⟨(Homfly.SkeinAlgebra.lift ((x⁻¹ : kˣ) : k)⁻¹ _
    ((MonoidHom.op (Homfly.braidEnd X n)).comp (Braid.BraidGroup.reverse n)) fun i => ?_).comp
      (toSkeinAlgebra x⁻¹ _ n), fun i => ?_, fun ψ hψ => algHom_ext_T _ _ _ fun i => ?_⟩
  · have h := congrArg op (Homfly.braidEnd_skein x⁻¹ _ X (by rw [inv_inv]; exact hX) n i)
    have hσ' : (MonoidHom.op (Homfly.braidEnd X n)).comp (Braid.BraidGroup.reverse n)
        (Braid.BraidGroup.σ i)⁻¹ = op (Homfly.braidEnd X n (Braid.BraidGroup.σ i)⁻¹) := by
      rw [MonoidHom.comp_apply, map_inv, Braid.BraidGroup.reverse_σ]
      rfl
    rw [hσ, hσ', ← Units.val_inv_eq_inv_val]
    exact h
  · rw [AlgHom.comp_apply, toSkeinAlgebra_T, Homfly.SkeinAlgebra.lift_ofBraid, hσ]
  · rw [AlgHom.comp_apply, toSkeinAlgebra_T, Homfly.SkeinAlgebra.lift_ofBraid, hσ]
    exact hψ i

end Action

end SharedLemmasB.YoungIdempotent
