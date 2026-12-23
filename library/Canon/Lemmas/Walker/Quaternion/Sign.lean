/-
The sign of the irreducible meeting in a Heegaard splitting with the quaternion group.
-/
import Canon.Lemmas.SU2Rep.QuaternionConj
import Canon.Lemmas.Walker.Meeting.Restriction
import Canon.Lemmas.Walker.Quaternion.Words

/-!
# The sign of the quaternion class

The representation spaces of the two free groups of the splitting
`ComparisonTheorems.Walker.Quaternion.IsSplitting` have one irreducible class in common.  The values of
its representations are quaternion units, so the matrix whose determinant gives the sign
(`ComparisonTheorems.Walker.meetingMatrix`) has integer entries and splits into three blocks, one for each
coordinate of `su(2)`.

## Main results

* `ComparisonTheorems.Walker.Quaternion.IsSplitting.intersectionSign_eq`: the sign is `-1`.
-/

open Matrix Casson Casson.HeegaardSign SU2Rep Casson.IsCassonOrientation
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.Walker.Quaternion

variable {g : ℕ} {Γ G₁ G₂ : Type*} [Group Γ] [Group G₁] [Group G₂] {a b : Fin 2 → Γ} {j₁ : Γ →* G₁}
  {j₂ : Γ →* G₂} {x₁ : FreeGroupBasis (Fin 2) G₁} {x₂ : FreeGroupBasis (Fin 2) G₂}

/-- Conjugation by a product. -/
theorem conj_mul (U V : specialUnitaryGroup (Fin 2) ℂ) (Y : Matrix (Fin 2) (Fin 2) ℂ) :
    (U * V).1 * Y * (U * V)⁻¹.1 = U.1 * (V.1 * Y * V⁻¹.1) * U⁻¹.1 := by
  rw [_root_.mul_inv_rev]
  simp only [Submonoid.coe_mul, Matrix.mul_assoc]

/-! ### Crossed homomorphisms on the surface -/

/-- The coordinates on the surface of a crossed homomorphism of the first free group. -/
theorem IsSplitting.slotCoords_fst (h : IsSplitting a b j₁ j₂ x₁ x₂)
    {X : G₁ → Matrix (Fin 2) (Fin 2) ℂ} (hX : X ∈ cocycles (fstRep x₁)) {ξ : Fin 2 × Fin 3 → ℝ}
    (hξ : ∀ i, X (x₁ i) = su2Family _ ξ i) (i : Fin 2) (l : Fin 3) :
    slotCoords a b (X ∘ j₁) ((i, 0), l) = ξ (i, l) ∧ slotCoords a b (X ∘ j₁) ((i, 1), l) = 0 := by
  simp only [slotCoords_apply, letters, Function.comp_apply, cons_val_zero, cons_val_one, h.fst_a,
    h.fst_b, hξ, cocycle_one _ hX, map_zero, su2CoordLin_su2Family, and_self]

/-- The coordinates on the surface of a crossed homomorphism of the second free group. -/
theorem IsSplitting.slotCoords_snd (h : IsSplitting a b j₁ j₂ x₁ x₂)
    {X : G₂ → Matrix (Fin 2) (Fin 2) ℂ} (hX : X ∈ cocycles (sndRep x₂)) {ξ : Fin 2 × Fin 3 → ℝ}
    (hξ : ∀ i, X (x₂ i) = su2Family _ ξ i) (l : Fin 3) :
    slotCoords a b (X ∘ j₂) ((0, 0), l) = ξ (0, l) ∧
    slotCoords a b (X ∘ j₂) ((0, 1), l) = ![-2 * ξ (0, 0), -2 * ξ (1, 1), 0] l ∧
    slotCoords a b (X ∘ j₂) ((1, 0), l) =
      ![ξ (1, 0) - ξ (0, 0), ξ (0, 1) - ξ (1, 1), ξ (0, 2) - ξ (1, 2)] l ∧
    slotCoords a b (X ∘ j₂) ((1, 1), l) = ![0, 2 * ξ (1, 1), 2 * (ξ (1, 2) - ξ (0, 2))] l := by
  have e0 : sndRep x₂ (x₂ 0) = diagI := by simp [sndRep]
  have e1 : sndRep x₂ (x₂ 1) = rotJ := by simp [sndRep]
  simp only [slotCoords_apply, letters, Function.comp_apply, cons_val_zero, cons_val_one,
    h.snd_a_zero, h.snd_a_one, h.snd_b_zero, h.snd_b_one, hX.2, cocycle_inv _ hX.2, hξ, map_mul,
    map_inv, e0, e1, conj_mul, inv_inv, su2Family_apply, diagI_conj_su2Mat, rotJ_conj_su2Mat,
    inv_diagI_conj_su2Mat, inv_rotJ_conj_su2Mat, su2Mat_neg, su2Mat_add]
  fin_cases l <;> simp [su2CoordLin_zero, su2CoordLin_one, su2CoordLin_two, su2Mat]
  all_goals constructorm* _ ∧ _ <;> ring

/-! ### The relator and conjugation -/

/-- The derivative of a commutator whose second factor has the value `1`. -/
theorem tangent_commutator {x : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ} (ξ : Slot g → ℝ)
    (u : FreeGroup (Fin g × Fin 2)) {v : FreeGroup (Fin g × Fin 2)} (hv : FreeGroup.lift x v = 1) :
    tangent x ξ (u * v * u⁻¹ * v⁻¹) =
      (FreeGroup.lift x u).1 * tangent x ξ v * (FreeGroup.lift x u)⁻¹.1 - tangent x ξ v := by
  have h := tangent_mul x ξ (u * v * u⁻¹ * v⁻¹) (v * u)
  rw [show u * v * u⁻¹ * v⁻¹ * (v * u) = u * v by group, tangent_mul, tangent_mul x ξ v u,
    show FreeGroup.lift x (u * v * u⁻¹ * v⁻¹) = 1 by simp [hv], hv] at h
  simp only [OneMemClass.coe_one, inv_one, Matrix.one_mul, Matrix.mul_one] at h
  rw [eq_sub_iff_add_eq]
  refine add_right_cancel (b := tangent x ξ u) ?_
  rw [add_assoc, ← h, add_comm]

/-- For each coordinate a slot in which conjugation by the quaternion units changes its sign. -/
def pivot (l : Fin 3) : Fin 2 × Fin 3 := (![1, 0, 0] l, l)

/-- The normals: one of the letters `b` moves in the direction of each coordinate. -/
def normals : Matrix (Slot 2) (Fin 3) ℝ :=
  (Matrix.of fun l => (Pi.single (((pivot l).1, 1), l) 1 : Slot 2 → ℝ))ᵀ

/-- The conditions: a coordinate of a letter of the second free group is given, for each of the
three coordinates. -/
def conditions : Matrix (Fin 3) (Fin 2 × Fin 3) ℝ :=
  -Matrix.of fun l => (Pi.single (pivot l) 1 : Fin 2 × Fin 3 → ℝ)

/-- The derivative of the relator on the normals. -/
theorem IsSplitting.relatorMatrix_mul (h : IsSplitting a b j₁ j₂ x₁ x₂) :
    relatorMatrix (letterTuple a b ((fstRep x₁).comp j₁)) * normals = (-2 : ℝ) • 1 := by
  have hx : letterTuple a b ((fstRep x₁).comp j₁) =
      fun k => ![![diagI, diagI⁻¹ * rotJ] k.1, 1] k.2 := by
    funext ⟨i, q⟩
    fin_cases q <;> simp [letterTuple, letters, h.fst_a, h.fst_b, fstRep]
  have hl : ∀ x (ξ : Slot 2 → ℝ) k, tangent x ξ (FreeGroup.of k) = su2Family _ ξ k :=
    fun x ξ k => freeCocycle_of _ _ k
  ext t l
  change (relatorMatrix _ *ᵥ Pi.single (((pivot l).1, 1), l) 1) t = _
  rw [hx, relatorMatrix, LinearMap.toMatrix'_mulVec, relatorLin_apply, relator_eq_prod]
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, letterA, letterB]
  rw [tangent_mul, mul_one, tangent_commutator _ _ (by simp), tangent_commutator _ _ (by simp)]
  simp only [map_mul _ (_ * _), map_inv, FreeGroup.lift_apply_of, hl, Fin.succ_zero_eq_one,
    cons_val_zero, cons_val_one, conj_mul, su2Family_apply, diagI_conj_su2Mat, rotJ_conj_su2Mat]
  fin_cases t <;> fin_cases l <;>
    simp [pivot, su2Mat, su2CoordLin_zero, su2CoordLin_one, su2CoordLin_two, coe_diagI,
      coe_inv_diagI] <;> norm_num

/-- The conditions on the directions of conjugation. -/
theorem conditions_mul :
    conditions * Matrix.of (fun p l => sideCoords x₂ (orbitCocycle (sndRep x₂) l) p) =
      (-2 : ℝ) • 1 := by
  have e0 : sndRep x₂ (x₂ 0) = diagI := by simp [sndRep]
  have e1 : sndRep x₂ (x₂ 1) = rotJ := by simp [sndRep]
  ext t l
  rw [conditions, Matrix.neg_mul, Matrix.neg_apply, Matrix.mul_apply]
  simp only [of_apply, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  change -su2CoordLin (pivot t).2 (orbitCocycle _ _ (x₂ (pivot t).1)) = _
  fin_cases t <;> fin_cases l <;>
    simp [pivot, orbitCocycle, e0, e1, su2Basis, su2Mat, su2CoordLin_zero, su2CoordLin_one,
      su2CoordLin_two, coe_diagI, coe_inv_diagI, coe_rotJ, coe_inv_rotJ] <;> norm_num

/-! ### The matrix -/

/-- The rows of the matrix, and its columns, sorted by the coordinate. -/
def sorted : Slot 2 ⊕ Fin 3 ≃ Fin 5 × Fin 3 where
  toFun := Sum.elim (fun p => (![![0, 1], ![2, 3]] p.1.1 p.1.2, p.2)) fun l => (4, l)
  invFun q := ![Sum.inl ((0, 0), q.2), Sum.inl ((0, 1), q.2), Sum.inl ((1, 0), q.2),
    Sum.inl ((1, 1), q.2), Sum.inr q.2] q.1
  left_inv := by decide
  right_inv := by decide

/-- The blocks of the matrix, one for each coordinate. -/
def block : Fin 3 → Matrix (Fin 5) (Fin 5) ℝ :=
  ![!![1, 0, 1, 0, 0; 0, 0, -2, 0, 0; 0, 1, -1, 1, 0; 0, 0, 0, 0, 1; 0, 0, 0, 1, 0],
    !![1, 0, 1, 0, 0; 0, 0, 0, -2, 1; 0, 1, 1, -1, 0; 0, 0, 0, 2, 0; 0, 0, 1, 0, 0],
    !![1, 0, 1, 0, 0; 0, 0, 0, 0, 1; 0, 1, 1, -1, 0; 0, 0, -2, 2, 0; 0, 0, 1, 0, 0]]

/-- The determinant of the blocks. -/
theorem det_blockDiagonal_block : (blockDiagonal block).det = -8 := by
  rw [det_blockDiagonal, Fin.prod_univ_three]
  simp [block, det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  norm_num

/-- The matrix of the meeting consists of the three blocks. -/
theorem IsSplitting.meetingMatrix_eq (h : IsSplitting a b j₁ j₂ x₁ x₂)
    {f₁ : Fin 2 × Fin 3 → G₁ → Matrix (Fin 2) (Fin 2) ℂ} (hf₁ : ∀ p, f₁ p ∈ cocycles (fstRep x₁))
    (hfc₁ : ∀ p i, f₁ p (x₁ i) = su2Family (Fin 2) (Pi.single p 1) i)
    {f₂ : Fin 2 × Fin 3 → G₂ → Matrix (Fin 2) (Fin 2) ℂ} (hf₂ : ∀ p, f₂ p ∈ cocycles (sndRep x₂))
    (hfc₂ : ∀ p i, f₂ p (x₂ i) = su2Family (Fin 2) (Pi.single p 1) i) :
    (meetingMatrix (Matrix.of fun s p => slotCoords a b (f₁ p ∘ j₁) s)
      (Matrix.of fun s p => slotCoords a b (f₂ p ∘ j₂) s) normals 0 conditions).submatrix
        sorted.symm sorted.symm = blockDiagonal block := by
  have hs₁ : ∀ q : Fin 2, (sides 2).symm (0, q) = Sum.inl q := by decide
  have hs₂ : ∀ q : Fin 2, (sides 2).symm (1, q) = Sum.inr q := by decide
  have e₁ := fun p => h.slotCoords_fst (hf₁ p) (hfc₁ p)
  have e₂ := fun p => h.slotCoords_snd (hf₂ p) (hfc₂ p)
  ext ⟨r, l⟩ ⟨c, l'⟩
  fin_cases r <;> fin_cases c <;>
    simp [sorted, meetingMatrix, sideSlots, hs₁, hs₂, e₁, e₂, blockDiagonal_apply, normals,
      conditions]
  all_goals fin_cases l <;> fin_cases l' <;> simp [block, pivot]

/-- **The sign of the quaternion class** is `-1`. -/
theorem IsSplitting.intersectionSign_eq [HasTraceCharts G₁ (3 * 2 - 3)]
    [HasTraceCharts G₂ (3 * 2 - 3)] [HasTraceCharts Γ (6 * 2 - 6)]
    (h : IsSplitting a b j₁ j₂ x₁ x₂)
    {o₁ : Manifold.Orientation (𝓡 (3 * 2 - 3)) (irreducibleLocus G₁)}
    {o₂ : Manifold.Orientation (𝓡 (3 * 2 - 3)) (irreducibleLocus G₂)}
    {oS : Manifold.Orientation (𝓡 (6 * 2 - 6)) (irreducibleLocus Γ)}
    (ho₁ : IsPresentationOrientation x₁ (fun i : Fin 0 => i.elim0) (MonoidHom.id _) o₁)
    (ho₂ : IsPresentationOrientation x₂ (fun i : Fin 0 => i.elim0) (MonoidHom.id _) o₂)
    (hoS : IsSymplecticOrientation a b oS)
    {r₁ : irreducibleLocus G₁ → irreducibleLocus Γ} {r₂ : irreducibleLocus G₂ → irreducibleLocus Γ}
    (hr₁ : ∀ σ (hσ : RepSpace.mk σ ∈ irreducibleLocus G₁),
      (r₁ ⟨_, hσ⟩).1 = RepSpace.mk (σ.comp j₁))
    (hr₂ : ∀ σ (hσ : RepSpace.mk σ ∈ irreducibleLocus G₂),
      (r₂ ⟨_, hσ⟩).1 = RepSpace.mk (σ.comp j₂)) :
    Manifold.intersectionSign o₁ o₂ oS r₁ r₂ ⟨RepSpace.mk (fstRep x₁), mk_fstRep_mem x₁⟩
      ⟨RepSpace.mk (sndRep x₂), mk_sndRep_mem x₂⟩ = -1 := by
  have hρ : RepSpace.mk ((fstRep x₁).comp j₁) ∈ irreducibleLocus Γ :=
    hr₁ _ (mk_fstRep_mem x₁) ▸ Subtype.prop _
  obtain ⟨f₁, hf₁, hfc₁⟩ := exists_basisFrame x₁ (fstRep x₁)
  obtain ⟨f₂, hf₂, hfc₂⟩ := exists_basisFrame x₂ (sndRep x₂)
  have hΓ := hoS.1.hasTangentCharts
  have h₁ := isFramePair_comp (hasTangentCharts_of_freeGroupBasis x₁) hΓ x₁ j₁ hr₁
    (mk_fstRep_mem x₁) hρ rfl hf₁ hfc₁
  have h₂ := isFramePair_comp (hasTangentCharts_of_freeGroupBasis x₂) hΓ x₂ j₂ hr₂
    (mk_sndRep_mem x₂) hρ h.comp_eq.symm hf₂ hfc₂
  rw [intersectionSign_eq_sign_det ho₁ ho₂ hoS h₁ h₂ normals 0 conditions (by
      rw [h.relatorMatrix_mul, Matrix.zero_mul, zero_add, conditions_mul, det_smul, det_one,
        Fintype.card_fin]
      norm_num),
    ← det_submatrix_equiv_self sorted.symm, h.meetingMatrix_eq hf₁ hfc₁ hf₂ hfc₂,
    det_blockDiagonal_block, sign_neg (show (-8 : ℝ) < 0 by norm_num)]
  rfl

end ComparisonTheorems.Walker.Quaternion

end
