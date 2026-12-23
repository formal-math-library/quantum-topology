import Canon.Lemmas.TensorCat.VecG.Adjoint

/-!
# Would-be daggers on `Vec_G^ω`

Two operations on the morphisms of the matrix model over `ℂ` that fall short of a unitary
structure, each in one respect.

* `TensorCat.VecG.negAdjoint`: the negative of the conjugate transpose.  It is
  conjugate-linear and involutive, but it does not reverse composition: it sends identities
  to their negatives.
* `TensorCat.VecG.weightedAdjoint`: the adjoint for the inner products obtained by rescaling
  the standard one on every object `X` by the positive number `dim X + 1`, that is the
  conjugate transpose of a morphism `X ⟶ Y` multiplied by `(dim Y + 1) / (dim X + 1)`.  It is
  conjugate-linear, reverses composition, is involutive and positive, and the associator and
  the unitors are unitary for it when the cocycle has values of absolute value one; but it
  does not commute with the tensor product of morphisms, since `dim X + 1` is not
  multiplicative.
-/

universe v

open CategoryTheory MonoidalCategory

namespace TensorCat

namespace VecG

variable {G : Type v} [Group G] {ω : groupCohomology.mulCocycles₃ G ℂˣ}

/-! ### The negative of the adjoint -/

/-- The negative of the conjugate transpose of a morphism. -/
def negAdjoint {X Y : VecG ℂ ω} (f : X ⟶ Y) : Y ⟶ X :=
  -adjoint f

theorem negAdjoint_add {X Y : VecG ℂ ω} (f g : X ⟶ Y) :
    negAdjoint (f + g) = negAdjoint f + negAdjoint g := by
  unfold negAdjoint
  rw [adjoint_add, neg_add]

theorem negAdjoint_smul {X Y : VecG ℂ ω} (c : ℂ) (f : X ⟶ Y) :
    negAdjoint (c • f) = starRingEnd ℂ c • negAdjoint f := by
  unfold negAdjoint
  rw [adjoint_smul, smul_neg]

theorem negAdjoint_negAdjoint {X Y : VecG ℂ ω} (f : X ⟶ Y) :
    negAdjoint (negAdjoint f) = f := by
  unfold negAdjoint
  have h : adjoint (-adjoint f) = -adjoint (adjoint f) :=
    mat_injective (Matrix.conjTranspose_neg (mat (adjoint f)))
  rw [h, adjoint_adjoint, neg_neg]

/-- The negative of the adjoint does not fix the identity of a one-dimensional object. -/
theorem negAdjoint_id_ne (g : G) : negAdjoint (𝟙 (single ℂ ω g)) ≠ 𝟙 (single ℂ ω g) := by
  intro h
  have h1 : mat (negAdjoint (𝟙 (single ℂ ω g))) PUnit.unit PUnit.unit =
      mat (𝟙 (single ℂ ω g)) PUnit.unit PUnit.unit := by rw [h]
  unfold negAdjoint at h1
  rw [mat_neg_apply, mat_adjoint_apply, mat_id_apply_self, star_one] at h1
  norm_num at h1

/-! ### The weighted adjoint -/

/-- The weight of an object: its dimension plus one. -/
noncomputable def weight (X : VecG ℂ ω) : ℝ :=
  Fintype.card X.ι + 1

theorem weight_pos (X : VecG ℂ ω) : 0 < weight X := by
  unfold weight
  positivity

theorem weight_ne_zero (X : VecG ℂ ω) : weight X ≠ 0 :=
  (weight_pos X).ne'

theorem weight_eq_of_equiv {X Y : VecG ℂ ω} (e : X.ι ≃ Y.ι) : weight X = weight Y := by
  unfold weight
  rw [Fintype.card_congr e]

/-- The adjoint for the inner products rescaled by the weights: the conjugate transpose of a
morphism `X ⟶ Y` multiplied by `weight Y / weight X`. -/
noncomputable def weightedAdjoint {X Y : VecG ℂ ω} (f : X ⟶ Y) : Y ⟶ X :=
  ((weight Y / weight X : ℝ) : ℂ) • adjoint f

theorem weightedAdjoint_add {X Y : VecG ℂ ω} (f g : X ⟶ Y) :
    weightedAdjoint (f + g) = weightedAdjoint f + weightedAdjoint g := by
  unfold weightedAdjoint
  rw [adjoint_add, smul_add]

theorem weightedAdjoint_smul {X Y : VecG ℂ ω} (c : ℂ) (f : X ⟶ Y) :
    weightedAdjoint (c • f) = starRingEnd ℂ c • weightedAdjoint f := by
  unfold weightedAdjoint
  rw [adjoint_smul, smul_comm]

theorem weightedAdjoint_comp {X Y Z : VecG ℂ ω} (f : X ⟶ Y) (g : Y ⟶ Z) :
    weightedAdjoint (f ≫ g) = weightedAdjoint g ≫ weightedAdjoint f := by
  unfold weightedAdjoint
  rw [adjoint_comp, Linear.smul_comp, Linear.comp_smul, smul_smul, ← Complex.ofReal_mul]
  congr 2
  field_simp [weight_ne_zero]

theorem weightedAdjoint_weightedAdjoint {X Y : VecG ℂ ω} (f : X ⟶ Y) :
    weightedAdjoint (weightedAdjoint f) = f := by
  unfold weightedAdjoint
  rw [adjoint_smul, Complex.conj_ofReal, adjoint_adjoint, smul_smul, ← Complex.ofReal_mul]
  have h : weight X / weight Y * (weight Y / weight X) = 1 := by
    field_simp [weight_ne_zero]
  rw [h, Complex.ofReal_one, one_smul]

theorem weightedAdjoint_eq_zero_iff {X Y : VecG ℂ ω} (f : X ⟶ Y) :
    weightedAdjoint f = 0 ↔ adjoint f = 0 := by
  unfold weightedAdjoint
  rw [smul_eq_zero, Complex.ofReal_eq_zero]
  exact or_iff_right (div_ne_zero (weight_ne_zero Y) (weight_ne_zero X))

theorem eq_zero_of_weightedAdjoint_comp_self {X Y : VecG ℂ ω} (f : X ⟶ Y)
    (h : weightedAdjoint f ≫ f = 0) : f = 0 := by
  unfold weightedAdjoint at h
  rw [Linear.smul_comp, smul_eq_zero, Complex.ofReal_eq_zero] at h
  exact eq_zero_of_adjoint_comp_self f
    (h.resolve_left (div_ne_zero (weight_ne_zero Y) (weight_ne_zero X)))

/-- Between objects of the same dimension the weighted adjoint is the adjoint. -/
theorem weightedAdjoint_eq_adjoint {X Y : VecG ℂ ω} (e : X.ι ≃ Y.ι) (f : X ⟶ Y) :
    weightedAdjoint f = adjoint f := by
  unfold weightedAdjoint
  rw [weight_eq_of_equiv e, div_self (weight_ne_zero Y), Complex.ofReal_one, one_smul]

theorem weightedAdjoint_associator_hom [IsUnitaryCocycle ω] (X Y Z : VecG ℂ ω) :
    weightedAdjoint (α_ X Y Z).hom = (α_ X Y Z).inv := by
  rw [weightedAdjoint_eq_adjoint (Equiv.prodAssoc X.ι Y.ι Z.ι), adjoint_associator_hom]

theorem weightedAdjoint_leftUnitor_hom [IsUnitaryCocycle ω] (X : VecG ℂ ω) :
    weightedAdjoint (λ_ X).hom = (λ_ X).inv := by
  rw [weightedAdjoint_eq_adjoint (Equiv.punitProd X.ι), adjoint_leftUnitor_hom]

theorem weightedAdjoint_rightUnitor_hom [IsUnitaryCocycle ω] (X : VecG ℂ ω) :
    weightedAdjoint (ρ_ X).hom = (ρ_ X).inv := by
  rw [weightedAdjoint_eq_adjoint (Equiv.prodPUnit X.ι), adjoint_rightUnitor_hom]

theorem mat_weightedAdjoint_apply {X Y : VecG ℂ ω} (f : X ⟶ Y) (j : Y.ι) (i : X.ι) :
    mat (weightedAdjoint f) j i = ((weight Y / weight X : ℝ) : ℂ) * star (mat f i j) := by
  unfold weightedAdjoint
  rw [mat_smul_apply, mat_adjoint_apply]

/-- The sum of two copies of the unit object. -/
abbrev unitSum : VecG ℂ ω :=
  Obj.of ℂ ω (Fin 2) fun _ => 1

/-- The diagonal morphism from the unit object to the sum of two copies of it. -/
def unitDiag : 𝟙_ (VecG ℂ ω) ⟶ unitSum :=
  ofMat (fun _ _ => 1) fun _ _ h => (h rfl).elim

theorem mat_unitDiag (u : PUnit) (i : Fin 2) : mat (unitDiag (ω := ω)) u i = 1 :=
  rfl

theorem weight_unit : weight (𝟙_ (VecG ℂ ω)) = 2 := by
  change ((Fintype.card PUnit : ℕ) : ℝ) + 1 = 2
  rw [Fintype.card_punit]
  norm_num

theorem weight_unitSum : weight (unitSum (ω := ω)) = 3 := by
  change ((Fintype.card (Fin 2) : ℕ) : ℝ) + 1 = 3
  rw [Fintype.card_fin]
  norm_num

theorem weight_unit_tensor_unit : weight (𝟙_ (VecG ℂ ω) ⊗ 𝟙_ (VecG ℂ ω)) = 2 := by
  change ((Fintype.card (PUnit × PUnit) : ℕ) : ℝ) + 1 = 2
  rw [Fintype.card_prod, Fintype.card_punit]
  norm_num

theorem weight_unitSum_tensor_unitSum :
    weight (unitSum (ω := ω) ⊗ unitSum (ω := ω)) = 5 := by
  change ((Fintype.card (Fin 2 × Fin 2) : ℕ) : ℝ) + 1 = 5
  rw [Fintype.card_prod, Fintype.card_fin]
  norm_num

/-- The weighted adjoint does not commute with the tensor product of morphisms. -/
theorem weightedAdjoint_tensorHom_ne :
    weightedAdjoint (unitDiag (ω := ω) ⊗ₘ unitDiag (ω := ω)) ≠
      weightedAdjoint unitDiag ⊗ₘ weightedAdjoint unitDiag := by
  intro h
  have h1 : mat (weightedAdjoint (unitDiag (ω := ω) ⊗ₘ unitDiag (ω := ω)))
      ((0 : Fin 2), (0 : Fin 2)) (PUnit.unit, PUnit.unit) =
      mat (weightedAdjoint (unitDiag (ω := ω)) ⊗ₘ weightedAdjoint (unitDiag (ω := ω)))
      ((0 : Fin 2), (0 : Fin 2)) (PUnit.unit, PUnit.unit) := by rw [h]
  rw [mat_weightedAdjoint_apply, mat_tensorHom, mat_tensorHom, mat_weightedAdjoint_apply,
    mat_unitDiag, weight_unit_tensor_unit, weight_unitSum_tensor_unitSum, weight_unit,
    weight_unitSum] at h1
  norm_num at h1

end VecG

end TensorCat
