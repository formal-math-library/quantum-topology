import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Isomorphism.Pinning
import Canon.Lemmas.MainEquivalence.Groups.ProductLie
import Canon.Lemmas.MainEquivalence.Groups.SumDatum

/-!
# Root vectors of a product of groups

Let two groups have root vectors for root data on the lattices of characters of their tori.  The
product has root vectors for the sum of the root data, and the Borel subgroup of the union of two
bases is the product of the Borel subgroups.

## Main results

* `MainEquivalence.prodDecomposition`: the root vectors.
* `MainEquivalence.borelIdeal_prod`: the Borel subgroup.
-/

noncomputable section

open Coalgebra FDComod HopfAlgebra RootPairing Set TensorProduct

universe u v

namespace MainEquivalence

variable {k : Type u} [Field k] {H₁ H₂ : Type u} [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] {X₁ X₂ X : Type u} [AddCommGroup X₁] [AddCommGroup X₂] [AddCommGroup X]
  {j₁ : X₁ →+ X} {j₂ : X₂ →+ X} {φ₁ : H₁ →ₐc[k] AddMonoidAlgebra k X₁}
  {φ₂ : H₂ →ₐc[k] AddMonoidAlgebra k X₂} {φ : H₁ ⊗[k] H₂ →ₐc[k] AddMonoidAlgebra k X}

/-- The Lie algebra of the product of two tori. -/
theorem torusLie_eq_add (hφ : ∀ a b, φ (a ⊗ₜ b) = AddMonoidAlgebra.mapDomainBialgHom k j₁ (φ₁ a) *
    AddMonoidAlgebra.mapDomainBialgHom k j₂ (φ₂ b)) (l : X →+ k) :
    torusLie φ l = lieLeft (torusLie φ₁ (l.comp j₁)) + lieRight (torusLie φ₂ (l.comp j₂)) := by
  refine eq_of_map_include_eq ?_ ?_
  · rw [map_add, map_includeLeft_map_leftFactor, map_includeLeft_map_rightFactor, add_zero]
    refine PointDerivation.ext fun a ↦ ?_
    rw [toForm_torusLie, ← characterForm_mapDomainBialgHom]
    refine congrArg (characterForm l) ((hφ a 1).trans ?_)
    simp
  · rw [map_add, map_includeRight_map_rightFactor, map_includeRight_map_leftFactor, zero_add]
    refine PointDerivation.ext fun b ↦ ?_
    rw [toForm_torusLie, ← characterForm_mapDomainBialgHom]
    refine congrArg (characterForm l) ((hφ 1 b).trans ?_)
    simp

/-- An eigenvector of the first torus is one of the product. -/
theorem lie_torusLie_lieLeft (hφ : ∀ a b, φ (a ⊗ₜ b) =
    AddMonoidAlgebra.mapDomainBialgHom k j₁ (φ₁ a) * AddMonoidAlgebra.mapDomainBialgHom k j₂ (φ₂ b))
    {x : X₁} {ξ : PointDerivation k H₁} (hξ : ∀ l : X₁ →+ k, ⁅torusLie φ₁ l, ξ⁆ = l x • ξ)
    (l : X →+ k) : ⁅torusLie φ l, lieLeft (H₂ := H₂) ξ⁆ = l (j₁ x) • lieLeft ξ := by
  rw [torusLie_eq_add hφ, add_lie, lie_lieRight_lieLeft, add_zero, ← LieHom.map_lie, hξ, map_smul]
  rfl

/-- An eigenvector of the second torus is one of the product. -/
theorem lie_torusLie_lieRight (hφ : ∀ a b, φ (a ⊗ₜ b) =
    AddMonoidAlgebra.mapDomainBialgHom k j₁ (φ₁ a) * AddMonoidAlgebra.mapDomainBialgHom k j₂ (φ₂ b))
    {x : X₂} {ξ : PointDerivation k H₂} (hξ : ∀ l : X₂ →+ k, ⁅torusLie φ₂ l, ξ⁆ = l x • ξ)
    (l : X →+ k) : ⁅torusLie φ l, lieRight (H₁ := H₁) ξ⁆ = l (j₂ x) • lieRight ξ := by
  rw [torusLie_eq_add hφ, add_lie, lie_lieLeft_lieRight, zero_add, ← LieHom.map_lie, hξ, map_smul]
  rfl

/-- The torus of the product is a closed subgroup. -/
theorem surjective_prod (hφ : ∀ a b, φ (a ⊗ₜ b) =
    AddMonoidAlgebra.mapDomainBialgHom k j₁ (φ₁ a) * AddMonoidAlgebra.mapDomainBialgHom k j₂ (φ₂ b))
    (h₁ : Function.Surjective φ₁) (h₂ : Function.Surjective φ₂)
    (hj : Function.Surjective (j₁.coprod j₂)) : Function.Surjective φ := fun z ↦ by
  induction z using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, map_zero φ⟩
  | add x y hx hy =>
    obtain ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩ := And.intro hx hy
    exact ⟨x + y, map_add φ x y⟩
  | single x c =>
    obtain ⟨x, rfl⟩ := hj x
    obtain ⟨a, ha⟩ := h₁ (.single x.1 c)
    obtain ⟨b, hb⟩ := h₂ (.single x.2 1)
    refine ⟨a ⊗ₜ b, (hφ a b).trans ?_⟩
    simp [ha, hb, AddMonoidAlgebra.single_mul_single]

/-- Additive maps on the lattices extend to the sum. -/
theorem exists_comp_eq (hj : Function.Bijective (j₁.coprod j₂)) (l₁ : X₁ →+ k) (l₂ : X₂ →+ k) :
    ∃ l : X →+ k, l.comp j₁ = l₁ ∧ l.comp j₂ = l₂ := by
  obtain ⟨q₁, q₂, h₁₁, h₂₁, h₁₂, h₂₂, -⟩ := exists_projections hj
  exact ⟨l₁.comp q₁ + l₂.comp q₂, AddMonoidHom.ext fun x ↦ by simp [h₁₁, h₂₁],
    AddMonoidHom.ext fun x ↦ by simp [h₁₂, h₂₂]⟩

/-- The Lie algebra of the product of two tori is the sum. -/
theorem range_torusLieHom_prod (hφ : ∀ a b, φ (a ⊗ₜ b) =
    AddMonoidAlgebra.mapDomainBialgHom k j₁ (φ₁ a) * AddMonoidAlgebra.mapDomainBialgHom k j₂ (φ₂ b))
    (hj : Function.Bijective (j₁.coprod j₂)) : LinearMap.range (torusLieHom φ) =
      (LinearMap.range (torusLieHom φ₁)).map (lieLeft (H₂ := H₂)).toLinearMap ⊔
        (LinearMap.range (torusLieHom φ₂)).map lieRight.toLinearMap := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rintro _ ⟨l, rfl⟩
    rw [torusLieHom_apply, torusLie_eq_add hφ]
    exact Submodule.add_mem_sup ⟨_, ⟨_, rfl⟩, rfl⟩ ⟨_, ⟨_, rfl⟩, rfl⟩
  · rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
    obtain ⟨m, h₁, h₂⟩ := exists_comp_eq hj l 0
    refine ⟨m, (torusLie_eq_add hφ m).trans ?_⟩
    rw [h₁, h₂, ← torusLieHom_apply φ₂, map_zero, map_zero, add_zero]
    rfl
  · rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
    obtain ⟨m, h₁, h₂⟩ := exists_comp_eq hj 0 l
    refine ⟨m, (torusLie_eq_add hφ m).trans ?_⟩
    rw [h₁, h₂, ← torusLieHom_apply φ₁, map_zero, map_zero, zero_add]
    rfl

/-- The span of the torus of the product and of vectors of both Lie algebras. -/
theorem range_torusLieHom_sup_span (hφ : ∀ a b, φ (a ⊗ₜ b) =
    AddMonoidAlgebra.mapDomainBialgHom k j₁ (φ₁ a) * AddMonoidAlgebra.mapDomainBialgHom k j₂ (φ₂ b))
    (hj : Function.Bijective (j₁.coprod j₂)) (A : Set (PointDerivation k H₁))
    (B : Set (PointDerivation k H₂)) :
    LinearMap.range (torusLieHom φ) ⊔ Submodule.span k (lieLeft '' A ∪ lieRight '' B) =
      (LinearMap.range (torusLieHom φ₁) ⊔ Submodule.span k A).map (lieLeft (H₂ := H₂)).toLinearMap ⊔
        (LinearMap.range (torusLieHom φ₂) ⊔ Submodule.span k B).map lieRight.toLinearMap := by
  have h₁ := Submodule.map_span (lieLeft (H₁ := H₁) (H₂ := H₂)).toLinearMap A
  have h₂ := Submodule.map_span (lieRight (H₁ := H₁) (H₂ := H₂)).toLinearMap B
  rw [Submodule.map_sup, Submodule.map_sup, h₁, h₂, range_torusLieHom_prod hφ hj,
    Submodule.span_union, sup_sup_sup_comm]
  rfl

variable {ι₁ ι₂ : Type v} {Y₁ Y₂ Y : Type u} [AddCommGroup Y₁] [AddCommGroup Y₂] [AddCommGroup Y]
  {R₁ : RootDatum ι₁ X₁ Y₁} {R₂ : RootDatum ι₂ X₂ Y₂} {p : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ} {c₁ : Y₁ →+ Y}
  {c₂ : Y₂ →+ Y} [p.IsPerfPair] (h : IsOrthogonal R₁ R₂ p j₁ j₂ c₁ c₂)

/-- A coroot of the first root datum on the first lattice. -/
theorem corootMap_inl_left (i : ι₁) :
    (corootMap k (sumDatum h) (.inl i)).comp j₁ = corootMap k R₁ i :=
  AddMonoidHom.ext fun x ↦ congrArg (Int.cast : ℤ → k) (h.left x (R₁.coroot i))

/-- A coroot of the first root datum on the second lattice. -/
theorem corootMap_inl_right (i : ι₁) : (corootMap k (sumDatum h) (.inl i)).comp j₂ = 0 :=
  AddMonoidHom.ext fun x ↦ (congrArg (Int.cast : ℤ → k) (h.right_left x (R₁.coroot i))).trans
    Int.cast_zero

/-- A coroot of the second root datum on the second lattice. -/
theorem corootMap_inr_right (i : ι₂) :
    (corootMap k (sumDatum h) (.inr i)).comp j₂ = corootMap k R₂ i :=
  AddMonoidHom.ext fun x ↦ congrArg (Int.cast : ℤ → k) (h.right x (R₂.coroot i))

/-- A coroot of the second root datum on the first lattice. -/
theorem corootMap_inr_left (i : ι₂) : (corootMap k (sumDatum h) (.inr i)).comp j₁ = 0 :=
  AddMonoidHom.ext fun x ↦ (congrArg (Int.cast : ℤ → k) (h.left_right x (R₂.coroot i))).trans
    Int.cast_zero

/-- The root vectors of both groups are root vectors of the product. -/
def prodDecomposition (hφ : ∀ a b, φ (a ⊗ₜ b) =
    AddMonoidAlgebra.mapDomainBialgHom k j₁ (φ₁ a) * AddMonoidAlgebra.mapDomainBialgHom k j₂ (φ₂ b))
    (hj : Function.Bijective (j₁.coprod j₂)) (F₁ : RootDecomposition φ₁ R₁)
    (F₂ : RootDecomposition φ₂ R₂) : RootDecomposition φ (sumDatum h) where
  rootVec := Sum.elim (lieLeft ∘ F₁.rootVec) (lieRight ∘ F₂.rootVec)
  surjective := surjective_prod hφ F₁.surjective F₂.surjective hj.2
  rootVec_ne_zero := by
    rintro (i | i) hi
    · exact F₁.rootVec_ne_zero i ((map_includeLeft_map_leftFactor _).symm.trans
        ((congrArg _ hi).trans (map_zero (PointDerivation.map (includeLeftBialgHom k H₁ H₂)))))
    · exact F₂.rootVec_ne_zero i ((map_includeRight_map_rightFactor _).symm.trans
        ((congrArg _ hi).trans (map_zero (PointDerivation.map (includeRightBialgHom k H₁ H₂)))))
  lie_torus := by
    rintro l (i | i)
    · exact lie_torusLie_lieLeft hφ (F₁.lie_torus · i) l
    · exact lie_torusLie_lieRight hφ (F₂.lie_torus · i) l
  lie_neg := by
    rintro (i | i)
    · refine (LieHom.map_lie _ _ _).symm.trans ?_
      rw [F₁.lie_neg, torusLie_eq_add hφ, corootMap_inl_left, corootMap_inl_right,
        ← torusLieHom_apply φ₂, map_zero, map_zero, add_zero]
    · refine (LieHom.map_lie _ _ _).symm.trans ?_
      rw [F₂.lie_neg, torusLie_eq_add hφ, corootMap_inr_right, corootMap_inr_left,
        ← torusLieHom_apply φ₁, map_zero, map_zero, zero_add]
  span_eq_top := by
    rw [Set.Sum.elim_range, range_comp, range_comp, range_torusLieHom_sup_span hφ hj,
      F₁.span_eq_top, F₂.span_eq_top]
    exact eq_top_iff.2 fun ξ _ ↦ eq_lieLeft_add_lieRight ξ ▸ Submodule.add_mem_sup
      ⟨_, Submodule.mem_top, rfl⟩ ⟨_, Submodule.mem_top, rfl⟩

variable [CharZero k] [Finite ι₁] [Finite ι₂] [Module.Free ℤ X₁] [Module.Free ℤ X₂]
  [Module.Free ℤ X]

/-- **The Borel subgroup of the product is the product of the Borel subgroups.** -/
theorem borelIdeal_prod (hφ : ∀ a b, φ (a ⊗ₜ b) =
    AddMonoidAlgebra.mapDomainBialgHom k j₁ (φ₁ a) * AddMonoidAlgebra.mapDomainBialgHom k j₂ (φ₂ b))
    (hj : Function.Bijective (j₁.coprod j₂)) (F₁ : RootDecomposition φ₁ R₁)
    (F₂ : RootDecomposition φ₂ R₂) (b₁ : R₁.Base) (b₂ : R₂.Base) :
    (prodDecomposition h hφ hj F₁ F₂).borelIdeal (sumBase h b₁ b₂) =
      (F₁.borelIdeal b₁).map (algebraMap H₁ (H₁ ⊗[k] H₂)) ⊔
        (F₂.borelIdeal b₂).map (Algebra.TensorProduct.includeRight : H₂ →ₐ[k] H₁ ⊗[k] H₂) := by
  refine (congrArg generatedIdeal ?_).trans (generatedIdeal_prod _ _)
  have hs : {i | (sumBase h b₁ b₂).IsPos i} =
      Sum.inl '' {i | b₁.IsPos i} ∪ Sum.inr '' {i | b₂.IsPos i} := by
    ext (i | i) <;> simp [isPos_inl, isPos_inr]
  rw [RootDecomposition.borelSubalgebra_toSubmodule, RootDecomposition.borelSubalgebra_toSubmodule,
    RootDecomposition.borelSubalgebra_toSubmodule, hs]
  refine Eq.trans ?_ (range_torusLieHom_sup_span hφ hj _ _)
  refine congrArg (fun S ↦ LinearMap.range (torusLieHom φ) ⊔ Submodule.span k S) ?_
  rw [image_union, image_image, image_image, image_image, image_image]
  rfl

end MainEquivalence
