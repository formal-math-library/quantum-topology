import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Isomorphism.Pinning
import Canon.Lemmas.Comodule.ExternalTensor
import Canon.MainEquivalence.Product

/-!
# Roots of a product of pinned groups

The Lie algebra of a product is the product of the Lie algebras. So the simple roots of a product of
pinned groups are those of the factors, with the same coroots.

## Main results

* `MainEquivalence.IsProduct.simpleRoots_eq`: the simple roots.
* `MainEquivalence.IsProduct.isCoroot_left`, `MainEquivalence.IsProduct.isCoroot_right`: the
  coroots.
-/

noncomputable section

open Coalgebra HopfAlgebra Set TensorProduct

universe u

namespace MainEquivalence

section Lie

variable {k : Type u} [Field k] {H₁ H₂ : Type u} [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂]

variable (k H₁ H₂) in
/-- The inclusion of the first factor of a product of groups, on functions. -/
def leftFactor : H₁ ⊗[k] H₂ →ₐc[k] H₁ :=
  (Bialgebra.TensorProduct.rid k k H₁ : H₁ ⊗[k] k →ₐc[k] H₁).comp
    (Bialgebra.TensorProduct.map (.id k H₁) (Bialgebra.counitBialgHom k H₂))

variable (k H₁ H₂) in
/-- The inclusion of the second factor of a product of groups, on functions. -/
def rightFactor : H₁ ⊗[k] H₂ →ₐc[k] H₂ :=
  (Bialgebra.TensorProduct.lid k H₂ : k ⊗[k] H₂ →ₐc[k] H₂).comp
    (Bialgebra.TensorProduct.map (Bialgebra.counitBialgHom k H₁) (.id k H₂))

theorem leftFactor_tmul (a : H₁) (b : H₂) : leftFactor k H₁ H₂ (a ⊗ₜ b) = counit (R := k) b • a :=
  rfl

theorem rightFactor_tmul (a : H₁) (b : H₂) : rightFactor k H₁ H₂ (a ⊗ₜ b) = counit (R := k) a • b :=
  rfl

variable (ξ : PointDerivation k H₁) (η : PointDerivation k H₂)

theorem map_includeLeft_map_leftFactor :
    PointDerivation.map (FDComod.includeLeftBialgHom k H₁ H₂)
      (PointDerivation.map (leftFactor k H₁ H₂) ξ) = ξ :=
  PointDerivation.ext fun a => by
    change PointDerivation.toForm k H₁ ξ (leftFactor k H₁ H₂ (a ⊗ₜ 1)) = _
    rw [leftFactor_tmul, Bialgebra.counit_one, one_smul]

theorem map_includeRight_map_leftFactor :
    PointDerivation.map (FDComod.includeRightBialgHom k H₁ H₂)
      (PointDerivation.map (leftFactor k H₁ H₂) ξ) = 0 :=
  PointDerivation.ext fun a => by
    change PointDerivation.toForm k H₁ ξ (leftFactor k H₁ H₂ (1 ⊗ₜ a)) = 0
    rw [leftFactor_tmul, map_smul, PointDerivation.toForm_one, smul_zero]

theorem map_includeRight_map_rightFactor :
    PointDerivation.map (FDComod.includeRightBialgHom k H₁ H₂)
      (PointDerivation.map (rightFactor k H₁ H₂) η) = η :=
  PointDerivation.ext fun a => by
    change PointDerivation.toForm k H₂ η (rightFactor k H₁ H₂ (1 ⊗ₜ a)) = _
    rw [rightFactor_tmul, Bialgebra.counit_one, one_smul]

theorem map_includeLeft_map_rightFactor :
    PointDerivation.map (FDComod.includeLeftBialgHom k H₁ H₂)
      (PointDerivation.map (rightFactor k H₁ H₂) η) = 0 :=
  PointDerivation.ext fun a => by
    change PointDerivation.toForm k H₂ η (rightFactor k H₁ H₂ (a ⊗ₜ 1)) = 0
    rw [rightFactor_tmul, map_smul, PointDerivation.toForm_one, smul_zero]

/-- A tangent vector of a product is determined by its two components. -/
theorem eq_of_map_include_eq {ξ η : PointDerivation k (H₁ ⊗[k] H₂)}
    (h₁ : PointDerivation.map (FDComod.includeLeftBialgHom k H₁ H₂) ξ =
      PointDerivation.map (FDComod.includeLeftBialgHom k H₁ H₂) η)
    (h₂ : PointDerivation.map (FDComod.includeRightBialgHom k H₁ H₂) ξ =
      PointDerivation.map (FDComod.includeRightBialgHom k H₁ H₂) η) : ξ = η :=
  PointDerivation.ext fun c => by
    induction c using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul a b =>
      have h₁ := DFunLike.congr_fun (congrArg (PointDerivation.toForm k H₁) h₁) a
      have h₂ := DFunLike.congr_fun (congrArg (PointDerivation.toForm k H₂) h₂) b
      have h : a ⊗ₜ[k] b = (a ⊗ₜ 1) * (1 ⊗ₜ b) := by simp
      rw [h, PointDerivation.toForm_mul, PointDerivation.toForm_mul]
      exact congrArg₂ (· + ·) (congrArg _ h₂) (congrArg (· * _) h₁)

end Lie

variable {k : Type u} [Field k] [IsAlgClosed k] {H₁ H₂ : Type u} [CommRing H₁] [HopfAlgebra k H₁]
  [CommRing H₂] [HopfAlgebra k H₂] {X₁ X₂ X : Type u} [AddCommGroup X₁] [Module.Free ℤ X₁]
  [Module.Finite ℤ X₁] [AddCommGroup X₂] [Module.Free ℤ X₂] [Module.Finite ℤ X₂] [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] {P₁ : Pinning k H₁ X₁} {P₂ : Pinning k H₂ X₂}
  {P : Pinning k (H₁ ⊗[k] H₂) X} {j₁ : X₁ →+ X} {j₂ : X₂ →+ X}

/-- Coroots along an injective map of Lie algebras that respects the tori. -/
theorem isCoroot_of_map [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H₁] [Algebra.FiniteType k H] {P₁ : BorelTorus k H₁ X₁}
    {P : BorelTorus k H X} {j : X₁ →+ X} (hj : Function.Injective j)
    {f : PointDerivation k H₁ →ₗ⁅k⁆ PointDerivation k H} (hf : Function.Injective f)
    (hl : ∀ l ξ, ⁅torusLie P.torus l, f ξ⁆ = f ⁅torusLie P₁.torus (l.comp j), ξ⁆) {α : X₁}
    {c : X₁ →+ ℤ} (hc : P₁.IsCoroot α c) {c' : X →+ ℤ} (hcj : c'.comp j = c)
    (hd : P.cocharacterDerivation c' = f (P₁.cocharacterDerivation c)) : P.IsCoroot (j α) c' := by
  have hw {β : X₁} {ξ : PointDerivation k H₁} (hξ : ξ ∈ P₁.weightSpace β) :
      f ξ ∈ P.weightSpace (j β) := P.mem_weightSpace_iff_forall_lie.2 fun l => by
    rw [hl, P₁.mem_weightSpace_iff_forall_lie.1 hξ, map_smul]
    rfl
  refine ⟨⟨(map_ne_zero_iff j hj).2 hc.1.1, ?_⟩, (DFunLike.congr_fun hcj α).trans hc.2.1, ?_⟩
  · obtain ⟨ξ, hξ, hξ0⟩ := (Submodule.ne_bot_iff _).1 hc.1.2
    exact (Submodule.ne_bot_iff _).2 ⟨_, hw hξ, (map_ne_zero_iff f hf).2 hξ0⟩
  · have h := Submodule.mem_map_of_mem (f := f.toLinearMap) hc.2.2
    rw [Submodule.map_span] at h
    refine hd ▸ Submodule.span_mono ?_ h
    rintro _ ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact ⟨_, hw hx, _, map_neg j α ▸ hw hy, (LieHom.map_lie f x y).symm⟩

namespace IsProduct

variable (h : IsProduct P₁ P₂ P j₁ j₂)

include h

theorem injective_left : Function.Injective j₁ := fun x y hxy => congrArg Prod.fst
  (h.bijective.1 (a₁ := (x, 0)) (a₂ := (y, 0)) (by simpa using hxy))

theorem injective_right : Function.Injective j₂ := fun x y hxy => congrArg Prod.snd
  (h.bijective.1 (a₁ := (0, x)) (a₂ := (0, y)) (by simpa using hxy))

/-- Additive maps on the lattice of characters of a product are pairs of additive maps. -/
theorem exists_comp_eq (l₁ : X₁ →+ k) (l₂ : X₂ →+ k) :
    ∃ l : X →+ k, l.comp j₁ = l₁ ∧ l.comp j₂ = l₂ := by
  let e := AddEquiv.ofBijective (j₁.coprod j₂) h.bijective
  refine ⟨(l₁.coprod l₂).comp e.symm.toAddMonoidHom, AddMonoidHom.ext fun x => ?_,
    AddMonoidHom.ext fun x => ?_⟩
  · have : e.symm (j₁ x) = (x, 0) := e.symm_apply_eq.2 (by simp [e])
    simp [this]
  · have : e.symm (j₂ x) = (0, x) := e.symm_apply_eq.2 (by simp [e])
    simp [this]

theorem map_includeLeft_torusLie (l : X →+ k) :
    PointDerivation.map (FDComod.includeLeftBialgHom k H₁ H₂) (torusLie P.torus l) =
      torusLie P₁.torus (l.comp j₁) :=
  PointDerivation.ext fun a => by
    rw [toForm_torusLie]
    change PointDerivation.toForm k _ (torusLie P.torus l) (a ⊗ₜ 1) = _
    rw [toForm_torusLie, h.torus_tmul, map_one, map_one, mul_one, characterForm_mapDomainBialgHom]

theorem map_includeRight_torusLie (l : X →+ k) :
    PointDerivation.map (FDComod.includeRightBialgHom k H₁ H₂) (torusLie P.torus l) =
      torusLie P₂.torus (l.comp j₂) :=
  PointDerivation.ext fun a => by
    rw [toForm_torusLie]
    change PointDerivation.toForm k _ (torusLie P.torus l) (1 ⊗ₜ a) = _
    rw [toForm_torusLie, h.torus_tmul, map_one, map_one, one_mul, characterForm_mapDomainBialgHom]

theorem lie_map_leftFactor (l : X →+ k) (ξ : PointDerivation k H₁) :
    ⁅torusLie P.torus l, PointDerivation.map (leftFactor k H₁ H₂) ξ⁆ =
      PointDerivation.map (leftFactor k H₁ H₂) ⁅torusLie P₁.torus (l.comp j₁), ξ⁆ := by
  refine eq_of_map_include_eq ?_ ?_
  · rw [LieHom.map_lie, h.map_includeLeft_torusLie, map_includeLeft_map_leftFactor,
      map_includeLeft_map_leftFactor]
  · rw [LieHom.map_lie, map_includeRight_map_leftFactor, map_includeRight_map_leftFactor, lie_zero]

theorem lie_map_rightFactor (l : X →+ k) (ξ : PointDerivation k H₂) :
    ⁅torusLie P.torus l, PointDerivation.map (rightFactor k H₁ H₂) ξ⁆ =
      PointDerivation.map (rightFactor k H₁ H₂) ⁅torusLie P₂.torus (l.comp j₂), ξ⁆ := by
  refine eq_of_map_include_eq ?_ ?_
  · rw [LieHom.map_lie, map_includeLeft_map_rightFactor, map_includeLeft_map_rightFactor, lie_zero]
  · rw [LieHom.map_lie, h.map_includeRight_torusLie, map_includeRight_map_rightFactor,
      map_includeRight_map_rightFactor]

omit h [IsAlgClosed k] in
theorem injective_map_leftFactor :
    Function.Injective (PointDerivation.map (leftFactor k H₁ H₂)) :=
  Function.LeftInverse.injective map_includeLeft_map_leftFactor

omit h [IsAlgClosed k] in
theorem injective_map_rightFactor :
    Function.Injective (PointDerivation.map (rightFactor k H₁ H₂)) :=
  Function.LeftInverse.injective map_includeRight_map_rightFactor

theorem rootVector_left_eq (α : X₁) :
    P.rootVector (j₁ α) = PointDerivation.map (leftFactor k H₁ H₂) (P₁.rootVector α) :=
  PointDerivation.ext fun c => by
    induction c using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul a b =>
      rw [h.rootVector_left, PointDerivation.toForm_map, leftFactor_tmul, map_smul, smul_eq_mul,
        mul_comm]

theorem rootVector_right_eq (α : X₂) :
    P.rootVector (j₂ α) = PointDerivation.map (rightFactor k H₁ H₂) (P₂.rootVector α) :=
  PointDerivation.ext fun c => by
    induction c using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul a b =>
      rw [h.rootVector_right, PointDerivation.toForm_map, rightFactor_tmul, map_smul, smul_eq_mul]

variable [CharZero k] [Algebra.FiniteType k H₁] [Algebra.FiniteType k H₂]

/-- Every root of a product comes from one of the factors. -/
theorem exists_eq_of_mem_roots {α : X} (hα : α ∈ P.roots) : (∃ β, j₁ β = α) ∨ ∃ β, j₂ β = α := by
  have : Algebra.FiniteType k (H₁ ⊗[k] H₂) := .trans ‹_› (.baseChange H₁)
  obtain ⟨ξ, hξ, hξ0⟩ := (Submodule.ne_bot_iff _).1 hα.2
  rw [P.mem_weightSpace_iff_forall_lie] at hξ
  obtain ⟨⟨α₁, α₂⟩, rfl⟩ := h.bijective.2 α
  rw [AddMonoidHom.coprod_apply] at *
  by_contra hne
  push Not at hne
  have h₁ : α₁ ≠ 0 := fun h0 => hne.2 α₂ (by rw [h0, map_zero, zero_add])
  have h₂ : α₂ ≠ 0 := fun h0 => hne.1 α₁ (by rw [h0, map_zero, add_zero])
  refine hξ0 (eq_of_map_include_eq ?_ ?_)
  · obtain ⟨m, hm⟩ := FDComod.exists_apply_ne (k := k) h₂
    obtain ⟨l, hl₁, hl₂⟩ := h.exists_comp_eq 0 m
    have hl := congrArg (PointDerivation.map (FDComod.includeLeftBialgHom k H₁ H₂)) (hξ l)
    rw [LieHom.map_lie, h.map_includeLeft_torusLie, hl₁, ← torusLieHom_apply, map_zero, zero_lie,
      map_smul, map_add, show l (j₁ _) = 0 from DFunLike.congr_fun hl₁ α₁, zero_add,
      show l (j₂ _) = m α₂ from DFunLike.congr_fun hl₂ α₂] at hl
    rw [(smul_eq_zero.1 hl.symm).resolve_left fun h0 => hm (h0.trans (map_zero m).symm), map_zero]
  · obtain ⟨m, hm⟩ := FDComod.exists_apply_ne (k := k) h₁
    obtain ⟨l, hl₁, hl₂⟩ := h.exists_comp_eq m 0
    have hl := congrArg (PointDerivation.map (FDComod.includeRightBialgHom k H₁ H₂)) (hξ l)
    rw [LieHom.map_lie, h.map_includeRight_torusLie, hl₂, ← torusLieHom_apply, map_zero, zero_lie,
      map_smul, map_add, show l (j₂ _) = 0 from DFunLike.congr_fun hl₂ α₂, add_zero,
      show l (j₁ _) = m α₁ from DFunLike.congr_fun hl₁ α₁] at hl
    rw [(smul_eq_zero.1 hl.symm).resolve_left fun h0 => hm (h0.trans (map_zero m).symm), map_zero]

/-- **The simple roots of a product** are those of the factors. -/
theorem simpleRoots_eq : P.simpleRoots = j₁ '' P₁.simpleRoots ∪ j₂ '' P₂.simpleRoots := by
  have h₁ (α : X₁) : j₁ α ∈ P.simpleRoots ↔ α ∈ P₁.simpleRoots := by
    rw [← P.rootVector_ne_zero_iff, ← P₁.rootVector_ne_zero_iff, h.rootVector_left_eq,
      map_ne_zero_iff _ injective_map_leftFactor]
  have h₂ (α : X₂) : j₂ α ∈ P.simpleRoots ↔ α ∈ P₂.simpleRoots := by
    rw [← P.rootVector_ne_zero_iff, ← P₂.rootVector_ne_zero_iff, h.rootVector_right_eq,
      map_ne_zero_iff _ injective_map_rightFactor]
  refine Subset.antisymm (fun α hα => ?_) (union_subset ?_ ?_)
  · obtain ⟨β, rfl⟩ | ⟨β, rfl⟩ := h.exists_eq_of_mem_roots (P.positiveRoots_subset hα.1)
    exacts [.inl ⟨β, (h₁ β).1 hα, rfl⟩, .inr ⟨β, (h₂ β).1 hα, rfl⟩]
  · exact image_subset_iff.2 fun α => (h₁ α).2
  · exact image_subset_iff.2 fun α => (h₂ α).2

/-- **The coroots of a product**, for the roots of the first factor. -/
theorem isCoroot_left {α : X₁} {c : X₁ →+ ℤ} (hc : P₁.IsCoroot α c) {c' : X →+ ℤ}
    (hc₁ : c'.comp j₁ = c) (hc₂ : c'.comp j₂ = 0) : P.IsCoroot (j₁ α) c' := by
  have : Algebra.FiniteType k (H₁ ⊗[k] H₂) := .trans ‹_› (.baseChange H₁)
  refine isCoroot_of_map h.injective_left injective_map_leftFactor h.lie_map_leftFactor hc hc₁ ?_
  rw [BorelTorus.cocharacterDerivation_eq_torusLie, BorelTorus.cocharacterDerivation_eq_torusLie,
    torusLieHom_apply, torusLieHom_apply]
  refine eq_of_map_include_eq ?_ ?_
  · rw [h.map_includeLeft_torusLie, map_includeLeft_map_leftFactor, AddMonoidHom.comp_assoc, hc₁]
  · rw [h.map_includeRight_torusLie, map_includeRight_map_leftFactor, AddMonoidHom.comp_assoc, hc₂,
      AddMonoidHom.comp_zero, ← torusLieHom_apply, map_zero]

/-- **The coroots of a product**, for the roots of the second factor. -/
theorem isCoroot_right {α : X₂} {c : X₂ →+ ℤ} (hc : P₂.IsCoroot α c) {c' : X →+ ℤ}
    (hc₁ : c'.comp j₁ = 0) (hc₂ : c'.comp j₂ = c) : P.IsCoroot (j₂ α) c' := by
  have : Algebra.FiniteType k (H₁ ⊗[k] H₂) := .trans ‹_› (.baseChange H₁)
  refine isCoroot_of_map h.injective_right injective_map_rightFactor h.lie_map_rightFactor hc hc₂ ?_
  rw [BorelTorus.cocharacterDerivation_eq_torusLie, BorelTorus.cocharacterDerivation_eq_torusLie,
    torusLieHom_apply, torusLieHom_apply]
  refine eq_of_map_include_eq ?_ ?_
  · rw [h.map_includeLeft_torusLie, map_includeLeft_map_rightFactor, AddMonoidHom.comp_assoc, hc₁,
      AddMonoidHom.comp_zero, ← torusLieHom_apply, map_zero]
  · rw [h.map_includeRight_torusLie, map_includeRight_map_rightFactor, AddMonoidHom.comp_assoc, hc₂]

end IsProduct

end MainEquivalence

end
