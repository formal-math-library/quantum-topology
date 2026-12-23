/-
The symmetries of the tetrahedral composite of a labelled tetrahedron.
-/
import Canon.Lemmas.ModifiedTrace.Pairwise.Tetrahedron
import Canon.Lemmas.ModifiedTrace.Pairwise.SixJVertices

/-!
# Symmetries of the tetrahedral composite

For a labelled tetrahedron with colours in a trivalent-ambidextrous pair `(A, d)`, the composite of
the four bent vertices, weighted by `d`, is unchanged by a rotation of order three and one of order
two, which generate the rotations of the tetrahedron, and it is conjugated by isomorphisms of the
ends that respect the evaluations.
-/

open CategoryTheory MonoidalCategory StringDiagram

universe w v u

namespace Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Lowering the left leg is natural in morphisms that respect the evaluation. -/
theorem lowerLeft_naturality {X X₂ A A₂ B B₂ : C} (A' A₂' : C) [ExactPairing A A']
    [ExactPairing A₂ A₂'] (uA : A ⟶ A₂) (uA' : A' ⟶ A₂') (uB : B ⟶ B₂) (w : X ⟶ X₂)
    (hu : (uA' ⊗ₘ uA) ≫ ε_ A₂ A₂' = ε_ A A') (f : X ⟶ A ⊗ B) (f₂ : X₂ ⟶ A₂ ⊗ B₂)
    (hf : f ≫ (uA ⊗ₘ uB) = w ≫ f₂) :
    (uA' ⊗ₘ w) ≫ (tensorLeftHomEquiv X₂ A₂ A₂' B₂).symm f₂ =
      (tensorLeftHomEquiv X A A' B).symm f ≫ uB := by
  simp only [tensorLeftHomEquiv, Equiv.coe_fn_symm_mk, Category.assoc, ← hu]
  calc _ = (uA' ⊗ₘ (w ≫ f₂)) ≫ (α_ A₂' A₂ B₂).inv ≫ ε_ A₂ A₂' ▷ B₂ ≫ (λ_ B₂).hom := by
        simp [MonoidalCategory.tensorHom_def]
    _ = _ := by
      rw [← hf, show uA' ⊗ₘ (f ≫ (uA ⊗ₘ uB)) = A' ◁ f ≫ (uA' ⊗ₘ (uA ⊗ₘ uB)) by
          rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp], Category.assoc,
        associator_inv_naturality_assoc, ← tensorHom_id _ B₂, tensorHom_comp_tensorHom_assoc,
        Category.comp_id, MonoidalCategory.tensorHom_def, Category.assoc, leftUnitor_naturality]

/-- Lowering the right leg is natural in morphisms that respect the evaluation. -/
theorem lowerRight_naturality {X X₂ A A₂ B B₂ : C} (B' B₂' : C) [ExactPairing B' B]
    [ExactPairing B₂' B₂] (uA : A ⟶ A₂) (uB : B ⟶ B₂) (uB' : B' ⟶ B₂') (w : X ⟶ X₂)
    (hu : (uB ⊗ₘ uB') ≫ ε_ B₂' B₂ = ε_ B' B) (f : X ⟶ A ⊗ B) (f₂ : X₂ ⟶ A₂ ⊗ B₂)
    (hf : f ≫ (uA ⊗ₘ uB) = w ≫ f₂) :
    (w ⊗ₘ uB') ≫ (tensorRightHomEquiv X₂ B₂' B₂ A₂).symm f₂ =
      (tensorRightHomEquiv X B' B A).symm f ≫ uA := by
  simp only [tensorRightHomEquiv, Equiv.coe_fn_symm_mk, Category.assoc, ← hu]
  calc _ = ((w ≫ f₂) ⊗ₘ uB') ≫ (α_ A₂ B₂ B₂').hom ≫ A₂ ◁ ε_ B₂' B₂ ≫ (ρ_ A₂).hom := by
        simp [MonoidalCategory.tensorHom_def']
    _ = _ := by
      rw [← hf, show (f ≫ (uA ⊗ₘ uB)) ⊗ₘ uB' = f ▷ B' ≫ ((uA ⊗ₘ uB) ⊗ₘ uB') by
          rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp], Category.assoc,
        associator_naturality_assoc, ← id_tensorHom A₂, tensorHom_comp_tensorHom_assoc,
        Category.comp_id, MonoidalCategory.tensorHom_def', Category.assoc, rightUnitor_naturality]

end Pivotal

namespace CategoryTheory.PivotalCategoryB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The tetrahedral composite commutes with morphisms that intertwine its four parts. -/
theorem tetraComp_naturality {i j e l m n i₂ j₂ e₂ l₂ m₂ n₂ : C} (ui : i ⟶ i₂) (uj : j ⟶ j₂)
    (ue : e ⟶ e₂) (ul : l ⟶ l₂) (um : m ⟶ m₂) (un : n ⟶ n₂) {f₁ : m ⟶ e ⊗ l} {f₂ : e ⟶ i ⊗ j}
    {f₃ : j ⊗ l ⟶ n} {f₄ : i ⊗ n ⟶ m} {g₁ : m₂ ⟶ e₂ ⊗ l₂} {g₂ : e₂ ⟶ i₂ ⊗ j₂}
    {g₃ : j₂ ⊗ l₂ ⟶ n₂} {g₄ : i₂ ⊗ n₂ ⟶ m₂} (h₁ : f₁ ≫ (ue ⊗ₘ ul) = um ≫ g₁)
    (h₂ : f₂ ≫ (ui ⊗ₘ uj) = ue ≫ g₂) (h₃ : (uj ⊗ₘ ul) ≫ g₃ = f₃ ≫ un)
    (h₄ : (ui ⊗ₘ un) ≫ g₄ = f₄ ≫ um) :
    tetraComp f₁ f₂ f₃ f₄ ≫ um = um ≫ tetraComp g₁ g₂ g₃ g₄ := by
  dsimp only [tetraComp]
  rw [← reassoc_of% h₁]
  have e₂' : (ue ⊗ₘ ul) ≫ g₂ ▷ l₂ = (ue ≫ g₂) ⊗ₘ ul := by simp [MonoidalCategory.tensorHom_def']
  rw [reassoc_of% e₂', ← h₂]
  have e₃ : (ui ⊗ₘ (uj ⊗ₘ ul)) ≫ i₂ ◁ g₃ = i ◁ f₃ ≫ (ui ⊗ₘ un) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, h₃, ← id_tensorHom, tensorHom_comp_tensorHom]
    simp
  calc (f₁ ≫ f₂ ▷ l ≫ (α_ i j l).hom ≫ i ◁ f₃ ≫ f₄) ≫ um
      = f₁ ≫ f₂ ▷ l ≫ (α_ i j l).hom ≫ (i ◁ f₃ ≫ (ui ⊗ₘ un)) ≫ g₄ := by simp [h₄]
    _ = f₁ ≫ f₂ ▷ l ≫ ((α_ i j l).hom ≫ (ui ⊗ₘ (uj ⊗ₘ ul))) ≫ i₂ ◁ g₃ ≫ g₄ := by
      simp [← e₃]
    _ = _ := by
      rw [← associator_naturality, Category.assoc, ← tensorHom_id f₂,
        tensorHom_comp_tensorHom_assoc, Category.id_comp]

variable [RightRigidCategory C] [PivotalCategoryB C]

attribute [local instance] leftDualPairing

/-- A vertex lowered at its middle leg, after two rotations and on the other side. -/
theorem lower_splitLast_rotateFirst_rotateFirst {A B D : C} (A' B' D' : C) [ExactPairing A A']
    [ExactPairing A' A] [ExactPairing B B'] [ExactPairing B' B] [ExactPairing D D']
    [ExactPairing D' D] (hA : Pivotal.MatesAgree A A' A (Aᘁ : C) (𝟙 A))
    (hB : Pivotal.MatesAgree B B' B (Bᘁ : C) (𝟙 B))
    (hD : Pivotal.MatesAgree D D' D (Dᘁ : C) (𝟙 D)) (x : 𝟙_ C ⟶ A ⊗ (B ⊗ D)) :
    (tensorLeftHomEquiv B' D D' A).symm
        (Pivotal.splitLast B' (Pivotal.rotateFirst B' (Pivotal.rotateFirst A' x))) =
      (tensorRightHomEquiv D' B' B A).symm (Pivotal.splitLast D' x) := by
  rw [Pivotal.lower_splitLast D' B', rotateFirst_rotateFirst_rotateFirst A' B' D' hA hB hD]

namespace TetrahedralLabelling

attribute [local instance] edgePairing

variable (L : TetrahedralLabelling C)

/-- Isomorphisms of the ends that respect the evaluations conjugate the tetrahedral composite. -/
theorem tetraEnd_naturality (L' : TetrahedralLabelling C)
    (u : ∀ a b h, L.edgeObj a b h ⟶ L'.edgeObj a b h)
    (hu : ∀ a b (h : a ≠ b), (u a b h ⊗ₘ u b a h.symm) ≫
      ε_ (L'.edgeObj b a h.symm) (L'.edgeObj a b h) = ε_ (L.edgeObj b a h.symm) (L.edgeObj a b h))
    (φ₂ : L.multiplicitySpace (frame 2)) (φ₁ : L.multiplicitySpace (frame 1))
    (φ₀ : L.multiplicitySpace (frame 0)) (φ₃ : L.multiplicitySpace (frame 3)) :
    L.tetraEnd φ₂ φ₁ φ₀ φ₃ ≫ u 2 0 (vertex_ne rfl) =
      u 2 0 (vertex_ne rfl) ≫ L'.tetraEnd (φ₂ ≫ (u 2 0 (vertex_ne rfl) ⊗ₘ (u 2 3 (vertex_ne rfl) ⊗ₘ
          u 2 1 (vertex_ne rfl))))
        (φ₁ ≫ (u 1 2 (vertex_ne rfl) ⊗ₘ (u 1 3 (vertex_ne rfl) ⊗ₘ u 1 0 (vertex_ne rfl))))
        (φ₀ ≫ (u 0 1 (vertex_ne rfl) ⊗ₘ (u 0 3 (vertex_ne rfl) ⊗ₘ u 0 2 (vertex_ne rfl))))
        (φ₃ ≫ (u 3 0 (vertex_ne rfl) ⊗ₘ (u 3 1 (vertex_ne rfl) ⊗ₘ u 3 2 (vertex_ne rfl)))) := by
  have h₀ := Pivotal.splitLast_naturality (L.edgeObj 2 0 (vertex_ne rfl)) (L'.edgeObj 2 0
      (vertex_ne rfl)) (u 0 1 (vertex_ne rfl))
    (u 0 3 (vertex_ne rfl)) (u 0 2 (vertex_ne rfl)) (u 2 0 (vertex_ne rfl)) (hu 0 2
        (vertex_ne rfl)) φ₀
  have h₁ := Pivotal.splitLast_naturality (L.edgeObj 0 1 (vertex_ne rfl)) (L'.edgeObj 0 1
      (vertex_ne rfl)) (u 1 2 (vertex_ne rfl))
    (u 1 3 (vertex_ne rfl)) (u 1 0 (vertex_ne rfl)) (u 0 1 (vertex_ne rfl)) (hu 1 0
        (vertex_ne rfl)) φ₁
  have h₂ := Pivotal.splitLast_naturality (L.edgeObj 1 2 (vertex_ne rfl)) (L'.edgeObj 1 2
      (vertex_ne rfl)) (u 2 0 (vertex_ne rfl))
    (u 2 3 (vertex_ne rfl)) (u 2 1 (vertex_ne rfl)) (u 1 2 (vertex_ne rfl)) (hu 2 1
        (vertex_ne rfl)) φ₂
  have h₃' := rotateFirst_naturality (L.edgeObj 0 3 (vertex_ne rfl)) (L'.edgeObj 0 3
      (vertex_ne rfl))
    (L.edgePairing_compatible 3 0 (vertex_ne rfl)) (L'.edgePairing_compatible 3 0 (vertex_ne rfl))
        (u 3 0 (vertex_ne rfl))
    (u 3 1 (vertex_ne rfl)) (u 3 2 (vertex_ne rfl)) φ₃
  have h₃ := Pivotal.splitLast_naturality (L.edgeObj 0 3 (vertex_ne rfl)) (L'.edgeObj 0 3
      (vertex_ne rfl)) (u 3 1 (vertex_ne rfl))
    (u 3 2 (vertex_ne rfl)) (u 3 0 (vertex_ne rfl)) (u 0 3 (vertex_ne rfl)) (hu 3 0
        (vertex_ne rfl)) (Pivotal.rotateFirst (L.edgeObj 0 3 (vertex_ne rfl)) φ₃)
  rw [← h₃'] at h₃
  erw [Pivotal.splitLast_rotateFirst, Pivotal.splitLast_rotateFirst] at h₃
  exact tetraComp_naturality _ _ _ _ _ _ h₀.symm h₁.symm
    (Pivotal.lowerLeft_naturality _ _ _ (u 1 3 (vertex_ne rfl)) _ _ (hu 1 3 (vertex_ne rfl)) _ _
        h₃.symm)
    (Pivotal.lowerRight_naturality _ _ _ _ (u 3 2 (vertex_ne rfl)) _ (hu 2 3 (vertex_ne rfl)) _ _
        h₂.symm)

end TetrahedralLabelling

end CategoryTheory.PivotalCategoryB

namespace ModifiedTrace

/-- The rotation of order three of the tetrahedron. -/
def rotationThree : alternatingGroup (Fin 4) :=
  ⟨Equiv.swap 0 3 * Equiv.swap 3 2, Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩

/-- The rotation of order two of the tetrahedron. -/
def rotationTwo : alternatingGroup (Fin 4) :=
  ⟨Equiv.swap 0 3 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩

end ModifiedTrace

namespace FurtherTheory

open PivotalCategoryB TensorCat TetrahedralLabelling ModifiedTrace

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {A : ObjectProperty C} {d : C → k}

attribute [local instance] leftDualPairing edgePairing

variable (h : IsTrivalentAmbidextrous k A d) (L : TetrahedralLabelling C)
  (hL : ∀ a b h, A (L.edgeObj a b h)) (φ₂ : L.multiplicitySpace (frame 2))
  (φ₁ : L.multiplicitySpace (frame 1)) (φ₀ : L.multiplicitySpace (frame 0))
  (φ₃ : L.multiplicitySpace (frame 3))

include h hL in
/-- The rotation of order three. -/
theorem IsTrivalentAmbidextrous.tetraEnd_rotationThree :
    d (L.edgeObj 2 0 (vertex_ne rfl)) * endScalar k (L.tetraEnd φ₂ φ₁ φ₀ φ₃) =
      d (L.edgeObj 0 3 (vertex_ne rfl)) * endScalar k ((L.relabel rotationThree).tetraEnd
        (L.cyclicMap (frame 0) φ₀) (L.cyclicMap (frame 1 * turn) (L.cyclicMap (frame 1) φ₁))
        (L.cyclicMap (frame 3) φ₃) (L.cyclicMap (frame 2) φ₂)) := by
  refine (h.tetraComp_rotate _ _ _ _ (L.edgeObj 1 0 (vertex_ne rfl)) (L.edgeObj 3 1 (vertex_ne rfl))
    (L.edgePairing_compatible 0 1 (vertex_ne rfl)) (hL _ _ _) (hL _ _ _) (hL _ _ _)).trans ?_
  congr 2
  have c₀ : L.cyclicMap (frame 0) φ₀ = Pivotal.rotateFirst (A := L.edgeObj 0 1 (vertex_ne rfl))
      (B := L.edgeObj 0 3 (vertex_ne rfl)) (D := L.edgeObj 0 2 (vertex_ne rfl)) (L.edgeObj 1 0
          (vertex_ne rfl)) φ₀ :=
    L.cyclicMap_eq _ _
  have c₁ : L.cyclicMap (frame 1) φ₁ = Pivotal.rotateFirst (A := L.edgeObj 1 2 (vertex_ne rfl))
      (B := L.edgeObj 1 3 (vertex_ne rfl)) (D := L.edgeObj 1 0 (vertex_ne rfl)) (L.edgeObj 2 1
          (vertex_ne rfl)) φ₁ :=
    L.cyclicMap_eq _ _
  have c₂ : L.cyclicMap (frame 2) φ₂ = Pivotal.rotateFirst (A := L.edgeObj 2 0 (vertex_ne rfl))
      (B := L.edgeObj 2 3 (vertex_ne rfl)) (D := L.edgeObj 2 1 (vertex_ne rfl)) (L.edgeObj 0 2
          (vertex_ne rfl)) φ₂ :=
    L.cyclicMap_eq _ _
  have c₃ : L.cyclicMap (frame 3) φ₃ = Pivotal.rotateFirst (A := L.edgeObj 3 0 (vertex_ne rfl))
      (B := L.edgeObj 3 1 (vertex_ne rfl)) (D := L.edgeObj 3 2 (vertex_ne rfl)) (L.edgeObj 0 3
          (vertex_ne rfl)) φ₃ :=
    L.cyclicMap_eq _ _
  have c₁' : ∀ φ, L.cyclicMap (frame 1 * turn) φ = Pivotal.rotateFirst (A := L.edgeObj 1 3
      (vertex_ne rfl))
      (B := L.edgeObj 1 0 (vertex_ne rfl)) (D := L.edgeObj 1 2 (vertex_ne rfl)) (L.edgeObj 3 1
          (vertex_ne rfl)) φ :=
    fun φ => L.cyclicMap_eq _ φ
  have e₁ := lower_splitLast_rotateFirst_rotateFirst (A := L.edgeObj 1 2 (vertex_ne rfl))
    (B := L.edgeObj 1 3 (vertex_ne rfl)) (D := L.edgeObj 1 0 (vertex_ne rfl)) (L.edgeObj 2 1
        (vertex_ne rfl)) (L.edgeObj 3 1 (vertex_ne rfl))
    (L.edgeObj 0 1 (vertex_ne rfl)) (L.edgePairing_compatible _ _ _) (L.edgePairing_compatible _ _
        _)
    (L.edgePairing_compatible _ _ _) φ₁
  have e₂ := lower_splitLast_rotateFirst_rotateFirst (A := L.edgeObj 2 0 (vertex_ne rfl))
    (B := L.edgeObj 2 3 (vertex_ne rfl)) (D := L.edgeObj 2 1 (vertex_ne rfl)) (L.edgeObj 0 2
        (vertex_ne rfl)) (L.edgeObj 3 2 (vertex_ne rfl))
    (L.edgeObj 1 2 (vertex_ne rfl)) (L.edgePairing_compatible _ _ _) (L.edgePairing_compatible _ _
        _)
    (L.edgePairing_compatible _ _ _) φ₂
  have p₀ := Pivotal.lower_splitLast (A := L.edgeObj 0 1 (vertex_ne rfl)) (B := L.edgeObj 0 3
      (vertex_ne rfl))
    (D := L.edgeObj 0 2 (vertex_ne rfl)) (L.edgeObj 1 0 (vertex_ne rfl)) (L.edgeObj 2 0
        (vertex_ne rfl)) φ₀
  have q₂ := Pivotal.splitLast_rotateFirst (A := L.edgeObj 2 3 (vertex_ne rfl)) (B := L.edgeObj 2 1
      (vertex_ne rfl))
    (D := L.edgeObj 2 0 (vertex_ne rfl)) (L.edgeObj 3 2 (vertex_ne rfl))
    (Pivotal.rotateFirst (L.edgeObj 0 2 (vertex_ne rfl)) φ₂)
  have q₃ := Pivotal.splitLast_rotateFirst (A := L.edgeObj 3 0 (vertex_ne rfl)) (B := L.edgeObj 3 1
      (vertex_ne rfl))
    (D := L.edgeObj 3 2 (vertex_ne rfl)) (L.edgeObj 0 3 (vertex_ne rfl)) φ₃
  rw [← e₁, Equiv.apply_symm_apply, Equiv.apply_symm_apply, p₀, ← e₂, q₂, ← q₃, c₁', c₀, c₁,
    c₂, c₃]
  rfl

include h hL in
/-- The rotation of order two. -/
theorem IsTrivalentAmbidextrous.tetraEnd_rotationTwo :
    d (L.edgeObj 2 0 (vertex_ne rfl)) * endScalar k (L.tetraEnd φ₂ φ₁ φ₀ φ₃) =
      d (L.edgeObj 1 3 (vertex_ne rfl)) * endScalar k ((L.relabel rotationTwo).tetraEnd
        (L.cyclicMap (frame 1) φ₁) (L.cyclicMap (frame 2 * turn) (L.cyclicMap (frame 2) φ₂))
        (L.cyclicMap (frame 3 * turn) (L.cyclicMap (frame 3) φ₃)) (L.cyclicMap (frame 0) φ₀)) := by
  refine (h.tetraComp_flip _ _ _ _ (L.edgeObj 2 1 (vertex_ne rfl)) (L.edgeObj 3 0 (vertex_ne rfl))
    (L.edgePairing_compatible 1 2 (vertex_ne rfl)) (L.edgePairing_compatible 0 3 (vertex_ne rfl))
    (hL _ _ _) (hL _ _ _) (hL _ _ _) (hL _ _ _) (hL _ _ _)).trans ?_
  congr 2
  have c₀ : L.cyclicMap (frame 0) φ₀ = Pivotal.rotateFirst (A := L.edgeObj 0 1 (vertex_ne rfl))
      (B := L.edgeObj 0 3 (vertex_ne rfl)) (D := L.edgeObj 0 2 (vertex_ne rfl)) (L.edgeObj 1 0
          (vertex_ne rfl)) φ₀ :=
    L.cyclicMap_eq _ _
  have c₁ : L.cyclicMap (frame 1) φ₁ = Pivotal.rotateFirst (A := L.edgeObj 1 2 (vertex_ne rfl))
      (B := L.edgeObj 1 3 (vertex_ne rfl)) (D := L.edgeObj 1 0 (vertex_ne rfl)) (L.edgeObj 2 1
          (vertex_ne rfl)) φ₁ :=
    L.cyclicMap_eq _ _
  have c₂ : L.cyclicMap (frame 2) φ₂ = Pivotal.rotateFirst (A := L.edgeObj 2 0 (vertex_ne rfl))
      (B := L.edgeObj 2 3 (vertex_ne rfl)) (D := L.edgeObj 2 1 (vertex_ne rfl)) (L.edgeObj 0 2
          (vertex_ne rfl)) φ₂ :=
    L.cyclicMap_eq _ _
  have c₃ : L.cyclicMap (frame 3) φ₃ = Pivotal.rotateFirst (A := L.edgeObj 3 0 (vertex_ne rfl))
      (B := L.edgeObj 3 1 (vertex_ne rfl)) (D := L.edgeObj 3 2 (vertex_ne rfl)) (L.edgeObj 0 3
          (vertex_ne rfl)) φ₃ :=
    L.cyclicMap_eq _ _
  have c₂' : ∀ φ, L.cyclicMap (frame 2 * turn) φ = Pivotal.rotateFirst (A := L.edgeObj 2 3
      (vertex_ne rfl))
      (B := L.edgeObj 2 1 (vertex_ne rfl)) (D := L.edgeObj 2 0 (vertex_ne rfl)) (L.edgeObj 3 2
          (vertex_ne rfl)) φ :=
    fun φ => L.cyclicMap_eq _ φ
  have c₃' : ∀ φ, L.cyclicMap (frame 3 * turn) φ = Pivotal.rotateFirst (A := L.edgeObj 3 1
      (vertex_ne rfl))
      (B := L.edgeObj 3 2 (vertex_ne rfl)) (D := L.edgeObj 3 0 (vertex_ne rfl)) (L.edgeObj 1 3
          (vertex_ne rfl)) φ :=
    fun φ => L.cyclicMap_eq _ φ
  have e₀ := lower_splitLast_rotateFirst_rotateFirst (A := L.edgeObj 0 1 (vertex_ne rfl))
    (B := L.edgeObj 0 3 (vertex_ne rfl)) (D := L.edgeObj 0 2 (vertex_ne rfl)) (L.edgeObj 1 0
        (vertex_ne rfl)) (L.edgeObj 3 0 (vertex_ne rfl))
    (L.edgeObj 2 0 (vertex_ne rfl)) (L.edgePairing_compatible _ _ _) (L.edgePairing_compatible _ _
        _)
    (L.edgePairing_compatible _ _ _) φ₀
  have e₂ := lower_splitLast_rotateFirst_rotateFirst (A := L.edgeObj 2 0 (vertex_ne rfl))
    (B := L.edgeObj 2 3 (vertex_ne rfl)) (D := L.edgeObj 2 1 (vertex_ne rfl)) (L.edgeObj 0 2
        (vertex_ne rfl)) (L.edgeObj 3 2 (vertex_ne rfl))
    (L.edgeObj 1 2 (vertex_ne rfl)) (L.edgePairing_compatible _ _ _) (L.edgePairing_compatible _ _
        _)
    (L.edgePairing_compatible _ _ _) φ₂
  have q₀ := Pivotal.splitLast_rotateFirst (A := L.edgeObj 0 3 (vertex_ne rfl)) (B := L.edgeObj 0 2
      (vertex_ne rfl))
    (D := L.edgeObj 0 1 (vertex_ne rfl)) (L.edgeObj 3 0 (vertex_ne rfl))
    (Pivotal.rotateFirst (L.edgeObj 1 0 (vertex_ne rfl)) φ₀)
  have q₃ := Pivotal.splitLast_rotateFirst (A := L.edgeObj 3 0 (vertex_ne rfl)) (B := L.edgeObj 3 1
      (vertex_ne rfl))
    (D := L.edgeObj 3 2 (vertex_ne rfl)) (L.edgeObj 0 3 (vertex_ne rfl)) φ₃
  have p₁ := Pivotal.lower_splitLast (A := L.edgeObj 1 2 (vertex_ne rfl)) (B := L.edgeObj 1 3
      (vertex_ne rfl))
    (D := L.edgeObj 1 0 (vertex_ne rfl)) (L.edgeObj 2 1 (vertex_ne rfl)) (L.edgeObj 0 1
        (vertex_ne rfl)) φ₁
  have p₃ := Pivotal.lower_splitLast (A := L.edgeObj 3 1 (vertex_ne rfl)) (B := L.edgeObj 3 2
      (vertex_ne rfl))
    (D := L.edgeObj 3 0 (vertex_ne rfl)) (L.edgeObj 1 3 (vertex_ne rfl)) (L.edgeObj 0 3
        (vertex_ne rfl))
    (Pivotal.rotateFirst (L.edgeObj 0 3 (vertex_ne rfl)) φ₃)
  rw [← q₃, p₃, ← e₂, ← e₀, Equiv.apply_symm_apply, Equiv.apply_symm_apply, p₁, q₀, c₂', c₃',
    c₀, c₁, c₂, c₃]
  rfl

end FurtherTheory
