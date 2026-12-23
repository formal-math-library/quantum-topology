import Canon.Lemmas.InfinityCat.AdjunctionTransport
import Canon.Lemmas.InfinityCat.CoCartesianArrowsOver.Fibre
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction

/-!
# Right adjoints of functors that keep one factor

A functor between products that is the identity on the first factors and has a right adjoint on the
second ones has a right adjoint, and every right adjoint of it keeps the first factor: the counit is
invertible there.

See more: Lurie, *Higher topos theory*, Section 5.2.2.

## Main results

* `SatakeTheory.exists_rightAdjoint_of_factor`: the right adjoint.
* `SatakeTheory.isInvertibleTransformation_counit_of_factor`: its counit on the first factor.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace SatakeTheory

section Ordinary

universe v₁ v₂ v₃ v₄ v₅ u₁ u₂ u₃ u₄ u₅

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B] {X : Type u₃}
  [Category.{v₃} X] {A₀ : Type u₄} [Category.{v₄} A₀] {B₀ : Type u₅} [Category.{v₅} B₀]
  {L : A ⥤ B} {G : B ⥤ A} {K : A ⥤ X} {a : A ⥤ A₀} {F : B ⥤ X} {b : B ⥤ B₀} {L₀ : A₀ ⥤ B₀}

/-- If a left adjoint is the identity on one factor, so is its right adjoint: the counit is
invertible there. -/
theorem isIso_map_counit_of_factor (adj : L ⊣ G) [(K.prod' a).IsEquivalence]
    [(F.prod' b).Full] [(F.prod' b).Faithful] (α : L ⋙ F ≅ K) (β : L ⋙ b ≅ a ⋙ L₀) (n : B) :
    IsIso (F.map (adj.counit.app n)) := by
  obtain ⟨x, ⟨i⟩⟩ : ∃ x, Nonempty ((K.prod' a).obj x ≅ (F.obj n, a.obj (G.obj n))) :=
    ⟨_, ⟨(K.prod' a).objObjPreimageIso _⟩⟩
  let u : K.obj x ≅ F.obj n := (CategoryTheory.Prod.fst _ _).mapIso i
  let v : a.obj x ≅ a.obj (G.obj n) := (CategoryTheory.Prod.snd _ _).mapIso i
  obtain ⟨f, hf⟩ := (F.prod' b).map_surjective (X := L.obj x) (Y := n)
    (α.hom.app x ≫ u.hom, β.hom.app x ≫ L₀.map v.hom ≫ β.inv.app _ ≫ b.map (adj.counit.app n))
  obtain ⟨ψ, hψ⟩ := (K.prod' a).map_surjective (X := G.obj n) (Y := x)
    (α.inv.app _ ≫ F.map (adj.counit.app n) ≫ u.inv, v.inv)
  have hf₁ : F.map f = α.hom.app x ≫ u.hom := congrArg (·.1) hf
  have hf₂ : b.map f = _ := congrArg (·.2) hf
  have hψ₁ : K.map ψ = _ := congrArg (·.1) hψ
  have hψ₂ : a.map ψ = v.inv := congrArg (·.2) hψ
  have nα := α.hom.naturality ψ
  have nβ := β.hom.naturality ψ
  simp only [Functor.comp_map] at nα nβ
  have h₁ : L.map ψ ≫ f = adj.counit.app n := by
    refine (F.prod' b).map_injective (Prod.ext ?_ ?_)
    · change F.map (L.map ψ ≫ f) = F.map (adj.counit.app n)
      rw [F.map_comp, hf₁, reassoc_of% nα, hψ₁]
      simp
    · change b.map (L.map ψ ≫ f) = b.map (adj.counit.app n)
      rw [b.map_comp, hf₂, reassoc_of% nβ, hψ₂, ← L₀.map_comp_assoc]
      simp
  obtain ⟨φ, hφ⟩ := (adj.homEquiv x n).symm.surjective f
  rw [adj.homEquiv_counit] at hφ
  have h₂ : ψ ≫ φ = 𝟙 _ := by
    apply (adj.homEquiv _ n).symm.injective
    simp only [adj.homEquiv_counit, L.map_comp, Category.assoc, hφ, h₁, L.map_id, Category.id_comp]
  have : IsIso (F.map f) := by rw [hf₁]; infer_instance
  refine ⟨inv (F.map f) ≫ F.map (L.map φ), ?_, ?_⟩
  · rw [← h₁, F.map_comp, Category.assoc, IsIso.hom_inv_id_assoc, ← F.map_comp, ← L.map_comp, h₂,
      L.map_id]
    exact F.map_id _
  · rw [Category.assoc, ← F.map_comp, hφ, IsIso.inv_hom_id]

end Ordinary


/-- An equivalence to a product is an equivalence of homotopy categories in both factors
together. -/
theorem isEquivalence_prod'_of_isEquivalence_lift {W Y Z : SSet.{u}} {f : W ⟶ Y} {g : W ⟶ Z}
    (h : InfinityCat.IsEquivalence (lift f g)) :
    ((Truncated.mapHomotopyCategory ((truncation 2).map f)).prod'
      (Truncated.mapHomotopyCategory ((truncation 2).map g))).IsEquivalence := by
  have : (Truncated.mapHomotopyCategory ((truncation 2).map (lift f g))).IsEquivalence :=
    InfinityCat.isEquivalence_hoFunctor_map h
  let P : ((truncation 2).obj (Y ⊗ Z)).HomotopyCategory ⥤ _ :=
    Truncated.HomotopyCategory.BinaryProduct.functor ((truncation 2).obj Y) ((truncation 2).obj Z)
  have : P.IsEquivalence :=
    (Truncated.HomotopyCategory.BinaryProduct.equivalence _ _).isEquivalence_functor
  have e : Truncated.mapHomotopyCategory ((truncation 2).map (lift f g)) ⋙ P =
      (Truncated.mapHomotopyCategory ((truncation 2).map f)).prod'
        (Truncated.mapHomotopyCategory ((truncation 2).map g)) :=
    Truncated.HomotopyCategory.functor_ext (fun _ => rfl) fun _ _ _ =>
      ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact e ▸ Functor.isEquivalence_trans _ _

/-- The product of an adjunction with a fixed quasicategory. -/
theorem nonempty_adjunction_whiskerLeft {A B : SSet.QCat.{u}} {F : A ⟶ B} {G : B ⟶ A}
    (adj : InfinityCat.Adjunction F G) (X : SSet.{u})
    [hA : Quasicategory (X ⊗ A.obj)] [hB : Quasicategory (X ⊗ B.obj)] :
    Nonempty (InfinityCat.Adjunction (C := ⟨X ⊗ A.obj, hA⟩) (D := ⟨X ⊗ B.obj, hB⟩)
      (ObjectProperty.homMk (X ◁ F.hom)) (ObjectProperty.homMk (X ◁ G.hom))) := by
  have h₀ : ∀ A : SSet.{u}, (ι₀ : X ⊗ A ⟶ _) ≫ (α_ X A Δ[1]).hom = X ◁ ι₀ := fun A =>
    CartesianMonoidalCategory.hom_ext _ _ (by simp)
      (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
  have h₁ : ∀ A : SSet.{u}, (ι₁ : X ⊗ A ⟶ _) ≫ (α_ X A Δ[1]).hom = X ◁ ι₁ := fun A =>
    CartesianMonoidalCategory.hom_ext _ _ (by simp)
      (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
  have hf : ∀ A : SSet.{u}, fst (X ⊗ A) Δ[1] = (α_ X A Δ[1]).hom ≫ X ◁ fst A Δ[1] := fun A =>
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  obtain ⟨σ, hσ₂, hσ₀, hσ₁⟩ := adj.left_triangle
  obtain ⟨τ, hτ₂, hτ₀, hτ₁⟩ := adj.right_triangle
  refine ⟨{
    unit := (α_ _ _ _).hom ≫ X ◁ adj.unit
    counit := (α_ _ _ _).hom ≫ X ◁ adj.counit
    ι₀_unit := by
      rw [reassoc_of% h₀, ← whiskerLeft_comp, adj.ι₀_unit, whiskerLeft_id]
    ι₁_unit := by
      rw [reassoc_of% h₁, ← whiskerLeft_comp, adj.ι₁_unit, whiskerLeft_comp]; rfl
    ι₀_counit := by
      rw [reassoc_of% h₀, ← whiskerLeft_comp, adj.ι₀_counit, whiskerLeft_comp]; rfl
    ι₁_counit := by
      rw [reassoc_of% h₁, ← whiskerLeft_comp, adj.ι₁_counit, whiskerLeft_id]
    left_triangle := ⟨(α_ _ _ _).hom ≫ X ◁ σ, ?_, ?_, ?_⟩
    right_triangle := ⟨(α_ _ _ _).hom ≫ X ◁ τ, ?_, ?_, ?_⟩ }⟩
  all_goals simp only [associator_naturality_right_assoc, ← whiskerLeft_comp, hσ₂, hσ₀, hσ₁, hτ₂,
    hτ₀, hτ₁, ObjectProperty.homMk_hom, associator_naturality_middle_assoc, Category.assoc, hf]

variable {A B A₀ B₀ : SSet.QCat.{u}} {L : A ⟶ B} {X : SSet.{u}} {K : A.obj ⟶ X}
  {a : A.obj ⟶ A₀.obj} {F : B.obj ⟶ X} {b : B.obj ⟶ B₀.obj} {L₀ : A₀ ⟶ B₀}

/-- A functor that is the identity on one factor and has a right adjoint on the other one has a
right adjoint. -/
theorem exists_rightAdjoint_of_factor (hA : InfinityCat.IsEquivalence (lift K a))
    (hB : InfinityCat.IsEquivalence (lift F b))
    (h₁ : InfinityCat.AreNaturallyEquivalent (L.hom ≫ F) K)
    (h₂ : InfinityCat.AreNaturallyEquivalent (L.hom ≫ b) (a ≫ L₀.hom)) [Quasicategory X]
    {G₀ : B₀ ⟶ A₀} (adj₀ : InfinityCat.Adjunction L₀ G₀) :
    ∃ G : B ⟶ A, Nonempty (InfinityCat.Adjunction L G) := by
  have := hA.2.1
  have := hB.2.1
  obtain ⟨adj⟩ := nonempty_adjunction_whiskerLeft adj₀ X
  refine InfinityCat.exists_rightAdjoint_of_equivalence L adj
    (ΦC := ObjectProperty.homMk (lift K a)) (ΦD := ObjectProperty.homMk (lift F b)) hA hB ?_
  have := (h₁.lift_left (L.hom ≫ b)).trans (h₂.lift K)
  simpa using this

/-- The counit of such an adjunction is invertible on the first factor. -/
theorem isInvertibleTransformation_counit_of_factor (hA : InfinityCat.IsEquivalence (lift K a))
    (hB : InfinityCat.IsEquivalence (lift F b))
    (h₁ : InfinityCat.AreNaturallyEquivalent (L.hom ≫ F) K)
    (h₂ : InfinityCat.AreNaturallyEquivalent (L.hom ≫ b) (a ≫ L₀.hom)) [Quasicategory X]
    {G : B ⟶ A} (adj : InfinityCat.Adjunction L G) :
    InfinityCat.IsInvertibleTransformation (adj.counit ≫ F) := by
  have := A.property
  have := B.property
  have := B₀.property
  have := isEquivalence_prod'_of_isEquivalence_lift hA
  have := isEquivalence_prod'_of_isEquivalence_lift hB
  obtain ⟨α⟩ := h₁.nonempty_iso_hoFunctor
  obtain ⟨β⟩ := h₂.nonempty_iso_hoFunctor
  rw [hoFunctor.map_comp] at α β
  rw [hoFunctor.map_comp] at β
  refine (InfinityCat.MapEdge.isInvertibleTransformation_iff (f := (G.hom ≫ L.hom) ≫ F) (g := F) _
    (by rw [← Category.assoc, adj.ι₀_counit])
    (by rw [← Category.assoc, adj.ι₁_counit, Category.id_comp])).2 fun k => ?_
  exact isIso_map_counit_of_factor (K := Truncated.mapHomotopyCategory ((truncation 2).map K))
    (a := Truncated.mapHomotopyCategory ((truncation 2).map a))
    (F := Truncated.mapHomotopyCategory ((truncation 2).map F))
    (b := Truncated.mapHomotopyCategory ((truncation 2).map b)) adj.homotopyCategoryAdjunction
    α β (.mk k)

end SatakeTheory
