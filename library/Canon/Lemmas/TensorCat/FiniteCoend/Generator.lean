/-
Dinatural families read on one projective generator.
-/
import Canon.Lemmas.TensorCat.Finite.Morita
import Canon.TensorCat.DualCoend
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Dinatural families and a projective generator

Let `G` be a projective object of a linear abelian category with duals such that every object is a
quotient of a finite direct sum of copies of `G`.  A dinatural family on the objects `X ⊗ ᘁX` is
determined by its member on `G ⊗ ᘁG`, and every morphism out of `G ⊗ ᘁG` that does not see on which
of the two factors an endomorphism of `G` acts belongs to a dinatural family.

* `FurtherNotions.Covers G`: every object is a quotient of a finite direct sum of copies of `G`.
* `FurtherNotions.exists_projective_covers`: a finite abelian category has such a projective object.
* `FurtherNotions.Covers.exists_natTrans`: extension of a morphism to a natural transformation.
* `FurtherNotions.Covers.exists_isDinaturalDual`: extension of a morphism to a dinatural family.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe w v u v₂ u₂

namespace FurtherNotions

attribute [local instance] Abelian.hasFiniteBiproducts

section Abelian

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Every object is a quotient of a finite direct sum of copies of `G`. -/
def Covers (G : C) : Prop :=
  ∀ X : C, ∃ (n : ℕ) (s : Fin n → (G ⟶ X)), Epi (biproduct.desc s)

/-- A finite abelian category has a projective object of which finite direct sums cover every
object. -/
theorem exists_projective_covers (k : Type w) [Field k] [Linear k C] [IsFiniteAbelian k C] :
    ∃ G : C, Projective G ∧ Covers G := by
  have := IsFiniteAbelian.enoughProjectives (k := k) (C := C)
  obtain ⟨G, hG, hdet⟩ := exists_projective_detecting_isZero
    (IsLocallyFinite.hasFiniteLength (k := k) (C := C))
    (IsFiniteAbelian.finite_simples (k := k) (C := C))
  refine ⟨G, hG, fun X => ?_⟩
  have := IsLocallyFinite.finite_hom (k := k) G X
  let b := Module.finBasis k (G ⟶ X)
  refine ⟨_, b, Preadditive.epi_of_isZero_cokernel _ (hdet _ fun h => ?_)⟩
  have hz : ∀ f : G ⟶ X, f ≫ cokernel.π (biproduct.desc b) = 0 := fun f => by
    rw [← b.sum_repr f, Preadditive.sum_comp]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Linear.smul_comp, ← biproduct.ι_desc (⇑b) j, Category.assoc, cokernel.condition,
      comp_zero, smul_zero]
  rw [← Projective.factorThru_comp h (cokernel.π (biproduct.desc b))]
  exact hz _

/-- Morphisms out of the value of a right exact functor are equal when they agree after the images
of all morphisms out of `G`. -/
theorem Covers.map_ext {D : Type u₂} [Category.{v₂} D] [Preadditive D] (F : C ⥤ D) [F.Additive]
    [PreservesFiniteColimits F] {G : C} (hG : Covers G) {X : C} {Y : D} {a b : F.obj X ⟶ Y}
    (h : ∀ s : G ⟶ X, F.map s ≫ a = F.map s ≫ b) : a = b := by
  obtain ⟨n, s, hs⟩ := hG X
  rw [← cancel_epi (F.map (biproduct.desc s)), biproduct.desc_eq, F.map_sum, Preadditive.sum_comp,
    Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun j _ => by rw [F.map_comp, Category.assoc, Category.assoc, h]

/-- Morphisms that agree on all morphisms out of `G` are equal. -/
theorem Covers.hom_ext {G X Y : C} (hG : Covers G) {f g : X ⟶ Y}
    (h : ∀ s : G ⟶ X, s ≫ f = s ≫ g) : f = g :=
  hG.map_ext (𝟭 C) h

/-- A morphism at a projective generator that commutes with the endomorphisms of the generator
extends to a natural transformation out of a right exact functor. -/
theorem Covers.exists_natTrans {D : Type u₂} [Category.{v₂} D] [Preadditive D] {G : C}
    [Projective G] (hG : Covers G) (F T : C ⥤ D) [F.Additive] [PreservesFiniteColimits F]
    [T.Additive] (φ : F.obj G ⟶ T.obj G) (hφ : ∀ r : G ⟶ G, F.map r ≫ φ = φ ≫ T.map r) :
    ∃ α : F ⟶ T, α.app G = φ := by
  have ex : ∀ X : C, ∃ a : F.obj X ⟶ T.obj X, ∀ s : G ⟶ X, F.map s ≫ a = φ ≫ T.map s := by
    intro X
    obtain ⟨n, s, hs⟩ := hG X
    let q := biproduct.desc s
    let t : F.obj (⨁ fun _ : Fin n => G) ⟶ T.obj X :=
      ∑ i, F.map (biproduct.π _ i) ≫ φ ≫ T.map (s i)
    have ht : ∀ r : G ⟶ ⨁ fun _ : Fin n => G, F.map r ≫ t = φ ≫ T.map (r ≫ q) := fun r => by
      have hq : q = ∑ i, biproduct.π _ i ≫ s i := biproduct.desc_eq
      simp only [t, hq, Preadditive.comp_sum, T.map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← F.map_comp_assoc, ← Category.assoc (F.map _), hφ, Category.assoc, ← T.map_comp,
        Category.assoc]
    have hk : F.map (kernel.ι q) ≫ t = 0 := hG.map_ext F fun r => by
      rw [← F.map_comp_assoc, ht, Category.assoc, kernel.condition, comp_zero, comp_zero,
        T.map_zero, comp_zero]
    obtain ⟨a, ha⟩ : ∃ a : F.obj X ⟶ T.obj X, F.map q ≫ a = t :=
      ⟨_, (CokernelCofork.IsColimit.desc' (CokernelCofork.mapIsColimit _
        (Abelian.epiIsCokernelOfKernel _ (kernelIsKernel q)) F) t hk).2⟩
    exact ⟨a, fun r => by rw [← Projective.factorThru_comp r q, F.map_comp_assoc, ha, ht]⟩
  choose a ha using ex
  refine ⟨{ app := a, naturality := fun X Y f => hG.map_ext F fun s => ?_ }, ?_⟩
  · rw [← F.map_comp_assoc, ha, ← Category.assoc, ha, Category.assoc, T.map_comp]
  · simpa using ha G (𝟙 G)

end Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [LeftRigidCategory C]

/-- A morphism out of `G ⊗ ᘁG` that does not see on which factor an endomorphism of `G` acts belongs
to a dinatural family.  It is enough to test endomorphisms that span all of them. -/
theorem Covers.exists_isDinaturalDual (k : Type w) [Field k] [Linear k C] [MonoidalLinear k C]
    {G : C} [Projective G] (hG : Covers G) {J : Type*} {b : J → (G ⟶ G)}
    (hb : ⊤ ≤ Submodule.span k (Set.range b)) {W : C} (u : G ⊗ (ᘁG : C) ⟶ W)
    (hu : ∀ j, b j ▷ (ᘁG : C) ≫ u = G ◁ (ᘁ(b j)) ≫ u) :
    ∃ g : ∀ X : C, X ⊗ (ᘁX : C) ⟶ W, IsDinaturalDual (𝟭 C) g ∧ g G = u := by
  let φ : G ⟶ W ⊗ G := (ρ_ G).inv ≫ G ◁ η_ (ᘁG : C) G ≫ (α_ G (ᘁG : C) G).inv ≫ u ▷ G
  have hφ : ∀ r : G ⟶ G, r ≫ φ = φ ≫ W ◁ r := fun r => by
    induction hb (Submodule.mem_top (x := r)) using Submodule.span_induction with
    | mem r hr =>
      obtain ⟨j, rfl⟩ := hr
      calc
        _ = (ρ_ G).inv ≫ G ◁ η_ (ᘁG : C) G ≫ (α_ G (ᘁG : C) G).inv ≫
              (b j ▷ (ᘁG : C) ≫ u) ▷ G := by
          dsimp only [φ]
          rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, comp_whiskerRight,
            associator_inv_naturality_left_assoc]
        _ = (ρ_ G).inv ≫ G ◁ (η_ (ᘁG : C) G ≫ (ᘁ(b j)) ▷ G) ≫ (α_ G (ᘁG : C) G).inv ≫
              u ▷ G := by
          rw [hu]; simp
        _ = _ := by
          rw [coevaluation_comp_leftAdjointMate, MonoidalCategory.whiskerLeft_comp]
          simp only [φ, Category.assoc]
          rw [associator_inv_naturality_right_assoc, whisker_exchange]
    | zero => simp
    | add r s _ _ hr hs =>
      rw [Preadditive.add_comp, hr, hs, MonoidalPreadditive.whiskerLeft_add, Preadditive.comp_add]
    | smul c r _ hr =>
      rw [Linear.smul_comp, hr, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul]
  obtain ⟨α, hα⟩ := hG.exists_natTrans (𝟭 C) (tensorLeft W) φ hφ
  refine ⟨fun X => α.app X ▷ (ᘁX : C) ≫ (α_ W X (ᘁX : C)).hom ≫ W ◁ ε_ (ᘁX : C) X ≫ (ρ_ W).hom,
    fun A B f => ?_, ?_⟩
  · have hn : f ≫ α.app B = α.app A ≫ W ◁ f := α.naturality f
    simp only [Functor.id_map]
    rw [← comp_whiskerRight_assoc, hn, comp_whiskerRight_assoc, associator_naturality_middle_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, ← leftAdjointMate_comp_evaluation,
      whisker_exchange_assoc]
    simp
  · dsimp only
    rw [hα]
    calc
      _ = 𝟙 _ ⊗≫ (G ◁ η_ (ᘁG : C) G ▷ (ᘁG : C) ⊗≫ (u ▷ (G ⊗ (ᘁG : C)) ≫ W ◁ ε_ (ᘁG : C) G)) ⊗≫
          𝟙 _ := by dsimp only [φ]; monoidal
      _ = 𝟙 _ ⊗≫ G ◁ (η_ (ᘁG : C) G ▷ (ᘁG : C) ⊗≫ (ᘁG : C) ◁ ε_ (ᘁG : C) G) ⊗≫ u ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = u := by
        rw [ExactPairing.evaluation_coevaluation'']; monoidal

/-- Morphisms out of the image of `L ⊗ ᘁL` under a right exact functor are equal when they agree
after the morphisms `G ⟶ L`. -/
theorem Covers.map_hom_ext {D : Type u₂} [Category.{v₂} D] [Preadditive D] (ι : C ⥤ D) [ι.Additive]
    [PreservesFiniteColimits ι] {G : C} (hG : Covers G) {L : C} {Z : D}
    {a b : ι.obj (L ⊗ (ᘁL : C)) ⟶ Z}
    (h : ∀ s : G ⟶ L, ι.map (s ▷ (ᘁL : C)) ≫ a = ι.map (s ▷ (ᘁL : C)) ≫ b) : a = b :=
  have := (tensorRightAdjunction (ᘁL : C) L).leftAdjoint_preservesColimits
  have := comp_preservesFiniteColimits (tensorRight (ᘁL : C)) ι
  hG.map_ext (tensorRight (ᘁL : C) ⋙ ι) h

end FurtherNotions
