import Canon.Lemmas.DerivedGeometry.BaseChange.Proofs.LocallyProduct
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.RigidifiedAssembly
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Prestacks.Proofs.Products
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.Generation

/-!
# Prestacks that generate each other after products

A prestack `U` generates `V` universally if for every `W` some map `W × U ⟶ W × V` is generating.
This relation is transitive, contains the equivalences and is compatible with products.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*,
Proposition 3.24.

## Main definitions and results

* `SatakeTheory.GeneratesUniversally`, with `SatakeTheory.GeneratesUniversally.trans` and
  `SatakeTheory.GeneratesUniversally.prod`;
* `SatakeTheory.generatesUniversally_of_isEquivalence`: equivalences.
-/

universe u

open CategoryTheory SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace SatakeTheory

section Isomorphisms

variable {k : Type u} [Field k] (U V W : Prestack k)

/-- Products of three prestacks are associative. -/
def prodAssoc : prod (prod U V) W ≅ prod U (prod V W) where
  hom := prod.lift (prod.fst _ W ≫ prod.fst U V) (prod.map (prod.snd U V) (𝟙 W))
  inv := prod.lift (prod.map (𝟙 U) (prod.fst V W)) (prod.snd U _ ≫ prod.snd V W)
  hom_inv_id := by
    refine prod.hom_ext (prod.hom_ext ?_ ?_) ?_ <;>
      simp only [Category.assoc, Category.id_comp, Category.comp_id, prod.lift_fst, prod.lift_snd,
        prod.map_fst, prod.map_snd, reassoc_of% @prod.lift_snd.{u}]
  inv_hom_id := by
    refine prod.hom_ext ?_ (prod.hom_ext ?_ ?_) <;>
      simp only [Category.assoc, Category.id_comp, Category.comp_id, prod.lift_fst, prod.lift_snd,
        prod.map_fst, prod.map_snd, reassoc_of% @prod.lift_fst.{u}]

/-- The product with the point. -/
def prodPointIso : prod (Prestack.point k) U ≅ U where
  hom := prod.snd _ U
  inv := prod.lift (toPoint U) (𝟙 U)
  hom_inv_id := prod.hom_ext (toPoint_ext _ _) (by
    rw [Category.assoc, prod.lift_snd, Category.comp_id, Category.id_comp])
  inv_hom_id := prod.lift_snd _ _

end Isomorphisms

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {U V T U₁ U₂ V₁ V₂ : Prestack k}

variable (hm U V) in
/-- A prestack `U` generates `V` universally if for every `W` some map `W × U ⟶ W × V` is
generating. -/
def GeneratesUniversally : Prop :=
  ∀ W, ∃ g : prod W U ⟶ prod W V, IsGenerating hm fun _ : Unit => g

/-- The relation is transitive. -/
theorem GeneratesUniversally.trans (h : GeneratesUniversally hm U V)
    (h' : GeneratesUniversally hm V T) : GeneratesUniversally hm U T := fun W =>
  let ⟨f, hf⟩ := h W
  let ⟨g, hg⟩ := h' W
  ⟨f ≫ g, hf.comp hg⟩

/-- An isomorphism is generating. -/
theorem isGenerating_of_isIso (g : U ⟶ V) [IsIso g] : IsGenerating hm fun _ : Unit => g := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations U.property
  have : IsIso (Hom.points g) :=
    inferInstanceAs (IsIso ((ObjectProperty.ι _ ⋙ Over.forget _).map g))
  exact isGenerating_of_isEquivalence (isEquivalence_of_isIso _)

/-- Equivalences give generating maps of products. -/
theorem generatesUniversally_of_isEquivalence (f : U ⟶ V)
    (hf : InfinityCat.IsEquivalence (Hom.points f)) : GeneratesUniversally hm U V := by
  intro W
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations (prod U W).property
  have := quasicategory_of_leftFibrations (prod V W).property
  have h : IsEquivalenceOver U.obj.hom V.obj.hom f.hom.left :=
    hf.isEquivalenceOver (leftFibrations.isCoCartesianFibration U.property)
      (leftFibrations.isCoCartesianFibration V.property) (Hom.points_proj f)
  let g : prod U W ⟶ prod V W := ObjectProperty.homMk
    (baseProd.lift (baseProd.fst U.obj W.obj ≫ f.hom) (baseProd.snd U.obj W.obj))
  have hg : InfinityCat.IsEquivalence (Hom.points g) :=
    IsEquivalenceOver.isEquivalence (X := (prod U W).points) (Y := (prod V W).points)
      (h.prodRight U.property V.property W.property)
  exact ⟨(prodSwap W U).hom ≫ g ≫ (prodSwap V W).hom, (isGenerating_of_isIso _).comp
    ((isGenerating_of_isEquivalence hg).comp (isGenerating_of_isIso _))⟩

/-- Isomorphic prestacks generate each other. -/
theorem generatesUniversally_of_iso (e : U ≅ V) : GeneratesUniversally hm U V := fun W =>
  ⟨prod.map (𝟙 W) e.hom,
    have : IsIso (prod.map (𝟙 W) e.hom) := ⟨prod.map (𝟙 W) e.inv, by
        rw [prod.map_id_comp, e.hom_inv_id, prod.map_id_id], by
        rw [prod.map_id_comp, e.inv_hom_id, prod.map_id_id]⟩
    isGenerating_of_isIso _⟩

/-- A generating inclusion of the first factor of all products with `V`. -/
theorem generatesUniversally_prod (h : ∀ W, ∃ c : W ⟶ prod W V, IsGenerating hm fun _ : Unit => c) :
    GeneratesUniversally hm U (prod U V) := fun W =>
  let ⟨c, hc⟩ := h (prod W U)
  ⟨c ≫ (prodAssoc W U V).hom, hc.comp (isGenerating_of_isIso _)⟩

/-- The relation is kept by products with a prestack on the left. -/
theorem GeneratesUniversally.prodLeft (h : GeneratesUniversally hm U V) (T : Prestack k) :
    GeneratesUniversally hm (prod T U) (prod T V) := fun W =>
  let ⟨g, hg⟩ := h (prod W T)
  ⟨(prodAssoc W T U).inv ≫ g ≫ (prodAssoc W T V).hom,
    (isGenerating_of_isIso _).comp (hg.comp (isGenerating_of_isIso _))⟩

/-- **The relation is compatible with products.** -/
theorem GeneratesUniversally.prod (h₁ : GeneratesUniversally hm U₁ V₁)
    (h₂ : GeneratesUniversally hm U₂ V₂) :
    GeneratesUniversally hm (prod U₁ U₂) (prod V₁ V₂) :=
  (h₂.prodLeft U₁).trans ((generatesUniversally_of_iso (prodSwap U₁ V₂)).trans
    ((h₁.prodLeft V₂).trans (generatesUniversally_of_iso (prodSwap V₂ V₁))))

/-- A prestack that generates another one universally has a generating map to it. -/
theorem GeneratesUniversally.exists_isGenerating (h : GeneratesUniversally hm U V) :
    ∃ g : U ⟶ V, IsGenerating hm fun _ : Unit => g :=
  let ⟨g, hg⟩ := h (Prestack.point k)
  ⟨(prodPointIso U).inv ≫ g ≫ (prodPointIso V).hom,
    (isGenerating_of_isIso _).comp (hg.comp (isGenerating_of_isIso _))⟩

end SatakeTheory

end
