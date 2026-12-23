import Canon.Lemmas.MainEquivalence.TensorLinear.CouniversalPairs
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.SectionTransformation
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.ValuesOnModules
import Canon.Lemmas.SatakeTheory.Tori.Orbit.ModuleOrbits

/-!
# Right adjoints of maps of families, after sections of colours

Let two families of modules be embedded in the sections of colours by the orbits of `y₁` and `y₂`,
and let `Φ` be a map between them that keeps the colours, sends `y₁` to `y₂` and keeps couniversal
arrows.  On modules without labels a right adjoint of `Φ`, followed by the first embedding, is the
second embedding: the universal colours with an arrow from their value on `y₂` to a module are those
with an arrow from their value on `y₁` to its image under the right adjoint.

See more: Lurie, *Higher algebra*, Section 4.7.4.

## Main results

* `SatakeTheory.CoarseFunctor.equivalent_orbit_relabelledMap`: values of colours on `y₁` and `y₂`.
* `SatakeTheory.CoarseFunctor.equivalent_sections_of_couniversal`: sections of couniversal arrows.
* `SatakeTheory.CoarseFunctor.equivalent_sections_of_adjunction`: sections after a right adjoint.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat LanglandsStatement LanglandsTheory
open InfinityCat.SegalFibration (mapHo)
open SSet.Truncated (HomotopyCategory)
open SatakeTheory.ColourEmbedding (relabelledMap relabelledMap_snd)

noncomputable section

namespace SatakeTheory.CoarseFunctor

attribute [local instance] quasicategory_fibre

variable {E₁ E₂ R N : SSet.{w}} {q₁ : E₁ ⟶ nerve PlainOperator.{w}}
  {q₂ : E₂ ⟶ nerve PlainOperator.{w}} {r : R ⟶ nerve FactorisationOperad.{w}} {col₁ : E₁ ⟶ R}
  {col₂ : E₂ ⟶ R} (hq₁ : IsCoCartesianFibration q₁) (hq₂ : IsCoCartesianFibration q₂)
  (hr : IsCoCartesianFibration r) (hcol₂ : col₂ ≫ r = q₂ ≫ nerveMap PlainOperator.colours)
  (hcc₂ : ∀ e, IsCoCartesianEdge q₂ e → IsCoCartesianEdge r (col₂.app _ e))
  (hid₂ : ∀ P : FactorisationOperad.{w}, ∃ F : (fibre q₂ (nerveEquiv.symm
      (PlainOperator.besideModule.obj P)) : SSet.{w}) ⟶
      fibre q₂ (nerveEquiv.symm (PlainOperator.moduleObject 0)),
    IsAssociatedFunctor q₂ (nerve.edgeMk (PlainOperator.forgetColours.app P)) F ∧
      IsEquivalence (CartesianMonoidalCategory.lift (colourMap hcol₂ _) F))
  {Φ : E₁ ⟶ E₂} (hΦ : Φ ≫ q₂ = q₁)
  (hc : ∀ e, IsCoCartesianEdge q₁ e → IsCoCartesianEdge q₂ (Φ.app _ e))
  (hΦc : AreNaturallyEquivalentOver r (Φ ≫ col₂) col₁)

include hq₁ hq₂ hr hcc₂ hid₂ hc hΦc

/-- **The values of colours on `y₂`** are the images of those on `y₁`. -/
theorem equivalent_orbit_relabelledMap {y₁ : (modulesOver q₁ 0) _⦋0⦌}
    {y₂ : (modulesOver q₂ 0) _⦋0⦌} (Y₁ : OrbitEmbedding q₁ r col₁ y₁)
    (Y₂ : OrbitEmbedding q₂ r col₂ y₂)
    (hy : AreNaturallyEquivalent ((SSet.const y₁ : Δ[0] ⟶ _) ≫ InfinityCat.fibreMap Φ hΦ _)
      (SSet.const y₂)) :
    AreNaturallyEquivalentOver (pullback.snd _ _) Y₂.orbit (Y₁.orbit ≫ relabelledMap Φ hΦ) := by
  have := hq₂.1
  refine (actsWithValues_orbit hq₂ hr Y₂).equivalent hq₂ hr hcol₂ hcc₂ hid₂
    ((actsWithValues_orbit hq₁ hr Y₁).comp_over hr hΦ hc hΦc)
      (CatTransfer.areNaturallyEquivalentOver_symm hq₂ ?_)
  have h := CatTransfer.areNaturallyEquivalentOver_comp_left
    (SSet.const (X := newColours r) (stdSimplex.obj₀Equiv.symm 0)) hy.comp_fibre_ι
  have hΦι : InfinityCat.fibreMap Φ hΦ _ ≫ (fibre q₂ _).ι = (fibre q₁ (nerveEquiv.symm
    (PlainOperator.moduleObject 0))).ι ≫ Φ := Subcomplex.lift_ι _ _
  rw [Category.assoc, hΦι, ← Category.assoc, comp_const, ← Category.assoc] at h
  exact (congrArg (AreNaturallyEquivalentOver q₂ _) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (comp_const _ _)))).mp h

/-- **Embeddings in sections agree on couniversal arrows**: arrows `c` from the values of `Φ` at
`g y` to `i y` that are couniversal and natural in `y` identify the sections of `g y` and `i y`. -/
theorem equivalent_sections_of_couniversal (hκ : KeepsCouniversalArrows hΦ)
    {y₁ : (modulesOver q₁ 0) _⦋0⦌} {y₂ : (modulesOver q₂ 0) _⦋0⦌} (Y₁ : OrbitEmbedding q₁ r col₁ y₁)
    (Y₂ : OrbitEmbedding q₂ r col₂ y₂)
    (hy : AreNaturallyEquivalent ((SSet.const y₁ : Δ[0] ⟶ _) ≫ InfinityCat.fibreMap Φ hΦ _)
      (SSet.const y₂)) {g : N ⟶ modulesOver q₁ 0} {i : N ⟶ modulesOver q₂ 0}
    {c : N ⊗ Δ[1] ⟶ modulesOver q₂ 0} (c₀ : ι₀ ≫ c = g ≫ InfinityCat.fibreMap Φ hΦ _)
    (c₁ : ι₁ ≫ c = i)
    (hu : ∀ (y : N _⦋0⦌) (M), Function.Bijective fun
      f : M ⟶ (mapHo g).obj (HomotopyCategory.mk y) =>
        (mapHo (InfinityCat.fibreMap Φ hΦ _)).map f ≫
          HomotopyCategory.homMk (MapEdge.component c c₀ c₁ y).toTruncated) :
    AreNaturallyEquivalent (g ≫ InfinityCat.fibreMap Y₁.map Y₁.map_proj _)
      (i ≫ InfinityCat.fibreMap Y₂.map Y₂.map_proj _) := by
  have hr' : IsCoCartesianFibration (pullback.snd r (nerveMap LabelledOperator.colours)) :=
    .of_isPullback (IsPullback.of_hasPullback _ _) hr
  have := hr'.1
  have := (IsCoCartesianFibration.of_isPullback (IsPullback.of_hasPullback q₁
    (nerveMap LabelledOperator.relabel)) hq₁).1
  have := (IsCoCartesianFibration.of_isPullback (IsPullback.of_hasPullback q₂
    (nerveMap LabelledOperator.relabel)) hq₂).1
  have hg : (g ≫ (fibre q₁ _).ι) ≫ q₁ =
      SSet.const (nerveEquiv.symm (PlainOperator.moduleObject 0)) :=
    (Category.assoc _ _ _).trans ((congrArg (g ≫ ·) (fibre_ι_comp _ _)).trans (comp_const _ _))
  have hi : (i ≫ (fibre q₂ _).ι) ≫ q₂ =
      SSet.const (nerveEquiv.symm (PlainOperator.moduleObject 0)) :=
    (Category.assoc _ _ _).trans ((congrArg (i ≫ ·) (fibre_ι_comp _ _)).trans (comp_const _ _))
  obtain ⟨κ, κ₀, κ₁, hκ', hβ⟩ :=
    exists_couniversal_pairs hΦ hq₁ hq₂ hc hκ Y₁.toColourEmbedding Y₂.toColourEmbedding rfl hg hi
      c₀ c₁ hu
  have h := equivalent_adjoint_of_couniversal Y₁.isOver Y₂.isOver (relabelledMap_snd hΦ)
    (equivalent_orbit_relabelledMap hq₁ hq₂ hr hcol₂ hcc₂ hid₂ hΦ hc hΦc Y₁ Y₂ hy)
    (ρ := pairsMap _ hg ≫ Y₁.restrict) (by rw [Category.assoc, Y₁.restrict_comp, pairsMap_snd])
    κ₀ κ₁ hκ' hβ
  have e₁ := comp_map_eq_lift hg Y₁.toColourEmbedding
  have e₂ := comp_map_eq_lift hi Y₂.toColourEmbedding
  have h' := SectionFamily.areNaturallyEquivalentOver_lift (π := LabelledOperator.proj)
    (valueMap_comp_snd hg Y₁.toColourEmbedding) (valueMap_comp_snd hi Y₂.toColourEmbedding) hr'
    (by rwa [Category.assoc, Category.assoc] at h)
  rw [← e₁, ← e₂] at h'
  have hι {X Y : SSet.{w}} {π : X ⟶ nerve PlainOperator.{w}} {π' : Y ⟶ nerve _} (f : X ⟶ Y)
      (h : f ≫ π' = π) (s) : fibreMap f h s ≫ (fibre π' s).ι = (fibre π s).ι ≫ f :=
    Subcomplex.lift_ι _ _
  exact areNaturallyEquivalent_of_fibre ((congrArg₂ (AreNaturallyEquivalentOver _)
    ((Category.assoc _ _ _).trans ((congrArg (g ≫ ·) (hι _ _ _)).trans (Category.assoc _ _ _).symm))
    ((Category.assoc _ _ _).trans ((congrArg (i ≫ ·) (hι _ _ _)).trans
      (Category.assoc _ _ _).symm))).mpr h')

/-- **A right adjoint of a map of families**, followed by the embedding in the sections of colours,
is the embedding of the second family. -/
theorem equivalent_sections_of_adjunction (hκ : KeepsCouniversalArrows hΦ)
    {y₁ : (modulesOver q₁ 0) _⦋0⦌} {y₂ : (modulesOver q₂ 0) _⦋0⦌} (Y₁ : OrbitEmbedding q₁ r col₁ y₁)
    (Y₂ : OrbitEmbedding q₂ r col₂ y₂)
    (hy : AreNaturallyEquivalent ((SSet.const y₁ : Δ[0] ⟶ _) ≫ InfinityCat.fibreMap Φ hΦ _)
      (SSet.const y₂))
    {h₁ : Quasicategory (modulesOver q₁ 0)} {h₂ : Quasicategory (modulesOver q₂ 0)}
    {G : (⟨_, h₂⟩ : SSet.QCat.{w}) ⟶ ⟨_, h₁⟩}
    (adj : InfinityCat.Adjunction (ObjectProperty.homMk (InfinityCat.fibreMap Φ hΦ _)) G) :
    AreNaturallyEquivalent (G.hom ≫ InfinityCat.fibreMap Y₁.map Y₁.map_proj _)
      (InfinityCat.fibreMap Y₂.map Y₂.map_proj _) :=
  equivalent_sections_of_couniversal hq₁ hq₂ hr hcol₂ hcc₂ hid₂ hΦ hc hΦc hκ Y₁ Y₂ hy
    (g := G.hom) (i := 𝟙 _) (c := adj.counit) adj.ι₀_counit adj.ι₁_counit fun y M =>
      (iff_of_eq (congrArg Function.Bijective (funext fun f =>
        CategoryTheory.Adjunction.homEquiv_counit adj.homotopyCategoryAdjunction M
          (HomotopyCategory.mk y) f))).1
            (adj.homotopyCategoryAdjunction.homEquiv M (HomotopyCategory.mk y)).symm.bijective

end SatakeTheory.CoarseFunctor
