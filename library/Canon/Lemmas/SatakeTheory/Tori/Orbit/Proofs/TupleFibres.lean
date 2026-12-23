import Canon.Bridge.Proofs.InfinityCat.IndCompletion.Invariance
import Canon.Bridge.Proofs.InfinityCat.SectionsFullyFaithfulFibrewise
import Canon.Lemmas.FurtherTheory.QCModule.ActionValues
import Canon.Lemmas.InfinityCat.CoreflectionRestrictionAdjoint
import Canon.Lemmas.InfinityCat.EquivalenceFullyFaithful
import Canon.Lemmas.InfinityCat.MappingSpaces.Product
import Canon.Lemmas.InfinityCat.SectionsRestrictionMaps
import Canon.Lemmas.SatakeTheory.Tori.Orbit.AdjointEdges
import Canon.Lemmas.SatakeTheory.Tori.Orbit.SplitSections

/-!
# The embedding in the sections of colours over all operators

An object of a family over an operator is its module and the colours beside it, and the same holds
for the sections of colours.  So the map to the sections is fully faithful over all operators, and
its image is determined, as soon as this holds over the module alone.

See more: Lurie, *Higher algebra*, Section 4.8.4.

## Main results

* `SatakeTheory.ColourEmbedding.isFullyFaithful_fibreMap_map`
* `SatakeTheory.ColourEmbedding.map_mem_fibrewiseImage_of_module`
* `SatakeTheory.ColourEmbedding.map_mem_fibrewiseImage`
-/

universe u w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat LanglandsStatement LanglandsTheory

noncomputable section

namespace SatakeTheory

/-- A product of fully faithful functors is fully faithful. -/
theorem isFullyFaithful_tensorHom {A B A' B' : SSet.{u}} [Quasicategory A] [Quasicategory B]
    [Quasicategory A'] [Quasicategory B'] {f : A ⟶ A'} {g : B ⟶ B'}
    (hf : InfinityCat.IsFullyFaithful f) (hg : InfinityCat.IsFullyFaithful g) :
    InfinityCat.IsFullyFaithful (f ⊗ₘ g) :=
  have (i : WalkingPair) : Quasicategory (WalkingPair.casesOn i A B : SSet.{u}) := by
    cases i <;> assumption
  have (i : WalkingPair) : Quasicategory (WalkingPair.casesOn i A' B' : SSet.{u}) := by
    cases i <;> assumption
  isFullyFaithful_of_fan (c := BinaryFan.mk (fst A B) (snd A B))
    (c' := BinaryFan.mk (fst A' B') (snd A' B')) (tensorProductIsBinaryProduct A B)
    (tensorProductIsBinaryProduct A' B') (f := fun i => WalkingPair.casesOn i f g)
    (by rintro (_ | _); exacts [tensorHom_fst _ _, tensorHom_snd _ _])
    (by rintro (_ | _); exacts [hf, hg])

/-- The fibres over equal vertices. -/
theorem exists_fibre_iso_of_eq {X S : SSet.{u}} (p : X ⟶ S) {v v' : S _⦋0⦌} (h : v = v') :
    ∃ e : (fibre p v : SSet.{u}) ≅ fibre p v', e.hom ≫ (fibre p v').ι = (fibre p v).ι := by
  subst h
  exact ⟨Iso.refl _, Category.id_comp _⟩

variable {E R : SSet.{w}} {q : E ⟶ nerve PlainOperator.{w}} {r : R ⟶ nerve FactorisationOperad.{w}}
  {col : E ⟶ R} (Y : ColourEmbedding q r col)
  (hq : IsCoCartesianFibration q) (hr : IsCoCartesianFibration r)
  (hcol : col ≫ r = q ≫ nerveMap PlainOperator.colours)
  (hcc : ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge r (col.app _ e))
  (hid : ∀ {X : PlainOperator.{w}} {n : ℕ} (f : X ⟶ PlainOperator.moduleObject n),
    (∀ a, HeckeActionOperad.Hom.act f a = none) →
    Function.Bijective (HeckeActionOperad.Hom.label f) →
    ∃ F : (fibre q (nerveEquiv.symm X) : SSet.{w}) ⟶
        fibre q (nerveEquiv.symm (PlainOperator.moduleObject n)),
      IsAssociatedFunctor q (nerve.edgeMk f) F ∧ IsEquivalence (lift (colourMap hcol _) F))
  (hR : ∀ X : LabelledOperator.{w},
    ∃ (T : (fibre r (nerveEquiv.symm (LabelledOperator.colours.obj X)) : SSet.{w}) ⟶
          fibre r (nerveEquiv.symm X.operator.points))
      (T' : (fibre r (nerveEquiv.symm (LabelledOperator.colours.obj X)) : SSet.{w}) ⟶
          fibre r (nerveEquiv.symm (LabelledOperator.colours.obj X.moduleAlone))),
      IsAssociatedFunctor r (nerve.edgeMk (forgetFirst X.operator.points X.card)) T ∧
        IsAssociatedFunctor r (nerve.edgeMk (LabelledOperator.colours.map X.toModuleAlone)) T' ∧
          IsEquivalence (lift T T'))

namespace ColourEmbedding

include hq hr hcol hcc hid hR

/-- **The section of an object** over an operator is that of its module and its constant colours. -/
theorem exists_splitting (X : PlainOperator.{w})
    {Φ₀ : colourSectionsOver r X ⟶ colourSectionsOver r (PlainOperator.moduleObject X.size)}
    {Φ₁ : colourSectionsOver r X ⟶ (ihom (nerve (NewLabels.{w} X.size))).obj
      (fibre r (nerveEquiv.symm X.points) : SSet.{w})}
    (hΦ₀ : IsTransportOf r
      (Functor.whiskerRight (NewLabels.toModuleAlone X) LabelledOperator.colours)
      (fst _ _) (colourSectionValues r X) (nerve (NewLabels.{w} X.size) ◁ Φ₀ ≫
        colourSectionValues r (PlainOperator.moduleObject X.size)))
    (hΦ₁ : IsTransportOf r (NewLabels.toColours X) (fst _ _) (colourSectionValues r X)
      (_ ◁ Φ₁ ≫ (ihom.ev _).app _ ≫ (fibre r _).ι)) :
    ∃ g : (fibre q (nerveEquiv.symm X) : SSet.{w}) ⟶
        (fibre q (nerveEquiv.symm (PlainOperator.moduleObject X.size)) : SSet.{w}) ⊗
          (fibre r (nerveEquiv.symm X.points) : SSet.{w}), IsEquivalence g ∧
      IsAssociatedFunctor q (nerve.edgeMk X.toModule) (g ≫ fst _ _) ∧
      AreNaturallyEquivalent (fibreMap Y.map Y.map_proj (nerveEquiv.symm X) ≫ lift Φ₀ Φ₁)
        (g ≫ (fibreMap Y.map Y.map_proj (nerveEquiv.symm (PlainOperator.moduleObject X.size)) ⊗ₘ
          constFunctor _ _)) := by
  have := hr.1
  have := quasicategory_fibre r (nerveEquiv.symm X.points)
  have := quasicategory_colourSectionsOver hr (PlainOperator.moduleObject X.size)
  have := quasicategory_tensorObj (colourSectionsOver r (PlainOperator.moduleObject X.size))
    ((ihom (nerve (NewLabels.{w} X.size))).obj (fibre r (nerveEquiv.symm X.points) : SSet.{w}))
  obtain ⟨F, ⟨H, hH, hH₀, hH₁⟩, hcF⟩ := hid X.toModule (fun _ => rfl) Function.bijective_id
  obtain ⟨e, he⟩ := exists_fibre_iso_of_eq r (v := (nerveMap PlainOperator.colours).app (op ⦋0⦌)
    (nerveEquiv.symm X)) (v' := nerveEquiv.symm X.points) (ComposableArrows.ext₀ rfl)
  have hg := hcF.iso_comp_iso (Iso.refl _) ((e ⊗ᵢ Iso.refl _) ≪≫ β_ _ _)
  have hg' : lift (colourMap hcol _) F ≫ ((e ⊗ᵢ Iso.refl _) ≪≫ β_ _ _).hom =
      lift F (colourMap hcol _ ≫ e.hom) := by
    simp
  rw [Iso.refl_hom, Category.id_comp, hg'] at hg
  let X₀ := PlainOperator.moduleObject X.size
  let g : (fibre q (nerveEquiv.symm X) : SSet.{w}) ⟶ colourSectionsOver r X :=
    fibreMap Y.map Y.map_proj _
  let g₀ : (fibre q (nerveEquiv.symm X₀) : SSet.{w}) ⟶ colourSectionsOver r X₀ :=
    fibreMap Y.map Y.map_proj _
  have hi₀ : (F ≫ (fibre q (nerveEquiv.symm X₀)).ι) ≫ q = SSet.const (nerveEquiv.symm X₀) :=
    (Category.assoc _ _ _).trans ((congrArg (F ≫ ·) (fibre_ι_comp _ _)).trans (comp_const _ _))
  have e₁ : AreNaturallyEquivalent (g ≫ Φ₀) (F ≫ g₀) :=
    Y.areNaturallyEquivalent_comp_module (fibre_ι_comp _ _) (Straightening.fibreMap_ι _ _ _) hr
      (Y.isCoCartesianEdge_adjoint_toModuleAlone hq hr hcol hcc hid hR) hΦ₀ hi₀
      ((Category.assoc _ _ _).trans ((congrArg (F ≫ ·) (Straightening.fibreMap_ι _ _ _)).trans
        (Category.assoc _ _ _).symm)) hH hH₀ hH₁
  have e₂ : AreNaturallyEquivalent (g ≫ Φ₁) ((colourMap hcol _ ≫ e.hom) ≫ constFunctor _ _) :=
    Y.areNaturallyEquivalent_comp_colours (fibre_ι_comp _ _) (Straightening.fibreMap_ι _ _ _) hr
      hcol hcc hΦ₁ ((Category.assoc _ _ _).trans ((congrArg (colourMap hcol _ ≫ ·) he).trans
        (colourMap_ι _ _)))
  have h := (e₁.lift_left (g ≫ Φ₁)).trans (e₂.lift _)
  rw [← comp_lift, ← lift_map] at h
  exact ⟨_, hg, by rw [lift_fst]; exact ⟨H, hH, hH₀, hH₁⟩, h⟩

/-- **The embedding is fully faithful** if it is over the module alone. -/
theorem isFullyFaithful_fibreMap_map
    (h : ∀ n, InfinityCat.IsFullyFaithful (fibreMap Y.map Y.map_proj
      (nerveEquiv.symm (PlainOperator.moduleObject n)))) (s) :
    InfinityCat.IsFullyFaithful (fibreMap Y.map Y.map_proj s) := by
  obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective s
  have := hr.1
  have := hq.1
  have := quasicategory_fibre r (nerveEquiv.symm X.points)
  have := quasicategory_colourSectionsOver hr
  have := fun X : PlainOperator.{w} => quasicategory_fibre q (nerveEquiv.symm X)
  have := quasicategory_tensorObj (colourSectionsOver r (PlainOperator.moduleObject X.size))
    ((ihom (nerve (NewLabels.{w} X.size))).obj (fibre r (nerveEquiv.symm X.points) : SSet.{w}))
  have := quasicategory_tensorObj
    (fibre q (nerveEquiv.symm (PlainOperator.moduleObject X.size)) : SSet.{w})
    (fibre r (nerveEquiv.symm X.points) : SSet.{w})
  obtain ⟨Φ₀, Φ₁, hΦ₀, hΦ₁, hΦ⟩ := exists_sections_splitting hr hR X
  obtain ⟨g, hg, -, hgY⟩ := Y.exists_splitting hq hr hcol hcc hid hR X hΦ₀ hΦ₁
  have hc := isFullyFaithful_tensorHom (h X.size) (isFullyFaithful_constFunctor_nerve
    (V := (fibre r (nerveEquiv.symm X.points) : SSet.{w})) (NewLabels.isTerminal (n := X.size)))
  have hgc := isFullyFaithful_comp_of_quasicategory hg.isFullyFaithful_mapSpace hc
  exact isFullyFaithful_of_comp_right hΦ.isFullyFaithful_mapSpace
    (hgc.of_areNaturallyEquivalent hgY.symm)

omit hq hr hcol hcc hid hR

section Image

variable {A B : SSet.{w}} {qA : A ⟶ nerve PlainOperator.{w}} {qB : B ⟶ nerve PlainOperator.{w}}
  {colA : A ⟶ R} {colB : B ⟶ R} (YA : ColourEmbedding qA r colA) (YB : ColourEmbedding qB r colB)
  {X : PlainOperator.{w}}
  {Φ₀ : colourSectionsOver r X ⟶ colourSectionsOver r (PlainOperator.moduleObject X.size)}
  {Φ₁ : colourSectionsOver r X ⟶ (ihom (nerve (NewLabels.{w} X.size))).obj
    (fibre r (nerveEquiv.symm X.points) : SSet.{w})} (hΦ : IsEquivalence (lift Φ₀ Φ₁))
  {gA : (fibre qA (nerveEquiv.symm X) : SSet.{w}) ⟶
    (fibre qA (nerveEquiv.symm (PlainOperator.moduleObject X.size)) : SSet.{w}) ⊗
      (fibre r (nerveEquiv.symm X.points) : SSet.{w})}
  {gB : (fibre qB (nerveEquiv.symm X) : SSet.{w}) ⟶
    (fibre qB (nerveEquiv.symm (PlainOperator.moduleObject X.size)) : SSet.{w}) ⊗
      (fibre r (nerveEquiv.symm X.points) : SSet.{w})}
  (hgA : IsEquivalence gA)
  (hA : AreNaturallyEquivalent (fibreMap YA.map YA.map_proj (nerveEquiv.symm X) ≫ lift Φ₀ Φ₁)
    (gA ≫ (fibreMap YA.map YA.map_proj (nerveEquiv.symm (PlainOperator.moduleObject X.size)) ⊗ₘ
      constFunctor _ _)))
  (hgB : IsEquivalence gB)
  (hB : AreNaturallyEquivalent (fibreMap YB.map YB.map_proj (nerveEquiv.symm X) ≫ lift Φ₀ Φ₁)
    (gB ≫ (fibreMap YB.map YB.map_proj (nerveEquiv.symm (PlainOperator.moduleObject X.size)) ⊗ₘ
      constFunctor _ _)))

open FurtherTheory.ModuleObjects in
include hΦ hgA hA hgB hB in
/-- An object is in the image when its module is. -/
theorem exists_vertexIso_of_module (x : (fibre qA (nerveEquiv.symm X) : SSet.{w}) _⦋0⦌)
    (b : (fibre qB (nerveEquiv.symm (PlainOperator.moduleObject X.size)) : SSet.{w}) _⦋0⦌)
    (hb : (colourSectionsOver r (PlainOperator.moduleObject X.size)).VertexIso
      ((fibreMap YB.map YB.map_proj _).app _ b)
      ((fibreMap YA.map YA.map_proj _).app _ (gA.app _ x).1)) :
    ∃ y, (colourSectionsOver r X).VertexIso ((fibreMap YB.map YB.map_proj _).app _ y)
      ((fibreMap YA.map YA.map_proj _).app _ x) := by
  obtain ⟨_, _, G, -, hG⟩ := id hgB
  obtain ⟨_, _, -⟩ := id hΦ
  obtain ⟨_, -⟩ := id hgA
  let c := (gA.app _ x).2
  let y := G.app _ (b, c)
  obtain ⟨e₁⟩ := vertexIso_app hB y
  obtain ⟨e₂⟩ := nonempty_hoIso_map (fibreMap YB.map YB.map_proj
    (nerveEquiv.symm (PlainOperator.moduleObject X.size)) ⊗ₘ constFunctor _ _)
      (vertexIso_app hG (b, c))
  obtain ⟨e₃⟩ := vertexIso_app_pair (β_ _ _).hom
    ((constFunctor (nerve (NewLabels.{w} X.size)) _).app _ c) hb
  obtain ⟨e₄⟩ := vertexIso_app hA x
  exact ⟨y, vertexIso_of_isEquivalence hΦ ⟨e₁ ≪≫ e₂ ≪≫ e₃ ≪≫ e₄.symm⟩⟩

variable (hqA : IsCoCartesianFibration qA) (hqB : IsCoCartesianFibration qB)
  (hcolA : colA ≫ r = qA ≫ nerveMap PlainOperator.colours)
  (hcolB : colB ≫ r = qB ≫ nerveMap PlainOperator.colours)
  (hccA : ∀ e, IsCoCartesianEdge qA e → IsCoCartesianEdge r (colA.app _ e))
  (hccB : ∀ e, IsCoCartesianEdge qB e → IsCoCartesianEdge r (colB.app _ e))
  (hidA : ∀ {X : PlainOperator.{w}} {n : ℕ} (f : X ⟶ PlainOperator.moduleObject n),
    (∀ a, HeckeActionOperad.Hom.act f a = none) →
    Function.Bijective (HeckeActionOperad.Hom.label f) →
    ∃ F : (fibre qA (nerveEquiv.symm X) : SSet.{w}) ⟶
        fibre qA (nerveEquiv.symm (PlainOperator.moduleObject n)),
      IsAssociatedFunctor qA (nerve.edgeMk f) F ∧ IsEquivalence (lift (colourMap hcolA _) F))
  (hidB : ∀ {X : PlainOperator.{w}} {n : ℕ} (f : X ⟶ PlainOperator.moduleObject n),
    (∀ a, HeckeActionOperad.Hom.act f a = none) →
    Function.Bijective (HeckeActionOperad.Hom.label f) →
    ∃ F : (fibre qB (nerveEquiv.symm X) : SSet.{w}) ⟶
        fibre qB (nerveEquiv.symm (PlainOperator.moduleObject n)),
      IsAssociatedFunctor qB (nerve.edgeMk f) F ∧ IsEquivalence (lift (colourMap hcolB _) F))

include hr hR hqA hqB hcolA hcolB hccA hccB hidA hidB

/-- **An object is in the image when its module is**, that is its transport along the map that
forgets the colours beside the module. -/
theorem map_mem_fibrewiseImage_of_module {e : A _⦋1⦌} (he : IsCoCartesianEdge qA e)
    (hX : qA.app _ e = ComposableArrows.mk₁ X.toModule)
    (h : YA.map.app _ (A.δ 0 e) ∈ fibrewiseImage (SectionFamily.proj _ _) YB.map) :
    YA.map.app _ (A.δ 1 e) ∈ fibrewiseImage (SectionFamily.proj _ _) YB.map := by
  obtain ⟨Φ₀, Φ₁, hΦ₀, hΦ₁, hΦ⟩ := exists_sections_splitting hr hR X
  obtain ⟨gA, hgA, hF, hA⟩ := YA.exists_splitting hqA hr hcolA hccA hidA hR X hΦ₀ hΦ₁
  obtain ⟨gB, hgB, -, hB⟩ := YB.exists_splitting hqB hr hcolB hccB hidB hR X hΦ₀ hΦ₁
  let f := nerve.edgeMk X.toModule
  let x : (fibre qA (nerveEquiv.symm X) : SSet.{w}) _⦋0⦌ := ⟨A.δ 1 e,
    (vertex_mem_fibre_iff _ _ _).2 ((δ_naturality_apply qA 1 e).trans
      ((congrArg _ hX).trans f.src_eq))⟩
  let x₀ : (fibre qA (nerveEquiv.symm (PlainOperator.moduleObject X.size)) : SSet.{w}) _⦋0⦌ :=
    ⟨A.δ 0 e, (vertex_mem_fibre_iff _ _ _).2 ((δ_naturality_apply qA 0 e).trans
      ((congrArg _ hX).trans f.tgt_eq))⟩
  obtain ⟨s, y', b, hy, ⟨i⟩⟩ := h
  obtain rfl : s = nerveEquiv.symm (PlainOperator.moduleObject X.size) :=
    ((vertex_mem_fibre_iff _ _ _).1 y'.2).symm.trans
      ((congrArg ((SectionFamily.proj _ _).app _) hy).trans ((vertex_mem_fibre_iff _ _ _).1 x₀.2))
  obtain rfl : y' = (fibreMap YA.map YA.map_proj _).app _ x₀ := Subtype.ext hy
  obtain ⟨j⟩ := nonempty_hoIso_map (fibreMap YA.map YA.map_proj _)
    (vertexIso_app_of_isCoCartesianEdge hqA hF (x := x) (y := x₀) he rfl rfl hX)
  obtain ⟨y, hxy⟩ := exists_vertexIso_of_module YA YB hΦ hgA hA hgB hB x b ⟨i ≪≫ j.symm⟩
  exact ⟨_, _, y, rfl, hxy⟩

/-- **The image over all operators** is determined by that over the module alone. -/
theorem map_mem_fibrewiseImage
    (h : ∀ n (x : A _⦋0⦌), qA.app _ x = nerveEquiv.symm (PlainOperator.moduleObject n) →
      YA.map.app _ x ∈ fibrewiseImage (SectionFamily.proj _ _) YB.map) (x) :
    YA.map.app _ x ∈ fibrewiseImage (SectionFamily.proj _ _) YB.map := by
  obtain ⟨X, hX⟩ := nerveEquiv.symm.surjective (qA.app _ x)
  let f := nerve.edgeMk X.toModule
  obtain ⟨e, rfl, hef, he⟩ := hqA.2 x f.edge (f.src_eq.trans hX)
  exact map_mem_fibrewiseImage_of_module hr hR YA YB hqA hqB hcolA hcolB hccA hccB hidA hidB he hef
    (h X.size _ ((δ_naturality_apply qA 0 e).trans ((congrArg _ hef).trans f.tgt_eq)))

end Image

end ColourEmbedding

end SatakeTheory
