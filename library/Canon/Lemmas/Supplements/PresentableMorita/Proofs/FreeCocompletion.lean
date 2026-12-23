import Canon.Bridge.Proofs.InfinityCat.Presheaves.CommaCones
import Canon.Lemmas.InfinityCat.AtomicObject
import Canon.Lemmas.InfinityCat.FamilyColimitCocomplete.Proofs.CompactPresentation
import Canon.Lemmas.InfinityCat.Proofs.AtomicPresheaves
import Canon.Lemmas.InfinityCat.Proofs.CocontinuousEquivalence
import Canon.Lemmas.Supplements.PresentableMorita.FreeCocompletion

/-!
# Free cocompletions and their atomic objects

Free cocompletions are unique, and presheaves on an infinity-category form one.  So the objects of a
small infinity-category are atomic in its free cocompletion, and an atomic object is a retract of
one of them.

## Main results

* `Supplements.IsFreeCocompletion.exists_isEquivalence`: free cocompletions are unique.
* `Supplements.IsFreeCocompletion.isAtomic`: the objects of the category are atomic.
* `Supplements.IsFreeCocompletion.exists_retract`: atomic objects are retracts of them.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open CobordismGeneral.Localisation

noncomputable section

namespace Supplements

namespace IsFreeCocompletion

variable {C X E : SSet.{u}} [Quasicategory E] {j : C ⟶ X}

/-- Restriction to the category is an equivalence on functors that preserve small colimits. -/
theorem isEquivalence (hj : IsFreeCocompletion.{w} j) (hE : HasSmallColimits.{w} E) :
    IsEquivalence (restrictionOn j (cocontinuousMaps.{w} X E)) :=
  hj E hE

/-- Every functor extends. -/
theorem exists_extension (hj : IsFreeCocompletion.{w} j) (hE : HasSmallColimits.{w} E)
    (f : C ⟶ E) : ∃ F : X ⟶ E, PreservesSmallColimits.{w} F ∧ NatEquiv (j ≫ F) f := by
  have hf : diagramVertex f ∈ extendableMaps j (cocontinuousMaps.{w} X E) :=
    (hj.isEquivalence hE).isFullEmbedding.2.symm.subset (Set.mem_univ _)
  obtain ⟨x, hx, hxf⟩ := mem_extendableMaps_iff.1 hf
  rw [SSet.homOfVertex_diagramVertex_eq] at hxf
  exact ⟨homOfVertex x, hx, hxf⟩

/-- Functors that preserve small colimits agree if their restrictions do. -/
theorem natEquiv_of_comp (hj : IsFreeCocompletion.{w} j) (hE : HasSmallColimits.{w} E)
    {F G : X ⟶ E} (hF : PreservesSmallColimits.{w} F) (hG : PreservesSmallColimits.{w} G)
    (h : NatEquiv (j ≫ F) (j ≫ G)) : NatEquiv F G := by
  have hv (H : X ⟶ E) (hH : PreservesSmallColimits.{w} H) : diagramVertex H ∈
      (InfinityCat.fullSubcomplex ((ihom X).obj E) (cocontinuousMaps.{w} X E)).obj (op ⦋0⦌) :=
    (vertex_mem_fullSubcomplex_iff _).2 (show PreservesSmallColimits.{w} (homOfVertex _) by
      rwa [SSet.homOfVertex_diagramVertex_eq])
  refine (natEquiv_iff_vertexIso F G).2 (nonempty_hoIso_map
    (InfinityCat.fullSubcomplex ((ihom X).obj E) (cocontinuousMaps.{w} X E)).ι
    ((hj.isEquivalence hE).isFullEmbedding.1.vertexIso_of_app (a := ⟨_, hv F hF⟩)
      (b := ⟨_, hv G hG⟩) ?_))
  change ((ihom C).obj E).VertexIso (((MonoidalClosed.pre j).app E).app _ _)
    (((MonoidalClosed.pre j).app E).app _ _)
  rw [pre_app_diagramVertex, pre_app_diagramVertex]
  exact h

/-- Free cocompletions are unique. -/
theorem exists_isEquivalence [Quasicategory X] (hj : IsFreeCocompletion.{w} j) {y : C ⟶ E}
    (hy : IsFreeCocompletion.{w} y) (hX : HasSmallColimits.{w} X) (hE : HasSmallColimits.{w} E) :
    ∃ F : X ⟶ E, InfinityCat.IsEquivalence F ∧ NatEquiv (j ≫ F) y := by
  obtain ⟨F, hF, eF⟩ := hj.exists_extension hE y
  obtain ⟨G, hG, eG⟩ := hy.exists_extension hX j
  refine ⟨F, ⟨inferInstance, inferInstance, G, ?_, ?_⟩, eF⟩
  · refine areNaturallyEquivalent_of_natEquiv (hj.natEquiv_of_comp hX
      (PresentableObj.preservesSmallColimits_id X)
      (PresentableObj.preservesSmallColimits_comp hF hG) ?_)
    rw [Category.comp_id, ← Category.assoc]
    exact natEquiv_symm (natEquiv_trans (natEquiv_comp_right eF G) eG)
  · refine areNaturallyEquivalent_of_natEquiv (hy.natEquiv_of_comp hE
      (PresentableObj.preservesSmallColimits_comp hG hF)
      (PresentableObj.preservesSmallColimits_id E) ?_)
    rw [Category.comp_id, ← Category.assoc]
    exact natEquiv_trans (natEquiv_comp_right eG F) eF

end IsFreeCocompletion

/-- Presheaves are a free cocompletion. -/
theorem isFreeCocompletion_of_isYonedaEmbedding {C : SSet.{w + 1}} [Quasicategory C]
    [∀ n, Small.{w} (C.obj n)] [Quasicategory (presheaves.{w} C)] {y : C ⟶ presheaves.{w} C}
    (hy : InfinityFoundations.IsYonedaEmbedding y) : IsFreeCocompletion.{w} y := fun _ _ hE =>
  isEquivalence_restrictionOn_of_isYonedaEmbedding hy fun _ hK =>
    hasColimitsOfShape_of_isCocomplete hE hK

/-- Equivalences reflect atomic objects. -/
theorem isAtomic_of_iso_app {A B : SSet.{u}} [Quasicategory A] [Quasicategory B] {F : A ⟶ B}
    (hF : InfinityCat.IsEquivalence F) {a : A _⦋0⦌} {b : B _⦋0⦌}
    (i : hoObj (F.app _ a) ≅ hoObj b) (hb : IsAtomic.{w} b) : IsAtomic.{w} a := by
  have hho : (mapHomotopyCategory ((truncation 2).map F)).IsEquivalence :=
    isEquivalence_hoFunctor_map hF
  refine hb.of_bijective (G := F) ((preservesSmallColimits_iff F).2 fun K _ =>
    preservesColimitsOfShape_of_isEquivalence hF K) i.inv fun x => ?_
  exact i.homFromEquiv.bijective.comp
    ⟨(mapHomotopyCategory ((truncation 2).map F)).map_injective,
      (mapHomotopyCategory ((truncation 2).map F)).map_surjective⟩

section Atomic

variable {C : SSet.{w + 1}} [Quasicategory C] [∀ n, Small.{w} (C.obj n)]

/-- Representable presheaves are atomic. -/
theorem isAtomic_of_isYonedaEmbedding [Quasicategory (presheaves.{w} C)]
    {y : C ⟶ presheaves.{w} C} (hy : InfinityFoundations.IsYonedaEmbedding y) (c : C _⦋0⦌) :
    IsAtomic.{w} (y.app _ c) := by
  intro K hK h x hh f
  obtain ⟨k, g, hg⟩ := hy.exists_leg_factor c hK hh (HomotopyCategory.homMk f.toTruncated)
  obtain ⟨g, rfl⟩ := TwoCells.exists_homMk_eq g
  exact ⟨k, g, cylinderLeg h hh.1 k, rfl, (TwoCells.nonempty_compStruct_iff _ _ _).2 hg⟩

/-- An atomic presheaf is a retract of a representable one. -/
theorem exists_retract_of_isYonedaEmbedding [Quasicategory (presheaves.{w} C)]
    {y : C ⟶ presheaves.{w} C} (hy : InfinityFoundations.IsYonedaEmbedding y)
    {x : (presheaves.{w} C) _⦋0⦌} (hx : IsAtomic.{w} x) :
    ∃ c : C _⦋0⦌, Nonempty (Retract (hoObj x) (hoObj (y.app _ c))) := by
  obtain ⟨k, g, l, -, ⟨s⟩⟩ := hx _
    (small_baseChange_slice y (hasSmallSimplices_presheaves C) x) _ x
    ((isExtendedAt_proj_iff y x).1
      (InfinityFoundations.isExtendedAt_proj_of_isYonedaEmbedding hy x))
    (Edge.id x)
  have r : Retract (hoObj x) (hoObj ((ι₀ ≫ KanExtensions.commaCone y x).app _ k)) :=
    ⟨HomotopyCategory.homMk g.toTruncated, HomotopyCategory.homMk l.toTruncated,
      (HomotopyCategory.homMk_comp_homMk s.toTruncated).trans (HomotopyCategory.homMk_id _)⟩
  rw [KanExtensions.ι₀_commaCone] at r
  exact ⟨_, ⟨r⟩⟩

variable {X : SSet.{w + 1}} [Quasicategory X] {j : C ⟶ X}

/-- The objects of a small category are atomic in its free cocompletion. -/
theorem IsFreeCocompletion.isAtomic (hj : IsFreeCocompletion.{w} j) (hX : HasSmallColimits.{w} X)
    (c : C _⦋0⦌) : IsAtomic.{w} (j.app _ c) := by
  have : Quasicategory kanComplexNerve.{w} := quasicategory_kanComplexNerve
  have : Quasicategory (presheaves.{w} C) := inferInstance
  obtain ⟨y, hy⟩ := InfinityFoundations.exists_isYonedaEmbedding C
  obtain ⟨F, hF, eF⟩ := hj.exists_isEquivalence (isFreeCocompletion_of_isYonedaEmbedding hy) hX
    (isPresentable_presheaves_small C ‹_›).1
  obtain ⟨i⟩ := vertexIso_app_of_areNaturallyEquivalent (areNaturallyEquivalent_of_natEquiv eF) c
  exact isAtomic_of_iso_app hF i (isAtomic_of_isYonedaEmbedding hy c)

/-- An atomic object of a free cocompletion is a retract of an object of the category. -/
theorem IsFreeCocompletion.exists_retract (hj : IsFreeCocompletion.{w} j)
    (hX : HasSmallColimits.{w} X) {x : X _⦋0⦌} (hx : IsAtomic.{w} x) :
    ∃ c : C _⦋0⦌, Nonempty (Retract (hoObj x) (hoObj (j.app _ c))) := by
  have : Quasicategory kanComplexNerve.{w} := quasicategory_kanComplexNerve
  have : Quasicategory (presheaves.{w} C) := inferInstance
  obtain ⟨y, hy⟩ := InfinityFoundations.exists_isYonedaEmbedding C
  obtain ⟨F, hF, eF⟩ := (isFreeCocompletion_of_isYonedaEmbedding hy).exists_isEquivalence hj
    (isPresentable_presheaves_small C ‹_›).1 hX
  obtain ⟨-, -, G, -, hG⟩ := id hF
  obtain ⟨e⟩ := vertexIso_app_of_areNaturallyEquivalent hG x
  obtain ⟨c, ⟨r⟩⟩ := exists_retract_of_isYonedaEmbedding hy (isAtomic_of_iso_app hF e hx)
  obtain ⟨i⟩ := vertexIso_app_of_areNaturallyEquivalent (areNaturallyEquivalent_of_natEquiv eF) c
  exact ⟨c, ⟨((Retract.ofIso e.symm).trans
    (r.map (mapHomotopyCategory ((truncation 2).map F)))).trans (Retract.ofIso i)⟩⟩

end Atomic

end Supplements
