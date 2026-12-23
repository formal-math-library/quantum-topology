import Canon.Lemmas.MainEquivalence.DegreeParts.SpreadMap
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.TupleDiagonals

/-!
# Maps of targets on neighbourhoods of finite subsets

A map `f : W ⟶ W'` of prestacks gives a map `W_Ran ⟶ W'_Ran` over the finite subsets of points of
`X`, and such maps for all families of finite subsets.  They commute with restriction to smaller
subsets.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main definitions and results

* `MainEquivalence.ranSpreadMap X f`: the map over the Ran space.
* `MainEquivalence.spreadsMap X f`: the natural transformation of the prestacks over families.
* `MainEquivalence.spreadOverMap_tuplesSpreadIso`: tuples of points.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial InfinityCat DerivedGeometry
  LanglandsStatement LanglandsSpectral FurtherNotions SatakeTheory.CoarseFunctor

noncomputable section

/-- Composition after a map to a mapping object is composition after its adjunct. -/
theorem InfinityCat.mappingFibration.adjunctMap_comp_postcomp {S : SSet.{u}} {N V V' T : Over S}
    (f : T ⟶ mappingFibration N V) (g : V ⟶ V') :
    adjunctMap (f ≫ postcomp N g) = adjunctMap f ≫ g.left := by
  have h : f ≫ postcomp N g = ofAdjunct (adjunct f ≫ g) := by
    conv_lhs => rw [← ofAdjunct_adjunct f]
    exact Over.OverMorphism.ext (NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun t ↦
      congrArg (MappingSimplex.mk _) (Category.assoc _ _ _)))
  exact (congrArg adjunctMap h).trans (congrArg CommaMorphism.left (adjunct_ofAdjunct _))

namespace MainEquivalence

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) {W W' W'' : Prestack k}
  (f : W ⟶ W')

/-- The map `W_Ran ⟶ W'_Ran` of a map `f : W ⟶ W'`: composition with `f`. -/
def ranSpreadMap : ranSpread X W ⟶ ranSpread X W' :=
  ObjectProperty.homMk ((Over.map (Prestack.ranSpace X).proj).map
    (mappingFibration.postcomp (ranIncidence X)
      ((Over.pullback (Prestack.ranSpace X).proj).map f.hom)))

/-- Maps of targets do not change the finite subset. -/
@[reassoc]
theorem ranSpreadMap_proj : ranSpreadMap X f ≫ ranSpreadProj X W' = ranSpreadProj X W :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Over.w (mappingFibration.postcomp _ _)))

/-- On tuples the map is the one of their prestacks. -/
@[reassoc]
theorem spreadRange_ranSpreadMap (ι : Type u) [Finite ι] [Nonempty ι] :
    spreadRange X W ι ≫ ranSpreadMap X f = spreadMap X f ι ≫ spreadRange X W' ι := by
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext
    (mappingFibration.postcomp_pushBase _ _ _ _ _ _ ?_).symm)
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      ((pullback.lift_fst _ _ _).trans (Eq.symm ?_)))
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (pullback.lift_fst _ _ _))
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_snd _ _ _)).trans
        (Eq.symm ?_))))
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
      (pullback.lift_snd _ _ _))

variable {X} in
/-- The values of a composite. -/
theorem graphValues_ranSpreadMap {K : SSet.{u + 1}} {τ : K ⟶ (Prestack.ranSpace X).points}
    {g : K ⟶ (ranSpread X W).points} (h : g ≫ Prestack.Hom.points (ranSpreadProj X W) = τ)
    (h' : (g ≫ Prestack.Hom.points (ranSpreadMap X f)) ≫
      Prestack.Hom.points (ranSpreadProj X W') = τ) :
    graphValues (g ≫ Prestack.Hom.points (ranSpreadMap X f)) h' =
      graphValues g h ≫ Prestack.Hom.points f := by
  refine (congrArg (· ≫ pullback.fst _ _) (mappingFibration.adjunctMap_comp_postcomp
    (Over.homMk g h : Over.mk τ ⟶ mappingFibration (ranIncidence X) (targetOverRan X W))
    ((Over.pullback (Prestack.ranSpace X).proj).map f.hom))).trans ?_
  refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·) ?_) (Category.assoc _ _ _).symm)
  exact pullback.lift_fst _ _ _

variable {X} in
/-- Restriction to smaller subsets commutes with maps of targets. -/
theorem _root_.FurtherNotions.IsRestriction.comp_ranSpreadMap {K : SSet.{u + 1}}
    {g g' : K ⟶ (ranSpread X W).points} (h : IsRestriction g g') :
    IsRestriction (g ≫ Prestack.Hom.points (ranSpreadMap X f))
      (g' ≫ Prestack.Hom.points (ranSpreadMap X f)) where
  exists_triples {τ τ'} e e' := by
    have hp (g : K ⟶ (ranSpread X W).points) : (g ≫ Prestack.Hom.points (ranSpreadMap X f)) ≫
        Prestack.Hom.points (ranSpreadProj X W') = g ≫ Prestack.Hom.points (ranSpreadProj X W) :=
      (Category.assoc _ _ _).trans
        (congrArg (g ≫ ·) (congrArg Prestack.Hom.points (ranSpreadMap_proj X f)))
    obtain ⟨c, h₁, h₂, h₃, hv⟩ := h.exists_triples ((hp g).symm.trans e) ((hp g').symm.trans e')
    refine ⟨c, h₁, h₂, h₃, ?_⟩
    rw [graphValues_ranSpreadMap f ((hp g').symm.trans e') e', hv,
      graphValues_ranSpreadMap f ((hp g).symm.trans e) e, Category.assoc]

/-- The map of the prestacks over a family of finite subsets of a map of targets. -/
def spreadOverMap (A : SubsetFamily X) : (spreads X W).obj A ⟶ (spreads X W').obj A :=
  spreadOver.lift (spreadOver.toRan X W _ ≫ ranSpreadMap X f) (spreadOver.toBase X W _)
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (ranSpreadMap_proj X f)).trans
      (spreadOver.toRan_proj X W _)))

theorem spreadOverMap_toRan (A : SubsetFamily X) : spreadOverMap X f A ≫ spreadOver.toRan X W' _ =
    spreadOver.toRan X W _ ≫ ranSpreadMap X f :=
  spreadOver.lift_toRan _ _ _

theorem spreadOverMap_toBase (A : SubsetFamily X) :
    spreadOverMap X f A ≫ spreadOver.toBase X W' _ = spreadOver.toBase X W _ :=
  spreadOver.lift_toBase _ _ _

/-- **Maps of targets commute with restriction to smaller subsets.** -/
@[simps]
def spreadsMap : spreads X W ⟶ spreads X W' where
  app := spreadOverMap X f
  naturality A B φ := by
    have e (C : SubsetFamily X) := congrArg Prestack.Hom.points (spreadOverMap_toRan X f C)
    refine spreadOver.hom_ext_of_isRestriction W' (f := Prestack.Hom.points
      (spreadOver.toRan X W _) ≫ Prestack.Hom.points (ranSpreadMap X f)) ?_ ?_ ?_
    · exact Eq.mp (congrArg₂ IsRestriction rfl ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (e B)).symm.trans (Category.assoc _ _ _).symm)))
          ((spreadOver.isRestriction_shrink W φ.index φ.subset_le (𝟙 _)).comp_ranSpreadMap f)
    · exact Eq.mp (congrArg₂ IsRestriction (e A) rfl)
        (spreadOver.isRestriction_shrink W' φ.index φ.subset_le
          (Prestack.Hom.points (spreadOverMap X f A)))
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (spreadOverMap_toBase X f B)).trans ?_)
      refine (spreadOver.shrink_toBase W φ.index φ.subset_le).trans ?_
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (spreadOver.shrink_toBase W' φ.index φ.subset_le))).symm
      exact (congrArg (· ≫ _) (spreadOverMap_toBase X f A)).symm.trans (Category.assoc _ _ _)

/-- Over the families of tuples the maps are those of the prestacks of tuples. -/
@[reassoc]
theorem spreadOverMap_tuplesSpreadIso (ι : Type u) [Finite ι] [Nonempty ι] :
    spreadOverMap X f (.tuples X ι) ≫ (tuplesSpreadIso X W' ι).hom =
      (tuplesSpreadIso X W ι).hom ≫ spreadMap X f ι := by
  suffices h : (tuplesSpreadIso X W ι).inv ≫ spreadOverMap X f (.tuples X ι) =
      spreadMap X f ι ≫ (tuplesSpreadIso X W' ι).inv by
    rw [← Iso.inv_comp_eq, reassoc_of% h, Iso.inv_hom_id, Category.comp_id]
  refine spreadOver.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (spreadOverMap_toRan X f _)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (tuplesSpreadIso_inv_toRan X W ι)).trans ((spreadRange_ranSpreadMap X f ι).trans ?_))
    exact ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (tuplesSpreadIso_inv_toRan X W' ι))).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (spreadOverMap_toBase X f _)).trans ?_)
    refine (tuplesSpreadIso_inv_toBase X W ι).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (tuplesSpreadIso_inv_toBase X W' ι))).symm)
    exact (congrArg (· ≫ _) (spreadMap_proj X f ι)).symm.trans (Category.assoc _ _ _)

end MainEquivalence
