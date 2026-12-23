import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.RescaledSheaves

/-!
# Families for two identifications of the ratios of a line

The automorphic families for two identifications of the ratios of a line agree over the operators
with at most one colour, if the unit between the identifications has natural square roots.

## Main definitions

* `SatakeTheory.CoarseFunctor.RatioRoots.pullbackMap`: the map of families, pulled back along a
  functor to operators with at most one colour.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ χ' : RatioFamily.{u, u + 1} L}
  {hχ : IsDetRatio χ} {T T' : SSet.{u + 1}}

/-- A family of simplices of sheaves lies over operators with at most one colour. -/
def LiesOverOneColour (t : T ⟶ globalHeckeSheaves χ hχ) : Prop :=
  ∀ d (x : T.obj d) i, ((t.app d x).1.obj i).points.index.card ≤ 1

theorem LiesOverOneColour.comp {t : T ⟶ globalHeckeSheaves χ hχ} (ht : LiesOverOneColour t)
    (a : T' ⟶ T) : LiesOverOneColour (a ≫ t) :=
  fun d x => ht d (a.app d x)

namespace RatioRoots

variable (W : RatioRoots χ χ') (hχ' : IsDetRatio χ')

/-- A family of simplices of sheaves for `χ` over operators with at most one colour as one for
`χ'`. -/
def rescaleSheaves {t : T ⟶ globalHeckeSheaves χ hχ} (ht : LiesOverOneColour t) :
    T ⟶ globalHeckeSheaves χ' hχ' where
  app d := ↾fun x => W.rescaleSimplex hχ' (t.app d x) (ht d x)
  naturality {d d'} θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    have key : ∀ {y y' : (globalHeckeSheaves χ hχ).obj d'} (_ : y = y')
        (hy : ∀ i, (y.1.obj i).points.index.card ≤ 1)
        (hy' : ∀ i, (y'.1.obj i).points.index.card ≤ 1),
        W.rescaleSimplex hχ' y hy = W.rescaleSimplex hχ' y' hy' := by
      rintro y _ rfl _ _
      rfl
    exact (key (NatTrans.naturality_apply t θ x) _ _).trans
      (W.map_rescaleSimplex hχ' θ (t.app d x) (ht d x)).symm

variable {t t' : T ⟶ globalHeckeSheaves χ hχ} (ht : LiesOverOneColour t)

theorem rescaleSheaves_app {d : SimplexCategoryᵒᵖ} (x : T.obj d) :
    (W.rescaleSheaves hχ' ht).app d x = W.rescaleSimplex hχ' (t.app d x) (ht d x) :=
  rfl

theorem liesOverOneColour_rescaleSheaves : LiesOverOneColour (W.rescaleSheaves hχ' ht) :=
  fun d x i => (congrArg (fun y => (y.1.obj i).points.index.card ≤ 1)
    (W.rescaleSheaves_app hχ' ht x)).mpr (ht d x i)

theorem symm_rescaleSheaves :
    W.symm.rescaleSheaves hχ (W.liesOverOneColour_rescaleSheaves hχ' ht) = t :=
  NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x =>
    W.symm_rescaleSimplex hχ' (t.app d x) (ht d x))

theorem rescaleSheaves_proj : W.rescaleSheaves hχ' ht ≫ correspondenceFamily.proj _ _ _ =
    t ≫ correspondenceFamily.proj _ _ _ :=
  correspondenceFamily.comp_proj_eq _ fun _ x => congrArg Sigma.fst (W.rescaleSheaves_app hχ' ht x)

theorem comp_rescaleSheaves (a : T' ⟶ T) :
    a ≫ W.rescaleSheaves hχ' ht = W.rescaleSheaves hχ' (ht.comp a) :=
  rfl

theorem rescaleSheaves_congr (h : t = t') (ht : LiesOverOneColour t) (ht' : LiesOverOneColour t') :
    W.rescaleSheaves hχ' ht = W.rescaleSheaves hχ' ht' := by
  subst h
  rfl

variable [CharZero k]

/-- Half-twisted families go to half-twisted ones. -/
theorem range_rescaleSheaves_le (h : SSet.Subcomplex.range t ≤ globalAutomorphicFamily χ hχ) :
    SSet.Subcomplex.range (W.rescaleSheaves hχ' ht) ≤ globalAutomorphicFamily χ' hχ' := by
  refine range_le_fullSubcomplex _ fun v => ?_
  obtain ⟨h₁, h₂⟩ := (vertex_mem_fullSubcomplex_iff _).1 (h _ ⟨v, rfl⟩)
  exact ⟨W.isHalfTwistedOnCurve_rescaleSimplex hχ' _ _ h₁,
    (congrArg IsHalfTwisted (W.keepColours_rescaleSimplex hχ' (t.app _ v) (ht _ v))).mpr h₂⟩

variable {K : Type (u + 1)} [Category.{0} K] {G : K ⥤ HeckeActionOperad.{u + 1}}
  (hG : ∀ x, (G.obj x).points.index.card ≤ 1)

include hG in
variable (hχ) in
/-- The pulled back family lies over operators with at most one colour. -/
theorem liesOverOneColour_pullback : LiesOverOneColour
    (pullback.fst (globalAutomorphicFamily.proj χ hχ) (nerveMap G) ≫
      (globalAutomorphicFamily χ hχ).ι) := by
  intro d x i
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
    (f := globalAutomorphicFamily.proj χ hχ) (g := nerveMap G)) d) x
  refine le_of_eq_of_le (congrArg (fun c : ComposableArrows HeckeActionOperad.{u + 1} _ =>
    (c.obj i).points.index.card) h) ?_
  exact hG _

variable (hχ) in
/-- The half-twisted sheaves for `χ`, pulled back to operators with at most one colour, as
half-twisted sheaves for `χ'`. -/
def rescaleFamily : pullback (globalAutomorphicFamily.proj χ hχ) (nerveMap G) ⟶
    (globalAutomorphicFamily χ' hχ' : SSet.{u + 1}) :=
  SSet.Subcomplex.lift (W.rescaleSheaves hχ' (liesOverOneColour_pullback hχ hG))
    (W.range_rescaleSheaves_le hχ' _ (by
      rintro d _ ⟨x, rfl⟩
      exact ((pullback.fst (globalAutomorphicFamily.proj χ hχ) (nerveMap G)).app d x).2))

variable (hχ) in
theorem rescaleFamily_ι : W.rescaleFamily hχ hχ' hG ≫ (globalAutomorphicFamily χ' hχ').ι =
    W.rescaleSheaves hχ' (liesOverOneColour_pullback hχ hG) :=
  SSet.Subcomplex.lift_ι _ _

variable (hχ) in
theorem rescaleFamily_proj : W.rescaleFamily hχ hχ' hG ≫ globalAutomorphicFamily.proj χ' hχ' =
    pullback.fst _ _ ≫ globalAutomorphicFamily.proj χ hχ := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ correspondenceFamily.proj _ _ _)
    (W.rescaleFamily_ι hχ hχ' hG)).trans ((W.rescaleSheaves_proj hχ' _).trans ?_))
  exact Category.assoc _ _ _

variable (hχ) in
/-- The map of pulled back families. -/
def pullbackMap : pullback (globalAutomorphicFamily.proj χ hχ) (nerveMap G) ⟶
    pullback (globalAutomorphicFamily.proj χ' hχ') (nerveMap G) :=
  pullback.lift (W.rescaleFamily hχ hχ' hG) (pullback.snd _ _)
    ((W.rescaleFamily_proj hχ hχ' hG).trans pullback.condition)

theorem pullbackMap_fst : W.pullbackMap hχ hχ' hG ≫ pullback.fst _ _ = W.rescaleFamily hχ hχ' hG :=
  pullback.lift_fst _ _ _

theorem pullbackMap_snd : W.pullbackMap hχ hχ' hG ≫ pullback.snd _ _ = pullback.snd _ _ :=
  pullback.lift_snd _ _ _

theorem pullbackMap_ι : W.pullbackMap hχ hχ' hG ≫ pullback.fst _ _ ≫
    (globalAutomorphicFamily χ' hχ').ι =
      W.rescaleSheaves hχ' (liesOverOneColour_pullback hχ hG) :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (W.pullbackMap_fst hχ' hG)).trans
    (W.rescaleFamily_ι hχ hχ' hG))

theorem pullbackMap_symm : W.pullbackMap hχ hχ' hG ≫ W.symm.pullbackMap hχ' hχ hG = 𝟙 _ := by
  refine pullback.hom_ext ((cancel_mono (globalAutomorphicFamily χ hχ).ι).1 ?_) ?_
  · rw [Category.assoc, Category.assoc, Category.id_comp]
    refine (congrArg (_ ≫ ·) (W.symm.pullbackMap_ι hχ hG)).trans ?_
    exact (W.symm.comp_rescaleSheaves hχ _ _).trans ((W.symm.rescaleSheaves_congr hχ
      (W.pullbackMap_ι hχ' hG) _ _).trans (W.symm_rescaleSheaves hχ' _))
  · rw [Category.assoc, Category.id_comp]
    exact (congrArg (_ ≫ ·) (W.symm.pullbackMap_snd hχ hG)).trans (W.pullbackMap_snd hχ' hG)

theorem rescaleSheaves_keepColours : W.rescaleSheaves hχ' ht ≫
    globalHeckeSheaves.keepColours χ' hχ' = t ≫ globalHeckeSheaves.keepColours χ hχ :=
  NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x =>
    W.keepColours_rescaleSimplex hχ' (t.app d x) (ht d x))

theorem pullbackMap_keepColours : W.pullbackMap hχ hχ' hG ≫ pullback.fst _ _ ≫
    globalAutomorphicFamily.keepColours χ' hχ' =
      pullback.fst _ _ ≫ globalAutomorphicFamily.keepColours χ hχ := by
  refine (cancel_mono (automorphicFamily k H X).ι).1 ?_
  have h (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ) :
      globalAutomorphicFamily.keepColours χ hχ ≫ (automorphicFamily k H X).ι =
        (globalAutomorphicFamily χ hχ).ι ≫ globalHeckeSheaves.keepColours χ hχ :=
    SSet.Subcomplex.lift_ι _ _
  rw [Category.assoc, Category.assoc, Category.assoc, h χ hχ, h χ' hχ']
  have e := congrArg (· ≫ globalHeckeSheaves.keepColours χ' hχ') (W.pullbackMap_ι hχ' hG (hχ := hχ))
  simp only [Category.assoc] at e
  exact e.trans ((W.rescaleSheaves_keepColours hχ' _).trans (Category.assoc _ _ _))

variable (hχ) in
theorem fromBunSheaves_ι_ι : (globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (fibre _ _).ι) ≫
    (globalAutomorphicFamily χ hχ).ι = (halfTwisted L).ι ≫ correspondenceFamily.ofSections
      eq_bunPosition.{u} (globalOperations χ hχ)
        (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)) (moduleFamilyProj k)
        (Prestack.dgPoints.algebra (squareRootGerbe L).deRham) (bunIdentityPoint χ hχ)
        (bunIdentityPoint_algebra χ hχ) :=
  rfl

theorem rescaleSheaves_bunSheaves (F : T ⟶ (halfTwisted L : SSet.{u + 1}))
    (ht : LiesOverOneColour (F ≫ (globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (fibre _ _).ι) ≫
      (globalAutomorphicFamily χ hχ).ι)) :
    W.rescaleSheaves hχ' ht =
      F ≫ (globalAutomorphicFamily.fromBunSheaves χ' hχ' ≫ (fibre _ _).ι) ≫
        (globalAutomorphicFamily χ' hχ').ι := by
  rw [fromBunSheaves_ι_ι hχ']
  refine (W.rescaleSheaves_congr hχ' (congrArg (F ≫ ·) (fromBunSheaves_ι_ι hχ)) ht
    ((congrArg (F ≫ ·) (fromBunSheaves_ι_ι hχ)) ▸ ht)).trans ?_
  exact NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x =>
    W.rescaleSimplex_ofSections hχ' (F.app d x).1)

/-- Crystals on bundles stay. -/
theorem pullbackMap_bunSheaves (z : T ⟶ pullback (globalAutomorphicFamily.proj χ hχ) (nerveMap G))
    (F : T ⟶ (halfTwisted L : SSet.{u + 1}))
    (h : z ≫ pullback.fst _ _ = F ≫ globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (fibre _ _).ι) :
    z ≫ W.pullbackMap hχ hχ' hG ≫ pullback.fst _ _ =
      F ≫ globalAutomorphicFamily.fromBunSheaves χ' hχ' ≫ (fibre _ _).ι := by
  refine (cancel_mono (globalAutomorphicFamily χ' hχ').ι).1 ?_
  have e : z ≫ pullback.fst _ _ ≫ (globalAutomorphicFamily χ hχ).ι =
      F ≫ (globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (fibre _ _).ι) ≫
        (globalAutomorphicFamily χ hχ).ι :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans (Category.assoc _ _ _))
  have ht := (liesOverOneColour_pullback hχ hG).comp z
  refine Eq.trans ?_ ((W.rescaleSheaves_congr hχ' e ht (e ▸ ht)).trans
    ((W.rescaleSheaves_bunSheaves hχ' F _).trans (Category.assoc _ _ _).symm))
  rw [Category.assoc, Category.assoc, pullbackMap_ι]
  exact W.comp_rescaleSheaves hχ' _ z

end RatioRoots

end SatakeTheory.CoarseFunctor
