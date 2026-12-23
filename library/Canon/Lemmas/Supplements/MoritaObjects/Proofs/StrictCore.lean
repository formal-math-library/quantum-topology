import Canon.Lemmas.HigherCat.DeltaPowerTruthValues
import Canon.Lemmas.HigherCat.Proofs.IteratedAlgebra.DiagramInvariance
import Canon.Lemmas.InfinityCat.DiagramRectification.Proofs.Core
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.InvertibleClass
import Canon.Lemmas.Supplements.CobordismAction.Proofs.LiftedNerve
import Canon.Lemmas.Supplements.HigherCat.DiscreteComponent
import Canon.Lemmas.Supplements.MoritaObjects.EquivalentFamilies
import Canon.Lemmas.Supplements.MoritaObjects.Proofs.StrictMonoids
import Canon.Lemmas.Supplements.MoritaObjects.StrictFamily
import Canon.Lemmas.Supplements.MoritaObjects.StrictMonoid

/-!
# Strict monoids and monoid diagrams

The nerve of the equivalences of diagrams of Kan complexes on `(Δⁿ)ᵒᵖ` is the core of the
infinity-category of diagrams of spaces.  So the strict diagrams with `n` compatible multiplications
and their equivalences are the path components of the monoid diagrams.

## Main results

* `Supplements.exists_core_kanDiagrams`
* `Supplements.exists_core_strictFamily`
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat InfinityCat
open CartesianMonoidalCategory (lift)
open CobordismLurie DiagramRectification

noncomputable section

namespace Supplements

/-! ### Classes of objects of an equivalent space -/

/-- If path components of an equivalent space give a class of objects of a category, then its nerve
is equivalent to the union of these. -/
theorem isComponentEquivalence_nerveMap_ι_comp {C : Type*} [Category* C] {Y : SSet}
    {w : nerve C ⟶ Y} (hw : HigherCat.IsWeakEquivalence w) {Q : SSet.π₀ Y → Prop}
    {P : ObjectProperty C} (hP : ∀ X, P X ↔ Q (SSet.π₀.mk (w.app _ (nerveEquiv.symm X)))) :
    IsComponentEquivalence (nerveMap P.ι ≫ w) ∧
      ∀ c, c ∈ Set.range (SSet.mapπ₀ (nerveMap P.ι ≫ w)) ↔ Q c := by
  refine ⟨?_, fun c => ⟨?_, fun hc => ?_⟩⟩
  · rw [isComponentEquivalence_iff_toMetComponents,
      isWeakEquivalence_toMetComponents_comp_iff hw.toMetComponents]
    exact (isPathComponentInclusion_iff.1 (isPathComponentInclusion_nerveMap_ι fun {X Y} f => by
      rw [hP, hP, SSet.π₀.sound ((nerve.edgeMk f).map w)])).isWeakEquivalence_toMetComponents
  · rintro ⟨x, rfl⟩
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective x
    obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
    exact (hP x.obj).1 x.property
  · obtain ⟨x, rfl⟩ := hw.bijective_mapπ₀.2 c
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective x
    obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
    exact ⟨SSet.π₀.mk (nerveEquiv.symm ⟨x, (hP x).2 hc⟩), rfl⟩

/-! ### The diagrams of the core -/

/-- Diagrams joined by an edge of the core are naturally equivalent. -/
theorem areNaturallyEquivalent_of_edge_core {K B : SSet.{u}} [SSet.Quasicategory B]
    {v w : (core ((ihom K).obj B) : SSet.{u}) _⦋0⦌} (e : SSet.Edge v w) :
    AreNaturallyEquivalent ((homVertexEquiv K B).symm v.1) ((homVertexEquiv K B).symm w.1) := by
  have h : IsInvertibleEdge (e.map (core _).ι) :=
    isInvertibleEdge_of_edge_eq (Functor.map_id_apply _ _ _) (e.edge.2 (𝟙 _))
  rw [areNaturallyEquivalent_iff_nonempty_iso]
  have := (isInvertibleEdge_iff_isIso_class _).1 h
  change Nonempty (SSet.hoObj (homVertexEquiv _ B ((homVertexEquiv _ B).symm v.1)) ≅
    SSet.hoObj (homVertexEquiv _ B ((homVertexEquiv _ B).symm w.1)))
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact ⟨@asIso _ _ _ _ _ this⟩

/-- The diagram of a vertex of the core is the member there of the family of all diagrams. -/
theorem homVertexEquiv_symm_core {K B X : SSet.{u}}
    (f : X ⟶ (core ((ihom K).obj B) : SSet.{u})) (x : X _⦋0⦌) :
    (homVertexEquiv K B).symm (f.app _ x).1 = lift (SSet.const x) (𝟙 K) ≫ f ▷ _ ≫ coreFamily := by
  refine (homVertexEquiv_symm_app_eq_lift_comp_uncurry (f ≫ (core _).ι) x).trans ?_
  rw [MonoidalClosed.uncurry_natural_left]
  rfl

section StrictFamily

variable {n : ℕ} {A : Type (u + 1)} [Category.{u} A]

/-- The members of the family of a functor are the diagrams of its values. -/
theorem lift_const_strictFamily (Φ : A ⥤ NUpleSimplicialSpace.{u} n)
    (h : ∀ a I, SSet.KanComplex ((Φ.obj a).obj I)) (a : A) :
    lift (SSet.const (nerveEquiv.symm a)) (𝟙 _) ≫ strictFamily Φ h =
      strictDiagram (Φ.obj a) (h a) := by
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ CoherentNerve.ofNerve Kan.{u}) ?_)
  ext d x
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun i k f => ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine ObjectProperty.hom_ext _ ((congrArg (fun t => t.app _ ≫ _) (Φ.map_id a)).trans ?_)
  exact Category.id_comp _

/-- The diagrams of the core in the family of a functor. -/
theorem homVertexEquiv_symm_of_strictFamily {Φ : A ⥤ NUpleSimplicialSpace.{u} n}
    {h : ∀ a I, SSet.KanComplex ((Φ.obj a).obj I)}
    {r : nerve A ⟶ (core ((ihom (NDelta.{u + 1} n)).obj (SimplicialNerve Kan.{u})) : SSet.{u + 1})}
    (hr : r ▷ _ ≫ coreFamily = strictFamily Φ h) (a : A) :
    (homVertexEquiv _ _).symm (r.app (op ⦋0⦌) (nerveEquiv.symm a)).1 =
      strictDiagram (Φ.obj a) (h a) := by
  refine (homVertexEquiv_symm_core r _).trans ?_
  rw [hr]
  exact lift_const_strictFamily Φ h a

end StrictFamily

variable {n : ℕ}

/-- The chains of objects of `(Δⁿ)ᵒᵖ`, in two universes. -/
def chainsIso (n : ℕ) :
    NDelta.{u} n ≅ SSet.uliftFunctor.{u, 0}.obj (nerve (Fin n → SimplexCategory)ᵒᵖ) where
  hom.app _ := ↾fun x => ⟨x ⋙ Functor.op { obj := DeltaN.shape, map := fun f => f }⟩
  hom.naturality _ _ _ := rfl
  inv.app _ := ↾fun y => y.down ⋙ Functor.op { obj := DeltaN.of, map := fun f => f }
  inv.naturality _ _ _ := rfl

variable (n) in
/-- **The space of diagrams of Kan complexes is the core of diagrams of spaces.** -/
theorem exists_core_kanDiagrams :
    ∃ w : nerve (WideSubcategory
          (objectwiseHomotopyEquivalences (I := (Fin n → SimplexCategory)ᵒᵖ))) ⟶
        (core ((ihom (NDelta.{1} n)).obj (SimplicialNerve Kan.{0})) : SSet.{1}),
      w ▷ _ ≫ coreFamily = strictFamily
        (wideSubcategoryInclusion _ ⋙ (Functor.whiskeringRight _ _ _).obj (ObjectProperty.ι _))
        (fun F I => (F.obj.obj I).property) ∧ HigherCat.IsWeakEquivalence w := by
  obtain ⟨w, hw, hw'⟩ := exists_isWeakEquivalence_core.{0} (Fin n → SimplexCategory)ᵒᵖ
  let B : SSet.{1} := SimplicialNerve Kan.{0}
  let j := chainsIso.{1} n
  have hj (K K' : SSet.{1}) (i : K ≅ K') : coreMap ((MonoidalClosed.pre i.hom).app B) ≫
      coreMap ((MonoidalClosed.pre i.inv).app B) = 𝟙 _ := by
    rw [← coreMap_comp, ← NatTrans.comp_app, ← MonoidalClosed.pre_map, i.inv_hom_id,
      MonoidalClosed.pre_id, NatTrans.id_app, coreMap_id]
  have : IsIso (coreMap ((MonoidalClosed.pre j.hom).app B)) := ⟨_, hj _ _ j, hj _ _ j.symm⟩
  refine ⟨w ≫ coreMap ((MonoidalClosed.pre j.hom).app B), ?_,
    hw'.comp (isWeakEquivalence_of_isIso _)⟩
  have e : ∀ f : nerve (WideSubcategory
          (objectwiseHomotopyEquivalences (I := (Fin n → SimplexCategory)ᵒᵖ))) ⟶
        (core ((ihom (NDelta.{1} n)).obj B) : SSet.{1}),
      f ▷ _ ≫ coreFamily = (β_ _ _).hom ≫ MonoidalClosed.uncurry (f ≫ (core _).ι) := fun f => by
    rw [MonoidalClosed.uncurry_natural_left]
    exact BraidedCategory.braiding_naturality_left_assoc f _ _
  rw [e, Category.assoc, coreMap_ι, reassoc_of% hw, ← Category.assoc,
    MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_curry]
  simp only [← Category.assoc]
  refine congrArg (· ≫ CoherentNerve.ofNerve Kan.{0}) ?_
  ext d ⟨s, x⟩
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun i k f => ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  let s' : ComposableArrows (WideSubcategory
    (objectwiseHomotopyEquivalences (I := (Fin n → SimplexCategory)ᵒᵖ))) _ := s
  let x' : ComposableArrows (DeltaN.{1} n)ᵒᵖ _ := x
  exact ObjectProperty.hom_ext _
    (congrArg (fun t => t.hom) ((s'.map f).1.naturality (Quiver.Hom.op (x'.map f).unop)))

/-! ### Strict monoids -/

variable (n) in
/-- The diagrams of Kan complexes with `n` compatible multiplications. -/
abbrev kanMonoids : ObjectProperty
    (WideSubcategory (objectwiseHomotopyEquivalences (I := (Fin n → SimplexCategory)ᵒᵖ))) :=
  fun F => IsKMonoidal n 0 (F.obj ⋙ ObjectProperty.ι _ : NUpleSimplicialSpace.{0} n)

/-- The strict monoids as diagrams of Kan complexes. -/
def toKanMonoids : StrictMonoid n ⥤ (kanMonoids n).FullSubcategory where
  obj A := ⟨⟨ObjectProperty.lift _ A.diagram A.kanComplex⟩, A.property⟩
  map f := ObjectProperty.homMk
    ⟨{ app := fun I => ObjectProperty.homMk (f.1.app I)
       naturality := fun _ _ g => ObjectProperty.hom_ext _ (f.1.naturality g) },
      (objectwiseHomotopyEquivalences_iff _).2 f.2⟩

/-- The diagrams of Kan complexes with `n` compatible multiplications as strict monoids. -/
def ofKanMonoids : (kanMonoids n).FullSubcategory ⥤ StrictMonoid n where
  obj F := ⟨F.obj.obj ⋙ ObjectProperty.ι _, F.property⟩
  map f := ⟨Functor.whiskerRight f.hom.1 _, (objectwiseHomotopyEquivalences_iff _).1 f.hom.2⟩

instance isIso_nerveMap_toKanMonoids : IsIso (nerveMap (toKanMonoids (n := n))) :=
  ⟨nerveMap ofKanMonoids, rfl, rfl⟩

variable (n) in
/-- **Strict monoids are the monoid diagrams of spaces**, with their equivalences. -/
theorem exists_core_strictFamily :
    ∃ r : nerve (StrictMonoid n) ⟶
        (core ((ihom (NDelta.{1} n)).obj (SimplicialNerve Kan.{0})) : SSet.{1}),
      r ▷ _ ≫ coreFamily = strictFamily (EquivalenceCategory.forget _) StrictMonoid.kanComplex ∧
      IsComponentEquivalence r ∧
      ∀ v, SSet.π₀.mk v ∈ Set.range (SSet.mapπ₀ r) ↔
        IsMonoidDiagram ((homVertexEquiv _ _).symm v.1) := by
  have : (SimplicialNerve Kan.{0}).Quasicategory := SSet.quasicategory_infinityCategoryOfSpaces
  obtain ⟨w, hF, hw⟩ := exists_core_kanDiagrams n
  let Q : SSet.π₀ (core ((ihom (NDelta.{1} n)).obj (SimplicialNerve Kan.{0})) : SSet.{1}) → Prop :=
    SSet.π₀.lift (fun v => IsMonoidDiagram ((homVertexEquiv _ _).symm v.1)) fun v v' e =>
      propext ⟨fun h => h.of_areNaturallyEquivalent (areNaturallyEquivalent_of_edge_core e),
        fun h => h.of_areNaturallyEquivalent (areNaturallyEquivalent_of_edge_core e).symm⟩
  have hP : ∀ F, kanMonoids n F ↔ Q (SSet.π₀.mk (w.app _ (nerveEquiv.symm F))) := fun F =>
    (isMonoidDiagram_strictDiagram_iff fun I => (F.obj.obj I).property).symm.trans
      (Iff.of_eq (congrArg IsMonoidDiagram (homVertexEquiv_symm_of_strictFamily hF F).symm))
  obtain ⟨⟨V, a, b, hab, ha, hb⟩, h⟩ := isComponentEquivalence_nerveMap_ι_comp hw hP
  have hE := isWeakEquivalence_of_isIso (nerveMap (toKanMonoids (n := n)))
  refine ⟨nerveMap toKanMonoids ≫ nerveMap (kanMonoids n).ι ≫ w, ?_,
    ⟨V, nerveMap toKanMonoids ≫ a, b, by rw [Category.assoc, hab], hE.comp ha, hb⟩,
    fun v => Iff.trans ⟨?_, ?_⟩ (h (SSet.π₀.mk v))⟩
  · rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc, hF]
    rfl
  · rintro ⟨c, hc⟩
    exact ⟨SSet.mapπ₀ (nerveMap toKanMonoids) c, (SSet.mapπ₀_comp_apply _ _ _).symm.trans hc⟩
  · rintro ⟨c, hc⟩
    obtain ⟨c, rfl⟩ := hE.bijective_mapπ₀.2 c
    exact ⟨c, (SSet.mapπ₀_comp_apply _ _ _).trans hc⟩

end Supplements

end
