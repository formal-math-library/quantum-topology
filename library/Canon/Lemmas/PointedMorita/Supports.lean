import Canon.Lemmas.InfinityCat.SectionKan.SupportsUnique
import Canon.Lemmas.PointedMorita.FamilyAlgebra

/-!
# Supports of maps of families and of grids

The support of a map of families of cells is the inclusion of the cells that it does not forget, and
likewise for grids with occupied cells.  Let the unit of `q` be initial.  If a section on the maps
that forget nothing sends inclusions to Cartesian edges, then supports become coCartesian along the
maps that they support, so that the section extends to all maps.

## Main results

* `FactorizationHomology.CellFamily.isSupport`, `FactorizationHomology.OccupiedGrid.isSupport`
* `FactorizationHomology.CellFamily.supportsBecomeCoCartesian` and
  `FactorizationHomology.OccupiedGrid.IsAlgebra.supportsBecomeCoCartesian`
-/

universe u

open CategoryTheory Opposite SSet Simplicial InfinityCat SectionKan

noncomputable section

namespace InfinityCat

/-- A Cartesian edge over an injection becomes coCartesian along every map that forgets the points
outside the image. -/
theorem HasInitialUnit.becomesCoCartesian {V : SSet.{u}} {q : V ⟶ NFin.{u}} (hu : HasInitialUnit q)
    (hq : IsSymmetricMonoidal q) {m n : ℕ} {f : FinPtd.of.{u} m ⟶ FinPtd.of n}
    (hf : ∀ i, f i ≠ none) (hinj : Function.Injective f) {S : FinPtd.{u}} {g : FinPtd.of.{u} n ⟶ S}
    (hg : ∀ t, g t ≠ none → ∃ i, f i = some t) {e : V _⦋1⦌}
    (hef : q.app _ e = ComposableArrows.mk₁ f) (he : SSet.IsCartesianEdge q e) :
    BecomesCoCartesian q e (ComposableArrows.mk₁ g) := by
  rintro σ rfl hσ hσ₀
  exact hu.isCoCartesianEdge_comp hq hf hinj hg (e := Edge.mk' (V.δ 2 σ))
    (r := (Edge.mk' (V.δ 0 σ)).ofEq
      (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _) σ).symm rfl)
    (s := (Edge.mk' (V.δ 1 σ)).ofEq (δ_comp_δ_self_apply (i := (1 : Fin 2)) σ)
      (δ_comp_δ_self_apply (i := (0 : Fin 2)) σ).symm)
    (Edge.CompStruct.mk σ rfl rfl rfl) hef hσ he hσ₀

end InfinityCat

namespace FactorizationHomology

variable {n : ℕ} {K : Fin n → SimplexCategory} {V : SSet.{u}} {q : V ⟶ NFin.{u}}

/-- The points that a pointed map does not send to the base point, in their order. -/
def domainEmb {k m : ℕ} (f : Fin k → Option (Fin m)) :
    Fin (Finset.univ.filter fun a => (f a).isSome).card ↪ Fin k :=
  (Finset.orderEmbOfFin _ rfl).toEmbedding

theorem mem_range_domainEmb {k m : ℕ} {f : Fin k → Option (Fin m)} {a : Fin k} :
    a ∈ Set.range (domainEmb f) ↔ (f a).isSome := by
  simp [domainEmb]

namespace CellFamily

variable {T : ObjectProperty (CellFamily.{u} K)} {x y z : T.FullSubcategory}

/-- The inclusion of the cells that a map does not forget is its support. -/
theorem isSupport {r : x ⟶ z} {ι : z ⟶ x} (h : Undoes r.hom ι.hom) {f : x ⟶ y}
    (hf : ∀ a, (f.hom.1 a).isSome ↔ (r.hom.1 a).isSome) :
    IsSupport (totalMaps (T.ι ⋙ index K)) ι f where
  mem := h.1
  comp_mem b := by
    change ((ι.hom.1 b).bind f.hom.1).isSome
    rw [apply_eq_some ι.hom h.1 b]
    exact (hf _).2 (Option.isSome_iff_exists.2 ⟨b, h.apply_toFun b⟩)
  existsUnique_fac {c} g hg hgf := by
    have key (a) : ∃ b, (g.hom ≫ r.hom).1 a = some b ∧ g.hom.1 a = ι.hom.1 b := by
      obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (hg a)
      have he' : (f.hom.1 e).isSome :=
        (congrArg (fun o => ((Option.bind o f.hom.1).isSome : Prop)) he).mp (hgf a)
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 ((hf e).1 he')
      exact ⟨b, (congrArg (Option.bind · r.hom.1) he).trans hb, he.trans ((h.2 e b).1 hb).symm⟩
    refine ⟨g ≫ r, ⟨fun a => ?_, ?_⟩, ?_⟩
    · obtain ⟨b, hb, -⟩ := key a
      exact Option.isSome_iff_exists.2 ⟨b, hb⟩
    · refine ObjectProperty.hom_ext _ (hom_ext (funext fun a => ?_))
      obtain ⟨b, hb, hb'⟩ := key a
      exact (congrArg (Option.bind · ι.hom.1) hb).trans hb'.symm
    · rintro k ⟨-, rfl⟩
      exact ObjectProperty.hom_ext _ (((Category.assoc k.hom _ _).trans
        ((congrArg (k.hom ≫ ·) h.comp_eq_id).trans (Category.comp_id _))).symm)

/-- Every map has a support that can be undone. -/
theorem exists_isSupport (hT : HasParts T) (f : x ⟶ y) : ∃ (z : T.FullSubcategory) (r : x ⟶ z)
    (ι : z ⟶ x), Undoes r.hom ι.hom ∧ ∀ a, (f.hom.1 a).isSome ↔ (r.hom.1 a).isSome := by
  refine ⟨⟨_, hT _ x.property (domainEmb f.hom.1)⟩, ObjectProperty.homMk (x.obj.proj _),
    ObjectProperty.homMk (x.obj.incl _), x.obj.undoes_proj _, fun a => ?_⟩
  refine mem_range_domainEmb.symm.trans (Iff.trans ?_ Option.isSome_iff_exists.symm)
  exact exists_congr fun b => (x.obj.proj_apply _ a b).symm

/-- If inclusions go to Cartesian edges, supports become coCartesian. -/
theorem supportsBecomeCoCartesian (hq : IsSymmetricMonoidal q) (hu : HasInitialUnit q)
    (hT : HasParts T) {s : nerve (WideSubcategory (totalMaps (T.ι ⋙ index K))) ⟶ V}
    (hs : s ≫ q = nerveMap (wideSubcategoryInclusion _ ⋙ T.ι ⋙ index K))
    (h : ∀ ⦃x z : T.FullSubcategory⦄ ⦃r : x ⟶ z⦄ ⦃ι : z ⟶ x⦄ (hrι : Undoes r.hom ι.hom),
      SSet.IsCartesianEdge q ((nerve.edgeMk (⟨ι, hrι.1⟩ :
        (⟨z⟩ : WideSubcategory (totalMaps (T.ι ⋙ index K))) ⟶ ⟨x⟩)).map s).edge) :
    SupportsBecomeCoCartesian q (T.ι ⋙ index K) s := by
  have : InnerFibration (Y := nerve FinPtd.{u}) q := hq.isCoCartesianFibration.1
  refine supportsBecomeCoCartesian_of_exists fun x y f => ?_
  obtain ⟨z, r, ι, hrι, hf⟩ := exists_isSupport hT f
  let ι' : (⟨z⟩ : WideSubcategory (totalMaps (T.ι ⋙ index K))) ⟶ ⟨x⟩ := ⟨ι, hrι.1⟩
  refine ⟨_, ι', isSupport hrι hf, hu.becomesCoCartesian hq (f := (index K).map ι.hom)
    (fun a => Option.isSome_iff_ne_none.1 (hrι.1 a)) hrι.injective (fun a ha => ?_)
    ((congrArg (fun φ => φ.app _ (nerve.edgeMk ι').edge) hs).trans
      (InfinityCat.nerveMap_app_mk₁ (wideSubcategoryInclusion _ ⋙ T.ι ⋙ index K) ι')) (h hrι)⟩
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 ((hf a).1 (Option.isSome_iff_ne_none.2 ha))
  exact ⟨b, (hrι.2 a b).1 hb⟩

end CellFamily

namespace OccupiedGrid

variable {P : ObjectProperty (Over (DeltaN.of.{u} K))} {g g' : (On P).FullSubcategory} (f : g ⟶ g')

/-- The grid with the occupied cells that a map does not forget. -/
def domain : (On P).FullSubcategory :=
  ⟨⟨g.obj.over, _, (domainEmb f.hom.index).trans g.obj.cell⟩, g.property⟩

/-- The inclusion of the occupied cells that a map does not forget. -/
def domainIncl : domain f ⟶ g :=
  ObjectProperty.homMk ⟨𝟙 _, fun a => some (domainEmb f.hom.index a), fun _ =>
    (DeltaN.cutCell_id _ _).symm⟩

theorem isInclusion_domainIncl : IsInclusion (domainIncl f).hom :=
  fun a => ⟨domainEmb f.hom.index a, Category.comp_id _⟩

/-- The inclusion of the occupied cells that a map does not forget is its support. -/
theorem isSupport : IsSupport (totalMaps ((On P).ι ⋙ index K)) (domainIncl f) f where
  mem _ := rfl
  comp_mem a := (mem_range_domainEmb (f := f.hom.index)).1 ⟨a, rfl⟩
  existsUnique_fac {c} h hh hhf := by
    have key (a) : ∃ b, h.hom.index a = some (domainEmb f.hom.index b) := by
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (hh a)
      obtain ⟨b, rfl⟩ := mem_range_domainEmb.2
        ((congrArg (fun o => ((Option.bind o f.hom.index).isSome : Prop)) hb).mp (hhf a))
      exact ⟨b, hb⟩
    choose i hi using key
    refine ⟨ObjectProperty.homMk ⟨h.hom.base, fun a => some (i a), fun a => ?_⟩, ⟨fun _ => rfl, ?_⟩,
      ?_⟩
    · refine Eq.trans ?_ (h.hom.map_index a)
      rw [hi]
      rfl
    · exact ObjectProperty.hom_ext _ (hom_ext (Category.id_comp _))
    · rintro k ⟨-, rfl⟩
      exact ObjectProperty.hom_ext _ (hom_ext (Category.id_comp _).symm)

/-- Supports become coCartesian for algebras on grids with occupied cells. -/
theorem IsAlgebra.supportsBecomeCoCartesian (hq : IsSymmetricMonoidal q) (hu : HasInitialUnit q)
    (hP : HasCells P) {M : nerve (On P).FullSubcategory ⟶ V} (hM : IsAlgebra q M) :
    SupportsBecomeCoCartesian q ((On P).ι ⋙ index K)
      (nerveMap (wideSubcategoryInclusion (totalMaps ((On P).ι ⋙ index K))) ≫ M) := by
  have : InnerFibration (Y := nerve FinPtd.{u}) q := hq.isCoCartesianFibration.1
  refine supportsBecomeCoCartesian_of_exists fun g g' f => ?_
  let ι : (⟨domain f⟩ : WideSubcategory (totalMaps ((On P).ι ⋙ index K))) ⟶ ⟨g⟩ :=
    ⟨domainIncl f, (isSupport f).mem⟩
  refine ⟨_, ι, isSupport f, (congrArg (fun e => BecomesCoCartesian q (M.app _ e) _)
    (InfinityCat.nerveMap_app_mk₁ (wideSubcategoryInclusion _) ι)).mpr ?_⟩
  refine hu.becomesCoCartesian hq (f := (index K).map (domainIncl f).hom) (fun _ => nofun)
    ((Option.some_injective _).comp (domainEmb f.hom.index).injective) (fun a ha => ?_)
    (hM.app_map _) (hM.isCartesianEdge_of_isInclusion hq hu hP (isInclusion_domainIncl f))
  obtain ⟨b, hb⟩ := mem_range_domainEmb.2 (Option.isSome_iff_ne_none.2 ha)
  exact ⟨b, congrArg some hb⟩

end OccupiedGrid

end FactorizationHomology
