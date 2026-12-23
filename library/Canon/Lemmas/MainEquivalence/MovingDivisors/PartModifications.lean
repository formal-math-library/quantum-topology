import Canon.LanglandsStatement.Hecke.Projections
import Canon.Lemmas.CategoryTheory.CompHEq
import Canon.Lemmas.MainEquivalence.MovingDivisors.PairsOver
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.PointEquivalences
import Canon.MainEquivalence.PartialBundles

/-!
# Pairs of bundles that agree off points

Let `U` be a part of the product of a curve with an affine scheme `S` that contains the complement
of the graphs of some points. Two bundles over an `S`-algebra with an isomorphism of their
restrictions to `U` are modifications of each other at these points.

## Main definitions

* `SatakeTheory.MainEquivalence.partModifications`: the modification of a pair.
* `SatakeTheory.MainEquivalence.partModificationsModified`: its second bundle.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement MainEquivalence
open DerivedGeometry (ClassicalPrestack)
open DerivedGeometry.ClassicalPrestack
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace SatakeTheory.MainEquivalence

section Torsors

variable {B : Scheme.{u}} {G : Over B} [GrpObj G]

/-- Composites of maps of torsors commute with maps if their factors do. -/
theorem compOver_naturality {Y Z V W Y' Z' V' W' : Over B}
    {P : SchemeTorsor G Y} {Q : SchemeTorsor G Z} {R : SchemeTorsor G V} {T : SchemeTorsor G W}
    {P' : SchemeTorsor G Y'} {Q' : SchemeTorsor G Z'} {R' : SchemeTorsor G V'}
    {T' : SchemeTorsor G W'} {f : Z ⟶ Y} {g : V ⟶ Z} {h : W ⟶ V} {l : W ⟶ Y} {f' : Z' ⟶ Y'}
    {g' : V' ⟶ Z'} {h' : W' ⟶ V'} {l' : W' ⟶ Y'} (q : MapOver f Q P) (m : MapOver g R Q)
    (r : MapOver h T R) (w : (h ≫ g) ≫ f = l) (q' : MapOver f' Q' P') (m' : MapOver g' R' Q')
    (r' : MapOver h' T' R') (w' : (h' ≫ g') ≫ f' = l') {b : P'.tot ⟶ P.tot} {b₁ : Q'.tot ⟶ Q.tot}
    {a : R'.tot ⟶ R.tot} {s : T'.tot ⟶ T.tot} (h₁ : r'.hom ≫ a = s ≫ r.hom)
    (h₂ : m'.hom ≫ b₁ = a ≫ m.hom) (h₃ : b₁ ≫ q.hom = q'.hom ≫ b) :
    ((r'.comp m').compOver q' w').hom ≫ b = s ≫ ((r.comp m).compOver q w).hom := by
  change ((r'.hom ≫ m'.hom) ≫ q'.hom) ≫ b = s ≫ (r.hom ≫ m.hom) ≫ q.hom
  rw [Category.assoc, Category.assoc, ← h₃, reassoc_of% h₂, reassoc_of% h₁, Category.assoc]

/-- Restrictions commute with restrictions of the identity. -/
theorem idMap_restrict_comm {Y Y' U U' V V' : Over B}
    {P : SchemeTorsor G Y} {Q : SchemeTorsor G Y'} {f : Y' ⟶ Y} (e : MapOver f Q P) {j : U ⟶ Y}
    {j' : U' ⟶ Y'} {l : V ⟶ Y} {l' : V' ⟶ Y'} {fU : U' ⟶ U} {fV : V' ⟶ V} {a : V ⟶ U} {c : V' ⟶ U'}
    (wU : fU ≫ j = j' ≫ f) (wV : fV ≫ l = l' ≫ f) (wa : a ≫ j = l ≫ 𝟙 Y) (wc : c ≫ j' = l' ≫ 𝟙 Y')
    (h : c ≫ fU = fV ≫ a) :
    ((MapOver.idMap Q rfl).restrict c wc).hom ≫ (e.restrict fU wU).hom =
      (e.restrict fV wV).hom ≫ ((MapOver.idMap P rfl).restrict a wa).hom := by
  apply (P.isPullback_pullbackFst j).hom_ext
  · simp only [Category.assoc, MapOver.restrict_hom_fst, MapOver.restrict_hom_fst_assoc,
      MapOver.idMap_hom, Category.comp_id, Category.id_comp]
  · simp only [Category.assoc, MapOver.restrict_hom_proj, MapOver.restrict_hom_proj_assoc, h]

/-- The isomorphism with the inverse image of an inverse image that a map of torsors gives. -/
theorem lift_lift_toIso_hom {Y Z V : Over B} {T : SchemeTorsor G V} {Q : SchemeTorsor G Z}
    {j : Y ⟶ Z} {i : V ⟶ Y} {l : V ⟶ Z} (e : MapOver l T Q) (w : i ≫ j = l) :
    (((MapOver.ofPullback (Q.pullback j) i).lift ((MapOver.ofPullback Q j).lift e i w) (𝟙 _)
      (Category.id_comp _)).toIso rfl).hom.hom ≫ (Q.pullback j).pullbackFst i ≫ Q.pullbackFst j =
        e.hom :=
  (MapOver.lift_hom_fst_assoc _ _ _ (Category.id_comp _) _).trans (MapOver.lift_hom_fst _ _ _ _)

/-- The map of inverse images that a map of torsors gives. -/
theorem lift_compOver_hom_fst {Y Z Y' Z' : Over B} {Q : SchemeTorsor G Y} {R : SchemeTorsor G Z}
    {f : Z ⟶ Y} (b : MapOver f R Q) {j : Y' ⟶ Y} {j' : Z' ⟶ Z} {g : Z' ⟶ Y'} (w : g ≫ j = j' ≫ f) :
    ((MapOver.ofPullback Q j).lift ((MapOver.ofPullback R j').compOver b rfl) g w).hom ≫
      Q.pullbackFst j = R.pullbackFst j' ≫ b.hom :=
  MapOver.lift_hom_fst _ _ _ w

end Torsors

section Off

variable {k : CommRingCat.{u}} {S : CommAlgCat.{u} k} {U X G : Over (Spec k)} [GrpObj G]
  [IsSeparated X.hom] {p : U ⟶ (algSpec k).obj (op S)} {v : U ⟶ X} {I : Type u} [Fintype I]
  {x : I → ((algSpec k).obj (op S) ⟶ X)} (c : graphsComplement x ⟶ U)
  (hc : c ≫ lift v p = graphsComplementι x)

/-- The complement of points over an algebra lies in the part. -/
def offToPart {A : CommAlgCat.{u} k} (f : S ⟶ A) :
    graphsComplement (fun i => (algSpec k).map f.op ≫ x i) ⟶ familyPullback p f :=
  Limits.pullback.lift (graphsComplementMap ((algSpec k).map f.op) x _ (fun _ => rfl) ≫ c)
    (graphsComplementι _ ≫ snd _ _) (by
      have h : c ≫ p = graphsComplementι x ≫ snd _ _ := by rw [← hc]; simp
      rw [Category.assoc, h, graphsComplementMap_ι_assoc]
      simp)

@[reassoc]
theorem offToPart_toCurve {A : CommAlgCat.{u} k} (f : S ⟶ A) :
    offToPart c hc f ≫ familyPullbackToCurve v f = graphsComplementι _ := by
  have h : c ≫ v = graphsComplementι x ≫ fst _ _ := by rw [← hc]; simp
  ext1
  · simp [offToPart, familyPullbackToCurve, h, graphsComplementMap_ι_assoc]
  · simp [offToPart, familyPullbackToCurve]

theorem offToPart_naturality {A B : CommAlgCat.{u} k} {f : S ⟶ A} {g : S ⟶ B} (m : A ⟶ B)
    (h : f ≫ m = g) (h' : ∀ i, (algSpec k).map g.op ≫ x i =
      (algSpec k).map m.op ≫ (algSpec k).map f.op ≫ x i) :
    offToPart c hc g ≫ familyPullbackMap p m h =
      graphsComplementMap ((algSpec k).map m.op) _ _ h' ≫ offToPart c hc f := by
  apply familyPullback_hom_ext
  · simp only [offToPart, Category.assoc, familyPullbackMap_fst, Limits.pullback.lift_fst]
    refine (congrArg (· ≫ c) (graphsComplement.hom_ext ?_)).trans (Category.assoc _ _ _)
    subst h
    simp [graphsComplementMap_ι, graphsComplementMap_ι_assoc]
  · simp [offToPart, graphsComplementMap_ι_assoc]

variable {P Q P' Q' : BunPoint X G} {f : S ⟶ P.algebra} {g : S ⟶ Q.algebra}
  (m : PartialBundle.restriction (p := p) v Q g ⟶ PartialBundle.restriction v P f)

/-- A map of restrictions to the part as one off the points. -/
def offMapOfPart : MapOver (graphsComplementι (fun i => (algSpec k).map f.op ≫ x i) ≫
      X ◁ (algSpec k).map m.map.op) (P.torsor.pullback (graphsComplementι _)) Q.torsor :=
  (((MapOver.idMap P.torsor rfl).restrict (offToPart c hc f)
    ((offToPart_toCurve c hc _).trans (Category.comp_id _).symm)).comp m.torsor).compOver
      (.ofPullback _ _) ((Category.assoc _ _ _).trans ((congrArg (offToPart c hc f ≫ ·)
        (familyPullbackMap_toCurve v m.map m.base_map)).trans (offToPart_toCurve_assoc c hc f _)))

/-- The modification of the first bundle. -/
def heckePointOfPart : HeckePoint X G I where
  algebra := P.algebra
  points i := (algSpec k).map f.op ≫ x i
  source := P.torsor
  target := Q.torsor.pullback (X ◁ (algSpec k).map m.map.op)
  modification := ((MapOver.ofPullback _ _).lift ((MapOver.ofPullback Q.torsor _).lift
    (offMapOfPart c hc m) (graphsComplementι _) rfl) (𝟙 _) (Category.id_comp _)).toIso rfl

theorem heckePointOfPart_modification :
    (heckePointOfPart c hc m).modification.hom.hom ≫
      (heckePointOfPart c hc m).target.pullbackFst (graphsComplementι _) ≫
        Q.torsor.pullbackFst (X ◁ (algSpec k).map m.map.op) = (offMapOfPart c hc m).hom :=
  comp_comp_eq_of_heq (lift_lift_toIso_hom (offMapOfPart c hc m) rfl) rfl rfl rfl rfl .rfl .rfl
    .rfl .rfl

variable {f' : S ⟶ P'.algebra} {g' : S ⟶ Q'.algebra}
  (m' : PartialBundle.restriction (p := p) v Q' g' ⟶ PartialBundle.restriction v P' f')
  (a : P ⟶ P') (ha : f ≫ a.map = f') (b : Q ⟶ Q') (hb : g ≫ b.map = g')
  (h : PartialBundle.restrictionMap (p := p) v b hb ≫ m' = m ≫ PartialBundle.restrictionMap v a ha)

include h in
theorem offMapOfPart_naturality (h' : ∀ i, (algSpec k).map f'.op ≫ x i =
      (algSpec k).map a.map.op ≫ (algSpec k).map f.op ≫ x i) :
    (offMapOfPart c hc m').hom ≫ b.torsor.hom = CategoryStruct.comp (Z := Q.torsor.tot)
      (a.torsor.restrict (graphsComplementMap _ _ _ h') (graphsComplementMap_ι _ _ _ _)).hom
        (offMapOfPart c hc m).hom := by
  have h₁ : m'.torsor.hom ≫ (PartialBundle.restrictionMap (p := p) v b hb).torsor.hom =
      (PartialBundle.restrictionMap (p := p) v a ha).torsor.hom ≫ m.torsor.hom :=
    congrArg (fun z => z.torsor.hom) h
  have h₂ := idMap_restrict_comm a.torsor (familyPullbackMap_toCurve v a.map ha)
    (graphsComplementMap_ι _ _ _ h') ((offToPart_toCurve c hc _).trans (Category.comp_id _).symm)
    ((offToPart_toCurve c hc _).trans (Category.comp_id _).symm)
    (offToPart_naturality c hc a.map ha h')
  have h₃ := PartialBundle.restrictionMap_hom_fst (p := p) v b hb
  exact comp_eq_comp_of_heq (compOver_naturality (.ofPullback Q.torsor _) m.torsor
    ((MapOver.idMap P.torsor rfl).restrict (offToPart c hc f)
      ((offToPart_toCurve c hc _).trans (Category.comp_id _).symm)) _ (.ofPullback Q'.torsor _)
    m'.torsor ((MapOver.idMap P'.torsor rfl).restrict (offToPart c hc f')
      ((offToPart_toCurve c hc _).trans (Category.comp_id _).symm)) _
    (comp_eq_comp_of_heq h₂ rfl rfl rfl rfl .rfl .rfl .rfl .rfl)
    (comp_eq_comp_of_heq h₁ rfl rfl rfl rfl .rfl .rfl .rfl .rfl)
    (comp_eq_comp_of_heq h₃ rfl rfl rfl rfl .rfl .rfl .rfl .rfl)) rfl rfl rfl rfl
    .rfl .rfl .rfl .rfl

omit [IsSeparated X.hom] [Fintype I] in
include ha in
theorem map_points_eq (i : I) : (algSpec k).map f'.op ≫ x i =
    (algSpec k).map a.map.op ≫ (algSpec k).map f.op ≫ x i := by
  subst ha
  simp

/-- Modifications commute with the projections. -/
theorem modification_proj {A C : HeckePoint X G I} {q : A.algebra ⟶ C.algebra}
    (h : ∀ i, C.points i = (algSpec k).map q.op ≫ A.points i)
    (s : MapOver (X ◁ (algSpec k).map q.op) C.source A.source)
    (t : MapOver (X ◁ (algSpec k).map q.op) C.target A.target) :
    (C.modification.hom.hom ≫ C.target.pullbackFst (graphsComplementι C.points) ≫ t.hom) ≫
        A.target.proj =
      ((s.restrict (graphsComplementMap _ A.points C.points h)
        (graphsComplementMap_ι _ A.points C.points h)).hom ≫ A.modification.hom.hom ≫
          A.target.pullbackFst (graphsComplementι A.points)) ≫ A.target.proj := by
  simp only [Category.assoc]
  rw [t.isPullback.w, SchemeTorsor.pullbackFst_proj, SchemeTorsor.pullbackFst_proj_assoc,
    SchemeTorsor.Hom.hom_proj_assoc, SchemeTorsor.Hom.hom_proj_assoc,
    MapOver.restrict_hom_proj_assoc, graphsComplementMap_ι]

/-- Maps of torsors *commute after* `e` with the modifications if their composites with `e` do. -/
def CommAfter {A C : HeckePoint X G I} {q : A.algebra ⟶ C.algebra}
    (h : ∀ i, C.points i = (algSpec k).map q.op ≫ A.points i)
    (s : MapOver (X ◁ (algSpec k).map q.op) C.source A.source)
    (t : MapOver (X ◁ (algSpec k).map q.op) C.target A.target) {Z : Over (Spec k)}
    (e : A.target.tot ⟶ Z) : Prop :=
  (C.modification.hom.hom ≫ C.target.pullbackFst (graphsComplementι C.points) ≫ t.hom) ≫ e =
    ((s.restrict (graphsComplementMap _ A.points C.points h)
      (graphsComplementMap_ι _ A.points C.points h)).hom ≫ A.modification.hom.hom ≫
        A.target.pullbackFst (graphsComplementι A.points)) ≫ e

theorem CommAfter.intro {A C : HeckePoint X G I} {q : A.algebra ⟶ C.algebra}
    {h : ∀ i, C.points i = (algSpec k).map q.op ≫ A.points i}
    {s : MapOver (X ◁ (algSpec k).map q.op) C.source A.source}
    {t : MapOver (X ◁ (algSpec k).map q.op) C.target A.target} {Z Z' : Over (Spec k)}
    {e : A.target.tot ⟶ Z} {e' : C.target.tot ⟶ Z'} {b : Z' ⟶ Z}
    {o : (A.source.pullback (graphsComplementι A.points)).tot ⟶ Z}
    {o' : (C.source.pullback (graphsComplementι C.points)).tot ⟶ Z'}
    (h₁ : C.modification.hom.hom ≫ C.target.pullbackFst (graphsComplementι C.points) ≫ e' = o')
    (h₂ : t.hom ≫ e = e' ≫ b) (h₃ : o' ≫ b = (s.restrict (graphsComplementMap _ A.points C.points h)
      (graphsComplementMap_ι _ A.points C.points h)).hom ≫ o)
    (h₄ : A.modification.hom.hom ≫ A.target.pullbackFst (graphsComplementι A.points) ≫ e = o) :
    CommAfter h s t e := by
  subst h₁ h₄
  simp only [Category.assoc] at h₃
  simp only [CommAfter, Category.assoc]
  rw [h₂, h₃]

/-- Maps of the torsors that commute with the modifications after a map of the modified torsor. -/
def heckeHomOfCommAfter {A C : HeckePoint X G I} (q : A.algebra ⟶ C.algebra)
    (h : ∀ i, C.points i = (algSpec k).map q.op ≫ A.points i)
    (s : MapOver (X ◁ (algSpec k).map q.op) C.source A.source)
    (t : MapOver (X ◁ (algSpec k).map q.op) C.target A.target) {Y : Over (Spec k)}
    {Q : SchemeTorsor G Y} {y : X ⊗ (algSpec k).obj (op A.algebra) ⟶ Y} (e : MapOver y A.target Q)
    (w : CommAfter h s t e.hom) : A ⟶ C where
  map := q
  points_eq := h
  source := s
  target := t
  modification_comm := e.isPullback.hom_ext w (modification_proj h s t)

omit [IsSeparated X.hom] in
include h in
theorem whisker_comp_eq : (X ◁ (algSpec k).map a.map.op) ≫ X ◁ (algSpec k).map m.map.op =
    (X ◁ (algSpec k).map m'.map.op) ≫ X ◁ (algSpec k).map b.map.op := by
  have h₀ : b.map ≫ m'.map = m.map ≫ a.map := congrArg (fun z => z.map) h
  rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
    ← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, h₀]

/-- The map of the second bundles. -/
def targetMapOfPart : MapOver (X ◁ (algSpec k).map a.map.op) (heckePointOfPart c hc m').target
    (heckePointOfPart c hc m).target :=
  (MapOver.ofPullback Q.torsor (X ◁ (algSpec k).map m.map.op)).lift
    ((MapOver.ofPullback Q'.torsor (X ◁ (algSpec k).map m'.map.op)).compOver b.torsor rfl) _
      (whisker_comp_eq m m' a ha b hb h)

theorem targetMapOfPart_hom : (targetMapOfPart c hc m m' a ha b hb h).hom ≫
    Q.torsor.pullbackFst (X ◁ (algSpec k).map m.map.op) =
      Q'.torsor.pullbackFst (X ◁ (algSpec k).map m'.map.op) ≫ b.torsor.hom :=
  comp_eq_comp_of_heq (lift_compOver_hom_fst b.torsor (whisker_comp_eq m m' a ha b hb h))
    rfl rfl rfl rfl .rfl .rfl .rfl .rfl

theorem commAfter_targetMapOfPart : CommAfter (A := heckePointOfPart c hc m)
    (C := heckePointOfPart c hc m') (q := a.map) (map_points_eq a ha) a.torsor
      (targetMapOfPart c hc m m' a ha b hb h)
        (Q.torsor.pullbackFst (X ◁ (algSpec k).map m.map.op)) :=
  .intro (heckePointOfPart_modification c hc m')
    (comp_eq_comp_of_heq (targetMapOfPart_hom c hc m m' a ha b hb h) rfl rfl rfl rfl
      .rfl .rfl .rfl .rfl)
    (comp_eq_comp_of_heq (offMapOfPart_naturality c hc m m' a ha b hb h (map_points_eq a ha))
      rfl rfl rfl rfl .rfl .rfl .rfl .rfl)
    (heckePointOfPart_modification c hc m)

/-- Maps of pairs are maps of modifications. -/
def heckeMapOfPart : heckePointOfPart c hc m ⟶ heckePointOfPart c hc m' :=
  heckeHomOfCommAfter (A := heckePointOfPart c hc m) (C := heckePointOfPart c hc m') a.map
    (map_points_eq a ha) a.torsor (targetMapOfPart c hc m m' a ha b hb h)
      (.ofPullback Q.torsor (X ◁ (algSpec k).map m.map.op))
        (commAfter_targetMapOfPart c hc m m' a ha b hb h)

theorem heckeMapOfPart_target : (heckeMapOfPart c hc m m' a ha b hb h).target.hom ≫
    Q.torsor.pullbackFst (X ◁ (algSpec k).map m.map.op) =
      Q'.torsor.pullbackFst (X ◁ (algSpec k).map m'.map.op) ≫ b.torsor.hom :=
  comp_eq_comp_of_heq (targetMapOfPart_hom c hc m m' a ha b hb h) rfl rfl rfl rfl
    .rfl .rfl .rfl .rfl

/-- Maps of modifications are determined by the maps of torsors after a cartesian map. -/
theorem hom_ext_of_target {A D : HeckePoint X G I} {μ μ' : A ⟶ D} {Y : Over (Spec k)}
    {Q : SchemeTorsor G Y} {y : X ⊗ (algSpec k).obj (op A.algebra) ⟶ Y} {z : A.target.tot ⟶ Q.tot}
    (hz : IsPullback z A.target.proj Q.proj y) (h₁ : HeckePoint.Hom.map μ = HeckePoint.Hom.map μ')
    (h₂ : (HeckePoint.Hom.source μ).hom = (HeckePoint.Hom.source μ').hom)
    (h₃ : (HeckePoint.Hom.target μ).hom ≫ z = (HeckePoint.Hom.target μ').hom ≫ z) : μ = μ' :=
  HeckePoint.Hom.ext h₁ h₂ (hz.hom_ext h₃ ((HeckePoint.Hom.target μ).isPullback.w.trans
    ((congrArg (fun q : A.algebra ⟶ D.algebra => D.target.proj ≫ X ◁ (algSpec k).map q.op) h₁).trans
      (HeckePoint.Hom.target μ').isPullback.w.symm)))

/-- Maps from the modification of a pair are determined by the maps of the bundles. -/
theorem heckePointOfPart_hom_ext {D : HeckePoint X G I} {μ μ' : heckePointOfPart c hc m ⟶ D}
    (h₁ : HeckePoint.Hom.map μ = HeckePoint.Hom.map μ')
    (h₂ : (HeckePoint.Hom.source μ).hom = (HeckePoint.Hom.source μ').hom)
    (h₃ : (HeckePoint.Hom.target μ).hom ≫ Q.torsor.pullbackFst (X ◁ (algSpec k).map m.map.op) =
      (HeckePoint.Hom.target μ').hom ≫ Q.torsor.pullbackFst (X ◁ (algSpec k).map m.map.op)) :
    μ = μ' :=
  hom_ext_of_target (A := heckePointOfPart c hc m) (Q.torsor.isPullback_pullbackFst _) h₁ h₂
    (comp_eq_comp_of_heq h₃ rfl rfl rfl rfl .rfl .rfl .rfl .rfl)

/-- The map of modified torsors of a composite. -/
theorem comp_target_hom_comp {A C D : HeckePoint X G I} {μ : A ⟶ C} {ν : C ⟶ D} {ξ : A ⟶ D}
    {Z Z' Z'' : Over (Spec k)} {z : A.target.tot ⟶ Z} {z' : C.target.tot ⟶ Z'}
    {z'' : D.target.tot ⟶ Z''} {b : Z' ⟶ Z} {b' : Z'' ⟶ Z'} {b'' : Z'' ⟶ Z}
    (hμ : (HeckePoint.Hom.target μ).hom ≫ z = z' ≫ b)
    (hν : (HeckePoint.Hom.target ν).hom ≫ z' = z'' ≫ b')
    (hξ : (HeckePoint.Hom.target ξ).hom ≫ z = z'' ≫ b'') (hb : b'' = b' ≫ b) :
    (HeckePoint.Hom.target ξ).hom ≫ z = (HeckePoint.Hom.target (μ ≫ ν)).hom ≫ z := by
  have h : (HeckePoint.Hom.target (μ ≫ ν)).hom =
      (HeckePoint.Hom.target ν).hom ≫ (HeckePoint.Hom.target μ).hom := rfl
  rw [h, hξ, hb, Category.assoc, hμ, reassoc_of% hν]

/-- Maps of pairs commute with the isomorphisms of the restrictions. -/
theorem map_comp_inv {T B : ClassicalPrestack k} {τ : T.toBasedCategory ⥤ᵇ B.toBasedCategory}
    {y y' : (fiberProduct τ τ).obj} (φ : y ⟶ y') :
    τ.map φ.snd ≫ y'.iso.inv = y.iso.inv ≫ τ.map φ.fst :=
  (Iso.comp_inv_eq _).2 (((Iso.eq_inv_comp _).2 φ.w.symm).trans (Category.assoc _ _ _).symm)

/-- The structure of an `S`-algebra of a bundle with a map to `S`. -/
def partBase (y : ((bunStack X G).prod (.ofFunctor (coyoneda.obj (op S)))).obj) :
    S ⟶ y.fst.algebra :=
  y.snd.2 ≫ y.iso.inv

omit [IsSeparated X.hom] in
theorem partBase_comp_map
    {y y' : ((bunStack X G).prod (.ofFunctor (coyoneda.obj (op S)))).obj} (φ : y ⟶ y') :
    partBase y ≫ φ.fst.map = partBase y' := by
  have h : y.snd.2 ≫ φ.snd.1 = y'.snd.2 := φ.snd.2
  have h' : y.iso.inv ≫ φ.fst.map = φ.snd.1 ≫ y'.iso.inv :=
    (Iso.inv_comp_eq _).2 (((Iso.eq_comp_inv _).2 φ.w).trans (Category.assoc _ _ _))
  rw [partBase, Category.assoc, h', reassoc_of% h, partBase]

/-- The isomorphism of the restrictions of a pair. -/
def partInv (y : (fiberProduct (restrictBundles p G v) (restrictBundles p G v)).obj) :
    PartialBundle.restriction (p := p) v y.snd.fst (partBase y.snd) ⟶
      PartialBundle.restriction v y.fst.fst (partBase y.fst) :=
  y.iso.inv

section

variable {y y' : (fiberProduct (restrictBundles p G v) (restrictBundles p G v)).obj} (φ : y ⟶ y')

omit [IsSeparated X.hom] in
theorem partBase_comp_map_fst : partBase y.fst ≫ φ.fst.fst.map = partBase y'.fst :=
  partBase_comp_map φ.fst

omit [IsSeparated X.hom] in
theorem partBase_comp_map_snd : partBase y.snd ≫ φ.snd.fst.map = partBase y'.snd :=
  partBase_comp_map φ.snd

omit [IsSeparated X.hom] in
theorem restrictionMap_comp_partInv :
    PartialBundle.restrictionMap v φ.snd.fst (partBase_comp_map_snd φ) ≫ partInv y' =
      partInv y ≫ PartialBundle.restrictionMap v φ.fst.fst (partBase_comp_map_fst φ) :=
  comp_eq_comp_of_category_heq (map_comp_inv φ) rfl .rfl .rfl .rfl .rfl .rfl .rfl .rfl .rfl .rfl

/-- A map of pairs as one of modifications. -/
def heckeMapOfPair : heckePointOfPart c hc (partInv y) ⟶ heckePointOfPart c hc (partInv y') :=
  heckeMapOfPart c hc (partInv y) (partInv y') φ.fst.fst (partBase_comp_map_fst φ)
    φ.snd.fst (partBase_comp_map_snd φ) (restrictionMap_comp_partInv φ)

theorem heckeMapOfPair_target : (HeckePoint.Hom.target (heckeMapOfPair c hc φ)).hom ≫
    y.snd.fst.torsor.pullbackFst (X ◁ (algSpec k).map (partInv y).map.op) =
      CategoryStruct.comp (X := (heckePointOfPart c hc (partInv y')).target.tot)
        (y'.snd.fst.torsor.pullbackFst (X ◁ (algSpec k).map (partInv y').map.op))
          φ.snd.fst.torsor.hom :=
  comp_eq_comp_of_heq (heckeMapOfPart_target c hc (partInv y) (partInv y') φ.fst.fst
    (partBase_comp_map_fst φ) φ.snd.fst (partBase_comp_map_snd φ) (restrictionMap_comp_partInv φ))
      rfl rfl rfl rfl .rfl .rfl .rfl .rfl

end

variable (G) in
/-- The functor of modifications. -/
def partModificationsFunctor : (fiberProduct (restrictBundles p G v)
    (restrictBundles p G v)).obj ⥤ HeckePoint X G I where
  obj y := heckePointOfPart c hc (partInv y)
  map φ := heckeMapOfPair c hc φ
  map_id _ := heckePointOfPart_hom_ext c hc _ rfl rfl
    ((heckeMapOfPart_target c hc _ _ _ _ _ _ _).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm))
  map_comp φ ψ := heckePointOfPart_hom_ext c hc _ rfl rfl
    (comp_target_hom_comp (heckeMapOfPair_target c hc φ) (heckeMapOfPair_target c hc ψ)
      (heckeMapOfPair_target c hc (φ ≫ ψ)) rfl)

variable (G) in
/-- **Pairs of bundles that agree on the part are modifications** at the points. -/
def partModifications : (fiberProduct (restrictBundles p G v)
    (restrictBundles p G v)).toBasedCategory ⥤ᵇ (heckeStack X G I).toBasedCategory where
  toFunctor := partModificationsFunctor G c hc
  w := rfl

/-- The second bundle goes to the modified one. -/
def toModified : Q ⟶ (heckeModified X G I).obj (heckePointOfPart c hc m) :=
  (⟨m.map, .ofPullback Q.torsor _⟩ : BunPoint.Hom Q ⟨P.algebra, _⟩)

theorem toModified_naturality : b ≫ toModified c hc m' =
    toModified c hc m ≫ (heckeModified X G I).map (heckeMapOfPart c hc m m' a ha b hb h) :=
  BunPoint.Hom.ext (congrArg (fun z => z.map) h) (heckeMapOfPart_target c hc m m' a ha b hb h).symm

/-- The second bundle of a pair goes to the modified one. -/
def toModifiedPair (y : (fiberProduct (restrictBundles p G v) (restrictBundles p G v)).obj) :
    ((fiberProductSnd (restrictBundles p G v) (restrictBundles p G v)).comp
      (fiberProductFst _ _)).obj y ⟶
        ((partModifications G c hc).comp (heckeModified X G I)).obj y :=
  toModified c hc (partInv y)

theorem toModifiedPair_naturality {y y' : (fiberProduct (restrictBundles p G v)
    (restrictBundles p G v)).obj} (φ : y ⟶ y') :
    ((fiberProductSnd (restrictBundles p G v) (restrictBundles p G v)).comp
      (fiberProductFst _ _)).map φ ≫ toModifiedPair c hc y' =
        toModifiedPair c hc y ≫ ((partModifications G c hc).comp (heckeModified X G I)).map φ :=
  comp_eq_comp_of_category_heq (toModified_naturality c hc (partInv y) (partInv y') φ.fst.fst
    (partBase_comp_map_fst φ) φ.snd.fst (partBase_comp_map_snd φ) (restrictionMap_comp_partInv φ))
      rfl .rfl .rfl .rfl .rfl .rfl .rfl .rfl .rfl .rfl

variable (G) in
/-- The modified bundle of a pair is the second one. -/
def partModificationsModified : (partModifications G c hc).comp (heckeModified X G I) ⟶
    (fiberProductSnd (restrictBundles p G v) (restrictBundles p G v)).comp (fiberProductFst _ _) :=
  CoarseFunctor.invTransformation {
    app := toModifiedPair c hc
    naturality _ _ φ := toModifiedPair_naturality c hc φ
    isHomLift' y := by
      let R : CommAlgCat.{u} k := y.fst.fst.algebra
      have h₀ : (partialBundles p G).p.IsHomLift (𝟙 R) y.iso.hom := y.isHomLift
      have h := IsHomLift.lift_id_inv (partialBundles p G).p R y.iso
      exact IsHomLift.of_fac' (bunStack X G).p (𝟙 R) _
        (IsHomLift.domain_eq (partialBundles p G).p (𝟙 R) y.iso.inv)
        (IsHomLift.codomain_eq (partialBundles p G).p (𝟙 R) y.iso.inv)
        (IsHomLift.fac' (partialBundles p G).p (𝟙 R) y.iso.inv) }

end Off

end SatakeTheory.MainEquivalence

end
