/-
Central points of a group act on torsors and on local systems.
-/
import Canon.ClassicalLanglands.ConnectionFamily
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Equivariant

/-!
# Translation of torsors by central points

A point `z` of a group `G` that commutes with all other points acts on every `G`-torsor by
`p ↦ p z`, compatibly with the action of `G`.  For a local system over `R` and a central point of
`G` over `R` this is an automorphism of the local system over the identity of `R`.

## Main definitions

* `AlgebraicGeometry.SchemeTorsor.IsCentralPoint`: points that commute with all points
* `AlgebraicGeometry.SchemeTorsor.translateBy`: translation of a torsor by a central point
* `ClassicalLanglands.LocalSystemPoint.translate`: translation of a local system
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open scoped MonObj

namespace AlgebraicGeometry.SchemeTorsor

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] {S S' Y Y' : Over B}

/-- A point of a group is central if it commutes with all points over it. -/
def IsCentralPoint (z : S ⟶ G) : Prop :=
  ∀ ⦃T : Over B⦄ (t : T ⟶ S) (g : T ⟶ G), (t ≫ z) * g = g * (t ≫ z)

theorem IsCentralPoint.comp {z : S ⟶ G} (hz : IsCentralPoint z) (f : S' ⟶ S) :
    IsCentralPoint (f ≫ z) := fun T t g => by
  rw [← Category.assoc]
  exact hz (t ≫ f) g

/-- Translation of a torsor by a central point of the group over its base. -/
def translateBy (P : SchemeTorsor G Y) {z : Y ⟶ G} (hz : IsCentralPoint z) : P ⟶ P where
  hom := lift (𝟙 _) (P.proj ≫ z) ≫ P.act
  hom_proj := by rw [Category.assoc, P.act_proj, lift_fst_assoc, Category.id_comp]
  act_hom := by
    have h₁ : P.act ≫ lift (𝟙 _) (P.proj ≫ z) ≫ P.act =
        lift (fst _ _) (snd _ _ * (fst _ _ ≫ P.proj ≫ z)) ≫ P.act := by
      rw [P.action.act_mul, comp_lift_assoc, Category.comp_id, reassoc_of% P.act_proj, lift_fst_snd,
        Category.id_comp]
    have h₂ : lift (fst P.tot G ≫ lift (𝟙 _) (P.proj ≫ z) ≫ P.act) (snd _ _) ≫ P.act =
        lift (fst _ _) ((fst _ _ ≫ P.proj ≫ z) * snd _ _) ≫ P.act := by
      rw [P.action.act_mul, comp_lift_assoc, Category.comp_id]
    rw [h₁, h₂, ← Category.assoc (fst _ _), hz]

/-- Equivariant maps over a map of the bases commute with translation. -/
@[reassoc]
theorem comp_translateBy {P : SchemeTorsor G Y} {Q : SchemeTorsor G Y'} {f : Y' ⟶ Y}
    {q : Q.tot ⟶ P.tot} (hq : q ≫ P.proj = Q.proj ≫ f)
    (ha : Q.act ≫ q = lift (fst _ _ ≫ q) (snd _ _) ≫ P.act) {z : Y ⟶ G} (hz : IsCentralPoint z)
    {z' : Y' ⟶ G} (hz' : IsCentralPoint z') (h : z' = f ≫ z) :
    q ≫ (P.translateBy hz).hom = (Q.translateBy hz').hom ≫ q := by
  subst h
  simp only [translateBy, Category.assoc, ha, comp_lift_assoc, lift_fst_assoc, lift_snd,
    Category.comp_id, Category.id_comp, reassoc_of% hq]

/-- Translation by a product. -/
theorem translateBy_mul (P : SchemeTorsor G Y) {z w v : Y ⟶ G} (hz : IsCentralPoint z)
    (hw : IsCentralPoint w) (hv : IsCentralPoint v) (h : v = z * w) :
    P.translateBy hv = P.translateBy hz ≫ P.translateBy hw := by
  subst h
  refine SchemeTorsor.hom_ext ?_
  rw [comp_hom]
  simp only [translateBy, Category.assoc, comp_lift_assoc, Category.comp_id, reassoc_of% P.act_proj,
    lift_fst_assoc, MonObj.comp_mul, P.action.act_mul, Category.id_comp]

/-- Translation by the unit. -/
theorem translateBy_one (P : SchemeTorsor G Y) {z : Y ⟶ G} (hz : IsCentralPoint z) (h : z = 1) :
    P.translateBy hz = 𝟙 P := by
  subst h
  refine SchemeTorsor.hom_ext ?_
  simp only [translateBy, MonObj.comp_one, P.action.act_one_point, id_hom]

/-- The inverse image of a translation is the translation of the inverse image. -/
theorem pulledBack_hom_eq_translateBy {P : SchemeTorsor G Y} {f : Y ⟶ Y} (m : MapOver f P P)
    {z : Y ⟶ G} (hz : IsCentralPoint z) (hm : m.hom = (P.translateBy hz).hom) {p : Y' ⟶ Y}
    {g : Y' ⟶ Y'} (hg : g = 𝟙 Y') (w : g ≫ p = p ≫ f) {z' : Y' ⟶ G} (hz' : IsCentralPoint z')
    (h : z' = p ≫ z) : (m.pulledBack p p g w).hom = ((P.pullback p).translateBy hz').hom := by
  refine (P.isPullback_pullbackFst p).hom_ext ?_ ?_
  · rw [MapOver.pulledBack_fst, hm,
      comp_translateBy (P.pullbackFst_proj p) (P.act_pullbackFst p) hz hz' h]
  · rw [MapOver.pulledBack_proj, hg, Category.comp_id, Hom.hom_proj]

/-- Translations commute with isomorphisms of two inverse images if the central point has the same
inverse images. -/
theorem commutes_translateBy {P : SchemeTorsor G Y} {f : Y ⟶ Y} (m : MapOver f P P)
    {z : Y ⟶ G} (hz : IsCentralPoint z) (hm : m.hom = (P.translateBy hz).hom) {p₂ p₁ : Y' ⟶ Y}
    {g : Y' ⟶ Y'} (hg : g = 𝟙 Y') (w₂ : g ≫ p₂ = p₂ ≫ f) (w₁ : g ≫ p₁ = p₁ ≫ f)
    (h : p₂ ≫ z = p₁ ≫ z) (e : P.pullback p₂ ≅ P.pullback p₁) : m.Commutes g w₂ w₁ e e := by
  rw [MapOver.Commutes, pulledBack_hom_eq_translateBy m hz hm hg w₁ (hz.comp p₁) rfl,
    pulledBack_hom_eq_translateBy m hz hm hg w₂ (hz.comp p₂) rfl]
  exact comp_translateBy (f := 𝟙 _) (by rw [Hom.hom_proj, Category.comp_id]) e.hom.act_hom _ _
    (by rw [h, Category.id_comp])

end AlgebraicGeometry.SchemeTorsor

namespace ClassicalLanglands.LocalSystemPoint

open AlgebraicGeometry.SchemeTorsor AlgebraicGeometry.Scheme.diagonalNeighbourhood

variable {k : CommRingCat.{u}} {X G : Over (Spec k)} [GrpObj G] [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom]

/-- Translation of a local system over `R` by a central point of the group over `R`. -/
def translate (A : LocalSystemPoint X G) {z : (algSpec k).obj (op A.toBunPoint.algebra) ⟶ G}
    (hz : IsCentralPoint z) : A ⟶ A where
  toBunHom :=
    { map := 𝟙 _
      torsor :=
        { hom := (A.toBunPoint.torsor.translateBy (hz.comp (snd X _))).hom
          isPullback := isPullback_of_equivariant _ (by simp) (Hom.act_hom _)
          act_hom := Hom.act_hom _ } }
  comm := commutes_translateBy _ (hz.comp (snd X _)) rfl (by simp) _ _ (by simp) _

/-- Translation is natural. -/
@[reassoc]
theorem translate_comp {A C : LocalSystemPoint X G} (m : A ⟶ C)
    {z : (algSpec k).obj (op A.toBunPoint.algebra) ⟶ G} (hz : IsCentralPoint z)
    {z' : (algSpec k).obj (op C.toBunPoint.algebra) ⟶ G} (hz' : IsCentralPoint z')
    (h : z' = (algSpec k).map m.toBunHom.map.op ≫ z) :
    A.translate hz ≫ m = m ≫ C.translate hz' := by
  refine Hom.ext (BunPoint.Hom.ext ((Category.id_comp _).trans (Category.comp_id _).symm) ?_)
  exact comp_translateBy m.toBunHom.torsor.isPullback.w m.toBunHom.torsor.act_hom
    (hz.comp (snd X _)) (hz'.comp (snd X _)) (by rw [h, whiskerLeft_snd_assoc])

/-- Translation by a product. -/
theorem translate_mul (A : LocalSystemPoint X G)
    {z w v : (algSpec k).obj (op A.toBunPoint.algebra) ⟶ G} (hz : IsCentralPoint z)
    (hw : IsCentralPoint w) (hv : IsCentralPoint v) (h : v = w * z) :
    A.translate hv = A.translate hz ≫ A.translate hw := by
  have h' := SchemeTorsor.translateBy_mul A.toBunPoint.torsor (hw.comp (snd X _))
    (hz.comp (snd X _)) (hv.comp (snd X _)) (by rw [h, MonObj.comp_mul])
  exact Hom.ext (BunPoint.Hom.ext (Category.comp_id (𝟙 A.toBunPoint.algebra)).symm
    ((congrArg SchemeTorsor.Hom.hom h').trans (comp_hom _ _)))

/-- Translation by the unit. -/
theorem translate_one (A : LocalSystemPoint X G)
    {z : (algSpec k).obj (op A.toBunPoint.algebra) ⟶ G} (hz : IsCentralPoint z) (h : z = 1) :
    A.translate hz = 𝟙 A := by
  refine Hom.ext (BunPoint.Hom.ext rfl ?_)
  exact congrArg SchemeTorsor.Hom.hom (SchemeTorsor.translateBy_one A.toBunPoint.torsor
    (hz.comp (snd X _)) (by rw [h, MonObj.comp_one]))

end ClassicalLanglands.LocalSystemPoint
