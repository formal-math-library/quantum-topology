import Canon.ClassicalLanglands.ConnectionFamily
import Canon.Lemmas.MainEquivalence.Push.EquivariantMaps

/-!
# Maps of torsors along a family of homomorphisms

Let `c` be a family of homomorphisms `G → G'` parametrised by `S`, and `E` a torsor under `G` on a
scheme `Y'` over `S`.  A map of `E` to a torsor under `G'` is equivariant along `c` if at each point
it is equivariant along the member at the image of the point in `S`.  Such maps over the identity
of `Y'` are universal.

## Main definitions

* `AlgebraicGeometry.SchemeTorsor.IsHomFamily`: families of homomorphisms.
* `AlgebraicGeometry.SchemeTorsor.FamilyMap`: maps of torsors equivariant along a family.

## Main results

* `AlgebraicGeometry.SchemeTorsor.FamilyMap.existsUnique_desc`: the universal property.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open scoped MonObj

namespace AlgebraicGeometry.SchemeTorsor

variable {B : Scheme.{u}} {G G' S : Over B} [GrpObj G] [GrpObj G']

/-- A map `S × G → G'` is a family of homomorphisms parametrised by `S`. -/
def IsHomFamily (c : S ⊗ G ⟶ G') : Prop :=
  ∀ {V : Over B} (y : V ⟶ S) (g h : V ⟶ G), lift y (g * h) ≫ c = (lift y g ≫ c) * (lift y h ≫ c)

/-- A family of homomorphisms sends the unit to the unit. -/
theorem IsHomFamily.lift_one {c : S ⊗ G ⟶ G'} (hc : IsHomFamily c) {V : Over B} (y : V ⟶ S) :
    lift y 1 ≫ c = 1 := by
  have h := hc y 1 1
  rw [mul_one] at h
  exact mul_eq_left.1 h.symm

variable {Y Y' : Over B}

/-- A map from a torsor under `G` to one under `G'`, over a map `q` of their bases, that is
equivariant along a family `c` of homomorphisms. -/
structure FamilyMap (c : S ⊗ G ⟶ G') (r : Y' ⟶ S) (q : Y' ⟶ Y) (E : SchemeTorsor G Y')
    (F : SchemeTorsor G' Y) where
  /-- The map of total spaces. -/
  hom : E.tot ⟶ F.tot
  /-- It lies over `q`. -/
  hom_proj : hom ≫ F.proj = E.proj ≫ q
  /-- It is equivariant. -/
  lift_hom : ∀ {V : Over B} (x : V ⟶ E.tot) (g : V ⟶ G),
    lift x g ≫ E.act ≫ hom = lift (x ≫ hom) (lift (x ≫ E.proj ≫ r) g ≫ c) ≫ F.act

namespace FamilyMap

variable {c : S ⊗ G ⟶ G'} {r : Y' ⟶ S} {E : SchemeTorsor G Y'} {T : SchemeTorsor G' Y'}
  {F : SchemeTorsor G' Y} {q : Y' ⟶ Y}

/-- Such a map is equivariant along a cocycle. -/
theorem act_hom (t : FamilyMap c r q E F) : E.act ≫ t.hom = lift (fst E.tot G ≫ t.hom)
    (lift (fst E.tot G ≫ E.proj ≫ r) (snd E.tot G) ≫ c) ≫ F.act := by
  simpa using t.lift_hom (fst E.tot G) (snd E.tot G)

/-- **Maps out of the torsor induced along a family of homomorphisms.** -/
theorem existsUnique_desc (t : FamilyMap c r (𝟙 Y') E T) (h : FamilyMap c r q E F) :
    ∃! θ : T.tot ⟶ F.tot, t.hom ≫ θ = h.hom ∧ θ ≫ F.proj = T.proj ≫ q ∧
      T.act ≫ θ = lift (fst T.tot G' ≫ θ) (snd T.tot G') ≫ F.act :=
  existsUnique_desc_of_equivariant (t.hom_proj.trans (Category.comp_id _)) t.act_hom h.hom_proj
    h.act_hom

/-- Equivariant maps that agree on the torsor a map comes from agree. -/
theorem hom_ext (t : FamilyMap c r (𝟙 Y') E T) {m m' : MapOver q T F}
    (h : t.hom ≫ m.hom = t.hom ≫ m'.hom) : m = m' := by
  let n : FamilyMap c r q E F :=
    { hom := t.hom ≫ m'.hom
      hom_proj := by rw [Category.assoc, m'.isPullback.w, reassoc_of% t.hom_proj]
      lift_hom := fun x g => by
        rw [reassoc_of% t.lift_hom x g, m'.act_hom, comp_lift_assoc, lift_fst_assoc, lift_snd,
          Category.assoc] }
  refine MapOver.ext ((t.existsUnique_desc n).unique ⟨h, m.isPullback.w, m.act_hom⟩
    ⟨rfl, m'.isPullback.w, m'.act_hom⟩)

/-- **The map out of an induced torsor**, as a map of torsors. -/
theorem exists_mapOver (t : FamilyMap c r (𝟙 Y') E T) (h : FamilyMap c r q E F) :
    ∃ m : MapOver q T F, t.hom ≫ m.hom = h.hom :=
  (existsUnique_mapOver_of_equivariant (t.hom_proj.trans (Category.comp_id _)) t.act_hom h.hom_proj
    h.act_hom).exists

variable {N N' : Over B}

/-- The map induced on inverse images. -/
def lift (t : FamilyMap c r q E F) {f' : N' ⟶ Y'} {f : N ⟶ Y} {E' : SchemeTorsor G N'}
    {F' : SchemeTorsor G' N} (m' : MapOver f' E' E) (m : MapOver f F' F) (g : N' ⟶ N)
    (w : g ≫ f = f' ≫ q) : FamilyMap c (f' ≫ r) g E' F' where
  hom := m.isPullback.lift (m'.hom ≫ t.hom) (E'.proj ≫ g) (by
    rw [Category.assoc, t.hom_proj, reassoc_of% m'.isPullback.w, Category.assoc, w])
  hom_proj := m.isPullback.lift_snd _ _ _
  lift_hom x y := by
    apply m.isPullback.hom_ext
    · simp only [Category.assoc, IsPullback.lift_fst, m.act_hom, reassoc_of% m'.act_hom,
        comp_lift_assoc, CartesianMonoidalCategory.lift_fst_assoc,
        CartesianMonoidalCategory.lift_snd]
      have h := t.lift_hom (x ≫ m'.hom) y
      simpa [reassoc_of% m'.isPullback.w] using h
    · simp only [Category.assoc, IsPullback.lift_snd, F'.act_proj, reassoc_of% E'.act_proj,
        CartesianMonoidalCategory.lift_fst_assoc]

end FamilyMap

end AlgebraicGeometry.SchemeTorsor

end
