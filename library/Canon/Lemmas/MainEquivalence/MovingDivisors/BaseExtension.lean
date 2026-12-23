import Canon.Lemmas.CategoryTheory.CompHEq
import Canon.MainEquivalence.PartialBundles

/-!
# Bundles on the inverse image of a family

Let `S ⟶ R` be a map of algebras, `U` a family over `S` and `U'` its inverse image over `R`. Bundles
on `U'` over `R`-algebras are bundles on `U` over these algebras, with the same restrictions of
bundles on a curve.

## Main definitions

* `MainEquivalence.extendBase`: bundles on the inverse image, as bundles on the family.
* `MainEquivalence.PartialBundle.extendRestriction`: the restrictions of a bundle agree.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite Limits
open ClassicalLanglands DerivedGeometry
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace MainEquivalence

/-- Restrictions of maps of torsors do not change along equalities. -/
theorem restrict_hom_heq {B : Scheme.{u}} {G : Over B} [GrpObj G] {Y Y' U U' Z Z' V V' : Over B}
    {P : SchemeTorsor G Y} {P' : SchemeTorsor G Y'} {Q : SchemeTorsor G Z} {Q' : SchemeTorsor G Z'}
    {f : Y' ⟶ Y} {e : MapOver f P' P} {j : U ⟶ Y} {j' : U' ⟶ Y'} {i : U' ⟶ U} (w : i ≫ j = j' ≫ f)
    {g : Z' ⟶ Z} {t : MapOver g Q' Q} {l : V ⟶ Z} {l' : V' ⟶ Z'} {h : V' ⟶ V} (w' : h ≫ l = l' ≫ g)
    (hY : Y = Z) (hY' : Y' = Z') (hU : U = V) (hU' : U' = V') (hP : HEq P Q) (hP' : HEq P' Q')
    (hf : HEq f g) (he : HEq e t) (hj : HEq j l) (hj' : HEq j' l') (hi : HEq i h) :
    HEq (e.restrict i w).hom (t.restrict h w').hom := by
  subst hY hY' hU hU'
  obtain rfl := eq_of_heq hP
  obtain rfl := eq_of_heq hP'
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq he
  obtain rfl := eq_of_heq hj
  obtain rfl := eq_of_heq hj'
  obtain rfl := eq_of_heq hi
  rfl

variable {k : CommRingCat.{u}} {S R : CommAlgCat.{u} k} {f : S ⟶ R} {U U' : Over (Spec k)}
  {p : U ⟶ (algSpec k).obj (op S)} {p' : U' ⟶ (algSpec k).obj (op R)} {q : U' ⟶ U}
  (hq : IsPullback q p' p ((algSpec k).map f.op)) {G : Over (Spec k)} [GrpObj G]

/-- Inverse images of the inverse image of a family. -/
def familyPullbackLift {A : CommAlgCat.{u} k} (g : R ⟶ A) :
    familyPullback p (f ≫ g) ⟶ familyPullback p' g :=
  pullback.lift (hq.lift (pullback.fst _ _) (pullback.snd _ _ ≫ (algSpec k).map g.op) (by
    rw [pullback.condition, Category.assoc, ← Functor.map_comp, ← op_comp])) (pullback.snd _ _)
    (hq.lift_snd _ _ _)

@[reassoc]
theorem familyPullbackLift_fst {A : CommAlgCat.{u} k} (g : R ⟶ A) :
    familyPullbackLift hq g ≫ pullback.fst _ _ ≫ q = pullback.fst _ _ :=
  (pullback.lift_fst_assoc _ _ _ _).trans (hq.lift_fst _ _ _)

@[reassoc (attr := simp)]
theorem familyPullbackLift_snd {A : CommAlgCat.{u} k} (g : R ⟶ A) :
    familyPullbackLift hq g ≫ pullback.snd _ _ = pullback.snd _ _ :=
  pullback.lift_snd _ _ _

include hq in
theorem familyPullback_hom_ext' {A : CommAlgCat.{u} k} {g : R ⟶ A} {W : Over (Spec k)}
    {a b : W ⟶ familyPullback p' g}
    (h : a ≫ pullback.fst p' _ ≫ q = b ≫ pullback.fst p' _ ≫ q)
    (h' : a ≫ pullback.snd _ _ = b ≫ pullback.snd _ _) : a = b :=
  familyPullback_hom_ext (hq.hom_ext (by simpa using h) (by
    rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% h'])) h'

theorem familyPullbackLift_map {A B : CommAlgCat.{u} k} {g : R ⟶ A} {g' : R ⟶ B} (m : A ⟶ B)
    (hm : g ≫ m = g') (hm' : (f ≫ g) ≫ m = f ≫ g') :
    familyPullbackMap p m hm' ≫ familyPullbackLift hq g =
      familyPullbackLift hq g' ≫ familyPullbackMap p' m hm := by
  apply familyPullback_hom_ext' hq
  · rw [Category.assoc, familyPullbackLift_fst, familyPullbackMap_fst, Category.assoc,
      familyPullbackMap_fst_assoc, familyPullbackLift_fst]
  · rw [Category.assoc, familyPullbackLift_snd, familyPullbackMap_snd, Category.assoc,
      familyPullbackMap_snd, familyPullbackLift_snd_assoc]

namespace PartialBundle

/-- A bundle on the inverse image of a family is one on the family. -/
def extend (A : PartialBundle p' G) : PartialBundle p G :=
  ⟨A.algebra, f ≫ A.base, A.torsor.pullback (familyPullbackLift hq A.base)⟩

variable {A B C : PartialBundle p' G}

theorem extend_base_map (m : A ⟶ B) : (f ≫ A.base) ≫ m.map = f ≫ B.base :=
  (Category.assoc _ _ _).trans (congrArg (f ≫ ·) m.base_map)

/-- Their maps of bundles. -/
def extendTorsor (m : A ⟶ B) : MapOver (familyPullbackMap p m.map (extend_base_map (f := f) m))
    (B.torsor.pullback (familyPullbackLift hq B.base))
      (A.torsor.pullback (familyPullbackLift hq A.base)) :=
  m.torsor.restrict _ (familyPullbackLift_map hq m.map m.base_map (extend_base_map m))

theorem extendTorsor_hom_fst (m : A ⟶ B) : (extendTorsor hq m).hom ≫
    A.torsor.pullbackFst (familyPullbackLift hq A.base) =
      B.torsor.pullbackFst (familyPullbackLift hq B.base) ≫ m.torsor.hom :=
  MapOver.restrict_hom_fst _ _ (familyPullbackLift_map hq m.map m.base_map (extend_base_map m))

theorem extendTorsor_id : (extendTorsor hq (𝟙 A)).hom = 𝟙 _ := by
  refine (A.torsor.isPullback_pullbackFst _).hom_ext ?_ ?_
  · exact (extendTorsor_hom_fst hq (𝟙 A)).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  · refine (extendTorsor hq (𝟙 A)).isPullback.w.trans ?_
    exact (congrArg (_ ≫ ·) (familyPullbackMap_id p _)).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm)

theorem extendTorsor_comp (m : A ⟶ B) (n : B ⟶ C) :
    (extendTorsor hq (m ≫ n)).hom = (extendTorsor hq n).hom ≫ (extendTorsor hq m).hom := by
  refine (A.torsor.isPullback_pullbackFst _).hom_ext ?_ ?_
  · refine (extendTorsor_hom_fst hq (m ≫ n)).trans ?_
    rw [Category.assoc, extendTorsor_hom_fst, ← Category.assoc, extendTorsor_hom_fst,
      Category.assoc]
    rfl
  · have h := familyPullbackMap_comp p (extend_base_map (f := f) m) (extend_base_map n)
      (extend_base_map (m ≫ n)) rfl
    refine (extendTorsor hq (m ≫ n)).isPullback.w.trans ?_
    rw [Category.assoc, (extendTorsor hq m).isPullback.w, ← Category.assoc,
      (extendTorsor hq n).isPullback.w, Category.assoc, h]

/-- Maps of bundles on the inverse image of a family. -/
def extendMap (m : A ⟶ B) : A.extend hq ⟶ B.extend hq :=
  ⟨m.map, extend_base_map m, extendTorsor hq m⟩

end PartialBundle

variable (G) in
/-- **Bundles on the inverse image of a family** over `R`-algebras, as bundles on the family. -/
def extendBase : (partialBundles p' G).toBasedCategory ⥤ᵇ (partialBundles p G).toBasedCategory where
  obj := PartialBundle.extend hq
  map := PartialBundle.extendMap hq
  map_id _ := PartialBundle.Hom.ext rfl (PartialBundle.extendTorsor_id hq)
  map_comp m n := PartialBundle.Hom.ext rfl (eq_of_heq
    ((heq_of_eq (PartialBundle.extendTorsor_comp hq m n)).trans (heq_comp rfl rfl rfl .rfl .rfl)))
  w := rfl

/-- The composite of a factorisation with the map through which it factors. -/
theorem comp_hom_of_eq_lift {Y Y' Y'' : Over (Spec k)} {P : SchemeTorsor G Y}
    {Q : SchemeTorsor G Y'} {R : SchemeTorsor G Y''} {f : Y' ⟶ Y} {f' : Y'' ⟶ Y} {g : Y'' ⟶ Y'}
    {e : MapOver f Q P} {e' : MapOver f' R P} {w : g ≫ f = f'} {m : MapOver g R Q}
    (h : m = e.lift e' g w) : m.hom ≫ e.hom = e'.hom := by
  rw [h, MapOver.lift_hom_fst]

/-- The composites of a restriction of a restriction with the maps to the torsors. -/
theorem restrict_restrict_hom_fst {Y Y' V V' W W' : Over (Spec k)} {P : SchemeTorsor G Y}
    {Q : SchemeTorsor G Y'} {f : Y' ⟶ Y} (e : MapOver f Q P) {j : V ⟶ Y} {j' : V' ⟶ Y'}
    {g : V' ⟶ V} (w : g ≫ j = j' ≫ f) {i : W ⟶ V} {i' : W' ⟶ V'} {h : W' ⟶ W}
    (w' : h ≫ i = i' ≫ g) :
    ((e.restrict g w).restrict h w').hom ≫ (P.pullback j).pullbackFst i ≫ P.pullbackFst j =
      ((Q.pullback j').pullbackFst i' ≫ Q.pullbackFst j') ≫ e.hom := by
  rw [MapOver.restrict_hom_fst_assoc, MapOver.restrict_hom_fst, Category.assoc]

section Curve

variable {X : Over (Spec k)} (v : U ⟶ X)

theorem familyPullbackLift_toCurve {A : CommAlgCat.{u} k} (g : R ⟶ A) :
    familyPullbackLift hq g ≫ familyPullbackToCurve (q ≫ v) g =
      familyPullbackToCurve v (f ≫ g) := by
  ext1
  · rw [Category.assoc, familyPullbackToCurve, lift_fst, familyPullbackLift_fst_assoc,
      familyPullbackToCurve, lift_fst]
  · rw [Category.assoc, familyPullbackToCurve, lift_snd, familyPullbackLift_snd,
      familyPullbackToCurve, lift_snd]

theorem familyPullbackMap_id_toCurve {A : CommAlgCat.{u} k} {i h : S ⟶ A} (w : i ≫ 𝟙 A = h) :
    familyPullbackMap p (𝟙 A) w ≫ familyPullbackToCurve v i = familyPullbackToCurve v h := by
  obtain rfl : i = h := (Category.comp_id i).symm.trans w
  rw [familyPullbackMap_id, Category.id_comp]

variable {A B : CommAlgCat.{u} k}

/-- The restriction of a bundle to the inverse image of a family, as a bundle on the family. -/
abbrev extendedTorsor (P : SchemeTorsor G (X ⊗ (algSpec k).obj (op A))) (g : R ⟶ A) :
    SchemeTorsor G (familyPullback p (f ≫ g)) :=
  (P.pullback (familyPullbackToCurve (q ≫ v) g)).pullback (familyPullbackLift hq g)

variable (P : SchemeTorsor G (X ⊗ (algSpec k).obj (op A))) (g : R ⟶ A)
  {Q : SchemeTorsor G (X ⊗ (algSpec k).obj (op B))} {g' : R ⟶ B}

/-- It maps to the bundle. -/
def extendedTorsorFst :
    MapOver (familyPullbackToCurve v (f ≫ g)) (extendedTorsor hq v P g) P :=
  (MapOver.ofPullback (P.pullback (familyPullbackToCurve (q ≫ v) g)) _).compOver
    (.ofPullback P _) (familyPullbackLift_toCurve hq v g)

variable {g} {h : S ⟶ A} (w : f ≫ g = h)

/-- It is the restriction to the family. -/
def toBaseExtension : MapOver (familyPullbackMap p (𝟙 A) ((Category.comp_id _).trans w))
    (P.pullback (familyPullbackToCurve v h)) (extendedTorsor hq v P g) :=
  (extendedTorsorFst hq v P g).lift (.ofPullback P _) _ (familyPullbackMap_id_toCurve v _)

theorem toBaseExtension_hom_fst : (toBaseExtension hq v P w).hom ≫
    (extendedTorsorFst hq v P g).hom = P.pullbackFst (familyPullbackToCurve v h) :=
  comp_hom_of_eq_lift (e' := .ofPullback P _) (w := familyPullbackMap_id_toCurve v _) rfl

variable {P} {m : A ⟶ B} (t : MapOver (X ◁ (algSpec k).map m.op) Q P) (hg : g ≫ m = g')

/-- Maps of bundles give maps of their restrictions. -/
def extendedTorsorMap (hm : (f ≫ g) ≫ m = f ≫ g') : MapOver (familyPullbackMap p m hm)
    (extendedTorsor hq v Q g') (extendedTorsor hq v P g) :=
  (t.restrict _ (familyPullbackMap_toCurve (q ≫ v) m hg)).restrict _
    (familyPullbackLift_map hq m hg hm)

theorem extendedTorsorMap_hom_fst (hm : (f ≫ g) ≫ m = f ≫ g') :
    (extendedTorsorMap hq v t hg hm).hom ≫ (extendedTorsorFst hq v P g).hom =
      (extendedTorsorFst hq v Q g').hom ≫ t.hom :=
  comp_eq_comp_of_heq (restrict_restrict_hom_fst t (familyPullbackMap_toCurve (q ≫ v) m hg)
    (familyPullbackLift_map hq m hg hm)) rfl rfl rfl rfl .rfl .rfl .rfl .rfl

/-- **The restriction to the family is natural.** -/
theorem toBaseExtension_naturality {h' : S ⟶ B} (w' : f ≫ g' = h') (hh : h ≫ m = h')
    (hm : (f ≫ g) ≫ m = f ≫ g') :
    (toBaseExtension hq v Q w').hom ≫ (extendedTorsorMap hq v t hg hm).hom =
      (t.restrict _ (familyPullbackMap_toCurve v m hh)).hom ≫ (toBaseExtension hq v P w).hom := by
  refine (extendedTorsorFst hq v P g).isPullback.hom_ext ?_ ?_
  · rw [Category.assoc, extendedTorsorMap_hom_fst, ← Category.assoc, toBaseExtension_hom_fst,
      Category.assoc, toBaseExtension_hom_fst, MapOver.restrict_hom_fst]
  · have h₁ := familyPullbackMap_comp p hm ((Category.comp_id _).trans w') (m := m) (n := 𝟙 B)
      (l := m) ((Category.assoc _ _ _).trans ((congrArg (f ≫ ·) hg).trans w')) (Category.comp_id m)
    have h₂ := familyPullbackMap_comp p ((Category.comp_id _).trans w) hh (m := 𝟙 A) (n := m)
      (l := m) ((Category.assoc _ _ _).trans ((congrArg (f ≫ ·) hg).trans w')) (Category.id_comp m)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (extendedTorsorMap hq v t hg hm).isPullback.w).trans ((Category.assoc _ _ _).symm.trans ?_))
    refine (congrArg (· ≫ _) (toBaseExtension hq v Q w').isPullback.w).trans
      ((Category.assoc _ _ _).trans ?_)
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (toBaseExtension hq v P w).isPullback.w)).symm
    exact (congrArg (_ ≫ ·) (h₁.trans h₂.symm)).trans (MapOver.restrict_hom_proj_assoc _ _ _ _).symm

namespace PartialBundle

variable (b : BunPoint X G) {g : R ⟶ b.algebra} {h : S ⟶ b.algebra} (w : f ≫ g = h)

/-- The restriction to the inverse image of a family, as a bundle on the family, is the
restriction. -/
def extendRestriction :
    (restriction (p := p') (q ≫ v) b g).extend hq ⟶ restriction (p := p) v b h :=
  ⟨𝟙 b.algebra, (Category.comp_id _).trans w, toBaseExtension hq v b.torsor w⟩

variable {b} {b' : BunPoint X G} (m : b ⟶ b') {g' : R ⟶ b'.algebra} (hg : g ≫ m.map = g')
  {h' : S ⟶ b'.algebra} (w' : f ≫ g' = h') (hh : h ≫ m.map = h')

/-- The map of bundles of a composite. -/
theorem comp_torsor_hom {A B C : PartialBundle p G} (m : A ⟶ B) (n : B ⟶ C) :
    (m ≫ n).torsor.hom = n.torsor.hom ≫ m.torsor.hom := rfl

/-- The map of restrictions, as a map of bundles on the family. -/
theorem extendTorsor_restrictionMap_heq (hm : (f ≫ g) ≫ m.map = f ≫ g') :
    HEq (extendTorsor hq (restrictionMap (p := p') (q ≫ v) m hg)).hom
      (extendedTorsorMap hq v m.torsor hg hm).hom :=
  restrict_hom_heq _ _ rfl rfl rfl rfl .rfl .rfl .rfl .rfl .rfl .rfl .rfl

/-- **It is natural.** -/
theorem extendRestriction_naturality :
    extendMap hq (restrictionMap (p := p') (q ≫ v) m hg) ≫ extendRestriction hq v b' w' =
      extendRestriction hq v b w ≫ restrictionMap v m hh := by
  have hm : (f ≫ g) ≫ m.map = f ≫ g' := (Category.assoc _ _ _).trans (congrArg (f ≫ ·) hg)
  refine Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((comp_torsor_hom _ _).trans (Eq.trans ?_ (comp_torsor_hom _ _).symm))
  exact comp_eq_comp_of_heq (toBaseExtension_naturality hq v w m.torsor hg w' hh hm)
    rfl rfl rfl rfl .rfl (extendTorsor_restrictionMap_heq hq v m hg hm) .rfl .rfl

end PartialBundle

end Curve

end MainEquivalence

end
