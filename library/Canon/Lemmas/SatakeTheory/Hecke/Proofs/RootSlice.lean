import Canon.LanglandsStatement.Hecke.Twist
import Canon.Lemmas.DerivedGeometry.IndProper.AdjointableCalculus
import Canon.Lemmas.LanglandsSpectral.HK.Proofs.FiniteSlice
import Canon.Lemmas.LanglandsSpectral.HK.RootQuotient
import Canon.Lemmas.SatakeTheory.Hecke.Proofs.ModificationSlice

/-!
# The slice of the map over `h'` on the gerbes of roots

At a root `ℓ` of `L` on a bundle `b` and a point `t` of `T` over the same algebra, the slice of
the map over `h'` consists of a pair of roots whose product receives `ℓ`.  The second root of the
pair, on its point of the Hecke stack under `b` and the tuple `x` of `t`, determines the pair: the
slice is the gerbe of roots of the local line over the modifications of `b` at `x`.

## Main definitions

* `SatakeTheory.Hecke.rootedPoint L ℓ t`, `SatakeTheory.Hecke.slicePoint`.
* `SatakeTheory.Hecke.sliceToRoots`: the slice as a gerbe over the modifications.

## Main results

* `SatakeTheory.Hecke.isEquivalence_fiber_sliceToRoots`
* `SatakeTheory.Hecke.isUniversallyLeftAdjointable_sliceMap_heckeGerbeTarget`
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.SchemeTorsor ClassicalLanglands LanglandsStatement LanglandsSpectral
open DerivedGeometry
open LanglandsStatement.rootPairs (fstRoot sndRoot pointIso homFst homSnd)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace SatakeTheory.Hecke

section Elements

variable {k : Type u} [CommRing k] {W : ClassicalPrestack k} {F : CommAlgCat.{u} k ⥤ Type u}

/-- A morphism of elements out of the image of a point transports the element at the point. -/
theorem eq_map_valueAt (H : W.toBasedCategory ⥤ᵇ (ClassicalPrestack.ofFunctor F).toBasedCategory)
    {z : W.obj} {e : F.Elements} (f : H.obj z ⟶ e) :
    e.2 = F.map (eqToHom (H.w_obj z).symm ≫ f.1) (ClassicalPrestack.valueAt H z) := by
  refine f.2.symm.trans ?_
  change F.map f.1 (H.obj z).2 =
    F.map (eqToHom (H.w_obj z).symm ≫ f.1) (F.map (eqToHom (H.w_obj z)) (H.obj z).2)
  rw [← Functor.map_comp_apply, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rfl

/-- An element transported in two steps. -/
theorem map_of_eq {A B C : CommAlgCat.{u} k} {f : A ⟶ B} (g : B ⟶ C) {q : A ⟶ C} {x : F.obj A}
    {y : F.obj B} (hy : y = F.map f x) (hq : q = f ≫ g) : F.map q x = F.map g y := by
  rw [hq, hy, Functor.map_comp_apply]

/-- The image of a point is its element. -/
theorem obj_eq_of_valueAt (H : W.toBasedCategory ⥤ᵇ (ClassicalPrestack.ofFunctor F).toBasedCategory)
    {z : W.obj} {a : F.obj (W.p.obj z)} (ha : ClassicalPrestack.valueAt H z = a) :
    (⟨W.p.obj z, a⟩ : F.Elements) = H.obj z := by
  have key : ∀ (c : F.Elements) {A : CommAlgCat.{u} k} (h : c.1 = A),
      (⟨A, F.map (eqToHom h) c.2⟩ : F.Elements) = c := by
    rintro ⟨B, c⟩ A (rfl : B = A)
    simp
  exact ha ▸ key (H.obj z) (H.w_obj z)

omit [CommRing k] in
/-- An equality of points over one algebra lies over the identity. -/
theorem isHomLift_eqToHom_of_eq {C : Type (u + 1)} [Category.{u} C] {D : Type (u + 1)}
    [Category.{u} D] (p : C ⥤ D) {a b : C} {R : D} (e : a = b) (h : p.obj a = R) :
    p.IsHomLift (𝟙 R) (eqToHom e) := by
  subst e
  exact IsHomLift.id h

omit [CommRing k] in
/-- A morphism followed by a transport, with a transport put in between. -/
theorem comp_eqToHom_eq {C : Type*} [Category* C] {A B B' D E : C} (f : A ⟶ B) {m : B ⟶ B'}
    {h₀ : B = B'} (hm : m = eqToHom h₀) (h₁ : B = E) (h₂ : B' = D) (h₃ : D = E) :
    f ≫ eqToHom h₁ = ((f ≫ m) ≫ eqToHom h₂) ≫ eqToHom h₃ := by
  subst h₀ h₂ h₃ hm
  simp

/-- A map of prestacks with a map of elements along it, as a map of prestacks of elements. -/
def elementsLift {V : ClassicalPrestack k} {Φ : W.obj ⥤ Type u} {Ψ : V.obj ⥤ Type u}
    (H : W.toBasedCategory ⥤ᵇ V.toBasedCategory) (f : ∀ a : Φ.Elements, Ψ.obj (H.obj a.1))
    (hf : ∀ {a b : Φ.Elements} (m : a ⟶ b), Ψ.map (H.map m.1) (f a) = f b) :
    (ClassicalPrestack.elementsPrestack W Φ).toBasedCategory ⥤ᵇ
      (ClassicalPrestack.elementsPrestack V Ψ).toBasedCategory where
  obj a := ⟨H.obj a.1, f a⟩
  map m := CategoryOfElements.homMk _ _ (H.map m.1) (hf m)
  map_id _ := CategoryOfElements.ext _ _ _ (H.map_id _)
  map_comp _ _ := CategoryOfElements.ext _ _ _ (H.map_comp _ _)
  w := congrArg (CategoryOfElements.π Φ ⋙ ·) H.w

end Elements

variable {k : Type u} [Field k] {X G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  [IsSeparated X.hom] {ι : Type u} [Fintype ι] (L : StackLine (bunStack X G))
  {Hl : ClassicalPrestack k} (ρ : StackLine Hl)
  (r : (heckeStack X G ι).toBasedCategory ⥤ᵇ Hl.toBasedCategory)
  {F : CommAlgCat.{u} k ⥤ Type u}
  (g : (ClassicalPrestack.ofFunctor F).toBasedCategory ⥤ᵇ (pointsStack X ι).toBasedCategory)
  (φ : StackLine.Iso ((L.pullback (heckeSource X G ι)).tensor (ρ.pullback r))
    (L.pullback (heckeModified X G ι)))
  (ℓ : SquareRootPoint L) (t : F.obj (BunPoint.algebra ℓ.point))

/-- The bundle under a root. -/
abbrev rootBundle : BunPoint X G := ℓ.point

/-- The point of `T` of an element. -/
abbrev timePoint : (ClassicalPrestack.ofFunctor F).obj :=
  (⟨BunPoint.algebra ℓ.point, t⟩ : F.Elements)

/-- A root with a point of `T` over its algebra. -/
def rootedPoint : ((squareRootGerbe L).prod (ClassicalPrestack.ofFunctor F)).obj where
  fst := ℓ
  snd := timePoint L ℓ t
  iso := Iso.refl _
  isHomLift := IsHomLift.id rfl

/-- The tuple of the point of `T`. -/
def tupleAt : ι → ((algSpec (CommRingCat.of k)).obj (op (rootBundle L ℓ).algebra) ⟶ X) :=
  ClassicalPrestack.valueAt g (timePoint L ℓ t)

/-- The roots of the local line over the modifications of the bundle at the tuple. -/
abbrev rootsOverSlice : ClassicalPrestack k :=
  ClassicalPrestack.elementsPrestack (squareRootGerbe (ρ.pullback r))
    ((squareRootGerbeProj (ρ.pullback r)).toFunctor ⋙
      targetLifts (rootBundle L ℓ) (tupleAt L g ℓ t))

/-- The points of the slice. -/
abbrev targetFibre : ClassicalPrestack k :=
  sliceTotal (heckeGerbeTarget L ρ r g φ) (rootedPoint L ℓ t)

variable {L ρ r g φ ℓ t} (a : (targetFibre L ρ r g φ ℓ t).obj)

/-- The point of the gerbe under a point of the slice. -/
abbrev gerbePt : (heckeGerbe L ρ r g).obj := a.1

/-- The pair of roots of a point of the slice. -/
abbrev pairPt : (heckeRoots L ρ r).obj := (gerbePt a).fst

/-- The map to the target of a point of the slice. -/
abbrev targetHom : rootedPoint L ℓ t ⟶ (heckeGerbeTarget L ρ r g φ).obj (gerbePt a) := a.2

/-- The map of roots to the product. -/
abbrev rootHom : ℓ ⟶ productPoint (heckeModified X G ι) φ (pairPt a) := (targetHom a).fst

/-- The map of the bundle to the modified bundle of the second root. -/
def sliceLift : rootBundle L ℓ ⟶ (heckeModified X G ι).obj (sndRoot (pairPt a)).point :=
  (rootHom a).point ≫ (heckeModified X G ι).map (pointIso (pairPt a)).hom

/-- The map of `T` of a point of the slice is the map of the bundles. -/
theorem targetHom_snd :
    (ClassicalPrestack.ofFunctor F).p.map (targetHom a).snd =
      (show BunPoint.Hom _ _ from (rootHom a).point).map ≫ eqToHom (gerbePt a).base_eq.symm := by
  have h := (targetHom a).w
  refine ((Category.id_comp _).symm.trans h.symm).trans ?_
  exact congrArg₂ (· ≫ ·) rfl rfl

/-- The map of algebras of the isomorphism of a pair. -/
theorem map_pointIso (P : (heckeRoots L ρ r).obj) :
    (heckeStack X G ι).p.map (pointIso P).hom = eqToHom (rootPairs.base_eq P) := by
  rw [← cancel_mono ((heckeStack X G ι).p.map (pointIso P).inv), ← Functor.map_comp,
    Iso.hom_inv_id, rootPairs.map_inv P]
  simp

/-- The tuple of the second root is the image of that of `t`. -/
theorem sliceLift_points :
    (show HeckePoint X G ι from (sndRoot (pairPt a)).point).points =
      paramTuple (tupleAt L g ℓ t) (show BunPoint.Hom _ _ from sliceLift a).map.hom := by
  let e : g.obj (timePoint L ℓ t) ⟶ (heckePoints X G ι).obj (sndRoot (pairPt a)).point :=
    g.map (targetHom a).snd ≫ (gerbePt a).iso.inv ≫
      (heckePoints X G ι).map (pointIso (pairPt a)).hom
  refine (eq_map_valueAt g e).trans ?_
  have hg : (g.map (targetHom a).snd).1 = eqToHom (g.w_obj _) ≫
      (ClassicalPrestack.ofFunctor F).p.map (targetHom a).snd ≫ eqToHom (g.w_obj _).symm :=
    Functor.congr_hom g.w (targetHom a).snd
  have := (gerbePt a).isHomLift
  have hi : ∀ {a b : (pointsStack X ι).obj} (i : a ≅ b) (R : CommAlgCat.{u} k)
      [(pointsStack X ι).p.IsHomLift (𝟙 R) i.hom], ∃ q : b.1 = a.1, i.inv.1 = eqToHom q := by
    intro a b i R _
    have h₁ := IsHomLift.domain_eq (pointsStack X ι).p (𝟙 R) i.hom
    have h₂ := IsHomLift.codomain_eq (pointsStack X ι).p (𝟙 R) i.hom
    refine ⟨h₂.trans h₁.symm, ?_⟩
    have := IsHomLift.lift_id_inv (pointsStack X ι).p R i
    refine (IsHomLift.fac' (pointsStack X ι).p (𝟙 R) i.inv).trans ?_
    simp
  obtain ⟨q, hq⟩ := hi (gerbePt a).iso ((heckeRoots L ρ r).p.obj (pairPt a))
  have key : eqToHom (g.w_obj (timePoint L ℓ t)).symm ≫ e.1 =
      (show BunPoint.Hom _ _ from sliceLift a).map := by
    change eqToHom _ ≫ (g.map (targetHom a).snd).1 ≫ (gerbePt a).iso.inv.1 ≫
        (heckeStack X G ι).p.map (pointIso (pairPt a)).hom =
      (show BunPoint.Hom _ _ from (rootHom a).point).map ≫
        (heckeStack X G ι).p.map (pointIso (pairPt a)).hom
    rw [hg, hq, targetHom_snd, map_pointIso]
    simp [eqToHom_trans]
  rw [key]
  rfl

/-- A morphism of points of the slice respects the maps of the bundle. -/
theorem sliceLift_comp {a b : (targetFibre L ρ r g φ ℓ t).obj} (m : a ⟶ b) :
    sliceLift a ≫ (heckeModified X G ι).map (homSnd m.1.fst).point = sliceLift b := by
  have h : (rootHom a).point ≫ (heckeModified X G ι).map (homFst m.1.fst).point =
      (rootHom b).point := congrArg (fun μ => μ.fst.point) m.2
  rw [sliceLift, Category.assoc, ← Functor.map_comp, ← rootPairs.comp_pointIso, Functor.map_comp,
    ← Category.assoc, h]
  rfl

variable (L ρ r g φ ℓ t) in
/-- **The slice as the roots of the local line over modifications.** -/
def sliceToRoots :
    (targetFibre L ρ r g φ ℓ t).toBasedCategory ⥤ᵇ
      (rootsOverSlice L ρ r g ℓ t).toBasedCategory :=
  elementsLift ((heckeGerbeRoots L ρ r g).comp (ClassicalPrestack.fiberProductSnd _ _))
    (fun a => ⟨sliceLift a, sliceLift_points a⟩) fun m => Subtype.ext (sliceLift_comp m)

/-- Morphisms of the gerbe with one map of pairs agree. -/
theorem heckeGerbeHom_ext {P Q : (heckeGerbe L ρ r g).obj} {m n : P ⟶ Q} (h : m.fst = n.fst) :
    m = n := by
  refine ClassicalPrestack.FiberProductPoint.Hom.ext h (CategoryOfElements.ext _ _ _ ?_)
  have hm := ClassicalPrestack.FiberProductPoint.isHomLift_snd m
  have hn := ClassicalPrestack.FiberProductPoint.isHomLift_snd n
  refine (IsHomLift.fac' (ClassicalPrestack.ofFunctor F).p
    ((heckeRoots L ρ r).p.map m.fst) m.snd).trans ?_
  refine Eq.trans ?_ (IsHomLift.fac' (ClassicalPrestack.ofFunctor F).p
    ((heckeRoots L ρ r).p.map n.fst) n.snd).symm
  exact congrArg (fun q => eqToHom _ ≫ (heckeRoots L ρ r).p.map q ≫ eqToHom _) h

variable (L ρ r g φ ℓ t) in
/-- **The slice is the gerbe over modifications, over each algebra.** -/
theorem isEquivalence_fiber_sliceToRoots (R : CommAlgCat.{u} k) :
    (Functor.Fiber.inducedFunctor
      (ClassicalPrestack.fiberInclusion_comp_eq (sliceToRoots L ρ r g φ ℓ t) R)).IsEquivalence := by
  set E := Functor.Fiber.inducedFunctor
    (ClassicalPrestack.fiberInclusion_comp_eq (sliceToRoots L ρ r g φ ℓ t) R)
  have : E.Faithful := ⟨fun {a b} m n h => by
    refine Subtype.ext (CategoryOfElements.ext _ _ _ (heckeGerbeHom_ext ?_))
    refine rootPairsHom_ext (F := heckeModified X G ι) (φ := φ)
      (congrArg Subtype.val (congrArg Subtype.val h)) (rootHom a.1) ?_
    exact (congrArg ClassicalPrestack.FiberProductPoint.Hom.fst m.1.2).trans
      (congrArg ClassicalPrestack.FiberProductPoint.Hom.fst n.1.2).symm⟩
  have : E.Full := ⟨fun {a b} η => by
    let n : sndRoot (pairPt a.1) ⟶ sndRoot (pairPt b.1) := η.1.1
    have hn : sliceLift a.1 ≫ (heckeModified X G ι).map n.point = sliceLift b.1 :=
      congrArg Subtype.val η.1.2
    let χ := (pointIso (pairPt a.1)).hom ≫ n.point ≫ (pointIso (pairPt b.1)).inv
    have hpt : (rootHom a.1).point ≫ (heckeModified X G ι).map χ = (rootHom b.1).point := by
      rw [← cancel_mono ((heckeModified X G ι).map (pointIso (pairPt b.1)).hom)]
      refine Eq.trans ?_ hn
      simp only [sliceLift, χ, Category.assoc, ← Functor.map_comp,
        Iso.inv_hom_id, Category.comp_id]
    obtain ⟨ψ, hψ, hψn, hψm⟩ := exists_rootPairsHom (F := heckeModified X G ι) (φ := φ) χ n
      (by simp [χ]) (rootHom a.1) (rootHom b.1) hpt
    have hb : (show BunPoint.Hom _ _ from (rootHom a.1).point).map ≫
        (heckeRoots L ρ r).p.map ψ = (show BunPoint.Hom _ _ from (rootHom b.1).point).map :=
      congrArg BunPoint.Hom.map (congrArg SquareRootPoint.Hom.point hψm)
    let f := eqToHom (gerbePt a.1).base_eq ≫ (heckeRoots L ρ r).p.map ψ ≫
      eqToHom (gerbePt b.1).base_eq.symm
    have hf : (ClassicalPrestack.ofFunctor F).p.map (targetHom a.1).snd ≫ f =
        (ClassicalPrestack.ofFunctor F).p.map (targetHom b.1).snd := by
      rw [targetHom_snd, targetHom_snd, ← hb]
      simp [f]
    let u : (gerbePt a.1).snd ⟶ (gerbePt b.1).snd := CategoryOfElements.homMk _ _ f (by
      refine (congrArg (fun c => F.map f c) (targetHom a.1).snd.2).symm.trans ?_
      refine (Functor.map_comp_apply F (targetHom a.1).snd.1 f (timePoint L ℓ t).2).symm.trans ?_
      exact (congrArg (fun q => F.map q (timePoint L ℓ t).2) hf).trans (targetHom b.1).snd.2)
    let w : gerbePt a.1 ⟶ gerbePt b.1 :=
      { fst := ψ
        snd := u
        w := by
          refine CategoryOfElements.ext _ _ _ ?_
          have := (gerbePt a.1).isHomLift
          have := (gerbePt b.1).isHomLift
          have ha : (gerbePt a.1).iso.hom.1 = _ := IsHomLift.fac' (pointsStack X ι).p
            (𝟙 ((heckeRoots L ρ r).p.obj (pairPt a.1))) (gerbePt a.1).iso.hom
          have hb : (gerbePt b.1).iso.hom.1 = _ := IsHomLift.fac' (pointsStack X ι).p
            (𝟙 ((heckeRoots L ρ r).p.obj (pairPt b.1))) (gerbePt b.1).iso.hom
          change (heckeRoots L ρ r).p.map ψ ≫ (gerbePt b.1).iso.hom.1 =
            (gerbePt a.1).iso.hom.1 ≫ (g.map u).1
          have hu : (g.map u).1 = _ := Functor.congr_hom g.w u
          rw [ha, hb, hu]
          change _ = _ ≫ _ ≫ f ≫ _
          simp [f, eqToHom_trans] }
    have hw : targetHom a.1 ≫ (heckeGerbeTarget L ρ r g φ).map w = targetHom b.1 :=
      ClassicalPrestack.FiberProductPoint.Hom.ext hψm (CategoryOfElements.ext _ _ _ hf)
    refine ⟨⟨CategoryOfElements.homMk _ _ w hw, ?_⟩,
      Subtype.ext (CategoryOfElements.ext _ _ _ hψn)⟩
    refine IsHomLift.of_fac' _ _ _ a.2 b.2 ?_
    have h₁ : (heckeStack X G ι).p.map n.point = _ :=
      @IsHomLift.fac' _ _ _ _ (rootsOverSlice L ρ r g ℓ t).p _ _ _ _ (𝟙 R) η.1 η.2
    change (heckeStack X G ι).p.map (homFst ψ).point = _
    rw [hψ]
    simp only [χ, Functor.map_comp, map_pointIso, rootPairs.map_inv, h₁]
    simp [eqToHom_trans]⟩
  have : E.EssSurj := ⟨fun z => by
    obtain ⟨⟨Q₂, ν, hν⟩, hz⟩ := z
    obtain ⟨P, rfl, hf, m, hiso, hm⟩ :=
      exists_rootPairs (heckeModified X G ι) φ Q₂ ℓ ν
    let c : rootBundle L ℓ ⟶ (heckeModified X G ι).obj (fstRoot P).point := m.point
    let z₀ : (ClassicalPrestack.ofFunctor F).obj :=
      (⟨(heckeRoots L ρ r).p.obj P, F.map (show BunPoint.Hom _ _ from c).map t⟩ : F.Elements)
    let μ₀ : timePoint L ℓ t ⟶ z₀ := CategoryOfElements.homMk _ _ _ rfl
    have hc : c ≫ (heckeModified X G ι).map (pointIso P).hom = ν := by
      rw [hiso]
      exact hm
    have hval : ClassicalPrestack.valueAt g z₀ =
        (show HeckePoint X G ι from (fstRoot P).point).points := by
      refine (ClassicalPrestack.valueAt_naturality g μ₀).symm.trans ?_
      let i : (heckePoints X G ι).obj (sndRoot P).point ⟶
          (heckePoints X G ι).obj (fstRoot P).point :=
        (heckePoints X G ι).map (pointIso P).inv
      refine Eq.trans ?_ i.2
      change _ = ((algSpec (CommRingCat.of k)).rightOp ⋙ markedPoints X ι).map
        ((heckeStack X G ι).p.map (pointIso P).inv)
          (show HeckePoint X G ι from (sndRoot P).point).points
      refine map_of_eq _ hν ?_
      rw [← hc]
      change (show BunPoint.Hom _ _ from c).map =
        ((show BunPoint.Hom _ _ from c).map ≫ (heckeStack X G ι).p.map (pointIso P).hom) ≫
          (heckeStack X G ι).p.map (pointIso P).inv
      rw [Category.assoc, ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
      exact (Category.comp_id _).symm
    have hobj : (heckeRootsPoints L ρ r).obj P = g.obj z₀ := obj_eq_of_valueAt g hval
    let Pg : (heckeGerbe L ρ r g).obj :=
      { fst := P
        snd := z₀
        iso := eqToIso hobj
        isHomLift := isHomLift_eqToHom_of_eq _ hobj rfl }
    let μ : rootedPoint L ℓ t ⟶ (heckeGerbeTarget L ρ r g φ).obj Pg :=
      { fst := m
        snd := μ₀
        w := (Category.comp_id _).trans (Category.id_comp _).symm }
    let a : (targetFibre L ρ r g φ ℓ t).obj := ⟨Pg, μ⟩
    refine ⟨⟨a, (rootPairs.base_eq P).trans hz⟩, ⟨eqToIso (Subtype.ext ?_)⟩⟩
    exact congrArg (Sigma.mk (sndRoot P)) (Subtype.ext hc)⟩
  exact { }

variable (L ρ r g φ ℓ t) in
/-- Through the slice of the modifications, the slice maps to the points of the algebra. -/
theorem sliceMap_comp_sliceToPoints :
    (sliceMap (heckeGerbeTarget L ρ r g φ) (rootedPoint L ℓ t)).comp
        (sliceToPoints (rootedPoint L ℓ t)) =
      (sliceToRoots L ρ r g φ ℓ t).comp
        ((elementsPullback (squareRootGerbeProj (ρ.pullback r))
          (targetLifts (rootBundle L ℓ) (tupleAt L g ℓ t))).comp
            (targetSlicePoints (rootBundle L ℓ) (tupleAt L g ℓ t))) := by
  refine ClassicalPrestack.ext_of_valueAt fun a => ?_
  refine (ClassicalPrestack.valueAt_comp _ _ a).trans ?_
  rw [valueAt_sliceToPoints]
  refine Eq.trans ?_ (ClassicalPrestack.valueAt_comp _ _ a).symm
  exact comp_eqToHom_eq (show BunPoint.Hom _ _ from (rootHom a).point).map
    (map_pointIso (pairPt a)) _ _ _

end SatakeTheory.Hecke

namespace SatakeTheory.Hecke

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {ι : Type u} [Fintype ι]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]
  (L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))))
  {Hl : ClassicalPrestack k} (ρ : StackLine Hl)
  (r : (heckeStack X ((Spec (.of H)).asOver (Spec (.of k))) ι).toBasedCategory ⥤ᵇ
    Hl.toBasedCategory)
  {F : CommAlgCat.{u} k ⥤ Type u}
  (g : (ClassicalPrestack.ofFunctor F).toBasedCategory ⥤ᵇ (pointsStack X ι).toBasedCategory)
  (φ : StackLine.Iso ((L.pullback (heckeSource X _ ι)).tensor (ρ.pullback r))
    (L.pullback (heckeModified X _ ι)))
  (ℓ : SquareRootPoint L) (t : F.obj (BunPoint.algebra ℓ.point))

/-- **The slice of the map over `h'`** at a root with a point of `T` over a reduced algebra of
finite type is universally left adjointable, the gerbe of the local line being so. -/
theorem isUniversallyLeftAdjointable_sliceMap_heckeGerbeTarget
    (hG : HopfAlgebra.IsReductive k H) (hb : Algebra.FiniteType k (BunPoint.algebra ℓ.point))
    (hb' : IsReduced (BunPoint.algebra ℓ.point))
    (hM : Prestack.IsUniversallyLeftAdjointable
      (ClassicalPrestack.deRhamMap (squareRootGerbeProj (ρ.pullback r)))) :
    Prestack.IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap
      (sliceMap (heckeGerbeTarget L ρ r g φ) (rootedPoint L ℓ t))) := by
  have := quasicategory_dgAlgebra k
  have : SSet.InnerFibration (moduleFamilyProj k) :=
    (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have hf := isUniversallyLeftAdjointable_deRhamMap_elementsPullback
    (targetLifts (rootBundle L ℓ) (tupleAt L g ℓ t)) hM
  have hg := (isUniversallyLeftAdjointable_targetSlicePoints_and_descended
    (b := rootBundle L ℓ) (x := tupleAt L g ℓ t) hG hb hb').1
  have h := IsUniversallyLeftAdjointable.of_pointwiseEquivalence_comp
    (ClassicalPrestack.isWeakEquivalence_fibre_deRhamMap (sliceToRoots L ρ r g φ ℓ t)
      fun R _ => isEquivalence_fiber_sliceToRoots L ρ r g φ ℓ t R)
    (Prestack.IsUniversallyLeftAdjointable.comp (fun A s => hf.isLeftAdjointableAt_field _) hg)
  refine h.of_square (Prestack.isPointwiseEquivalence_id _)
    (isPointwiseEquivalence_deRhamMap_sliceToPoints _) ?_
  rw [Category.id_comp, ← deRhamMap_comp', ← deRhamMap_comp', ← deRhamMap_comp',
    sliceMap_comp_sliceToPoints]

end SatakeTheory.Hecke
