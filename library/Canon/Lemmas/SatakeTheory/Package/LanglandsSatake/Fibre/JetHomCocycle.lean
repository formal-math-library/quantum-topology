import Canon.Lemmas.LanglandsSatake.Fibre.JetActionClasses
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.AllMapsInverseImages

/-!
# A natural invariance with the cocycle on smooth spaces

Let `a, p : Z ⟶ X` be smooth maps of smooth spaces with a common section, along which inverse
images are not exact.  A module `K` with `a^* K ≅ p^* K` then has such an isomorphism which is
natural in the endomorphisms of `K` and has the cocycle of a product, an action and a projection
sending a section to the section: normalise it at the section among all maps of smooth schemes.

## Main results

* `LanglandsSatake.exists_iso_cocycle`
-/

noncomputable section

universe v₁ u u₁

open AlgebraicGeometry CategoryTheory DerivedGeometry ClassicalLanglands

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

/-- An isomorphism natural in the endomorphisms, read at equal categories and functors. -/
theorem exists_natural_iso_transfer {C D E C' D' E' : Type u₁} {iC : Category.{v₁} C}
    {iD : Category.{v₁} D} {iE : Category.{v₁} E} {iC' : Category.{v₁} C'}
    {iD' : Category.{v₁} D'} {iE' : Category.{v₁} E'} {F G : C ⥤ D} {T : C ⥤ E}
    {F' G' : C' ⥤ D'} {T' : C' ⥤ E'} {K : C} {K' : C'}
    {Q : (F.obj K ⟶ G.obj K) → Prop} {Q' : (F'.obj K' ⟶ G'.obj K') → Prop}
    (core : (F'.obj K' ≅ G'.obj K') → Function.Surjective (G'.map : (K' ⟶ K') → _) →
      Function.Surjective (T'.map : (K' ⟶ K') → _) →
        ∃ i : F'.obj K' ≅ G'.obj K', Q' i.hom ∧
          ∀ f : K' ⟶ K', F'.map f ≫ i.hom = i.hom ≫ G'.map f)
    (hC : C = C') (hD : D = D') (hE : E = E') (hc : iC ≍ iC') (hd : iD ≍ iD') (he : iE ≍ iE')
    (hF : F ≍ F') (hG : G ≍ G') (hT : T ≍ T') (hK : K ≍ K')
    (hQ : ∀ i i', i ≍ i' → Q' i' → Q i) (e : F.obj K ≅ G.obj K)
    (hp : Function.Surjective (G.map : (K ⟶ K) → _))
    (hP : Function.Surjective (T.map : (K ⟶ K) → _)) :
    ∃ i : F.obj K ≅ G.obj K, Q i.hom ∧ ∀ f : K ⟶ K, F.map f ≫ i.hom = i.hom ≫ G.map f := by
  subst hC hD hE
  cases hc
  cases hd
  cases he
  cases hF
  cases hG
  cases hT
  cases hK
  obtain ⟨i, h, h'⟩ := core e hp hP
  exact ⟨i, hQ _ _ HEq.rfl h, h'⟩

/-- An equation of a composite, read at equal objects. -/
theorem eq_comp_of_heq {D D' : Type u₁} {iD : Category.{v₁} D} {iD' : Category.{v₁} D'}
    {A B C : D} {A' B' C' : D'} {x : A ⟶ C} {y : A ⟶ B} {z : B ⟶ C} {x' : A' ⟶ C'} {y' : A' ⟶ B'}
    {z' : B' ⟶ C'} (h : x' = y' ≫ z') (hD : D = D') (hd : iD ≍ iD') (hA : A ≍ A') (hB : B ≍ B')
    (hC : C ≍ C') (hx : x ≍ x') (hy : y ≍ y') (hz : z ≍ z') : x = y ≫ z := by
  subst hD
  cases hd
  cases hA
  cases hB
  cases hC
  cases hx
  cases hy
  cases hz
  exact h

/-- A map of inverse images pulled back along a map, read at equal categories and functors. -/
theorem comp_map_comp_inv_heq {C D E C' D' E' : Type u₁} {iC : Category.{v₁} C}
    {iD : Category.{v₁} D} {iE : Category.{v₁} E} {iC' : Category.{v₁} C'} {iD' : Category.{v₁} D'}
    {iE' : Category.{v₁} E'} (hC : C = C') (hD : D = D') (hE : E = E') (hc : iC ≍ iC')
    (hd : iD ≍ iD') (he : iE ≍ iE') {F F₁ : C ⥤ D} {G : D ⥤ E} {H H₁ : C ⥤ E} {F' F₁' : C' ⥤ D'}
    {G' : D' ⥤ E'} {H' H₁' : C' ⥤ E'} (hF : F ≍ F') (hF₁ : F₁ ≍ F₁') (hG : G ≍ G') (hH : H ≍ H')
    (hH₁ : H₁ ≍ H₁') {α : H ⟶ F ⋙ G} {β : H₁ ⟶ F₁ ⋙ G} {α' : H' ≅ F' ⋙ G'} {β' : H₁' ≅ F₁' ⋙ G'}
    (hα : α ≍ α'.hom) (hβ : β ≍ β'.hom) {K K₁ : C} {K' K₁' : C'} (hK : K ≍ K') (hK₁ : K₁ ≍ K₁')
    {i : F.obj K ⟶ F₁.obj K₁} {i' : F'.obj K' ⟶ F₁'.obj K₁'} (hi : i ≍ i')
    {h : IsIso (β.app K₁)} :
    α.app K ≫ G.map i ≫ inv (β.app K₁) ≍ α'.hom.app K' ≫ G'.map i' ≫ β'.inv.app K₁' := by
  subst hC hD hE
  cases hc
  cases hd
  cases he
  cases hF
  cases hF₁
  cases hG
  cases hH
  cases hH₁
  cases hα
  cases hβ
  cases hK
  cases hK₁
  cases hi
  refine heq_of_eq (congrArg (_ ≫ _ ≫ ·) ?_)
  exact IsIso.inv_eq_of_hom_inv_id (Iso.hom_inv_id_app β' K₁)

variable {k : Type u} [Field k]

/-- A smooth space among all smooth schemes. -/
abbrev SmoothSpace.toSmoothOver (X : SmoothSpace k) : SmoothOver k :=
  ⟨X.toOver, X.smooth⟩

/-- A map of the schemes of smooth spaces among all maps of smooth schemes. -/
abbrev toSmoothOverHom {X Y : SmoothSpace k} (f : X.toOver ⟶ Y.toOver) :
    X.toSmoothOver ⟶ Y.toSmoothOver :=
  ObjectProperty.homMk f

theorem toSmoothOverHom_comp_eq {X Y Z : SmoothSpace k} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}
    (e : f ≫ g = h) :
    toSmoothOverHom f.map ≫ toSmoothOverHom g.map = toSmoothOverHom h.map := by
  subst e
  rfl

variable [CharZero k]

instance isIso_smoothPullbackSystem_compMap {Q P W : SmoothSpace k} (g : Q ⟶ P) (f : P ⟶ W)
    (h : Q ⟶ W) (e : g ≫ f = h) (K : W.Modules) :
    IsIso (((smoothPullbackSystem k).compMap g f h e).app K) :=
  inferInstanceAs (IsIso ((transferPullbackCompareIso g.map f.map
    (congrArg SmoothSpace.Hom.map e)).hom.app K))

variable {X Z Z₂ : SmoothSpace k} {a p : Z ⟶ X} {A B P : Z₂ ⟶ X} {m n q : Z₂ ⟶ Z}

/-- Pulling back in the system of smooth maps is pulling back among all maps. -/
theorem pulledHom_smoothPullbackSystem_heq {g : Z₂ ⟶ Z} (hA : g ≫ a = A) (hB : g ≫ p = B)
    {K K' : X.Modules}
    {i : ((smoothPullbackSystem k).pull a).obj K ⟶ ((smoothPullbackSystem k).pull p).obj K'}
    {i' : (allInverseImages.pull (toSmoothOverHom a.map)).obj K ⟶
      (allInverseImages.pull (toSmoothOverHom p.map)).obj K'} (hi : i ≍ i') :
    (smoothPullbackSystem k).pulledHom g hA hB i ≍
      allInverseImages.pulledHom (toSmoothOverHom g.map) (toSmoothOverHom_comp_eq hA)
        (toSmoothOverHom_comp_eq hB) i' := by
  rw [PullbackSystem.pulledHom, InverseImages.pulledHom]
  apply comp_map_comp_inv_heq
  case hi => exact hi
  all_goals rfl

variable (hma : m ≫ a = A) (hna : n ≫ a = A) (hnp : n ≫ p = B) (hqa : q ≫ a = B)
  (hqp : q ≫ p = P) (hmp : m ≫ p = P) (s : X.toOver ⟶ Z.toOver) (hsa : s ≫ a.map = 𝟙 _)
  (hsp : s ≫ p.map = 𝟙 _) (s₂ : X.toOver ⟶ Z₂.toOver) (hm : s₂ ≫ m.map = s)
  (hn : s₂ ≫ n.map = s) (hq : s₂ ≫ q.map = s)

include hsa hsp hm hn hq in
/-- The invariance with the cocycle among all maps. -/
theorem exists_iso_cocycle_allMaps {K : X.Modules}
    (e : ((allInverseImages (k := k)).pull (toSmoothOverHom a.map)).obj K ≅
      ((allInverseImages (k := k)).pull (toSmoothOverHom p.map)).obj K)
    (hp : Function.Surjective
      (((allInverseImages (k := k)).pull (toSmoothOverHom p.map)).map : (K ⟶ K) → _))
    (hP : Function.Surjective
      (((allInverseImages (k := k)).pull (toSmoothOverHom P.map)).map : (K ⟶ K) → _)) :
    ∃ i : ((allInverseImages (k := k)).pull (toSmoothOverHom a.map)).obj K ≅
      ((allInverseImages (k := k)).pull (toSmoothOverHom p.map)).obj K,
      allInverseImages.pulledHom (toSmoothOverHom m.map) (toSmoothOverHom_comp_eq hma)
          (toSmoothOverHom_comp_eq hmp) i.hom =
        allInverseImages.pulledHom (toSmoothOverHom n.map) (toSmoothOverHom_comp_eq hna)
            (toSmoothOverHom_comp_eq hnp) i.hom ≫
          allInverseImages.pulledHom (toSmoothOverHom q.map) (toSmoothOverHom_comp_eq hqa)
            (toSmoothOverHom_comp_eq hqp) i.hom ∧
      ∀ f : K ⟶ K, (allInverseImages.pull (toSmoothOverHom a.map)).map f ≫ i.hom =
        i.hom ≫ (allInverseImages.pull (toSmoothOverHom p.map)).map f := by
  have hσa : toSmoothOverHom s ≫ toSmoothOverHom a.map = 𝟙 X.toSmoothOver :=
    ObjectProperty.hom_ext _ hsa
  have hσp : toSmoothOverHom s ≫ toSmoothOverHom p.map = 𝟙 X.toSmoothOver :=
    ObjectProperty.hom_ext _ hsp
  obtain ⟨i, hi⟩ := allInverseImages.exists_normalised hσa hσp e
  exact ⟨i, allInverseImages.pulledHom_cocycle hσa hσp (toSmoothOverHom_comp_eq hma)
    (toSmoothOverHom_comp_eq hna) (toSmoothOverHom_comp_eq hnp) (toSmoothOverHom_comp_eq hqa)
    (toSmoothOverHom_comp_eq hqp) (toSmoothOverHom_comp_eq hmp) (s₂ := toSmoothOverHom s₂)
    (ObjectProperty.hom_ext _ hm) (ObjectProperty.hom_ext _ hn) (ObjectProperty.hom_ext _ hq)
    hP i hi,
    fun f => allInverseImages.naturality_of_normalised hσa hσp hp i hi i hi f⟩

include hsa hsp hm hn hq in
/-- **A natural invariance with the cocycle.** -/
theorem exists_iso_cocycle {K : X.Modules}
    (e : ((smoothPullbackSystem k).pull a).obj K ≅ ((smoothPullbackSystem k).pull p).obj K)
    (hp : Function.Surjective (((smoothPullbackSystem k).pull p).map : (K ⟶ K) → _))
    (hP : Function.Surjective (((smoothPullbackSystem k).pull P).map : (K ⟶ K) → _)) :
    ∃ i : ((smoothPullbackSystem k).pull a).obj K ≅ ((smoothPullbackSystem k).pull p).obj K,
      (smoothPullbackSystem k).pulledHom m hma hmp i.hom =
        (smoothPullbackSystem k).pulledHom n hna hnp i.hom ≫
          (smoothPullbackSystem k).pulledHom q hqa hqp i.hom ∧
      ∀ f : K ⟶ K, ((smoothPullbackSystem k).pull a).map f ≫ i.hom =
        i.hom ≫ ((smoothPullbackSystem k).pull p).map f := by
  refine exists_natural_iso_transfer (T := (smoothPullbackSystem k).pull P)
    (Q := fun j => (smoothPullbackSystem k).pulledHom m hma hmp j =
      (smoothPullbackSystem k).pulledHom n hna hnp j ≫
        (smoothPullbackSystem k).pulledHom q hqa hqp j)
    (Q' := fun j => allInverseImages.pulledHom (toSmoothOverHom m.map)
        (toSmoothOverHom_comp_eq hma) (toSmoothOverHom_comp_eq hmp) j =
      allInverseImages.pulledHom (toSmoothOverHom n.map) (toSmoothOverHom_comp_eq hna)
          (toSmoothOverHom_comp_eq hnp) j ≫
        allInverseImages.pulledHom (toSmoothOverHom q.map) (toSmoothOverHom_comp_eq hqa)
          (toSmoothOverHom_comp_eq hqp) j)
    (exists_iso_cocycle_allMaps hma hna hnp hqa hqp hmp s hsa hsp s₂ hm hn hq)
    rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl
    (fun _ _ hj h => eq_comp_of_heq h rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl
      (pulledHom_smoothPullbackSystem_heq hma hmp hj)
      (pulledHom_smoothPullbackSystem_heq hna hnp hj)
      (pulledHom_smoothPullbackSystem_heq hqa hqp hj)) e hp hP

end SatakePackage.LanglandsSatake

end
