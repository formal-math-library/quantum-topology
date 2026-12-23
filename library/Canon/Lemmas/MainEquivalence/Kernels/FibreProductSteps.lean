import Canon.Lemmas.LanglandsTheory.Hecke.SegalJoin.PointPairs
import Canon.Lemmas.LanglandsTheory.Tori.BunPicard.FibreEquivalence
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.PointEquivalences
import Canon.Lemmas.SatakeTheory.HeckeKernel.StepMorphisms

/-!
# 2-fibre products in steps

The points of a 2-fibre product `P ×_Y U` of prestacks in groupoids are pairs of points with an
isomorphism of their images.  They stay the same if the base `Y` is replaced by one in which it is
fully faithful, can be moved along maps of their first component, and can be taken in two steps
`U' → U → Y`.

## Main results

* `MainEquivalence.isPointEquivalence_pairLift_id`: base change along the identity.
* `MainEquivalence.isPointEquivalence_pairLift_whiskerRight`: change of the base.
* `MainEquivalence.exists_fiberProduct_lift`: moved points.
* `MainEquivalence.isPointEquivalence_fiberProductMap`: two steps.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry LanglandsTheory.BunPicard SatakeTheory SatakeTheory.HeckeKernel
open DerivedGeometry.ClassicalPrestack (fiberProduct fiberProductFst fiberProductSnd
  fiberProductMap FiberProductPoint)
open LanglandsTheory.Hecke (pairTransformation)

namespace MainEquivalence

variable {k : Type u} [CommRing k] {P U U' Y Y' : ClassicalPrestack k}
  (p : P.toBasedCategory ⥤ᵇ Y.toBasedCategory) (t : U.toBasedCategory ⥤ᵇ Y.toBasedCategory)

/-- Every morphism is its base change along the identity. -/
theorem isPointEquivalence_pairLift_id : IsPointEquivalence
    (pairLift (p := p) (q := BasedFunctor.id _) (BasedFunctor.id _) p (𝟙 p)) where
  bijective_map x y := by
    refine ⟨fun m m' e => congrArg FiberProductPoint.Hom.fst e, fun g => ?_⟩
    let m : x ⟶ y := FiberProductPoint.Hom.fst g
    let n : p.obj x ⟶ p.obj y := FiberProductPoint.Hom.snd g
    have hw : p.map m ≫ 𝟙 _ = 𝟙 _ ≫ n := FiberProductPoint.Hom.w g
    have hn : p.map m = n := by simpa using hw
    exact ⟨m, FiberProductPoint.Hom.ext rfl hn⟩
  reachesPoints y := by
    obtain ⟨x, z, i, hi⟩ := y
    let j : p.obj x ≅ z := i
    have h : p.map (𝟙 x) ≫ i.hom = 𝟙 _ ≫ j.hom := by simp [j]
    exact ⟨x, ⟨𝟙 x, j.hom, h⟩, IsHomLift.of_fac' (fiberProduct p (BasedFunctor.id _)).p _ _ rfl rfl
      ((P.p.map_id x).trans (Category.id_comp _).symm)⟩

/-- **2-fibre products over a fully faithful morphism** are those over its source. -/
theorem isPointEquivalence_pairLift_whiskerRight {q : Y.toBasedCategory ⥤ᵇ Y'.toBasedCategory}
    (hq : ∀ a b, Function.Bijective (q.map : (a ⟶ b) → _)) :
    IsPointEquivalence (pairLift (p := p.comp q) (q := t.comp q) (fiberProductFst p t)
      (fiberProductSnd p t) (BasedCategory.whiskerRight (pairTransformation p t) q)) where
  bijective_map P Q := by
    let L := pairLift (p := p.comp q) (q := t.comp q) (fiberProductFst p t)
      (fiberProductSnd p t) (BasedCategory.whiskerRight (pairTransformation p t) q)
    refine ⟨fun m m' e => ?_, fun (m : FiberProductPoint.Hom (L.obj P) (L.obj Q)) => ?_⟩
    · have e' : L.map m = L.map m' := e
      have e₁ := congrArg FiberProductPoint.Hom.fst e'
      have e₂ := congrArg FiberProductPoint.Hom.snd e'
      exact FiberProductPoint.Hom.ext e₁ e₂
    · let m₁ : FiberProductPoint.fst P ⟶ FiberProductPoint.fst Q := m.fst
      let m₂ : FiberProductPoint.snd P ⟶ FiberProductPoint.snd Q := m.snd
      have hw : q.map (p.map m₁) ≫ q.map (FiberProductPoint.iso Q).hom =
        q.map (FiberProductPoint.iso P).hom ≫ q.map (t.map m₂) := m.w
      exact ⟨⟨m₁, m₂, (hq _ _).1 ((q.map_comp _ _).trans (hw.trans (q.map_comp _ _).symm))⟩,
        FiberProductPoint.Hom.ext rfl rfl⟩
  reachesPoints y := by
    obtain ⟨a, u, j, hj⟩ := y
    have : q.toFunctor.Full := ⟨(hq _ _).2⟩
    have : q.toFunctor.Faithful := ⟨fun e => (hq _ _).1 e⟩
    obtain ⟨J, rfl⟩ : ∃ J : p.obj a ≅ t.obj u, q.toFunctor.mapIso J = j :=
      ⟨q.toFunctor.preimageIso j, Iso.ext (q.toFunctor.map_preimage j.hom)⟩
    have h : q.map (p.map (𝟙 a)) ≫ q.map J.hom = q.map J.hom ≫ q.map (t.map (𝟙 u)) := by simp
    exact ⟨⟨a, u, J, (q.isHomLift_iff _ _).1 hj⟩, ⟨𝟙 a, 𝟙 u, h⟩,
      IsHomLift.of_fac' (fiberProduct (p.comp q) (t.comp q)).p _ _ rfl rfl
        ((P.p.map_id a).trans (Category.id_comp _).symm)⟩

variable {p t} in
/-- **Points of a 2-fibre product can be moved** with their first component. -/
theorem exists_fiberProduct_lift (x : (fiberProduct p t).obj) {c : P.obj} (m : x.fst ⟶ c) :
    ∃ (u : U.obj) (v : x.snd ⟶ u) (j : p.obj c ≅ t.obj u), Y.p.IsHomLift (𝟙 (P.p.obj c)) j.hom ∧
      p.map m ≫ j.hom = x.iso.hom ≫ t.map v := by
  obtain ⟨u, v, hv⟩ := U.exists_lift x.snd (eqToHom x.base_eq ≫ P.p.map m)
  rw [IsHomLift.lift_eqToHom_comp_iff] at hv
  have := (t.isHomLift_iff (P.p.map m) v).2 hv
  have := x.isHomLift
  have h₁ : Y.p.IsHomLift (P.p.map m) (x.iso.hom ≫ t.map v) :=
    IsHomLift.comp_lift_id_left' Y.p (P.p.obj x.fst) x.iso.hom (P.p.map m) (t.map v)
  have := Y.isStronglyCocartesian_of_isHomLift (P.p.map m) (p.map m)
  let θ := Functor.IsCocartesian.map Y.p (P.p.map m) (p.map m) (x.iso.hom ≫ t.map v)
  have hθ : Y.p.IsHomLift (𝟙 (P.p.obj c)) θ := inferInstance
  have := isIso_of_isHomLift_id Y θ (R := P.p.obj c)
  exact ⟨u, v, asIso θ, hθ, Functor.IsCocartesian.fac Y.p (P.p.map m) (p.map m) _⟩

/-- **2-fibre products in two steps.** -/
theorem isPointEquivalence_fiberProductMap (s : U'.toBasedCategory ⥤ᵇ U.toBasedCategory) :
    IsPointEquivalence (pairLift (p := fiberProductSnd p t) (q := s) (fiberProductMap p t s)
      (fiberProductSnd p (s.comp t)) (𝟙 ((fiberProductSnd p (s.comp t)).comp s))) where
  bijective_map a b := by
    refine ⟨fun m m' e => ?_, fun m => ?_⟩
    · have e₁ := congrArg (FiberProductPoint.Hom.fst ∘ FiberProductPoint.Hom.fst) e
      have e₂ := congrArg FiberProductPoint.Hom.snd e
      exact FiberProductPoint.Hom.ext e₁ e₂
    · let m₁ : FiberProductPoint.Hom ((fiberProductMap p t s).obj a)
        ((fiberProductMap p t s).obj b) := FiberProductPoint.Hom.fst m
      let n : FiberProductPoint.snd a ⟶ FiberProductPoint.snd b :=
        FiberProductPoint.Hom.snd (F := fiberProductSnd p t) (G := s) m
      have hw : m₁.snd ≫ 𝟙 _ = 𝟙 _ ≫ s.map n := FiberProductPoint.Hom.w m
      have hn : m₁.snd = s.map n := by simpa using hw
      exact ⟨⟨m₁.fst, n, m₁.w.trans (congrArg (fun z => _ ≫ t.map z) hn)⟩,
        FiberProductPoint.Hom.ext (FiberProductPoint.Hom.ext rfl hn.symm) rfl⟩
  reachesPoints y := by
    obtain ⟨⟨x, z, i, hi⟩, u, j, hj⟩ := y
    let J : z ≅ s.obj u := j
    have hJ : U.p.IsHomLift (𝟙 (P.p.obj x)) J.hom := hj
    have h : Y.p.IsHomLift (𝟙 (P.p.obj x)) (i.hom ≫ t.map J.hom) :=
      IsHomLift.comp_lift_id_left' Y.p (P.p.obj x) i.hom (𝟙 _) (t.map J.hom)
    have h₁ : p.map (𝟙 x) ≫ i.hom = (i ≪≫ t.toFunctor.mapIso J).hom ≫ t.map J.inv := by simp
    have h₂ : J.inv ≫ J.hom = 𝟙 _ ≫ s.map (𝟙 u) := by simp
    exact ⟨⟨x, u, i ≪≫ t.toFunctor.mapIso J, h⟩, ⟨⟨𝟙 x, J.inv, h₁⟩, 𝟙 u, h₂⟩,
      IsHomLift.of_fac' (fiberProduct (fiberProductSnd p t) s).p _ _ rfl rfl
        ((P.p.map_id x).trans (Category.id_comp _).symm)⟩

end MainEquivalence

end
