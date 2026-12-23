import Canon.Lemmas.LanglandsTheory.Hecke.SegalJoin.PointPairs
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.PointEquivalences
import Canon.Lemmas.SatakeTheory.DerivedFoundations.ClassicalFibration

/-!
# Pasting of 2-fibre products

Let `U` be a 2-fibre product `V ×_T S` of prestacks in groupoids and `W` a prestack over `V`.  Then
a prestack that is the 2-fibre product `W ×_T S` is also the 2-fibre product `W ×_V U`.  An example
is `U = R × S` with `V = R × T`.

## Main definitions and results

* `SatakeTheory.IsPointEquivalence.of_paste`: 2-fibre products over 2-fibre products.
* `SatakeTheory.IsPointEquivalence.pairLift_of_hom`: 2-fibre products along isomorphic maps.
* `SatakeTheory.MainEquivalence.prodSecondMap`: the product of a map with a prestack, with
  `SatakeTheory.MainEquivalence.isPointEquivalence_prodMapSnd`.
-/

universe u

open CategoryTheory DerivedGeometry SatakeTheory.HeckeKernel LanglandsTheory.Hecke
open DerivedGeometry.ClassicalPrestack (FiberProductPoint prodLift)
open SatakeTheory.DerivedFoundations (prod_iso_hom)

noncomputable section

/-- Squares of arrows after a functor, followed by others. -/
theorem CategoryTheory.Functor.map_square_comp {C D : Type*} [Category* C] [Category* D] (q : C ⥤ D)
    {x x' y y' : C} {a a' : D} {m : x ⟶ x'} {n : y ⟶ y'} {l : a ⟶ a'} {β : x ⟶ y} {β' : x' ⟶ y'}
    {γ : q.obj y ⟶ a} {γ' : q.obj y' ⟶ a'} {δ : q.obj x ⟶ a} {δ' : q.obj x' ⟶ a'}
    (h : m ≫ β' = β ≫ n) (h' : q.map n ≫ γ' = γ ≫ l) (e : q.map β ≫ γ = δ)
    (e' : q.map β' ≫ γ' = δ') : q.map m ≫ δ' = δ ≫ l := by
  rw [← e, ← e', ← q.map_comp_assoc, h, q.map_comp_assoc, h', Category.assoc]

/-- Squares of arrows after a functor, preceded by an inverse. -/
theorem CategoryTheory.map_inv_comp_square {C D : Type*} [Category* C] [Category* D]
    (q : C ⥤ D) {x y u v : C} {a a' : D} {β : x ⟶ y} (_ : IsIso β) {m : x ⟶ u} {i : u ⟶ v}
    {l : a ⟶ a'} {γ : q.obj y ⟶ a} {γ' : q.obj v ⟶ a'} {δ : q.obj x ⟶ a} (e : q.map β ≫ γ = δ)
    (h : q.map m ≫ q.map i ≫ γ' = δ ≫ l) : q.map (inv β ≫ m ≫ i) ≫ γ' = γ ≫ l := by
  simp [h, ← e]

namespace SatakeTheory.IsPointEquivalence

variable {k : Type u} [CommRing k] {W V T U S P : ClassicalPrestack k}
  {b : W.toBasedCategory ⥤ᵇ V.toBasedCategory} {q : V.toBasedCategory ⥤ᵇ T.toBasedCategory}
  {z : S.toBasedCategory ⥤ᵇ T.toBasedCategory} {t : U.toBasedCategory ⥤ᵇ V.toBasedCategory}
  {r : U.toBasedCategory ⥤ᵇ S.toBasedCategory} {c : P.toBasedCategory ⥤ᵇ W.toBasedCategory}
  {g : P.toBasedCategory ⥤ᵇ U.toBasedCategory} {γ : t.comp q ⟶ r.comp z}
  {β : c.comp b ⟶ g.comp t} {δ : c.comp (b.comp q) ⟶ (g.comp r).comp z}

/-- **Pasting of 2-fibre products.** -/
theorem of_paste (hγ : IsPointEquivalence (pairLift t r γ))
    (h : IsPointEquivalence (pairLift c (g.comp r) δ))
    (hδ : ∀ y, q.map (β.app y) ≫ γ.app (g.obj y) = δ.app y) :
    IsPointEquivalence (pairLift c g β) where
  bijective_map y y' := by
    refine ⟨fun m n e => (h.1 _ _).1 (FiberProductPoint.Hom.ext
      (congrArg FiberProductPoint.Hom.fst e :) (congrArg (fun φ => r.map φ.snd) e :)), fun φ => ?_⟩
    obtain ⟨m, hm⟩ := (h.1 y y').2 ⟨φ.fst, r.map φ.snd, q.toFunctor.map_square_comp φ.w
      (γ.naturality φ.snd) (hδ y) (hδ y')⟩
    have h₁ : c.map m = φ.fst := congrArg FiberProductPoint.Hom.fst hm
    have h₂ : r.map (g.map m) = r.map φ.snd := congrArg FiberProductPoint.Hom.snd hm
    have := CoarseFunctor.isIso_transformation_app β y
    have h₃ : t.map (g.map m) = t.map φ.snd := (cancel_epi (β.app y)).1
      ((β.naturality m).symm.trans ((congrArg (fun z => b.map z ≫ β.app y') h₁).trans φ.w))
    exact ⟨m, FiberProductPoint.Hom.ext h₁ ((hγ.1 _ _).1 (FiberProductPoint.Hom.ext h₃ h₂))⟩
  reachesPoints x := by
    let E := pairLift (p := b.comp q) (q := z) (ClassicalPrestack.fiberProductFst b t)
      ((ClassicalPrestack.fiberProductSnd b t).comp r)
      (BasedCategory.whiskerRight (pairTransformation b t) q ≫
        BasedCategory.whiskerLeft (ClassicalPrestack.fiberProductSnd b t) γ)
    obtain ⟨y, φ, hφ⟩ := h.2 (E.obj x)
    have hβ := CoarseFunctor.isIso_transformation_app β y
    obtain ⟨ν, hν⟩ := (hγ.1 (g.obj y) x.snd).2
      ⟨_, φ.snd, map_inv_comp_square q.toFunctor hβ (hδ y) φ.w⟩
    have h₁ : t.map ν = _ := congrArg FiberProductPoint.Hom.fst hν
    let p := (ClassicalPrestack.fiberProduct (b.comp q) z).p
    exact ⟨y, ⟨φ.fst, ν, ((IsIso.eq_inv_comp (β.app y)).1 h₁).symm⟩, IsHomLift.of_fac' _ _ _
      (@IsHomLift.domain_eq _ _ _ _ p _ _ _ _ _ φ hφ) rfl
      (@IsHomLift.fac' _ _ _ _ p _ _ _ _ _ φ hφ)⟩

/-- **2-fibre products along isomorphic maps.** -/
theorem pairLift_of_hom {f f' : P.toBasedCategory ⥤ᵇ S.toBasedCategory}
    {a : W.toBasedCategory ⥤ᵇ T.toBasedCategory} {θ : c.comp a ⟶ f.comp z}
    (h : IsPointEquivalence (pairLift c f θ)) (σ : f ⟶ f') :
    IsPointEquivalence (pairLift c f' (θ ≫ BasedCategory.whiskerRight σ z)) := by
  have h₀ : IsPointEquivalence (BasedFunctor.id (ClassicalPrestack.fiberProduct a
      z).toBasedCategory) :=
    ⟨fun _ _ => Function.bijective_id, fun y => ⟨y, 𝟙 y, IsHomLift.id rfl⟩⟩
  exact h₀.of_comp_hom h (CoarseFunctor.invTransformation (CoarseFunctor.pairLiftMap
    (BasedFunctor.id _) (𝟙 c) σ fun _ => (congrArg (· ≫ _) (a.map_id _)).trans
      (Category.id_comp _)))

end SatakeTheory.IsPointEquivalence

namespace SatakeTheory.MainEquivalence

/-- Commutative squares with equalities. -/
theorem square_of_eqToHom {C : Type*} [Category* C] {a a' b b' d d' : C} {f : a ⟶ a'} {g : b ⟶ b'}
    {h : d ⟶ d'} (p : a = b) (p' : a' = b') {q : b = d} {q' : d' = b'}
    (hw : f ≫ eqToHom p' = eqToHom p ≫ g) (hz : g = eqToHom q ≫ h ≫ eqToHom q') :
    f ≫ eqToHom (p'.trans q'.symm) = eqToHom (p.trans q) ≫ h := by
  subst p p' q q'
  simpa [hz] using hw

/-- Squares of equalities commute. -/
theorem square_eqToHom {C : Type*} [Category* C] {a b c d : C} {f : a ⟶ a} {g : c ⟶ b} {p : a = b}
    {q : a = c} {r : c = d} {r' : d = b} (hf : f = 𝟙 a) (hg : g = eqToHom r ≫ 𝟙 d ≫ eqToHom r') :
    f ≫ eqToHom p = eqToHom q ≫ g := by
  subst p q r
  simp [hf, hg]

open ClassicalPrestack (fiberProductFst fiberProductSnd)

/-- The second component of a map to a 2-fibre product. -/
def pairLiftSnd {k : Type u} [CommRing k] {V A B C : ClassicalPrestack k}
    (f : V.toBasedCategory ⥤ᵇ A.toBasedCategory) (g : V.toBasedCategory ⥤ᵇ B.toBasedCategory)
    {p : A.toBasedCategory ⥤ᵇ C.toBasedCategory} {q : B.toBasedCategory ⥤ᵇ C.toBasedCategory}
    (α : f.comp p ⟶ g.comp q) : (pairLift f g α).comp (fiberProductSnd p q) ⟶ g :=
  𝟙 g

variable {k : Type u} [CommRing k] {R S T : ClassicalPrestack k}
  (z : S.toBasedCategory ⥤ᵇ T.toBasedCategory)

variable (R) in
/-- The product of a map with a prestack. -/
abbrev prodSecondMap : (R.prod S).toBasedCategory ⥤ᵇ (R.prod T).toBasedCategory :=
  prodLift (fiberProductFst _ _) ((fiberProductSnd _ _).comp z)

/-- **Products are 2-fibre products** along their projections. -/
theorem isPointEquivalence_prodMapSnd : IsPointEquivalence
    (pairLift (p := fiberProductSnd R.toFinal T.toFinal) (q := z) (prodSecondMap R z)
      (fiberProductSnd _ _) (𝟙 _)) where
  bijective_map y y' := by
    refine ⟨fun m n e => FiberProductPoint.Hom.ext (congrArg (fun φ => φ.fst.fst) e :)
      (congrArg FiberProductPoint.Hom.snd e :), fun φ => ?_⟩
    have h₁ : φ.fst.snd = z.map φ.snd :=
      (Category.comp_id _).symm.trans (φ.w.trans (Category.id_comp _))
    refine ⟨⟨φ.fst.fst, φ.snd, ?_⟩, FiberProductPoint.Hom.ext
      (FiberProductPoint.Hom.ext rfl h₁.symm) rfl⟩
    rw [prod_iso_hom, prod_iso_hom]
    exact square_of_eqToHom (FiberProductPoint.base_eq ((prodSecondMap R z).obj y)).symm
      (FiberProductPoint.base_eq ((prodSecondMap R z).obj y')).symm φ.fst.w
      ((congrArg T.p.map h₁).trans (Functor.congr_hom z.w φ.snd))
  reachesPoints x := by
    let y := (prodLift ((fiberProductFst (fiberProductSnd R.toFinal T.toFinal) z).comp
      (fiberProductFst _ _)) (fiberProductSnd _ _)).obj x
    have hx := x.isHomLift
    have := IsHomLift.lift_id_inv T.p ((R.prod T).p.obj x.fst) x.iso
    have h := IsHomLift.fac' T.p (𝟙 ((R.prod T).p.obj x.fst)) x.iso.inv
    refine ⟨y, ⟨⟨𝟙 _, x.iso.inv, ?_⟩, 𝟙 _, ?_⟩, IsHomLift.of_fac' _ _ _ rfl rfl
      ((R.p.map_id _).trans (by simp; rfl))⟩
    · rw [prod_iso_hom, prod_iso_hom]
      exact square_eqToHom (R.p.map_id _) h
    · exact (x.iso.inv_hom_id).trans ((Category.id_comp _).trans (z.map_id _)).symm

end SatakeTheory.MainEquivalence

end
