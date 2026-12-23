import Canon.Lemmas.CategoryTheory.CompHEq
import Canon.Lemmas.MainEquivalence.MovingDivisors.OffArrows

/-!
# Loops of arrows in another order

Two bundles that agree on a part of a curve have loops at framed points of the first one. They do
not depend on the order of these points.

## Main results

* `MainEquivalence.PartialBundle.HasLoops.comp_equiv`: the loops in another order.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite ClassicalLanglands HopfAlgebra
open AlgebraicGeometry.SchemeTorsor (MapOver)
open LanglandsStatement SatakeTheory.MainEquivalence

/-- The restrictions of a torsor along isomorphic maps. -/
theorem AlgebraicGeometry.SchemeTorsor.exists_mapOver_of_comp_eq {B : Scheme.{u}} {G : Over B}
    [GrpObj G] {Y W W' : Over B} (T : SchemeTorsor G Y) {w : W ⟶ Y} {w' : W' ⟶ Y} {σ : W' ⟶ W}
    {τ : W ⟶ W'} (h : τ ≫ σ = 𝟙 W) (hσ : σ ≫ w = w') (hτ : τ ≫ w' = w) :
    ∃ (r : MapOver σ (T.pullback w') (T.pullback w))
      (s : (T.pullback w).tot ⟶ (T.pullback w').tot), r.hom ≫ T.pullbackFst w = T.pullbackFst w' ∧
        s ≫ T.pullbackFst w' = T.pullbackFst w ∧ ∀ {Z : Over B} {F : SchemeTorsor G Z} {f : W ⟶ Z}
          {f' : W' ⟶ Z} (o : MapOver f (T.pullback w) F) (hf : σ ≫ f = f'),
            s ≫ (r.compOver o hf).hom = o.hom := by
  let r := (MapOver.ofPullback T w).lift (.ofPullback T w') σ hσ
  let s := (MapOver.ofPullback T w').lift (.ofPullback T w) τ hτ
  have hr : r.hom ≫ T.pullbackFst w = T.pullbackFst w' := MapOver.lift_hom_fst ..
  have hs : s.hom ≫ T.pullbackFst w' = T.pullbackFst w := MapOver.lift_hom_fst ..
  have hsr : s.hom ≫ r.hom = 𝟙 _ := by
    refine (T.isPullback_pullbackFst _).hom_ext ?_ ?_
    · rw [Category.assoc, hr, hs, Category.id_comp]
    · rw [Category.assoc, r.isPullback.w, ← Category.assoc, s.isPullback.w, Category.assoc, h,
        Category.id_comp, Category.comp_id]
  exact ⟨r, s.hom, hr, hs, fun o _ => (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ o.hom) hsr).trans (Category.id_comp _))⟩

/-- Modifications of a bundle with the same restriction have the same classes. -/
theorem SatakeTheory.MainEquivalence.FramedPoint.HasClass.of_comp_eq {k H : Type u} [Field k]
    [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] {P : BunPoint X (hopfGroup k H)} {F : FramedPoint P}
    {A : CommAlgCat.{u} k} {I J : Type u} [Fintype I] [Fintype J]
    {x : J → (testScheme P.algebra ⟶ X)} {y : I → (testScheme P.algebra ⟶ X)}
    {φ : P.algebra →ₐ[k] A} {S : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme A)}
    {o : MapOver (graphsComplementι (paramTuple x φ)) (P.torsor.pullback (offToBase x φ)) S}
    {o' : MapOver (graphsComplementι (paramTuple y φ)) (P.torsor.pullback (offToBase y φ)) S}
    {c : (torsorGrassmannian (hopfGroup k H)).obj A} (h : F.HasClass ⟨φ, S, o⟩ c)
    {s : (P.torsor.pullback (offToBase x φ)).tot ⟶ (P.torsor.pullback (offToBase y φ)).tot}
    (hs : s ≫ P.torsor.pullbackFst _ = P.torsor.pullbackFst _) (ho : s ≫ o'.hom = o.hom) :
    F.HasClass ⟨φ, S, o'⟩ c := by
  obtain ⟨t, a, m, ht, hm, hc⟩ := h
  refine ⟨t ≫ s, a, m, ?_, ?_, hc⟩
  · rw [Category.assoc, hs, ht]
  · rw [hm, Category.assoc, ho]

namespace MainEquivalence.PartialBundle

/-- Two maps with the same restriction come both from an arrow. -/
theorem exists_isOffMap_compOver {k : CommRingCat.{u}} {S : CommAlgCat.{u} k}
    {U X G : Over (Spec k)} [GrpObj G] {p : U ⟶ (algSpec k).obj (op S)} {v : U ⟶ X}
    {P Q : BunPoint X G} {f : S ⟶ P.algebra} {g : S ⟶ Q.algebra}
    {β : restriction (p := p) v P f ⟶ restriction v Q g} {W W' : Over (Spec k)}
    {w : W ⟶ X ⊗ (algSpec k).obj (op Q.algebra)} {w₀ : W ⟶ X ⊗ (algSpec k).obj (op P.algebra)}
    {w' : W' ⟶ X ⊗ (algSpec k).obj (op Q.algebra)} {w₀' : W' ⟶ X ⊗ (algSpec k).obj (op P.algebra)}
    {σ : W' ⟶ W} (hσ : σ ≫ w = w') {r : MapOver σ (P.torsor.pullback w₀') (P.torsor.pullback w₀)}
    (hr : r.hom ≫ P.torsor.pullbackFst w₀ = P.torsor.pullbackFst w₀')
    {C : MapOver w (P.torsor.pullback w₀) Q.torsor → Prop}
    {C' : MapOver w' (P.torsor.pullback w₀') Q.torsor → Prop} (h : ∃ o, IsOffMap β o ∧ C o)
    (hC : ∀ o, C o → C' (r.compOver o hσ)) : ∃ o, IsOffMap β o ∧ C' o := by
  obtain ⟨o, ho, hc⟩ := h
  refine ⟨r.compOver o hσ, fun x y h' => ?_, hC o hc⟩
  have e := ho (x ≫ r.hom) y (h'.trans (Category.assoc _ _ _).symm)
  rwa [Category.assoc, hr] at e

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {S : CommAlgCat.{u} k} {U : Over (Spec (CommRingCat.of k))}
  {p : U ⟶ (algSpec (.of k)).obj (op S)} {v : U ⟶ X} {P Q : BunPoint X (hopfGroup k H)}
  {f : S ⟶ P.algebra} {g : S ⟶ Q.algebra}

/-- **The loops of an arrow** do not depend on the order of the framed points. -/
theorem HasLoops.comp_equiv {β : restriction (p := p) v P f ⟶ restriction v Q g} {I J : Type u}
    [Fintype I] [Fintype J] {F : J → FramedPoint P} {l : J → LoopGroup k H Q.algebra}
    (h : HasLoops β F l) (e : I ≃ J) : HasLoops β (F ∘ e) (l ∘ e) := by
  let x := paramTuple (fun j => (F j).point) β.map.hom
  let y := paramTuple (fun i => ((F ∘ e) i).point) β.map.hom
  have hσ : graphsComplementUnlabel e e.surjective x ≫ graphsComplementι x = graphsComplementι y :=
    graphsComplementUnlabel_ι ..
  have hτ : graphsComplementRelabel e x ≫ graphsComplementι y = graphsComplementι x :=
    graphsComplementRelabel_ι ..
  obtain ⟨r, s, hr, hs, hsr⟩ := P.torsor.exists_mapOver_of_comp_eq
    (w := offToBase (fun j => (F j).point) β.map.hom)
    (w' := offToBase (fun i => ((F ∘ e) i).point) β.map.hom)
    (graphsComplement.hom_ext (by rw [Category.assoc, hσ, hτ, Category.id_comp]))
    (by rw [offToBase, offToBase, ← Category.assoc, hσ])
    (by rw [offToBase, offToBase, ← Category.assoc, hτ])
  exact exists_isOffMap_compOver hσ hr h fun o hl i => (hl (e i)).of_comp_eq hs
    (comp_eq_of_heq (hsr o hσ) rfl rfl rfl .rfl .rfl .rfl)

end MainEquivalence.PartialBundle
