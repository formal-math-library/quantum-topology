import Canon.AlgebraicGeometry.EtaleCohomology.Stalk
import Canon.Lemmas.StatementNotions.WebsterWilliamson.SmallSite.LocallyConstant
import Mathlib.AlgebraicGeometry.Sites.EtalePoint

/-!
# Stalks of locally constant étale sheaves

If near a point every section of an abelian étale sheaf is equal to exactly one section in a group,
then this group is the stalk.

## Main results

* `WebsterWilliamson.SmallSite.toPresheafFiber_eq_iff`: sections with the same germ.
* `WebsterWilliamson.SmallSite.IsBasisOver.finite_sheafFiber`,
  `WebsterWilliamson.SmallSite.IsBasisOver.finite`: finite stalks are finite groups of sections.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry Scheme

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace WebsterWilliamson.SmallSite

variable {X : Scheme.{u}} {G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} {T : X.Etale}
  {Ω : Type u} [Field Ω] [IsSepClosed Ω] {s : Spec (.of Ω) ⟶ X}

/-- Two sections have the same germ at a geometric point if and only if their difference vanishes
near its image. -/
theorem toPresheafFiber_eq_iff (t : (pointSmallEtale s).fiber.obj T) {d d' : G.obj.obj (op T)} :
    (pointSmallEtale s).toPresheafFiber T t G.obj d =
        (pointSmallEtale s).toPresheafFiber T t G.obj d' ↔
      VanishesNear (d - d') (t.left (default : Spec (.of Ω))) := by
  rw [(pointSmallEtale s).toPresheafFiber_eq_iff']
  constructor
  · rintro ⟨S, a, y, rfl, h⟩
    exact ⟨S, a, by rw [map_sub, h, sub_self], y.left (default : Spec (.of Ω)), rfl⟩
  · rintro ⟨S, a, h, x, hx⟩
    obtain ⟨l, hl, -⟩ := exists_fac_of_etale_of_isSepClosed a.left t.left x hx
    refine ⟨S, a, Over.homMk l ?_, Over.OverMorphism.ext hl, by rwa [map_sub, sub_eq_zero] at h⟩
    exact (congrArg (l ≫ ·) (MorphismProperty.Over.w a)).symm.trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ T.hom) hl).trans (Over.w t)))

/-- A geometric point whose image comes from an étale scheme lifts to this scheme. -/
theorem exists_fiber {x : T.left} (hx : T.hom x = s default) :
    ∃ t : (pointSmallEtale s).fiber.obj T, t.left (default : Spec (.of Ω)) = x := by
  obtain ⟨l, hl, hx⟩ := exists_fac_of_etale_of_isSepClosed T.hom s x hx
  exact ⟨Over.homMk l hl, hx⟩

/-- A sheaf has finite stalks where a finite group contains all its sections near every point. -/
theorem IsBasisOver.finite_sheafFiber {Z : Set X} {C : AddSubgroup (G.obj.obj (op T))} [Finite C]
    (hC : IsBasisOver G Z C) (hZ : s default ∈ Z) (hT : s default ∈ Set.range T.hom) :
    Finite (((pointSmallEtale s).sheafFiber (A := AddCommGrpCat.{u})).obj G) := by
  obtain ⟨x, hx⟩ := hT
  obtain ⟨t, rfl⟩ := exists_fiber hx
  let Φ := pointSmallEtale s
  refine .of_surjective (fun c : C ↦ Φ.toPresheafFiber T t G.obj c) fun p ↦ ?_
  obtain ⟨S, y, d, rfl⟩ := Φ.toPresheafFiber_jointly_surjective p
  obtain ⟨⟨R, r⟩, ⟨f, hf⟩, ⟨g, hg⟩, -⟩ := IsCofilteredOrEmpty.cone_objs (C := Φ.fiber.Elements)
    ⟨T, t⟩ ⟨S, y⟩
  have hf : Φ.fiber.map f r = t := hf
  have hg : Φ.fiber.map g r = y := hg
  have hr : r.left ≫ R.hom = s := Over.w r
  obtain ⟨c, hc, -⟩ := hC f (G.obj.map g.op d) (r.left (default : Spec (.of Ω)))
    (((Scheme.Hom.comp_apply ..).symm.trans
      (congrArg (fun q : Spec (.of Ω) ⟶ X ↦ q default) hr)).symm ▸ hZ)
  refine ⟨c, ?_⟩
  have := (toPresheafFiber_eq_iff r).2 hc
  rw [Φ.toPresheafFiber_w_apply, Φ.toPresheafFiber_w_apply, hf, hg] at this
  exact this.symm

/-- If the stalks of a sheaf are finite, then a group that contains all the sections of the inverse
image near every point is finite. -/
theorem IsBasisOver.finite {Y : Scheme.{u}} {π : Y ⟶ X} {W : Y.Etale}
    {C : AddSubgroup ((inverseImage π G).obj.obj (op W))}
    (hC : IsBasisOver (inverseImage π G) Set.univ C) (w : Spec (.of Ω) ⟶ W.left)
    (h : Finite (((pointSmallEtale (w ≫ W.hom ≫ π)).sheafFiber (A := AddCommGrpCat.{u})).obj G)) :
    Finite C := by
  by_contra hC'
  rw [not_finite_iff_infinite] at hC'
  let Φ := pointSmallEtale (w ≫ W.hom ≫ π)
  let M : AddCommGrpCat.{u} := Φ.presheafFiber.obj G.obj
  have : Finite M := h
  obtain ⟨A, hA⟩ := Infinite.exists_subset_card_eq C (Nat.card M + 1)
  obtain ⟨S, a, U, b, s, ⟨x, hx⟩, hs⟩ := exists_forall_pullSection_eq (fun c : A ↦ c.1.1)
    (w default)
  let a' : S.left ⟶ W.left := a.left
  let b' : S.left ⟶ pullback U.hom π := b.left
  have ha : a' ≫ W.hom = S.hom := MorphismProperty.Over.w a
  have hb : b' ≫ pullback.snd U.hom π = S.hom := MorphismProperty.Over.w b
  obtain ⟨l, hl, -⟩ : ∃ l, l ≫ a' = w ∧ _ := exists_fac_of_etale_of_isSepClosed a.left w x hx
  let t : Φ.fiber.obj U := Over.homMk (l ≫ b' ≫ pullback.fst U.hom π) <| by
    change (l ≫ b' ≫ pullback.fst U.hom π) ≫ U.hom = w ≫ W.hom ≫ π
    simp only [Category.assoc, pullback.condition, reassoc_of% hb, ← ha, ← hl]
  have key : Function.Injective fun c : A ↦ (Φ.toPresheafFiber U t G.obj (s c) : M) := by
    intro c c' h
    have := vanishesNear_map_iff.2 (vanishesNear_pullSection_iff.2 ((toPresheafFiber_eq_iff t).1 h))
    rw [map_sub, map_sub, hs, hs] at this
    exact Subtype.ext (hC.eq a trivial this)
  have : Nat.card A ≤ Nat.card M := Nat.card_le_card_of_injective _ key
  rw [Nat.card_eq_finsetCard, hA] at this
  exact this.not_gt (Nat.lt_succ_self _)

end WebsterWilliamson.SmallSite
