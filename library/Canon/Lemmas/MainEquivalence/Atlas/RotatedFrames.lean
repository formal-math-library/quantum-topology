import Canon.Lemmas.MainEquivalence.Atlas.FramedPoints
import Canon.MainEquivalence.RotatedBundle
import Canon.MainEquivalence.TorsorTwist

/-!
# Rotations of bundles with sections

A point of `Bun_{N,F}` with sections over those of the torus bundle on two charts stays such a point
if the identification of its torus bundle is multiplied by a point of the torus: the sections are
moved by the inverse of this point, and the transition is conjugated.

## Main definitions and results

* `LanglandsStatement.FramedPoint.rotate`: the rotated point with its sections.
* `LanglandsStatement.FramedPoint.group_comp_group_eq`: rotation by a central point.
* `LanglandsStatement.FramedPoint.exists_hom_rotate`: a family whose transition is rotated.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
open BeilinsonDrinfeldGrassmannian ClassicalLanglands HopfAlgebra HopfAlgebra.BorelTorus
open BunUnipotent BunUnipotent.Cospan PositiveGradedBialgebra
open scoped MonObj

/-- Equivariant maps out of a torsor with sections on two pieces are determined on the sections. -/
theorem AlgebraicGeometry.SchemeTorsor.equivariant_hom_ext {B : Scheme.{u}} {G : Over B} [GrpObj G]
    [Flat G.hom] [LocallyOfFinitePresentation G.hom] {Y V₀ V₁ D : Over B} {j₀ : V₀ ⟶ Y}
    {j₁ : V₁ ⟶ Y} {i₀ : D ⟶ V₀} {i₁ : D ⟶ V₁} (E : SchemeTorsor G Y)
    (hD : IsPullback i₀ i₁ j₀ j₁) (hV : IsOpenPair j₀ j₁) {e₀ : V₀ ⟶ E.tot} {e₁ : V₁ ⟶ E.tot}
    (he₀ : e₀ ≫ E.proj = j₀) (he₁ : e₁ ≫ E.proj = j₁) {g : D ⟶ G}
    (hg : i₁ ≫ e₁ = lift (i₀ ≫ e₀) g ≫ E.act) {X : Over B} (a : GrpObj.RightAction G X)
    {u v : E.tot ⟶ X} (hu : E.act ≫ u = lift (fst E.tot G ≫ u) (snd E.tot G) ≫ a.act)
    (hv : E.act ≫ v = lift (fst E.tot G ≫ v) (snd E.tot G) ≫ a.act) (h₀ : e₀ ≫ u = e₀ ≫ v)
    (h₁ : e₁ ≫ u = e₁ ≫ v) : u = v :=
  (existsUnique_desc_sections E hD hV he₀ he₁ hg a (e₀ ≫ u) (e₁ ≫ u) (by
    rw [reassoc_of% hg, hu, comp_lift_assoc, lift_fst_assoc, lift_snd, Category.assoc])).unique
      ⟨hu, rfl, rfl⟩ ⟨hv, h₀.symm, h₁.symm⟩

namespace LanglandsStatement.FramedPoint

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X}
  {C : Over (Spec (CommRingCat.of k))} {F : SchemeTorsor P.torusGroup C}
  {R₀ R₁ R : CommAlgCat.{u} k} {a₀ : R₀ ⟶ R} {a₁ : R₁ ⟶ R}
  {r : AddMonoidAlgebra k X →ₐc[k] H ⧸ P.borel} {c : TwoCharts X C F R₀ R₁ R a₀ a₁}

/-- A point of the torus over the parameters, in the Borel subgroup over a chart. -/
abbrev chartTorus (P : BorelTorus k H X) (S : CommAlgCat.{u} k) {A : CommAlgCat.{u} k}
    (t : Multiplicative X →* A) : affineBase ((chartFunctor S).obj A) ⟶ P.borelGroup :=
  (affineMap (chartRight S A) ≫ charPoint t) ≫ P.torusInclusion

/-- Points of the torus are restricted to points of the torus. -/
theorem chartMap_chartTorus {S S' A : CommAlgCat.{u} k} (a : S ⟶ S') (t : Multiplicative X →* A) :
    affineMap ((chartMap a).app A) ≫ chartTorus P S t = chartTorus P S' t := by
  rw [← Category.assoc, ← affineMap_comp_assoc, chartRight_chartMap]

variable (hinj : Function.Injective P.productHom) (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1)

include hinj hr in
/-- The section moved by the inverse lies over the section of the torus bundle. -/
theorem lift_chartTorus_inv_toFixed (a : BunUnipotentPoint P C F)
    (t : Multiplicative X →* a.borel.algebra) {S : CommAlgCat.{u} k} {j : affineBase S ⟶ C}
    {x : affineBase ((chartFunctor S).obj a.borel.algebra) ⟶ a.borel.torsor.tot}
    (hx : x ≫ a.borel.torsor.proj = chartIncl j a.borel.algebra) :
    (lift x (chartTorus P S t)⁻¹ ≫ a.borel.torsor.act) ≫
        lift a.toFixed (a.borel.torsor.proj ≫ snd _ _ ≫ charPoint t) ≫ F.act = x ≫ a.toFixed := by
  have h := ((inducesTorusTorsor_iff hinj hr).1 a.fixed).2
  have e := F.action.act_mul (x ≫ a.toFixed) (affineMap (chartRight S a.borel.algebra) ≫
    charPoint t)⁻¹ (affineMap (chartRight S a.borel.algebra) ≫ charPoint t)
  rw [inv_mul_cancel, F.action.act_one_point] at e
  refine Eq.trans ?_ e.symm
  rw [comp_lift_assoc, Category.assoc, h, Category.assoc, reassoc_of% a.borel.torsor.act_proj,
    comp_lift_assoc, lift_fst_assoc, lift_fst_assoc, lift_snd_assoc, reassoc_of% hx,
    chartIncl_snd_assoc, GrpObj.inv_comp, Category.assoc, torusInclusion_borelProjection hr,
    Category.comp_id]

/-- **The rotation of a point with sections.** -/
def rotate (Y : FramedPoint r c) (t : Multiplicative X →* Y.point.borel.algebra) :
    FramedPoint r c where
  point := Y.point.rotate t
  transition := (CharacterAction.conjugation P.isNormalised_radical).act
    ((chartRight R Y.point.borel.algebra).hom.toRingHom.toMonoidHom.comp t) Y.transition
  sect₀ := lift Y.sect₀ (chartTorus P R₀ t)⁻¹ ≫ Y.point.borel.torsor.act
  sect₁ := lift Y.sect₁ (chartTorus P R₁ t)⁻¹ ≫ Y.point.borel.torsor.act
  isTransition := by
    have h := (inducesTorusTorsor_iff hinj hr).1 (Y.point.rotate t).fixed
    have hY := Y.isTransition
    refine ⟨h.2, h.1, ?_, ?_, ?_, ?_, ?_⟩
    · exact (SchemeTorsor.lift_act_proj _ _ _).trans hY.lift₀_proj
    · exact (SchemeTorsor.lift_act_proj _ _ _).trans hY.lift₁_proj
    · exact (lift_chartTorus_inv_toFixed hinj hr _ t hY.lift₀_proj).trans hY.lift₀_map
    · exact (lift_chartTorus_inv_toFixed hinj hr _ t hY.lift₁_proj).trans hY.lift₁_map
    · let A := Y.point.borel.algebra
      let N := radicalPoint _ Y.transition ≫ P.radicalInclusion
      let N' := radicalPoint _ ((CharacterAction.conjugation P.isNormalised_radical).act
        ((chartRight R A).hom.toRingHom.toMonoidHom.comp t) Y.transition) ≫ P.radicalInclusion
      let τ := (c.frame A).point ≫ P.torusInclusion
      have hN : N' * chartTorus P R t = chartTorus P R t * N := by
        rw [chartTorus, affineMap_charPoint]
        exact radicalPoint_act _ _
      have hτ : τ * chartTorus P R t = chartTorus P R t * τ := by
        rw [chartTorus, ← MonObj.mul_comp, ← MonObj.mul_comp]
        exact congrArg (· ≫ P.torusInclusion) (mul_comm (G := _ ⟶ P.torusGroup) _ _)
      have e : N * τ * (chartTorus P R t)⁻¹ = (chartTorus P R t)⁻¹ * (N' * τ) := by
        rw [mul_inv_eq_iff_eq_mul, mul_assoc, mul_assoc, hτ, ← mul_assoc N', hN, mul_assoc,
          inv_mul_cancel_left]
      change (c.frame A).res₁ ≫ lift Y.sect₁ (chartTorus P R₁ t)⁻¹ ≫ Y.point.borel.torsor.act =
        lift ((c.frame A).res₀ ≫ lift Y.sect₀ (chartTorus P R₀ t)⁻¹ ≫ Y.point.borel.torsor.act)
          (N' * τ) ≫ Y.point.borel.torsor.act
      rw [comp_lift_assoc, comp_lift_assoc, hY.transition, GrpObj.comp_inv, GrpObj.comp_inv,
        chartMap_chartTorus, chartMap_chartTorus, ← Y.point.borel.torsor.action.act_mul,
        ← Y.point.borel.torsor.action.act_mul, e]

variable {a b : BunUnipotentPoint P C F} {u : b.borel.torsor.tot ⟶ a.borel.torsor.tot}
  {v : b.group.tot ⟶ a.group.tot}

/-- The values on a section of the group bundle of a map that moves a section by a point. -/
theorem toGroup_comp_of_lift_inv {D : Over (Spec (CommRingCat.of k))}
    (hu : b.borel.torsor.act ≫ u = lift (fst _ _ ≫ u) (snd _ _) ≫ a.borel.torsor.act)
    (huv : u ≫ a.toGroup = b.toGroup ≫ v) {x : D ⟶ b.borel.torsor.tot}
    {y : D ⟶ a.borel.torsor.tot} {g : D ⟶ P.borelGroup}
    (h : (lift x g⁻¹ ≫ b.borel.torsor.act) ≫ u = y) :
    (x ≫ b.toGroup) ≫ v = lift (y ≫ a.toGroup) (g ≫ P.borelInclusion) ≫ a.group.act := by
  have e := b.borel.torsor.action.act_mul x g⁻¹ g
  rw [inv_mul_cancel, b.borel.torsor.action.act_one_point] at e
  have e' : x ≫ u = lift y g ≫ a.borel.torsor.act := by
    conv_lhs => rw [e]
    rw [Category.assoc, hu, comp_lift_assoc, lift_fst_assoc, lift_snd, h]
  rw [Category.assoc, ← huv, ← Category.assoc, e', Category.assoc, a.inducesGroup.equivariant,
    comp_lift_assoc, lift_fst_assoc, lift_snd_assoc]

variable [Algebra.FiniteType k H] {Y Z : FramedPoint r c}
  {t : Multiplicative X →* Z.point.borel.algebra} {s : Y.point ⟶ Z.point.rotate t}
  {τ : Z.point ⟶ Z.point}

open SatakeTheory.MainEquivalence in
/-- **Rotation by a central point.** -/
theorem group_comp_group_eq (hs : IsArrow (Y' := Z.rotate hinj hr t) s 1) (hτ : IsArrow τ 1)
    (hm : s.borel.map ≫ τ.borel.map = s.borel.map) {Q : Over (Spec (CommRingCat.of k))} [GrpObj Q]
    {j : Q ⟶ P.ambientGroup} [IsMonHom j] (hj : SchemeTorsor.IsCentralPoint j) (z : 𝟙_ _ ⟶ Q)
    (hz : affineMap τ.borel.map ≫ charPoint t ≫ P.torusInclusion ≫ P.borelInclusion =
      (charPoint t ≫ P.torusInclusion ≫ P.borelInclusion) * (toUnit _ ≫ z ≫ j)) :
    s.group ≫ τ.group = centralHom hj z Y.point.groupPoint ≫ s.group := by
  have key {S : CommAlgCat.{u} k}
      {x : affineBase ((chartFunctor S).obj Z.point.borel.algebra) ⟶ Z.point.borel.torsor.tot}
      {y : affineBase ((chartFunctor S).obj Z.point.borel.algebra) ⟶ Y.point.borel.torsor.tot}
      (hy : affineMap ((chartFunctor S).map τ.borel.map) ≫ y = y)
      (hs' : (lift x (chartTorus P S t)⁻¹ ≫ Z.point.borel.torsor.act) ≫ s.borel.torsor.hom = y)
      (hτ' : x ≫ τ.borel.torsor.hom = affineMap ((chartFunctor S).map τ.borel.map) ≫ x) :
      (x ≫ Z.point.toGroup) ≫ τ.group.torsor.hom ≫ s.group.torsor.hom =
        (x ≫ Z.point.toGroup) ≫ s.group.torsor.hom ≫
          (Y.point.group.translateBy (hj.comp (toUnit _ ≫ z))).hom := by
    have eτ : (x ≫ Z.point.toGroup) ≫ τ.group.torsor.hom =
        affineMap ((chartFunctor S).map τ.borel.map) ≫ x ≫ Z.point.toGroup := by
      rw [Category.assoc, ← τ.hom_toGroup, reassoc_of% hτ']
    have es := toGroup_comp_of_lift_inv (b := Z.point) s.borel.torsor.act_hom s.hom_toGroup hs'
    have h₂ : affineMap ((chartFunctor S).map τ.borel.map) ≫ chartTorus P S t ≫ P.borelInclusion =
        (chartTorus P S t ≫ P.borelInclusion) * (toUnit _ ≫ z ≫ j) := by
      simp only [Category.assoc]
      rw [← affineMap_comp_assoc, chartRight_map, affineMap_comp_assoc, hz, MonObj.comp_mul,
        comp_toUnit_assoc]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ s.group.torsor.hom) eτ).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) es).trans ?_)))
    refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) es)).symm
    rw [comp_lift_assoc, h₂, reassoc_of% hy, Y.point.group.action.act_mul]
    refine Eq.trans ?_ (comp_lift_assoc _ _ _ _).symm
    simp only [Category.assoc, Category.comp_id, comp_toUnit_assoc]
  refine BunPoint.Hom.ext ((congrArg₂ (· ≫ ·) s.group_map τ.group_map).trans
    (hm.trans (s.group_map.symm.trans (Category.id_comp _).symm))) ?_
  have := BunUnipotentPoint.locallyOfFinitePresentation_ambientGroup_hom (P := P)
  have : Flat P.ambientGroup.hom := inferInstance
  have hone {A : CommAlgCat.{u} k} {D : Over (Spec (CommRingCat.of k))}
      (E : SchemeTorsor P.borelGroup D) (x : affineBase A ⟶ E.tot) :
      lift x (radicalPoint A 1 ≫ P.radicalInclusion) ≫ E.act = x := by
    rw [map_one, MonObj.one_comp, E.action.act_one_point]
  have hy {S : CommAlgCat.{u} k}
      (y : affineBase ((chartFunctor S).obj Y.point.borel.algebra) ⟶ Y.point.borel.torsor.tot) :
      affineMap ((chartFunctor S).map τ.borel.map) ≫ affineMap ((chartFunctor S).map s.borel.map) ≫
        y = affineMap ((chartFunctor S).map s.borel.map) ≫ y :=
    (affineMap_comp_assoc _ _ y).symm.trans (congrArg (affineMap · ≫ y)
      (((chartFunctor S).map_comp _ _).symm.trans (congrArg (chartFunctor S).map hm)))
  have hw := Z.point.inducesGroup
  have hZ := Z.isTransition
  refine SchemeTorsor.equivariant_hom_ext Z.point.group (c.frame _).isPullback
    (c.frame _).isOpenPair (e₀ := Z.sect₀ ≫ Z.point.toGroup) (e₁ := Z.sect₁ ≫ Z.point.toGroup)
    ?_ ?_ (g := ((radicalPoint _ Z.transition ≫ P.radicalInclusion) *
      ((c.frame _).point ≫ P.torusInclusion)) ≫ P.borelInclusion) ?_ Y.point.group.action
    (s.group ≫ τ.group).torsor.act_hom (centralHom hj z Y.point.groupPoint ≫ s.group).torsor.act_hom
    (key (hy Y.sect₀) (hs.sect₀.trans (hone _ _)) (hτ.sect₀.trans (hone _ _)))
    (key (hy Y.sect₁) (hs.sect₁.trans (hone _ _)) (hτ.sect₁.trans (hone _ _)))
  · rw [Category.assoc, hw.comp_proj, Category.comp_id, hZ.lift₀_proj]
  · rw [Category.assoc, hw.comp_proj, Category.comp_id, hZ.lift₁_proj]
  · exact ((reassoc_of% hZ.transition) _).trans
      ((SchemeTorsor.lift_act_induced _ Z.point.group.action hw.equivariant _ _).trans
        (congrArg (lift · _ ≫ Z.point.group.act) (Category.assoc _ _ _)))

include hinj hr in
omit [Algebra.FiniteType k H] in
/-- A morphism over one that keeps the sections keeps the sections. -/
theorem isArrow_one_of_comp {i : Y.point ⟶ Z.point} (hi : IsArrow i 1)
    (hZ : (P.radicalCospan a₀ a₁ c.point).M.map i.borel.map Y.transition = Z.transition)
    (h : i ≫ τ = i) : IsArrow τ 1 := by
  let d := P.radicalCospan a₀ a₁ c.point
  obtain ⟨q, ⟨hq, hqc⟩, -⟩ := existsUnique_isArrow hinj hr τ
  have h₁ : d.mapArrow τ.borel.map 1 = 1 := Prod.ext (map_one _) (map_one _)
  have hm : i.borel.map ≫ τ.borel.map = i.borel.map := congrArg (·.borel.map) h
  have hq' : IsArrow i q := by
    have := hi.comp hq
    rwa [h₁, one_mul, h] at this
  obtain rfl : q = 1 := (existsUnique_isArrow hinj hr i).unique ⟨hq', by
    rw [← hZ, map_map, hm, hZ] at hqc
    rwa [hZ]⟩ ⟨hi, by
    rw [hZ]
    exact carries_one _⟩
  exact hq

variable [CharZero k] [DecidableEq X] {deg : X →+ ℤ}

open SatakeTheory.MainEquivalence in
include hinj hr in
/-- **A family whose transition is rotated** is the image of a rotated constant family. -/
theorem exists_hom_rotate
    (hA : IsPositiveGrading deg (CharacterAction.conjugation P.isNormalised_radical).grading)
    (Y : FramedPoint r c) {B : CommAlgCat.{u} k} (f φ : Y.point.borel.algebra ⟶ B)
    (t : Multiplicative X →* B) (h : (P.radicalCospan a₀ a₁ c.point).M.map φ Y.transition =
      (CharacterAction.conjugation P.isNormalised_radical).act
        ((chartRight R B).hom.toRingHom.toMonoidHom.comp t)
        ((P.radicalCospan a₀ a₁ c.point).M.map f Y.transition)) :
    ∃ (b : BunUnipotentPoint P C F) (e : B ≃ₐ[k] b.borel.algebra) (i : Y.point ⟶ b)
      (s : Y.point ⟶ b.rotate (e.toAlgHom.toMonoidHom.comp t)),
      (∀ x, i.borel.map x = e (f x)) ∧ (∀ x, s.borel.map x = e (φ x)) ∧
        ∀ τ : b ⟶ b, i ≫ τ = i → s.borel.map ≫ τ.borel.map = s.borel.map →
          ∀ {Q : Over (Spec (CommRingCat.of k))} [GrpObj Q] {j : Q ⟶ P.ambientGroup} [IsMonHom j]
            (hj : SchemeTorsor.IsCentralPoint j) (z : 𝟙_ _ ⟶ Q), affineMap τ.borel.map ≫
              charPoint (e.toAlgHom.toMonoidHom.comp t) ≫ P.torusInclusion ≫ P.borelInclusion =
                (charPoint (e.toAlgHom.toMonoidHom.comp t) ≫ P.torusInclusion ≫
                  P.borelInclusion) * (toUnit _ ≫ z ≫ j) →
              s.group ≫ τ.group = centralHom hj z Y.point.groupPoint ≫ s.group := by
  let d := P.radicalCospan a₀ a₁ c.point
  obtain ⟨Z, rfl, hZ⟩ := exists_transition_eq r c hA hinj hr B (d.M.map f Y.transition)
  replace hZ : d.M.map f Y.transition = Z.transition := hZ
  obtain ⟨i, ⟨hi, hi'⟩, -⟩ := existsUnique_hom hA hinj hr (q := 1) f (by
    rw [hZ]
    exact carries_one _)
  have hφ : d.M.map φ Y.transition = (Z.rotate hinj hr t).transition :=
    h.trans (congrArg _ hZ)
  obtain ⟨s, ⟨hs, hs'⟩, -⟩ := existsUnique_hom (Y' := Z.rotate hinj hr t) hA hinj hr (q := 1) φ
    ((congrArg (fun m ↦ d.Carries (Z.rotate hinj hr t).transition m 1) hφ).mpr (carries_one _))
  refine ⟨Z.point, .refl, i, s, fun x ↦ by rw [hi]; rfl, fun x ↦ by rw [hs]; rfl,
    fun τ hτ hm Q _ j _ hj z hz ↦ ?_⟩
  exact group_comp_group_eq hinj hr hs' (isArrow_one_of_comp hinj hr hi' (by rw [hi, hZ]) hτ) hm hj
    z hz

end LanglandsStatement.FramedPoint
