import Canon.Lemmas.ClassicalLanglands.BunG.PointsDescend.Stack
import Canon.Lemmas.LanglandsSpectral.HK.Proofs.HeckeSquare
import Canon.Lemmas.LanglandsSpectral.HK.Proofs.HeckeTwistRestricts
import Canon.Lemmas.LanglandsSpectral.HK.Proofs.SquareRootGerbe
import Canon.Lemmas.LanglandsSpectral.SL.Ran.TupleLoci
import Canon.Lemmas.LanglandsStatement.Whittaker.GerbePointsDescend
import Canon.Lemmas.SatakeTheory.Hecke.Proofs.RootSlice

/-!
# The map over `h'` on the gerbes of roots is universally left adjointable

For a reductive group on a smooth projective curve, a point of the Hecke stack, and a root of the
line on bundles with a point of a scheme locally of finite type, over a reduced algebra, come from
reduced algebras of finite type.  So the map over `h'` on the gerbes of roots has universally left
adjointable de Rham map: its slices at such points do.

## Main results

* `SatakeTheory.Hecke.exists_heckeStack_descended`
* `SatakeTheory.Hecke.isUniversallyLeftAdjointable_deRhamMap_heckeGerbeTarget`
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.SchemeTorsor ClassicalLanglands LanglandsStatement LanglandsSpectral
open DerivedGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace SatakeTheory.Hecke

section Descent

variable {k : Type u} [Field k] (W : ClassicalPrestack k) (Y : Over (Spec (CommRingCat.of k)))
  [LocallyOfFiniteType Y.hom] (κ : Type u) [Finite κ]

/-- **A point with a tuple descends** to a reduced algebra of finite type, once the point does and
points push forward along all maps. -/
theorem exists_descend_with_tuple
    (hlift : ∀ (a : W.obj) {S : CommAlgCat.{u} k} (f : W.p.obj a ⟶ S),
      ∃ (b : W.obj) (φ : a ⟶ b), W.p.IsHomLift f φ)
    {y a : W.obj} (φ : a ⟶ y) (ha : Algebra.FiniteType k (W.p.obj a))
    (hy : IsReduced (W.p.obj y)) (c : κ → ((algSpec (CommRingCat.of k)).obj (op (W.p.obj y)) ⟶ Y)) :
    ∃ (b : W.obj) (χ : b ⟶ y)
      (c₀ : κ → ((algSpec (CommRingCat.of k)).obj (op (W.p.obj b)) ⟶ Y)),
      Algebra.FiniteType k (W.p.obj b) ∧ IsReduced (W.p.obj b) ∧
        ∀ i, (algSpec (CommRingCat.of k)).map (W.p.map χ).op ≫ c₀ i = c i := by
  let f : W.p.obj a →ₐ[k] W.p.obj y := (W.p.map φ).hom
  obtain ⟨S, hS, c₀, hc₀⟩ := exists_tuple_descends Y κ (A := W.p.obj y) c
    ⟨f.range, Algebra.map_top f ▸ ha.out.map f⟩
  let g : W.p.obj a ⟶ (ReducedPoints.diagram _).obj S :=
    CommAlgCat.ofHom ((Subalgebra.inclusion hS).comp f.rangeRestrict)
  obtain ⟨b, m, hm⟩ := hlift a g
  have hb : W.p.obj b = (ReducedPoints.diagram _).obj S := IsHomLift.codomain_eq W.p g m
  obtain ⟨χ, ⟨hχ, -⟩, -⟩ := ClassicalPrestack.existsUnique_factor W m φ
    (eqToHom hb ≫ (ReducedPoints.cocone (W.p.obj y)).ι.app S) (by
      rw [IsHomLift.fac' W.p g m]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      exact CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl))
  refine ⟨b, χ, fun i => (algSpec (CommRingCat.of k)).map (eqToHom hb.symm).op ≫ c₀ i, ?_, ?_,
    fun i => ?_⟩
  · exact hb ▸ ReducedPoints.finiteType_diagram _ S
  · exact hb ▸ ReducedPoints.isReduced_diagram _ S
  · rw [hχ, op_comp, Functor.map_comp, Category.assoc, ← Category.assoc
      ((algSpec (CommRingCat.of k)).map (eqToHom hb).op), ← Functor.map_comp, ← op_comp,
      eqToHom_trans, eqToHom_refl]
    simp only [op_id, CategoryTheory.Functor.map_id, Category.id_comp]
    exact hc₀ i

end Descent

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {ι : Type u} [Fintype ι]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)

include hG

/-- **The points of the Hecke stack over reduced algebras come from algebras of finite type.** -/
theorem exists_heckeStack_descended
    (h : (heckeStack X ((Spec (.of H)).asOver (Spec (.of k))) ι).obj)
    (hh : IsReduced ((heckeStack X ((Spec (.of H)).asOver (Spec (.of k))) ι).p.obj h)) :
    ∃ v : (heckeStack X ((Spec (.of H)).asOver (Spec (.of k))) ι).obj, Nonempty (v ⟶ h) ∧
      Algebra.FiniteType k ((heckeStack X ((Spec (.of H)).asOver (Spec (.of k))) ι).p.obj v) ∧
        IsReduced ((heckeStack X ((Spec (.of H)).asOver (Spec (.of k))) ι).p.obj v) := by
  have : LocallyOfFiniteType X.hom := inferInstance
  let y : (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).obj :=
    (heckeModified X _ ι).obj h
  obtain ⟨a, φ, ha, -⟩ := BunG.exists_descend_bunStack X hG y
  obtain ⟨b, χ, x, hb, hb', hx⟩ := exists_descend_with_tuple _ X ι
    (fun a _ f => BunPoint.exists_lift a f) φ ha hh (HeckePoint.points h)
  let z : (targetSlice b x).obj := ⟨h, χ, (funext hx).symm⟩
  obtain ⟨w, ⟨m⟩, hw, hw'⟩ :=
    (isUniversallyLeftAdjointable_targetSlicePoints_and_descended (b := b) (x := x) hG hb hb').2
      z hh
  exact ⟨w.1, ⟨m.1⟩, hw, hw'⟩

variable (L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))))
  {Hl : ClassicalPrestack k} (ρ : StackLine Hl)
  (r : (heckeStack X ((Spec (.of H)).asOver (Spec (.of k))) ι).toBasedCategory ⥤ᵇ
    Hl.toBasedCategory)
  {T : Over (Spec (CommRingCat.of k))} [LocallyOfFiniteType T.hom] {κ : Type u} [Finite κ]
  (g : (pointsStack T κ).toBasedCategory ⥤ᵇ (pointsStack X ι).toBasedCategory)
  (φ : StackLine.Iso ((L.pullback (heckeSource X _ ι)).tensor (ρ.pullback r))
    (L.pullback (heckeModified X _ ι)))

/-- **The map over `h'`** on the gerbes of roots, over tuples of points of a scheme locally of
finite type, **has universally left adjointable de Rham map**. -/
theorem isUniversallyLeftAdjointable_deRhamMap_heckeGerbeTarget :
    Prestack.IsUniversallyLeftAdjointable
      (ClassicalPrestack.deRhamMap (heckeGerbeTarget L ρ r g φ)) := by
  have := quasicategory_dgAlgebra k
  have : SSet.InnerFibration (moduleFamilyProj k) :=
    (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have hM := isUniversallyLeftAdjointable_deRhamMap_squareRootGerbeProj (ρ.pullback r)
    fun h hh => exists_heckeStack_descended hG h hh
  refine isUniversallyLeftAdjointable_deRhamMap_of_slices _ fun y hy => ?_
  obtain ⟨Q, ⟨A', s⟩, i, hi⟩ := y
  let A : CommAlgCat.{u} k := BunPoint.algebra Q.point
  change IsReduced A at hy
  have hA : A' = A := ClassicalPrestack.FiberProductPoint.base_eq
    (⟨Q, ⟨A', s⟩, i, hi⟩ :
      ClassicalPrestack.FiberProductPoint (squareRootGerbe L).toFinal (pointsStack T κ).toFinal)
  obtain ⟨a, χ₀, ha, -⟩ := BunG.exists_descend_bunStack X hG Q.point
  obtain ⟨G, hG'⟩ := (Module.Finite.fg_top :
    (⊤ : Submodule ((bunStack X _).p.obj Q.point) Q.root).FG)
  obtain ⟨Q₀, μ, -, hft, -, -, -⟩ := SquareRootPoint.exists_descend_families Q χ₀ ha G G hG' hG'
  obtain ⟨ℓ, χ, c₀, hℓ, hℓ', hc⟩ := exists_descend_with_tuple (squareRootGerbe L) T κ
    (fun P _ f => SquareRootPoint.exists_lift P f) (a := Q₀) (y := Q) μ hft hy
    fun j => (algSpec (CommRingCat.of k)).map (eqToHom hA).op ≫ s j
  let q : BunPoint.algebra (SquareRootPoint.point ℓ) ⟶ A' :=
    (squareRootGerbe L).p.map χ ≫ eqToHom hA.symm
  let u : timePoint L ℓ c₀ ⟶ (⟨A', s⟩ : (pointsStack T κ).obj) :=
    CategoryOfElements.homMk _ _ q (funext fun j => by
      change (algSpec (CommRingCat.of k)).map q.op ≫ c₀ j = s j
      rw [show q.op = (eqToHom hA.symm).op ≫ ((squareRootGerbe L).p.map χ).op from rfl,
        Functor.map_comp, Category.assoc, hc j, ← Category.assoc, ← Functor.map_comp, ← op_comp,
        eqToHom_trans, eqToHom_refl]
      simp)
  refine ⟨rootedPoint L ℓ c₀, ⟨{ fst := χ, snd := u, w := ?_ }⟩,
    isUniversallyLeftAdjointable_sliceMap_heckeGerbeTarget L ρ r g φ ℓ c₀ hG hℓ hℓ' hM⟩
  have hi' := IsHomLift.fac' (ClassicalPrestack.base k).p
    (𝟙 ((squareRootGerbe L).p.obj Q)) i.hom
  change (squareRootGerbe L).p.map χ ≫ i.hom = 𝟙 _ ≫ q
  rw [Category.id_comp]
  refine (congrArg (_ ≫ ·) hi').trans ?_
  simp [q]

/-- **The push-forward along `h'`**: pullback of crystals along the map over `h'` has a left
adjoint which satisfies the projection formula, carries twisted crystals to half-twisted ones and
commutes with base change. -/
theorem heckePushforward_clauses :
    let pull {Y Z : ClassicalPrestack k} (F : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory) :=
      Prestack.underlyingPullback (ClassicalPrestack.deRhamMap F)
    InfinityCat.HasLinearLeftAdjoint (Prestack.qcohProj _) (Prestack.qcohProj _)
        (Prestack.pullback (ClassicalPrestack.deRhamMap (heckeGerbeTarget L ρ r g φ))) ∧
      InfinityCat.LeftAdjointRestricts (pull (heckeGerbeTarget L ρ r g φ))
        (heckeTwisted L ρ r g) (halfTwistedProd L (pointsStack T κ)) ∧
      ∀ (T' : Over (Spec (CommRingCat.of k))) (_ : LocallyOfFiniteType T'.hom)
        (t : (pointsStack T' κ).toBasedCategory ⥤ᵇ (pointsStack T κ).toBasedCategory),
        InfinityCat.LeftAdjointsCommute (pull (heckeGerbeTarget L ρ r g φ))
          (pull (heckeGerbeTarget L ρ r (t.comp g) φ))
          (pull (heckeGerbeBaseChange L ρ r g t)) (pull (rootGerbeBaseChange L t)) :=
  have hU := isUniversallyLeftAdjointable_deRhamMap_heckeGerbeTarget hG L ρ r g φ
  ⟨hasLinearLeftAdjoint_pullback hU, leftAdjointRestricts_heckeGerbeTarget L ρ r g φ hU,
    fun _ _ t => leftAdjointsCommute_heckeGerbeTarget L ρ r g t φ hU
      (isUniversallyLeftAdjointable_deRhamMap_heckeGerbeTarget hG L ρ r (t.comp g) φ)⟩

end SatakeTheory.Hecke
