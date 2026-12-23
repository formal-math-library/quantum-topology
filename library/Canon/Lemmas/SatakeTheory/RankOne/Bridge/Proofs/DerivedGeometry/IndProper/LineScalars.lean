import Canon.Lemmas.DerivedGeometry.IndProper.ChartCoordinates
import Canon.Lemmas.DerivedGeometry.UnitSheaf
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.IndProper.ChartValues
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.NegatedSheavesEdge

/-!
# Coordinates of charts as endomorphisms of sheaves

The structure sheaf has the algebra as value at every dg point.  So on a prestack with a strongly
initial dg point over `A` a class of degree zero gives an endomorphism of a sheaf with value `A`,
and every pullback of it acts on values by the image of the class.  Over the product of the line
with an affine prestack pullback from the second factor is then polynomial at the coordinate, and
restriction to the units of the coordinate localises there.

## Main results

* `DerivedGeometry.Prestack.exists_sheaf_hasUnitValue`: the structure sheaf.
* `DerivedGeometry.Prestack.exists_scalarEndomorphism`: endomorphisms from classes.
* `DerivedGeometry.Prestack.polynomialAt_pullEnd_fst`: polynomiality.
* `DerivedGeometry.Prestack.localizesAt_pullEnd_fst`: localisation.
* `DerivedGeometry.Prestack.pullEnd_comp_pullEnd_eq_id`: inverse coordinates.
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat InfinityFoundations

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.Prestack

open _root_.DerivedGeometry _root_.DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {X Y : Prestack k}
  {A R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  {x : (dgPoints X : SSet.{u + 1}) _⦋0⦌} {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
  {hx : (dgPoints.algebra X).app _ x = algebraVertex A}
  {hy : (dgPoints.algebra Y).app _ y = algebraVertex R}

variable (hy) in
/-- The value of the structure sheaf is the algebra. -/
theorem pointValue_structureSheaf :
    (Prestack.pointValue hy).app _ (structureSheaf Y) =
      moduleObject R (SemifreeModule.unit R.1.obj) := by
  refine Subtype.ext (Subtype.ext ?_)
  change ((Prestack.pointValue hy ≫ moduleCategoryIncl R).app _ (structureSheaf Y)) = _
  rw [pointValue_incl]
  have h : (qcohFamily Y).app _ (y, structureSheaf Y) =
      (sectionMap Y (structureSheaf Y)).app _ y := by
    rw [sectionMap_eq_qcohFamily]
    exact congrArg ((qcohFamily Y).app (op ⦋0⦌))
      (Prod.ext rfl (InfinityCat.const_app_vertex _ y).symm)
  refine Eq.trans ?_ (((evaluation_eq_section Y y (structureSheaf Y).1).symm.trans
    (evaluation_structureSheaf Y y)).trans ?_)
  · exact Eq.trans (congrArg ((qcohFamily Y).app (op ⦋0⦌)) (show
      ((SSet.const y : (QCoh Y : SSet.{u + 1}) ⟶ _).app _ (structureSheaf Y),
        structureSheaf Y) = (y, structureSheaf Y) from
      Prod.ext (InfinityCat.const_app_vertex _ _) rfl)) h
  · rw [hy, unitSection_algebraVertex]
    rfl

/-- **The structure sheaf of the point**: its pullback has the algebra as value at every dg
point. -/
theorem exists_sheaf_hasUnitValue :
    ∃ O : qcohHo.obj (op (Prestack.point k)), ∀ {Y : Prestack k} (f : Y ⟶ Prestack.point k)
      {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
      (hy : (dgPoints.algebra Y).app _ y = algebraVertex R),
      HasUnitValue hy ((sheafPullback f).obj O) := by
  refine ⟨SSet.hoObj (structureSheaf (Prestack.point k)), fun {Y} f {R} {y} hy => ?_⟩
  have h : (Prestack.pointValue hy).app _ ((underlyingPullback f).app _
    (structureSheaf (Prestack.point k))) =
      moduleObject R (SemifreeModule.unit R.1.obj) := by
    rw [show (underlyingPullback f).app _ (structureSheaf (Prestack.point k)) =
      structureSheaf Y from
      Subtype.ext (pullback_structureSheaf f)]
    exact pointValue_structureSheaf hy
  exact ⟨eqToIso (congrArg SSet.hoObj h) ≪≫ unitShiftZeroIso⟩

variable {M : qcohHo.obj (op X)} {N : qcohHo.obj (op Y)}

section Pullback

variable {f : Y ⟶ X} {φ : A.1 ⟶ R.1}
  (h : (sheafPullback f).obj M = N) {e : SSet.Edge x ((dgPointsMap f).app _ y)}
  (he : (dgPoints.algebra X).app _ e.edge = (algebraEdge φ).edge) (hM : HasUnitValue hx M)

include h he hM in
/-- A sheaf equal to a pullback of a sheaf with unit value has unit value. -/
theorem hasUnitValue_of_eq_pullback : HasUnitValue hy N :=
  h ▸ hasUnitValue_pullback f hx hy e he hM

include he hM in
/-- **Pullbacks of an endomorphism acting by a class act by the image of the class.** -/
theorem valueFunctor_map_pullEnd (c : CommDGAlgCat.zeroCycles A.1) {τ : End M}
    (hτ : (valueFunctor hx).map τ = scalarEnd (CommDGAlgCat.toZeroHomology A.1 c) _) :
    (valueFunctor hy).map (pullEnd f h τ) =
      scalarEnd (CommDGAlgCat.toZeroHomology R.1 (CommDGAlgCat.zeroCyclesMap φ c)) _ := by
  subst h
  have h₂ : pullEnd f rfl τ = (sheafPullback f).map τ := by simp [pullEnd]
  exact (congrArg (valueFunctor hy).map h₂).trans (valueFunctor_map_pullback hx hy he hM c hτ)

end Pullback

/-- **Classes give endomorphisms**: on a prestack with a strongly initial dg point over `A` a
sheaf with value `A` there has an endomorphism acting by a class, whose pullbacks act by the
images of the class. -/
theorem exists_scalarEndomorphism (hxi : IsStronglyInitial x) (hM : HasUnitValue hx M)
    (c : CommDGAlgCat.zeroCycles A.1) :
    ∃ τ : End M, (valueFunctor hx).map τ = scalarEnd (CommDGAlgCat.toZeroHomology A.1 c) _ ∧
      ∀ {Y : Prestack k} (f : Y ⟶ X) {N : qcohHo.obj (op Y)} (h : (sheafPullback f).obj M = N)
        {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
        (hy : (dgPoints.algebra Y).app _ y = algebraVertex R) (φ : A.1 ⟶ R.1)
        (e : SSet.Edge x ((dgPointsMap f).app _ y)),
        (dgPoints.algebra X).app _ e.edge = (algebraEdge φ).edge →
          (valueFunctor hy).map (pullEnd f h τ) =
            scalarEnd (CommDGAlgCat.toZeroHomology R.1 (CommDGAlgCat.zeroCyclesMap φ c)) _ := by
  have := isEquivalence_valueFunctor hx hxi
  obtain ⟨τ, hτ⟩ := (valueFunctor hx).map_surjective
    (scalarEnd (CommDGAlgCat.toZeroHomology A.1 c) ((valueFunctor hx).obj M))
  exact ⟨τ, hτ, fun f N h R y hy φ e he => valueFunctor_map_pullEnd h he hM c hτ⟩

section Product

variable [∀ T : Prestack k, Preadditive (qcohHo.obj (op T))]
  [∀ {S T : Prestack k} (φ : S ⟶ T), (sheafPullback φ).Additive]
  {V S : Prestack k} {p : V ⟶ Prestack.point k} {t : S ⟶ Prestack.point k}
  {v : (dgPoints V : SSet.{u + 1}) _⦋0⦌} {s : (dgPoints (pathReplacement t) : SSet.{u + 1}) _⦋0⦌}
  {hv : (dgPoints.algebra V).app _ v = algebraVertex A}
  (hs : (dgPoints.algebra (pathReplacement t)).app _ s = algebraVertex R)
  {M : qcohHo.obj (op V)} {c : CommDGAlgCat.zeroCycles A.1} {τ : End M}
  (hvi : IsStronglyInitial v) (hsi : IsStronglyInitial s) (hM : HasUnitValue hv M)
  (hτ : (valueFunctor hv).map τ = scalarEnd (CommDGAlgCat.toZeroHomology A.1 c) _)

include hs hvi hsi hM hτ

/-- **Pullback to the product with a line is polynomial at the coordinate.** -/
theorem polynomialAt_pullEnd_fst {η : groundAlgebra k ⟶ A.1}
    (hη : CommDGAlgCat.IsFlatMap η)
    (hc : Function.Bijective (Polynomial.eval₂ (CommDGAlgCat.zeroHomologyMap η).toRingHom
      (CommDGAlgCat.toZeroHomology A.1 c)))
    {U : qcohHo.obj (op (pathReplacement t))} (hU : HasUnitValue hs U)
    (h : (sheafPullback (fibreProduct.fst p t)).obj M =
      (sheafPullback (fibreProduct.toPathReplacement p t)).obj U) :
    (sheafPullback (fibreProduct.toPathReplacement p t)).PolynomialAt (U := U)
      (pullEnd (fibreProduct.fst p t) h τ) := by
  obtain ⟨z, hz, hzi, ⟨ζ, hζ⟩, ε, hε⟩ :=
    exists_dgPoint_fibreProduct_point p t hv hvi hs hsi
  exact polynomialAt_of_valueFunctor_map hs hsi hz hzi hε hU (isFlatMap_tensorRight η hη R.2)
    (CommDGAlgCat.zeroCyclesMap (CommDGAlgCat.tensorLeft A.1 R.1) c)
    (bijective_eval₂_tensorRight η hη R.2 c hc) (valueFunctor_map_pullEnd h hζ hM c hτ)

omit [∀ {S T : Prestack k} (φ : S ⟶ T), (sheafPullback φ).Additive] in
/-- **Restriction to the units of the coordinate localises at it.** -/
theorem localizesAt_pullEnd_fst {V' : Prestack k} {p' : V' ⟶ Prestack.point k} {g : V' ⟶ V}
    (hg : g ≫ p = p') {B : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {w : (dgPoints V' : SSet.{u + 1}) _⦋0⦌}
    (hw : (dgPoints.algebra V').app _ w = algebraVertex B) (hwi : IsStronglyInitial w)
    {ψ : A.1 ⟶ B.1} (hψ : CommDGAlgCat.IsFlatMap ψ)
    (hc : letI := (CommDGAlgCat.zeroHomologyMap ψ).toRingHom.toAlgebra
      IsLocalization.Away (CommDGAlgCat.toZeroHomology A.1 c) B.1.zeroHomology)
    (ξ : SSet.Edge v ((dgPointsMap g).app _ w))
    (hξ : (dgPoints.algebra V).app _ ξ.edge = (algebraEdge ψ).edge)
    {N : qcohHo.obj (op (Prestack.fibreProduct p t))}
    (h : (sheafPullback (fibreProduct.fst p t)).obj M = N) :
    (sheafPullback (fibreProduct.mapLeft (g := t) g hg)).LocalizesAt
      (pullEnd (fibreProduct.fst p t) h τ) := by
  obtain ⟨z, hz, hzi, ⟨ζ, hζ⟩, ε, hε⟩ := exists_dgPoint_fibreProduct_point p t hv hvi hs hsi
  obtain ⟨z', hz', hzi', ⟨ζ', hζ'⟩, ε', hε'⟩ :=
    exists_dgPoint_fibreProduct_point p' t hw hwi hs hsi
  obtain ⟨d, hd⟩ := exists_edge_mapLeft g hg t ψ ξ hξ ζ hζ ζ' hζ' ε hε ε' hε'
  exact localizesAt_of_valueFunctor_map hz hzi hz' hzi' hd
    (hasUnitValue_of_eq_pullback h hζ hM) (isFlatMap_tensor ψ R.2 hψ) _
    (isLocalizationAway_zeroHomologyMap_tensor ψ R.2 hψ c hc)
    (valueFunctor_map_pullEnd h hζ hM c hτ)

end Product

/-- **Coordinates whose classes are inverse pull back to inverse endomorphisms.** -/
theorem pullEnd_comp_pullEnd_eq_id (hy : (dgPoints.algebra Y).app _ y = algebraVertex R)
    (hyi : IsStronglyInitial y) {g₀ g₁ : Y ⟶ X} (h₀ : (sheafPullback g₀).obj M = N)
    (h₁ : (sheafPullback g₁).obj M = N) {ψ₀ ψ₁ : A.1 ⟶ R.1}
    {e₀ : SSet.Edge x ((dgPointsMap g₀).app _ y)}
    (he₀ : (dgPoints.algebra X).app _ e₀.edge = (algebraEdge ψ₀).edge)
    {e₁ : SSet.Edge x ((dgPointsMap g₁).app _ y)}
    (he₁ : (dgPoints.algebra X).app _ e₁.edge = (algebraEdge ψ₁).edge)
    (hM : HasUnitValue hx M) {c : CommDGAlgCat.zeroCycles A.1} {τ : End M}
    (hτ : (valueFunctor hx).map τ = scalarEnd (CommDGAlgCat.toZeroHomology A.1 c) _)
    (hψ : CommDGAlgCat.zeroHomologyMap ψ₀ (CommDGAlgCat.toZeroHomology A.1 c) *
      CommDGAlgCat.zeroHomologyMap ψ₁ (CommDGAlgCat.toZeroHomology A.1 c) = 1) :
    (pullEnd g₀ h₀ τ : N ⟶ N) ≫ pullEnd g₁ h₁ τ = 𝟙 N := by
  have := isEquivalence_valueFunctor hy hyi
  refine (valueFunctor hy).map_injective ?_
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id,
    valueFunctor_map_pullEnd h₀ he₀ hM c hτ, valueFunctor_map_pullEnd h₁ he₁ hM c hτ]
  refine (congrArg (scalarEnd _ _ ≫ ·) (Category.id_comp _).symm).trans
    (scalarEnd_comp_scalarEnd ?_ (𝟙 _))
  exact (mul_comm _ _).trans hψ

end SatakeTheory.RankOne.DerivedGeometry.Prestack

end
