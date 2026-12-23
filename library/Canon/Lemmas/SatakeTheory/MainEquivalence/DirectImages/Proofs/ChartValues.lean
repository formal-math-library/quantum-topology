import Canon.Lemmas.SatakeTheory.CoarseFunctor.Prestacks.Proofs.Products
import Canon.Lemmas.SatakeTheory.MainEquivalence.DirectImages.CoproductPoint
import Canon.Lemmas.SatakeTheory.MainEquivalence.DirectImages.Proofs.ChartFunctions
import Canon.Lemmas.SatakeTheory.MainEquivalence.Proofs.AffineSheaves
import Canon.Lemmas.SatakeTheory.MainEquivalence.Proofs.FunctionValues

/-!
# Values of the sections of direct images on charts

Let `T` be an affine scheme over the product of an affine scheme `S` and a prestack `Y`, and let `y`
be a smooth point of `Y`.  The sections of the direct image of the structure sheaf of `T` on the
product of `S` with the affine scheme under `y` are the functions on the coproduct of the points of
`T` and `y` over ordinary algebras.

## Main definitions and results

* `SatakeTheory.MainEquivalence.chartValue`: the function of a section.
* `SatakeTheory.MainEquivalence.chartValue_map_restrict`: maps of affine schemes act by maps of
  coproducts.
* `SatakeTheory.MainEquivalence.exists_sliceFunctions`: functions on the affine scheme under a point.
* `SatakeTheory.MainEquivalence.subsingleton_unitObject_shift_chart`: there are no sections of other
  degrees.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet DerivedGeometry InfinityCat SatakeTheory.CoarseFunctor
  DerivedGeometry.Prestack

namespace SatakeTheory.MainEquivalence

section Squares

variable {k : Type u} [CommRing k] {S T Y : Prestack k}

variable (S) in
/-- The product of `S` with the affine scheme under a point of `Y`. -/
abbrev chartMap (y : Y.points _⦋0⦌) : prod S (pointSlice Y y) ⟶ prod S Y :=
  prod.map (𝟙 S) (pointSlice.toBase Y y)

variable (p : T ⟶ prod S Y) (y : Y.points _⦋0⦌)

/-- The fibre product with the affine under `y` lies over the product of `S` with this affine. -/
def chartProduct.toChart : chartProduct (p ≫ prod.snd S Y) y ⟶ prod S (pointSlice Y y) :=
  prod.lift (chartProduct.fst _ y ≫ p ≫ prod.fst S Y) (chartProduct.snd _ y)

theorem chartProduct.fst_comp : chartProduct.fst (p ≫ prod.snd S Y) y ≫ p =
    chartProduct.toChart p y ≫ chartMap S y := by
  refine prod.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, prod.map_fst, Category.comp_id, toChart, prod.lift_fst]
  · rw [Category.assoc, Category.assoc, prod.map_snd, (isPullback_chartProduct _ y).w, toChart,
      ← Category.assoc, prod.lift_snd]

theorem isPullback_toChart : IsPullback (Hom.points (chartProduct.fst (p ≫ prod.snd S Y) y))
    (Hom.points (chartProduct.toChart p y)) (Hom.points p)
      (Hom.points (chartMap S y)) := by
  have h := strictPullback.isPullback_points (p ≫ prod.snd S Y) (pointSlice.toBase Y y)
    (pointSlice.leftFibrations_points Y y)
  have e : Hom.points (chartProduct.toChart p y) ≫ Hom.points (prod.snd S (pointSlice Y y)) =
      Hom.points (chartProduct.snd (p ≫ prod.snd S Y) y) :=
    congrArg Hom.points (prod.lift_snd _ _)
  refine (IsPullback.of_right (h₂₂ := Hom.points (prod.snd S Y)) ?_
    (congrArg Hom.points (chartProduct.fst_comp p y)).symm
      (Tori.isPullback_prodMap_id S (pointSlice.toBase Y y)).flip).flip
  rw [e]
  exact h.flip

end Squares

section Reflections

variable {k : Type u} [Field k] [CharZero k] {J : Type (u + 1)} [Category.{u} J]
  {α : J ⥤ CommAlgCat.{u} k} {Y T : Prestack k}
  {Φ : Over.mk (nerveMap α ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶ Y.obj} {F : T ⟶ Y}
  {y : Y.points _⦋0⦌}

namespace CoproductPoint

/-- Values of functions from the first factor. -/
theorem ordinaryValue_pullFunction_fst (P : CoproductPoint Φ F y) [(nerveClasses Φ.left).Full]
    {t : T.points _⦋0⦌} (ht : IsStronglyInitial t) {M : J}
    (hM : (Hom.points F).app _ t = objectPoint Φ M) (hF : leftFibrations (Hom.points F))
    (f : End (unitObject T)) : ordinaryValue P.proj_point (pullFunction (chartProduct.fst F y) f) =
      (α.map (P.left ht hM)).hom (ordinaryValue (proj_of_app_eq hM) f) := by
  have := hF.innerFibration
  have := pointSlice.quasicategory_base Y
  obtain ⟨e⟩ := ht.nonempty_edge ((Hom.points (chartProduct.fst F y)).app _ P.point)
  obtain ⟨e₁, he₁⟩ := exists_edge_over_of_classOver (Hom.points F) hM P.app_point e
    (e' := (nerve.edgeMk (P.left ht hM)).map Φ.left) (P.map_left ht hM e).symm
  exact ordinaryValue_pullFunction _ _ _ (proj_of_app_eq_edgeMk he₁) f

end CoproductPoint

/-- **Functions on the affine under a point** are functions on the reflection of the point. -/
theorem exists_sliceFunctions {U : J} (e : Edge y (objectPoint Φ U))
    (he : IsInvertibleEdge ((e.map Y.proj).map (animatedAlgebras.piZero k))) :
    ∃ φ : End (unitObject (pointSlice Y y)) →ₐ[k] α.obj U, Function.Bijective φ ∧
      ∀ {T : Prestack k} {F : T ⟶ Y} (P : CoproductPoint Φ F y) {v : U ⟶ P.obj},
        edgeClass e ≫ (nerveClasses Φ.left).map v = P.right → ∀ f,
          ordinaryValue P.proj_point (pullFunction (chartProduct.snd F y) f) =
            (α.map v).hom (φ f) := by
  have := pointSlice.quasicategory_base Y
  have hq := pointSlice.leftFibrations_points Y y
  have hi := isStronglyInitial_identityPoint y
  obtain ⟨y', ε, hy', hε⟩ := hq.exists_edge_lift (pointSlice.identityPoint Y y)
    (e.ofEq (pointSlice.toBase_identityPoint Y y).symm rfl)
  have h₁ : (pointSlice Y y).proj.app _ ε.edge = (e.map Y.proj).edge :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (Hom.points_proj (pointSlice.toBase Y y))
      (op ⦋1⦌)) ε.edge).symm.trans (congrArg (Y.proj.app _) hε)
  refine ⟨ordinaryValue (proj_of_app_eq hy'), bijective_ordinaryValue_of_edge _ ε hi ?_,
    fun {T F} P {v} hv f => ?_⟩
  · refine (isInvertibleEdge_iff_isIso_homEquiv _).1 ((isInvertibleEdge_iff_edge _).2 ?_)
    exact (congrArg (fun s => (nerve (CommAlgCat.{u} k)).IsInvertibleEdge
      ((animatedAlgebras.piZero k).app _ s)) h₁).mpr ((isInvertibleEdge_iff_edge _).1 he)
  · obtain ⟨b⟩ := hi.nonempty_edge ((Hom.points (chartProduct.snd F y)).app _ P.point)
    obtain ⟨e₁, he₁⟩ := exists_edge_of_classOver_comp hq (pointSlice.toBase_identityPoint Y y) hy'
      P.app_snd_point ε b (m := (nerve.edgeMk v).map Φ.left) (by
        rw [classOver_edgeClass _ _ _ _ e hε]
        exact hv.trans (P.right_eq b))
    exact ordinaryValue_pullFunction _ _ _ (proj_of_app_eq_edgeMk he₁) f

end Reflections

section ChartValues

variable {k : Type u} [Field k] [CharZero k] {S Y : Prestack k} {y : Y.points _⦋0⦌}

variable (y) in
/-- The sections of a sheaf on the product of `S` with the affine scheme under `y`. -/
abbrev ChartSections (M : StableHomotopy (isStableCategory_qcoh (prod S Y))) :=
  unitObject (prod S (pointSlice Y y)) ⟶ (hoPull (chartMap S y)).obj M

/-- The image of a section under a map of sheaves. -/
abbrev ChartSections.map {M M' : StableHomotopy (isStableCategory_qcoh (prod S Y))}
    (s : ChartSections y M) (f : M ⟶ M') : ChartSections y M' :=
  s ≫ (hoPull (chartMap S y)).map f

variable {J : Type (u + 1)} [Category.{u} J] {α : J ⥤ CommAlgCat.{u} k} {T T' : Prestack k}
  {Φ : Over.mk (nerveMap α ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶ Y.obj} {p : T ⟶ prod S Y}
  {p' : T' ⟶ prod S Y} (P : CoproductPoint Φ (p ≫ prod.snd S Y) y)
  (P' : CoproductPoint Φ (p' ≫ prod.snd S Y) y) (D : DirectImage p) (D' : DirectImage p')

/-- **The function of a section** of a direct image on a chart, on the coproduct. -/
def chartValue : ChartSections y D.sheaf →+ α.obj P.obj where
  toFun s := ordinaryValue P.proj_point (D.chartFunction (chartProduct.fst_comp p y) s)
  map_zero' := by
    have h := D.chartFunction_add (chartProduct.fst_comp p y) 0 0
    rw [add_zero, left_eq_add] at h
    rw [h, map_zero]
  map_add' s s' := by rw [DirectImage.chartFunction_add, map_add]

theorem bijective_chartValue (hp : leftFibrations (Hom.points p))
    (ha : IsAffineMorphism (Hom.points p)) : Function.Bijective (chartValue P D) :=
  (bijective_ordinaryValue P.proj_point P.isStronglyInitial_point).comp
    (D.bijective_chartFunction _ hp ha (isPullback_toChart p y))

/-- Multiples by functions on the chart. -/
theorem chartValue_comp (f : End (unitObject (prod S (pointSlice Y y))))
    (s : ChartSections y D.sheaf) : chartValue P D (f ≫ s) = ordinaryValue P.proj_point
      (pullFunction (chartProduct.toChart p y) f) * chartValue P D s := by
  refine (congrArg (ordinaryValue P.proj_point) (D.chartFunction_comp _ f s)).trans ?_
  exact (map_mul _ _ _).trans (mul_comm _ _)

section Maps

variable [(nerveClasses Φ.left).Full] (hF : leftFibrations (Hom.points (p ≫ prod.snd S Y)))
  {t : T.points _⦋0⦌} (ht : IsStronglyInitial t) {M : J}
  (hM : (Hom.points (p ≫ prod.snd S Y)).app _ t = objectPoint Φ M)

include hF

/-- Multiples by functions on `T`. -/
theorem chartValue_map_scalar (f : End (unitObject T)) (s : ChartSections y D.sheaf) :
    chartValue P D (s.map (D.scalar f).asHom) =
      (α.map (P.left ht hM)).hom (ordinaryValue (proj_of_app_eq hM) f) * chartValue P D s := by
  refine (congrArg (ordinaryValue P.proj_point) (D.chartFunction_comp_scalar _ s f)).trans ?_
  rw [← P.ordinaryValue_pullFunction_fst ht hM hF]
  exact map_mul _ _ _

/-- **Maps over the product** act by maps of coproducts. -/
theorem chartValue_map_restrict [(nerveClasses Φ.left).Faithful] {τ : T' ⟶ T} (w : τ ≫ p = p')
    {t' : T'.points _⦋0⦌} (ht' : IsStronglyInitial t') {M' : J}
    (hM' : (Hom.points (p' ≫ prod.snd S Y)).app _ t' = objectPoint Φ M') {m : M ⟶ M'}
    (ε : Edge t ((Hom.points τ).app _ t'))
    (hε : (Hom.points (p ≫ prod.snd S Y)).app _ ε.edge = ((nerve.edgeMk m).map Φ.left).edge)
    {n : P.obj ⟶ P'.obj} (h₁ : P.left ht hM ≫ n = m ≫ P'.left ht' hM')
    (h₂ : P.right ≫ (nerveClasses Φ.left).map n = P'.right) (s : ChartSections y D.sheaf) :
    chartValue P' D' (s.map (D.restrict D' τ w)) = (α.map n).hom (chartValue P D s) := by
  have w' : τ ≫ p ≫ prod.snd S Y = p' ≫ prod.snd S Y := by rw [← w, Category.assoc]
  obtain ⟨E, hE⟩ := CoproductPoint.exists_edge w' hF P P' ht ht' hM hM' ε hε h₁ h₂
  have h₃ : chartProduct.map y w' ≫ chartProduct.toChart p y = chartProduct.toChart p' y := by
    refine prod.hom_ext ?_ ?_
    · rw [Category.assoc, chartProduct.toChart, chartProduct.toChart, prod.lift_fst, prod.lift_fst,
        ← Category.assoc, chartProduct.map_fst, Category.assoc, ← Category.assoc τ, w]
    · rw [Category.assoc, chartProduct.toChart, chartProduct.toChart, prod.lift_snd, prod.lift_snd,
        chartProduct.map_snd]
  refine (congrArg (ordinaryValue P'.proj_point) (D.chartFunction_comp_restrict D'
    (chartProduct.fst_comp p y) (chartProduct.fst_comp p' y) s τ w (chartProduct.map y w')
      (chartProduct.map_fst w') h₃)).trans ?_
  exact ordinaryValue_pullFunction _ _ _ hE _

end Maps

include P in
/-- **Direct images from affines** have no sections of other degrees on charts. -/
theorem subsingleton_unitObject_shift_chart (hp : leftFibrations (Hom.points p))
    (ha : IsAffineMorphism (Hom.points p)) {n : ℤ} (hn : n ≠ 0) :
    Subsingleton ((unitObject (prod S (pointSlice Y y)))⟦n⟧ ⟶
      (hoPull (chartMap S y)).obj D.sheaf) := by
  let b := chartProduct.toChart p y
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u, u + 1}
    (hC := isStableCategory_qcoh _) (hD := isStableCategory_qcoh _)
    (preservesSmallColimits_underlyingPullback_field b)
  have h₀ := subsingleton_unitObject_shift P.isStronglyInitial_point P.proj_point (neg_ne_zero.2 hn)
  have h : Subsingleton ((hoPull b).obj ((unitObject (prod S (pointSlice Y y)))⟦n⟧) ⟶
      unitObject (chartProduct (p ≫ prod.snd S Y) y)) := by
    let e : (hoPull b).obj ((unitObject (prod S (pointSlice Y y)))⟦n⟧) ≅
        (unitObject (chartProduct (p ≫ prod.snd S Y) y))⟦n⟧ :=
      ((hoPull b).commShiftIso n).app _ ≪≫
        (shiftFunctor _ n).mapIso (eqToIso (hoPull_obj_unitObject b))
    refine ⟨fun f g => (cancel_epi e.inv).1 ((shiftFunctor _ (-n)).map_injective
      ((cancel_epi ((shiftFunctorCompIsoId _ n (-n) (add_neg_cancel n)).inv.app _)).1
        (h₀.elim _ _)))⟩
  exact (D.bijective_restrictFunctional (chartProduct.fst_comp p y) hp ha
    (isPullback_toChart p y) _).1.subsingleton

end ChartValues

end SatakeTheory.MainEquivalence
