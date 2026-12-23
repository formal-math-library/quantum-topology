import Canon.Lemmas.DerivedGeometry.AffineProduct.DGCoproduct
import Canon.Lemmas.DerivedGeometry.AnimatedDG.DiscreteCoproduct
import Canon.Lemmas.DerivedGeometry.BaseChange.PathSquare
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ClopenCoverProduct
import Canon.Lemmas.DerivedGeometry.IndProper.ProductPointValues
import Canon.Lemmas.InfinityCat.DiscreteTargetEquivalence
import Canon.Lemmas.InfinityCat.PullbackCoproductInitial
import Canon.Lemmas.InfinityCat.UniqueLiftsHomotopy
import Canon.Lemmas.LanglandsTheory.RanTuples.Spread.Pairs
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.SpecSheaves
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.TensorPoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Prestacks.Proofs.Products

/-!
# The initial points of charts

A point of a product of affine prestacks over the tensor product of their algebras, with the two
inclusions, is initial.  So the points of `S × X_dR` over tensor products lift to initial points of
the products of `S` with affine charts of `X_dR`, and these are natural in the charts.

## Main results

* `SSet.leftFibrations.exists_edge_square`: squares of a category in a left fibration.
* `SatakeTheory.CoarseFunctor.isStronglyInitial_of_tensor`: points over tensor products.
* `SatakeTheory.CoarseFunctor.IsTensorPoints.exists_isChartPoint`: charts have initial points.
* `SatakeTheory.CoarseFunctor.IsTensorPoints.exists_edge_map`: they are natural.
-/

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open AlgebraicGeometry DerivedGeometry InfinityCat DerivedGeometry.Prestack LanglandsStatement
open LanglandsTheory.CrystalPoint (finiteTypePoints)
open LanglandsTheory.RanTuples (isDiscreteLeftFibration_schemeDeRham)
open SatakeTheory.AnimatedEquivalence (isEquivalence_dgPoints_fst)

noncomputable section

/-- In a left fibration, three sides over a commutative square of a category, two of them from one
point, determine an edge over the fourth. -/
theorem SSet.leftFibrations.exists_edge_square {T B : SSet.{max u v}} {p : T ⟶ B}
    (hp : SSet.leftFibrations p) {C : Type u} [Category.{v} C] (F : nerve C ⟶ B)
    {a b a' b' : C} {i : a ⟶ b} {m : a ⟶ a'} {i' : a' ⟶ b'} {n : b ⟶ b'} (h : m ≫ i' = i ≫ n)
    {x y x' y' : T _⦋0⦌} (d : Edge x y) (hd : p.app _ d.edge = F.app _ (nerve.edgeMk i).edge)
    (e : Edge x x') (he : p.app _ e.edge = F.app _ (nerve.edgeMk m).edge) (d' : Edge x' y')
    (hd' : p.app _ d'.edge = F.app _ (nerve.edgeMk i').edge) :
    ∃ e' : Edge y y', p.app _ e'.edge = F.app _ (nerve.edgeMk n).edge := by
  obtain ⟨c, hc⟩ := hp.exists_edge_comp e d' (F.app (op ⦋2⦌) (ComposableArrows.mk₂ m i'))
    ((δ_naturality_apply _ _ _).symm.trans ((congrArg _ (nerve.δ₂_mk₂_eq m i')).trans he.symm))
    ((δ_naturality_apply _ _ _).symm.trans ((congrArg _ (nerve.δ₀_mk₂_eq m i')).trans hd'.symm))
  obtain ⟨e', he'⟩ := hp.exists_edge_between d c (F.app (op ⦋2⦌) (ComposableArrows.mk₂ i n))
    ((δ_naturality_apply _ _ _).symm.trans ((congrArg _ (nerve.δ₂_mk₂_eq i n)).trans hd.symm))
    ((δ_naturality_apply _ _ _).symm.trans ((congrArg _ ((nerve.δ₁_mk₂_eq i n).trans
      ((congrArg ComposableArrows.mk₁ h.symm).trans (nerve.δ₁_mk₂_eq m i').symm))).trans
        ((δ_naturality_apply _ _ _).trans hc.symm)))
  exact ⟨e', he'.trans ((δ_naturality_apply _ _ _).symm.trans
    (congrArg _ (nerve.δ₀_mk₂_eq i n)))⟩

namespace SatakeTheory.CoarseFunctor

/-- Identifications at the ends of a composite compose. -/
private theorem eqToHom_comp_comp_eqToHom {C : Type*} [Category C] {a b c d e f : C} (p : a = b)
    (p' : b = c) (m : c ⟶ d) (q' : d = e) (q : e = f) :
    eqToHom p ≫ (eqToHom p' ≫ m ≫ eqToHom q') ≫ eqToHom q =
      eqToHom (p.trans p') ≫ m ≫ eqToHom (q'.trans q) := by
  simp

variable {k : Type u} [Field k] [CharZero k] {S Y : Prestack k}

/-- The class among animated algebras of an edge of dg points over a map of resolved algebras. -/
theorem exists_edgeClass_eq_resolvedArrow {A B : CommAlgCat.{u} k} {φ : A ⟶ B}
    {s s' : (dgPoints S : SSet.{u + 1}) _⦋0⦌} (a : Edge s s')
    (ha : (dgPoints.algebra S).app _ a.edge = (resolvedPoints k).app _ (nerve.edgeMk φ).edge)
    {x : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌} (hx : S.proj.app _ s'.1.1 = x) :
    ∃ (p : hoObj (S.proj.app _ s.1.1) = modelled (resolvedObj k A))
      (q : modelled (resolvedObj k B) = hoObj x),
      edgeClass ((a.map ((dgPoints S).ι ≫ fst _ _)).map S.proj) ≫ eqToHom (congrArg hoObj hx) =
        eqToHom p ≫ resolvedArrow k φ ≫ eqToHom q := by
  subst hx
  obtain ⟨p, q, h⟩ := exists_homMk_eq_of_edge_eq ((a.map ((dgPoints S).ι ≫ fst _ _)).map S.proj)
    ((nerve.edgeMk φ).map (resolvedPoints k ≫ toAnimated k))
    (a.edge.2.trans (congrArg ((toAnimated k).app _) ha))
  exact ⟨p.trans (mk_resolvedPoints_toAnimated A), (mk_resolvedPoints_toAnimated B).symm.trans q,
    (Category.comp_id _).trans (h.trans ((congrArg (fun t => eqToHom p ≫ t ≫ eqToHom q)
      (homMk_resolvedPoints_toAnimated φ)).trans (eqToHom_comp_comp_eqToHom _ _ _ _ _)))⟩

/-- **A point of a product over the tensor product of two initial points is initial.** -/
theorem isStronglyInitial_of_tensor {A B : CommAlgCat.{u} k}
    {s : (dgPoints S : SSet.{u + 1}) _⦋0⦌} (hs : IsStronglyInitial s)
    {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (hy : IsStronglyInitial y)
    {v : (dgPoints (prod S Y) : SSet.{u + 1}) _⦋0⦌}
    (a : Edge s ((dgPointsMap (prod.fst S Y)).app _ v))
    (ha : (dgPoints.algebra S).app _ a.edge = (resolvedPoints k).app _
      (nerve.edgeMk ((DerivedGeometry.tensorLeft k).app (A, B))).edge)
    (b : Edge y ((dgPointsMap (prod.snd S Y)).app _ v))
    (hb : (dgPoints.algebra Y).app _ b.edge = (resolvedPoints k).app _
      (nerve.edgeMk ((DerivedGeometry.tensorRight k).app (A, B))).edge) :
    IsStronglyInitial v := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_dgAlgebra k
  have (Z : Prestack k) : Quasicategory Z.points :=
    have := Z.2.innerFibration
    SSet.quasicategory_of_innerFibration Z.proj
  -- the product has an initial point
  obtain ⟨z, hz⟩ : ∃ z : (dgPoints (prod S Y) : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial z := by
    obtain ⟨w, hw, -⟩ := exists_isStronglyInitial_slices (k := k)
      (algebraOf ((dgPoints.algebra Y).app _ y)) (algebraOf ((dgPoints.algebra S).app _ s))
    obtain ⟨z, hz, -⟩ := SSet.leftFibrations.exists_isStronglyInitial_pullback
      (altSlice.leftFibrations_forget _) (altSlice.leftFibrations_forget _)
      (leftFibrations_dgPointsAlgebra Y) (leftFibrations_dgPointsAlgebra S)
      (HomInitial.isStronglyInitial_identity _) (HomInitial.isStronglyInitial_identity _) hy hs
      ((CoherentNerve.eq_vertexOf_obj _).trans (SSet.yonedaEquiv_const _).symm)
      ((CoherentNerve.eq_vertexOf_obj _).trans (SSet.yonedaEquiv_const _).symm) hw
    exact ⟨_, (isStronglyInitial_app_iff_of_isIso
      (isPullback_dgPointsMap_prod S Y).isoPullback.inv z).2 hz⟩
  -- the given point is one too, because its two edges make it a coproduct
  refine (isEquivalence_dgPoints_fst (prod S Y)).isStronglyInitial_of_app ?_
  obtain ⟨e, he₁, he₂⟩ := exists_tensorObj_iso_resolved A B
  obtain ⟨p₁, q₁, h₁⟩ := exists_edgeClass_eq_resolvedArrow a ha rfl
  obtain ⟨p₂, q₂, h₂⟩ := exists_edgeClass_eq_resolvedArrow b hb
    (snd_app_pullback (r₁ := S.proj) (r₂ := Y.proj)
      (((dgPoints (prod S Y)).ι ≫ fst _ _).app _ v))
  refine isStronglyInitial_pullback_of_existsUnique S.property Y.property
    ((isEquivalence_dgPoints_fst S).isStronglyInitial_app hs)
    ((isEquivalence_dgPoints_fst Y).isStronglyInitial_app hy)
    ⟨_, (isEquivalence_dgPoints_fst (prod S Y)).isStronglyInitial_app hz⟩
    (edgeClass (a.map ((dgPoints S).ι ≫ fst _ _))) (edgeClass (b.map ((dgPoints Y).ι ≫ fst _ _)))
    fun z f g => ?_
  refine existsUnique_conj (eqToIso p₁) (eqToIso p₂) (eqToIso q₁.symm ≪≫ e.symm)
    (fun f g => existsUnique_modelled_desc (AnimatedEquivalence.isEquivalence_toAnimated k)
      (resolvedObj k A) (resolvedObj k B) f g)
    ((Category.comp_id _).symm.trans (h₁.trans (congrArg (eqToHom p₁ ≫ ·) ?_)))
    (h₂.trans (congrArg (eqToHom p₂ ≫ ·) ?_)) f g
  · exact (congrArg (· ≫ eqToHom q₁) he₁.symm).trans (Category.assoc _ _ _)
  · exact (congrArg (· ≫ eqToHom q₁) he₂.symm).trans (Category.assoc _ _ _)

/-- The algebras of the components of a homotopy of dg points over a transformation. -/
theorem algebra_component_edge {J : Type (u + 1)} [Category.{u} J] {F F' : J ⥤ CommAlgCat.{u} k}
    {α : F ⟶ F'} {H : nerve J ⊗ Δ[1] ⟶ (dgPoints S : SSet.{u + 1})}
    (hH : H ≫ dgPoints.algebra S = InfinityCat.nerveHomotopy α ≫ resolvedPoints k)
    {f g : nerve J ⟶ (dgPoints S : SSet.{u + 1})} (h₀ : ι₀ ≫ H = f) (h₁ : ι₁ ≫ H = g) (j : J) :
    (dgPoints.algebra S).app _ (MapEdge.component H h₀ h₁ (nerveEquiv.symm j)).edge =
      (resolvedPoints k).app _ (nerve.edgeMk (α.app j)).edge := by
  refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
  rw [Category.assoc, hH, ← Category.assoc, SSet.yonedaEquiv_comp, component_nerveHomotopy]
  rfl

omit [CharZero k] in
/-- The dg points of a product with a chart are a strict base change. -/
theorem isPullback_dgPointsMap_prodMap (S : Prestack k) {Z : Prestack k} (c : Y ⟶ Z) :
    IsPullback (dgPointsMap (prod.map (𝟙 S) c)) (dgPointsMap (prod.snd S Y))
      (dgPointsMap (prod.snd S Z)) (dgPointsMap c) :=
  isPullback_dgPointsMap_of_points (Tori.isPullback_prodMap_id S c) (prod.map_snd _ _)

variable {X : Over (Spec (CommRingCat.of k))} {R : CommAlgCat.{u} k}
  {P : nerve (ReductionPoint X) ⟶ (dgPoints (prod S (schemeDeRham X)) : SSet.{u + 1})}
  (hP : IsTensorPoints R P)

include hP

/-- Every chart has an initial point over the tensor product. -/
theorem IsTensorPoints.exists_isChartPoint {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (hy : IsStronglyInitial y) {c : Y ⟶ schemeDeRham X} {q : ReductionPoint X}
    (hq : (dgPointsMap c).app _ y = (finiteTypePoints X).app (op ⦋0⦌) (nerveEquiv.symm q)) :
    ∃ v, IsChartPoint R P q c y v := by
  obtain ⟨x, hx, hx₁, hxa⟩ := hP.exists_fst
  obtain ⟨y', hy₀, hy₁, hya⟩ := hP.exists_snd
  let e₀ := MapEdge.component y' hy₀ hy₁ (nerveEquiv.symm q)
  have hc : SSet.leftFibrations (dgPointsMap c) := leftFibrations_dgPointsMap c
    (IsDiscreteLeftFibration.leftFibrations_of_comp (isDiscreteLeftFibration_schemeDeRham X)
      (Hom.points_proj c) Y.property)
  obtain ⟨l, hl, hl'⟩ := hc.exists_lift_edge y e₀.edge (e₀.src_eq.trans hq.symm)
  have hv₂ : (dgPointsMap (prod.snd S (schemeDeRham X))).app _
      (P.app (op ⦋0⦌) (nerveEquiv.symm q)) =
        (dgPointsMap c).app _ ((dgPoints Y : SSet.{u + 1}).δ 0 l) :=
    ((δ_naturality_apply _ _ _).trans ((congrArg _ hl').trans e₀.tgt_eq)).symm
  obtain ⟨v, hv, hv'⟩ := exists_app_of_isPullback (isPullback_dgPointsMap_prodMap S c) _ _ hv₂
  have e₁ : (dgPointsMap (prod.fst S (schemeDeRham X))).app _
      (P.app (op ⦋0⦌) (nerveEquiv.symm q)) = (dgPointsMap (prod.fst S Y)).app _ v := by
    rw [← hv, ← NatTrans.comp_app_apply, ← dgPointsMap_comp, prod.map_fst, Category.comp_id]
  let a := (MapEdge.component x rfl hx₁ (nerveEquiv.symm q)).ofEq rfl e₁
  let b : Edge y ((dgPointsMap (prod.snd S Y)).app _ v) := Edge.mk l hl hv'.symm
  have hb : (dgPoints.algebra Y).app _ b.edge =
      (resolvedPoints k).app _ (nerve.edgeMk ((includeRight X R).app q)).edge := by
    refine Eq.trans ?_ (algebra_component_edge hya hy₀ hy₁ q)
    refine (congrArg (fun φ => φ.app _ l) (dgPointsMap_algebra c).symm).trans ?_
    exact congrArg ((dgPoints.algebra (schemeDeRham X)).app _) hl'
  exact ⟨v, isStronglyInitial_of_tensor (hx q) hy a (algebra_component_edge hxa rfl hx₁ q) b hb,
    hv, b, hb⟩

/-- The initial points of charts are natural in maps of charts. -/
theorem IsTensorPoints.exists_edge_map {Y' : Prestack k} {c : Y ⟶ schemeDeRham X}
    {c' : Y' ⟶ schemeDeRham X} {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    {y' : (dgPoints Y' : SSet.{u + 1}) _⦋0⦌} {q q' : ReductionPoint X}
    {v : (dgPoints (prod S Y) : SSet.{u + 1}) _⦋0⦌} (hv : IsChartPoint R P q c y v)
    {v' : (dgPoints (prod S Y') : SSet.{u + 1}) _⦋0⦌} (hv' : IsChartPoint R P q' c' y' v')
    {g : Y' ⟶ Y} (hg : g ≫ c = c') {m : q ⟶ q'} (E : Edge y ((dgPointsMap g).app _ y'))
    (hE : (dgPoints.algebra Y).app _ E.edge =
      (resolvedPoints k).app _ (nerve.edgeMk ((ReductionPoint.forget X).map m)).edge) :
    ∃ E' : Edge v ((dgPointsMap (prod.map (𝟙 S) g)).app _ v'),
      (dgPointsMap (prod.map (𝟙 S) c)).app _ E'.edge =
        P.app (op ⦋1⦌) (nerve.edgeMk m).edge := by
  obtain ⟨y₂, -, hy₁, hya⟩ := hP.exists_snd
  obtain ⟨e, he⟩ := hv.exists_edge
  obtain ⟨e', he'⟩ := hv'.exists_edge
  obtain ⟨b, hb⟩ := (leftFibrations_dgPointsAlgebra Y).exists_edge_square (resolvedPoints k)
    ((includeRight X R).naturality m) e he E hE (e'.map (dgPointsMap g))
    ((congrArg (fun φ => φ.app _ e'.edge) (dgPointsMap_algebra g)).trans he')
  have sq := isPullback_dgPointsMap_prodMap S c
  -- the two edges of the de Rham prestack
  have hT : IsDiscreteLeftFibration (dgPoints.algebra (schemeDeRham X)) :=
    (isDiscreteLeftFibration_schemeDeRham X).of_isPullback (isPullback_dgPoints _)
  have hPb : (dgPointsMap (prod.snd S (schemeDeRham X))).app _
      (P.app (op ⦋1⦌) (nerve.edgeMk m).edge) = (dgPointsMap c).app _ b.edge := by
    refine hT.eq_of_app_eq ?_ ?_
    · refine Eq.trans ?_ (hb.symm.trans (congrArg (fun φ => φ.app _ b.edge)
        (dgPointsMap_algebra c).symm))
      have h := congrArg (ι₁ ≫ ·) hya
      simp only [ι₁_nerveHomotopy_assoc, reassoc_of% hy₁] at h
      exact (congrArg (fun φ => φ.app _ (nerve.edgeMk m).edge) h).trans
        (congrArg ((resolvedPoints k).app _) (nerveMap_app_mk₁ _ m))
    · have h : (dgPointsMap (prod.snd S (schemeDeRham X))).app _
          (P.app (op ⦋0⦌) (nerveEquiv.symm q)) =
            (dgPointsMap c).app _ ((dgPointsMap (prod.snd S Y)).app _ v) := by
        rw [← hv.map_eq]
        exact congrArg (fun φ => φ.app _ v) sq.w
      rw [vertexOf_zero_one, vertexOf_zero_one]
      exact ((nerve.edgeMk m).map (P ≫ dgPointsMap (prod.snd S (schemeDeRham X)))).src_eq.trans
        (h.trans (b.map (dgPointsMap c)).src_eq.symm)
  obtain ⟨l, hl, hl'⟩ := exists_app_of_isPullback sq _ _ hPb
  refine ⟨Edge.mk l (app_ext_of_isPullback sq ?_ ?_) (app_ext_of_isPullback sq ?_ ?_), hl⟩
  · exact (δ_naturality_apply _ _ _).trans ((congrArg _ hl).trans
      (((nerve.edgeMk m).map P).src_eq.trans hv.map_eq.symm))
  · exact (δ_naturality_apply _ _ _).trans ((congrArg _ hl').trans b.src_eq)
  · refine (δ_naturality_apply _ _ _).trans ((congrArg _ hl).trans
      (((nerve.edgeMk m).map P).tgt_eq.trans (hv'.map_eq.symm.trans ?_)))
    rw [← NatTrans.comp_app_apply, ← dgPointsMap_comp, prodMap_comp_prodMap, hg, Category.comp_id]
  · refine (δ_naturality_apply _ _ _).trans ((congrArg _ hl').trans (b.tgt_eq.trans ?_))
    exact congrArg (fun φ => φ.app _ v') (isPullback_dgPointsMap_prodMap S g).w.symm

end SatakeTheory.CoarseFunctor

end
