import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.DiscretePoints
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.MainEquivalence.Reducible.PointIdeals

/-!
# Ideals on the product with a de Rham prestack

Let `X` be an integral scheme of finite type over an algebraically closed field and `T` a prestack.
Ideals of the algebras of components of all points of `T × X_dR` that are carried to each other by
pushing points forward are *horizontal*: at two points with the same component in `T` one of them is
the unit ideal if the other is.

So for a closed subprestack `Z₀` of a prestack `Z` a map `T × X_dR ⟶ Z` that misses `Z₀` at one
point of `X` misses it everywhere: a horizontal section that is not zero at one point has no zeros.

## Main results

* `SatakeTheory.MainEquivalence.PointIdeals.ideal_eq_top_of_eq_top`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat AlgebraicGeometry DerivedGeometry
  LanglandsStatement SatakeTheory.RankOne.LanglandsStatement
  SatakeTheory.RankOne.LanglandsStatement.CentralTwistFixtures

noncomputable section

namespace SatakeTheory.MainEquivalence.PointIdeals

variable {k : Type u} [Field k]

section Ideals

variable {E : SSet.{u + 1}} {p : E ⟶ animatedAlgebras k}
  (J : ∀ v : E _⦋0⦌, Ideal (pointRing (animatedAlgebras.piZero k) p v))

/-- The ideal of a family at a point over a discrete algebra. -/
def idealAt (x : DiscretePoint p) : Ideal x.R :=
  (J x.pt).map x.ringIso.hom.hom

variable {J} (hJ : ∀ ⦃v w : E _⦋0⦌⦄ (e : Edge v w),
  (J v).map (pointMap (animatedAlgebras.piZero k) p e).hom = J w)
include hJ

/-- Edges carry the ideals to each other. -/
theorem map_idealAt {x y : DiscretePoint p} (e : Edge x.pt y.pt) :
    (idealAt J x).map (DiscretePoint.hom e).hom = idealAt J y := by
  rw [idealAt, idealAt, ← hJ e, map_map_comp, map_map_comp, DiscretePoint.hom,
    Iso.hom_inv_id_assoc]

end Ideals

section DeRham

variable {X : Over (Spec (CommRingCat.of k))}

/-- A point over the reduction of an algebra, as a point of the de Rham prestack. -/
def deRhamPoint (D : CommAlgCat.{u} k) (ξ : (reducedPoints X).obj D) :
    (schemeDeRham X).points _⦋0⦌ :=
  (PointedPoints.toDeRham (ofAlgebraFunctor_reducedPiZero k)).app (op ⦋0⦌)
    (nerveEquiv.symm (Functor.elementsMk _ D ξ))

/-- It lies over the algebra. -/
theorem proj_deRhamPoint (D : CommAlgCat.{u} k) (ξ : (reducedPoints X).obj D) :
    (schemeDeRham X).proj.app (op ⦋0⦌) (deRhamPoint D ξ) = discreteVertex D :=
  congrArg ((animatedAlgebras.ofAlgebraFunctor k).app _) (ComposableArrows.ext₀ rfl)

/-- Points over the reductions of algebras are pushed forward. -/
theorem exists_edge_deRhamPoint {D D' : CommAlgCat.{u} k} (φ : D ⟶ D')
    (ξ : (reducedPoints X).obj D) :
    ∃ e : Edge (deRhamPoint D ξ) (deRhamPoint D' ((reducedPoints X).map φ ξ)),
      (schemeDeRham X).proj.app (op ⦋1⦌) e.edge = (discreteEdge φ).edge := by
  refine ⟨(nerve.edgeMk (CategoryOfElements.homMk _ _ φ rfl)).map
    (PointedPoints.toDeRham (ofAlgebraFunctor_reducedPiZero k)), ?_⟩
  exact congrArg ((animatedAlgebras.ofAlgebraFunctor k).app _) (ComposableArrows.ext₁ rfl rfl
    ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- The reduced components of a discrete algebra. -/
theorem reducedPiZero_discreteVertex (D : CommAlgCat.{u} k) :
    (animatedAlgebras.reducedPiZero k).app (op ⦋0⦌) (discreteVertex D) =
      nerveEquiv.symm ((discreteReduction k).obj D) := by
  change (animatedAlgebras.ofAlgebraFunctor k ≫ animatedAlgebras.reducedPiZero k).app (op ⦋0⦌)
    (nerveEquiv.symm D) = _
  rw [ofAlgebraFunctor_reducedPiZero]
  exact ComposableArrows.ext₀ rfl

/-- All points over discrete algebras are of this kind. -/
theorem exists_deRhamPoint_eq {v : (schemeDeRham X).points _⦋0⦌} {D : CommAlgCat.{u} k}
    (hv : (schemeDeRham X).proj.app (op ⦋0⦌) v = discreteVertex D) : ∃ ξ, v = deRhamPoint D ξ := by
  obtain ⟨⟨z, A⟩, h⟩ := v
  obtain rfl : A = discreteVertex D := hv
  have h' : (ClassicalPrestack.ofFunctor (algebraPoints X)).pointsProjection.app
    (op ⦋0⦌) z = (animatedAlgebras.reducedPiZero k).app (op ⦋0⦌) (discreteVertex D) := h
  have hR := h'.trans (reducedPiZero_discreteVertex D)
  obtain ⟨⟨R, ζ⟩, rfl⟩ := nerveEquiv.symm.surjective z
  obtain rfl : R = (discreteReduction k).obj D := congrArg nerveEquiv hR
  refine ⟨ζ, Subtype.ext (Prod.ext (ComposableArrows.ext₀ rfl) ?_)⟩
  exact congrArg ((animatedAlgebras.ofAlgebraFunctor k).app _) (ComposableArrows.ext₀ rfl)

variable {T E : SSet.{u + 1}} {t : T ⟶ animatedAlgebras k} {a : E ⟶ T}
  {b : E ⟶ (schemeDeRham X).points} (sq : IsPullback a b t (schemeDeRham X).proj)

/-- A point of `T` and a point of the de Rham prestack. -/
def pairAt (x : DiscretePoint t) (ξ : (reducedPoints X).obj x.R) : DiscretePoint (a ≫ t) where
  pt := (exists_app_of_isPullback sq x.pt (deRhamPoint x.R ξ)
    (x.over.trans (proj_deRhamPoint x.R ξ).symm)).choose
  R := x.R
  over := (congrArg (t.app _) (exists_app_of_isPullback sq x.pt (deRhamPoint x.R ξ)
    (x.over.trans (proj_deRhamPoint x.R ξ).symm)).choose_spec.1).trans x.over

/-- The first component of a pair. -/
theorem fst_pairAt (x : DiscretePoint t) (ξ : (reducedPoints X).obj x.R) :
    a.app (op ⦋0⦌) (pairAt sq x ξ).pt = x.pt :=
  (exists_app_of_isPullback sq x.pt (deRhamPoint x.R ξ)
    (x.over.trans (proj_deRhamPoint x.R ξ).symm)).choose_spec.1

/-- The second component of a pair. -/
theorem snd_pairAt (x : DiscretePoint t) (ξ : (reducedPoints X).obj x.R) :
    b.app (op ⦋0⦌) (pairAt sq x ξ).pt = deRhamPoint x.R ξ :=
  (exists_app_of_isPullback sq x.pt (deRhamPoint x.R ξ)
    (x.over.trans (proj_deRhamPoint x.R ξ).symm)).choose_spec.2

/-- An edge of `T` gives edges of pairs. -/
theorem exists_edge_pairAt {x y : DiscretePoint t} {c : Edge x.pt y.pt} {φ : x.R ⟶ y.R}
    (hc : t.app (op ⦋1⦌) c.edge = (discreteEdge φ).edge)
    (ξ : (reducedPoints X).obj x.R) :
    ∃ e : Edge (pairAt sq x ξ).pt (pairAt sq y ((reducedPoints X).map φ ξ)).pt,
      DiscretePoint.hom e = φ := by
  obtain ⟨d, hd⟩ := exists_edge_deRhamPoint φ ξ
  obtain ⟨e, he₁, he₂⟩ := exists_app_of_isPullback sq c.edge d.edge (hc.trans hd.symm)
  refine ⟨Edge.mk e ?_ ?_, DiscretePoint.hom_eq_of_edge ?_⟩
  · refine app_ext_of_isPullback sq ?_ ?_
    · rw [δ_naturality_apply, he₁, c.src_eq, fst_pairAt]
    · rw [δ_naturality_apply, he₂, d.src_eq, snd_pairAt]
  · refine app_ext_of_isPullback sq ?_ ?_
    · rw [δ_naturality_apply, he₁, c.tgt_eq, fst_pairAt]
    · rw [δ_naturality_apply, he₂, d.tgt_eq, snd_pairAt]
  · exact (congrArg (t.app _) he₁).trans hc

variable (ht : leftFibrations t)

/-- A point over a discrete algebra pushed forward along a map. -/
def pushTo (x : DiscretePoint t) {D : CommAlgCat.{u} k} (i : x.R ⟶ D) : DiscretePoint t :=
  ⟨(DiscretePoint.exists_lift ht x i).choose, D,
    (DiscretePoint.exists_lift ht x i).choose_spec.choose⟩

/-- The edge of pushing forward. -/
theorem exists_edge_pushTo (x : DiscretePoint t) {D : CommAlgCat.{u} k} (i : x.R ⟶ D) :
    ∃ e : Edge x.pt (pushTo ht x i).pt, t.app (op ⦋1⦌) e.edge = (discreteEdge i).edge ∧
      DiscretePoint.hom (x := x) (y := pushTo ht x i) e = i :=
  (DiscretePoint.exists_lift ht x i).choose_spec.choose_spec

/-- Pushing forward in two steps. -/
theorem exists_edge_pushTo_comp (x : DiscretePoint t) {D D' : CommAlgCat.{u} k} (i : x.R ⟶ D)
    (φ : D ⟶ D') : ∃ e : Edge (pushTo ht x i).pt (pushTo ht x (i ≫ φ)).pt,
      t.app (op ⦋1⦌) e.edge = (discreteEdge φ).edge := by
  obtain ⟨e, -, he⟩ := exists_edge_pushTo ht x i
  obtain ⟨e', -, he'⟩ := exists_edge_pushTo ht x (i ≫ φ)
  obtain ⟨w, hw, -⟩ := DiscretePoint.exists_factor ht (x := x) (y := pushTo ht x i)
    (z := pushTo ht x (i ≫ φ)) e e' (φ := φ) ((congrArg (· ≫ φ) he).trans he'.symm)
  exact ⟨w, hw⟩

variable {J : ∀ v : E _⦋0⦌, Ideal (pointRing (animatedAlgebras.piZero k) (a ≫ t) v)}
  (hJ : ∀ ⦃v w : E _⦋0⦌⦄ (e : Edge v w),
    (J v).map (pointMap (animatedAlgebras.piZero k) (a ≫ t) e).hom = J w)
include ht hJ

/-- Over a field the ideals vanish at all points if they vanish at one. -/
theorem idealAt_pairAt_eq_bot [IsAlgClosed k] [IsIntegral X.left] [LocallyOfFiniteType X.hom]
    {x : DiscretePoint t} (hx : IsField x.R) {ξ : (reducedPoints X).obj x.R}
    (ξ' : (reducedPoints X).obj x.R) (h : idealAt J (pairAt sq x ξ) = ⊥) :
    idealAt J (pairAt sq x ξ') = ⊥ := by
  let I : ∀ {D : CommAlgCat.{u} k}, (x.R ⟶ D) → (reducedPoints X).obj D → Ideal D :=
    fun i ξ => idealAt J (pairAt sq (pushTo ht x i) ξ)
  have hI : ∀ {D D' : CommAlgCat.{u} k} (i : x.R ⟶ D) (φ : D ⟶ D') (ξ),
      (I i ξ).map φ.hom = I (i ≫ φ) ((reducedPoints X).map φ ξ) := by
    intro D D' i φ ξ
    obtain ⟨c, hc⟩ := exists_edge_pushTo_comp ht x i φ
    obtain ⟨e, he⟩ := exists_edge_pairAt sq (x := pushTo ht x i) (y := pushTo ht x (i ≫ φ)) hc ξ
    exact (congrArg (fun f : D ⟶ D' => (I i ξ).map f.hom) he).symm.trans (map_idealAt hJ e)
  obtain ⟨c, hc, -⟩ := exists_edge_pushTo ht x (𝟙 x.R)
  have key : ∀ ζ, idealAt J (pairAt sq x ζ) = I (𝟙 x.R) ((reducedPoints X).map (𝟙 x.R) ζ) := by
    intro ζ
    obtain ⟨e, he⟩ := exists_edge_pairAt sq (x := x) (y := pushTo ht x (𝟙 x.R)) hc ζ
    exact (Ideal.map_id _).symm.trans
      ((congrArg (fun f : x.R ⟶ x.R => (idealAt J (pairAt sq x ζ)).map f.hom) he).symm.trans
        (map_idealAt hJ e))
  rw [key] at h ⊢
  exact ideal_eq_bot_of_eq_bot hI hx _ h

omit ht hJ in
/-- Two readings of an edge to a point over a discrete algebra give one map. -/
theorem pointMap_ringIso_eq {y : T _⦋0⦌} {z z' : DiscretePoint t} (hR : z.R = z'.R)
    {c : Edge y z.pt} {c' : Edge y z'.pt} (h : c.edge = c'.edge) :
    pointMap (animatedAlgebras.piZero k) t c ≫ z.ringIso.hom ≫ eqToHom hR =
      pointMap (animatedAlgebras.piZero k) t c' ≫ z'.ringIso.hom := by
  obtain ⟨z, R, hz⟩ := z
  obtain ⟨z', R', hz'⟩ := z'
  obtain rfl : R = R' := hR
  obtain rfl : z = z' := c.tgt_eq.symm.trans ((congrArg (T.δ 0) h).trans c'.tgt_eq)
  obtain rfl : c = c' := Edge.ext h
  rw [eqToHom_refl, Category.comp_id]

omit ht in
/-- A point of `E` is pushed forward with its first component. -/
theorem exists_idealAt_pairAt_eq {x : DiscretePoint t} {w : E _⦋0⦌}
    {c : Edge (a.app (op ⦋0⦌) w) x.pt} {φ : pointRing (animatedAlgebras.piZero k) (a ≫ t) w ⟶ x.R}
    (hφ : pointMap (animatedAlgebras.piZero k) t c ≫ x.ringIso.hom = φ) :
    ∃ ξ, idealAt J (pairAt sq x ξ) = (J w).map φ.hom := by
  have hw : t.app (op ⦋0⦌) (a.app (op ⦋0⦌) w) =
      (schemeDeRham X).proj.app (op ⦋0⦌) (b.app (op ⦋0⦌) w) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app sq.w (op ⦋0⦌)) w
  obtain ⟨z, d, hz, hd⟩ := (schemeDeRham X).property.exists_edge_lift (b.app (op ⦋0⦌) w)
    ((c.map t).ofEq hw rfl)
  obtain ⟨ξ, rfl⟩ := exists_deRhamPoint_eq (hz.trans x.over)
  obtain ⟨e, he₁, he₂⟩ := exists_app_of_isPullback sq c.edge d.edge hd.symm
  refine ⟨ξ, ?_⟩
  let e' : Edge w (pairAt sq x ξ).pt := Edge.mk e
    (app_ext_of_isPullback sq (by rw [δ_naturality_apply, he₁, c.src_eq])
      (by rw [δ_naturality_apply, he₂, d.src_eq]))
    (app_ext_of_isPullback sq (by rw [δ_naturality_apply, he₁, c.tgt_eq, fst_pairAt])
      (by rw [δ_naturality_apply, he₂, d.tgt_eq, snd_pairAt]))
  have key := pointMap_ringIso_eq (z' := x)
    (z := ⟨a.app (op ⦋0⦌) (pairAt sq x ξ).pt, x.R, (pairAt sq x ξ).over⟩) rfl (c := e'.map a)
    (c' := c) he₁
  rw [eqToHom_refl, Category.comp_id] at key
  rw [idealAt, ← hJ e', map_map_comp]
  exact congrArg (fun f : pointRing (animatedAlgebras.piZero k) (a ≫ t) w ⟶ x.R => (J w).map f.hom)
    (key.trans hφ)

include sq in
/-- Ideals over the product: at two points with one first component both are the unit ideal. -/
theorem ideal_eq_top_of_fst_eq [IsAlgClosed k] [IsIntegral X.left] [LocallyOfFiniteType X.hom]
    {v w : E _⦋0⦌} (h : a.app (op ⦋0⦌) v = a.app (op ⦋0⦌) w) (hv : J v = ⊤) : J w = ⊤ := by
  by_contra hw
  obtain ⟨M, hM, hwM⟩ := Ideal.exists_le_maximal _ hw
  let K := CommAlgCat.of k (pointRing (animatedAlgebras.piZero k) (a ≫ t) w ⧸ M)
  have hK : IsField K := (Ideal.Quotient.maximal_ideal_iff_isField_quotient M).1 hM
  let φ : pointRing (animatedAlgebras.piZero k) (a ≫ t) w ⟶ K :=
    CommAlgCat.ofHom (Ideal.Quotient.mkₐ k M)
  obtain ⟨z, hz, c, hc⟩ := exists_edge_discretePoint ht (a.app (op ⦋0⦌) w) φ
  obtain ⟨ξ, hξ⟩ := exists_idealAt_pairAt_eq sq hJ (x := ⟨z, K, hz⟩) hc
  obtain ⟨ζ, hζ⟩ := exists_idealAt_pairAt_eq sq hJ (w := v) (x := ⟨z, K, hz⟩)
    (c := c.ofEq h.symm rfl) rfl
  have h₀ : idealAt J (pairAt sq ⟨z, K, hz⟩ ξ) = ⊥ := by
    rw [hξ]
    exact (Ideal.map_eq_bot_iff_le_ker φ.hom).2 (hwM.trans_eq (Ideal.Quotient.mkₐ_ker k M).symm)
  have h₁ := idealAt_pairAt_eq_bot sq ht hJ hK ζ h₀
  rw [hζ, hv, Ideal.map_top] at h₁
  have := hK.nontrivial
  exact top_ne_bot (α := Ideal K) h₁

omit hJ in
include sq in
/-- **Horizontal sections do not jump.** -/
theorem ideal_eq_top_of_eq_top [IsAlgClosed k] [IsIntegral X.left] [LocallyOfFiniteType X.hom]
    {p : E ⟶ animatedAlgebras k} (hp : a ≫ t = p)
    {J : ∀ v : E _⦋0⦌, Ideal (pointRing (animatedAlgebras.piZero k) p v)}
    (hJ : ∀ ⦃v w : E _⦋0⦌⦄ (e : Edge v w),
      (J v).map (pointMap (animatedAlgebras.piZero k) p e).hom = J w)
    {v w : E _⦋0⦌} (h : a.app (op ⦋0⦌) v = a.app (op ⦋0⦌) w) (hv : J v = ⊤) : J w = ⊤ := by
  subst hp
  exact ideal_eq_top_of_fst_eq sq ht hJ h hv

end DeRham

end SatakeTheory.MainEquivalence.PointIdeals

end
