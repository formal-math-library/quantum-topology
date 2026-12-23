import Canon.DerivedGeometry.BarCosimplicialAlgebra
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Translation
import Canon.Lemmas.FoundationalLemmas.SiftedCategory.SimplexCategoryOp

/-!
# The bar construction of an affine group and its trivial torsors

The tensor powers of `H` carry trivial torsors of `G = Spec H`, which form a cosimplicial object
of the classifying prestack: the simplices of the bar construction.  A map from its term in degree
`n` to a trivial torsor over `R` is a tuple of `n + 1` points of `G(R)`, its vertices, and each
such tuple comes from one map.  So the maps from the bar construction to one trivial torsor are the
simplices of a codiscrete simplicial set, and form a contractible category.

## Main definitions and results

* `MainEquivalence.barTorsors`: the trivial torsors over the tensor powers of `H`.
* `MainEquivalence.barVertex`, `MainEquivalence.barLift`: the vertices of a map and the map with
  given vertices.
* `MainEquivalence.toBarCone`, `MainEquivalence.fromBarTip`: the contraction.
-/

universe u

open CategoryTheory Simplicial DerivedGeometry WithConv HopfAlgebra
open FoundationalLemmas.SiftedCategory

noncomputable section

namespace MainEquivalence

variable (k : Type u) [CommRing k] (H : Type u) [CommRing H] [HopfAlgebra k H]

/-- The product of the tautological points of a tensor power of `H` over an interval, as a point
of `G`. -/
def barPoint (n a b : ℕ) : Points k H (tensorPower k H n) :=
  Points.ofAlgHom k H (intervalProd (tensorPowerPoint k H (n := n)) a b).ofConv

/-- Maps of the bar construction carry products over an interval to products over the interval
between the images of its ends. -/
theorem pointsMap_barPoint {m n : ℕ} (φ : Fin (m + 1) →o Fin (n + 1)) {a b : Fin (m + 1)}
    (h : a ≤ b) :
    pointsMap k H (barMap k H φ) (barPoint k H m a b) = barPoint k H n (φ a) (φ b) := by
  refine Units.ext ?_
  refine (map_intervalProd (mapPoints (barMap k H φ)) (tensorPowerPoint k H) a b).trans ?_
  refine Eq.trans ?_ (intervalProd_nervePullback φ (tensorPowerPoint k H) a b h)
  congr 1
  funext i
  exact WithConv.ext (tensorPowerLift_comp_single _ i)

/-- The trivial torsors over the tensor powers of `H`, the terms of the bar construction: a map of
ordinals moves the trivialisation by the product of the tautological points before its first
value. -/
def barTorsors : SimplexCategory ⥤ TrivialTorsors k H where
  obj n := ⟨(barCosimplicialAlgebra k H).obj n, PUnit.unit⟩
  map {m n} φ :=
    { base := (barCosimplicialAlgebra k H).map φ
      elem := barPoint k H n.len 0 (φ.toOrderHom 0)
      act_map := rfl }
  map_id n := ActedFunctor.QuotientPoint.Hom.ext ((barCosimplicialAlgebra k H).map_id n)
    (Units.ext (intervalProd_self (tensorPowerPoint k H) 0))
  map_comp {l m n} φ ψ := by
    refine ActedFunctor.QuotientPoint.Hom.ext ((barCosimplicialAlgebra k H).map_comp φ ψ) ?_
    change _ = barPoint k H n.len 0 (ψ.toOrderHom 0) *
      pointsMap k H (barMap k H ψ.toOrderHom) (barPoint k H m.len (0 : Fin (m.len + 1))
        (φ.toOrderHom 0))
    rw [pointsMap_barPoint k H _ (Fin.zero_le _)]
    exact Units.ext (intervalProd_mul _ (Nat.zero_le _)
      (ψ.toOrderHom.monotone (Fin.zero_le _))).symm

variable {k H} {n : SimplexCategory} {y : TrivialTorsors k H}

/-- The map of algebras under a map from a term of the bar construction. -/
def barAlgHom (f : (barTorsors k H).obj n ⟶ y) : tensorPower k H n.len →ₐ[k] y.base :=
  f.base.hom

/-- The vertices of a map from a term of the bar construction to a trivial torsor. -/
def barVertex (f : (barTorsors k H).obj n ⟶ y) (i : Fin (n.len + 1)) : Points k H y.base :=
  (show Points k H y.base from f.elem) * pointsMap k H (barAlgHom f) (barPoint k H n.len 0 i)

/-- Products of tautological points over adjacent intervals multiply. -/
theorem barPoint_mul (m : ℕ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    barPoint k H m a b * barPoint k H m b c = barPoint k H m a c :=
  Units.ext (intervalProd_mul _ hab hbc)

/-- A map of the bar construction reindexes the vertices. -/
theorem barVertex_comp {m : SimplexCategory} (φ : m ⟶ n) (f : (barTorsors k H).obj n ⟶ y)
    (i : Fin (m.len + 1)) :
    barVertex ((barTorsors k H).map φ ≫ f) i = barVertex f (φ.toOrderHom i) := by
  have h := congrArg (pointsMap k H (barAlgHom f))
    (pointsMap_barPoint k H φ.toOrderHom (Fin.zero_le i))
  have h' := congrArg (pointsMap k H (barAlgHom f)) (barPoint_mul (k := k) (H := H) n.len
    (Nat.zero_le (φ.toOrderHom 0 : ℕ)) (φ.toOrderHom.monotone (Fin.zero_le i)))
  rw [map_mul, ← h] at h'
  exact (mul_assoc (G := Points k H y.base) _ _ _).trans
    (congrArg ((show Points k H y.base from f.elem) * ·) h')

/-- The first vertex is the group element of the map. -/
theorem barVertex_zero (f : (barTorsors k H).obj n ⟶ y) : barVertex f 0 = f.elem := by
  have h : barPoint k H n.len 0 (0 : Fin (n.len + 1)) = 1 :=
    Units.ext (intervalProd_self (tensorPowerPoint k H) 0)
  rw [barVertex, h, map_one]
  exact mul_one (M := Points k H y.base) _

/-- Two consecutive vertices differ by the image of a tautological point. -/
theorem barVertex_succ (f : (barTorsors k H).obj n ⟶ y) (i : Fin n.len) :
    barVertex f i.succ = barVertex f i.castSucc *
      pointsMap k H (barAlgHom f) (Points.ofAlgHom k H (tensorPowerPoint k H i).ofConv) := by
  have h : barPoint k H n.len i (i + 1) = Points.ofAlgHom k H (tensorPowerPoint k H i).ofConv :=
    Units.ext (intervalProd_succ_self _ i)
  rw [barVertex, barVertex, ← h, mul_assoc, ← map_mul]
  exact congrArg _ (congrArg _ (barPoint_mul n.len (Nat.zero_le _) (Nat.le_succ _)).symm)

/-- A map out of a term of the bar construction is determined by its vertices. -/
theorem barVertex_injective {f g : (barTorsors k H).obj n ⟶ y}
    (h : ∀ i, barVertex f i = barVertex g i) : f = g := by
  refine ActedFunctor.QuotientPoint.Hom.ext (CommAlgCat.hom_ext ?_) ?_
  · refine PiTensorProduct.algHom_ext fun i => ?_
    have h₁ := h i.succ
    rw [barVertex_succ, barVertex_succ, h, mul_right_inj] at h₁
    exact congrArg (fun p : Points k H y.base => p.val.ofConv) h₁
  · exact (barVertex_zero f).symm.trans ((h 0).trans (barVertex_zero g))

/-- The map out of a term of the bar construction with given vertices. -/
def barLift (a : Fin (n.len + 1) → Points k H y.base) : (barTorsors k H).obj n ⟶ y where
  base := CommAlgCat.ofHom (tensorPowerLift fun i => ((a i.castSucc)⁻¹ * a i.succ).val)
  elem := a 0
  act_map := rfl

/-- Its vertices are the given ones. -/
theorem barVertex_barLift (a : Fin (n.len + 1) → Points k H y.base) (i : Fin (n.len + 1)) :
    barVertex (barLift a) i = a i := by
  induction i using Fin.induction with
  | zero => exact barVertex_zero _
  | succ i ih =>
    rw [barVertex_succ, ih]
    have h : pointsMap k H (barAlgHom (barLift a))
        (Points.ofAlgHom k H (tensorPowerPoint k H i).ofConv) = (a i.castSucc)⁻¹ * a i.succ :=
      Units.ext (WithConv.ext (tensorPowerLift_comp_single _ i))
    rw [h, mul_inv_cancel_left]

/-- The bar construction over a trivial torsor, with a new first vertex at the identity. -/
def barCone (y : TrivialTorsors k H) :
    CostructuredArrow (barTorsors k H) y ⥤ CostructuredArrow (barTorsors k H) y where
  obj X := CostructuredArrow.mk (Y := addVertex X.left)
    (barLift (n := addVertex X.left) (Fin.cons 1 (barVertex X.hom)))
  map {X Y} φ := CostructuredArrow.homMk (extendFirst (φ.left ≫ succVertex Y.left))
    (barVertex_injective fun i => by
      rw [CostructuredArrow.mk_hom_eq_self, CostructuredArrow.mk_hom_eq_self, barVertex_comp,
        barVertex_barLift, barVertex_barLift]
      induction i using Fin.cases with
      | zero => rfl
      | succ i =>
        change barVertex Y.hom (φ.left.toOrderHom i) = barVertex X.hom i
        rw [← barVertex_comp, CostructuredArrow.w])
  map_id X := CostructuredArrow.hom_ext _ _ (SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun i => by induction i using Fin.cases <;> rfl)))
  map_comp f g := CostructuredArrow.hom_ext _ _ (SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun i => by induction i using Fin.cases <;> rfl)))

/-- Each map from the bar construction maps to its cone. -/
def toBarCone (y : TrivialTorsors k H) : 𝟭 _ ⟶ barCone y where
  app X := CostructuredArrow.homMk (succVertex X.left) (barVertex_injective fun i => by
    refine (barVertex_comp _ _ i).trans ((barVertex_barLift _ _).trans ?_)
    rfl)
  naturality _ _ _ := CostructuredArrow.hom_ext _ _
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl)))

/-- The tip of the cones: the vertex at the identity. -/
def barTip (y : TrivialTorsors k H) : CostructuredArrow (barTorsors k H) y :=
  CostructuredArrow.mk (Y := (⦋0⦌ : SimplexCategory)) (barLift (n := ⦋0⦌) (y := y) fun _ => 1)

/-- The tip maps to each cone. -/
def fromBarTip (y : TrivialTorsors k H) : (Functor.const _).obj (barTip y) ⟶ barCone y where
  app X := CostructuredArrow.homMk (firstVertex X.left) (barVertex_injective fun i => by
    refine (barVertex_comp _ _ i).trans ((barVertex_barLift _ _).trans ?_)
    exact (barVertex_barLift (n := ⦋0⦌) (y := y) (fun _ => 1) i).symm)
  naturality _ _ _ := CostructuredArrow.hom_ext _ _
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl)))

end MainEquivalence

end
