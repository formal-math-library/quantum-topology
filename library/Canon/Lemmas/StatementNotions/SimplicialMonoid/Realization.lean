/-
The geometric realisation of a simplicial monoid.
-/
import Canon.Lemmas.ComplementaryLemmas.RealizedOperad.Product
import Canon.Lemmas.StatementNotions.SimplicialMonoid.SingularSimplices

/-!
# The geometric realisation of a simplicial monoid

The realisation of a simplicial monoid is a monoid: two points lie in simplices with the same
barycentric coordinates, and their product is the point of the product of the simplices with these
coordinates.  The product of two continuous maps from a compact Hausdorff space is continuous, so
the singular simplices form a simplicial monoid, in which the given one maps.

## Main definitions

* `StatementNotions.SimplicialMonoid.Realization A`: the realisation of the simplicial monoid `A`, a
  space with a product.
* `StatementNotions.SimplicialMonoid.toSingularMonoid A`: the simplices of `A` as singular simplices
  of the realisation.
* `StatementNotions.SimplicialMonoid.singularMonoidMap θ`: the map induced by a map of simplicial
  monoids.

## Main results

* `StatementNotions.SimplicialMonoid.Realization.point_mul_point`: the product of two points.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial SSet

noncomputable section

namespace StatementNotions.SimplicialMonoid

variable (A : SimplicialObject MonCat.{0})

/-- The simplicial set beneath a simplicial monoid, in the same universe. -/
abbrev forgetMonoid : SSet.{0} := ((SimplicialObject.whiskering _ _).obj (forget MonCat)).obj A

/-- The product of simplices. -/
abbrev forgetMonoidMonoid (j : SimplexCategoryᵒᵖ) : Monoid ((forgetMonoid A).obj j) :=
  inferInstanceAs (Monoid (A.obj j))

attribute [local instance] forgetMonoidMonoid

/-- The **geometric realisation of a simplicial monoid**. -/
def Realization : Type := SSet.toTop.obj (forgetMonoid A)

instance : TopologicalSpace (Realization A) :=
  inferInstanceAs (TopologicalSpace (SSet.toTop.obj (forgetMonoid A)))

variable {A} {B : SimplicialObject MonCat.{0}}

namespace Realization

/-- The point of a simplex with given barycentric coordinates. -/
def point {n : ℕ} (σ : (forgetMonoid A) _⦋n⦌) : C(stdSimplex ℝ (Fin (n + 1)), Realization A) :=
  simplexMap σ

/-- Three points lie in simplices of one dimension and have the same coordinates there. -/
theorem exists_point_eq (p q r : Realization A) : ∃ (n : ℕ) (ρ σ τ : (forgetMonoid A) _⦋n⦌) (t : _),
    point ρ t = p ∧ point σ t = q ∧ point τ t = r := by
  obtain ⟨l, ρ, u, rfl⟩ := exists_simplexMap_eq (X := forgetMonoid A) p
  obtain ⟨m, σ, s, rfl⟩ := exists_simplexMap_eq (X := forgetMonoid A) q
  obtain ⟨n, τ, t, rfl⟩ := exists_simplexMap_eq (X := forgetMonoid A) r
  obtain ⟨k, c, w, rfl, rfl⟩ := exists_chain s t
  obtain ⟨k', c', w', rfl, rfl⟩ := exists_chain u w
  exact ⟨k', (forgetMonoid A).map (SimplexCategory.mkHom (OrderHom.fst.comp c')).op ρ,
    (forgetMonoid A).map (SimplexCategory.mkHom (OrderHom.snd.comp c')).op
      ((forgetMonoid A).map (SimplexCategory.mkHom (OrderHom.fst.comp c)).op σ),
    (forgetMonoid A).map (SimplexCategory.mkHom (OrderHom.snd.comp c')).op
      ((forgetMonoid A).map (SimplexCategory.mkHom (OrderHom.snd.comp c)).op τ), w',
    simplexMap_map _ ρ w', (simplexMap_map _ _ w').trans (simplexMap_map _ σ _),
    (simplexMap_map _ _ w').trans (simplexMap_map _ τ _)⟩

/-- A vertex of a simplex, as a point. -/
theorem point_const {n : ℕ} (σ : (forgetMonoid A) _⦋n⦌) (i : Fin (n + 1)) (t) :
    point ((forgetMonoid A).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op σ) t =
      point σ (stdSimplex.vertex i) := by
  refine (simplexMap_map _ σ t).trans (congrArg (point σ) ?_)
  rw [Subsingleton.elim t (stdSimplex.vertex 0)]
  exact stdSimplex.map_vertex _ _

/-- The product of simplices, as a map of simplicial sets. -/
def product : forgetMonoid A ⊗ forgetMonoid A ⟶ forgetMonoid A where
  app _ := ↾fun x => x.1 * x.2
  naturality _ _ θ := by
    ext x
    exact (map_mul (A.map θ).hom x.1 x.2).symm

instance : Mul (Realization A) where
  mul p q := SSet.toTop.map product
    ((ComplementaryLemmas.RealizedOperad.exists_prod_inverse _ _).choose (p, q))

/-- **The product of two points** with the same coordinates is taken in the product of their
simplices. -/
theorem point_mul_point {n : ℕ} (σ τ : (forgetMonoid A) _⦋n⦌) (t : stdSimplex ℝ (Fin (n + 1))) :
    point σ t * point τ t = point (σ * τ) t :=
  (congrArg _ ((ComplementaryLemmas.RealizedOperad.exists_prod_inverse _ _).choose_spec.1 σ τ t)).trans
    (toTop_map_simplexMap product _ t)

instance : One (Realization A) := ⟨point (n := 0) 1 default⟩

/-- All points of the unit simplices are the unit. -/
theorem point_one {n : ℕ} (t : stdSimplex ℝ (Fin (n + 1))) :
    point (1 : (forgetMonoid A) _⦋n⦌) t = 1 := by
  have h := simplexMap_map (X := forgetMonoid A) (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0) 1 t
  rw [show (forgetMonoid A).map _ (1 : (forgetMonoid A) _⦋0⦌) = 1 from map_one (A.map _).hom] at h
  exact h.trans (congrArg _ (Subsingleton.elim _ _))

instance : Monoid (Realization A) where
  mul_assoc p q r := by
    obtain ⟨n, ρ, σ, τ, t, rfl, rfl, rfl⟩ := exists_point_eq p q r
    rw [point_mul_point, point_mul_point, point_mul_point, point_mul_point, mul_assoc]
  one_mul p := by
    obtain ⟨n, σ, -, -, t, rfl, -, -⟩ := exists_point_eq p p p
    rw [← point_one t, point_mul_point, one_mul]
  mul_one p := by
    obtain ⟨n, σ, -, -, t, rfl, -, -⟩ := exists_point_eq p p p
    rw [← point_one t, point_mul_point, mul_one]

/-- Continuous maps from a compact Hausdorff space have a continuous product. -/
instance : HasCompactMul (Realization A) where
  continuous_mul f g := (SSet.toTop.map product).hom.continuous.comp
    ((ComplementaryLemmas.RealizedOperad.exists_prod_inverse _ _).choose_spec.2 (f.prodMk g))

/-- A map of simplicial monoids, on the realisations. -/
def map (θ : A ⟶ B) : C(Realization A, Realization B) :=
  (SSet.toTop.map (Functor.whiskerRight θ (forget MonCat))).hom

theorem map_point (θ : A ⟶ B) {n : ℕ} (σ : (forgetMonoid A) _⦋n⦌) (t) :
    map θ (point σ t) = point (θ.app (op ⦋n⦌) σ) t :=
  toTop_map_simplexMap (Functor.whiskerRight θ (forget MonCat)) σ t

theorem map_mul (θ : A ⟶ B) (p q : Realization A) : map θ (p * q) = map θ p * map θ q := by
  obtain ⟨n, σ, τ, -, t, rfl, rfl, -⟩ := exists_point_eq p q q
  rw [point_mul_point, map_point, map_point, map_point]
  exact (congrArg (point (A := B) · t) (MonoidHom.map_mul (θ.app (op ⦋n⦌)).hom σ τ)).trans
    (point_mul_point _ _ t).symm

theorem map_one (θ : A ⟶ B) : map θ 1 = 1 :=
  (map_point θ (n := 0) 1 default).trans
    (congrArg (point (n := 0) · default) (MonoidHom.map_one (θ.app (op ⦋0⦌)).hom))

end Realization

variable (A)

attribute [local instance] singularSimplexMonoid

/-- A simplex as a singular simplex. -/
theorem toSSetObjEquiv_unit {n : ℕ} (σ : (forgetMonoid A) _⦋n⦌) (t : stdSimplex ℝ (Fin (n + 1))) :
    TopCat.toSSetObjEquiv _ (op ⦋n⦌) ((sSetTopAdj.unit.app (forgetMonoid A)).app (op ⦋n⦌) σ) t =
      Realization.point σ t := by
  have h := toSSetObjEquiv_homEquiv (𝟙 (SSet.toTop.obj (forgetMonoid A))) σ t
  rwa [Adjunction.homEquiv_unit, CategoryTheory.Functor.map_id] at h

/-- The simplices of a simplicial monoid, as singular simplices of its realisation. -/
def toSingularMonoid : A ⟶ singularSimplices (Realization A) where
  app j := MonCat.ofHom
    { toFun := (sSetTopAdj.unit.app (forgetMonoid A)).app j
      map_one' := (TopCat.toSSetObjEquiv (.of (Realization A)) j).injective <|
        ContinuousMap.ext fun t => (toSSetObjEquiv_unit A _ t).trans (Realization.point_one t)
      map_mul' σ τ := (TopCat.toSSetObjEquiv (.of (Realization A)) j).injective <|
        ContinuousMap.ext fun t => (toSSetObjEquiv_unit A _ t).trans <|
          (Realization.point_mul_point σ τ t).symm.trans <|
            (congrArg₂ (α := Realization A) (β := Realization A) (· * ·) (toSSetObjEquiv_unit A σ t)
              (toSSetObjEquiv_unit A τ t)).symm }
  naturality _ _ θ :=
    MonCat.ext fun σ => congr($((sSetTopAdj.unit.app (forgetMonoid A)).naturality θ) σ)

variable {A}

/-- A map of simplicial monoids, on the singular simplices of the realisations. -/
def singularMonoidMap (θ : A ⟶ B) :
    singularSimplices (Realization A) ⟶ singularSimplices (Realization B) :=
  singularSimplicesMap ⟨⟨Realization.map θ, Realization.map_one θ⟩, Realization.map_mul θ⟩
    (Realization.map θ).continuous

theorem toSingularMonoid_naturality (θ : A ⟶ B) :
    toSingularMonoid A ≫ singularMonoidMap θ = θ ≫ toSingularMonoid B := by
  ext j σ
  exact congr($(NatTrans.congr_app
    (sSetTopAdj.unit.naturality (Functor.whiskerRight θ (forget MonCat))) j) σ).symm

end StatementNotions.SimplicialMonoid

end
