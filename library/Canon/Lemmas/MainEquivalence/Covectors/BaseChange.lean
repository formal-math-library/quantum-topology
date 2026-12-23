import Canon.Lemmas.MainEquivalence.Covectors.Functionals
import Canon.Lemmas.MainEquivalence.Covectors.SmoothLocal

/-!
# Covectors under maps of points

The points of a prestack have values in different rings, for example in a valuation ring and its
residue field. A covector at a point of a smooth chart has an image under every map of points.

## Main definition

* `DerivedGeometry.ClassicalPrestack.Covector.IsMap`: images of covectors.

## Main results

* `DerivedGeometry.ClassicalPrestack.Covector.IsMap.coordinates`: images in coordinates.
* `DerivedGeometry.ClassicalPrestack.Covector.existsUnique_isMap`: existence and uniqueness.
-/

noncomputable section

universe u

open CategoryTheory

namespace DerivedGeometry.ClassicalPrestack

section

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k} {w v x y z : X.obj}

/-- The images of tangent vectors at a point under a map to another one. -/
def tangentPush (u : x ⟶ y) {g : w ⟶ x} {g' : w ⟶ y} (h : g ≫ u = g')
    (D : tangentVectors (X.p.map g).hom) : tangentVectors (X.p.map g').hom :=
  ⟨(X.p.map u).hom.toLinearMap ∘ₗ D.1, fun a b => by
    rw [← h, Functor.map_comp]
    simp [D.2 a b]⟩

@[simp]
theorem tangentPush_apply (u : x ⟶ y) {g : w ⟶ x} {g' : w ⟶ y} (h : g ≫ u = g')
    (D : tangentVectors (X.p.map g).hom) (a : X.p.obj w) :
    (tangentPush u h D).1 a = (X.p.map u).hom (D.1 a) := rfl

namespace Covector

/-- A covector at `y` is the image of one at `x` under a map if it has the images of its values. -/
def IsMap (ξ : Covector x) (u : x ⟶ y) (ξ' : Covector y) : Prop :=
  ∀ ⦃w : X.obj⦄ (g : w ⟶ x) (D : tangentVectors (X.p.map g).hom),
    ξ'.toFun (g ≫ u) (tangentPush u rfl D) = (X.p.map u).hom (ξ.toFun g D)

variable {ξ : Covector x} {ξ' : Covector y} {u : x ⟶ y}

theorem IsMap.apply (h : ξ.IsMap u ξ') {g : w ⟶ x} {g' : w ⟶ y} (hg : g ≫ u = g')
    (D : tangentVectors (X.p.map g).hom) :
    ξ'.toFun g' (tangentPush u hg D) = (X.p.map u).hom (ξ.toFun g D) := by
  subst hg
  exact h g D

/-- The image in coordinates. -/
theorem IsMap.coordinates (h : ξ.IsMap u ξ') {n : ℕ} (c : CoordinateSystem k (X.p.obj w) (Fin n))
    (g : w ⟶ x) (l : Fin n) :
    ξ'.coordinates c (g ≫ u) l = (X.p.map u).hom (ξ.coordinates c g l) := by
  rw [Covector.coordinates, Covector.coordinates, ← h g]
  refine congrArg _ (Subtype.ext (LinearMap.ext fun a => ?_))
  change (X.p.map (g ≫ u)).hom _ = (X.p.map u).hom ((X.p.map g).hom _)
  rw [Functor.map_comp]
  rfl

/-- Images under composites. -/
theorem IsMap.comp (h : ξ.IsMap u ξ') {u' : y ⟶ z} {ξ'' : Covector z} (h' : ξ'.IsMap u' ξ'') :
    ξ.IsMap (u ≫ u') ξ'' := fun w g D => by
  have h1 (b : X.p.obj x) : (X.p.map (u ≫ u')).hom b = (X.p.map u').hom ((X.p.map u).hom b) := by
    rw [Functor.map_comp]
    rfl
  rw [h1, ← h g D, ← h'.apply (Category.assoc g u u')]
  exact congrArg _ (Subtype.ext (LinearMap.ext fun a => h1 _))

end Covector

end

variable {k : Type u} [Field k] {X : ClassicalPrestack k} {w x y : X.obj}

/-- Tangent vectors of a smooth point are combinations of the values of derivations, which have
images under maps of points. -/
theorem exists_tangentVectors [Algebra.Smooth k (X.p.obj w)] (g : w ⟶ x) (u : x ⟶ y) :
    ∃ (s : Finset (X.p.obj w)) (D : s → tangentVectors (X.p.map g).hom),
      (∀ E : tangentVectors (X.p.map g).hom, E = ∑ b : s, E.1 b • D b) ∧
        ∀ E : tangentVectors (X.p.map (g ≫ u)).hom,
          E = ∑ b : s, E.1 b • tangentPush u rfl (D b) := by
  obtain ⟨s, d, hd⟩ := exists_derivations_of_smooth.{u} k (X.p.obj w)
  refine ⟨s, fun b => ⟨(X.p.map g).hom.toLinearMap ∘ₗ (d b).toLinearMap, fun a b => by simp⟩,
    fun E => Subtype.ext (LinearMap.ext fun a => (hd _ E a).trans ?_),
    fun E => Subtype.ext (LinearMap.ext fun a => (hd _ E a).trans ?_)⟩
  · simp [LinearMap.sum_apply, mul_comm]
  · simp [LinearMap.sum_apply, mul_comm, Functor.map_comp]

variable [Algebra.Smooth k (X.p.obj w)] (hw : X.HasInfinitesimalLifting w)
  (hc : ∀ b : X.obj, ∃ (v : X.obj) (m : w ⟶ v) (n : b ⟶ v),
    ∀ ⦃y : X.obj⦄ (f : w ⟶ y) (g : b ⟶ y), ∃! t : v ⟶ y, m ≫ t = f ∧ n ≫ t = g)

include hw hc

/-- **Covectors have images under maps of points**, at the points of a smooth chart. -/
theorem Covector.existsUnique_isMap (h : HaveSmoothCoproduct w w) (ξ : Covector x) (g : w ⟶ x)
    (u : x ⟶ y) : ∃! ξ' : Covector y, ξ.IsMap u ξ' := by
  obtain ⟨s, D, hD, hD'⟩ := exists_tangentVectors g u
  let φ : tangentVectors (X.p.map (g ≫ u)).hom →ₗ[X.p.obj y] X.p.obj y :=
    { toFun := fun E => ∑ b : s, E.1 b * (X.p.map u).hom (ξ.toFun g (D b))
      map_add' := fun E F => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a E => by simp [Finset.mul_sum, mul_assoc] }
  have h1 (E : tangentVectors (X.p.map g).hom) :
      φ (tangentPush u rfl E) = (X.p.map u).hom (ξ.toFun g E) := by
    conv_rhs => rw [hD E]
    simp [φ]
  have h2 {t : X.obj} (p : t ⟶ y) (f f' : w ⟶ t) (hf : f ≫ p = g ≫ u) (hf' : f' ≫ p = g ≫ u)
      (E : tangentVectors (X.p.map p).hom) :
      φ (tangentMap f p hf E) = φ (tangentMap f' p hf' E) := by
    obtain ⟨v, m, m', hv, hm, hm'⟩ := h
    have : Algebra.Smooth k (X.p.obj v) := smooth_of_smooth_map hm
    obtain ⟨i, ⟨rfl, rfl⟩, -⟩ := hv f f'
    obtain ⟨r, ⟨hr, hr'⟩, -⟩ := hv g g
    have hip : i ≫ p = r ≫ u := (hv (g ≫ u) (g ≫ u)).unique
      ⟨by rw [← Category.assoc, hf], by rw [← Category.assoc, hf']⟩
      ⟨by rw [← Category.assoc, hr], by rw [← Category.assoc, hr']⟩
    obtain ⟨s', D', -, h3⟩ := exists_tangentVectors r u
    have h4 {j : w ⟶ v} (hj : j ≫ r = g) (hj' : (j ≫ i) ≫ p = g ≫ u) :
        φ (tangentMap (j ≫ i) p hj' E) =
          ∑ b : s', (tangentMap i p hip E).1 b * (X.p.map u).hom (ξ.toFun r (D' b)) := by
      have h5 : tangentMap (j ≫ i) p hj' E =
          tangentMap j (r ≫ u) (by rw [← Category.assoc, hj]) (tangentMap i p hip E) :=
        Subtype.ext (LinearMap.ext fun a => by simp)
      rw [h5]
      generalize tangentMap i p hip E = F
      conv_lhs => rw [h3 F]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_smul, map_smul, smul_eq_mul, ← ξ.toFun_tangentMap j r hj, ← h1]
      rfl
    rw [h4 hr, h4 hr']
  obtain ⟨ξ', hξ'⟩ := exists_covector_of_functional hw hc (φ := φ) fun _ => h2
  refine ⟨ξ', fun w' g' E => ?_, fun ξ'' hξ'' => ?_⟩
  · obtain ⟨v, m, n, t, hm, rfl, -, hs⟩ := exists_tangentMap_eq hw hc g g'
    obtain ⟨F, rfl⟩ := hs E
    rw [ξ.toFun_tangentMap, ← ξ.toFun_tangentMap m t hm, ← h1, ← hξ']
    refine (ξ'.toFun_tangentMap n (t ≫ u) (Category.assoc _ _ _).symm (tangentPush u rfl F)).trans
      (ξ'.toFun_tangentMap m (t ≫ u) (by rw [← Category.assoc, hm]) (tangentPush u rfl F)).symm
  · refine Covector.ext_of_chart hw hc (g ≫ u) (hξ'.symm ▸ LinearMap.ext fun E => ?_)
    conv_lhs => rw [hD' E]
    simp [φ, hξ'' g]

end DerivedGeometry.ClassicalPrestack
