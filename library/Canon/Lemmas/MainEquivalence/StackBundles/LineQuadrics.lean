import Canon.Lemmas.MainEquivalence.StackBundles.Quadrics

/-!
# Quadrics over the affine line

Over the affine line on a prestack in groupoids a vector bundle has the quadric of its dual pairs up
to the coordinate: a vector `w`, a linear form `ζ` and a number `y` with `ζ w + x y = 1`.  Over the
zero section it consists of the dual pairs with a number.  Where the coordinate is invertible it
contracts to a point.

## Main definitions and results

* `LanglandsStatement.StackBundle.contractQuadric`: the contraction of a quadric.
* `LanglandsStatement.StackBundle.lineQuadric`: the quadric over the line.
* `LanglandsStatement.StackBundle.zero`: the vector bundle of rank zero.
* `LanglandsStatement.StackBundle.zeroQuadricMap`: the dual pairs with a number, with
  `LanglandsStatement.StackBundle.bijective_zeroQuadricMap_map`.
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack

noncomputable section

namespace DerivedGeometry.ClassicalPrestack

/-- The affine line over a prestack in groupoids has smooth elements. -/
theorem hasSmoothElements_forget {k : Type u} [CommRing k] (X : ClassicalPrestack k) :
    HasSmoothElements (X.p ⋙ forget (CommAlgCat.{u} k)) :=
  hasSmoothElements_of_zeros fun a => ⟨Unit, Empty, inferInstance, inferInstance, Empty.elim,
    fun _ x _ => x, fun _ _ _ _ => rfl, fun _ => ⟨fun _ _ h => congrFun h (), fun s =>
      ⟨fun _ t => t.elim, fun _ => ⟨s (), rfl⟩⟩⟩, fun J _ s _ =>
        ⟨s, fun _ => by simp, fun t => t.elim⟩⟩

end DerivedGeometry.ClassicalPrestack

namespace LanglandsStatement.StackBundle

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k} {r : ℕ} (V : StackBundle X r)

section Contraction

variable {ι : Type} [Fintype ι] {x : ∀ a : X.obj, ι → X.p.obj a}
  (hx : ∀ {a b : X.obj} (φ : a ⟶ b) (i : ι), (X.p.map φ).hom (x a i) = x b i)

/-- The quadric contracts to a point where the functions have a combination equal to one. -/
def contractQuadric {a : X.obj} {c : ι → X.p.obj a} (hc : ∑ i, x a i * c i = 1)
    (q : (V.quadric x hx).obj a) (t : X.p.obj a) : (V.quadric x hx).obj a :=
  ⟨(t • q.1.1, t • q.1.2.1, fun i => t ^ 2 * q.1.2.2 i + (1 - t ^ 2) * c i), by
    have h : ∑ i, x a i * (t ^ 2 * q.1.2.2 i + (1 - t ^ 2) * c i) =
        t ^ 2 * ∑ i, x a i * q.1.2.2 i + (1 - t ^ 2) * ∑ i, x a i * c i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h, hc, LinearMap.smul_apply, map_smul, smul_smul, smul_eq_mul]
    linear_combination t ^ 2 * q.2⟩

theorem quadric_map_contractQuadric {a b : X.obj} (φ : a ⟶ b) {c : ι → X.p.obj a}
    (hc : ∑ i, x a i * c i = 1) {d : ι → X.p.obj b} (hd : ∑ i, x b i * d i = 1)
    (h : ∀ i, (X.p.map φ).hom (c i) = d i) (q : (V.quadric x hx).obj a) (t : X.p.obj a) :
    (V.quadric x hx).map φ (V.contractQuadric hx hc q t) =
      V.contractQuadric hx hd ((V.quadric x hx).map φ q) ((X.p.map φ).hom t) := by
  refine Subtype.ext (Prod.ext ((V.map φ).map_smulₛₗ t _) (Prod.ext ?_ (funext fun i => ?_)))
  · exact V.linearMap_ext φ fun w => (V.dualMap_map φ _ w).trans
      ((map_mul (X.p.map φ).hom _ _).trans (congrArg _ (V.dualMap_map φ _ w).symm))
  · change (X.p.map φ).hom (t ^ 2 * q.1.2.2 i + (1 - t ^ 2) * c i) =
      (X.p.map φ).hom t ^ 2 * (X.p.map φ).hom (q.1.2.2 i) + (1 - (X.p.map φ).hom t ^ 2) * d i
    simp [h]

/-- The point to which a quadric contracts. -/
def quadricPoint {a : X.obj} {c : ι → X.p.obj a} (hc : ∑ i, x a i * c i = 1) :
    (V.quadric x hx).obj a :=
  ⟨(0, 0, c), by simpa using hc⟩

theorem quadric_map_quadricPoint {a b : X.obj} (φ : a ⟶ b) {c : ι → X.p.obj a}
    (hc : ∑ i, x a i * c i = 1) {d : ι → X.p.obj b} (hd : ∑ i, x b i * d i = 1)
    (h : ∀ i, (X.p.map φ).hom (c i) = d i) :
    (V.quadric x hx).map φ (V.quadricPoint hx hc) = V.quadricPoint hx hd :=
  Subtype.ext (Prod.ext (map_zero (V.map φ)) (Prod.ext
    (V.linearMap_ext φ fun w => (V.dualMap_map φ _ w).trans (map_zero (X.p.map φ).hom)) (funext h)))

theorem contractQuadric_zero {a : X.obj} {c : ι → X.p.obj a} (hc : ∑ i, x a i * c i = 1)
    (q : (V.quadric x hx).obj a) : V.contractQuadric hx hc q 0 = V.quadricPoint hx hc :=
  Subtype.ext (by simp [contractQuadric, quadricPoint])

theorem contractQuadric_one {a : X.obj} {c : ι → X.p.obj a} (hc : ∑ i, x a i * c i = 1)
    (q : (V.quadric x hx).obj a) : V.contractQuadric hx hc q 1 = q :=
  Subtype.ext (by simp [contractQuadric])

end Contraction

/-- The quadric of a vector bundle on the affine line, for the coordinate. -/
def lineQuadric : (elementsPrestack X (X.p ⋙ forget (CommAlgCat.{u} k))).obj ⥤ Type u :=
  (V.onElements _).quadric (ι := Unit) (fun a _ => a.2) fun φ _ => φ.2

theorem hasSmoothElements_lineQuadric : HasSmoothElements V.lineQuadric :=
  (V.onElements _).hasSmoothElements_quadric _ fun φ _ => φ.2

/-- The quadric of a vector bundle for a constant coordinate. -/
def constantQuadric (c : k) : X.obj ⥤ Type u :=
  V.quadric (ι := Unit) (fun a _ => algebraMap k (X.p.obj a) c) fun φ _ =>
    (X.p.map φ).hom.commutes c

/-- The dual pairs with a number form the quadric for the coordinate zero. -/
def zeroQuadricMap : (elementsPrestack (elementsPrestack X V.dualPairs)
      ((elementsPrestack X V.dualPairs).p ⋙ forget (CommAlgCat.{u} k))).toBasedCategory ⥤ᵇ
    (elementsPrestack X (V.constantQuadric 0)).toBasedCategory where
  obj a := ⟨a.1.1, ⟨(a.1.2.1.1, a.1.2.1.2, fun _ => a.2),
    (congrArg₂ (· + ·) a.1.2.2 (Finset.sum_eq_zero fun _ _ =>
      (congrArg (· * _) (map_zero _)).trans (zero_mul _))).trans (add_zero _)⟩⟩
  map φ := ⟨φ.1.1, Subtype.ext (Prod.ext (congrArg (fun p => p.1.1) φ.1.2)
    (Prod.ext (congrArg (fun p => p.1.2) φ.1.2) (funext fun _ => φ.2)))⟩
  map_id _ := rfl
  map_comp _ _ := rfl
  w := rfl

theorem bijective_zeroQuadricMap_map (a b) :
    Function.Bijective (V.zeroQuadricMap.map : (a ⟶ b) → _) := by
  refine ⟨fun φ ψ h => CategoryOfElements.ext _ _ _ (CategoryOfElements.ext _ _ _ ?_), fun φ => ?_⟩
  · exact congrArg (fun t => t.val) h
  · have h : ((V.constantQuadric 0).map φ.1 _).1 = (V.zeroQuadricMap.obj b).2.1 :=
      congrArg Subtype.val φ.2
    exact ⟨⟨⟨φ.1, Subtype.ext (Prod.ext (congrArg (fun p => p.1) h) (congrArg (fun p => p.2.1) h))⟩,
      congrArg (fun p => p.2.2 ()) h⟩, rfl⟩

theorem exists_zeroQuadricMap_obj_eq (b) : ∃ a, V.zeroQuadricMap.obj a = b :=
  ⟨⟨⟨b.1, ⟨(b.2.1.1, b.2.1.2.1), by simpa using b.2.2⟩⟩, b.2.1.2.2 ()⟩, rfl⟩

variable (X) in
/-- The vector bundle of rank zero. -/
def zero : StackBundle X 0 where
  module a := ModuleCat.of (X.p.obj a) PUnit.{u + 1}
  finite _ := inferInstanceAs (Module.Finite _ PUnit.{u + 1})
  projective _ := inferInstanceAs (Module.Projective _ PUnit.{u + 1})
  rankAtStalk_eq _ _ := by simp
  map _ := 0
  span_range_map _ := Subsingleton.elim _ _
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

end LanglandsStatement.StackBundle

end
