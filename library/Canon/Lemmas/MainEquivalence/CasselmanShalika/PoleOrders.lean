import Canon.Lemmas.ClassicalLanglands.Convolution.Orbit.Translation
import Canon.Lemmas.LanglandsTheory.Kashiwara.OfEquations
import Canon.Lemmas.LanglandsStatement.Satake.CellWindow
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.FramedChains

/-!
# Closed sets of the affine Grassmannian by pole orders

Let a group act on a space with a basis of weight vectors.  The points of the affine Grassmannian
for which the matrix of a loop, or of a fixed translate of it, has no terms of degree below `m` form
a closed set, cut out by finitely many equations.  An arc times `t ^ l` times an arc belongs to it
exactly when `m ≤ l χ` for all weights `χ`.

## Main definitions

* `SatakeTheory.MainEquivalence.HasOrder`: the bound for the terms of the matrix of a loop.
* `SatakeTheory.MainEquivalence.orderLevel`: the closed set.

## Main results

* `SatakeTheory.MainEquivalence.cutOut_orderLevel`: the equations.
* `SatakeTheory.MainEquivalence.mem_orderLevel_iff`: the orders of translations.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry HopfAlgebra SatakeTheory.OneLabel
open LaurentSeries (mapCoeffAlgHom)

namespace SatakeTheory.MainEquivalence

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X] {n : ℕ}
  {T : H →ₐc[k] AddMonoidAlgebra k X} {c : Fin n → Fin n → H} (F : FDComod.WeightFrame T c)

section Order

variable {R : Type u} [CommRing R] [Algebra k R]

/-- The entries of the matrix of a loop have no terms of degree below `m`. -/
def HasOrder (m : ℤ) (g : LoopGroup k H R) : Prop :=
  ∀ a b, ∀ i < m, (F.pointMatrix g a b).coeff i = 0

/-- The matrices of arcs have no poles. -/
theorem hasOrder_toLoopGroup (a : ArcGroup k H R) : HasOrder F 0 (ArcGroup.toLoopGroup k H R a) :=
  fun i j l hl => by
    rw [F.pointMatrix_apply]
    exact (PowerSeries.coeff_coe _ l).trans (if_pos hl)

variable {F} (hc : FDComod.IsComatrix (k := k) c) {m m' : ℤ} {g g' : LoopGroup k H R}

include hc

/-- The order of a product. -/
theorem HasOrder.mul (h : HasOrder F m g) (h' : HasOrder F m' g') :
    HasOrder F (m + m') (g * g') := fun a b i hi => by
  rw [F.pointMatrix_mul hc]
  exact coeff_matrix_mul_eq_zero h h' a b hi

/-- Arcs from the left do not change the order. -/
theorem hasOrder_arc_mul_iff (a : ArcGroup k H R) :
    HasOrder F m (ArcGroup.toLoopGroup k H R a * g) ↔ HasOrder F m g := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := (hasOrder_toLoopGroup F a⁻¹).mul hc h
    rwa [map_inv, inv_mul_cancel_left, zero_add] at this
  · have := (hasOrder_toLoopGroup F a).mul hc h
    rwa [zero_add] at this

/-- Arcs from the right do not change the order. -/
theorem hasOrder_mul_arc_iff (a : ArcGroup k H R) :
    HasOrder F m (g * ArcGroup.toLoopGroup k H R a) ↔ HasOrder F m g := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := h.mul hc (hasOrder_toLoopGroup F a⁻¹)
    rwa [map_inv, mul_inv_cancel_right, add_zero] at this
  · have := h.mul hc (hasOrder_toLoopGroup F a)
    rwa [add_zero] at this

end Order

section Map

variable {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] {m : ℤ}
  {g : LoopGroup k H R}

/-- The order of the image of a loop under a map of algebras. -/
theorem hasOrder_map_iff (f : R →ₐ[k] S) : HasOrder F m (pointsMap k H (mapCoeffAlgHom f) g) ↔
    ∀ a b, ∀ i < m, f ((F.pointMatrix g a b).coeff i) = 0 := by
  refine forall_congr' fun a => forall_congr' fun b => forall₂_congr fun i _ => ?_
  rw [F.pointMatrix_apply, F.pointMatrix_apply]
  rfl

end Map

/-- The coefficients of a Laurent series below a degree are finitely many elements. -/
theorem finite_setOf_coeff_lt {R : Type*} [CommRing R] (x : LaurentSeries R) (m : ℤ) :
    {r : R | ∃ i < m, r = x.coeff i}.Finite := by
  classical
  refine (((Finset.Ico x.order m).image x.coeff).finite_toSet.insert 0).subset ?_
  rintro _ ⟨i, hi, rfl⟩
  by_cases h : i < x.order
  · exact Or.inl (HahnSeries.coeff_eq_zero_of_lt_order h)
  · exact Or.inr (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_Ico.2 ⟨not_lt.1 h, hi⟩)))

/-- The points of the affine Grassmannian for which the inverse of the loop, moved by a fixed loop,
has no terms of degree below `-m`. -/
def orderLevel (h : LoopGroup k H k) (m : ℤ) : Set (framedChains k H 1).obj :=
  {P : FramedChain k H 1 | HasOrder F (-m) (constantLoop k H P.base h * P.loop 0)⁻¹}

section Level

variable {F} (hc : FDComod.IsComatrix (k := k) c) (h : LoopGroup k H k) (m : ℤ)

include hc

/-- The equations of the closed set at a point. -/
theorem exists_equations_orderLevel (P : (framedChains k H 1).obj) :
    ∃ t : Finset ((framedChains k H 1).p.obj P), ∀ (Q : (framedChains k H 1).obj) (φ : P ⟶ Q),
      Q ∈ orderLevel F h m ↔ ∀ x ∈ t, ((framedChains k H 1).p.map φ).hom x = 0 := by
  let P : FramedChain k H 1 := P
  have ht : {r : P.base | ∃ a b, ∃ i < -m, r = (F.pointMatrix
      (constantLoop k H P.base h * P.loop 0)⁻¹ a b).coeff i}.Finite := by
    refine (Set.finite_iUnion fun a => Set.finite_iUnion fun b => finite_setOf_coeff_lt
      (F.pointMatrix (constantLoop k H P.base h * P.loop 0)⁻¹ a b) (-m)).subset ?_
    rintro r ⟨a, b, hr⟩
    exact Set.mem_iUnion.2 ⟨a, Set.mem_iUnion.2 ⟨b, hr⟩⟩
  refine ⟨ht.toFinset, fun (Q : FramedChain k H 1) (φ : FramedChain.Hom P Q) => ?_⟩
  obtain ⟨a, ha⟩ := φ.isArc 0
  have e : ArcGroup.toLoopGroup k H Q.base a⁻¹ * (constantLoop k H Q.base h * Q.loop 0)⁻¹ =
      pointsMap k H (mapCoeffAlgHom φ.base.hom) (constantLoop k H P.base h * P.loop 0)⁻¹ := by
    rw [map_inv, ← mul_inv_rev, map_inv, ha, DiscChange.loops_ofUnit_one, map_mul, mul_assoc,
      mul_inv_cancel_left]
    exact congrArg (fun x => (x * _)⁻¹) (map_constantLoop k H φ.base h).symm
  change HasOrder F (-m) (constantLoop k H Q.base h * Q.loop 0)⁻¹ ↔ _
  rw [← hasOrder_arc_mul_iff hc a⁻¹, e, hasOrder_map_iff]
  refine ⟨fun H x hx => ?_, fun H a b i hi => H _ (ht.mem_toFinset.2 ⟨a, b, i, hi, rfl⟩)⟩
  obtain ⟨a, b, i, hi, rfl⟩ := ht.mem_toFinset.1 hx
  exact H a b i hi

/-- **The closed set is cut out by equations.** -/
theorem cutOut_orderLevel :
    LanglandsTheory.Kashiwara.CutOut (framedChains k H 1) (orderLevel F h m)
      (LanglandsTheory.Kashiwara.avoiding _ (orderLevel F h m)) :=
  LanglandsTheory.Kashiwara.cutOut_avoiding (exists_equations_orderLevel hc h m)

/-- The closed set passes to the targets of maps. -/
theorem mem_orderLevel_of_hom {P Q : (framedChains k H 1).obj} (φ : P ⟶ Q)
    (hP : P ∈ orderLevel F h m) : Q ∈ orderLevel F h m := by
  obtain ⟨t, ht⟩ := exists_equations_orderLevel (F := F) hc h m P
  refine (ht Q φ).2 fun x hx => ?_
  have := (ht P (𝟙 P)).1 hP x hx
  rw [CategoryTheory.Functor.map_id] at this
  exact (congrArg _ this).trans (map_zero ((framedChains k H 1).p.map φ).hom)

end Level

section Translation

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X} {n : ℕ} {c : Fin n → Fin n → H}
  {F : FDComod.WeightFrame P.torus c}

/-- The order of the inverse of a translation. -/
theorem hasOrder_inv_loopPoint_iff (l : X →+ ℤ) (m : ℤ) :
    HasOrder F (-m) (P.loopPoint l)⁻¹ ↔ ∀ a, l (F.weight a) ≤ m := by
  have h : F.pointMatrix (P.loopPoint l)⁻¹ =
      Matrix.diagonal fun a => HahnSeries.single (-l (F.weight a)) 1 := by
    rw [← P.loopPoint_neg, F.pointMatrix_loopPoint]
    rfl
  refine ⟨fun H a => not_lt.1 fun ha => ?_, fun H a b i hi => ?_⟩
  · have := H a a (-l (F.weight a)) (neg_lt_neg ha)
    rw [h, Matrix.diagonal_apply_eq, HahnSeries.coeff_single_same] at this
    exact one_ne_zero this
  · rw [h]
    by_cases hab : a = b
    · subst hab
      rw [Matrix.diagonal_apply_eq, HahnSeries.coeff_single_of_ne]
      have := H a
      lia
    · rw [Matrix.diagonal_apply_ne _ hab, HahnSeries.coeff_zero]

/-- **The orders of translations.** -/
theorem mem_orderLevel_iff (hc : FDComod.IsComatrix (k := k) c) {h : LoopGroup k H k}
    {Q : FramedChain k H 1} [Nontrivial Q.base] {a a' : ArcGroup k H Q.base} {l : X →+ ℤ}
    (e : constantLoop k H Q.base h * Q.loop 0 = ArcGroup.toLoopGroup k H Q.base a *
      constantLoop k H Q.base (P.loopPoint l) * ArcGroup.toLoopGroup k H Q.base a') (m : ℤ) :
    Q ∈ orderLevel F h m ↔ ∀ i, l (F.weight i) ≤ m := by
  change HasOrder F (-m) _⁻¹ ↔ _
  rw [e, mul_inv_rev, mul_inv_rev, ← map_inv, ← map_inv, hasOrder_arc_mul_iff hc,
    hasOrder_mul_arc_iff hc, ← hasOrder_inv_loopPoint_iff]
  have h : (constantLoop k H Q.base (P.loopPoint l))⁻¹ =
      pointsMap k H (mapCoeffAlgHom (Algebra.ofId k Q.base)) (P.loopPoint l)⁻¹ :=
    (map_inv _ _).symm
  rw [h, hasOrder_map_iff]
  refine forall_congr' fun a => forall_congr' fun b => forall₂_congr fun i _ => ?_
  exact map_eq_zero_iff _ (algebraMap k Q.base).injective

end Translation

end SatakeTheory.MainEquivalence

end
