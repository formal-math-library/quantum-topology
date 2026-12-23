/-
Tests for the curves of given coefficients on the boundary tori of a 3-manifold with boundary.
-/
import Canon.Manifold3.BoundarySlope
import Canon.Manifold3.BoundaryTori.Sanity
import Canon.Manifold3.DehnFilling.Sanity
import Canon.Manifold3.SlopeCurve
import Canon.Lemmas.Manifold3.SlopeCurve
import Canon.Lemmas.Torus.CircleCurve

/-!
# Tests for the curves on boundary tori

* Values: the curve `m` is the meridian, the curve `l` is the longitude, the curve `0` is a
  point; along `t ↦ e^{it}` the curve `p m + q l` is `t ↦ (e^{ipt}, e^{iqt})`, the image of the
  segment from `0` to `2π (p, q)` of the plane; different pairs give different curves.
* Properties: the curve is continuous and lies on its torus, in the boundary; it is a simple
  closed curve exactly for coprime `p`, `q`, and then an embedded circle; the pairs `(p, q)` and
  `(-p, -q)` give the same curve with opposite directions, and `(n p, n q)` runs `n` times
  around the curve `p m + q l`, with the same image for `n ≠ 0`.
* Intersection numbers: for coprime pairs the curves `p m + q l` and `r m + s l` meet in
  `|p s - q r|` points; so `p m + q l` meets the meridian in `|q|` and the longitude in `|p|`
  points. Curves on different tori are disjoint.
* The class: on the parameter torus the curve `p m + q l`, for coprime `p`, `q`, is a curve of
  slope `α` in the sense of `Manifold3.IsCurveOfSlope` exactly for the classes `α` with winding
  numbers `(p, q)` or `(-p, -q)`, such as the class of the loop that winds `p` times around the
  meridian and `q` times around the longitude.
* Dehn filling: a filling of a second countable Hausdorff manifold along the `i`-th torus with
  the curve `p m + q l` exists exactly for coprime `p`, `q`; the pairs `(p, q)` and `(-p, -q)`
  have the same fillings; the choice of the curve is harmless: an embedded circle with the same
  image, or a curve isotopic to it on the torus, has the same fillings.
* Change of basis: exchanging the meridian and the longitude exchanges `p` and `q`.
* Example: on the boundary torus of the solid torus `D² × S¹` the curve `p m + q l` winds `p`
  times around the disc and `q` times along the circle factor; filling along `m` gives
  `S² × S¹`, filling along `l` gives the 3-sphere.
* Non-examples: the curves `2 m` and `0` are not simple closed curves.
-/

namespace Manifold3

open scoped Manifold

universe v w

variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] {k : ℕ}

/-- The curve `m` is the meridian: the first coordinate circle of the torus. -/
theorem BoundaryTori.curve_one_zero (T : BoundaryTori M k) (i : Fin k) (u : Circle) :
    T.curve i 1 0 u = T.torus i (u, 1) := by
  simp [BoundaryTori.curve]

/-- The curve `l` is the longitude: the second coordinate circle of the torus. -/
theorem BoundaryTori.curve_zero_one (T : BoundaryTori M k) (i : Fin k) (u : Circle) :
    T.curve i 0 1 u = T.torus i (1, u) := by
  simp [BoundaryTori.curve]

/-- In the angle coordinates of the torus the curve `p m + q l` is the image of the segment from
`0` to `2π (p, q)`: at the point `e^{it}` of the circle it has the coordinates
`(e^{ipt}, e^{iqt})`. -/
theorem BoundaryTori.curve_exp (T : BoundaryTori M k) (i : Fin k) (p q : ℤ) (t : ℝ) :
    T.curve i p q (Circle.exp t) = T.torus i (Circle.exp (p * t), Circle.exp (q * t)) := by
  simp [BoundaryTori.curve]

/-- The curve `p m + q l` is continuous. -/
theorem BoundaryTori.continuous_curve (T : BoundaryTori M k) (i : Fin k) (p q : ℤ) :
    Continuous (T.curve i p q) :=
  (T.isEmbedding i).continuous.comp (Torus.continuous_slopeMap p q)

/-- The curve `p m + q l` on the `i`-th boundary torus lies on that torus. -/
theorem BoundaryTori.range_curve_subset (T : BoundaryTori M k) (i : Fin k) (p q : ℤ) :
    Set.range (T.curve i p q) ⊆ Set.range (T.torus i) := by
  rintro x ⟨u, rfl⟩
  exact Set.mem_range_self _

/-- The curve `p m + q l` lies in the boundary of the manifold. -/
theorem BoundaryTori.curve_mem_boundary (T : BoundaryTori M k) (i : Fin k) (p q : ℤ)
    (u : Circle) : T.curve i p q u ∈ (𝓡∂ 3).boundary M :=
  T.range_subset_boundary i (T.range_curve_subset i p q (Set.mem_range_self u))

/-- The curve `p m + q l` is a simple closed curve exactly when `p` and `q` are coprime. -/
theorem BoundaryTori.injective_curve_iff (T : BoundaryTori M k) (i : Fin k) (p q : ℤ) :
    Function.Injective (T.curve i p q) ↔ IsCoprime p q := by
  rw [← Torus.slopeMap_injective_iff]
  exact (T.isEmbedding i).injective.of_comp_iff _

/-- For coprime `p`, `q` the curve `p m + q l` is an embedded circle. -/
theorem BoundaryTori.isEmbedding_curve (T : BoundaryTori M k) (i : Fin k) {p q : ℤ}
    (h : IsCoprime p q) : Topology.IsEmbedding (T.curve i p q) :=
  (T.isEmbedding i).comp (Torus.isEmbedding_slopeMap h)

/-- The curve `2 m` is not a simple closed curve: it runs twice around the meridian. -/
theorem BoundaryTori.not_injective_curve_two_zero (T : BoundaryTori M k) (i : Fin k) :
    ¬ Function.Injective (T.curve i 2 0) := by
  rw [T.injective_curve_iff]
  rintro ⟨a, b, h⟩
  omega

/-- The curve `0` is a point: the constant curve at the base point of the torus. -/
theorem BoundaryTori.range_curve_zero_zero (T : BoundaryTori M k) (i : Fin k) :
    Set.range (T.curve i 0 0) = {T.torus i (1, 1)} := by
  ext x
  simp [BoundaryTori.curve, eq_comm]

/-- Different pairs give different curves: the curve of the pair `(p, q)` determines `p` and
`q`. -/
theorem BoundaryTori.curve_eq_curve_iff (T : BoundaryTori M k) (i : Fin k) (p q r s : ℤ) :
    T.curve i p q = T.curve i r s ↔ p = r ∧ q = s := by
  constructor
  · intro h
    have key : ∀ a b : ℤ, (∀ u : Circle, u ^ a = u ^ b) → a = b := by
      intro a b hab
      by_contra hne
      obtain ⟨z, hz⟩ := Torus.zpow_surjective (sub_ne_zero.2 hne) (-1)
      have h1 : z ^ (a - b) = 1 := by rw [zpow_sub, hab z, mul_inv_cancel]
      have h2 : (-1 : Circle) = 1 := hz.symm.trans h1
      have h3 : ((-1 : Circle) : ℂ) = ((1 : Circle) : ℂ) := congrArg _ h2
      simp at h3
      norm_num at h3
    have hu : ∀ u : Circle, (u ^ p, u ^ q) = (u ^ r, u ^ s) := fun u =>
      (T.isEmbedding i).injective (congrFun h u)
    exact ⟨key p r fun u => congrArg Prod.fst (hu u), key q s fun u => congrArg Prod.snd (hu u)⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The pair `(-p, -q)` gives the curve `p m + q l` run in the opposite direction. -/
theorem BoundaryTori.curve_neg (T : BoundaryTori M k) (i : Fin k) (p q : ℤ) (u : Circle) :
    T.curve i (-p) (-q) u = T.curve i p q u⁻¹ := by
  simp [BoundaryTori.curve]

/-- The curve of the pair `(n p, n q)` runs `n` times around the curve `p m + q l`. -/
theorem BoundaryTori.curve_mul (T : BoundaryTori M k) (i : Fin k) (n p q : ℤ) (u : Circle) :
    T.curve i (n * p) (n * q) u = T.curve i p q (u ^ n) := by
  simp [BoundaryTori.curve, zpow_mul]

/-- The pairs `(p, q)` and `(-p, -q)` give the same curve on the torus. -/
theorem BoundaryTori.range_curve_neg (T : BoundaryTori M k) (i : Fin k) (p q : ℤ) :
    Set.range (T.curve i (-p) (-q)) = Set.range (T.curve i p q) := by
  have h := congrArg (fun s => T.torus i '' s) (Torus.range_slopeMap_neg p q)
  simp only [← Set.range_comp] at h
  exact h

/-- The curve of the pair `(g p, g q)`, for `g ≠ 0`, runs `g` times around the curve
`p m + q l` and has the same image. -/
theorem BoundaryTori.range_curve_mul (T : BoundaryTori M k) (i : Fin k) {g : ℤ} (hg : g ≠ 0)
    (p q : ℤ) : Set.range (T.curve i (g * p) (g * q)) = Set.range (T.curve i p q) := by
  have h := congrArg (fun s => T.torus i '' s) (Torus.range_slopeMap_mul hg p q)
  simp only [← Set.range_comp] at h
  exact h

/-- For coprime pairs, the curves `p m + q l` and `r m + s l` with `p s - q r ≠ 0` meet in
`|p s - q r|` points. -/
theorem BoundaryTori.ncard_range_curve_inter (T : BoundaryTori M k) (i : Fin k) {p q r s : ℤ}
    (hpq : IsCoprime p q) (hrs : IsCoprime r s) (hd : p * s - q * r ≠ 0) :
    (Set.range (T.curve i p q) ∩ Set.range (T.curve i r s)).ncard = (p * s - q * r).natAbs := by
  have hinj := (T.isEmbedding i).injective
  have h1 : Set.range (T.curve i p q) = T.torus i '' Set.range fun z : Circle => (z ^ p, z ^ q) :=
    Set.range_comp (T.torus i) _
  have h2 : Set.range (T.curve i r s) = T.torus i '' Set.range fun z : Circle => (z ^ r, z ^ s) :=
    Set.range_comp (T.torus i) _
  rw [h1, h2, ← Set.image_inter hinj, Set.ncard_image_of_injective _ hinj]
  exact Torus.ncard_range_slopeMap_inter hpq hrs hd

/-- For coprime `p`, `q` with `q ≠ 0`, the curve `p m + q l` meets the meridian in `|q|`
points. -/
theorem BoundaryTori.ncard_range_curve_inter_meridian (T : BoundaryTori M k) (i : Fin k)
    {p q : ℤ} (hpq : IsCoprime p q) (hq : q ≠ 0) :
    (Set.range (T.curve i p q) ∩ Set.range (T.curve i 1 0)).ncard = q.natAbs := by
  rw [T.ncard_range_curve_inter i hpq isCoprime_one_left (by simpa using hq)]
  simp

/-- For coprime `p`, `q` with `p ≠ 0`, the curve `p m + q l` meets the longitude in `|p|`
points. -/
theorem BoundaryTori.ncard_range_curve_inter_longitude (T : BoundaryTori M k) (i : Fin k)
    {p q : ℤ} (hpq : IsCoprime p q) (hp : p ≠ 0) :
    (Set.range (T.curve i p q) ∩ Set.range (T.curve i 0 1)).ncard = p.natAbs := by
  rw [T.ncard_range_curve_inter i hpq isCoprime_one_right (by simpa using hp)]
  simp

/-- The class of the curve in the fundamental group. For coprime `p`, `q` the curve
`p m + q l`, read on the parameter torus `S¹ × S¹` of the `i`-th boundary torus, is a curve of
slope `α` in the sense of `Manifold3.IsCurveOfSlope` exactly when the winding numbers of `α`
around the meridian and the longitude are `(p, q)` or `(-p, -q)`. -/
theorem BoundaryTori.isCurveOfSlope_preimage_range_curve_iff (T : BoundaryTori M k) (i : Fin k)
    {p q : ℤ} (hpq : IsCoprime p q) {z w : Circle}
    (α : FundamentalGroup (Circle × Circle) (z, w)) :
    IsCurveOfSlope α (T.torus i ⁻¹' Set.range (T.curve i p q)) ↔
      FundamentalGroup.torusEquiv z w α = (Multiplicative.ofAdd p, Multiplicative.ofAdd q) ∨
        FundamentalGroup.torusEquiv z w α =
          (Multiplicative.ofAdd (-p), Multiplicative.ofAdd (-q)) := by
  have hpre : T.torus i ⁻¹' Set.range (T.curve i p q) =
      Set.range fun u : Circle => (u ^ p, u ^ q) := by
    ext x
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨u, (T.isEmbedding i).injective hu⟩
    · rintro ⟨u, rfl⟩
      exact ⟨u, rfl⟩
  rw [hpre]
  refine ⟨fun h => (Torus.exists_embedding_range_slopeMap_iff hpq α).1 h.2, fun h =>
    ⟨?_, (Torus.exists_embedding_range_slopeMap_iff hpq α).2 h⟩⟩
  rintro rfl
  rw [map_one] at h
  have hp : p = 0 := by
    rcases h with h | h
    · simpa using (congrArg (fun x => Multiplicative.toAdd x.1) h).symm
    · simpa using (congrArg (fun x => Multiplicative.toAdd x.1) h).symm
  have hq : q = 0 := by
    rcases h with h | h
    · simpa using (congrArg (fun x => Multiplicative.toAdd x.2) h).symm
    · simpa using (congrArg (fun x => Multiplicative.toAdd x.2) h).symm
  rw [hp, hq] at hpq
  exact not_isCoprime_zero_zero hpq

/-- For coprime `p`, `q` the curve `p m + q l`, read on the parameter torus, is a curve of slope
the class of the loop that winds `p` times around the meridian and `q` times around the
longitude. -/
theorem BoundaryTori.isCurveOfSlope_torusLoop (T : BoundaryTori M k) (i : Fin k) {p q : ℤ}
    (hpq : IsCoprime p q) (a b : ℝ) :
    IsCurveOfSlope
      (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (FundamentalGroup.torusLoop a b p q)))
      (T.torus i ⁻¹' Set.range (T.curve i p q)) := by
  rw [T.isCurveOfSlope_preimage_range_curve_iff i hpq, FundamentalGroup.torusEquiv_torusLoop]
  exact Or.inl rfl

/-- Curves on different boundary tori are disjoint. -/
theorem BoundaryTori.disjoint_range_curve (T : BoundaryTori M k) {i j : Fin k} (hij : i ≠ j)
    (p q r s : ℤ) : Disjoint (Set.range (T.curve i p q)) (Set.range (T.curve j r s)) :=
  (T.disjoint hij).mono (T.range_curve_subset i p q) (T.range_curve_subset j r s)

/-- A Dehn filling of a second countable Hausdorff manifold `M` along its `i`-th boundary torus
with the curve `p m + q l` exists exactly when `p` and `q` are coprime. -/
theorem BoundaryTori.exists_isDehnFilling_curve_iff [T2Space M] [SecondCountableTopology M]
    (T : BoundaryTori M k) (i : Fin k) (p q : ℤ) :
    (∃ (X : Type v) (_ : TopologicalSpace X),
        IsDehnFilling M (fun _ : Unit => Set.range (T.torus i)) (fun _ => T.curve i p q) X) ↔
      IsCoprime p q :=
  exists_isDehnFilling_zpow_iff TopManifold.IsTopologicalManifold.of_chartedSpace
    ((T.isEmbedding i).continuous.isClosedEmbedding (T.isEmbedding i).injective)
    (TopManifold.boundary_eq_modelBoundary (n := 3) (X := M) ▸ T.range_subset_boundary i) p q

/-- The pairs `(p, q)` and `(-p, -q)` give the same Dehn fillings. -/
theorem BoundaryTori.isDehnFilling_curve_neg_iff (T : BoundaryTori M k) (i : Fin k) (p q : ℤ)
    (X : Type*) [TopologicalSpace X] :
    IsDehnFilling M (fun _ : Unit => Set.range (T.torus i)) (fun _ => T.curve i (-p) (-q)) X ↔
      IsDehnFilling M (fun _ : Unit => Set.range (T.torus i)) (fun _ => T.curve i p q) X :=
  isDehnFilling_zpow_neg_iff (T.torus i) p q

/-- The choice of the curve is harmless for Dehn filling: an embedded circle with the same image
as the curve `p m + q l`, for coprime `p`, `q`, gives the same fillings. -/
theorem BoundaryTori.isDehnFilling_iff_of_range_eq_curve (T : BoundaryTori M k) (i : Fin k)
    {p q : ℤ} (hpq : IsCoprime p q) {c : Circle → M} (hc : Topology.IsEmbedding c)
    (hr : Set.range c = Set.range (T.curve i p q)) (X : Type w) [TopologicalSpace X] :
    IsDehnFilling M (fun _ : Unit => Set.range (T.torus i)) (fun _ => c) X ↔
      IsDehnFilling M (fun _ : Unit => Set.range (T.torus i)) (fun _ => T.curve i p q) X :=
  ⟨fun h => h.of_range_curve_eq (fun _ => T.isEmbedding_curve i hpq) fun _ => hr.symm,
    fun h => h.of_range_curve_eq (fun _ => hc) fun _ => hr⟩

/-- The choice of the curve in its isotopy class is harmless for Dehn filling: a curve obtained
from the curve `p m + q l` by an isotopy of the torus gives the same fillings. -/
theorem BoundaryTori.isDehnFilling_isotopy_curve_iff (T : BoundaryTori M k) (i : Fin k)
    (p q : ℤ) {c : Circle → M}
    (H : unitInterval × Set.range (T.torus i) → Set.range (T.torus i)) (hH : Continuous H)
    (hbij : ∀ t, Function.Bijective fun x => H (t, x)) (h0 : ∀ x, H (0, x) = x)
    (hc : ∀ u, ∃ y : Set.range (T.torus i), (y : M) = T.curve i p q u ∧ (H (1, y) : M) = c u)
    (X : Type w) [TopologicalSpace X] :
    IsDehnFilling M (fun _ : Unit => Set.range (T.torus i)) (fun _ => c) X ↔
      IsDehnFilling M (fun _ : Unit => Set.range (T.torus i)) (fun _ => T.curve i p q) X :=
  isDehnFilling_isotopy_iff (fun _ => H) (fun _ => hH) (fun _ => hbij) (fun _ => h0) fun _ => hc

/-- Exchanging the meridian and the longitude of each torus exchanges the coefficients of the
curves. -/
theorem BoundaryTori.exists_swap_curve (T : BoundaryTori M k) :
    ∃ T' : BoundaryTori M k, ∀ i p q, T'.curve i p q = T.curve i q p := by
  obtain ⟨T', h⟩ := T.exists_swap
  exact ⟨T', fun i p q => funext fun u => h i (u ^ p) (u ^ q)⟩

/-- On the boundary torus `∂D² × S¹` of the solid torus `D² × S¹`, with its standard
parametrisation, the curve `p m + q l` winds `p` times around the disc factor and `q` times
along the circle factor. -/
theorem exists_boundaryTori_solidTorus_curve :
    ∃ T : BoundaryTori SolidTorus 1, ∀ (p q : ℤ) (u : Circle),
      ((SolidTorus.toComplexModel (T.curve 0 p q u)).1 : ℂ) = (u ^ p : Circle) ∧
        (SolidTorus.toComplexModel (T.curve 0 p q u)).2 = u ^ q := by
  obtain ⟨T, hT⟩ := exists_boundaryTori_solidTorus
  exact ⟨T, fun p q u => hT (u ^ p) (u ^ q)⟩

/-- Filling the solid torus `D² × S¹` along the curve `m` of its boundary torus gives
`S² × S¹`, and filling it along the curve `l` gives the 3-sphere. -/
theorem exists_boundaryTori_solidTorus_isDehnFilling_curve_iff :
    ∃ T : BoundaryTori SolidTorus 1,
      (∀ (X : Type w) [TopologicalSpace X],
        IsDehnFilling SolidTorus (fun _ : Unit => Set.range (T.torus 0))
          (fun _ => T.curve 0 1 0) X ↔
          Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle ≃ₜ X)) ∧
      ∀ (X : Type w) [TopologicalSpace X],
        IsDehnFilling SolidTorus (fun _ : Unit => Set.range (T.torus 0))
          (fun _ => T.curve 0 0 1) X ↔
          Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ X) := by
  obtain ⟨T, hT⟩ := exists_boundaryTori_solidTorus
  have hrange : (fun _ : Unit => SolidTorus.toComplexModel '' Set.range (T.torus 0)) =
      fun _ => {x : Metric.closedBall (0 : ℂ) 1 × Circle | ‖(x.1 : ℂ)‖ = 1} := by
    funext _
    ext x
    constructor
    · rintro ⟨_, ⟨⟨u, v⟩, rfl⟩, rfl⟩
      show ‖((SolidTorus.toComplexModel (T.torus 0 (u, v))).1 : ℂ)‖ = 1
      rw [(hT u v).1]
      exact Circle.norm_coe u
    · intro hx
      refine ⟨T.torus 0 (⟨(x.1 : ℂ), mem_sphere_zero_iff_norm.2 hx⟩, x.2),
        Set.mem_range_self _, ?_⟩
      exact Prod.ext (Subtype.ext (hT _ _).1) (hT _ _).2
  have hmer : (fun (_ : Unit) (u : Circle) => SolidTorus.toComplexModel (T.curve 0 1 0 u)) =
      fun _ => solidTorusMeridian := by
    funext _ u
    refine Prod.ext (Subtype.ext ?_) ?_
    · exact ((hT _ _).1).trans (by simp [solidTorusMeridian])
    · exact ((hT _ _).2).trans (by simp [solidTorusMeridian])
  have hlong : (fun (_ : Unit) (u : Circle) => SolidTorus.toComplexModel (T.curve 0 0 1 u)) =
      fun _ u => (⟨1, mem_closedBall_zero_iff.mpr norm_one.le⟩, u) := by
    funext _ u
    refine Prod.ext (Subtype.ext ?_) ?_
    · exact ((hT _ _).1).trans (by simp)
    · exact ((hT _ _).2).trans (by simp)
  refine ⟨T, fun X _ => ?_, fun X _ => ?_⟩
  · rw [← isDehnFilling_image_iff SolidTorus.toComplexModel, hrange, hmer]
    exact isDehnFilling_solidTorus_meridian_iff
  · rw [← isDehnFilling_image_iff SolidTorus.toComplexModel, hrange, hlong]
    exact isDehnFilling_solidTorus_longitude_iff

end Manifold3
