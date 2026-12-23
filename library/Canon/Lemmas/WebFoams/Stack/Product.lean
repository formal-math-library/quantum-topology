/-
Parts of a bifold that are products with open sets of times, and changes of time.
-/
import Canon.InstantonFloer.Webs.Cobordism
import Canon.Lemmas.GaugeAnalysis.WebProductCylinder.Atlas
import Canon.Lemmas.WebFoams.Stack.OrientedMap

/-!
# Product parts and changes of time

Over the times in an open set a bifold of dimension four may be a product with a bifold of dimension
three.  There it is isomorphic to the product of the latter with the line, and a change of time is a
map of bifolds.

## Main definitions

* `WebFoams.IsProductPart`: product charts over an open set of times.

## Main results

* `WebFoams.IsProductPart.isOrientedMapOn_id`, `WebFoams.IsProductPart.isOrientedMapOn_id'`: the
  identity to and from the product with the line.
* `WebFoams.isOrientedMapOn_time`: changes of time.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb InstantonWeb.CylinderModel
open GaugeAnalysis GaugeAnalysis.WebProductCylinder

noncomputable section

namespace WebFoams

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S₄ : Set (ℝ × M)} {A : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod I) (ℝ × M) S₄} {S : Set M}
  {A₃ : BifoldAtlas 3 I M S} {T : Set ℝ}

/-- Over the times in `T` the charts `k i` of the bifold `A` are products of `T` with those of a
bifold of dimension three. -/
structure IsProductPart (A : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod I) (ℝ × M) S₄) (A₃ : BifoldAtlas 3 I M S)
    (T : Set ℝ) (k : A₃.Index → A.Index) : Prop where
  domain_eq (i : A₃.Index) : A.domain (k i) = {z | z 0 ∈ T ∧ spacePart z ∈ A₃.domain i}
  chart_eq (i : A₃.Index) {t : ℝ} {x : Coord 3} : t ∈ T → x ∈ A₃.domain i →
    A.chart (k i) (timeCons t x) = (t, A₃.chart i x)

/-- The ends of a cobordism are product parts. -/
theorem _root_.InstantonWeb.ProductEnd.isProductPart {g : BifoldMetric A} {g₃ : BifoldMetric A₃}
    (e : ProductEnd g g₃ T) : IsProductPart A A₃ T e.index :=
  ⟨e.domain_index, fun i _ _ ht hx => e.chart_index i _ ht _ hx⟩

namespace IsProductPart

variable {k : A₃.Index → A.Index} (h : IsProductPart A A₃ T k)
include h

/-- The product charts are those of the product with the line. -/
theorem chart_apply {i : A₃.Index} {z : Coord 4} (hz : z ∈ A.domain (k i)) :
    A.chart (k i) z = chartMap A₃ i z := by
  rw [h.domain_eq] at hz
  exact (congrArg (A.chart (k i)) (joinTime_spaceProj z).symm).trans (h.chart_eq i hz.1 hz.2)

/-- Changes of the product charts are changes of those of the product with the line. -/
theorem isLift {i j : A₃.Index} {U : Set (Coord 4)} {ψ : Coord 4 → Coord 4}
    (hψ : A.IsLift (k i) (k j) U ψ) :
    (atlas A₃).IsLift ((none, i) : Option Bool × A₃.Index) ((none, j) : Option Bool × A₃.Index)
      U ψ := by
  have hd : ∀ l, A.domain (k l) ⊆ (atlas A₃).domain ((none, l) : Option Bool × A₃.Index) :=
    fun l z hz => ⟨trivial, (h.domain_eq l ▸ hz).2⟩
  exact ⟨hψ.1, hψ.2.1.trans (hd i), fun r hr => hd j (hψ.2.2.1 hr), hψ.2.2.2.1, fun r hr =>
    (h.chart_apply (hψ.2.2.1 hr)).symm.trans ((hψ.2.2.2.2 r hr).trans (h.chart_apply (hψ.2.1 hr)))⟩

/-- A point of the part in a product chart. -/
theorem exists_chart {p : ℝ × M} (hp : p.1 ∈ T) :
    ∃ i, ∃ z ∈ A.domain (k i), A.chart (k i) z = p ∧
      z ∈ (atlas A₃).domain ((none, i) : Option Bool × A₃.Index) ∧ chartMap A₃ i z = p := by
  obtain ⟨i, x, hx, e⟩ := A₃.exists_chart p.2
  have hz : joinTime p.1 x ∈ A.domain (k i) := h.domain_eq i ▸ ⟨hp, hx⟩
  have e' : chartMap A₃ i (joinTime p.1 x) = p :=
    Prod.ext rfl ((congrArg (A₃.chart i) (spaceProj_joinTime _ _)).trans e)
  exact ⟨i, _, hz, (h.chart_apply hz).trans e', ⟨trivial, hx⟩, e'⟩

/-- Over the times in `T` the identity is an oriented map to the product with the line. -/
theorem isOrientedMapOn_id (hA : A.IsOriented) (hA₃ : A₃.IsOriented) :
    IsOrientedMapOn A (atlas A₃) (T ×ˢ univ) id := by
  refine isOrientedMapOn_of_exists hA (isOriented hA₃) fun p hp => ?_
  obtain ⟨i, z, hz, e, hz', e'⟩ := h.exists_chart hp.1
  refine ⟨k i, (none, i), z, hz, z, hz', e, e', A.domain (k i), id, A.isOpen_domain _, hz,
    subset_rfl, rfl, fun r hr => ⟨trivial, (h.domain_eq i ▸ hr).2⟩, contDiffOn_id,
    fun r hr => (h.chart_apply hr).symm, ?_⟩
  rw [jacobian_id, Matrix.det_one]
  exact one_pos

/-- Over the times in `T` the identity is an oriented map from the product with the line. -/
theorem isOrientedMapOn_id' (hA : A.IsOriented) (hA₃ : A₃.IsOriented) :
    IsOrientedMapOn (atlas A₃) A (T ×ˢ univ) id := by
  refine isOrientedMapOn_of_exists (isOriented hA₃) hA fun p hp => ?_
  obtain ⟨i, z, hz, e, hz', e'⟩ := h.exists_chart hp.1
  refine ⟨(none, i), k i, z, hz', z, hz, e', e, A.domain (k i), id, A.isOpen_domain _, hz,
    fun r hr => ⟨trivial, (h.domain_eq i ▸ hr).2⟩, rfl, mapsTo_id _, contDiffOn_id,
    fun r hr => h.chart_apply hr, ?_⟩
  rw [jacobian_id, Matrix.det_one]
  exact one_pos

end IsProductPart

/-- A change of time has the determinant of its derivative. -/
theorem det_jacobian_time {τ : ℝ → ℝ} {z : Coord 4} (hτ : DifferentiableAt ℝ τ (z 0)) :
    (jacobian (fun z => joinTime (τ (z 0)) (spaceProj z)) z).det = deriv τ (z 0) := by
  have h0 : HasFDerivAt (fun q : Coord 4 => q 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4) : Coord 4 →L[ℝ] ℝ) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt
  have hd : HasFDerivAt (fun z : Coord 4 => joinTime (τ (z 0)) (spaceProj z)) _ z :=
    ((contDiff_joinTime.differentiable (by simp) _).comp z
      ((hτ.comp z h0.differentiableAt).prodMk spaceProj.differentiableAt)).hasFDerivAt
  have e : jacobian (fun z => joinTime (τ (z 0)) (spaceProj z)) z =
      Matrix.diagonal (Fin.cons (deriv τ (z 0)) 1) := by
    ext ν μ
    have hν := (EuclideanSpace.proj (𝕜 := ℝ) ν).hasFDerivAt.comp z hd
    rw [jacobian, Matrix.of_apply]
    cases ν using Fin.cases with
    | zero =>
      refine (DFunLike.congr_fun (hν.unique (hτ.hasDerivAt.comp_hasFDerivAt z h0))
        (EuclideanSpace.single μ (1 : ℝ))).trans ?_
      cases μ using Fin.cases <;> simp [(Fin.succ_ne_zero _).symm]
    | succ k =>
      refine (DFunLike.congr_fun (hν.unique (EuclideanSpace.proj (𝕜 := ℝ) k.succ).hasFDerivAt)
        (EuclideanSpace.single μ (1 : ℝ))).trans ?_
      by_cases hm : μ = k.succ <;> simp [hm, eq_comm]
  rw [e, Matrix.det_diagonal, Fin.prod_univ_succ]
  simp

/-- **A change of time** is an oriented map of the product of a bifold with the line. -/
theorem isOrientedMapOn_time (hA₃ : A₃.IsOriented) (hT : IsOpen T) {τ : ℝ → ℝ}
    (hτ : ContDiffOn ℝ ∞ τ T) (hτ' : ∀ t ∈ T, 0 < deriv τ t) :
    IsOrientedMapOn (atlas A₃) (atlas A₃) (T ×ˢ univ) fun p => (τ p.1, p.2) := by
  refine isOrientedMapOn_of_exists (isOriented hA₃) (isOriented hA₃) fun p hp => ?_
  obtain ⟨i, x, hx, e⟩ := A₃.exists_chart p.2
  have h0 : ContDiff ℝ ∞ fun z : Coord 4 => z 0 :=
    contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 4 => ℝ)
  have he : ∀ t, chartMap A₃ i (joinTime t x) = (t, p.2) := fun t =>
    Prod.ext rfl ((congrArg (A₃.chart i) (spaceProj_joinTime _ _)).trans e)
  refine ⟨(none, i), (none, i), joinTime p.1 x, ⟨trivial, by simpa using hx⟩, joinTime (τ p.1) x,
    ⟨trivial, by simpa using hx⟩, he _, he _, {z | z 0 ∈ T ∧ spaceProj z ∈ A₃.domain i},
    fun z => joinTime (τ (z 0)) (spaceProj z), ?_, ⟨hp.1, by simpa using hx⟩,
    fun z hz => ⟨trivial, hz.2⟩, by simp, fun z hz => ⟨trivial, by simpa using hz.2⟩, ?_,
    fun z _ => Prod.ext rfl ?_, ?_⟩
  · exact (hT.preimage h0.continuous).inter ((A₃.isOpen_domain i).preimage spaceProj.continuous)
  · exact contDiff_joinTime.comp_contDiffOn ((hτ.comp h0.contDiffOn fun z hz => hz.1).prodMk
      spaceProj.contDiff.contDiffOn)
  · exact congrArg (A₃.chart i) (spaceProj_joinTime _ _)
  · rw [det_jacobian_time ((hτ.contDiffAt (hT.mem_nhds hp.1)).differentiableAt (by simp))]
    exact hτ' _ hp.1

end WebFoams

end
