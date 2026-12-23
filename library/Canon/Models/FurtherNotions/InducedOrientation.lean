import Canon.Lemmas.TuraevViro.TetrahedronSigns
import Canon.Models.TangentOrientationChart
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# The induced orientation of a triangulation

Local signs of maps of `ℝⁿ` are defined for manifolds whose model space is `ℝⁿ` itself. For any
other model space, such as `ℝ² × ℝ`, an orientation can be read over a linearly changed model, and
the sign of a map is then expressed by coordinates for a basis of the tangent space at the image.
So the local signs of the tetrahedra give every ordered triangulation of an oriented 3-manifold
exactly one induced orientation.

## Main results

* `TangentOrientation.exists_orientation_trans`: the orientation over a linearly changed model.
* `TangentOrientation.exists_basis_iff_hasLocalSign`: the local sign by a basis.
* `OrderedTriangulation.existsUnique_isInducedOrientation`: the induced orientation.
* `OrderedTriangulation.IsInducedOrientation.sign_eq`: its signs, read at one point.
-/

open Set Manifold Module Ptolemy
open scoped Manifold ContDiff Topology

noncomputable section

namespace TangentOrientation

variable {E E' H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

omit [FiniteDimensional ℝ E] in
/-- The changes of coordinates of the tangent bundle over a linearly changed model space. -/
theorem tangentCoordChange_trans (L : E ≃L[ℝ] E') (x y z : M) (v : E) :
    tangentCoordChange (I.transContinuousLinearEquiv L) x y z (L v) =
      L (tangentCoordChange I x y z v) := by
  have hu := I.uniqueDiffOn _ (mem_range_self (f := I) (chartAt H x z))
  have hr : range (I.transContinuousLinearEquiv L) = L.symm ⁻¹' range I := by
    rw [I.transContinuousLinearEquiv_range, L.image_eq_preimage_symm]
  have hu' := (I.transContinuousLinearEquiv L).uniqueDiffOn _
    (mem_range_self (f := I.transContinuousLinearEquiv L) (chartAt H x z))
  rw [hr] at hu'
  have h1 := L.symm.comp_right_fderivWithin (f := L ∘ extChartAt I y ∘ (extChartAt I x).symm) hu'
  have h2 := L.comp_fderivWithin (f := extChartAt I y ∘ (extChartAt I x).symm) hu
  have h3 : L.symm (I.transContinuousLinearEquiv L (chartAt H x z)) = I (chartAt H x z) :=
    L.symm_apply_apply _
  rw [h3, h2] at h1
  rw [tangentCoordChange_def, hr]
  exact (congrArg (fun T : E' →L[ℝ] E' => T (L v)) h1).trans
    (congrArg (fun w => L (tangentCoordChange I x y z w)) (L.symm_apply_apply v))

omit [FiniteDimensional ℝ E] in
/-- Carrying an orientation along linear equivalences, with its index type renamed. -/
private theorem map_reindex_map {m m' : ℕ} (e : Fin m ≃ Fin m') (L : E ≃ₗ[ℝ] E') (A : E ≃ₗ[ℝ] E)
    (w : _root_.Orientation ℝ E (Fin m)) :
    _root_.Orientation.map (Fin m') ((L.symm.trans A).trans L)
        (_root_.Orientation.reindex ℝ E' e (_root_.Orientation.map (Fin m) L w)) =
      _root_.Orientation.reindex ℝ E' e (_root_.Orientation.map (Fin m) L
        (_root_.Orientation.map (Fin m) A w)) := by
  induction w using Module.Ray.ind with
  | h v hv =>
    simp only [_root_.Orientation.map_apply, _root_.Orientation.reindex_apply]
    congr 1
    ext x
    simp [Function.comp_def]

/-- A tangent orientation, read over a linearly changed model space. -/
theorem exists_orientation_trans {m : ℕ} (o : TangentOrientation I M m) (hm : finrank ℝ E = m)
    (L : E ≃L[ℝ] E') : ∃ o' : Manifold.Orientation (I.transContinuousLinearEquiv L) M,
      ∀ x, o'.toFun x = _root_.Orientation.reindex ℝ E'
        (finCongr (hm.symm.trans L.toLinearEquiv.finrank_eq))
          (_root_.Orientation.map (Fin m) L.toLinearEquiv (o.toFun x)) := by
  subst hm
  refine ⟨⟨fun x => _root_.Orientation.reindex ℝ E' (finCongr L.toLinearEquiv.finrank_eq)
    (_root_.Orientation.map (Fin (finrank ℝ E)) L.toLinearEquiv (o.toFun x)), fun x₀ => ?_⟩,
    fun _ => rfl⟩
  filter_upwards [o.eventually_map_tangentCoordChange x₀] with x hx
  obtain ⟨A, hA, hAo⟩ := hx
  have hB : ∀ v : E', L (A (L.symm v)) =
      tangentCoordChange (I.transContinuousLinearEquiv L) x x₀ x v := fun v => by
    have h1 := tangentCoordChange_trans (I := I) L x x₀ x (L.symm v)
    rw [L.apply_symm_apply] at h1
    exact (congrArg L (hA (L.symm v))).trans h1.symm
  refine ⟨(L.symm.toLinearEquiv.trans (A : E ≃ₗ[ℝ] E)).trans L.toLinearEquiv, hB, ?_⟩
  exact (map_reindex_map _ L.toLinearEquiv A _).trans (congrArg _ (congrArg _ hAo))

omit [FiniteDimensional ℝ E] in
/-- The positive frames of the target, by their coordinates. -/
private theorem map_euclidean {n : ℕ} (h : n = finrank ℝ (EuclideanSpace ℝ (Fin n)))
    (L : E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)) (b : Basis (Fin n) ℝ E)
    (A : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (hA : ∀ i, A (EuclideanSpace.single i 1) = L (b i)) (t : EuclideanSpace ℝ (Fin n)) :
    _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) A
        ((Manifold.Orientation.euclidean n).toFun t) =
      _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin n)) (finCongr h)
        (_root_.Orientation.map (Fin n) L b.orientation) := by
  have hb : b.map L = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.map A :=
    Basis.eq_of_apply_eq fun i => by simp [hA]
  rw [← Basis.orientation_map, hb, Basis.orientation_map]
  rfl

omit [FiniteDimensional ℝ E] in
/-- The sign of a frame, by its image in `ℝⁿ`. -/
private theorem sign_iff {n : ℕ} (h : n = finrank ℝ (EuclideanSpace ℝ (Fin n)))
    (L : E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)) (b : Basis (Fin n) ℝ E)
    (A : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (hA : ∀ i, A (EuclideanSpace.single i 1) = L (b i)) (t : EuclideanSpace ℝ (Fin n))
    (u : _root_.Orientation ℝ E (Fin n)) (s : ℤˣ) :
    ((s : ℤ) = 1 ∧ _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) A
          ((Manifold.Orientation.euclidean n).toFun t) =
            _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin n)) (finCongr h)
              (_root_.Orientation.map (Fin n) L u) ∨
        (s : ℤ) = -1 ∧ _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) A
          ((Manifold.Orientation.euclidean n).toFun t) =
            -_root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin n)) (finCongr h)
              (_root_.Orientation.map (Fin n) L u)) ↔ (b.orientation = u ↔ s = 1) := by
  have h2 : ∀ w, _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin n)) (finCongr h)
        (_root_.Orientation.map (Fin n) L b.orientation) =
      _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin n)) (finCongr h)
        (_root_.Orientation.map (Fin n) L w) ↔ b.orientation = w := fun w =>
    (_root_.Orientation.reindex ℝ _ (finCongr h)).injective.eq_iff.trans
      (_root_.Orientation.map (Fin n) L).injective.eq_iff
  have h3 : b.orientation = -u ↔ ¬ b.orientation = u :=
    ⟨fun h1 h2 => Module.Ray.ne_neg_self u (h2.symm.trans h1), fun h1 =>
      (_root_.neg_neg b.orientation).symm.trans (congrArg Neg.neg
        ((b.orientation_eq_or_eq_neg u).resolve_left fun e => h1 e.symm).symm)⟩
  rw [map_euclidean h L b A hA t, ← _root_.Orientation.reindex_neg, ← _root_.Orientation.map_neg,
    h2, h2, h3]
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp

omit [FiniteDimensional ℝ E] in
/-- The local sign of a map of `ℝⁿ` into a manifold over any model space of dimension `n`, by
coordinates for a basis of the tangent space. -/
theorem exists_basis_iff_hasLocalSign {n : ℕ} (o : TangentOrientation I M n)
    (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin n)) (h : n = finrank ℝ (EuclideanSpace ℝ (Fin n)))
    {o' : Manifold.Orientation (I.transContinuousLinearEquiv L) M}
    (ho' : ∀ x, o'.toFun x = _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin n)) (finCongr h)
      (_root_.Orientation.map (Fin n) L.toLinearEquiv (o.toFun x)))
    (f : EuclideanSpace ℝ (Fin n) → M) (t : EuclideanSpace ℝ (Fin n)) (s : ℤˣ) :
    (∃ b : Basis (Fin n) ℝ (TangentSpace I (f t)),
      IsOrientationPreservingAt
        (fun x => WithLp.toLp 2 (b.equivFun (extChartAt I (f t) (f x)))) t ∧
      (b.orientation = o.toFun (f t) ↔ s = 1)) ↔ o'.HasLocalSign f t (s : ℤ) := by
  let c := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hcoord : ∀ (b : Basis (Fin n) ℝ E)
      (A : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
      (hA : ∀ i, A (EuclideanSpace.single i 1) = L (b i)) (v : E),
      A.symm (L v) = WithLp.toLp 2 (b.equivFun v) := by
    intro b A hA v
    rw [LinearEquiv.symm_apply_eq, ← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (WithLp.toLp 2 _),
      map_sum]
    conv_lhs => rw [← b.sum_equivFun v, map_sum]
    exact Finset.sum_congr rfl fun i _ => by simp [hA]
  constructor
  · rintro ⟨b, hb, hs⟩
    let B : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] E := c.equiv b (Equiv.refl _)
    have hA : ∀ i, (B.trans L.toLinearEquiv) (EuclideanSpace.single i 1) = L (b i) := fun i => by
      rw [← EuclideanSpace.basisFun_apply, ← OrthonormalBasis.coe_toBasis]
      exact congrArg L (c.equiv_apply i b (Equiv.refl _))
    refine ⟨B.trans L.toLinearEquiv, ?_, ?_⟩
    · rw [ho']
      exact (sign_iff h L.toLinearEquiv b _ hA t _ s).2 hs
    · convert hb using 2 with x
      exact hcoord b _ hA _
  · rintro ⟨A, hs, hop⟩
    let b : Basis (Fin n) ℝ E := c.map (A.trans L.symm.toLinearEquiv)
    have hA : ∀ i, A (EuclideanSpace.single i 1) = L (b i) := fun i => by simp [b, c]
    rw [ho'] at hs
    refine ⟨b, ?_, (sign_iff h L.toLinearEquiv b A hA t _ s).1 hs⟩
    convert hop using 2 with x
    exact (hcoord b A hA _).symm

end TangentOrientation

namespace OrderedTriangulation

variable {W : Type*} [TopologicalSpace W]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) W]
  [IsManifold ((𝓡 2).prod (𝓡∂ 1)) 1 W] {T : OrderedTriangulation W}

/-- The model space as Euclidean space. -/
def modelEquiv : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ]
    EuclideanSpace ℝ (Fin 3) :=
  ContinuousLinearEquiv.ofFinrankEq (by simp)

/-- An ordered triangulation of an oriented 3-manifold has exactly one induced orientation. -/
theorem existsUnique_isInducedOrientation (T : OrderedTriangulation W)
    (oW : TangentOrientation ((𝓡 2).prod (𝓡∂ 1)) W 3) : ∃! o, T.IsInducedOrientation o oW := by
  obtain ⟨o', ho'⟩ := oW.exists_orientation_trans (by simp) modelEquiv
  have hbase : (WithLp.toLp 2 fun _ => 1 / 4 : EuclideanSpace ℝ (Fin 3)) ∈ openTetrahedron := by
    rw [mem_openTetrahedron_iff]
    norm_num [Fin.sum_univ_three]
  have key : ∀ σ : T.Simplex 3, ∃ s : ℤˣ, ∀ t ∈ openTetrahedron,
      o'.HasLocalSign σ.toSpace t (s : ℤ) := fun σ => by
    have hc := σ.continuousOn_toSpace.mono openTetrahedron_subset_closedTetrahedron
    have hi := σ.injOn_toSpace.mono openTetrahedron_subset_closedTetrahedron
    obtain ⟨s, hs⟩ := Manifold.Orientation.exists_hasLocalSign (by norm_num) o'
      isOpen_openTetrahedron hc hi hbase
    obtain ⟨u, rfl⟩ := Int.isUnit_iff.2 hs.eq_one_or_neg_one
    exact ⟨u, fun t ht => hasLocalSign_of_mem_openTetrahedron hc hi hbase ht hs⟩
  choose s hs using key
  refine ⟨⟨s, fun σ τ i j hne h => sign_coherent_of_hasLocalSign hne h hbase hbase (hs σ _ hbase)
    (hs τ _ hbase)⟩, fun σ t ht0 ht1 => ?_, fun o ho => ?_⟩
  · exact (oW.exists_basis_iff_hasLocalSign modelEquiv _ ho' σ.toSpace t (s σ)).2
      (hs σ t (mem_openTetrahedron_iff.2 ⟨ht0, ht1⟩))
  · obtain ⟨u, hu⟩ := o
    obtain rfl : u = s := funext fun σ => Units.ext
      (((oW.exists_basis_iff_hasLocalSign modelEquiv _ ho' σ.toSpace _ (u σ)).1
        (ho σ _ (mem_openTetrahedron_iff.1 hbase).1 (mem_openTetrahedron_iff.1 hbase).2)).unique
        isOpen_openTetrahedron
        (σ.continuousOn_toSpace.mono openTetrahedron_subset_closedTetrahedron)
        (σ.injOn_toSpace.mono openTetrahedron_subset_closedTetrahedron) hbase (hs σ _ hbase))
    rfl

variable {o : T.Orientation} {oW : TangentOrientation ((𝓡 2).prod (𝓡∂ 1)) W 3} {σ : T.Simplex 3}
  {t : EuclideanSpace ℝ (Fin 3)}

/-- The sign of a tetrahedron in the induced orientation can be read at any one point inside. -/
theorem IsInducedOrientation.sign_eq (h : T.IsInducedOrientation o oW) (ht : t ∈ openTetrahedron)
    {b : Module.Basis (Fin 3) ℝ (TangentSpace ((𝓡 2).prod (𝓡∂ 1)) (σ.toSpace t))}
    (hb : IsOrientationPreservingAt (fun x => WithLp.toLp 2
      (b.equivFun (extChartAt ((𝓡 2).prod (𝓡∂ 1)) (σ.toSpace t) (σ.toSpace x)))) t) {s : ℤˣ}
    (hs : b.orientation = oW.toFun (σ.toSpace t) ↔ s = 1) : o.sign σ = s := by
  obtain ⟨o', ho'⟩ := oW.exists_orientation_trans (by simp) modelEquiv
  have ht' := mem_openTetrahedron_iff.1 ht
  exact Units.ext (((oW.exists_basis_iff_hasLocalSign modelEquiv _ ho' σ.toSpace t (o.sign σ)).1
    (h σ t ht'.1 ht'.2)).unique isOpen_openTetrahedron
      (σ.continuousOn_toSpace.mono openTetrahedron_subset_closedTetrahedron)
      (σ.injOn_toSpace.mono openTetrahedron_subset_closedTetrahedron) ht
      ((oW.exists_basis_iff_hasLocalSign modelEquiv _ ho' σ.toSpace t s).1 ⟨b, hb, hs⟩))

end OrderedTriangulation

end
