import Canon.Manifold.Framing
import Canon.Manifold.FrameBundle
import Canon.Lemmas.Manifold.TangentSection
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Lemmas.Manifold.FlatTorus
import Canon.Lemmas.Manifold.QuaternionFrame
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Tests for framings of oriented manifolds

* Example: the identity trivialisation of `ℝⁿ`, that is, the `n` constant coordinate vector
  fields, is a framing for the standard orientation.
* Example on a compact manifold with several charts: the coordinate vector fields of the flat
  torus `ℝᵈ / ℤᵈ` form a framing for its standard orientation.
* Non-examples on `ℝ³`: minus the identity, which reverses the orientation, and a positively
  oriented trivialisation which is not continuous.
* Example on a closed manifold: the 3-sphere of unit quaternions is framed by the three vector
  fields `x ↦ x i`, `x j`, `x k`, for its standard orientation.
* A framing, in the terms of Mathlib: the vector fields `p ↦ F p eᵢ` form a continuous frame of
  the tangent bundle (`IsLocalFrameOn` on the whole manifold) whose basis at every point has the
  orientation of the manifold; and conversely.
* A framing gives at every point a frame in the oriented frame bundle
  (`Manifold.IsOrientedFrame`).
* A framing for `o` is not a framing for `-o`; a fixed change of basis of `ℝⁿ` keeps it a
  framing for `o` when its determinant is positive, and makes it a framing for `-o` when its
  determinant is negative.
* Relative to a framing, the framings for the same orientation are the continuous maps to the
  linear automorphisms of `ℝⁿ` of positive determinant: two framings differ at every point by
  such an automorphism, and changing a framing by a continuous family of them gives a framing.
* Orthonormal framings. Relative to a framing `F`, a framing for the same orientation whose
  vectors are orthonormal for the metric in which `F` is orthonormal is a map to the rotation
  group `SO(n)`. On a 3-manifold its third vector field is the cross product of the first two,
  so that such a framing is determined by its first two vector fields.
-/

namespace Manifold

open scoped Manifold
open Module

/-- Example. Let `o` be the orientation of `ℝⁿ` whose value at every point is the orientation
of the standard basis in its usual order. The identity trivialisation, whose vector fields are
the constant coordinate fields, is a framing of `ℝⁿ` for `o`. -/
theorem isFraming_euclidean_refl (n : ℕ) (o : Orientation (𝓡 n) (EuclideanSpace ℝ (Fin n)))
    (ho : ∀ p, o.toFun p = _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin n))
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm)
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.orientation) :
    IsFraming o
      (fun _ : EuclideanSpace ℝ (Fin n) => LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))) := by
  refine ⟨?_, fun p => ?_⟩
  · rw [← continuousOn_univ]
    exact (continuousOn_tangent_modelSpace_iff (I := 𝓡 n)).2
      ⟨continuous_fst.continuousOn, continuous_snd.continuousOn⟩
  · exact (DFunLike.congr_fun (_root_.Orientation.map_refl (R := ℝ)
      (M := EuclideanSpace ℝ (Fin n)) (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))))) _).trans
        (ho p).symm

/-- Example. The orientation of the previous test exists: it is the standard orientation
`Manifold.Orientation.euclidean n` of `ℝⁿ`, for which the identity trivialisation is therefore
a framing. -/
theorem isFraming_euclidean_refl_standard (n : ℕ) :
    IsFraming (Orientation.euclidean n)
      (fun _ : EuclideanSpace ℝ (Fin n) => LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))) :=
  isFraming_euclidean_refl n _ fun _ => rfl

/-- Non-example. Minus the identity is not a framing of `ℝ³` for the orientation given at every
point by the standard basis: it is continuous, and it reverses the orientation. -/
theorem not_isFraming_euclidean_neg (o : Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (ho : ∀ p, o.toFun p = _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3))
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation) :
    ¬ IsFraming o (fun _ : EuclideanSpace ℝ (Fin 3) => LinearEquiv.neg ℝ) := by
  rintro ⟨-, h⟩
  have h0 := h 0
  have hdet : LinearMap.det ((LinearEquiv.neg ℝ : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] _) :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) < 0 := by
    have : ((LinearEquiv.neg ℝ : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] _) :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = (-1 : ℝ) • LinearMap.id := by
      ext v; simp
    rw [this, LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin]
    norm_num
  have hneg := (_root_.Orientation.map_eq_neg_iff_det_neg
    ((Orientation.euclidean 3).toFun 0) (LinearEquiv.neg ℝ) (Fintype.card_fin _)).2 hdet
  exact Module.Ray.ne_neg_self _ (((ho 0).symm.trans h0.symm).trans hneg)

/-- Non-example. The trivialisation of `ℝ³` which is the identity on the half-space `x₀ ≤ 0` and
twice the identity elsewhere is not a framing for any orientation of `ℝ³`: it is not continuous.
At every point it has the orientation of the standard basis. -/
theorem not_isFraming_euclidean_ite (o : Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    ¬ IsFraming o
      (fun p : EuclideanSpace ℝ (Fin 3) =>
        if p 0 ≤ 0 then LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3))
        else LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin 3)) 2 two_ne_zero) := by
  rintro ⟨hc, -⟩
  rw [← continuousOn_univ] at hc
  have hc2 := continuousOn_univ.1 ((continuousOn_tangent_modelSpace_iff (I := 𝓡 3)).1 hc).2
  have hg : Continuous fun t : ℝ =>
      ((if (t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 ≤ 0
        then LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3))
        else LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin 3)) 2 two_ne_zero)
          (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) 0 := by
    have h1 : Continuous fun t : ℝ =>
        ((t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ),
          EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) :
          EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) := by fun_prop
    exact (EuclideanSpace.proj (0 : Fin 3)).continuous.comp (hc2.comp h1)
  have hval : ∀ t : ℝ,
      ((if (t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 ≤ 0
        then LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3))
        else LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin 3)) 2 two_ne_zero)
          (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) 0 = if t ≤ 0 then 1 else 2 := by
    intro t
    by_cases ht : t ≤ 0 <;> simp [ht]
  simp only [hval] at hg
  obtain ⟨t, ht⟩ := intermediate_value_univ (0 : ℝ) 1 hg
    (show (3 / 2 : ℝ) ∈ Set.Icc _ _ by simp; norm_num)
  by_cases h : t ≤ 0 <;> simp [h] at ht <;> norm_num at ht

/-- Example (a compact manifold with several charts). On the flat torus `ℝᵈ / ℤᵈ` with its
standard orientation the `d` coordinate vector fields form a framing: the changes of
coordinates between the preferred charts are translations, so in these charts the framing is
the identity trivialisation. -/
theorem isFraming_flatTorus (d : ℕ) :
    IsFraming (FlatTorus.orientation d)
      (fun _ : FlatTorus d => LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin d))) := by
  refine ⟨continuous_iff_continuousAt.2 fun q₀ => ?_, fun p => ?_⟩
  · rw [FiberBundle.continuousAt_totalSpace]
    refine ⟨continuous_fst.continuousAt, continuous_snd.continuousAt.congr ?_⟩
    filter_upwards [(continuous_fst.continuousAt (x := q₀)).preimage_mem_nhds
      (extChartAt_source_mem_nhds (I := 𝓡 d) q₀.1)] with q hq
    have h := FlatTorus.tangentCoordChange_eq_id (x := q.1) (y := q₀.1) (z := q.1)
      (mem_extChartAt_source q.1) hq
    exact (congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) =>
      L q.2) h).symm
  · exact DFunLike.congr_fun (_root_.Orientation.map_refl (R := ℝ)
      (M := EuclideanSpace ℝ (Fin d)) (Fin (finrank ℝ (EuclideanSpace ℝ (Fin d))))) _

section General

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o : Orientation I M} {F : (p : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I p}

/-- Property. Every vector field `p ↦ F p v` of a framing is a continuous section of the
tangent bundle. -/
theorem IsFraming.continuous_vectorField (h : IsFraming o F) (v : EuclideanSpace ℝ (Fin n)) :
    Continuous fun p : M => (⟨p, F p v⟩ : TangentBundle I M) :=
  h.1.comp (Continuous.prodMk_left v)

omit [IsManifold I 1 M] in
/-- The orientation to which a linear isomorphism `A` from `ℝⁿ` to a tangent space carries the
standard orientation of `ℝⁿ` is the orientation of the basis formed by the images of the
standard basis vectors, in their order. -/
theorem orientation_map_euclidean_eq (p : M)
    (A : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I p) :
    _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) A
        ((Orientation.euclidean n).toFun 0) =
      (((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.map A).reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm)).orientation := by
  have h1 : ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.map A).reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm) =
      ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm)).map A := by
    apply Basis.eq_of_apply_eq
    intro i
    simp
  rw [h1, Basis.orientation_map, Basis.orientation_reindex]
  rfl

/-- If the `n` vector fields `p ↦ F p eᵢ` are continuous sections of the tangent bundle, then
the trivialisation `(p, v) ↦ (p, F p v)` is continuous. -/
theorem continuous_trivialisation_of_vectorFields
    (h : ∀ i : Fin n, Continuous fun p : M =>
      (⟨p, F p (EuclideanSpace.single i (1 : ℝ))⟩ : TangentBundle I M)) :
    Continuous fun q : M × EuclideanSpace ℝ (Fin n) =>
      (⟨q.1, F q.1 q.2⟩ : TangentBundle I M) := by
  have key : ∀ S : Finset (Fin n), Continuous fun q : M × EuclideanSpace ℝ (Fin n) =>
      (⟨q.1, ∑ i ∈ S, q.2 i • F q.1 (EuclideanSpace.single i (1 : ℝ))⟩ : TangentBundle I M) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact (Bundle.contMDiff_zeroSection ℝ (TangentSpace I) (IB := I) (n := 0)).continuous.comp
        continuous_fst
    | insert a S ha ih =>
      have h1 := continuous_tangent_smul_add_smul (I := I) (p := Prod.fst)
        (σ := fun q : M × EuclideanSpace ℝ (Fin n) => F q.1 (EuclideanSpace.single a (1 : ℝ)))
        (τ := fun q : M × EuclideanSpace ℝ (Fin n) =>
          ∑ i ∈ S, q.2 i • F q.1 (EuclideanSpace.single i (1 : ℝ)))
        (a := fun q => q.2 a) (b := fun _ => 1)
        ((h a).comp continuous_fst) ih
        ((EuclideanSpace.proj a).continuous.comp continuous_snd) continuous_const
      simpa [Finset.sum_insert ha] using h1
  have hsum : ∀ q : M × EuclideanSpace ℝ (Fin n),
      ∑ i, q.2 i • F q.1 (EuclideanSpace.single i (1 : ℝ)) = F q.1 q.2 := by
    intro q
    have h2 : q.2 = ∑ i, q.2 i • EuclideanSpace.single i (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [h2]
    simp [map_sum]
  simpa [hsum] using key Finset.univ

/-- The source's form, in the terms of Mathlib. The trivialisation `F` is a framing for `o`
exactly when the `n` vector fields `p ↦ F p eᵢ` form a continuous frame of the tangent bundle
on the whole manifold, in the sense of Mathlib's `IsLocalFrameOn`, and their basis at every
point, in the order of the indices, has the orientation that `o` gives to the tangent space. -/
theorem isFraming_iff_isLocalFrameOn :
    IsFraming o F ↔
      ∃ hs : IsLocalFrameOn I (EuclideanSpace ℝ (Fin n)) 0
          (fun (i : Fin n) (p : M) => F p (EuclideanSpace.single i (1 : ℝ))) Set.univ,
        ∀ p, ((hs.toBasisAt (Set.mem_univ p)).reindex
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm)).orientation =
            o.toFun p := by
  have hb : ∀ (hs : IsLocalFrameOn I (EuclideanSpace ℝ (Fin n)) 0
      (fun (i : Fin n) (p : M) => F p (EuclideanSpace.single i (1 : ℝ))) Set.univ) (p : M),
      hs.toBasisAt (Set.mem_univ p) = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.map (F p) := by
    intro hs p
    apply Basis.eq_of_apply_eq
    intro i
    simp
  constructor
  · intro h
    have hs : IsLocalFrameOn I (EuclideanSpace ℝ (Fin n)) 0
        (fun (i : Fin n) (p : M) => F p (EuclideanSpace.single i (1 : ℝ))) Set.univ :=
      { linearIndependent := fun {p} _ => by
          have := ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.map (F p)).linearIndependent
          convert this using 1
          ext i
          simp
        generating := fun {p} _ => by
          have := ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.map (F p)).span_eq
          rw [← this]
          apply le_of_eq
          congr 1
          ext v
          simp
        contMDiffOn := fun i =>
          (contMDiff_zero_iff.2 (h.1.comp (Continuous.prodMk_left _))).contMDiffOn }
    refine ⟨hs, fun p => ?_⟩
    rw [hb hs p, ← orientation_map_euclidean_eq]
    exact h.2 p
  · rintro ⟨hs, ho⟩
    refine ⟨continuous_trivialisation_of_vectorFields fun i => ?_, fun p => ?_⟩
    · exact contMDiff_zero_iff.1 (contMDiffOn_univ.1 (hs.contMDiffOn i))
    · rw [orientation_map_euclidean_eq, ← hb hs p]
      exact ho p

/-- Link with the oriented frame bundle. The vectors `F p eᵢ` of a framing form, at every point
`p`, a positively oriented frame in the sense of `Manifold.IsOrientedFrame`. -/
theorem IsFraming.isOrientedFrame (h : IsFraming o F) (p : M) :
    IsOrientedFrame o
      (p, fun i => (⟨p, F p (EuclideanSpace.single
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)) i) (1 : ℝ))⟩ :
          TangentBundle I M)) := by
  refine ⟨((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.map (F p)).reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm), ?_, fun i => ?_⟩
  · rw [← orientation_map_euclidean_eq]
    exact h.2 p
  · simp

/-- Property. A framing for an orientation is not a framing for the reversed orientation. -/
theorem IsFraming.not_neg [Nonempty M] (h : IsFraming o F) : ¬ IsFraming (-o) F := by
  intro h'
  obtain ⟨p⟩ := ‹Nonempty M›
  exact Module.Ray.ne_neg_self _ ((h.2 p).symm.trans (h'.2 p))

/-- Property. Composing a framing with a fixed linear automorphism of `ℝⁿ` of positive
determinant gives a framing for the same orientation. -/
theorem IsFraming.trans_of_det_pos (h : IsFraming o F)
    (A : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (hA : 0 < LinearMap.det (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))) :
    IsFraming o fun p => A.trans (F p) := by
  refine ⟨?_, fun p => ?_⟩
  · have hA' : Continuous A := A.toContinuousLinearEquiv.continuous
    exact h.1.comp (continuous_fst.prodMk (hA'.comp continuous_snd))
  · refine (Orientation.map_trans_apply A (F p) _).trans ?_
    have key : ∀ x : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin n))
        (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))),
        _root_.Orientation.map _ A x = x :=
      fun x => (_root_.Orientation.map_eq_iff_det_pos x A (Fintype.card_fin _)).2 hA
    exact (congrArg _ (key _)).trans (h.2 p)

/-- Property. Changing a framing by a continuous family `A p` of linear automorphisms of `ℝⁿ`
of positive determinant, which need not be constant, gives a framing for the same
orientation. -/
theorem IsFraming.trans_of_forall_det_pos (h : IsFraming o F)
    (A : M → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (hA : Continuous fun q : M × EuclideanSpace ℝ (Fin n) => A q.1 q.2)
    (hdet : ∀ p, 0 < LinearMap.det
      (A p : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))) :
    IsFraming o fun p => (A p).trans (F p) := by
  refine ⟨h.1.comp (continuous_fst.prodMk hA), fun p => ?_⟩
  refine (Orientation.map_trans_apply (A p) (F p) _).trans ?_
  have key : ∀ x : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin n))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))),
      _root_.Orientation.map _ (A p) x = x :=
    fun x => (_root_.Orientation.map_eq_iff_det_pos x (A p) (Fintype.card_fin _)).2 (hdet p)
  exact (congrArg _ (key _)).trans (h.2 p)

/-- Property. Two framings for one orientation differ at every point by a linear automorphism
of `ℝⁿ` of positive determinant: relative to a framing `F`, a framing `F'` is the map
`p ↦ (F p)⁻¹ ∘ F' p` to the automorphisms of positive determinant. -/
theorem IsFraming.det_trans_symm_pos
    {F' : (p : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I p} (h : IsFraming o F)
    (h' : IsFraming o F') (p : M) :
    0 < LinearMap.det (((F' p).trans (F p).symm : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ]
      EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) := by
  have key : ∀ (A : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
      (x : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin n))
        (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))))),
      _root_.Orientation.map _ A x = x →
        0 < LinearMap.det (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :=
    fun A x hx => (_root_.Orientation.map_eq_iff_det_pos x A (Fintype.card_fin _)).1 hx
  refine key _ ((Orientation.euclidean n).toFun 0) ?_
  refine (Orientation.map_trans_apply (F' p) (F p).symm _).trans ?_
  refine (congrArg _ ((h'.2 p).trans (h.2 p).symm)).trans ?_
  refine (Orientation.map_trans_apply (F p) (F p).symm _).symm.trans ?_
  rw [LinearEquiv.self_trans_symm]
  exact DFunLike.congr_fun (_root_.Orientation.map_refl (R := ℝ)
    (M := EuclideanSpace ℝ (Fin n)) (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))))) _

/-- Property (maps to the rotation group). Let `F` and `F'` be framings for one orientation such
that the vectors of `F'` are orthonormal for the metric in which `F` is orthonormal: the frame
coordinates `(F p)⁻¹ (F' p v)` have the norm of `v`. Then relative to the trivialisation `F` the
framing `F'` is a map to the rotation group: at every point the matrix of `(F p)⁻¹ ∘ F' p` in the
standard basis of `ℝⁿ` lies in `SO(n)`. -/
theorem IsFraming.toMatrix_trans_symm_mem_specialOrthogonalGroup
    {F' : (p : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I p} (h : IsFraming o F)
    (h' : IsFraming o F') (hiso : ∀ p v, ‖(F p).symm (F' p v)‖ = ‖v‖) (p : M) :
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (((F' p).trans (F p).symm : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :
          EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) ∈
      Matrix.specialOrthogonalGroup (Fin n) ℝ := by
  set A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (((F' p).trans (F p).symm : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) with hA
  have hdet : 0 < LinearMap.det A := h.det_trans_symm_pos h' p
  let Li : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := ⟨A, hiso p⟩
  have hinner : ∀ x y, inner ℝ (A x) (A y) = inner ℝ x y := Li.inner_map_map
  have hM : ∀ i j, LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis A i j =
        (A (EuclideanSpace.single j 1)).ofLp i := by
    intro i j
    simp [LinearMap.toMatrix_apply]
  have horth : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis A ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    ext i j
    have e := hinner (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    rw [EuclideanSpace.inner_single_left, PiLp.single_apply, PiLp.inner_apply] at e
    simp only [RCLike.inner_apply, conj_trivial, one_mul] at e
    rw [Matrix.mul_apply]
    simp only [hM, Matrix.one_apply]
    rw [← e]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  refine Matrix.mem_specialOrthogonalGroup_iff.2 ⟨horth, ?_⟩
  have hd2 := (Matrix.det_of_mem_unitary horth).1
  rw [LinearMap.det_toMatrix] at hd2 ⊢
  rw [star_trivial] at hd2
  nlinarith

/-- Property. Composing a framing with a fixed linear automorphism of `ℝⁿ` of negative
determinant, for instance the exchange of two of the vector fields, gives a framing for the
reversed orientation. -/
theorem IsFraming.trans_of_det_neg (h : IsFraming o F)
    (A : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (hA : LinearMap.det (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) < 0) :
    IsFraming (-o) fun p => A.trans (F p) := by
  refine ⟨?_, fun p => ?_⟩
  · have hA' : Continuous A := A.toContinuousLinearEquiv.continuous
    exact h.1.comp (continuous_fst.prodMk (hA'.comp continuous_snd))
  · refine (Orientation.map_trans_apply A (F p) _).trans ?_
    have key : ∀ x : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin n))
        (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))),
        _root_.Orientation.map _ A x = -x :=
      fun x => (_root_.Orientation.map_eq_neg_iff_det_neg x A (Fintype.card_fin _)).2 hA
    refine (congrArg _ (key _)).trans ((_root_.Orientation.map_neg _ _).trans ?_)
    exact congrArg Neg.neg (h.2 p)

end General

section Three

variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o : Orientation I M} {F F' : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}

/-- Property (the third vector field is the cross product of the first two). On a 3-manifold
let `F` and `F'` be framings for one orientation, the vectors of `F'` being orthonormal for the
metric in which `F` is orthonormal. In the coordinates of the positive orthonormal frame `F`,
the third vector of `F'` is the cross product of its first two vectors. -/
theorem IsFraming.symm_apply_single_two_eq_crossProduct (h : IsFraming o F)
    (h' : IsFraming o F') (hiso : ∀ p v, ‖(F p).symm (F' p v)‖ = ‖v‖) (p : M) :
    ((F p).symm (F' p (EuclideanSpace.single 2 1))).ofLp =
      crossProduct ((F p).symm (F' p (EuclideanSpace.single 0 1))).ofLp
        ((F p).symm (F' p (EuclideanSpace.single 1 1))).ofLp := by
  have hso := h.toMatrix_trans_symm_mem_specialOrthogonalGroup h' hiso p
  set Mx := LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    (((F' p).trans (F p).symm : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) with hMx
  obtain ⟨horth, hdet⟩ := Matrix.mem_specialOrthogonalGroup_iff.1 hso
  have hinv : Mx⁻¹ = star Mx :=
    Matrix.inv_eq_left_inv ((Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).1 horth)
  have hadj : Mx.adjugate = Mx.transpose := by
    have e := Matrix.inv_def Mx
    rw [hdet, Ring.inverse_one, one_smul] at e
    rw [← e, hinv]
    rfl
  have hM : ∀ i j, Mx i j = ((F p).symm (F' p (EuclideanSpace.single j 1))).ofLp i := by
    intro i j
    simp [hMx, LinearMap.toMatrix_apply]
  rw [Matrix.adjugate_fin_three] at hadj
  rw [cross_apply]
  funext i
  fin_cases i
  · have e := congrFun (congrFun hadj 2) 0
    simp only [Fin.isValue, hM, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Matrix.cons_val, Matrix.cons_val_one, Matrix.transpose_apply] at e
    simp only [Fin.isValue, Fin.zero_eta, Nat.succ_eq_add_one, Nat.reduceAdd,
      Matrix.cons_val_zero]
    linarith
  · have e := congrFun (congrFun hadj 2) 1
    simp only [Fin.isValue, hM, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
      Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val, Matrix.transpose_apply] at e
    simp only [Fin.isValue, Fin.mk_one, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    linarith
  · have e := congrFun (congrFun hadj 2) 2
    simp only [Fin.isValue, hM, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val,
      Matrix.cons_val_fin_one, Matrix.cons_val_one, Matrix.transpose_apply] at e
    simp only [Fin.isValue, Fin.reduceFinMk, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.cons_val]
    linarith

/-- Property (a framing as a pair of orthonormal vector fields). On a 3-manifold, two framings
for one orientation which are orthonormal for the same metric, that of a framing `F`, and which
have the same first and the same second vector field are equal: the third vector field is given
by the first two. -/
theorem IsFraming.eq_of_orthonormal_of_apply_eq
    {F'' : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p} (h : IsFraming o F)
    (h' : IsFraming o F') (h'' : IsFraming o F'')
    (hiso' : ∀ p v, ‖(F p).symm (F' p v)‖ = ‖v‖) (hiso'' : ∀ p v, ‖(F p).symm (F'' p v)‖ = ‖v‖)
    (h0 : ∀ p, F' p (EuclideanSpace.single 0 1) = F'' p (EuclideanSpace.single 0 1))
    (h1 : ∀ p, F' p (EuclideanSpace.single 1 1) = F'' p (EuclideanSpace.single 1 1)) :
    F' = F'' := by
  funext p
  have h2 : F' p (EuclideanSpace.single 2 1) = F'' p (EuclideanSpace.single 2 1) := by
    apply (F p).symm.injective
    apply WithLp.ofLp_injective
    rw [h.symm_apply_single_two_eq_crossProduct h' hiso' p,
      h.symm_apply_single_two_eq_crossProduct h'' hiso'' p, h0 p, h1 p]
  apply LinearEquiv.toLinearMap_injective
  refine (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext fun i => ?_
  fin_cases i
  · simpa using h0 p
  · simpa using h1 p
  · simpa using h2

end Three

section Sphere

/-- Example on a closed manifold. The 3-sphere of unit quaternions has a framing for its
standard orientation whose three vector fields are `x ↦ x i`, `x j`, `x k`: seen in `ℝ⁴`, the
tangent vector `F x a` at the point `x = x₀ + x₁ i + x₂ j + x₃ k` is the quaternion product
`x (a₀ i + a₁ j + a₂ k)`. -/
theorem exists_isFraming_sphere_quaternion :
    ∃ F : (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
        EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p,
      (∀ (x : EuclideanSpace ℝ (Fin 4))
          (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
          (a : EuclideanSpace ℝ (Fin 3)),
        mvfderiv (𝓡 3) (Subtype.val :
            Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))
            ⟨x, hx⟩ (F ⟨x, hx⟩ a) =
          !₂[-x 1 * a 0 - x 2 * a 1 - x 3 * a 2, x 0 * a 0 - x 3 * a 1 + x 2 * a 2,
            x 3 * a 0 + x 0 * a 1 - x 1 * a 2, -x 2 * a 0 + x 1 * a 1 + x 0 * a 2]) ∧
      IsFraming (sphereOrientation 3) F :=
  ⟨quatFrame, fun x hx a => mvfderiv_coe_quatFrame ⟨x, hx⟩ a, isFraming_quatFrame⟩

end Sphere

end Manifold
