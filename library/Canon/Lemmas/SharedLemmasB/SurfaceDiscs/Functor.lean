/-
Oriented manifolds of dimension two, as oriented surfaces.
-/
import Canon.AlgebraicTopology.FactorizationHomology.Basic.FramedEnAlgebra
import Canon.FactorizationHomology.SurfaceDisks
import Canon.Lemmas.Manifold.BallChart
import Canon.Lemmas.Manifold.EuclideanEmbeddings
import Canon.Lemmas.Manifold.Orientation.SignDet
import Canon.Lemmas.Manifold.Orientation.Transport

/-!
# Oriented manifolds of dimension two, as oriented surfaces

The objects of `OrientedMfld n` are finitary smooth manifolds with a sign at each point, which
says whether the preferred chart there is positive; their embeddings carry the smooth
compact-open topology.  The objects of `FactorizationHomology.Surface false` are surfaces with an
orientation of every tangent space; their embeddings carry the compact-open topology.  The signs
of an oriented manifold give orientations of its tangent spaces, and so an oriented manifold of
dimension two is an oriented surface.

## Main definitions and results

* `SharedLemmasB.SurfaceDiscs.tangentOrientation`: the orientation of the tangent spaces.
* `SharedLemmasB.SurfaceDiscs.toSurface`: the functor from oriented manifolds of dimension two to
  oriented surfaces.
* `SharedLemmasB.SurfaceDiscs.bijective_toSurface_map`: it is a bijection on embeddings.
* `SharedLemmasB.SurfaceDiscs.continuous_toSurface_map`: it is continuous on spaces of embeddings.
-/

open CategoryTheory FactorizationHomology Module Topology
open scoped Manifold ContDiff

noncomputable section

namespace SharedLemmasB.SurfaceDiscs

section Sign

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open scoped Classical in
/-- The orientation of sign `s` against the orientation `o`: this one for the sign `1`, its
reverse for the others. -/
def signedOrientation (o : _root_.Orientation ℝ E (Fin (finrank ℝ E))) (s : SignType) :
    _root_.Orientation ℝ E (Fin (finrank ℝ E)) :=
  if s = 1 then o else -o

variable [FiniteDimensional ℝ E] (o : _root_.Orientation ℝ E (Fin (finrank ℝ E)))

/-- A linear map carries the orientation of sign `s` to that of sign `t` exactly when `t` is `s`
times the sign of its determinant. -/
theorem carriesOrientation_signed_iff {s t : SignType} (hs : s ≠ 0) (ht : t ≠ 0) (L : E →L[ℝ] E) :
    Manifold.CarriesOrientation (signedOrientation o s) (signedOrientation o t) L ↔
      t = s * SignType.sign L.det := by
  classical
  have h (r : SignType) (hr : r ≠ 0) :
      (if signedOrientation o r = o then (1 : SignType) else -1) = r := by
    unfold signedOrientation
    by_cases h1 : r = 1
    · rw [if_pos h1, if_pos rfl, h1]
    · rw [if_neg h1, if_neg fun e => Module.Ray.ne_neg_self _ e.symm]
      revert hr h1
      cases r <;> decide
  rw [Manifold.carriesOrientation_iff_sign_det o, h s hs, h t ht]

end Sign

variable {n : ℕ}

/-- The Jacobian sign of a morphism of manifolds is nowhere zero. -/
theorem jacobianSign_hom_ne_zero {M N : SmoothMfld n} (f : M ⟶ N) (x : M.carrier) :
    SmoothMfld.jacobianSign f x ≠ 0 := by
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hu := (LinearEquiv.isUnit_det'
    (f.2.2.mfderivToContinuousLinearEquiv hne x).toLinearEquiv).ne_zero
  refine sign_ne_zero.2 fun h => hu (Eq.trans ?_ h)
  exact congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => L.det)
    (f.2.2.mfderivToContinuousLinearEquiv_coe hne x)

/-- The orientation of the tangent spaces of an oriented manifold. -/
def tangentOrientation (M : OrientedMfld n) :
    Manifold.Orientation 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M.carrier where
  toFun x := signedOrientation (E := EuclideanSpace ℝ (Fin n))
    ((Manifold.Orientation.euclidean n).toFun 0) (M.orientation.sign x)
  locally_const x₀ := by
    obtain ⟨i, hi, hinj, rfl⟩ := Manifold.exists_ballChart (E := EuclideanSpace ℝ (Fin n)) x₀
    let φ : SmoothMfld.euclidean n ⟶ M.toSmoothMfld := SmoothMfld.homMk i
      (.of_continuous_injective_isOpenMap hi.contMDiff.continuous hinj hi.isOpenMap) hi
    let J (y : EuclideanSpace ℝ (Fin n)) : SignType :=
      SmoothMfld.jacobianSign (M := SmoothMfld.euclidean n) φ y
    have hJ (y : EuclideanSpace ℝ (Fin n)) : J y ≠ 0 := jacobianSign_hom_ne_zero φ y
    have hc (y : EuclideanSpace ℝ (Fin n)) :
        M.orientation.sign (i y) * J y = M.orientation.sign (i 0) * J 0 :=
      (M.orientation.isLocallyConstant φ).apply_eq_of_preconnectedSpace y 0
    have h0 (y : EuclideanSpace ℝ (Fin n)) := M.orientation.sign_ne_zero (i y)
    refine Manifold.Orientation.eventually_map_tangentCoordChange_of_congr
      (Manifold.Orientation.ofModel 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (signedOrientation (E := EuclideanSpace ℝ (Fin n))
          ((Manifold.Orientation.euclidean n).toFun 0) (M.orientation.sign (i 0) * J 0)))
      (f := i) (x₀ := (0 : EuclideanSpace ℝ (Fin n)))
      ((hi.contMDiff 0).of_le (by simp)) (fun U hU => hi.isOpenMap.image_mem_nhds hU) _
      (Filter.Eventually.of_forall fun y => ?_)
    refine (carriesOrientation_signed_iff (E := EuclideanSpace ℝ (Fin n)) _
      (mul_ne_zero (h0 0) (hJ 0)) (h0 y) _).2 ?_
    change M.orientation.sign (i y) = M.orientation.sign (i 0) * J 0 * J y
    have h1 := hc y
    have h2 := hJ y
    rw [← h1]
    revert h2
    generalize J y = a
    generalize M.orientation.sign (i y) = b
    revert a b
    decide

/-- A map preserves the orientations of the tangent spaces at a point exactly when the signs at
its two ends differ by its Jacobian sign. -/
theorem tangentOrientation_preservesAt_iff (M N : OrientedMfld n) (f : M.carrier → N.carrier)
    (x : M.carrier) :
    (tangentOrientation M).PreservesAt (tangentOrientation N) f x ↔
      N.orientation.sign (f x) = M.orientation.sign x *
        SmoothMfld.jacobianSign (M := M.toSmoothMfld) (N := N.toSmoothMfld) f x :=
  carriesOrientation_signed_iff (E := EuclideanSpace ℝ (Fin n)) _
    (M.orientation.sign_ne_zero x) (N.orientation.sign_ne_zero (f x)) _

/-- An oriented manifold is paracompact. -/
theorem paracompactSpace_carrier (M : OrientedMfld n) : ParacompactSpace M.carrier := by
  obtain ⟨k, j, hj⟩ := SmoothMfld.exists_cover M.toSmoothMfld
  have : LocallyCompactSpace M.carrier :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M.carrier
  have : SigmaCompactSpace M.carrier := isSigmaCompact_univ_iff.1 <| by
    rw [← hj]
    exact isSigmaCompact_iUnion _ fun a => isSigmaCompact_range (j a).2.1.continuous
  infer_instance

/-- An oriented manifold of dimension two, as an oriented surface. -/
def surfaceOf (M : OrientedMfld 2) : Surface.{0} false where
  carrier := M.carrier
  paracompactSpace := paracompactSpace_carrier M
  model := EuclideanSpace ℝ (Fin 2)
  corners := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
  range_corners := ⟨∅, by simp⟩
  tangential := tangentOrientation M

/-- An embedding of oriented manifolds of dimension two, as an embedding of oriented surfaces. -/
def embeddingOf {M N : OrientedMfld 2} (f : M ⟶ N) :
    Surface.OrientedEmbedding (surfaceOf M) (surfaceOf N) :=
  ⟨⟨f.1, f.1.2.1.continuous⟩, ⟨f.1.2.1.injective, f.1.2.2⟩, fun x =>
    (tangentOrientation_preservesAt_iff M N f.1 x).2 (f.2 x)⟩

/-- The functor from oriented manifolds of dimension two to oriented surfaces. -/
def toSurface : OrientedMfld 2 ⥤ Surface.{0} false where
  obj := surfaceOf
  map f := embeddingOf f

/-- The embeddings of oriented manifolds of dimension two are those of the surfaces. -/
theorem bijective_toSurface_map (M N : OrientedMfld 2) :
    Function.Bijective fun f : M ⟶ N => toSurface.map f := by
  refine ⟨fun f g h => Subtype.ext (SmoothMfld.hom_ext fun x => ?_), fun g => ?_⟩
  · exact congrArg (fun e : surfaceOf M ⟶ surfaceOf N => Surface.Hom.toContinuousMap e x) h
  · obtain ⟨e, ⟨hinj, hloc⟩, ho⟩ : Surface.OrientedEmbedding (surfaceOf M) (surfaceOf N) := g
    refine ⟨⟨SmoothMfld.homMk e (.of_continuous_injective_isOpenMap e.continuous hinj
      hloc.isOpenMap) hloc, fun x => ?_⟩, rfl⟩
    exact (tangentOrientation_preservesAt_iff M N e x).1 (ho x)

/-- Evaluation of smooth embeddings is jointly continuous for the smooth compact-open
topology. -/
theorem continuous_apply_prod (M N : OrientedMfld n) :
    Continuous fun p : (M ⟶ N) × M.carrier => p.1.1 p.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨f, x⟩ => ?_
  let e := chartAt (EuclideanSpace ℝ (Fin n)) x
  let d := chartAt (EuclideanSpace ℝ (Fin n)) (f.1 x)
  have hx : x ∈ e.source := mem_chart_source _ _
  have hz : e.symm (e x) = x := e.left_inv hx
  have hG : Continuous[_, SmoothMfld.smoothCompactOpen M.toSmoothMfld N.toSmoothMfld]
      fun g : M ⟶ N => ⇑g.1 := continuous_induced_dom
  obtain ⟨h1, h2⟩ := SmoothMfld.tendsto_iteratedFDeriv_chart_comp (M := M.toSmoothMfld)
    (N := M.toSmoothMfld) (P := N.toSmoothMfld) (F := fun (_ : M ⟶ N) => id)
    (G := fun g : M ⟶ N => ⇑g.1)
    (@continuous_const _ _ _ (SmoothMfld.smoothCompactOpen M.toSmoothMfld M.toSmoothMfld) _) hG
    (fun _ => contMDiff_id) (fun g => g.1.2.2.contMDiff) (chart_mem_atlas _ x)
    (chart_mem_atlas _ (f.1 x)) (a₀ := f) (e.map_source hx) (by
      change f.1 (e.symm (e x)) ∈ _
      rw [hz]
      exact mem_chart_source _ _) 0
  have h3 : Filter.Tendsto (fun q : (M ⟶ N) × EuclideanSpace ℝ (Fin n) =>
      d (q.1.1 (e.symm q.2))) (𝓝 (f, e x)) (𝓝 (d (f.1 (e.symm (e x))))) := by
    have h := ((continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n))).continuous.tendsto _).comp h2
    simpa [Function.comp_def, iteratedFDeriv_zero_eq_comp] using h
  have hmap : Filter.Tendsto (fun q : (M ⟶ N) × M.carrier => (q.1, e q.2)) (𝓝 (f, x))
      (𝓝 (f, e x)) :=
    continuousAt_fst.prodMk_nhds ((e.continuousAt hx).comp continuousAt_snd)
  rw [hz] at h3
  have h4 := ((d.continuousAt_symm (d.map_source (mem_chart_source _ (f.1 x)))).tendsto.comp
    h3).comp hmap
  rw [d.left_inv (mem_chart_source _ (f.1 x))] at h4
  refine h4.congr' ?_
  filter_upwards [hmap.eventually h1, continuousAt_snd.eventually (e.open_source.mem_nhds hx)]
    with q hq hqs
  have h5 : e.symm (e q.2) = q.2 := e.left_inv hqs
  change q.1.1 (e.symm (e q.2)) ∈ d.source at hq
  change d.symm (d (q.1.1 (e.symm (e q.2)))) = q.1.1 q.2
  rw [d.left_inv hq, h5]

/-- The functor from oriented manifolds to surfaces is continuous on the spaces of embeddings:
the smooth compact-open topology is finer than the compact-open topology. -/
theorem continuous_toSurface_map (M N : OrientedMfld 2) :
    Continuous fun f : M ⟶ N => toSurface.map f :=
  Continuous.subtype_mk
    (f := fun f : M ⟶ N => (⟨f.1, f.1.2.1.continuous⟩ : C(M.carrier, N.carrier)))
    (ContinuousMap.continuous_of_continuous_uncurry _ (continuous_apply_prod M N)) _

end SharedLemmasB.SurfaceDiscs
