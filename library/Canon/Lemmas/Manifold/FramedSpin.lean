/-
A framed connected four-manifold has a spin structure.
-/
import Canon.Lemmas.Manifold.ImmersedSpin
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# A framed four-manifold is spin

A framing of an oriented manifold `W` is given here by linear maps `A x` from the tangent spaces
to a fixed oriented vector space, with bijective positive values, that together are continuous
on the tangent bundle.  Positive frames of `W` then go to positive frames of the vector space and
rotation loops to rotation loops, so a framed connected four-manifold has a spin structure.
Immersions in `ℝ⁴` (`Manifold.nonempty_spinStructure_of_preserves_euclidean`) are the special
case in which `A` is a differential.

## Main definitions and results

* `Manifold.MapsOrientation o w x L`: the linear map `L` of the tangent space at `x` is bijective
  and carries `o` to `w`.
* `Manifold.IsPositiveFraming o w A`: `A` is a continuous positive framing.
* `Manifold.nonempty_spinStructure_of_framing`: a framed connected four-manifold is spin.
* `Manifold.IsLocalDiffeomorphAt.continuousAt_of_comp_tangentMap`: continuity on the tangent
  bundle can be tested after a local diffeomorphism.
-/

open Module Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

/-- The standard orientation of `ℝⁿ` as a vector space. -/
abbrev euclideanVectorOrientation (n : ℕ) :
    _root_.Orientation ℝ (EuclideanSpace ℝ (Fin n))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) :=
  (Orientation.euclidean n).toFun 0

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The linear map `L` of the tangent space at `x` is bijective and carries the orientation `o`
to the orientation `w`. -/
def MapsOrientation (o : Orientation I M) (w : _root_.Orientation ℝ V (Fin (finrank ℝ V)))
    (x : M) (L : E →L[ℝ] V) : Prop :=
  ∃ T : E ≃ₗ[ℝ] V, (∀ v, T v = L v) ∧
    _root_.Orientation.reindex ℝ V (finCongr T.finrank_eq)
      (_root_.Orientation.map (Fin (finrank ℝ E)) T (o.toFun x)) = w

/-- The field `A` of linear maps of the tangent spaces to `V` is a framing: positive at every
point, and continuous on the tangent bundle. -/
def IsPositiveFraming (o : Orientation I M) (w : _root_.Orientation ℝ V (Fin (finrank ℝ V)))
    (A : M → E →L[ℝ] V) : Prop :=
  (∀ x, MapsOrientation o w x (A x)) ∧ Continuous fun v : TangentBundle I M => A v.proj v.2

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' 1 N]
  {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V']
  {o : Orientation I M} {w : _root_.Orientation ℝ V (Fin (finrank ℝ V))}

/-- A positive map after the differential of an orientation preserving map is positive. -/
theorem MapsOrientation.comp_mfderiv {o' : Orientation I' N} {f : M → N} {x : M}
    {L : E' →L[ℝ] V} (hf : o.PreservesAt o' f x) (hL : MapsOrientation o' w (f x) L) :
    MapsOrientation o w x (L.comp (show E →L[ℝ] E' from mfderiv I I' f x)) := by
  obtain ⟨A, hA, hAo⟩ := hf
  obtain ⟨T, hT, hTo⟩ := hL
  refine ⟨(show E ≃ₗ[ℝ] E' from A).trans T, fun v => ?_, ?_⟩
  · exact (hT _).trans (congrArg (fun z : E' => L z) (hA v))
  · refine (Orientation.PreservesAt.reindex_map_trans (show E ≃ₗ[ℝ] E' from A) T
      (show E ≃ₗ[ℝ] E' from A).finrank_eq T.finrank_eq
      ((show E ≃ₗ[ℝ] E' from A).trans T).finrank_eq (o.toFun x)).trans ?_
    refine Eq.trans ?_ hTo
    exact congrArg (fun t => _root_.Orientation.reindex ℝ V (finCongr T.finrank_eq)
      (_root_.Orientation.map (Fin (finrank ℝ E')) T t)) hAo

/-- A positive map before the inverse of the differential of an orientation preserving map is
positive. -/
theorem MapsOrientation.comp_symm {o' : Orientation I' N} {f : M → N} {x : M} {L : E →L[ℝ] V}
    (hf : o.PreservesAt o' f x) (hL : MapsOrientation o w x L) {D : E' →L[ℝ] E}
    (hD : ∀ v : E, D (show E' from mfderiv I I' f x v) = v) :
    MapsOrientation o' w (f x) (L.comp D) := by
  obtain ⟨A, hA, hAo⟩ := hf
  obtain ⟨T, hT, hTo⟩ := hL
  refine ⟨(show E ≃ₗ[ℝ] E' from A).symm.trans T, fun v => ?_, ?_⟩
  · obtain ⟨u, rfl⟩ := (show E ≃ₗ[ℝ] E' from A).surjective v
    have h1 : D ((show E ≃ₗ[ℝ] E' from A) u) = u := (congrArg D (hA u)).trans (hD u)
    change T ((show E ≃ₗ[ℝ] E' from A).symm ((show E ≃ₗ[ℝ] E' from A) u)) =
      L (D ((show E ≃ₗ[ℝ] E' from A) u))
    rw [LinearEquiv.symm_apply_apply, h1, hT]
  · have h := Orientation.PreservesAt.reindex_map_trans (show E ≃ₗ[ℝ] E' from A)
      ((show E ≃ₗ[ℝ] E' from A).symm.trans T) (show E ≃ₗ[ℝ] E' from A).finrank_eq
      ((show E ≃ₗ[ℝ] E' from A).symm.trans T).finrank_eq T.finrank_eq (o.toFun x)
    have hAT : (show E ≃ₗ[ℝ] E' from A).trans ((show E ≃ₗ[ℝ] E' from A).symm.trans T) = T :=
      LinearEquiv.ext fun v => congrArg T ((show E ≃ₗ[ℝ] E' from A).symm_apply_apply v)
    rw [hAT] at h
    refine Eq.trans ?_ (h.symm.trans hTo)
    exact congrArg (fun t => _root_.Orientation.reindex ℝ V
      (finCongr ((show E ≃ₗ[ℝ] E' from A).symm.trans T).finrank_eq)
      (_root_.Orientation.map _ ((show E ≃ₗ[ℝ] E' from A).symm.trans T) t)) hAo.symm

/-- A positive endomorphism of an oriented vector space has positive determinant. -/
theorem MapsOrientation.det_pos [FiniteDimensional ℝ V] {x : V} {L : V →L[ℝ] V}
    (hL : MapsOrientation (Orientation.ofModel 𝓘(ℝ, V) w) w x L) : 0 < L.det := by
  obtain ⟨T, hT, hTo⟩ := hL
  have hm : _root_.Orientation.map (Fin (finrank ℝ V)) T w = w :=
    (Orientation.reindex_finCongr_self _ _).symm.trans hTo
  have h := (_root_.Orientation.map_eq_iff_det_pos w T (Fintype.card_fin _)).1 hm
  rw [show L.det = LinearMap.det (T : V →ₗ[ℝ] V) from
    congrArg LinearMap.det (LinearMap.ext fun v => (hT v).symm)]
  exact h

/-- Postcomposition with a positive isomorphism preserves positivity. -/
theorem MapsOrientation.postcomp {w' : _root_.Orientation ℝ V' (Fin (finrank ℝ V'))} {x : M}
    {L : E →L[ℝ] V} (hL : MapsOrientation o w x L) {g : V →L[ℝ] V'} (e : V ≃ₗ[ℝ] V')
    (he : ∀ v, e v = g v)
    (heo : _root_.Orientation.reindex ℝ V' (finCongr e.finrank_eq)
      (_root_.Orientation.map (Fin (finrank ℝ V)) e w) = w') :
    MapsOrientation o w' x (g.comp L) := by
  obtain ⟨T, hT, hTo⟩ := hL
  refine ⟨T.trans e, fun v => by simp [hT, he], ?_⟩
  refine (Orientation.PreservesAt.reindex_map_trans T e T.finrank_eq e.finrank_eq
    (T.trans e).finrank_eq (o.toFun x)).trans ?_
  refine Eq.trans ?_ heo
  exact congrArg (fun t => _root_.Orientation.reindex ℝ V' (finCongr e.finrank_eq)
    (_root_.Orientation.map (Fin (finrank ℝ V)) e t)) hTo

/-- Postcomposition with an endomorphism of positive determinant preserves positivity. -/
theorem MapsOrientation.postcomp_of_det_pos [FiniteDimensional ℝ V] {x : M} {L : E →L[ℝ] V}
    (hL : MapsOrientation o w x L) {g : V →L[ℝ] V} (hg : 0 < g.det) :
    MapsOrientation o w x (g.comp L) := by
  have hu : IsUnit (LinearMap.det (g : V →ₗ[ℝ] V)) := hg.ne'.isUnit
  refine hL.postcomp (LinearMap.equivOfDetNeZero (g : V →ₗ[ℝ] V) hu.ne_zero)
    (fun v => rfl) ?_
  refine (Orientation.reindex_finCongr_self _ _).trans ?_
  exact (_root_.Orientation.map_eq_iff_det_pos _ _ (Fintype.card_fin _)).2 hg

section Continuity

variable {n : WithTop ℕ∞} {Z : Type*} [TopologicalSpace Z]

/-- If `ι` is a local diffeomorphism at `p`, a function on the tangent bundle of the target is
continuous at a vector at `ι p` as soon as its composite with the tangent map of `ι` is
continuous at every vector at `p`. -/
theorem IsLocalDiffeomorphAt.continuousAt_of_comp_tangentMap {ι : M → N} {p : M}
    (hι : IsLocalDiffeomorphAt I I' n ι p) (hn : 1 ≤ n) {f : TangentBundle I' N → Z}
    (hf : ∀ u : TangentBundle I M, u.proj = p → ContinuousAt (fun u => f (tangentMap I I' ι u)) u)
    {v : TangentBundle I' N} (hv : v.proj = ι p) : ContinuousAt f v := by
  obtain ⟨Φ, hp, hΦ⟩ := hι
  have hvt : v.proj ∈ Φ.target := by
    rw [hv, hΦ hp]
    exact Φ.map_source hp
  have hop : IsOpen {u : TangentBundle I' N | u.proj ∈ Φ.target} :=
    Φ.open_target.preimage (FiberBundle.continuous_proj E' (TangentSpace I'))
  have hc : ContinuousOn (tangentMap I' I Φ.invFun) {u : TangentBundle I' N | u.proj ∈ Φ.target} := by
    refine ((Φ.contMDiffOn_invFun.of_le hn).continuousOn_tangentMapWithin le_rfl
      Φ.open_target.uniqueMDiffOn).congr fun u hu => ?_
    exact (tangentMapWithin_eq_tangentMap (Φ.open_target.uniqueMDiffOn _ hu)
      (((Φ.contMDiffOn_invFun.of_le hn).contMDiffAt (Φ.open_target.mem_nhds hu)).mdifferentiableAt
        one_ne_zero)).symm
  have key : ∀ u : TangentBundle I' N, u.proj ∈ Φ.target →
      tangentMap I I' ι (tangentMap I' I Φ.invFun u) = u := by
    intro u hu
    have hs : Φ.invFun u.proj ∈ Φ.source := Φ.map_target hu
    have hd1 : MDifferentiableAt I' I Φ.invFun u.proj :=
      ((Φ.contMDiffOn_invFun.of_le hn).contMDiffAt (Φ.open_target.mem_nhds hu)).mdifferentiableAt
        one_ne_zero
    have hloc : IsLocalDiffeomorphAt I I' n ι (Φ.invFun u.proj) := ⟨Φ, hs, hΦ⟩
    have hd2 : MDifferentiableAt I I' ι (Φ.invFun u.proj) :=
      (hloc.contMDiffAt.of_le hn).mdifferentiableAt one_ne_zero
    have he : ι ∘ Φ.invFun =ᶠ[𝓝 u.proj] id := by
      filter_upwards [Φ.open_target.mem_nhds hu] with y hy
      exact (hΦ (Φ.map_target hy)).trans (Φ.right_inv hy)
    rw [← tangentMap_comp_at u hd2 hd1]
    refine Bundle.TotalSpace.ext he.self_of_nhds (heq_of_eq ?_)
    change mfderiv I' I' (ι ∘ Φ.invFun) u.proj u.2 = u.2
    rw [he.mfderiv_eq, mfderiv_id]
    rfl
  have hpt : (tangentMap I' I Φ.invFun v).proj = p := by
    change Φ.invFun v.proj = p
    rw [hv, hΦ hp]
    exact Φ.left_inv hp
  have h2 : ContinuousAt ((fun u => f (tangentMap I I' ι u)) ∘ tangentMap I' I Φ.invFun) v :=
    ContinuousAt.comp (hf _ hpt) (hc.continuousAt (hop.mem_nhds hvt))
  refine h2.congr ?_
  filter_upwards [hop.mem_nhds hvt] with u hu
  rw [comp_apply, key u hu]

end Continuity

namespace OrientedFrameBundle

variable {n : ℕ} [NeZero n] {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace n) W]
  [IsManifold (𝓡∂ n) 1 W] {oW : Orientation (𝓡∂ n) W}
  {A : W → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}

/-- The images of the vectors of a positive frame under a framing have positive determinant in
the standard basis. -/
theorem framing_vec_mem_positiveFrames
    (hA : ∀ x, MapsOrientation oW (euclideanVectorOrientation n) x (A x))
    (p : OrientedFrameBundle oW) :
    (fun i : Fin n => A p.1.1 (vec p (finCongr finrank_euclideanSpace_fin.symm i))) ∈
      ClosedBall.PositiveFrames n := by
  obtain ⟨b, hb, hv⟩ := p.2
  have hvec : ∀ k, vec p k = b k := by
    intro k
    change (p.1.2 k).2 = b k
    rw [hv k]
  obtain ⟨T, hT, hTo⟩ := hA p.1.1
  have hAo : _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) T
      (oW.toFun p.1.1) = (Orientation.euclidean n).toFun 0 :=
    (Orientation.reindex_finCongr_self _ _).symm.trans hTo
  obtain ⟨bE, hbE1, hbE2⟩ : ∃ bE : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ
      (EuclideanSpace ℝ (Fin n)), (∀ k, bE k = T (b k)) ∧
        bE.orientation =
          _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) T b.orientation :=
    ⟨b.map T, fun k => Basis.map_apply _ _ _, Basis.orientation_map _ _⟩
  have hdet : (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det (fun i =>
      A p.1.1 (b (finCongr finrank_euclideanSpace_fin.symm i))) =
      (Matrix.of fun a c : Fin n =>
        bE (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm c) a).det := by
    rw [Basis.det_apply]
    congr 1
    ext a c
    rw [Basis.toMatrix_apply, Matrix.of_apply, hbE1]
    exact congrArg (fun v : EuclideanSpace ℝ (Fin n) => v a) (hT _).symm
  rw [ClosedBall.PositiveFrames, Set.mem_ofPred_eq]
  simp only [hvec]
  rw [hdet, ← orientation_eq_euclidean_iff bE 0]
  exact hbE2.trans ((congrArg _ hb).trans hAo)

/-- The map from the positive frames of a framed manifold to the positive frames of `ℝⁿ`. -/
def framedFrame (hA : IsPositiveFraming oW (euclideanVectorOrientation n) A) :
    C(OrientedFrameBundle oW, ClosedBall.PositiveFrames n) where
  toFun p := ⟨fun i => A p.1.1 (vec p (finCongr finrank_euclideanSpace_fin.symm i)),
    framing_vec_mem_positiveFrames hA.1 p⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    have h1 : Continuous fun p : OrientedFrameBundle oW =>
        p.1.2 (finCongr finrank_euclideanSpace_fin.symm i) :=
      (continuous_apply _).comp (continuous_snd.comp continuous_subtype_val)
    refine (hA.2.comp h1).congr fun p => ?_
    change A (p.1.2 (finCongr finrank_euclideanSpace_fin.symm i)).proj
      (p.1.2 (finCongr finrank_euclideanSpace_fin.symm i)).2 = _
    rw [← totalSpaceMk_vec p]

/-- The vectors of the image of a frame are the images of its vectors. -/
theorem coe_framedFrame_apply (hA : IsPositiveFraming oW (euclideanVectorOrientation n) A)
    (p : OrientedFrameBundle oW) (i : Fin n) :
    (framedFrame hA p).1 i = A p.1.1 (vec p (finCongr finrank_euclideanSpace_fin.symm i)) :=
  rfl

/-- A framing carries rotation loops to rotation loops. -/
theorem framedFrame_comp_rotationLoop
    (hA : IsPositiveFraming oW (euclideanVectorOrientation n) A) (q : OrientedFrameBundle oW)
    (i j : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) (h : i ≠ j) :
    (framedFrame hA).comp (rotationLoop q i j h) =
      ClosedBall.PositiveFrames.rotationLoop (framedFrame hA q)
        (finCongr finrank_euclideanSpace_fin i) (finCongr finrank_euclideanSpace_fin j)
        (fun hij => h ((finCongr finrank_euclideanSpace_fin).injective hij)) := by
  refine ContinuousMap.ext fun z => Subtype.ext (funext fun k => ?_)
  rw [ContinuousMap.comp_apply, coe_framedFrame_apply, ClosedBall.PositiveFrames.coe_rotationLoop]
  change A q.1.1 (rotatedVec q i j z (finCongr finrank_euclideanSpace_fin.symm k)) = _
  unfold rotatedVec ClosedBall.PositiveFrames.rotate
  have hk : ∀ l : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))),
      finCongr finrank_euclideanSpace_fin.symm k = l ↔ k = finCongr finrank_euclideanSpace_fin l :=
    fun l => ⟨fun hl => by rw [← hl]; exact Fin.ext rfl, fun hl => by rw [hl]; exact Fin.ext rfl⟩
  have hv : ∀ l : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))),
      A q.1.1 (vec q l) = (framedFrame hA q).1 (finCongr finrank_euclideanSpace_fin l) :=
    fun l => by
      rw [coe_framedFrame_apply]
      congr 2
  simp only [hk]
  split_ifs
  · exact ((A q.1.1).map_add _ _).trans (congrArg₂ (· + ·)
      (((A q.1.1).map_smul _ _).trans (congrArg _ (hv _)))
      (((A q.1.1).map_smul _ _).trans (congrArg _ (hv _))))
  · exact ((A q.1.1).map_add _ _).trans (congrArg₂ (· + ·)
      (((A q.1.1).map_smul _ _).trans (congrArg _ (hv _)))
      (((A q.1.1).map_smul _ _).trans (congrArg _ (hv _))))
  · rw [coe_framedFrame_apply]

end OrientedFrameBundle

/-- **A framed four-manifold is spin**: it has a spin structure at every base frame. -/
theorem nonempty_spinStructure_of_framing {W : Type*} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) 1 W] [ConnectedSpace W]
    {oW : Orientation (𝓡∂ 4) W} {A : W → EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)}
    (hA : IsPositiveFraming oW (euclideanVectorOrientation 4) A)
    (q₀ : OrientedFrameBundle oW) : Nonempty (SpinStructureB oW q₀) := by
  obtain ⟨ξ, hξ⟩ := ClosedBall.PositiveFrames.exists_monoidHom_four
    (OrientedFrameBundle.framedFrame hA q₀)
  refine ⟨⟨ξ.comp (FundamentalGroup.map (OrientedFrameBundle.framedFrame hA) q₀),
    fun q i j h γ hγ => ?_⟩⟩
  rw [MonoidHom.comp_apply]
  have h1 := hγ.map (OrientedFrameBundle.framedFrame hA)
  rw [OrientedFrameBundle.framedFrame_comp_rotationLoop] at h1
  exact hξ _ _ _ _ _ h1

end Manifold
