/-
Hyperbolic metrics on 3-manifolds and smooth quotients of hyperbolic space.
-/
import Canon.Hyperbolic.Manifold
import Canon.Lemmas.Hyperbolic.HalfSpaceModelLow
import Canon.Lemmas.Hyperbolic.Rigidity.CoverIsometry
import Canon.Lemmas.Hyperbolic.Rigidity.DeckIsometries
import Canon.Lemmas.Hyperbolic.Rigidity.HalfSpaceCoord
import Canon.Lemmas.Riemannian.CompactComplete
import Canon.Lemmas.Riemannian.Geometrisation.HyperboloidCurvature
import Mathlib.Analysis.Convex.Contractible

/-!
# Hyperbolic metrics and smooth quotients of hyperbolic space

A complete hyperbolic structure `S` on a smooth 3-manifold `M` is smooth when its projection,
read in hyperboloid coordinates of hyperbolic space, is a local diffeomorphism.

* `Hyperbolic.CompleteStructure.exists_smooth_of_hasConstantCurvature`: a complete metric of
  curvature `-1` comes from a smooth complete structure.
* `Hyperbolic.CompleteStructure.exists_hasConstantCurvature`: a smooth complete structure gives
  a metric of curvature `-1`, which the projection pulls back to the metric of the hyperboloid.
* `Hyperbolic.CompleteStructure.exists_smooth_iff_of_compactSpace`: for a closed manifold the two
  conditions are equivalent.
-/

open Function Metric Set Filter
open scoped Topology Manifold ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace Hyperbolic

open HyperboloidCoord (IsModel)

/-- Hyperboloid coordinates of hyperbolic 3-space. -/
def upperHalfSpaceCoord (p : UpperHalfSpace) : EuclideanSpace ℝ (Fin 3) :=
  HalfSpaceModel.coord (upperHalfSpaceIsometryEquiv p)

/-- The coordinates make hyperbolic 3-space a model. -/
theorem isModel_upperHalfSpaceCoord : IsModel upperHalfSpaceCoord :=
  ⟨fun x y => by
    rw [← upperHalfSpaceIsometryEquiv.dist_eq x y]
    exact HalfSpaceModel.cosh_dist_coord _ _,
  HalfSpaceModel.coord_surjective.comp upperHalfSpaceIsometryEquiv.surjective⟩

/-- The point of hyperbolic 3-space with given hyperboloid coordinates. -/
def upperHalfSpacePoint : EuclideanSpace ℝ (Fin 3) ≃ₜ UpperHalfSpace :=
  isModel_upperHalfSpaceCoord.toHomeomorph.symm

/-- The point with the coordinates of `p` is `p`. -/
theorem upperHalfSpacePoint_coord (p : UpperHalfSpace) :
    upperHalfSpacePoint (upperHalfSpaceCoord p) = p :=
  isModel_upperHalfSpaceCoord.toHomeomorph.symm_apply_apply p

/-- The coordinates of the point with coordinates `v` are `v`. -/
theorem upperHalfSpaceCoord_point (v : EuclideanSpace ℝ (Fin 3)) :
    upperHalfSpaceCoord (upperHalfSpacePoint v) = v :=
  isModel_upperHalfSpaceCoord.toHomeomorph.apply_symm_apply v

namespace IsDevelopingCover

variable {n : ℕ} {X : Type*} [MetricSpace X] {c : X → EuclideanSpace ℝ (Fin n)}
  {hm : IsModel c}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}
  {Φ : EuclideanSpace ℝ (Fin n) → M}

/-- A developing cover is a local diffeomorphism. -/
theorem isLocalDiffeomorph (hΦ : IsDevelopingCover hm g Φ) :
    IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ Φ := by
  intro v
  obtain ⟨φ, hv, hφ⟩ := hΦ.isCoveringMap.isLocalHomeomorph v
  have hsymm : ContMDiffOn (𝓡 n) (𝓡 n) ∞ φ.symm φ.target := by
    intro r hr
    obtain ⟨s, hs, hsv⟩ := hΦ.exists_localInverse (φ.symm r)
    have hr' : Φ (φ.symm r) = r := by rw [hφ, φ.right_inv hr]
    rw [hr'] at hs
    refine (hs.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [φ.open_target.mem_nhds hr,
      (φ.symm.continuousAt (by simpa using hr)).eventually hsv] with q hq hsq
    rw [hφ, φ.right_inv hq] at hsq
    exact hsq.symm
  let P : PartialDiffeomorph (𝓡 n) (𝓡 n) (EuclideanSpace ℝ (Fin n)) M ∞ :=
    { toPartialEquiv := φ.toPartialEquiv
      open_source := φ.open_source
      open_target := φ.open_target
      contMDiffOn_toFun := hΦ.contMDiff.contMDiffOn.congr fun w _ => by rw [hφ]; rfl
      contMDiffOn_invFun := hsymm }
  exact ⟨P, hv, fun w _ => by rw [hφ]; rfl⟩

end IsDevelopingCover

namespace CompleteStructure

/-- A covering of a space by hyperbolic 3-space whose fibres are orbits of deck isometries is
the projection of a complete hyperbolic structure. -/
theorem exists_proj_eq {M : Type*} [TopologicalSpace M] [T1Space M] {P : UpperHalfSpace → M}
    (hP : IsCoveringMap P) (hs : Surjective P)
    (hdeck : ∀ p q, P p = P q → ∃ γ : UpperHalfSpace ≃ᵢ UpperHalfSpace,
      γ p = q ∧ ∀ x, P (γ x) = P x) :
    ∃ S : CompleteStructure M, S.proj = P ∧ ∀ γ, γ ∈ S.Γ ↔ ∀ x, P (γ x) = P x := by
  have : ProperSpace UpperHalfSpace := isModel_upperHalfSpaceCoord.properSpace
  have : ContractibleSpace UpperHalfSpace :=
    isModel_upperHalfSpaceCoord.toHomeomorph.contractibleSpace
  let Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace) :=
    { carrier := {γ | ∀ x, P (γ x) = P x}
      mul_mem' := fun {a b} ha hb x => (ha (b x)).trans (hb x)
      one_mem' := fun _ => rfl
      inv_mem' := fun {a} ha x => by
        have := ha (a⁻¹ x)
        rw [IsometryEquiv.apply_inv_self] at this
        exact this.symm }
  have hext : ∀ γ ∈ Γ, ∀ δ ∈ Γ, ∀ x, γ x = δ x → γ = δ := fun γ hγ δ hδ x h =>
    hP.deck_ext hγ hδ h
  have hrel : ∀ p q : UpperHalfSpace, P p = P q ↔ MulAction.orbitRel Γ UpperHalfSpace p q := by
    intro p q
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨γ, hγ, hγP⟩ := hdeck q p h.symm
      exact ⟨⟨γ, hγP⟩, hγ⟩
    · rintro ⟨γ, rfl⟩
      exact γ.2 q
  let f : MulAction.orbitRel.Quotient Γ UpperHalfSpace → M :=
    Quotient.lift P fun p q h => (hrel p q).2 h
  have hf : Bijective f := by
    refine ⟨fun a b => ?_, fun y => ?_⟩
    · induction a using Quotient.inductionOn with | _ p => ?_
      induction b using Quotient.inductionOn with | _ q => ?_
      exact fun h => Quotient.sound ((hrel p q).1 h)
    · obtain ⟨p, rfl⟩ := hs y
      exact ⟨Quotient.mk _ p, rfl⟩
  have hfc : Continuous f := hP.continuous.quotient_lift _
  have hfo : IsOpenMap f := fun U hU => by
    rw [show f '' U = P '' (Quotient.mk _ ⁻¹' U) by
      ext y
      constructor
      · rintro ⟨a, ha, rfl⟩
        induction a using Quotient.inductionOn with | _ p => ?_
        exact ⟨p, ha, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨_, hp, rfl⟩]
    exact hP.isOpenMap _ (hU.preimage continuous_quotient_mk')
  let e := (Equiv.ofBijective f hf).toHomeomorphOfContinuousOpen hfc hfo
  refine ⟨⟨Γ, fun γ hγ x hx => hext γ hγ 1 Γ.one_mem x hx, fun x r => ?_, e.symm⟩,
    funext fun p => rfl, fun γ => Iff.rfl⟩
  refine Set.Finite.of_finite_image (f := fun γ : UpperHalfSpace ≃ᵢ UpperHalfSpace => γ x)
    ((hP.finite_fiber_inter_closedBall (P x) x (r + r)).subset ?_)
    fun γ hγ δ hδ h => hext γ hγ.1 δ hδ.1 x h
  rintro _ ⟨γ, ⟨hγ, y, ⟨z, hz, rfl⟩, hy⟩, rfl⟩
  refine ⟨hγ x, mem_closedBall.2 ((dist_triangle (γ x) (γ z) x).trans ?_)⟩
  rw [γ.dist_eq]
  exact add_le_add (mem_closedBall'.1 hz) (mem_closedBall.1 hy)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- **A complete hyperbolic metric comes from a smooth quotient of hyperbolic space.** The
projection, in hyperboloid coordinates, is a local diffeomorphism that pulls the metric back to
the metric of the hyperboloid. -/
theorem exists_smooth_of_hasConstantCurvature [T2Space M] [ConnectedSpace M]
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x))
    (hgc : Riemannian.IsComplete g) (hg : Riemannian.HasConstantCurvature g (-1)) :
    ∃ S : CompleteStructure M, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (S.proj ∘ upperHalfSpacePoint) ∧
      IsDevelopingCover isModel_upperHalfSpaceCoord g (S.proj ∘ upperHalfSpacePoint) := by
  obtain ⟨Φ, hΦ⟩ := exists_isDevelopingCover isModel_upperHalfSpaceCoord g hgc hg
  obtain ⟨S, hS, -⟩ := exists_proj_eq
    (hΦ.isCoveringMap.comp_homeomorph isModel_upperHalfSpaceCoord.toHomeomorph)
    (hΦ.surjective.comp isModel_upperHalfSpaceCoord.toHomeomorph.surjective)
    hΦ.exists_deck
  have : S.proj ∘ upperHalfSpacePoint = Φ := funext fun v => by
    rw [hS]
    exact congrArg Φ (upperHalfSpaceCoord_point v)
  exact ⟨S, this ▸ hΦ.isLocalDiffeomorph, this ▸ hΦ⟩

/-- **A smooth quotient of hyperbolic space has a metric of curvature `-1`**, which the
projection pulls back to the metric of the hyperboloid. -/
theorem exists_hasConstantCurvature (S : CompleteStructure M)
    (hS : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (S.proj ∘ upperHalfSpacePoint)) :
    ∃ g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : M => TangentSpace (𝓡 3) x),
      Riemannian.HasConstantCurvature g (-1) ∧ ∀ v a b,
        g.inner ((S.proj ∘ upperHalfSpacePoint) v)
          (mfderiv (𝓡 3) (𝓡 3) (S.proj ∘ upperHalfSpacePoint) v a)
          (mfderiv (𝓡 3) (𝓡 3) (S.proj ∘ upperHalfSpacePoint) v b) =
        HyperboloidCoord.metric v a b := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨h, hh, hhc⟩ := HyperboloidCoord.exists_hyperbolicMetric 3
  set Φ := S.proj ∘ upperHalfSpacePoint with hΦ
  have hsurj : Surjective Φ :=
    (S.homeomorph.symm.surjective.comp Quotient.mk_surjective).comp upperHalfSpacePoint.surjective
  have hinv : ∀ a b, Φ a = Φ b → ∀ v w v' w' : EuclideanSpace ℝ (Fin 3),
      (mfderiv (𝓡 3) (𝓡 3) Φ a v : EuclideanSpace ℝ (Fin 3)) = mfderiv (𝓡 3) (𝓡 3) Φ b v' →
      (mfderiv (𝓡 3) (𝓡 3) Φ a w : EuclideanSpace ℝ (Fin 3)) = mfderiv (𝓡 3) (𝓡 3) Φ b w' →
      h.inner a v w = h.inner b v' w' := by
    intro a b hab v w v' w' hv hw
    obtain ⟨γ, hγ⟩ : ∃ γ : S.Γ, γ.1 (upperHalfSpacePoint a) = upperHalfSpacePoint b :=
      MulAction.mem_orbit_iff.1 (Quotient.exact (S.homeomorph.symm.injective hab.symm))
    obtain ⟨F, hF, hFc, hFm⟩ := isModel_upperHalfSpaceCoord.exists_contDiff_apply γ.1
    have hFp : ∀ z, upperHalfSpacePoint (F z) = γ.1 (upperHalfSpacePoint z) := fun z => by
      have := hFc (upperHalfSpacePoint z)
      rw [upperHalfSpaceCoord_point] at this
      rw [this, upperHalfSpacePoint_coord]
    have hΦF : Φ ∘ F = Φ := funext fun z => congrArg S.homeomorph.symm (by
      rw [hFp]
      exact Quotient.sound (MulAction.orbitRel_apply.2 ⟨γ, rfl⟩))
    have hFa : F a = b := upperHalfSpacePoint.injective ((hFp a).trans hγ)
    have hd : ∀ u, mfderiv (𝓡 3) (𝓡 3) Φ a u =
        mfderiv (𝓡 3) (𝓡 3) Φ b (fderiv ℝ F a u) := fun u => by
      have h1 := mfderiv_comp a (hS.mdifferentiable hn (F a))
        (hF.contMDiff.mdifferentiableAt (x := a) hn)
      rw [hΦF, mfderiv_eq_fderiv, hFa] at h1
      exact congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => L u) h1
    have hinj : Injective (mfderiv (𝓡 3) (𝓡 3) Φ b) :=
      (hS.mfderivToContinuousLinearEquiv hn b).injective
    refine (hh a v w).trans (Eq.trans ?_ (hh b v' w').symm)
    rw [← hinj ((hd v).symm.trans hv), ← hinj ((hd w).symm.trans hw), ← hFa]
    exact (hFm a v w).symm
  obtain ⟨g, hg⟩ := Riemannian.exists_metric_of_surjective h hS hsurj hinv
  exact ⟨g, hhc.of_comap_surjective hS.contMDiff hsurj fun v a b => (hg v a b).symm,
    fun v a b => (hg v a b).trans (hh v a b)⟩

/-- **For a closed 3-manifold a hyperbolic metric is the same as a smooth quotient structure of
hyperbolic space.** -/
theorem exists_smooth_iff_of_compactSpace [T2Space M] [CompactSpace M] [ConnectedSpace M] :
    (∃ S : CompleteStructure M, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (S.proj ∘ upperHalfSpacePoint)) ↔
      ∃ g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
          (fun x : M => TangentSpace (𝓡 3) x),
        Riemannian.IsComplete g ∧ Riemannian.HasConstantCurvature g (-1) := by
  constructor
  · rintro ⟨S, hS⟩
    obtain ⟨g, hg, -⟩ := S.exists_hasConstantCurvature hS
    exact ⟨g, Riemannian.IsComplete.of_compactSpace g, hg⟩
  · rintro ⟨g, hgc, hg⟩
    obtain ⟨S, hS, -⟩ := exists_smooth_of_hasConstantCurvature g hgc hg
    exact ⟨S, hS⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- A smooth complete structure on `N` gives one on every manifold diffeomorphic to `N`. -/
theorem isLocalDiffeomorph_transport_proj {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    (S : CompleteStructure N)
    (hS : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (S.proj ∘ upperHalfSpacePoint))
    (φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞
      ((S.transport φ.toHomeomorph).proj ∘ upperHalfSpacePoint) :=
  fun v => (hS v).comp (K := 𝓡 3) (P := M)
    (hg := φ.symm.isLocalDiffeomorph (S.proj (upperHalfSpacePoint v)))

end CompleteStructure

end Hyperbolic

end
