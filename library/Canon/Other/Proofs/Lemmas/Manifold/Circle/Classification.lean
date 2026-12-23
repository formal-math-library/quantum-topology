import Canon.Other.Proofs.Lemmas.Manifold.IntegralCurve
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.TQFT.Circle
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Connected closed oriented one-manifolds are circles

An oriented one-manifold carries a vector field which is positive everywhere. If the manifold is
closed and connected, the integral curve of this field through any point is onto and periodic, so
it descends to an orientation-preserving diffeomorphism from the circle.

## Main results

* `isLocalDiffeomorph_of_bijective_mfderiv`: a smooth map with bijective differentials is a
  local diffeomorphism;
* `exists_positive_vectorField`: a positive vector field on an oriented one-manifold;
* `exists_circle_diffeomorph`: a connected closed oriented one-manifold is the circle.
-/

noncomputable section

open Module Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

section InverseFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {f : M → N}

omit [J.Boundaryless] [IsManifold I ∞ M] [IsManifold J ∞ N] in
/-- A smooth map with bijective differential at a point is injective near the point. -/
theorem exists_injOn_of_bijective_mfderiv {x : M} (hf : ContMDiff I J ∞ f)
    (hbij : Bijective (mfderiv I J f x)) : ∃ U, IsOpen U ∧ x ∈ U ∧ InjOn f U := by
  set e := extChartAt I x
  set e' := extChartAt J (f x)
  set h := e' ∘ f ∘ e.symm
  have hh : ContDiffAt ℝ ∞ h (e x) := by
    have := (contMDiffAt_iff.1 (hf x)).2
    rwa [I.range_eq_univ, contDiffWithinAt_univ] at this
  have hd : mfderiv I J f x = fderiv ℝ h (e x) := by
    rw [((hf x).mdifferentiableAt (by simp)).mfderiv]
    simp only [writtenInExtChartAt, I.range_eq_univ, fderivWithin_univ]
    rfl
  have : FiniteDimensional ℝ F :=
    Module.Finite.of_surjective (fderiv ℝ h (e x)).toLinearMap
      (by have h := hbij.2; rw [hd] at h; exact h)
  let L : E ≃L[ℝ] F :=
    (LinearEquiv.ofBijective (fderiv ℝ h (e x)).toLinearMap
      (by have h := hbij; rw [hd] at h; exact h)).toContinuousLinearEquiv
  have hL : HasFDerivAt h (L : E →L[ℝ] F) (e x) :=
    (hh.differentiableAt (by simp)).hasFDerivAt
  have hs := hh.hasStrictFDerivAt' hL (by simp)
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1
    (((continuousAt_extChartAt (I := I) x).eventually hs.eventually_left_inverse).and
      (extChartAt_source_mem_nhds (I := I) x))
  refine ⟨U, hUo, hxU, fun y hy z hz hyz => ?_⟩
  have : Nonempty M := ⟨x⟩
  have he : ∀ w ∈ U, hs.localInverse h L (e x) (e' (f w)) = e w := fun w hw => by
    have := (hU w hw).1
    simp only [h, Function.comp_apply] at this
    rwa [e.left_inv (hU w hw).2] at this
  exact e.injOn (hU y hy).2 (hU z hz).2 (by rw [← he y hy, ← he z hz, hyz])

omit [IsManifold J ∞ N] in
/-- A smooth map with bijective differentials is a local diffeomorphism. -/
theorem isLocalDiffeomorph_of_bijective_mfderiv (hf : ContMDiff I J ∞ f)
    (hbij : ∀ y, Bijective (mfderiv I J f y)) : IsLocalDiffeomorph I J ∞ f := fun x =>
  have : Nonempty M := ⟨x⟩
  let ⟨_, hUo, hxU, hinj⟩ := exists_injOn_of_bijective_mfderiv hf (hbij x)
  isLocalDiffeomorphAt_of_injOn hUo hf.contMDiffOn hinj (fun y _ => hbij y) hxU

end InverseFunction

section Positive

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- On a line the vectors spanning a given orientation are where a non-zero functional is
positive. -/
theorem exists_functional_preservesOrientation (hE : finrank ℝ E = 1)
    (o : Orientation ℝ E (Fin (finrank ℝ E))) :
    ∃ L : E →ₗ[ℝ] ℝ, L ≠ 0 ∧ ∀ w, PreservesOrientation
      ((1 : ℝ →L[ℝ] ℝ).smulRight w).toLinearMap realOrientation o ↔ 0 < L w := by
  induction o using Module.Ray.ind with | h g hg =>
  have : Subsingleton (Fin (finrank ℝ E)) := by rw [hE]; infer_instance
  let i : Fin (finrank ℝ E) := ⟨0, by omega⟩
  let L : E →ₗ[ℝ] ℝ := g.toMultilinearMap.toLinearMap 0 i
  have hconst : ∀ w : E, Function.update (0 : Fin (finrank ℝ E) → E) i w = fun _ => w :=
    fun w => funext fun j => by rw [Subsingleton.elim j i, Function.update_self]
  have hLw : ∀ w, L w = g fun _ => w := fun w => congrArg g (hconst w)
  refine ⟨L, fun h => hg (AlternatingMap.ext fun w => ?_), fun w => ?_⟩
  · have : w = fun _ => w i := funext fun j => by rw [Subsingleton.elim j i]
    rw [this, ← hLw, h]
    rfl
  · let b : Basis (Fin (finrank ℝ ℝ)) ℝ ℝ :=
      (Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)
    rw [show realOrientation = rayOfNeZero ℝ b.det b.det_ne_zero from rfl,
      preservesOrientation_rayOfNeZero_iff b.det_ne_zero hg (hE.trans (finrank_self ℝ).symm) b,
      b.det_self, one_mul, hLw]
    congr! 2
    funext j
    simp [frameMap, b]

end Positive

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M]
  [IsManifold (𝓡 1) ∞ M] [T2Space M] [CompactSpace M]

/-- A closed oriented one-manifold has a smooth vector field which is positive everywhere. -/
theorem exists_positive_vectorField (o : ManifoldOrientation (𝓡 1) M) :
    ∃ v : (x : M) → TangentSpace (𝓡 1) x,
      ContMDiff (𝓡 1) (𝓡 1).tangent ∞ (fun x ↦ (⟨x, v x⟩ : TangentBundle (𝓡 1) M)) ∧
      ∀ x, PreservesOrientation ((1 : ℝ →L[ℝ] ℝ).smulRight
        (show EuclideanSpace ℝ (Fin 1) from v x)).toLinearMap realOrientation (o.orient x) := by
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
  choose L hL hLpos using fun x => exists_functional_preservesOrientation hE (o.orient x)
  let P : ∀ x : M, Set (TangentSpace (𝓡 1) x) := fun x => {w | 0 < L x w}
  suffices Hloc : ∀ x₀ : M, ∃ U ∈ 𝓝 x₀, ∃ w : (x : M) → TangentSpace (𝓡 1) x,
      ContMDiffOn (𝓡 1) (𝓡 1).tangent ∞ (fun x ↦ (⟨x, w x⟩ : TangentBundle (𝓡 1) M)) U ∧
        ∀ y ∈ U, w y ∈ P y by
    obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local (n := (⊤ : ℕ∞)) (𝓡 1)
      (F_fiber := EuclideanSpace ℝ (Fin 1)) (TangentSpace (𝓡 1) : M → Type _) P
      (fun x => convex_halfSpace_gt (L x).isLinear 0) Hloc
    exact ⟨s, s.contMDiff, fun x => (hLpos x _).2 (hs x)⟩
  intro x₀
  obtain ⟨e₀, he₀⟩ : ∃ e, L x₀ e ≠ 0 := not_forall.1 fun h => hL x₀ (LinearMap.ext h)
  have hpos : PreservesOrientation
      ((1 : ℝ →L[ℝ] ℝ).smulRight (L x₀ e₀ • e₀)).toLinearMap realOrientation (o.orient x₀) :=
    (hLpos x₀ _).2 (by rw [map_smul, smul_eq_mul]; exact mul_self_pos.2 he₀)
  set S := (chartAt (EuclideanSpace ℝ (Fin 1)) x₀).source
  set e := L x₀ e₀ • e₀
  refine ⟨S ∩ {y | PreservesOrientation (tangentCoordChange (𝓡 1) x₀ y y).toLinearMap
      (o.orient x₀) (o.orient y)},
    inter_mem ((chartAt _ x₀).open_source.mem_nhds (mem_chart_source _ x₀))
      (o.eventually_preserves' x₀),
    fun y => tangentCoordChange (𝓡 1) x₀ y y e, ?_, fun y hy => (hLpos y _).1 ?_⟩
  · refine ContMDiffOn.mono ?_ inter_subset_left
    refine ((trivializationAt (EuclideanSpace ℝ (Fin 1))
      (TangentSpace (𝓡 1)) x₀).contMDiffOn_section_baseSet_iff).2 ?_
    refine (contMDiffOn_const (c := e)).congr fun y hy => ?_
    exact tangentCoordChange_symm (mem_chart_source _ y) (by simpa using hy) e
  · have heq : ((1 : ℝ →L[ℝ] ℝ).smulRight
        (tangentCoordChange (𝓡 1) x₀ y y e)).toLinearMap =
        (tangentCoordChange (𝓡 1) x₀ y y).toLinearMap ∘ₗ
          ((1 : ℝ →L[ℝ] ℝ).smulRight e).toLinearMap :=
      LinearMap.ext fun r => by simp
    exact heq.symm ▸ hpos.comp hy.2

/-- A connected closed oriented one-manifold is the circle: there is an orientation-preserving
diffeomorphism from the unit circle. -/
theorem exists_circle_diffeomorph (X : ClosedOrientedManifold 1) [ConnectedSpace X.carrier] :
    ∃ φ : TQFT.circle.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ X.carrier,
      IsOrientationPreserving TQFT.circle.orientation X.orientation φ := by
  obtain ⟨v, hv, hpos⟩ := exists_positive_vectorField X.orientation
  have hv1 : ContMDiff (𝓡 1) (𝓡 1).tangent 1
      (fun x ↦ (⟨x, v x⟩ : TangentBundle (𝓡 1) X.carrier)) := hv.of_le (by simp)
  choose γ hγ0 hγ using exists_isMIntegralCurve (v := v) hv1
  have hsmooth : ∀ x, ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ (γ x) := fun x => (hγ x).contMDiff hv
  have hor : ∀ x, IsOrientationPreserving ManifoldOrientation.real X.orientation (γ x) :=
    fun x t => by
      rw [show differential 𝓘(ℝ, ℝ) (𝓡 1) (γ x) t = _ from (hγ x t).mfderiv]
      exact hpos _
  have hloc : ∀ x, IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ (γ x) := fun x =>
    isLocalDiffeomorph_of_bijective_mfderiv (hsmooth x) fun t =>
      (hor x t).bijective
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X.carrier)
  have heq : ∀ x y, y ∈ range (γ x) → range (γ y) = range (γ x) := by
    rintro x y ⟨t, rfl⟩
    have h := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0) hv1
      (hγ (γ x t)) ((hγ x).comp_add t) (by simp [hγ0])
    rw [h]
    exact (Homeomorph.addRight t).surjective.range_comp (γ x)
  have hsurj : Surjective (γ x₀) := by
    have hclosed : IsClosed (range (γ x₀)) := by
      refine ⟨isOpen_iff_mem_nhds.2 fun y hy => mem_of_superset
        ((hloc y).isOpen_range.mem_nhds ⟨0, hγ0 y⟩) fun z hz hz' => hy ?_⟩
      rw [← heq x₀ z hz', heq y z hz]
      exact ⟨0, hγ0 y⟩
    exact range_eq_univ.1 (IsClopen.eq_univ ⟨hclosed, (hloc x₀).isOpen_range⟩ ⟨_, 0, rfl⟩)
  set g := γ x₀
  have hper : ∃ T, T ≠ 0 ∧ Periodic g T := by
    by_contra! h
    have hinj : Injective g := fun a b hab => sub_eq_zero.1 (by_contra fun hne =>
      h _ hne ((hγ x₀).periodic_of_eq hv1 hab))
    have : CompactSpace ℝ :=
      (Equiv.ofBijective g ⟨hinj, hsurj⟩).toHomeomorphOfIsInducing
        ((hloc x₀).isLocalHomeomorph.isOpenEmbedding_of_injective hinj).isInducing
        |>.symm.compactSpace
    exact not_compactSpace_iff.2 (inferInstance : NoncompactSpace ℝ) this
  let G : AddSubgroup ℝ :=
    { carrier := {T | Periodic g T}
      add_mem' := fun ha hb => ha.add_period hb
      zero_mem' := fun t => by rw [add_zero]
      neg_mem' := fun ha => ha.neg }
  have hdense : ¬ Dense (G : Set ℝ) := fun hd => by
    obtain ⟨U, hUo, h0U, hinj⟩ := exists_injOn_of_bijective_mfderiv (hsmooth x₀)
      (hor x₀ 0).bijective
    obtain ⟨T, hTU, hTne, hT⟩ := (hd.inter_open_nonempty (U \ {0}) (hUo.sdiff isClosed_singleton)
      (by
        obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hUo 0 h0U
        exact ⟨ε / 2, hb (by simp [abs_of_pos hε, hε]), by simp [hε.ne']⟩)).imp
      fun T h => (⟨h.1.1, h.1.2, h.2⟩ : T ∈ U ∧ T ∉ ({0} : Set ℝ) ∧ Periodic g T)
    exact hTne (hinj hTU h0U (by simpa using hT 0))
  obtain ⟨a, ha⟩ := (AddSubgroup.dense_or_cyclic G).resolve_left hdense
  obtain ⟨T, hTpos, hT⟩ : ∃ T > (0 : ℝ), ∀ t, Periodic g t ↔ ∃ n : ℤ, t = n * T := by
    have hG : ∀ t, Periodic g t ↔ ∃ n : ℤ, t = n * a := fun t => by
      show t ∈ G ↔ _
      rw [ha, AddSubgroup.mem_closure_singleton]
      simp [eq_comm]
    obtain ⟨S, hS, hSp⟩ := hper
    have ha0 : a ≠ 0 := fun h => by
      obtain ⟨n, hn⟩ := (hG S).1 hSp
      exact hS (by rw [hn, h, mul_zero])
    rcases ha0.lt_or_gt with h | h
    · refine ⟨-a, neg_pos.2 h, fun t => (hG t).trans ⟨?_, ?_⟩⟩
      · exact fun ⟨n, hn⟩ => ⟨-n, by push_cast; rw [hn]; ring⟩
      · exact fun ⟨n, hn⟩ => ⟨-n, by push_cast; rw [hn]; ring⟩
    · exact ⟨a, h, hG⟩
  set c := T / (2 * Real.pi)
  have hc : 0 < c := by positivity
  set G' : ℝ → X.carrier := fun t => g (c * t)
  let Φ : Circle → X.carrier := fun z => G' (Complex.arg z)
  have hexp : Φ ∘ Circle.exp = G' := funext fun t => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp t))
    show g (c * Complex.arg (Circle.exp t)) = g (c * t)
    have hp : Periodic g (m * T) := (hT _).2 ⟨m, rfl⟩
    have h2 : c * Complex.arg (Circle.exp t) = c * t + m * T := by
      rw [hm]
      simp only [c]
      field_simp
    rw [h2, hp]
  have hbij : Bijective Φ := by
    refine ⟨fun z w hzw => ?_, fun x => ?_⟩
    · obtain ⟨m, hm⟩ := (hT _).1 ((hγ x₀).periodic_of_eq hv1 hzw)
      rw [← Circle.exp_arg z, ← Circle.exp_arg w, Circle.exp_eq_exp]
      refine ⟨m, mul_left_cancel₀ hc.ne' ?_⟩
      rw [mul_add, show c * (m * (2 * Real.pi)) = m * T by simp only [c]; field_simp]
      linarith
    · obtain ⟨t, rfl⟩ := hsurj x
      exact ⟨Circle.exp (t / c), (congr_fun hexp (t / c)).trans
        (congrArg g (mul_div_cancel₀ t hc.ne'))⟩
  have hmul : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun t : ℝ => c * t :=
    (contDiff_const.mul contDiff_id).contMDiff
  have hG'd : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ G' := (hsmooth x₀).comp hmul
  have hG'or : IsOrientationPreserving ManifoldOrientation.real X.orientation G' := by
    refine IsOrientationPreserving.comp (hor x₀) (fun t => ?_)
      ((hsmooth x₀).mdifferentiable (by simp)) (hmul.mdifferentiable (by simp))
    show PreservesOrientation _ realOrientation realOrientation
    rw [preservesOrientation_self_iff_det_pos]
    have hd : differential 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => c * s) t =
        c • ContinuousLinearMap.id ℝ ℝ := by
      show mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => c * s) t = _
      rw [mfderiv_eq_fderiv]
      exact ((hasFDerivAt_id t).const_mul c).fderiv
    rw [hd]
    simpa using hc
  have hG'l : IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ G' :=
    isLocalDiffeomorph_of_bijective_mfderiv hG'd fun t => (hG'or t).bijective
  have hexpl : IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ Circle.exp :=
    isLocalDiffeomorph_of_bijective_mfderiv contMDiff_circleExp fun t =>
      (TQFT.isOrientationPreserving_circleExp t).bijective
  have hΦl : IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ Φ := fun z => by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    exact (hexpl t).of_comp_right (hexp.symm ▸ hG'l t)
  refine ⟨hΦl.diffeomorphOfBijective hbij, fun z => ?_⟩
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  have hΦd : MDifferentiableAt (𝓡 1) (𝓡 1) Φ (Circle.exp t) :=
    (hΦl _).mdifferentiableAt (by simp)
  refine (TQFT.isOrientationPreserving_circleExp t).of_comp_right ?_
  have hcd : differential 𝓘(ℝ, ℝ) (𝓡 1) G' t =
      (differential (𝓡 1) (𝓡 1) Φ (Circle.exp t)).comp
        (differential 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t) := by
    rw [← hexp]
    exact mfderiv_comp t hΦd (contMDiff_circleExp.mdifferentiableAt one_ne_zero)
  have := hG'or t
  rw [hcd] at this
  have hpt : G' t = Φ (Circle.exp t) := (congr_fun hexp t).symm
  rw [hpt] at this
  exact this

end Canon
