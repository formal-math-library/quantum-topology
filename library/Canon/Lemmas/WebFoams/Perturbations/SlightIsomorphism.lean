/-
Parallel isomorphisms of bundles over an orbifold off a set of codimension two.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LineSections
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMapFields
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Dense
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.DenseMap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ExistsBundleMap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ExtendSection
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Recentre
import Canon.Lemmas.WebFoams.Perturbations.SlightMap

/-!
# Parallel isomorphisms off sets of codimension two in orbifolds

Let the complement of a set of regular points of an orbifold have codimension at least two.  If the
fibres of two bundles over these points are identified such that covariant derivatives correspond,
then the identification extends to an isomorphism of the bundles over the orbifold.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.exists_isCoveredLift_of_isSlight`: metric bundles.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_isBundleMap_of_isSlight`: bundles of quaternion
  algebras with connections.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter Function

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {D : Set X}

omit [I.Boundaryless] in
/-- Functions near a regular point are functions on the orbifold. -/
private theorem exists_comp_proj_eventuallyEq {V : Type*} [Zero V] (φ : Cover I X → V)
    {y : Cover I X} (hy : y ∈ regular) : ∃ f : X → V, f ∘ proj =ᶠ[𝓝 y] φ := by
  obtain ⟨e, he, hx, hxy⟩ := RegularPart.exists_isSheet (x := .below y hy) (u := y) rfl
  refine ⟨extend RegularPart.val (φ ∘ e) 0, ?_⟩
  filter_upwards [e.open_target.mem_nhds (hxy ▸ e.map_source hx)] with z hz
  have h1 : proj z = RegularPart.val (e.symm z) := by
    conv_lhs => rw [← e.right_inv hz]
    exact he _ (e.map_target hz)
  rw [comp_apply, h1, RegularPart.isOpenEmbedding_val.injective.extend_apply, comp_apply,
    e.right_inv hz]

namespace MetricBundle

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F F' : MetricBundle T V} {R : X → V ≃ₗᵢ[ℝ] V}

/-- Sections with given values at regular points. -/
private theorem exists_isSmooth_apply_eq [T2Space X] (F : MetricBundle T V) {y : Cover I X}
    (hy : y ∈ regular) (v : V) : ∃ f, F.IsSmooth f ∧ f (proj y) = v := by
  set k := T.cover.index y
  set φ : Cover I X → V := fun z => (F.cover.turn k z).symm (F.cover.turn k y v)
  obtain ⟨f, hf⟩ := exists_comp_proj_eventuallyEq φ hy
  obtain ⟨O, hO, hOo, hyO⟩ := eventually_nhds_iff.1
    (hf.and ((T.cover.isOpen_source k).mem_nhds (T.cover.mem_source_index y)))
  obtain ⟨g, hg, hgf⟩ := exists_isSmooth_eventuallyEq (F := F) (w := f) (isClosed_singleton)
    (isOpenMap_proj _ hOo) (singleton_subset_iff.2 (mem_image_of_mem proj hyO)) <| by
      rintro _ ⟨z, hz, rfl⟩
      refine isSmoothAt_proj.2 (InstantonKnot.MetricBundle.IsSmoothAt.congr_of_eventuallyEq
        ((InstantonKnot.MetricBundle.isSmoothAt_iff (hO z hz).2).2 ?_)
          (f := φ) (eventually_of_mem (hOo.mem_nhds hz) fun w hw => (hO w hw).1))
      exact (contMDiffAt_const (c := F.cover.turn k y v)).congr_of_eventuallyEq
        (.of_forall fun w => (F.cover.turn k w).apply_symm_apply _)
  refine ⟨g, hg, (hgf _ rfl).self_of_nhds.trans ((hO y hyO).1.trans ?_)⟩
  exact (F.cover.turn k y).symm_apply_apply v

/-- **Parallel isomorphisms** which are given off a set of codimension two. -/
theorem exists_isCoveredLift_of_isSlight [T2Space X]
    (hD : IsSlight I (proj ⁻¹' D : Set (Cover I X))ᶜ)
    (hr : (proj ⁻¹' D : Set (Cover I X)) ⊆ regular)
    (h : ∀ x ∈ D, ∀ f, F'.IsSmoothAt f x → F.IsSmoothAt (fun z => (R z).symm (f z)) x ∧
      ∀ i, F.deriv i (fun z => (R z).symm (f z)) x = (R x).symm (F'.deriv i f x)) :
    ∃ U W, (∀ x, F.IsCoveredLift F' (.refl X) U x (.refl (Cover I X)) W) ∧ EqOn U R D := by
  obtain ⟨W, hW, hWR⟩ := hD.exists_isCovered (F := F'.cover) (F' := F.cover)
    (U := fun y => R (proj y)) fun y hy φ hφ => by
      have hyD : proj y ∈ D := not_not.1 hy
      obtain ⟨f, hf⟩ := exists_comp_proj_eventuallyEq φ (hr hyD)
      have h1 : F'.IsSmoothAt f (proj y) := isSmoothAt_proj.2 (hφ.congr_of_eventuallyEq hf)
      obtain ⟨h2, h3⟩ := h _ hyD f h1
      have h4 : (fun z => (R (proj z)).symm (φ z)) =ᶠ[𝓝 y] (fun x => (R x).symm (f x)) ∘ proj :=
        hf.mono fun z hz => congrArg (R (proj z)).symm hz.symm
      refine ⟨(isSmoothAt_proj.1 h2).congr_of_eventuallyEq h4, fun i => ?_⟩
      rw [InstantonKnot.MetricBundle.deriv_congr_of_eventuallyEq h4, h2.isDiffAt.deriv_proj, h3,
        ← h1.isDiffAt.deriv_proj, InstantonKnot.MetricBundle.deriv_congr_of_eventuallyEq hf]
  have h1 {y z : Cover I X} (hy : y ∈ regular) (hyz : proj y = proj z) : W y = W z := by
    refine LinearIsometryEquiv.ext fun v => ?_
    obtain ⟨f, hf, hfy⟩ := F'.exists_isSmooth_apply_eq hy (W y v)
    obtain ⟨u, -, hu⟩ := exists_isSmooth_of_dense (F := F) hD.dense_compl
      (s := fun z => (W z).symm (f (proj z))) (InstantonKnot.MetricBundle.isSmooth_iff.2 fun z =>
        (hW.symm contMDiffOn_id).isSmoothAt contMDiffOn_id (mem_univ z)
          (InstantonKnot.MetricBundle.IsSmooth.isSmoothAt hf z)) fun w hw z hwz => by
          rw [hWR w hw, hWR z (by rwa [mem_compl_iff, mem_preimage, ← hwz]), hwz]
    have h2 := (congrFun hu y).symm.trans ((congrArg u hyz).trans (congrFun hu z))
    rw [hfy, ← hyz, hfy, LinearIsometryEquiv.symm_apply_apply] at h2
    exact ((W z).apply_symm_apply _).symm.trans (congrArg (W z) h2.symm)
  refine ⟨fun x => W (lift x), W, fun x =>
    { contMDiffOn := contMDiffOn_id
      contMDiffOn_symm := contMDiffOn_id
      lift_mem_source := mem_univ _
      apply_lift := rfl
      proj_mem_source := fun _ => mem_univ _
      proj_apply := fun _ => rfl
      mem_regular_iff := fun _ => Iff.rfl
      isCovered := hW
      apply_eq := fun {y} _ hy => ?_ }, fun x hx => ?_⟩
  · rcases hy with rfl | hy
    · rw [proj_lift]
    · exact h1 hy (proj_lift _).symm
  · refine (hWR _ (not_not.2 ?_)).trans (by rw [proj_lift])
    rwa [mem_preimage, proj_lift]

end MetricBundle

namespace QuaternionBundle

variable {F F' : QuaternionBundle T} {a b : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
  {R : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- **Parallel isomorphisms** which are given off a set of codimension two, for two connections. -/
theorem exists_isBundleMap_of_isSlight [T2Space X]
    (hD : IsSlight I (proj ⁻¹' D : Set (Cover I X))ᶜ)
    (hr : (proj ⁻¹' D : Set (Cover I X)) ⊆ regular) (ha : F.IsConnection a)
    (hb : F'.IsConnection b) (hR : ∀ x ∈ D, ∀ p q, R x (p * q) = R x p * R x q)
    (h : ∀ x ∈ D, ∀ f, F'.IsSmoothAt f x → F.IsSmoothAt (fun z => (R z).symm (f z)) x ∧
      ∀ i, F.covForm a (fun z => (R z).symm (f z)) x i = (R x).symm (F'.covForm b f x i)) :
    ∃ U c, F.IsBundleMap F' (.refl X) U 1 c ∧
      (∀ x, a x = InstantonKnot.formMap 1 (U x).symm (b x) + c x) ∧ EqOn U R D := by
  obtain ⟨U, W, hU, hUR⟩ := MetricBundle.exists_isCoveredLift_of_isSlight
    (F := (F.recentre ha.1).toMetricBundle) (F' := (F'.recentre hb.1).toMetricBundle) (R := R) hD hr
    fun x hx f hf => ⟨(h x hx f hf).1, fun i => by
      rw [deriv_recentre, deriv_recentre]
      exact (h x hx f hf).2 i⟩
  have hU' (x : X) : F.toMetricBundle.IsCoveredLift F'.toMetricBundle (.refl X) U x
      (.refl (Cover I X)) W := ⟨(hU x).toIsLift, (hU x).isCovered, (hU x).apply_eq⟩
  have hd : Dense (proj ⁻¹' D : Set (Cover I X)) := by simpa using hD.dense_compl
  have hmul (x : X) (p q : ℍ[ℝ]) : U x (p * q) = U x p * U x q :=
    map_mul_of_dense hd (fun x _ => ⟨_, _, hU' x⟩) (fun x _ hx => by rw [hUR hx]; exact hR x hx)
      (mem_univ x) p q
  obtain ⟨c, hc⟩ := exists_isBundleMap_of_derivMatrix (F := F') (F' := F) (B := 1)
    F.toMetricBundle.isIdentification_refl.toIsIdentification.isPositive hmul fun x _ =>
      ⟨_, _, hU' x, by
        refine T.cover.eq_of_sum_smul_frame_eq (x := lift x) fun i => ?_
        have h3 : ∑ j, (1 : Matrix (Fin n) (Fin n) ℝ) i j • T.cover.frame j (lift x) =
          T.cover.frame i (lift x) := by simp [Matrix.one_apply]
        exact (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum T.cover T.cover _ _ i).symm.trans
          ((congrArg (fun L : E →L[ℝ] E => L (T.cover.frame i (lift x))) mfderiv_id).trans h3.symm)⟩
  have hDo : IsOpen D := by
    rw [← image_preimage_eq D (isOpenQuotientMap_proj I X).surjective]
    exact isOpenMap_proj _ (isClosed_compl_iff.1 hD.isClosed)
  -- the two connections correspond over `D`
  have h1 {x : X} (hx : x ∈ D) : a x = InstantonKnot.formMap 1 (U x).symm (b x) + c x := by
    refine PiLp.ext fun i => sub_eq_zero.1 (InstantonKnot.QuaternionBundle.eq_zero_of_forall_lie
      ((congrArg₂ (· - ·) (ha.2 x i) ((hc.isConnection rfl hb).2 x i)).trans (sub_zero 0))
        fun v => ?_)
    have hUx : U =ᶠ[𝓝 x] R := eventually_of_mem (hDo.mem_nhds hx) hUR
    obtain ⟨f, hf, hfx⟩ : ∃ f, F'.IsSmooth f ∧ f x = U x v := by
      have h2 := F'.toMetricBundle.exists_isSmooth_apply_eq (y := lift x)
        (hr (by rwa [mem_preimage, proj_lift])) (U x v)
      rwa [proj_lift] at h2
    have h2 := (h x hx f (hf.isSmoothAt x)).2 i
    have h3 := hc.deriv_comp i (mem_univ x) (hf.isSmoothAt x).isDiffAt
    have h4 : (fun y => (R y).symm (f y)) =ᶠ[𝓝 x] fun y => (U y).symm (f y) :=
      hUx.mono fun y hy => congrArg (fun V : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] => V.symm (f y)) hy.symm
    have h5 (p q : ℍ[ℝ]) : (U x).symm (p * q) = (U x).symm p * (U x).symm q :=
      (U x).injective (by simp [hmul])
    have h6 : (InstantonKnot.formMap ((1 : X → Matrix (Fin n) (Fin n) ℝ) x)
        ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (b x)) i = (U x).symm (b x i) := by
      rw [InstantonKnot.formMap_apply_eq]
      simp [Matrix.one_apply]
    have h7 : F.deriv i (fun z => (R z).symm (f z)) x + ⁅a x i, v⁆ =
        (U x).symm (F'.deriv i f x) + ⁅(U x).symm (b x i), v⁆ := by
      have h8 : (R x).symm (f x) = v := by
        rw [← hUR hx, hfx, LinearIsometryEquiv.symm_apply_apply]
      have h9 : F.deriv i (fun z => (R z).symm (f z)) x + ⁅a x i, (R x).symm (f x)⁆ =
        (R x).symm (F'.deriv i f x + ⁅b x i, f x⁆) := h2
      rwa [h8, ← hUR hx, map_add, Ring.lie_def (b x i), map_sub, h5, h5, hfx,
        LinearIsometryEquiv.symm_apply_apply, ← Ring.lie_def] at h9
    have h8 : F.deriv i (fun z => (R z).symm (f z)) x =
        (U x).symm (F'.deriv i f x) - ⁅c x i, v⁆ := by
      have h9 : F.deriv i (fun z => (U z).symm (f z)) x = (U x).symm
        (∑ l, (1 : Matrix (Fin n) (Fin n) ℝ) i l • F'.deriv l f x) - ⁅c x i, (U x).symm (f x)⁆ := h3
      rw [MetricBundle.deriv_congr_of_eventuallyEq h4, h9, hfx,
        LinearIsometryEquiv.symm_apply_apply]
      simp [Matrix.one_apply]
    rw [h8] at h7
    have h9 : ⁅a x i - ((U x).symm (b x i) + c x i), v⁆ = 0 := by
      simp only [Ring.lie_def, sub_mul, mul_sub, add_mul, mul_add] at h7 ⊢
      rw [← sub_eq_zero.2 h7]
      abel
    refine Eq.trans ?_ h9
    exact congrArg (fun q => ⁅a x i - (q + c x i), v⁆) h6
  refine ⟨U, c, hc, fun x => ?_, hUR⟩
  have h2 := InstantonKnot.MetricBundle.IsSmooth.eq_of_dense ha.1 (hc.isConnection rfl hb).1 hd
    fun y hy => h1 hy
  have h3 := congrFun h2 (lift x)
  rwa [comp_apply, comp_apply, proj_lift] at h3

end QuaternionBundle

end FurtherProofs.Orbifold
