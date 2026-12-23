/-
A torus in a model whose group contains two commuting generators.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Riemannian.Geometrisation.Collapse.NonnegFundamentalGroup
import Canon.Lemmas.Riemannian.Geometrisation.LocalModels.CommutingTranslations
import Canon.Lemmas.Riemannian.Geometrisation.LocalModels.PlaneLattice
import Canon.Lemmas.Riemannian.Geometrisation.Proofs.TorusCoordinates
import Canon.Lemmas.Riemannian.Surgery.NonnegCurved.SmoothSplitting

/-!
# The torus of a flat model

A complete non-compact non-negatively curved three-manifold with `ℤ²` in its group, whose
compact pieces embed smoothly in a closed oriented manifold, is flat and has a collared torus
whose group has finite index; the group of the complement is finitely generated and virtually
abelian (`Geometrisation.exists_torus_of_flat_model`).  As the pieces are oriented, the deck
transformations preserve orientation, so those that keep a plane translate it.

## Main results

* `Geometrisation.contMDiff_isometryEquiv_euclidean`: metric Euclidean coordinates are smooth.
* `Geometrisation.det_linearPart_pos_of_comp_eq`: symmetries of a map to an oriented manifold.
* `Geometrisation.det_linearPart_pos_of_covering`: flat deck motions preserve orientation.
* `Geometrisation.exists_torus_of_flat_model`: the torus.
-/

noncomputable section

open Set Function Topology Bundle
open scoped Manifold ContDiff RealInnerProductSpace

namespace Geometrisation

open Riemannian.Coord (Space)

open Riemannian
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

/-- Euclidean coordinates of the distance of a Riemannian manifold are smooth with injective
differential. -/
theorem contMDiff_isometryEquiv_euclidean {Y : Type*} [MetricSpace Y] [ProperSpace Y]
    [ChartedSpace (Space 3) Y] [IsManifold (𝓡 3) ∞ Y]
    (h : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : Y => TangentSpace (𝓡 3) x))
    (hd : letI : RiemannianBundle (fun x : Y => TangentSpace (𝓡 3) x) := ⟨h.toRiemannianMetric⟩
      ∀ x y : Y, Manifold.riemannianEDist (𝓡 3) x y = ENNReal.ofReal (dist x y))
    (Φ : Y ≃ᵢ Space 3) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ Φ ∧ ∀ y, Injective (mfderiv (𝓡 3) (𝓡 3) Φ y) := by
  -- each unit vector gives a split real factor
  let P : Space 3 → Y → Y := fun u y => Φ.symm (Φ y - ⟪Φ y, u⟫ • u)
  have hsplit : ∀ u : Space 3, ‖u‖ = 1 →
      (∀ x y, dist x y ^ 2 = (⟪Φ x, u⟫ - ⟪Φ y, u⟫) ^ 2 + dist (P u x) (P u y) ^ 2) ∧
      ∀ x s, ∃ y, ⟪Φ y, u⟫ = s ∧ P u y = P u x := by
    intro u hu
    have huu : ⟪u, u⟫ = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
    refine ⟨fun x y => ?_, fun x s => ⟨Φ.symm (Φ x - ⟪Φ x, u⟫ • u + s • u), ?_, ?_⟩⟩
    · rw [← Φ.dist_eq x y, Φ.symm.dist_eq, dist_eq_norm, dist_eq_norm, ← inner_sub_left,
        show Φ x - ⟪Φ x, u⟫ • u - (Φ y - ⟪Φ y, u⟫ • u) =
          (Φ x - Φ y) - ⟪Φ x - Φ y, u⟫ • u by rw [inner_sub_left, sub_smul]; abel]
      set d := Φ x - Φ y
      rw [norm_sub_sq_real d (⟪d, u⟫ • u), real_inner_smul_right, norm_smul, hu,
        mul_one, Real.norm_eq_abs, sq_abs]
      ring
    · rw [Φ.apply_symm_apply, inner_add_left, inner_sub_left, real_inner_smul_left,
        real_inner_smul_left, huu]
      ring
    · simp only [P, Φ.apply_symm_apply, inner_add_left, inner_sub_left, real_inner_smul_left, huu]
      congr 1
      rw [mul_one, mul_one, sub_self, zero_add, add_sub_cancel_right]
  have hb : ∀ u : Space 3, ‖u‖ = 1 → ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => ⟪Φ y, u⟫ := fun u hu =>
    contMDiff_of_splitting h hd (hsplit u hu).1 (hsplit u hu).2
  have hsm : ContMDiff (𝓡 3) (𝓡 3) ∞ Φ := by
    have hcoord : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun y i => Φ y i := by
      refine contMDiff_pi_space.2 fun i => ?_
      have := hb (EuclideanSpace.single i 1) (by simp)
      simpa [EuclideanSpace.inner_single_right] using this
    exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.contMDiff.comp hcoord
  refine ⟨hsm, fun y => ?_⟩
  let D : Space 3 →L[ℝ] Space 3 := mfderiv (𝓡 3) (𝓡 3) Φ y
  show Injective D
  refine (LinearMap.injective_iff_surjective (f := D.toLinearMap)).2
    (LinearMap.range_eq_top.1 ?_)
  by_contra htop
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (mt Submodule.orthogonal_eq_bot_iff.1 htop)
  set u := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv0)]
  -- its coordinate would be critical at `y`
  set e := chartAt (Space 3) y
  have he : e ∈ atlas (Space 3) Y := chart_mem_atlas _ _
  have hye : y ∈ e.source := mem_chart_source _ _
  obtain ⟨-, T, hT1, hT, -⟩ := parallel_of_splitting h hd (hsplit u hu).1 (hsplit u hu).2 he
    (e.map_source hye)
  have hΦy : MDifferentiableAt (𝓡 3) (𝓡 3) Φ (e.symm (e y)) := hsm.mdifferentiableAt (by simp)
  have hes : MDifferentiableAt (𝓡 3) (𝓡 3) e.symm (e y) :=
    ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)).contMDiffAt
      (e.open_target.mem_nhds (e.map_source hye))).mdifferentiableAt (n := ∞) (by simp)
  have hDe : DifferentiableAt ℝ (Φ ∘ e.symm) (e y) :=
    mdifferentiableAt_iff_differentiableAt.1 (hΦy.comp (e y) hes)
  have h0 := hT T
  rw [hT1, show ((fun y => ⟪Φ y, u⟫) ∘ e.symm) = fun z => ⟪(Φ ∘ e.symm) z, u⟫ from rfl,
    fderiv_inner_apply ℝ hDe (differentiableAt_const u), fderiv_fun_const, Pi.zero_apply,
    show (0 : Space 3 →L[ℝ] Space 3) T = 0 from rfl, inner_zero_right, zero_add] at h0
  have hTD : fderiv ℝ (Φ ∘ e.symm) (e y) T ∈ LinearMap.range D.toLinearMap := by
    rw [← mfderiv_eq_fderiv, mfderiv_comp (e y) hΦy hes]
    refine ⟨mfderiv (𝓡 3) (𝓡 3) e.symm (e y) T, ?_⟩
    show mfderiv (𝓡 3) (𝓡 3) Φ y _ = mfderiv (𝓡 3) (𝓡 3) Φ (e.symm (e y)) _
    rw [e.left_inv hye]
    rfl
  rw [real_inner_smul_right, (Submodule.mem_orthogonal _ _).1 hv _ hTD, mul_zero] at h0
  exact one_ne_zero h0

/-- A symmetry of a map into an oriented manifold preserves orientation, if a connected set on
which the map is an immersion contains a point and its image. -/
theorem det_linearPart_pos_of_comp_eq {M : Type*} [TopologicalSpace M] [ChartedSpace (Space 3) M]
    [IsManifold (𝓡 3) 1 M] (o : Manifold.Orientation (𝓡 3) M) {ψ : Space 3 → M}
    {T : Space 3 ≃ᵢ Space 3} (hψT : ∀ x, ψ (T x) = ψ x) {S : Set (Space 3)} (hS : IsPreconnected S)
    {x : Space 3} (hx : x ∈ S)
    (hTx : T x ∈ S) (hs : ∀ z ∈ S, ContMDiffAt (𝓡 3) (𝓡 3) 1 ψ z)
    (hbij : ∀ z ∈ S, Bijective (mfderiv (𝓡 3) (𝓡 3) ψ z)) :
    0 < LinearMap.det (T.toRealLinearIsometryEquiv.toLinearEquiv : Space 3 →ₗ[ℝ] Space 3) := by
  set L := T.toRealLinearIsometryEquiv
  refine lt_of_le_of_ne (le_of_not_gt fun hneg => ?_)
    (LinearEquiv.isUnit_det' L.toLinearEquiv).ne_zero.symm
  let oV : _root_.Orientation ℝ (Space 3) (Fin (Module.finrank ℝ (Space 3))) :=
    ((stdOrthonormalBasis ℝ (Space 3)).toBasis).orientation
  set std := Manifold.Orientation.ofModel (𝓡 3) oV
  have hTd : HasFDerivAt T (L.toContinuousLinearEquiv : Space 3 →L[ℝ] Space 3) x := by
    have hT : (T : Space 3 → Space 3) = fun z => L z + T 0 := funext fun z => by simp [L]
    rw [hT]
    exact (L.toContinuousLinearEquiv.hasFDerivAt).add_const (T 0)
  have hT : std.PreservesAt (-std) T x := by
    refine ⟨L.toLinearEquiv, fun v => ?_, ?_⟩
    · rw [mfderiv_eq_fderiv, hTd.fderiv]
      rfl
    · exact (Manifold.Orientation.reindex_finCongr_self _ _).trans
        ((_root_.Orientation.map_eq_neg_iff_det_neg oV L.toLinearEquiv (by simp)).2 hneg)
  have key : ∀ o' : Manifold.Orientation (𝓡 3) M, std.PreservesAt o' ψ x → False := fun o' h₀ => by
    have h1 := (h₀.of_isPreconnected hS hs hbij hx hTx).neg
    have h2 := Manifold.Orientation.PreservesAt.comp h1 hT
      ((hs _ hTx).mdifferentiableAt one_ne_zero) hTd.differentiableAt.mdifferentiableAt
    rw [show ψ ∘ T = ψ from funext hψT] at h2
    exact h₀.not_neg h2
  rcases Manifold.Orientation.preservesAt_or_neg std o (hbij x hx) with h | h
  exacts [key o h, key _ h]

/-- **Orientation.**  In a flat covering of a manifold whose compact pieces embed smoothly in an
oriented manifold the motions over the identity preserve orientation. -/
theorem det_linearPart_pos_of_covering {Y : Type*} [MetricSpace Y] [ProperSpace Y]
    [ChartedSpace (Space 3) Y] [IsManifold (𝓡 3) ∞ Y]
    (h : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : Y => TangentSpace (𝓡 3) x))
    (hd : letI : RiemannianBundle (fun x : Y => TangentSpace (𝓡 3) x) := ⟨h.toRiemannianMetric⟩
      ∀ x y : Y, Manifold.riemannianEDist (𝓡 3) x y = ENNReal.ofReal (dist x y))
    {H : Type*} [TopologicalSpace H] [ChartedSpace (Space 3) H] [IsManifold (𝓡 3) ∞ H]
    {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : H => TangentSpace (𝓡 3) x)}
    {q : Y → H} (hqs : ContMDiff (𝓡 3) (𝓡 3) ∞ q)
    (hh : ∀ x v w, h.inner x v w =
      g.inner (q x) (mfderiv (𝓡 3) (𝓡 3) q x v) (mfderiv (𝓡 3) (𝓡 3) q x w))
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M)
    (hemb : ∀ K : Set H, IsCompact K → ∃ e : OpenPartialHomeomorph H M, K ⊆ e.source ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ e e.source ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ e.symm e.target)
    (Φ : Y ≃ᵢ Space 3) {T : Space 3 ≃ᵢ Space 3} (hT : ∀ x, q (Φ.symm (T x)) = q (Φ.symm x)) :
    0 < LinearMap.det (T.toRealLinearIsometryEquiv.toLinearEquiv : Space 3 →ₗ[ℝ] Space 3) := by
  obtain ⟨hΦs, hΦd⟩ := contMDiff_isometryEquiv_euclidean h hd Φ
  -- the developing map to the quotient
  have hdev : ∀ z, ContMDiffAt (𝓡 3) (𝓡 3) ∞ (q ∘ Φ.symm) z ∧
      Injective (mfderiv (𝓡 3) (𝓡 3) (q ∘ Φ.symm) z) := by
    intro z
    obtain ⟨y, rfl⟩ := Φ.surjective z
    obtain ⟨D, hD, hDΦ⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
      BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall fun w => hΦs w)
      (⟨hΦd y, (LinearMap.injective_iff_surjective
        (f := (show Space 3 →L[ℝ] Space 3 from mfderiv (𝓡 3) (𝓡 3) Φ y).toLinearMap)).1 (hΦd y)⟩)
    have hev : (Φ.symm : Space 3 → Y) =ᶠ[𝓝 (Φ y)] D.symm := by
      filter_upwards [D.open_target.mem_nhds (hDΦ hD ▸ D.map_source hD)] with w hw
      apply Φ.injective
      rw [Φ.apply_symm_apply]
      exact (D.right_inv hw).symm.trans (hDΦ (D.map_target hw)).symm
    have hsymm : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (Φ.symm : Space 3 → Y) (Φ y) :=
      (D.contMDiffOn_invFun.contMDiffAt
        (D.open_target.mem_nhds (hDΦ hD ▸ D.map_source hD))).congr_of_eventuallyEq hev
    have hq' := hqs.contMDiffAt (x := Φ.symm (Φ y))
    refine ⟨hq'.comp (Φ y) hsymm, ?_⟩
    rw [mfderiv_comp _ (hq'.mdifferentiableAt (by simp)) (hsymm.mdifferentiableAt (by simp))]
    show Injective (mfderiv (𝓡 3) (𝓡 3) q (Φ.symm (Φ y)) ∘ mfderiv (𝓡 3) (𝓡 3) Φ.symm (Φ y))
    refine Injective.comp ((injective_iff_map_eq_zero _).2 fun w hw => ?_) fun w w' hww => ?_
    · by_contra hne
      have := h.pos _ w hne
      rw [hh, hw, map_zero] at this
      exact (lt_irrefl 0) this
    · have hid : mfderiv (𝓡 3) (𝓡 3) (Φ ∘ Φ.symm) (Φ y) =
          (mfderiv (𝓡 3) (𝓡 3) Φ (Φ.symm (Φ y))).comp
            (mfderiv (𝓡 3) (𝓡 3) Φ.symm (Φ y)) :=
        mfderiv_comp _ (hΦs.mdifferentiableAt (by simp)) (hsymm.mdifferentiableAt (by simp))
      rw [show (Φ ∘ Φ.symm : Space 3 → Space 3) = id from funext Φ.apply_symm_apply,
        mfderiv_id] at hid
      have h1 := congrArg (fun L => L w) hid
      have h2 := congrArg (fun L => L w') hid
      exact h1.trans ((congrArg _ hww).trans h2.symm)
  set S := segment ℝ (0 : Space 3) (T 0)
  have hc : Continuous (q ∘ Φ.symm) := hqs.continuous.comp Φ.symm.continuous
  have hSc : IsCompact S := by
    show IsCompact (segment ℝ (0 : Space 3) (T 0))
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image (AffineMap.lineMap_continuous)
  obtain ⟨e, hKe, hes, hes'⟩ := hemb _ (hSc.image hc)
  have hsrc : ∀ z ∈ S, e.source ∈ 𝓝 ((q ∘ Φ.symm) z) := fun z hz =>
    e.open_source.mem_nhds (hKe (mem_image_of_mem _ hz))
  refine det_linearPart_pos_of_comp_eq o (ψ := e ∘ q ∘ Φ.symm) (fun z => ?_)
    (convex_segment _ _).isPreconnected (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
    (fun z hz => ((hes.contMDiffAt (hsrc z hz)).comp z (hdev z).1).of_le (by simp)) fun z hz => ?_
  · exact congrArg e (hT z)
  · have heb : Bijective (mfderiv (𝓡 3) (𝓡 3) e (q (Φ.symm z))) :=
      OpenPartialHomeomorph.MDifferentiable.mfderiv_bijective
        ⟨hes.mdifferentiableOn (by simp), hes'.mdifferentiableOn (by simp)⟩
        (hKe (mem_image_of_mem _ hz))
    rw [mfderiv_comp z ((hes.contMDiffAt (hsrc z hz)).mdifferentiableAt (by simp))
      ((hdev z).1.mdifferentiableAt (by simp))]
    exact heb.comp ⟨(hdev z).2, (LinearMap.injective_iff_surjective
      (f := (show Space 3 →L[ℝ] Space 3 from mfderiv (𝓡 3) (𝓡 3) (q ∘ Φ.symm) z).toLinearMap)).1
        (hdev z).2⟩

/-- **The torus of a flat model.** -/
theorem exists_torus_of_flat_model {H : Type} [TopologicalSpace H] [T2Space H] [ConnectedSpace H]
    [NoncompactSpace H] [ChartedSpace (Space 3) H] [IsManifold (𝓡 3) ∞ H]
    (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : H => TangentSpace (𝓡 3) x))
    (hg : IsComplete g)
    (hK : ∀ e ∈ atlas (Space 3) H, ∀ y ∈ e.target, ∀ u v : Space 3, LinearIndependent ℝ ![u, v] →
      0 ≤ sectionalCurvature (chartMetric g.inner e) y u v)
    {x : H} {f : Multiplicative (ℤ × ℤ) →* FundamentalGroup H x} (hf : Injective f)
    {M : Type} [TopologicalSpace M] [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M)
    (hemb : ∀ K : Set H, IsCompact K → ∃ e : OpenPartialHomeomorph H M, K ⊆ e.source ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ e e.source ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ e.symm e.target) :
    ∃ (e : Canon.Torus × ℝ → H) (he : IsOpenEmbedding e),
      (∀ a, (FundamentalGroup.map (⟨fun t => e (t, 0), he.continuous.comp (by fun_prop)⟩ :
        C(Canon.Torus, H)) a).range.FiniteIndex) ∧
      ∀ z : ↥(range fun t => e (t, 0))ᶜ,
        Group.FG (FundamentalGroup ↥(range fun t => e (t, 0))ᶜ z) ∧
        ∃ A : Subgroup (FundamentalGroup ↥(range fun t => e (t, 0))ᶜ z), A.FiniteIndex ∧
          ∀ a ∈ A, ∀ b ∈ A, a * b = b * a := by
  obtain ⟨Y, _, _, _, h, q, _, _, hqs, hq, _, hh, hd⟩ := exists_simplyConnected_cover_metric g hg
  have hY := isNonnegCurved_of_sectionalCurvature_nonneg h hd fun e he z hz u v huv =>
    le_sectionalCurvature_comap hqs hh hK he hz huv
  obtain ⟨y₀, hy₀⟩ := hq.surjective x
  let φ : FundamentalGroup H x ≃* Port.deckTransformations q :=
    (hq.fundamentalGroupEquiv ⟨y₀, hy₀⟩).trans (MulEquiv.inv' _).symm
  -- not cocompact, as the quotient is not compact
  have hnc : ∀ (y₁ : Y) (R : ℝ), ∃ y : Y,
      ∀ k : Port.deckTransformations q, R < dist (k • y₁) y := by
    intro y₁ R
    by_contra hcon
    push Not at hcon
    refine (not_compactSpace_iff.2 ‹NoncompactSpace H›) ⟨?_⟩
    have : univ ⊆ q '' Metric.closedBall y₁ R := fun z _ => by
      obtain ⟨y, rfl⟩ := hq.surjective z
      obtain ⟨k, hk⟩ := hcon y
      exact ⟨k⁻¹ • y, Metric.mem_closedBall.2 (by
        rw [← dist_smul k, smul_inv_smul, dist_comm]; exact hk), hq.map_smul _⟩
    rw [← Subset.antisymm (subset_univ _) this]
    exact (isCompact_closedBall y₁ R).image hqs.continuous
  obtain ⟨Φ, u, v, ka, kb, hli, hka, hkb⟩ :=
    _root_.LocalModels.exists_translations_of_two_generators hY y₀
      (_root_.LocalModels.finite_setOf_dist_smul_le hq y₀)
      (f := φ.toMonoidHom.comp f) (φ.injective.comp hf)
  let ψ : Port.deckTransformations q →* (Space 3 ≃ᵢ Space 3) := MonoidHom.mk'
    (fun k => Φ.symm.trans ((IsometryEquiv.constSMul k).trans Φ))
    fun k k' => IsometryEquiv.ext fun z => by simp [mul_smul]
  have hψ : ∀ k y, ψ k (Φ y) = Φ (k • y) := fun k y => by simp [ψ]
  have hdet : ∀ k, 0 < LinearMap.det
      ((ψ k).toRealLinearIsometryEquiv.toLinearEquiv : Space 3 →ₗ[ℝ] Space 3) := fun k =>
    det_linearPart_pos_of_covering h hd hqs hh o hemb Φ fun z => by
      obtain ⟨y, rfl⟩ := Φ.surjective z
      rw [hψ, Φ.symm_apply_apply, Φ.symm_apply_apply, hq.map_smul]
  have := hq.isCancelSMul
  have hdist : ∀ k z, dist (ψ k (0 : Space 3)) z = dist (k • Φ.symm 0) (Φ.symm z) := fun k z => by
    rw [← Φ.dist_eq (k • Φ.symm 0), ← hψ, Φ.apply_symm_apply, Φ.apply_symm_apply]
  obtain ⟨Ψ, hd', hint⟩ := _root_.LocalModels.exists_coordinates_of_translations ψ
    (fun R => (_root_.LocalModels.finite_setOf_dist_smul_le hq (Φ.symm 0) R).subset fun k hk =>
      show _ ≤ R from (hdist k 0) ▸ hk)
    (fun R => by
      obtain ⟨y, hy⟩ := hnc (Φ.symm 0) R
      exact ⟨Φ y, fun k => by rw [hdist, Φ.symm_apply_apply]; exact hy k⟩)
    (fun k z hz => by
      obtain ⟨y, rfl⟩ := Φ.surjective z
      rw [hψ] at hz
      exact IsCancelSMul.right_cancel k 1 y ((Φ.injective hz).trans (one_smul _ y).symm))
    hdet hli (a := ka) (b := kb)
    (fun z => by obtain ⟨y, rfl⟩ := Φ.surjective z; rw [hψ, hka])
    (fun z => by obtain ⟨y, rfl⟩ := Φ.surjective z; rw [hψ, hkb])
  obtain ⟨e, he, htorus, hcompl⟩ := exists_torus_of_coordinates hq
    (Φ.toHomeomorph.trans Ψ)
    (fun k => (hd' k).imp
      (fun ⟨i, j, hij⟩ => ⟨i, j, fun y => by simpa [hψ] using hij (Φ y)⟩)
      fun hk y => by simpa [hψ] using hk (Φ y))
    (fun i j => (hint i j).imp fun k hk y => by simpa [hψ] using hk (Φ y))
  refine ⟨e, he, htorus, fun z => ?_⟩
  obtain ⟨hinj, hfi⟩ := hcompl z
  obtain ⟨hfg, A, hA, hAc⟩ := exists_abelian_finiteIndex_of_sectionalCurvature_nonneg g hg hK
    (z : H)
  let j := FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ :
    C(↥(range fun t => e (t, 0))ᶜ, H)) z
  have : Group.FG (FundamentalGroup H (z : H)) := hfg
  have : j.range.FiniteIndex := hfi
  have : Group.FG j.range := Subgroup.fg_of_index_ne_zero j.range
  refine ⟨Group.fg_of_surjective (f := (MonoidHom.ofInjective (f := j) hinj).symm.toMonoidHom)
    (MulEquiv.surjective _), A.comap j, ⟨?_⟩,
    fun a ha b hb => hinj (by rw [map_mul, map_mul]; exact hAc _ ha _ hb)⟩
  rw [Subgroup.index_comap]
  exact fun h0 => hA.index_ne_zero (Subgroup.index_eq_zero_of_relIndex_eq_zero h0)

end Geometrisation
