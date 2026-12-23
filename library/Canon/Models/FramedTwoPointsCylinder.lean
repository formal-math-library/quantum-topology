import Canon.Models.FramedTwoPoints
import Mathlib.Geometry.Manifold.Riemannian.Basic

noncomputable section

namespace FramedTwoPoints

open Set Topology Manifold
open scoped Manifold ContDiff

local notation "𝓑₀" => ModelWithCorners.prod (𝓡 0) (𝓡∂ 1)

/-- The tangent model of the cylinder, `ℝ⁰ × ℝ¹`.
See more: Daniel S. Freed, The cobordism hypothesis, pdf p. 6, prose, unnumbered.
-/
abbrev ECyl : Type := EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1)

/-- The cylinder `(pt ⊔ pt) × [0, 1]`.
See more: Daniel S. Freed, The cobordism hypothesis, pdf p. 6, prose, unnumbered.
-/
abbrev Cyl : Type := Carrier × unitInterval

/-- The trivial summand of the framed bundle of the cylinder (of rank `1 - dim = 0`).
See more: Daniel S. Freed, The cobordism hypothesis, pdf p. 6, prose, unnumbered.
-/
abbrev KCyl : Type := EuclideanSpace ℝ (Fin (1 - Module.finrank ℝ ECyl))

/-- The unit vector `e` of `ℝ¹`.
See more: Daniel S. Freed, The cobordism hypothesis, pdf p. 6, prose, unnumbered.
-/
def unitE : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ => 1

/-- The orientation of the preferred chart of `[0, 1]` at `t`: `1` for the left chart (`t < 1`),
`-1` for the right chart (`t = 1`).
See more: Daniel S. Freed, The cobordism hypothesis, pdf p. 6, prose, unnumbered.
-/
def sgn (t : unitInterval) : ℝ := if (t : ℝ) < 1 then 1 else -1

/-- `sgn t` is a sign.
See more: Daniel S. Freed, The cobordism hypothesis, pdf p. 6, prose, unnumbered.
-/
theorem sgn_mul_self (t : unitInterval) : sgn t * sgn t = 1 := by
  unfold sgn
  split_ifs <;> norm_num

/-- The chart of the interval at `0` is the left one.
See more: Daniel S. Freed, The cobordism hypothesis, pdf p. 6, prose, unnumbered.
-/
theorem sgn_zero : sgn 0 = 1 := by simp [sgn]

/-- The chart of the interval at `1` is the right one.
See more: Daniel S. Freed, The cobordism hypothesis, pdf p. 6, prose, unnumbered.
-/
theorem sgn_one : sgn 1 = -1 := by simp [sgn]

/-- The fibre map `(u, w) ↦ (u, (c * sgn t) • w)` of `ℝ⁰ × ℝ¹`.
See more: Daniel S. Freed, The cobordism hypothesis, pdf p. 6, prose, unnumbered.
-/
def flipL (c : ℝ) (t : unitInterval) : ECyl →L[ℝ] ECyl :=
  (ContinuousLinearMap.id ℝ _).prodMap ((c * sgn t) • ContinuousLinearMap.id ℝ _)

/-- The value of `flipL`.
See more: Daniel S. Freed, The cobordism hypothesis, pdf p. 6, prose, unnumbered.
-/
theorem flipL_apply (c : ℝ) (t : unitInterval) (e : ECyl) :
    flipL c t e = (e.1, (c * sgn t) • e.2) := rfl

/-- `flipL c⁻¹ t` undoes `flipL c t`.
See more: Daniel S. Freed, The cobordism hypothesis, pdf p. 6, prose, unnumbered.
-/
theorem flipL_inv_flipL {c : ℝ} (hc : c ≠ 0) (t : unitInterval) (e : ECyl) :
    flipL c⁻¹ t (flipL c t e) = e := by
  rw [flipL_apply, flipL_apply, smul_smul, mul_mul_mul_comm, inv_mul_cancel₀ hc, sgn_mul_self,
    one_mul, one_smul]

/-- `flipL c t` undoes `flipL c⁻¹ t`.
See more: Daniel S. Freed, The cobordism hypothesis, pdf p. 6, prose, unnumbered.
-/
theorem flipL_flipL_inv {c : ℝ} (hc : c ≠ 0) (t : unitInterval) (e : ECyl) :
    flipL c t (flipL c⁻¹ t e) = e := by
  rw [flipL_apply, flipL_apply, smul_smul, mul_mul_mul_comm, mul_inv_cancel₀ hc, sgn_mul_self,
    one_mul, one_smul]

/-- The changes of the preferred charts of the interval have derivative `±1`.
See more: Daniel S. Freed, The cobordism hypothesis, pdf p. 6, prose, unnumbered.
-/
theorem tangentCoordChange_unitInterval (t₀ t : unitInterval)
    (ht : t ∈ (chartAt (EuclideanHalfSpace 1) t₀).source) :
    tangentCoordChange (𝓡∂ 1) t t₀ t =
      (sgn t₀ * sgn t) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
  by_cases h₀ : (t₀:ℝ) < 1
  · have h : (t:ℝ) < 1 := by
      rw [Icc_chartedSpaceChartAt_of_le_top h₀] at ht
      exact ht
    have hc : extChartAt (𝓡∂ 1) t₀ = extChartAt (𝓡∂ 1) t := by
      simp only [extChartAt, Icc_chartedSpaceChartAt_of_le_top h₀,
        Icc_chartedSpaceChartAt_of_le_top h]
    rw [tangentCoordChange_def, hc, ← tangentCoordChange_def]
    ext1 v
    rw [tangentCoordChange_self (mem_extChartAt_source t)]
    simp [sgn, h₀, h]
  · by_cases h : (t:ℝ) < 1
    · rw [tangentCoordChange_def]
      have e1 : extChartAt (𝓡∂ 1) t₀ = (IccRightChart 0 1).extend (𝓡∂ 1) := by
        simp only [extChartAt, Icc_chartedSpaceChartAt_of_top_le (not_lt.mp h₀)]
      have e2 : extChartAt (𝓡∂ 1) t = (IccLeftChart 0 1).extend (𝓡∂ 1) := by
        simp only [extChartAt, Icc_chartedSpaceChartAt_of_le_top h]
      rw [e1, e2]
      set p : EuclideanSpace ℝ (Fin 1) := (IccLeftChart 0 1).extend (𝓡∂ 1) t with hp
      set c : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => (1:ℝ)) with hc
      have hp0 : p 0 < 1 := by
        simpa [hp, IccLeftChart, modelWithCornersEuclideanHalfSpace] using h
      have hG : HasFDerivWithinAt (fun z : EuclideanSpace ℝ (Fin 1) => c - z)
          (-(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))) (range (𝓡∂ 1)) p :=
        (hasFDerivWithinAt_id p _).const_sub c
      have hU : UniqueDiffWithinAt ℝ (range (𝓡∂ 1)) p := by
        rw [hp]
        exact ModelWithCorners.uniqueDiffWithinAt_image _
      have hEq : ((IccRightChart 0 1).extend (𝓡∂ 1) ∘ ((IccLeftChart 0 1).extend (𝓡∂ 1)).symm)
          =ᶠ[𝓝[range (𝓡∂ 1)] p] (fun z : EuclideanSpace ℝ (Fin 1) => c - z) := by
        have hopen : IsOpen {z : EuclideanSpace ℝ (Fin 1) | z 0 < 1} :=
          isOpen_lt (by fun_prop) continuous_const
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hp0)]
          with z hz1 hz2
        rw [range_modelWithCornersEuclideanHalfSpace] at hz1
        have hz1' : 0 ≤ z 0 := hz1
        have hz2' : z 0 < 1 := hz2
        ext i
        rw [Subsingleton.elim i 0]
        simp [IccLeftChart, IccRightChart, modelWithCornersEuclideanHalfSpace, hc, hz1',
          hz2'.le]
      have hpm : p ∈ range (𝓡∂ 1) := by rw [hp]; exact mem_range_self _
      rw [(hG.congr_of_eventuallyEq hEq (hEq.self_of_nhdsWithin hpm)).fderivWithin hU]
      have hs : sgn t₀ * sgn t = -1 := by simp [sgn, h₀, h]
      rw [hs]
      ext1 v
      simp
    · have hc : extChartAt (𝓡∂ 1) t₀ = extChartAt (𝓡∂ 1) t := by
        simp only [extChartAt, Icc_chartedSpaceChartAt_of_top_le (not_lt.mp h₀),
          Icc_chartedSpaceChartAt_of_top_le (not_lt.mp h)]
      rw [tangentCoordChange_def, hc, ← tangentCoordChange_def]
      ext1 v
      rw [tangentCoordChange_self (mem_extChartAt_source t)]
      simp [sgn, h₀, h]

section GeneralProd

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  [IsManifold J 1 N]

/-- The change of the preferred charts of a product is the product of the changes of charts.
See more: Daniel S. Freed, The cobordism hypothesis, pdf p. 6, prose, unnumbered.
-/
theorem tangentCoordChange_prod (x₀ x : M × N)
    (h1 : x.1 ∈ (chartAt H x₀.1).source) (h2 : x.2 ∈ (chartAt G x₀.2).source) :
    tangentCoordChange (I.prod J) x x₀ x =
      (tangentCoordChange I x.1 x₀.1 x.1).prodMap (tangentCoordChange J x.2 x₀.2 x.2) := by
  have hA := hasFDerivWithinAt_tangentCoordChange (I := I) (x := x.1) (y := x₀.1) (z := x.1)
    ⟨mem_extChartAt_source x.1, by rwa [extChartAt_source]⟩
  have hB := hasFDerivWithinAt_tangentCoordChange (I := J) (x := x.2) (y := x₀.2) (z := x.2)
    ⟨mem_extChartAt_source x.2, by rwa [extChartAt_source]⟩
  rw [tangentCoordChange_def]
  have hU : UniqueDiffWithinAt ℝ (range (I.prod J)) (extChartAt (I.prod J) x x) :=
    (I.prod J).uniqueDiffWithinAt_image
  refine HasFDerivWithinAt.fderivWithin ?_ hU
  rw [ModelWithCorners.range_prod]
  have hf : (extChartAt (I.prod J) x₀ ∘ (extChartAt (I.prod J) x).symm) =
      Prod.map (extChartAt I x₀.1 ∘ (extChartAt I x.1).symm)
        (extChartAt J x₀.2 ∘ (extChartAt J x.2).symm) := by
    rw [extChartAt_prod, extChartAt_prod]
    rfl
  rw [hf]
  have hp : extChartAt (I.prod J) x x = (extChartAt I x.1 x.1, extChartAt J x.2 x.2) := by
    rw [extChartAt_prod]
    rfl
  rw [hp]
  exact HasFDerivWithinAt.prodMap _ (hA.mono (Set.fst_image_prod_subset _ _))
    (hB.mono (Set.snd_image_prod_subset _ _))

end GeneralProd

/-- In the tangent trivialization of the cylinder at `z`, the time coordinate of a tangent vector
at `x` is multiplied by `sgn z * sgn x`.
See more: Daniel S. Freed, The cobordism hypothesis, pdf p. 6, prose, unnumbered.
-/
theorem snd_trivializationAt (z : Cyl) (q : TangentBundle 𝓑₀ Cyl)
    (hq : q.1 ∈ (trivializationAt ECyl (TangentSpace 𝓑₀) z).baseSet) :
    ((trivializationAt ECyl (TangentSpace 𝓑₀) z q).2 : ECyl).2 =
      (sgn z.2 * sgn q.1.2) • (q.2 : ECyl).2 := by
  rw [TangentBundle.trivializationAt_baseSet, prodChartedSpace_chartAt,
    OpenPartialHomeomorph.prod_source] at hq
  have h := tangentCoordChange_prod (I := 𝓡 0) (J := 𝓡∂ 1) z q.1 hq.1 hq.2
  rw [tangentCoordChange_unitInterval z.2 q.1.2 hq.2] at h
  have h' : (trivializationAt ECyl (TangentSpace 𝓑₀) z q).2 =
      tangentCoordChange 𝓑₀ q.1 z q.1 q.2 := rfl
  rw [h', h]
  rfl

/-- The fibre map `flipL c` over the tangent bundle of the cylinder is continuous.
See more: Daniel S. Freed, The cobordism hypothesis, pdf p. 6, prose, unnumbered.
-/
theorem continuous_flipL (c : ℝ) :
    Continuous fun q : TangentBundle 𝓑₀ Cyl => flipL c q.1.2 q.2 := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  set T := trivializationAt ECyl (TangentSpace 𝓑₀) z.1 with hT
  have hz : z ∈ T.source := FiberBundle.mem_trivializationAt_proj_source
  have hc : ContinuousAt (fun q => flipL c z.1.2 (T q).2) z :=
    (flipL c z.1.2).continuous.continuousAt.comp
      (continuous_snd.continuousAt.comp (T.toOpenPartialHomeomorph.continuousAt hz))
  refine hc.congr ?_
  filter_upwards [T.open_source.mem_nhds hz] with q hq
  have hb : q.1 ∈ T.baseSet := T.mem_source.1 hq
  refine Prod.ext (Subsingleton.elim _ _) ?_
  simp only [flipL_apply]
  rw [hT, snd_trivializationAt z.1 q hb, smul_smul]
  congr 1
  linear_combination (c * sgn q.1.2) * sgn_mul_self z.1.2

/-- The map `(x, e) ↦ (x, flipL c x e)` into the tangent bundle of the cylinder is continuous.
See more: Daniel S. Freed, The cobordism hypothesis, pdf p. 6, prose, unnumbered.
-/
theorem continuous_mk_flipL (c : ℝ) :
    Continuous fun q : Cyl × ECyl => (⟨q.1, flipL c q.1.2 q.2⟩ : TangentBundle 𝓑₀ Cyl) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  set T := trivializationAt ECyl (TangentSpace 𝓑₀) p.1 with hT
  have hp : (p.1, flipL c p.1.2 p.2) ∈ T.target := by
    rw [T.mem_target]
    exact FiberBundle.mem_baseSet_trivializationAt' p.1
  have hk : ContinuousAt (fun q : Cyl × ECyl =>
      T.toOpenPartialHomeomorph.symm (q.1, flipL c p.1.2 q.2)) p := by
    have hin : ContinuousAt (fun q : Cyl × ECyl => (q.1, flipL c p.1.2 q.2)) p :=
      (continuous_fst.prodMk ((flipL c p.1.2).continuous.comp continuous_snd)).continuousAt
    exact ContinuousAt.comp (f := fun q : Cyl × ECyl => (q.1, flipL c p.1.2 q.2))
      (T.toOpenPartialHomeomorph.continuousAt_symm hp) hin
  refine hk.congr ?_
  have hbase : T.baseSet ∈ 𝓝 p.1 := T.open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt' p.1)
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds hbase] with q hq
  have hs : (⟨q.1, flipL c q.1.2 q.2⟩ : TangentBundle 𝓑₀ Cyl) ∈ T.source := T.mem_source.2 hq
  have hval : T ⟨q.1, flipL c q.1.2 q.2⟩ = (q.1, flipL c p.1.2 q.2) := by
    refine Prod.ext rfl (Prod.ext (Subsingleton.elim _ _) ?_)
    rw [hT, snd_trivializationAt p.1 ⟨q.1, flipL c q.1.2 q.2⟩ hq]
    simp only [flipL_apply, smul_smul]
    congr 1
    linear_combination (c * sgn p.1.2) * sgn_mul_self q.1.2
  rw [← hval]
  exact T.toOpenPartialHomeomorph.left_inv hs

local notation "TotCyl" => Bundle.TotalSpace (KCyl × ECyl)
  (Bundle.Trivial Cyl KCyl ×ᵇ TangentSpace 𝓑₀ (M := Cyl))

/-- The trivialization `⟨x, (k, v)⟩ ↦ (x, (k, flipL c x v))` of `(0) ⊕ T((pt ⊔ pt) × [0, 1])`,
a homeomorphism.
See more: Daniel S. Freed, The cobordism hypothesis, pdf p. 6, prose, unnumbered.
-/
def cylHomeomorph {c : ℝ} (hc : c ≠ 0) : TotCyl ≃ₜ Cyl × (KCyl × ECyl) where
  toFun p := (p.proj, ((show KCyl from p.2.1), flipL c p.proj.2 p.2.2))
  invFun q := ⟨q.1, (q.2.1, flipL c⁻¹ q.1.2 q.2.2)⟩
  left_inv p := by
    obtain ⟨b, k, v⟩ := p
    exact congrArg (fun w => (⟨b, (k, w)⟩ : TotCyl)) (flipL_inv_flipL hc b.2 v)
  right_inv q := by
    obtain ⟨x, k, e⟩ := q
    exact congrArg (fun w => (x, (k, w))) (flipL_flipL_inv hc x.2 e)
  continuous_toFun := by
    have hd := (FiberBundle.Prod.isInducing_diag KCyl (Bundle.Trivial Cyl KCyl)
      ECyl (TangentSpace 𝓑₀ (M := Cyl))).continuous
    have h₁ : Continuous fun p : TotCyl => (⟨p.1, p.2.1⟩ : Bundle.TotalSpace KCyl
        (Bundle.Trivial Cyl KCyl)) := continuous_fst.comp hd
    have h₀ := (Bundle.Trivial.homeomorphProd _ _).continuous.comp h₁
    have hb : Continuous fun p : TotCyl => p.proj := continuous_fst.comp h₀
    have h₂ : Continuous fun p : TotCyl => (⟨p.1, p.2.2⟩ : TangentBundle 𝓑₀ Cyl) :=
      continuous_snd.comp hd
    have h₃ : Continuous fun p : TotCyl => flipL c p.proj.2 p.2.2 :=
      (continuous_flipL c).comp (f := fun p : TotCyl => (⟨p.1, p.2.2⟩ : TangentBundle 𝓑₀ Cyl)) h₂
    have h₄ : Continuous fun p : TotCyl => (show KCyl from p.2.1) := continuous_snd.comp h₀
    exact hb.prodMk (h₄.prodMk h₃)
  continuous_invFun := by
    refine (FiberBundle.Prod.isInducing_diag KCyl (Bundle.Trivial Cyl KCyl)
      ECyl (TangentSpace 𝓑₀ (M := Cyl))).continuous_iff.2 (Continuous.prodMk ?_ ?_)
    · exact (Bundle.Trivial.homeomorphProd _ _).symm.continuous.comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    · have h : Continuous fun q : Cyl × (KCyl × ECyl) => (q.1, q.2.2) :=
        continuous_fst.prodMk (continuous_snd.comp continuous_snd)
      exact (continuous_mk_flipL c⁻¹).comp h

/-- The framing of the cylinder `(pt ⊔ pt) × [0, 1]` that sends `∂_t` to `c` times the unit vector
(`c ≠ 0`); at `c = 1` the product framing.
See more: Daniel S. Freed, The cobordism hypothesis, pdf p. 6, prose, unnumbered.
-/
def cylFraming {c : ℝ} (hc : c ≠ 0) : DFraming 𝓑₀ Cyl 1 where
  finrank_le := by simp
  toFraming := Bundle.Framing.ofHomeomorph (cylHomeomorph hc) (fun _ => rfl) fun b =>
    { map_add := fun v w => Prod.ext rfl (map_add (flipL c b.2) v.2 w.2)
      map_smul := fun r v => Prod.ext rfl (map_smul (flipL c b.2) r v.2) }

/-- The value of the framing of the cylinder on a vector.
See more: Daniel S. Freed, The cobordism hypothesis, pdf p. 6, prose, unnumbered.
-/
theorem cylFraming_apply {c : ℝ} (hc : c ≠ 0) (p : TotCyl) :
    ((cylFraming hc).toFraming.toTrivialization p).2.2 = flipL c p.proj.2 p.2.2 := rfl

/-- In the preferred chart, each end point of the interval has coordinate `0`.
See more: Daniel S. Freed, The cobordism hypothesis, pdf p. 6, prose, unnumbered.
-/
theorem extChartAt_end (t₀ : unitInterval) (h : t₀ = 0 ∨ t₀ = 1) :
    extChartAt (𝓡∂ 1) t₀ t₀ = 0 := by
  rcases h with rfl | rfl
  · have hc : chartAt (EuclideanHalfSpace 1) (0 : unitInterval) = IccLeftChart 0 1 :=
      Icc_chartedSpaceChartAt_of_le_top (by norm_num)
    simp only [extChartAt, hc]
    exact IccLeftChart_extend_bot
  · have hc : chartAt (EuclideanHalfSpace 1) (1 : unitInterval) = IccRightChart 0 1 :=
      Icc_chartedSpaceChartAt_of_top_le (by norm_num)
    simp only [extChartAt, hc]
    exact IccRightChart_extend_top

/-- The inclusion of `pt ⊔ pt` at an end of the cylinder is a smooth embedding: in the preferred
charts it is `u ↦ (u, 0)`.
See more: Daniel S. Freed, The cobordism hypothesis, pdf p. 6, prose, unnumbered.
-/
theorem isSmoothEmbedding_end (t₀ : unitInterval) (h : t₀ = 0 ∨ t₀ = 1) :
    IsSmoothEmbedding (𝓡 0) 𝓑₀ ∞ (fun y : Carrier => ((y, t₀) : Cyl)) := by
  refine ⟨?_, isEmbedding_prodMkLeft t₀⟩
  refine ⟨EuclideanSpace ℝ (Fin 1), inferInstance, inferInstance, fun s => ?_⟩
  refine IsImmersionAtOfComplement.mk_of_continuousAt (by fun_prop)
    (ContinuousLinearEquiv.refl ℝ ECyl) (chartAt (EuclideanSpace ℝ (Fin 0)) s)
    (chartAt (ModelProd (EuclideanSpace ℝ (Fin 0)) (EuclideanHalfSpace 1)) ((s, t₀) : Cyl))
    (mem_chart_source _ _) (mem_chart_source _ _) (IsManifold.chart_mem_maximalAtlas _)
    (IsManifold.chart_mem_maximalAtlas _) ?_
  intro u hu
  have h1 : extChartAt (𝓡 0) s ((extChartAt (𝓡 0) s).symm u) = u :=
    (extChartAt (𝓡 0) s).right_inv hu
  have h2 := extChartAt_end t₀ h
  show (extChartAt 𝓑₀ ((s, t₀) : Cyl)) (((extChartAt (𝓡 0) s).symm u, t₀) : Cyl) = (u, 0)
  rw [extChartAt_prod]
  exact Prod.ext h1 h2

/-- The two ends of the cylinder are disjoint.
See more: Daniel S. Freed, The cobordism hypothesis, pdf p. 6, prose, unnumbered.
-/
theorem disjoint_range_ends :
    Disjoint (range fun y : Carrier => ((y, 0) : Cyl))
      (range fun y : Carrier => ((y, 1) : Cyl)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨s, rfl⟩ ⟨s', h⟩
  have h0 := congrArg (fun p : Cyl => (p.2 : ℝ)) h
  simp at h0

/-- The boundary of the cylinder is the union of its two ends.
See more: Daniel S. Freed, The cobordism hypothesis, pdf p. 6, prose, unnumbered.
-/
theorem range_union_ends :
    (range fun y : Carrier => ((y, 0) : Cyl)) ∪ (range fun y : Carrier => ((y, 1) : Cyl)) =
      (𝓑₀).boundary Cyl := by
  rw [boundary_product]
  ext ⟨s, t⟩
  constructor
  · rintro (⟨s', h⟩ | ⟨s', h⟩)
    · rw [← h]; exact ⟨mem_univ _, Or.inl rfl⟩
    · rw [← h]; exact ⟨mem_univ _, Or.inr rfl⟩
  · rintro ⟨-, (h | h)⟩
    · left; exact ⟨s, by rw [show t = ⊥ from h]; rfl⟩
    · right; exact ⟨s, by rw [show t = ⊤ from h]; rfl⟩

/-- The framed cylinder `(pt₊ ⊔ pt₊) × [0, 1] : pt₊ ⊔ pt₊ → pt₊ ⊔ pt₊` with the framing `∂_t ↦ c`
(`c > 0`): incoming end `y ↦ (y, 0)`, outgoing end `y ↦ (y, 1)`; the inward normal
at the incoming end and the outward normal at the outgoing end are `c⁻¹ • ∂_t`. At `c = 1` it is
the cylinder of the print with the product framing.
See more: Daniel S. Freed, The cobordism hypothesis, pdf p. 6, prose, unnumbered.
-/
def cylinder {c : ℝ} (hc : 0 < c) : ClosedFramedManifold.Cobordism twoPoints twoPoints where
  W := Cyl
  framing := cylFraming hc.ne'
  inclIn y := ((y, 0) : Cyl)
  inclOut y := ((y, 1) : Cyl)
  isSmoothEmbedding_inclIn := isSmoothEmbedding_end 0 (Or.inl rfl)
  isSmoothEmbedding_inclOut := isSmoothEmbedding_end 1 (Or.inr rfl)
  disjoint_range := disjoint_range_ends
  range_union := range_union_ends
  restrictsTo_in := by
    refine ⟨fun _ => ((0 : EuclideanSpace ℝ (Fin 0)), c⁻¹ • unitE),
      contMDiff_of_discreteTopology, fun _ => by simp [unitE, hc], fun y a v => ?_⟩
    refine Prod.ext (Subsingleton.elim _ _) ?_
    have hv : v = 0 := Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _
    rw [cylFraming_apply, hv, map_zero, add_zero]
    change (c * sgn 0) • ((∑ i, WithLp.ofLp a i) • c⁻¹ • unitE) =
      (WithLp.toLp 2 fun _ => ∑ i, WithLp.ofLp a i : EuclideanSpace ℝ (Fin 1))
    rw [sgn_zero]
    ext i
    simp [unitE]
    field_simp
  restrictsTo_out := by
    refine ⟨fun _ => ((0 : EuclideanSpace ℝ (Fin 0)), -(c⁻¹ • unitE)),
      contMDiff_of_discreteTopology, fun _ => by simp [unitE, hc], fun y a v => ?_⟩
    refine Prod.ext (Subsingleton.elim _ _) ?_
    have hv : v = 0 := Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _
    rw [cylFraming_apply, hv, map_zero, add_zero]
    change (c * sgn 1) • ((∑ i, WithLp.ofLp a i) • -(c⁻¹ • unitE)) =
      (WithLp.toLp 2 fun _ => ∑ i, WithLp.ofLp a i : EuclideanSpace ℝ (Fin 1))
    rw [sgn_one]
    ext i
    simp [unitE]
    field_simp

/-- In the chart at `(y, t)`, the curve `s ↦ (y, s)` on `[0, 1]` reads `s ↦ (0, s • e)` for
`t < 1` and `s ↦ (0, (1 - s) • e)` at `t = 1`, that is `(0, b + s • sgn t • e)`.
See more: Daniel S. Freed, The cobordism hypothesis, pdf p. 6, prose, unnumbered.
-/
theorem extChartAt_timeCurve (y : Carrier) (t : unitInterval) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    extChartAt 𝓑₀ ((y, t) : Cyl) ((y, projIcc 0 1 zero_le_one s) : Cyl) =
      (if (t : ℝ) < 1 then (0 : ECyl) else ((0 : EuclideanSpace ℝ (Fin 0)), unitE)) +
        s • ((0 : EuclideanSpace ℝ (Fin 0)), sgn t • unitE) := by
  rw [extChartAt_prod]
  refine Prod.ext (Subsingleton.elim _ _) ?_
  show extChartAt (𝓡∂ 1) t (projIcc 0 1 zero_le_one s) = _
  by_cases ht : (t : ℝ) < 1
  · simp only [extChartAt, Icc_chartedSpaceChartAt_of_le_top ht]
    ext i
    simp [IccLeftChart, modelWithCornersEuclideanHalfSpace, projIcc_of_mem _ hs, unitE, sgn,
      ht]
  · simp only [extChartAt, Icc_chartedSpaceChartAt_of_top_le (not_lt.mp ht)]
    ext i
    simp [IccRightChart, modelWithCornersEuclideanHalfSpace, projIcc_of_mem _ hs, unitE, sgn,
      ht, sub_eq_add_neg]

/-- The curve `s ↦ (y, s)` on `[0, 1]` has, at `t`, the derivative `r ↦ r • (0, sgn t • e)` in
the chart at `(y, t)`.
See more: Daniel S. Freed, The cobordism hypothesis, pdf p. 6, prose, unnumbered.
-/
theorem hasMFDerivWithinAt_timeCurve (y : Carrier) (t : unitInterval) :
    HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓑₀ (fun s : ℝ => ((y, projIcc 0 1 zero_le_one s) : Cyl))
      (Icc 0 1) (t : ℝ)
      (ContinuousLinearMap.toSpanSingleton ℝ ((0 : EuclideanSpace ℝ (Fin 0)), sgn t • unitE)) := by
  have hc : Continuous fun s : ℝ => ((y, projIcc 0 1 zero_le_one s) : Cyl) :=
    continuous_const.prodMk continuous_projIcc
  set v : ECyl := ((0 : EuclideanSpace ℝ (Fin 0)), sgn t • unitE) with hv
  have hlin : HasFDerivWithinAt (fun s : ℝ =>
      (if (t : ℝ) < 1 then (0 : ECyl) else ((0 : EuclideanSpace ℝ (Fin 0)), unitE)) + s • v)
      (ContinuousLinearMap.toSpanSingleton ℝ v) (Icc 0 1) (t : ℝ) :=
    (ContinuousLinearMap.toSpanSingleton ℝ v).hasFDerivWithinAt.const_add _
  refine ⟨hc.continuousWithinAt, ?_⟩
  simp only [writtenInExtChartAt, mfld_simps]
  refine HasFDerivWithinAt.congr hlin (fun s hs => ?_) ?_
  · simp only [Function.comp, projIcc_val]
    exact extChartAt_timeCurve y t hs
  · simp only [Function.comp, projIcc_val]
    exact extChartAt_timeCurve y t t.2

/-- The time vector of the cylinder: the one-sided derivative of `s ↦ (y, s)` on `[0, 1]` at `t`
is `(0, sgn t • e)` in the chart at `(y, t)`.
See more: Daniel S. Freed, The cobordism hypothesis, pdf p. 6, prose, unnumbered.
-/
theorem mfderivWithin_timeCurve (y : Carrier) (t : unitInterval) :
    mfderivWithin 𝓘(ℝ, ℝ) 𝓑₀ (fun s : ℝ => ((y, projIcc 0 1 zero_le_one s) : Cyl)) (Icc 0 1)
      (t : ℝ) 1 = ((0 : EuclideanSpace ℝ (Fin 0)), sgn t • unitE) := by
  have hU : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) (t : ℝ) :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Icc zero_lt_one _ t.2)
  rw [(hasMFDerivWithinAt_timeCurve y t).mfderivWithin hU]
  exact one_smul ℝ _

/-- The inclusion `[0, 1] → ℝ` has, at `τ`, the derivative `w ↦ sgn τ * w 0` in the preferred
chart at `τ`.
See more: Daniel S. Freed, The cobordism hypothesis, pdf p. 6, prose, unnumbered.
-/
theorem hasMFDerivAt_val (τ : unitInterval) :
    HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun s : unitInterval => (s : ℝ)) τ
      (sgn τ • (EuclideanSpace.proj (0 : Fin 1) :
        EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) := by
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  rw [writtenInExtChartAt, extChartAt_model_space_eq_id]
  set p : EuclideanSpace ℝ (Fin 1) := extChartAt (𝓡∂ 1) τ τ with hp
  have hpm : p ∈ range (𝓡∂ 1) := by rw [hp]; exact mem_range_self _
  by_cases h : (τ : ℝ) < 1
  · have e : extChartAt (𝓡∂ 1) τ = (IccLeftChart 0 1).extend (𝓡∂ 1) := by
      simp only [extChartAt, Icc_chartedSpaceChartAt_of_le_top h]
    have hpq : p = (IccLeftChart 0 1).extend (𝓡∂ 1) τ := by rw [hp, e]
    have hp0 : p 0 < 1 := by
      rw [hpq]
      simpa [IccLeftChart, modelWithCornersEuclideanHalfSpace] using h
    have hG : HasFDerivWithinAt (fun z : EuclideanSpace ℝ (Fin 1) => z 0)
        (sgn τ • (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ))
        (range (𝓡∂ 1)) p := by
      rw [show sgn τ = 1 by simp [sgn, h], one_smul]
      exact ContinuousLinearMap.hasFDerivWithinAt
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
    have hEq : (PartialEquiv.refl ℝ ∘ (fun s : unitInterval => (s : ℝ)) ∘
        (extChartAt (𝓡∂ 1) τ).symm) =ᶠ[𝓝[range (𝓡∂ 1)] p]
        (fun z : EuclideanSpace ℝ (Fin 1) => z 0) := by
      have hopen : IsOpen {z : EuclideanSpace ℝ (Fin 1) | z 0 < 1} :=
        isOpen_lt (by fun_prop) continuous_const
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hp0)]
        with z hz1 hz2
      rw [range_modelWithCornersEuclideanHalfSpace] at hz1
      have hz1' : 0 ≤ z 0 := hz1
      have hz2' : z 0 < 1 := hz2
      rw [e]
      simp [IccLeftChart, modelWithCornersEuclideanHalfSpace, hz1', hz2'.le]
    exact hG.congr_of_eventuallyEq hEq (hEq.self_of_nhdsWithin hpm)
  · have e : extChartAt (𝓡∂ 1) τ = (IccRightChart 0 1).extend (𝓡∂ 1) := by
      simp only [extChartAt, Icc_chartedSpaceChartAt_of_top_le (not_lt.mp h)]
    have hp0 : p 0 < 1 := by
      have hτ : (τ : ℝ) = 1 := le_antisymm τ.2.2 (not_lt.mp h)
      rw [hp, e]
      simp [IccRightChart, modelWithCornersEuclideanHalfSpace, hτ]
    have hG : HasFDerivWithinAt (fun z : EuclideanSpace ℝ (Fin 1) => 1 - z 0)
        (sgn τ • (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ))
        (range (𝓡∂ 1)) p := by
      rw [show sgn τ = -1 by simp [sgn, h], neg_one_smul]
      exact (ContinuousLinearMap.hasFDerivWithinAt
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) :
          EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)).const_sub (1 : ℝ)
    have hEq : (PartialEquiv.refl ℝ ∘ (fun s : unitInterval => (s : ℝ)) ∘
        (extChartAt (𝓡∂ 1) τ).symm) =ᶠ[𝓝[range (𝓡∂ 1)] p]
        (fun z : EuclideanSpace ℝ (Fin 1) => 1 - z 0) := by
      have hopen : IsOpen {z : EuclideanSpace ℝ (Fin 1) | z 0 < 1} :=
        isOpen_lt (by fun_prop) continuous_const
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hp0)]
        with z hz1 hz2
      rw [range_modelWithCornersEuclideanHalfSpace] at hz1
      have hz1' : 0 ≤ z 0 := hz1
      have hz2' : z 0 < 1 := hz2
      rw [e]
      simp [IccRightChart, modelWithCornersEuclideanHalfSpace, hz1', hz2'.le]
    exact hG.congr_of_eventuallyEq hEq (hEq.self_of_nhdsWithin hpm)

/-- The time coordinate `(y, s) ↦ s` of the cylinder has, at `x`, the derivative
`w ↦ sgn x.2 * w.2 0` in the preferred chart at `x`.
See more: Daniel S. Freed, The cobordism hypothesis, pdf p. 6, prose, unnumbered.
-/
theorem hasMFDerivAt_time (x : Cyl) :
    HasMFDerivAt 𝓑₀ 𝓘(ℝ, ℝ) (fun p : Cyl => (p.2 : ℝ)) x
      ((sgn x.2 • (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 0)) (EuclideanSpace ℝ (Fin 1)))) :=
  (hasMFDerivAt_val x.2).comp x (hasMFDerivAt_snd x)

/-- The swap `σ` of the two points of `pt ⊔ pt`.
See more: Daniel S. Freed, The cobordism hypothesis, pdf p. 6, prose, unnumbered.
-/
def swap : Carrier → Carrier := Sum.swap

/-- The outgoing end `y ↦ (σ y, 1)` of the swap cylinder is a smooth embedding: in the preferred
charts it is `u ↦ (u, 0)` (the tangent part of a point vanishes).
See more: Daniel S. Freed, The cobordism hypothesis, pdf p. 6, prose, unnumbered.
-/
theorem isSmoothEmbedding_swapEnd :
    IsSmoothEmbedding (𝓡 0) 𝓑₀ ∞ (fun y : Carrier => ((swap y, 1) : Cyl)) := by
  have hc : Continuous fun y : Carrier => ((swap y, 1) : Cyl) := continuous_of_discreteTopology
  have hi : Function.Injective fun y : Carrier => ((swap y, 1) : Cyl) := fun a b h =>
    Sum.swap_leftInverse.injective (congrArg Prod.fst h)
  refine ⟨?_, (hc.isClosedEmbedding hi).isEmbedding⟩
  refine ⟨EuclideanSpace ℝ (Fin 1), inferInstance, inferInstance, fun s => ?_⟩
  refine IsImmersionAtOfComplement.mk_of_continuousAt hc.continuousAt
    (ContinuousLinearEquiv.refl ℝ ECyl) (chartAt (EuclideanSpace ℝ (Fin 0)) s)
    (chartAt (ModelProd (EuclideanSpace ℝ (Fin 0)) (EuclideanHalfSpace 1)) ((swap s, 1) : Cyl))
    (mem_chart_source _ _) (mem_chart_source _ _) (IsManifold.chart_mem_maximalAtlas _)
    (IsManifold.chart_mem_maximalAtlas _) ?_
  intro u _
  have h2 := extChartAt_end 1 (Or.inr rfl)
  show (extChartAt 𝓑₀ ((swap s, 1) : Cyl))
    ((swap ((extChartAt (𝓡 0) s).symm u), 1) : Cyl) = (u, 0)
  rw [extChartAt_prod]
  exact Prod.ext (Subsingleton.elim _ _) h2

/-- The swap cylinder `(pt₊ ⊔ pt₊) × [0, 1] : pt₊ ⊔ pt₊ → pt₊ ⊔ pt₊` with the product framing:
incoming end `y ↦ (y, 0)`, outgoing end `y ↦ (σ y, 1)` (the mapping cylinder of the swap, which
preserves the framing of `pt₊ ⊔ pt₊`, `+1` at both points). A framed bordism, not the cylinder of
the print: its boundary identifications are not the obvious ones.
See more: Daniel S. Freed, The cobordism hypothesis, pdf p. 6, prose, unnumbered.
-/
def swapCylinder : ClosedFramedManifold.Cobordism twoPoints twoPoints where
  W := Cyl
  framing := cylFraming one_ne_zero
  inclIn y := ((y, 0) : Cyl)
  inclOut y := ((swap y, 1) : Cyl)
  isSmoothEmbedding_inclIn := isSmoothEmbedding_end 0 (Or.inl rfl)
  isSmoothEmbedding_inclOut := isSmoothEmbedding_swapEnd
  disjoint_range := by
    rw [Set.disjoint_left]
    rintro _ ⟨s, rfl⟩ ⟨s', h⟩
    have h0 := congrArg (fun p : Cyl => (p.2 : ℝ)) h
    simp at h0
  range_union := by
    have h : (range fun y : Carrier => ((swap y, 1) : Cyl)) =
        range fun y : Carrier => ((y, 1) : Cyl) := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        exact ⟨swap y, rfl⟩
      · rintro ⟨y, rfl⟩
        exact ⟨swap y, by simp [swap]⟩
    exact (congrArg (fun S => (range fun y : Carrier => ((y, 0) : Cyl)) ∪ S) h).trans
      range_union_ends
  restrictsTo_in := by
    refine ⟨fun _ => ((0 : EuclideanSpace ℝ (Fin 0)), (1 : ℝ)⁻¹ • unitE),
      contMDiff_of_discreteTopology, fun _ => by simp [unitE], fun y a v => ?_⟩
    refine Prod.ext (Subsingleton.elim _ _) ?_
    have hv : v = 0 := Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _
    rw [cylFraming_apply, hv, map_zero, add_zero]
    change ((1 : ℝ) * sgn 0) • ((∑ i, WithLp.ofLp a i) • (1 : ℝ)⁻¹ • unitE) =
      (WithLp.toLp 2 fun _ => ∑ i, WithLp.ofLp a i : EuclideanSpace ℝ (Fin 1))
    rw [sgn_zero]
    ext i
    simp [unitE]
  restrictsTo_out := by
    refine ⟨fun _ => ((0 : EuclideanSpace ℝ (Fin 0)), -((1 : ℝ)⁻¹ • unitE)),
      contMDiff_of_discreteTopology, fun _ => by simp [unitE], fun y a v => ?_⟩
    refine Prod.ext (Subsingleton.elim _ _) ?_
    have hv : v = 0 := Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _
    rw [cylFraming_apply, hv, map_zero, add_zero]
    change ((1 : ℝ) * sgn 1) • ((∑ i, WithLp.ofLp a i) • -((1 : ℝ)⁻¹ • unitE)) =
      (WithLp.toLp 2 fun _ => ∑ i, WithLp.ofLp a i : EuclideanSpace ℝ (Fin 1))
    rw [sgn_one]
    ext i
    simp [unitE]

/-- The framing `∂_t ↦ c` of the cylinder depends only on `c`.
See more: Daniel S. Freed, The cobordism hypothesis, pdf p. 6, prose, unnumbered.
-/
theorem cylFraming_congr {c c' : ℝ} (h : c = c') (hc : c ≠ 0) (hc' : c' ≠ 0) :
    cylFraming hc = cylFraming hc' := by
  subst h
  rfl

/-- A continuous family `t ↦ c t` of non-zero constants gives a continuous family of framings
`∂_t ↦ c t` of the cylinder, jointly continuous on `[0, 1] × ((0) ⊕ T Cyl)`.
See more: Daniel S. Freed, The cobordism hypothesis, pdf p. 6, prose, unnumbered.
-/
theorem continuous_cylFraming_family (c : unitInterval → ℝ) (hc : ∀ t, c t ≠ 0)
    (hcont : Continuous c) :
    Continuous fun p : unitInterval × TotCyl =>
      (cylFraming (hc p.1)).toFraming.toTrivialization p.2 := by
  have hb : Continuous fun p : unitInterval × TotCyl => cylHomeomorph one_ne_zero p.2 :=
    (cylHomeomorph one_ne_zero).continuous.comp continuous_snd
  refine Continuous.congr (f := fun p : unitInterval × TotCyl =>
    ((cylHomeomorph one_ne_zero p.2).1, ((cylHomeomorph one_ne_zero p.2).2.1,
      ((cylHomeomorph one_ne_zero p.2).2.2.1,
        c p.1 • (cylHomeomorph one_ne_zero p.2).2.2.2)))) ?_ ?_
  · exact hb.fst.prodMk (hb.snd.fst.prodMk (hb.snd.snd.fst.prodMk
      ((hcont.comp continuous_fst).smul hb.snd.snd.snd)))
  · intro p
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
    change c p.1 • ((1 * sgn p.2.proj.2) • p.2.2.2.2) = (c p.1 * sgn p.2.proj.2) • p.2.2.2.2
    rw [one_mul, smul_smul]

/-- For `c, c' > 0` and `t ∈ [0, 1]`, the constant `c + t (c' - c)` is positive.
See more: Daniel S. Freed, The cobordism hypothesis, pdf p. 6, prose, unnumbered.
-/
theorem convex_pos {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c') (t : unitInterval) :
    0 < c + (t : ℝ) * (c' - c) := by
  rcases eq_or_lt_of_le t.2.2 with h | h
  · rw [h]
    linarith
  · nlinarith [mul_pos (sub_pos.2 h) hc, mul_nonneg t.2.1 hc'.le]

/-- The isotopy `t ↦ (∂_t ↦ c + t (c' - c))` from the framing `∂_t ↦ c` of the cylinder to the
framing `∂_t ↦ c'` (`c, c' > 0`).
See more: Daniel S. Freed, The cobordism hypothesis, pdf p. 6, prose, unnumbered.
-/
def cylIsotopy {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c') :
    (cylFraming hc.ne').Isotopy (cylFraming hc'.ne') where
  toFun t := cylFraming (convex_pos hc hc' t).ne'
  continuous_toFun := continuous_cylFraming_family (fun t => c + (t : ℝ) * (c' - c))
    (fun t => (convex_pos hc hc' t).ne') (by fun_prop)
  toFun_zero := cylFraming_congr (by simp) _ _
  toFun_one := cylFraming_congr (by simp) _ _

/-- The framed cylinders `∂_t ↦ c` and `∂_t ↦ c'` (`c, c' > 0`) are diffeomorphic framed
bordisms (the identity diffeomorphism, after the isotopy `cylIsotopy`, every stage of which
restricts to the framings of the ends): they are one morphism of `Bord^fr⟨0, 1⟩`.
See more: Daniel S. Freed, The cobordism hypothesis, pdf p. 6, prose, unnumbered.
-/
theorem cylinder_diffeomorphic {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c') :
    (cylinder hc).Diffeomorphic (cylinder hc') := by
  refine ⟨Diffeomorph.refl _ _ ∞, cylFraming hc'.ne', cylIsotopy hc hc', rfl, rfl, ?_,
    fun t => ⟨(cylinder (convex_pos hc hc' t)).restrictsTo_in,
      (cylinder (convex_pos hc hc' t)).restrictsTo_out⟩⟩
  intro x w
  obtain ⟨z, rfl⟩ : ∃ z : Cyl, z = x := ⟨x, rfl⟩
  have hid : mfderiv 𝓑₀ 𝓑₀ (Diffeomorph.refl 𝓑₀ Cyl ∞) z w = w := by
    rw [Diffeomorph.coe_refl, mfderiv_id]
    rfl
  change ((cylFraming hc'.ne').toFraming.toTrivialization
      ⟨z, (0, mfderiv 𝓑₀ 𝓑₀ (Diffeomorph.refl 𝓑₀ Cyl ∞) z w)⟩).2 =
    ((cylFraming hc'.ne').toFraming.toTrivialization ⟨z, (0, w)⟩).2
  rw [hid]

end FramedTwoPoints
