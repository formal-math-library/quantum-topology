import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.LocalExtremum
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Filling.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Basic

/-!
# The band of a handle in the edge

A handle meets the edge of the piece in the cylinder over its unit circle. So a change of the
level in this cylinder, fixed near its ends, moves the filled suture within the edge. Functions are
carried forward along injective maps with bijective differential, and their differentials with
them.

## Main results

* `Canon.exists_leftInverse_mvfderiv`
* `Canon.Sutured.IsHandle.mem_image_edge_iff`
* `Canon.Sutured.IsHandle.exists_push`
-/

noncomputable section

open Set Metric Function Filter Topology
open scoped Manifold ContDiff

namespace Canon

/-- An injective map with bijective differential on an open set is open there and has a smooth
inverse, along which functions keep their differentials. -/
theorem exists_leftInverse_mvfderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ, E) ∞ X] [Nonempty X] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {f : X → M} {U : Set X} (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ, E) (𝓡 3) ∞ f U) (hi : InjOn f U)
    (hd : ∀ y ∈ U, Bijective (mfderiv 𝓘(ℝ, E) (𝓡 3) f y)) :
    ∃ g : M → X, (∀ y ∈ U, g (f y) = y) ∧ IsOpen (f '' U) ∧
      ContMDiffOn (𝓡 3) 𝓘(ℝ, E) ∞ g (f '' U) ∧
      ∀ {F : X → ℝ} {y : X}, y ∈ U → MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) F y → ∀ v,
        mvfderiv (𝓡 3) (F ∘ g) (f y) (mfderiv 𝓘(ℝ, E) (𝓡 3) f y v) =
          mvfderiv 𝓘(ℝ, E) F y v := by
  have hgf : ∀ y ∈ U, invFunOn f U (f y) = y := fun y hy => hi.leftInvOn_invFunOn hy
  have hg : ∀ y ∈ U, ContMDiffAt (𝓡 3) 𝓘(ℝ, E) ∞ (invFunOn f U) (f y) := fun y hy =>
    (map_nhds_and_contMDiffAt_invFunOn hU hf hi hy (hd y hy)).2
  refine ⟨invFunOn f U, hgf, isOpen_iff_mem_nhds.2 ?_, ?_, fun {F y} hy hF v => ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    rw [← (map_nhds_and_contMDiffAt_invFunOn hU hf hi hy (hd y hy)).1]
    exact image_mem_map (hU.mem_nhds hy)
  · rintro _ ⟨y, hy, rfl⟩
    exact (hg y hy).contMDiffWithinAt
  · have hF' : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (F ∘ invFunOn f U) (f y) :=
      (show MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) F (invFunOn f U (f y)) by rwa [hgf y hy]).comp (f y)
        ((hg y hy).mdifferentiableAt (by simp))
    have heq : (F ∘ invFunOn f U) ∘ f =ᶠ[𝓝 y] F :=
      eventually_of_mem (hU.mem_nhds hy) fun z hz => congrArg F (hgf z hz)
    have h := mfderiv_comp y hF' ((hf.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp))
    rw [heq.mfderiv_eq] at h
    exact (DFunLike.congr_fun h v).symm

/-- An open embedding of an open set has open images of open subsets. -/
theorem isOpen_image_of_domRestrict {X M : Type*} [TopologicalSpace X] [TopologicalSpace M]
    {f : X → M} {U W : Set X} (hf : IsOpenEmbedding (U.domRestrict f)) (hW : IsOpen W)
    (hWU : W ⊆ U) : IsOpen (f '' W) := by
  have : f '' W = U.domRestrict f '' (Subtype.val ⁻¹' W) := by
    ext y
    exact ⟨fun ⟨z, hz, h⟩ => ⟨⟨z, hWU hz⟩, hz, h⟩, fun ⟨z, hz, h⟩ => ⟨z, hz, h⟩⟩
  exact this ▸ hf.isOpenMap _ (hW.preimage continuous_subtype_val)

namespace Sutured

theorem isOpen_handleSlab (η : ℝ) : IsOpen (handleSlab η) := isOpen_ball.prod isOpen_Ioo

theorem mem_handleSlab_of_norm_le {η : ℝ} {p : ℂ × ℝ} (h : ‖p.1‖ ≤ 1) (ht : |p.2| < η) :
    p ∈ handleSlab η :=
  ⟨mem_ball_zero_iff.2 (h.trans_lt one_lt_two), abs_lt.1 ht⟩

variable {N M : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {ι : N → M} {γ : ℝ → M} {P : Piece N} {Q : Piece M} {x : N} {e : ℂ × ℝ → M} {η : ℝ} {U : Set N}

/-- A handle is injective. -/
theorem IsHandle.injOn (he : IsHandle ι γ P Q x e η) : InjOn e (handleSlab η) :=
  injOn_iff_injective.2 he.isOpenEmbedding.injective

/-- A handle meets the edge of the piece just over its unit circle. -/
theorem IsHandle.mem_image_edge_iff (he : IsHandle ι γ P Q x e η) (hU : IsOpen U)
    (hPU : P.side ⊆ U) (hι : IsOpenEmbedding (U.domRestrict ι)) {p : ℂ × ℝ}
    (hp : p ∈ handleSlab η) : e p ∈ ι '' P.edge ↔ ‖p.1‖ = 1 := by
  have hinj : InjOn ι U := injOn_iff_injective.2 hι.injective
  have hc : ContinuousAt e p :=
    he.contMDiffOn.continuousOn.continuousAt ((isOpen_handleSlab η).mem_nhds hp)
  constructor
  · rintro ⟨y, hy, hyp⟩
    have hy0 : P.height y = 0 := hy
    have hyU : y ∈ U := hPU (show 0 ≤ P.height y from hy0.ge)
    refine le_antisymm (not_lt.1 fun hlt => ?_) ((he.mem_side p hp).1 ⟨y, hy0.ge, hyp⟩)
    have hW : IsOpen (e '' (handleSlab η ∩ {q | 1 < ‖q.1‖})) :=
      isOpen_image_of_domRestrict he.isOpenEmbedding
        ((isOpen_handleSlab η).inter (isOpen_lt continuous_const continuous_fst.norm))
        inter_subset_left
    have hev : ∀ᶠ z in 𝓝 y, 0 ≤ P.height z := by
      filter_upwards [hU.mem_nhds hyU, ((continuousOn_iff_continuous_domRestrict.2
        hι.continuous).continuousAt (hU.mem_nhds hyU)).preimage_mem_nhds
          (hW.mem_nhds (hyp ▸ mem_image_of_mem e ⟨hp, hlt⟩))] with z hzU hz
      obtain ⟨q, ⟨hq, hq1⟩, hqz⟩ := hz
      obtain ⟨w, hw, hwz⟩ := (he.mem_side q hq).2 (le_of_lt hq1)
      rwa [← hinj (hPU hw) hzU (hwz.trans hqz)]
    exact P.isCompactSide.regular y hy0
      (IsLocalMin.mfderiv_eq_zero (hev.mono fun z hz => hy0.symm ▸ hz))
  · intro h1
    obtain ⟨y, hy, hyp⟩ := (he.mem_side p hp).2 h1.ge
    refine ⟨y, le_antisymm (not_lt.1 fun hlt => ?_) hy, hyp⟩
    have hW : IsOpen (ι '' (U ∩ {z | 0 < P.height z})) := isOpen_image_of_domRestrict hι
      (hU.inter (isOpen_lt continuous_const P.continuous_height)) inter_subset_left
    have hev : ∀ᶠ q in 𝓝 p, 1 ≤ ‖q.1‖ := by
      filter_upwards [(isOpen_handleSlab η).mem_nhds hp, hc.preimage_mem_nhds
        (hW.mem_nhds (hyp ▸ mem_image_of_mem ι ⟨hPU hy, hlt⟩))] with q hq hqW
      obtain ⟨z, ⟨-, hz⟩, hzq⟩ := hqW
      exact (he.mem_side q hq).1 ⟨z, show 0 ≤ P.height z from le_of_lt hz, hzq⟩
    have hlim : Tendsto (fun t : ℝ => ((1 - t) • p.1, p.2)) (𝓝[>] 0) (𝓝 p) := by
      refine (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
    obtain ⟨t, ht, ht0, ht1⟩ := ((hlim.eventually hev).and (eventually_mem_nhdsWithin.and
      (nhdsWithin_le_nhds (eventually_lt_nhds (zero_lt_one' ℝ))))).exists
    simp only [mem_Ioi] at ht0
    rw [norm_smul, h1, mul_one, Real.norm_of_nonneg (by linarith)] at ht
    linarith

variable [T2Space M]

/-- A change of level on the cylinder over the circle of a handle, fixed at the ends, is a
continuous injection of the edge into itself. -/
theorem IsHandle.exists_push (he : IsHandle ι γ P Q x e η) (hU : IsOpen U)
    (hPU : P.side ⊆ U) (hι : IsOpenEmbedding (U.domRestrict ι)) {r : ℝ} (hr : 0 < r) (hrη : r < η)
    {s : ℝ} (hs : |s| < r) :
    ∃ T : M → M, ContinuousOn T (ι '' P.edge) ∧ InjOn T (ι '' P.edge) ∧
      MapsTo T (ι '' P.edge) (ι '' P.edge) ∧
      (∀ y ∉ e '' (sphere 0 1 ×ˢ Icc (-r) r), T y = y) ∧
      ∀ u ∈ sphere (0 : ℂ) 1, ∀ t ∈ Icc (-r) r,
        T (e (u, t)) = e (u, t + s * (1 - |t| / r)) ∧ t + s * (1 - |t| / r) ∈ Icc (-r) r := by
  classical
  set m : ℝ → ℝ := fun t => t + s * (1 - |t| / r) with hm
  have hmmono : StrictMono m := fun a b hab => by
    have h1 : |(|b| - |a|)| ≤ b - a := (abs_abs_sub_abs_le_abs_sub b a).trans
      (abs_of_pos (sub_pos.2 hab)).le
    have h2 : |s * ((|b| - |a|) / r)| < b - a := by
      rw [abs_mul, abs_div, abs_of_pos hr]
      calc |s| * (|(|b| - |a|)| / r) ≤ |s| * ((b - a) / r) := by gcongr
        _ < r * ((b - a) / r) := mul_lt_mul_of_pos_right hs (by have := sub_pos.2 hab; positivity)
        _ = b - a := by field_simp
    have h3 : m b - m a = (b - a) - s * ((|b| - |a|) / r) := by simp only [hm]; ring
    linarith [le_abs_self (s * ((|b| - |a|) / r))]
  have hmr : m r = r ∧ m (-r) = -r := by simp [hm, abs_of_pos hr, hr.ne']
  have hmI : ∀ t ∈ Icc (-r) r, m t ∈ Icc (-r) r := fun t ht =>
    ⟨hmr.2 ▸ hmmono.monotone ht.1, hmr.1 ▸ hmmono.monotone ht.2⟩
  set B := sphere (0 : ℂ) 1 ×ˢ Icc (-r) r
  have hBs : B ⊆ handleSlab η := fun q hq => mem_handleSlab_of_norm_le
    (mem_sphere_zero_iff_norm.1 hq.1).le ((abs_le.2 hq.2).trans_lt hrη)
  have hBc : IsCompact (e '' B) := ((isCompact_sphere _ _).prod isCompact_Icc).image_of_continuousOn
    (he.contMDiffOn.continuousOn.mono hBs)
  have hBE : e '' B ⊆ ι '' P.edge := image_subset_iff.2 fun q hq =>
    (he.mem_image_edge_iff hU hPU hι (hBs hq)).2 (mem_sphere_zero_iff_norm.1 hq.1)
  let g : M → ℂ × ℝ := invFunOn e B
  have hgl : ∀ q ∈ B, g (e q) = q := fun q hq => (he.injOn.mono hBs).leftInvOn_invFunOn hq
  let T : M → M := fun y => if y ∈ e '' B then e ((g y).1, m (g y).2) else y
  have hTB : ∀ q ∈ B, T (e q) = e (q.1, m q.2) := fun q hq => by
    simp only [T, if_pos (mem_image_of_mem e hq), hgl q hq]
  have hout : ∀ y ∉ e '' B, T y = y := fun y hy => if_neg hy
  refine ⟨T, ?_, ?_, fun y hy => ?_, hout,
    fun u hu t ht => ⟨hTB (u, t) ⟨hu, ht⟩, hmI t ht⟩⟩
  · set V := e '' (ball 0 2 ×ˢ Ioo (-r) r)
    have hV : IsOpen V := isOpen_image_of_domRestrict he.isOpenEmbedding
      (isOpen_ball.prod isOpen_Ioo) (prod_mono_right (Ioo_subset_Ioo (by linarith) hrη.le))
    have hEc : IsClosed (ι '' P.edge) := (P.isCompact_edge.image_of_continuousOn
      ((continuousOn_iff_continuous_domRestrict.2 hι.continuous).mono fun y hy =>
        hPU (show 0 ≤ P.height y from (show P.height y = 0 from hy).ge))).isClosed
    have h1 : ContinuousOn T (e '' B) := by
      have hgc : ContinuousOn g (e '' B) := by
        have := ((isCompact_sphere (0 : ℂ) 1).prod (isCompact_Icc (a := -r) (b := r)))
        have := isCompact_iff_compactSpace.1 this
        have hj : IsClosedEmbedding (B.domRestrict e) := (continuousOn_iff_continuous_domRestrict.1
          (he.contMDiffOn.continuousOn.mono hBs)).isClosedEmbedding
          (injOn_iff_injective.1 (he.injOn.mono hBs))
        rw [image_eq_range e B, continuousOn_iff_continuous_domRestrict]
        exact hj.isEmbedding.toHomeomorph.comp_continuous_iff'.1
          (continuous_subtype_val.congr fun q => (hgl q q.2).symm)
      refine ((he.contMDiffOn.continuousOn.mono hBs).comp (t := B) (g := e)
        (f := fun y => ((g y).1, m (g y).2)) ?_ ?_).congr fun y hy => if_pos hy
      · have hmc : Continuous m := by fun_prop
        exact (continuous_fst.comp_continuousOn hgc).prodMk
          (hmc.comp_continuousOn (continuous_snd.comp_continuousOn hgc))
      · rintro _ ⟨q, hq, rfl⟩
        show ((g (e q)).1, m (g (e q)).2) ∈ B
        rw [hgl q hq]
        exact ⟨hq.1, hmI _ hq.2⟩
    have h2 : ContinuousOn T (ι '' P.edge \ V) := continuousOn_id.congr fun y hy => by
      by_cases hyB : y ∈ e '' B
      · obtain ⟨⟨u, t⟩, ⟨hu, ht⟩, rfl⟩ := hyB
        have ht' : t = r ∨ t = -r := by
          by_contra! h
          exact hy.2 ⟨(u, t), ⟨sphere_subset_ball one_lt_two hu,
            lt_of_le_of_ne ht.1 (Ne.symm h.2), lt_of_le_of_ne ht.2 h.1⟩, rfl⟩
        rw [hTB _ ⟨hu, ht⟩]
        rcases ht' with rfl | rfl <;> simp [hmr]
      · exact hout y hyB
    refine (h1.union_of_isClosed h2 hBc.isClosed (hEc.sdiff hV)).mono fun y hy => ?_
    by_cases hyV : y ∈ V
    · obtain ⟨⟨u, t⟩, hq, rfl⟩ := hyV
      exact .inl ⟨(u, t), ⟨mem_sphere_zero_iff_norm.2 ((he.mem_image_edge_iff hU hPU hι
        (prod_mono_right (Ioo_subset_Ioo (by linarith) hrη.le) hq)).1 hy),
        Ioo_subset_Icc_self hq.2⟩, rfl⟩
    · exact .inr ⟨hy, hyV⟩
  · have hin : ∀ y ∈ e '' B, T y ∈ e '' B := by
      rintro _ ⟨q, hq, rfl⟩
      rw [hTB q hq]
      exact ⟨(q.1, m q.2), ⟨hq.1, hmI _ hq.2⟩, rfl⟩
    intro a _ b _ hab
    by_cases ha : a ∈ e '' B <;> by_cases hb : b ∈ e '' B
    · obtain ⟨p, hp, rfl⟩ := ha
      obtain ⟨q, hq, rfl⟩ := hb
      rw [hTB p hp, hTB q hq] at hab
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (he.injOn (hBs (show (p.1, m p.2) ∈ B from
        ⟨hp.1, hmI _ hp.2⟩)) (hBs (show (q.1, m q.2) ∈ B from ⟨hq.1, hmI _ hq.2⟩)) hab)
      rw [show p = q from Prod.ext h1 (hmmono.injective h2)]
    · exact absurd (hout b hb ▸ hab ▸ hin a ha) hb
    · exact absurd (hout a ha ▸ hab.symm ▸ hin b hb) ha
    · rwa [hout a ha, hout b hb] at hab
  · by_cases hyB : y ∈ e '' B
    · obtain ⟨q, hq, rfl⟩ := hyB
      rw [hTB q hq]
      exact hBE ⟨(q.1, m q.2), ⟨hq.1, hmI _ hq.2⟩, rfl⟩
    · rwa [hout y hyB]

end Sutured

end Canon

end
