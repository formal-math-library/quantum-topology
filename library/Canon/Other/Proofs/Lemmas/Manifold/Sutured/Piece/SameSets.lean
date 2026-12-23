import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.SameSigns
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Comap
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Differentials
import Mathlib.Analysis.Calculus.LagrangeMultipliers

/-!
# Pieces with the same sets

Two pieces may have one side, one `R₊`, one `R₋` and one set of filled sutures without having the
same functions. Their heights and, on the edge, their suture functions then have the same signs,
so the differentials at the sutures have the same kernels: sheets, circles parallel to filled
sutures, regular levels, their indices and monotone slabs are those of both, and with one the
other is taut.

## Main definitions

* `Canon.Sutured.Piece.HasSameSets`

## Main results

* `Canon.Sutured.Piece.HasSameSets.isSheet_iff`
* `Canon.Sutured.Piece.HasSameSets.levelIndex_eq`
* `Canon.Sutured.Piece.HasSameSets.isCompetitor`
* `Canon.Sutured.Piece.HasSameSets.isTaut`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

namespace Piece

/-- The pieces have the same side, the same parts of the edge and the same filled sutures. -/
structure HasSameSets (P Q : Piece N) : Prop where
  side_eq : Q.side = P.side
  rPlus_eq : Q.rPlus = P.rPlus
  rMinus_eq : Q.rMinus = P.rMinus
  filled_eq : Q.filled = P.filled

namespace HasSameSets

variable {P Q R : Piece N}

theorem refl (P : Piece N) : HasSameSets P P := ⟨rfl, rfl, rfl, rfl⟩

theorem symm (h : HasSameSets P Q) : HasSameSets Q P :=
  ⟨h.side_eq.symm, h.rPlus_eq.symm, h.rMinus_eq.symm, h.filled_eq.symm⟩

theorem trans (h : HasSameSets P Q) (h' : HasSameSets Q R) : HasSameSets P R :=
  ⟨h'.side_eq.trans h.side_eq, h'.rPlus_eq.trans h.rPlus_eq, h'.rMinus_eq.trans h.rMinus_eq,
    h'.filled_eq.trans h.filled_eq⟩

theorem comap {N' : Type} [TopologicalSpace N'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N']
    {P Q : Piece N'} (h : HasSameSets P Q) (e : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N') :
    HasSameSets (P.comap e) (Q.comap e) :=
  ⟨congrArg (e ⁻¹' ·) h.side_eq, congrArg (e ⁻¹' ·) h.rPlus_eq, congrArg (e ⁻¹' ·) h.rMinus_eq,
    congrArg (e ⁻¹' ·) h.filled_eq⟩

/-- The edge is the union of its two parts. -/
private theorem edge_eq_union (P : Piece N) : P.edge = P.rPlus ∪ P.rMinus :=
  Set.ext fun x => ⟨fun hx => (le_total 0 (P.sign x)).imp (fun hs => ⟨hx, hs⟩) fun hs => ⟨hx, hs⟩,
    fun hx => hx.elim And.left And.left⟩

theorem edge_eq (h : HasSameSets P Q) : Q.edge = P.edge := by
  rw [edge_eq_union, edge_eq_union, h.rPlus_eq, h.rMinus_eq]

theorem height_eq_zero_iff (h : HasSameSets P Q) (x : N) : Q.height x = 0 ↔ P.height x = 0 :=
  Set.ext_iff.1 h.edge_eq x

theorem height_nonneg_iff (h : HasSameSets P Q) (x : N) : 0 ≤ Q.height x ↔ 0 ≤ P.height x :=
  Set.ext_iff.1 h.side_eq x

theorem height_pos_iff (h : HasSameSets P Q) (x : N) : 0 < Q.height x ↔ 0 < P.height x := by
  rw [lt_iff_le_and_ne, lt_iff_le_and_ne, h.height_nonneg_iff, ne_eq, ne_eq, eq_comm,
    h.height_eq_zero_iff, eq_comm]

theorem sign_pos_iff (h : HasSameSets P Q) {x : N} (hx : P.height x = 0) :
    0 < Q.sign x ↔ 0 < P.sign x := by
  rw [← not_le, ← not_le, not_iff_not]
  exact ⟨fun hs => ((Set.ext_iff.1 h.rMinus_eq x).1 ⟨(h.height_eq_zero_iff x).2 hx, hs⟩).2,
    fun hs => ((Set.ext_iff.1 h.rMinus_eq x).2 ⟨hx, hs⟩).2⟩

theorem sign_eq_zero_iff (h : HasSameSets P Q) {x : N} (hx : P.height x = 0) :
    Q.sign x = 0 ↔ P.sign x = 0 := by
  have hp := Set.ext_iff.1 h.rPlus_eq x
  have hm := Set.ext_iff.1 h.rMinus_eq x
  have hq := (h.height_eq_zero_iff x).2 hx
  constructor <;> intro hs
  · exact le_antisymm (hm.1 ⟨hq, hs.le⟩).2 (hp.1 ⟨hq, hs.ge⟩).2
  · exact le_antisymm (hm.2 ⟨hx, hs.le⟩).2 (hp.2 ⟨hx, hs.ge⟩).2

theorem sutures_eq (h : HasSameSets P Q) : Q.sutures = P.sutures :=
  Set.ext fun x => ⟨fun hx => ⟨(h.height_eq_zero_iff x).1 hx.1,
      (h.sign_eq_zero_iff ((h.height_eq_zero_iff x).1 hx.1)).1 hx.2⟩,
    fun hx => ⟨(h.height_eq_zero_iff x).2 hx.1, (h.sign_eq_zero_iff hx.1).2 hx.2⟩⟩

theorem sheet_eq (h : HasSameSets P Q) (φ : N → ℂ) : Q.sheet φ = P.sheet φ :=
  Set.ext fun x => and_congr_left' (h.height_nonneg_iff x)

theorem rim_eq (h : HasSameSets P Q) (φ : N → ℂ) : Q.rim φ = P.rim φ :=
  Set.ext fun x => and_congr_left' (h.height_eq_zero_iff x)

theorem pattern_eq (h : HasSameSets P Q) : Q.pattern = P.pattern := by
  simp only [Piece.pattern, h.side_eq, h.edge_eq, h.sutures_eq, h.filled_eq]

/-- The index of a level is that of both. -/
theorem levelIndex_eq (h : HasSameSets P Q) (z : N → ℝ) (r : ℝ) :
    Q.levelIndex z r = P.levelIndex z r :=
  congrArg (Pattern.index · _) h.pattern_eq

theorem isParallelToFilled (h : HasSameSets P Q) {φ : N → ℂ} {x : N}
    (hx : P.IsParallelToFilled φ x) : Q.IsParallelToFilled φ x := by
  obtain ⟨hr, c, hc, hi, hm, h0, h1, hs⟩ := hx
  refine ⟨(h.rim_eq φ).symm ▸ hr, c, hc, hi, h.edge_eq.symm ▸ hm, (h.rim_eq φ).symm ▸ h0,
    fun z => h.filled_eq.symm ▸ h1 z, fun z t ht he => hs z t ht ?_⟩
  exact (h.sign_eq_zero_iff (hm ⟨mem_univ z, Ico_subset_Icc_self ht⟩)).1 he

theorem isParallelToFilled_iff (h : HasSameSets P Q) {φ : N → ℂ} {x : N} :
    Q.IsParallelToFilled φ x ↔ P.IsParallelToFilled φ x :=
  ⟨h.symm.isParallelToFilled, h.isParallelToFilled⟩

theorem meetsEdge (h : HasSameSets P Q) {φ : N → ℂ} (hm : P.MeetsEdge φ) : Q.MeetsEdge φ := by
  simpa only [MeetsEdge, h.sheet_eq, h.edge_eq] using hm

theorem sign_neg_iff (h : HasSameSets P Q) {x : N}
    (hx : P.height x = 0) : Q.sign x < 0 ↔ P.sign x < 0 := by
  rw [lt_iff_le_and_ne, lt_iff_le_and_ne, ne_eq, ne_eq, h.sign_eq_zero_iff hx,
    ← not_lt, h.sign_pos_iff hx, not_lt]

/-- A normal rim of the one is one of the other. -/
theorem hasNormalRim {φ : N → ℂ} (h : HasSameSets P Q)
    (hn : P.HasNormalRim φ) : Q.HasNormalRim φ := by
  refine ⟨by rw [h.edge_eq, h.filled_eq, h.rim_eq]; exact hn.1,
    by rw [h.edge_eq, h.filled_eq, h.rim_eq, h.sutures_eq]; exact hn.2.1, fun x hx => ?_⟩
  obtain ⟨c, hc, hi, hm, h0, h1, hs, hco⟩ := hn.2.2 x (h.isParallelToFilled_iff.1 hx)
  refine ⟨c, hc, hi, h.edge_eq.symm ▸ hm, h0.trans (by rw [h.rim_eq]),
    fun θ => h.filled_eq.symm ▸ h1 θ, fun θ s hs' he => hs θ s hs' ?_, fun θ => ?_⟩
  · exact (h.sign_eq_zero_iff (hm ⟨mem_univ θ, Ico_subset_Icc_self hs'⟩)).1 he
  · filter_upwards [hco θ, Ioo_mem_nhdsGT zero_lt_one] with s hs' hs1
    have hx : P.height (c (θ, s)) = 0 := hm ⟨mem_univ θ, hs1.1.le, hs1.2.le⟩
    rcases mul_neg_iff.1 hs' with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · exact mul_neg_iff.2 (.inl ⟨(h.sign_pos_iff hx).2 hp, hq⟩)
    · exact mul_neg_iff.2 (.inr ⟨(h.sign_neg_iff hx).2 hp, hq⟩)

section Differentials

variable [IsManifold (𝓡 3) ∞ N]

omit [IsManifold (𝓡 3) ∞ N] in
/-- The heights have one kernel along the edge. -/
theorem mfderiv_height_eq_zero (h : HasSameSets P Q) {x : N} (hx : P.height x = 0)
    {v : TangentSpace (𝓡 3) x} (hv : mvfderiv (𝓡 3) P.height x v = 0) :
    mvfderiv (𝓡 3) Q.height x v = 0 :=
  mfderiv_eq_zero_of_same_signs ((P.isCompactSide.contMDiff x).mdifferentiableAt (by simp))
    ((Q.isCompactSide.contMDiff x).mdifferentiableAt (by simp)) hx
    ((h.height_eq_zero_iff x).2 hx) (P.isCompactSide.regular x hx)
    (Eventually.of_forall fun y hy => ((h.height_pos_iff y).2 hy).le) hv

/-- A vector into the piece of one is one into that of the other. -/
theorem mfderiv_height_pos (h : HasSameSets P Q) {x : N} (hx : P.height x = 0)
    {v : TangentSpace (𝓡 3) x} (hv : 0 < mvfderiv (𝓡 3) P.height x v) :
    0 < mvfderiv (𝓡 3) Q.height x v := by
  refine lt_of_le_of_ne ?_ fun h0 => hv.ne' (h.symm.mfderiv_height_eq_zero
    ((h.height_eq_zero_iff x).2 hx) h0.symm)
  obtain ⟨c, hc0, -, hc⟩ := exists_curve_hasDerivAt x v
  have hP := hasDerivAt_iff_tendsto_slope.1
    (hc P.height ((P.isCompactSide.contMDiff x).mdifferentiableAt (by simp)))
  have hQ := hasDerivAt_iff_tendsto_slope.1
    (hc Q.height ((Q.isCompactSide.contMDiff x).mdifferentiableAt (by simp)))
  have hm : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono 0 fun t ht => ne_of_gt ht
  refine ge_of_tendsto (hQ.mono_left hm) ?_
  filter_upwards [(hP.mono_left hm).eventually (eventually_gt_nhds hv), self_mem_nhdsWithin]
    with t ht (ht0 : 0 < t)
  simp only [slope_def_field, comp_apply, hc0, hx, (h.height_eq_zero_iff x).2 hx, sub_zero]
    at ht ⊢
  exact div_nonneg ((h.height_pos_iff _).2 ((div_pos_iff_of_pos_right ht0).1 ht)).le ht0.le

/-- A function that vanishes on the sutures does not change along them. -/
private theorem mfderiv_eq_zero_along_sutures (P : Piece N) {g : N → ℝ}
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) (hg0 : ∀ y ∈ P.sutures, g y = 0) {x : N}
    (hx : x ∈ P.sutures) {v : TangentSpace (𝓡 3) x} (hvh : mvfderiv (𝓡 3) P.height x v = 0)
    (hvs : mvfderiv (𝓡 3) P.sign x v = 0) : mvfderiv (𝓡 3) g x v = 0 := by
  set c := chartAt (EuclideanSpace ℝ (Fin 3)) x
  have hxc : x ∈ c.source := mem_chart_source _ x
  have hd : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : N → V},
      ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f →
        HasStrictFDerivAt (f ∘ c.symm) (fderiv ℝ (f ∘ c.symm) (c x)) (c x) := fun hf =>
    ((contMDiffOn_iff_contDiffOn.1 (hf.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas x)))).contDiffAt
        (c.open_target.mem_nhds (c.map_source hxc))).hasStrictFDerivAt (by simp)
  have hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℝ) ∞ fun y => (P.height y, P.sign y) :=
    P.isCompactSide.contMDiff.prodMk_space P.contMDiff_sign
  have hsur := (surjective_mfderiv_iff x hxc ((hG x).mdifferentiableAt (by simp))).1
    (P.transverse x hx.1 (by rw [show P.sign x = 0 from hx.2, abs_zero]; exact zero_le_one))
  have hex : IsLocalExtrOn (g ∘ c.symm)
      {y | ((fun y => (P.height y, P.sign y)) ∘ c.symm) y =
        ((fun y => (P.height y, P.sign y)) ∘ c.symm) (c x)} (c x) := by
    refine .inl ?_
    filter_upwards [self_mem_nhdsWithin] with _ hy
    simp only [comp_apply, c.left_inv hxc, show P.height x = 0 from hx.1,
      show P.sign x = 0 from hx.2, Prod.mk.injEq] at hy
    simp [hg0 _ hy, hg0 _ hx, c.left_inv hxc]
  obtain ⟨Λ, Λ₀, hne, hΛ⟩ := hex.exists_linear_map_of_hasStrictFDerivAt (hd hG) (hd hg)
  have hΛ₀ : Λ₀ ≠ 0 := fun h0 => hne <| Prod.ext (LinearMap.ext fun p => by
    obtain ⟨u, hu⟩ := hsur p
    have := hΛ u
    rw [h0, zero_smul, add_zero, hu] at this
    exact this) h0
  have hv := hΛ v
  have hGv : fderiv ℝ ((fun y => (P.height y, P.sign y)) ∘ c.symm) (c x) v = 0 := by
    have hhd := hd P.isCompactSide.contMDiff
    have hsd := hd P.contMDiff_sign
    rw [show (fun y => (P.height y, P.sign y)) ∘ c.symm =
      fun y => ((P.height ∘ c.symm) y, (P.sign ∘ c.symm) y) from rfl,
      (hhd.hasFDerivAt.prodMk hsd.hasFDerivAt).fderiv]
    exact Prod.ext
      ((Chartwise.mfderiv_eq_fderiv_chartAt
        ((P.isCompactSide.contMDiff x).mdifferentiableAt (by simp)) v).symm.trans hvh)
      ((Chartwise.mfderiv_eq_fderiv_chartAt
        ((P.contMDiff_sign x).mdifferentiableAt (by simp)) v).symm.trans hvs)
  rw [hGv, map_zero, zero_add, smul_eq_mul] at hv
  exact (Chartwise.mfderiv_eq_fderiv_chartAt ((hg x).mdifferentiableAt (by simp)) v).trans
    ((mul_eq_zero.1 hv).resolve_left hΛ₀)

/-- The suture functions have one kernel on that of the height at the sutures. -/
theorem mfderiv_sign_eq_zero (h : HasSameSets P Q) {x : N} (hx : x ∈ P.sutures)
    {v : TangentSpace (𝓡 3) x} (hvh : mvfderiv (𝓡 3) P.height x v = 0)
    (hvs : mvfderiv (𝓡 3) P.sign x v = 0) : mvfderiv (𝓡 3) Q.sign x v = 0 :=
  mfderiv_eq_zero_along_sutures P Q.contMDiff_sign
    (fun _ hy => (h.sign_eq_zero_iff hy.1).2 hy.2) hx hvh hvs

omit [IsManifold (𝓡 3) ∞ N] in
/-- At the edge, transversality to the edge is one for both. -/
theorem surjective_height (h : HasSameSets P Q) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {G : N → V} {x : N} (hx : P.height x = 0)
    (hG : MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) G x)
    (hs : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × V) (fun y => (P.height y, G y)) x)) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × V) (fun y => (Q.height y, G y)) x) :=
  surjective_mfderiv_prodMk_congr ((P.isCompactSide.contMDiff x).mdifferentiableAt (by simp))
    ((Q.isCompactSide.contMDiff x).mdifferentiableAt (by simp)) hG hx
    ((h.height_eq_zero_iff x).2 hx) (Q.isCompactSide.regular x ((h.height_eq_zero_iff x).2 hx))
    (Eventually.of_forall fun y hy => ((h.height_pos_iff y).2 hy).le) hs

/-- At the sutures, transversality to edge and sutures is one for both. -/
theorem surjective_sutures (h : HasSameSets P Q) {G : N → ℝ} {x : N} (hx : x ∈ P.sutures)
    (hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G)
    (hs : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (fun y => (P.height y, P.sign y, G y)) x)) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (Q.height y, Q.sign y, G y)) x) := by
  have hGd := (hG x).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hPs := (P.contMDiff_sign x).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hPh := (P.isCompactSide.contMDiff x).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hQs := (Q.contMDiff_sign x).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hQh := (Q.isCompactSide.contMDiff x).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hxQ : x ∈ Q.sutures := h.sutures_eq.symm ▸ hx
  rintro ⟨a, b, c⟩
  obtain ⟨u, hu⟩ := Q.transverse x hxQ.1
    (by rw [show Q.sign x = 0 from hxQ.2, abs_zero]; exact zero_le_one) (a, b)
  have hu' := (mfderiv_pair_apply hQh hQs u).symm.trans hu
  obtain ⟨v, hv⟩ := hs (0, 0, c - mvfderiv (𝓡 3) G x u)
  have hv₁ := (mfderiv_pair_apply hPh (hPs.prodMk_space hGd) v).symm.trans hv
  have hv₂ := (mfderiv_pair_apply hPs hGd v).symm.trans (congrArg Prod.snd hv₁)
  have hvh : mvfderiv (𝓡 3) P.height x v = 0 := congrArg Prod.fst hv₁
  have hvs : mvfderiv (𝓡 3) P.sign x v = 0 := congrArg Prod.fst hv₂
  refine ⟨u + v, (mfderiv_pair_apply hQh (hQs.prodMk_space hGd) _).trans
    (Prod.ext ?_ ((mfderiv_pair_apply hQs hGd _).trans (Prod.ext ?_ ?_)))⟩
  · show mvfderiv (𝓡 3) Q.height x (u + v) = a
    rw [map_add, h.mfderiv_height_eq_zero hx.1 hvh, add_zero]
    exact congrArg Prod.fst hu'
  · show mvfderiv (𝓡 3) Q.sign x (u + v) = b
    rw [map_add, h.mfderiv_sign_eq_zero hx hvh hvs, add_zero]
    exact congrArg Prod.snd hu'
  · show mvfderiv (𝓡 3) G x (u + v) = c
    rw [map_add, show mvfderiv (𝓡 3) G x v = _ from congrArg Prod.snd hv₂, add_sub_cancel]

/-- A sheet of the one is a sheet of the other. -/
theorem isSheet (h : HasSameSets P Q) {φ : N → ℂ} (hφ : P.IsSheet φ) : Q.IsSheet φ where
  contMDiff := hφ.contMDiff
  norm_eq_one x hx := hφ.norm_eq_one x ((h.height_nonneg_iff x).1 hx)
  regular x hx := hφ.regular x ((h.height_nonneg_iff x).1 hx)
  transverse x hx h1 :=
    have hx' := (h.height_eq_zero_iff x).1 hx
    h.surjective_height hx'
      (((Complex.imCLM.contDiff.contMDiff.comp hφ.contMDiff) x).mdifferentiableAt (by simp))
      (hφ.transverse x hx' h1)
  transverse_sutures x hx hs h1 :=
    have hx' := (h.height_eq_zero_iff x).1 hx
    have hs' := (h.sign_eq_zero_iff hx').1 hs
    h.surjective_sutures ⟨hx', hs'⟩ (Complex.imCLM.contDiff.contMDiff.comp hφ.contMDiff)
      (hφ.transverse_sutures x hx' hs' h1)
  ne_one_of_filled x hx := hφ.ne_one_of_filled x (h.filled_eq ▸ hx)

theorem isSheet_iff (h : HasSameSets P Q) {φ : N → ℂ} : Q.IsSheet φ ↔ P.IsSheet φ :=
  ⟨h.symm.isSheet, h.isSheet⟩

omit [IsManifold (𝓡 3) ∞ N] in
/-- A regular level of the one is one of the other. -/
theorem isRegularLevel (h : HasSameSets P Q) {z : N → ℝ} {r : ℝ}
    (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z) (hr : P.IsRegularLevel z r) : Q.IsRegularLevel z r :=
  ⟨hr.regular, fun x hx hxr => h.surjective_height ((h.height_eq_zero_iff x).1 hx)
    ((hz x).mdifferentiableAt (by simp)) (hr.transverse x ((h.height_eq_zero_iff x).1 hx) hxr)⟩

omit [IsManifold (𝓡 3) ∞ N] in
/-- A competitor of the one is one of the other. -/
theorem isCompetitor (h : HasSameSets P Q) {g : N → ℝ} (hg : P.IsCompetitor g) :
    Q.IsCompetitor g where
  contMDiff := hg.contMDiff
  regular x hx := hg.regular x ((h.height_nonneg_iff x).1 hx)
  transverse x hx hg0 := h.surjective_height ((h.height_eq_zero_iff x).1 hx)
    ((hg.contMDiff x).mdifferentiableAt (by simp))
    (hg.transverse x ((h.height_eq_zero_iff x).1 hx) hg0)
  zero_iff x hx := (hg.zero_iff x ((h.height_eq_zero_iff x).1 hx)).trans
    (h.sign_eq_zero_iff ((h.height_eq_zero_iff x).1 hx)).symm
  pos_iff x hx := (hg.pos_iff x ((h.height_eq_zero_iff x).1 hx)).trans
    (h.sign_pos_iff ((h.height_eq_zero_iff x).1 hx)).symm
  not_sphere x hx := by
    have := hg.not_sphere x (h.side_eq ▸ hx)
    rwa [← h.side_eq] at this

omit [IsManifold (𝓡 3) ∞ N] in
/-- With one of two pieces with the same sets the other is taut. -/
theorem isTaut (h : HasSameSets P Q) (ht : P.IsTaut) :
    Q.IsTaut where
  spheresBoundBalls := by
    rw [show {x | 0 < Q.height x} = {x | 0 < P.height x} from Set.ext h.height_pos_iff]
    exact ht.spheresBoundBalls
  balanced := by rw [h.rPlus_eq, h.rMinus_eq]; exact ht.balanced
  chi_le g hg := by
    rw [h.rPlus_eq, h.side_eq]
    exact ht.chi_le g (h.symm.isCompetitor hg)

end Differentials

end HasSameSets

end Piece

end Canon.Sutured

end
