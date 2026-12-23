import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain
import Canon.Other.Proofs.Lemmas.Topology.RadialExtension
import Canon.Other.Proofs.Lemmas.Topology.Schoenflies
import Canon.Other.Proofs.Lemmas.Topology.SphereConnectivity
import Canon.Other.Proofs.Lemmas.Topology.StarShapedBody
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv

/-!
# Extending an embedding from the boundary of a star-shaped piece

A continuous injective map given near the frontier of a star-shaped compact body in a
finite-dimensional space extends to a continuous injective map of the body: the image of the
frontier is a bicollared sphere, so bounds a ball by the generalised Schoenflies theorem, and the
extension is a cone. The inner side of the frontier goes inside as soon as some linear functional is
largest, on the images of the inner points, at the image of a point of the frontier.
-/

noncomputable section

open Metric Set Filter Topology

namespace Canon.Smoothing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- The points whose norm lies in a preconnected set of positive numbers form a preconnected
set. -/
theorem isPreconnected_setOf_norm_mem (hrank : 1 < Module.rank ℝ E) {J : Set ℝ}
    (hJ : IsPreconnected J) (hJ0 : J ⊆ Ioi 0) : IsPreconnected {x : E | ‖x‖ ∈ J} := by
  have h : {x : E | ‖x‖ ∈ J} = (fun p : E × ℝ => p.2 • p.1) '' sphere 0 1 ×ˢ J := by
    ext x
    constructor
    · intro hx
      have hx0 : ‖x‖ ≠ 0 := (hJ0 hx).ne'
      exact ⟨(‖x‖⁻¹ • x, ‖x‖), ⟨mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm
        (norm_ne_zero_iff.1 hx0)), hx⟩, smul_inv_smul₀ hx0 x⟩
    · rintro ⟨⟨u, t⟩, ⟨hu, ht⟩, rfl⟩
      simpa [norm_smul, mem_sphere_zero_iff_norm.1 hu, abs_of_pos (show 0 < t from hJ0 ht)]
        using ht
  rw [h]
  exact ((isConnected_sphere hrank 0 zero_le_one).isPreconnected.prod hJ).image _
    (by fun_prop)

/-- The image of a sphere under a map that is continuous and injective near it is the frontier of a
ball, one of the two collars going inside and the other outside. -/
theorem exists_ball_of_shell (hrank : 1 < Module.rank ℝ E) {g : E → E} {r δ : ℝ} (hδ : 0 < δ)
    (hδr : δ < r) (hg : ContinuousOn g {x | |‖x‖ - r| < δ})
    (hinj : InjOn g {x | |‖x‖ - r| < δ}) :
    ∃ B : Set E, IsCompact B ∧ frontier B = g '' sphere 0 r ∧ IsPreconnected (interior B) ∧
      IsPreconnected Bᶜ ∧ closure (interior B) = B ∧
      (∃ φ : B ≃ₜ closedBall (0 : E) 1, ∀ x : B, ‖(φ x : E)‖ = 1 ↔ (x : E) ∈ frontier B) ∧
      ((g '' {x | ‖x‖ ∈ Ioo (r - δ) r} ⊆ interior B ∧
          g '' {x | ‖x‖ ∈ Ioo r (r + δ)} ⊆ Bᶜ) ∨
        (g '' {x | ‖x‖ ∈ Ioo (r - δ) r} ⊆ Bᶜ ∧
          g '' {x | ‖x‖ ∈ Ioo r (r + δ)} ⊆ interior B)) := by
  have : Nontrivial E := (rank_pos_iff_nontrivial (R := ℝ)).1 (zero_lt_one.trans hrank)
  have hr : 0 < r := hδ.trans hδr
  set O := {x : E | |‖x‖ - r| < δ} with hOdef
  have hO : IsOpen O := isOpen_lt (continuous_norm.sub continuous_const).abs continuous_const
  have hOne : ∀ x ∈ O, ‖x‖ ≠ 0 := fun x hx h => by
    rw [mem_ofPred_eq, h, zero_sub, abs_neg, abs_of_pos hr] at hx
    exact hx.not_gt hδr
  let c : sphere (0 : E) 1 × Ioo (-1 : ℝ) 1 → E := fun p =>
    g ((r + δ * (p.2 : ℝ)) • (p.1 : E))
  have hnorm : ∀ p : sphere (0 : E) 1 × Ioo (-1 : ℝ) 1,
      ‖(r + δ * (p.2 : ℝ)) • (p.1 : E)‖ = r + δ * (p.2 : ℝ) := fun p => by
    have : 0 ≤ r + δ * (p.2 : ℝ) := by nlinarith [p.2.2.1]
    rw [norm_smul, mem_sphere_zero_iff_norm.1 p.1.2, mul_one, Real.norm_of_nonneg this]
  have hmem : ∀ p : sphere (0 : E) 1 × Ioo (-1 : ℝ) 1,
      (r + δ * (p.2 : ℝ)) • (p.1 : E) ∈ O := fun p => by
    rw [mem_ofPred_eq, hnorm, add_sub_cancel_left, abs_mul, abs_of_pos hδ]
    exact mul_lt_of_lt_one_right hδ (abs_lt.2 p.2.2)
  let Q : O → sphere (0 : E) 1 × Ioo (-1 : ℝ) 1 := fun x =>
    (⟨‖(x : E)‖⁻¹ • (x : E), mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm
      (norm_ne_zero_iff.1 (hOne x x.2)))⟩, ⟨(‖(x : E)‖ - r) / δ, by
      have h := abs_lt.1 (show |‖(x : E)‖ - r| < δ from x.2)
      constructor <;> [rw [lt_div_iff₀ hδ]; rw [div_lt_one hδ]] <;> linarith⟩)
  have hQ : Continuous Q :=
    (((continuous_subtype_val.norm.inv₀ fun x => hOne x x.2).smul
      continuous_subtype_val).subtype_mk _).prodMk
      (((continuous_subtype_val.norm.sub continuous_const).div_const δ).subtype_mk _)
  have hQc : ∀ p, Q ⟨_, hmem p⟩ = p := fun p => by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change ‖(r + δ * (p.2 : ℝ)) • (p.1 : E)‖⁻¹ • (r + δ * (p.2 : ℝ)) • (p.1 : E) = p.1
      rw [hnorm, inv_smul_smul₀]
      nlinarith [p.2.2.1]
    · change (‖(r + δ * (p.2 : ℝ)) • (p.1 : E)‖ - r) / δ = p.2
      rw [hnorm]
      field_simp
      ring
  have hcQ : ∀ x : O, (r + δ * ((Q x).2 : ℝ)) • ((Q x).1 : E) = x := fun x => by
    change (r + δ * ((‖(x : E)‖ - r) / δ)) • ‖(x : E)‖⁻¹ • (x : E) = x
    rw [mul_div_cancel₀ _ hδ.ne', add_sub_cancel, smul_inv_smul₀ (hOne x x.2)]
  have hcc : Continuous c := hg.comp_continuous (by fun_prop) hmem
  have hcinj : Function.Injective c := fun p q h => by
    rw [← hQc p, ← hQc q]
    exact congrArg Q (Subtype.ext (hinj (hmem p) (hmem q) h))
  have hopen : ∀ W, IsOpen W → IsOpen (c '' W) := fun W hW => by
    have h : c '' W = g '' (Subtype.val '' (Q ⁻¹' W)) := by
      ext y
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨_, ⟨⟨_, hmem p⟩, by rwa [mem_preimage, hQc], rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨Q x, hx, congrArg g (hcQ x)⟩
    rw [h]
    refine isOpen_image_of_continuousOn_injOn (hO.isOpenMap_subtype_val _ (hW.preimage hQ))
      (hg.mono ?_) (hinj.mono ?_) <;> exact Subtype.coe_image_subset _ _
  obtain ⟨B, hBc, hfr, hBi, hBo, hcl, φ, hφ⟩ := exists_ball_of_collar hrank
    (IsOpenEmbedding.of_continuous_injective_isOpenMap hcc hcinj hopen)
  have hfr' : frontier B = g '' sphere 0 r := by
    rw [hfr]
    ext y
    constructor
    · rintro ⟨u, rfl⟩
      refine ⟨_, mem_sphere_zero_iff_norm.2 ?_, rfl⟩
      rw [hnorm]
      simp
    · rintro ⟨x, hx, rfl⟩
      have hx' : x ∈ O := by simp [O, mem_sphere_zero_iff_norm.1 hx, hδ]
      refine ⟨(Q ⟨x, hx'⟩).1, congrArg g ((congrArg₂ (· • ·) ?_ rfl).trans (hcQ ⟨x, hx'⟩))⟩
      simp [Q, mem_sphere_zero_iff_norm.1 hx]
  refine ⟨B, hBc, hfr', hBi, hBo, hcl, ⟨φ, hφ⟩, ?_⟩
  have hhalf : ∀ J : Set ℝ, IsPreconnected J → J ⊆ Ioo (r - δ) (r + δ) → r ∉ J →
      g '' {x | ‖x‖ ∈ J} ⊆ interior B ∨ g '' {x | ‖x‖ ∈ J} ⊆ Bᶜ := by
    intro J hJ hJsub hJr
    have hsub : {x : E | ‖x‖ ∈ J} ⊆ O := fun x hx => by
      have := hJsub hx
      rw [mem_ofPred_eq, abs_lt]
      constructor <;> linarith [this.1, this.2]
    refine subset_interior_or_subset_compl
      ((isPreconnected_setOf_norm_mem hrank hJ fun t ht => ?_).image g (hg.mono hsub))
      hBc.isClosed ?_
    · change (0 : ℝ) < t
      linarith [(hJsub ht).1]
    · rintro _ ⟨x, hx, rfl⟩ hxfr
      obtain ⟨y, hy, hyx⟩ : g x ∈ g '' sphere 0 r := hfr' ▸ hxfr
      rw [hinj (by simp [O, mem_sphere_zero_iff_norm.1 hy, hδ]) (hsub hx) hyx] at hy
      exact hJr (mem_sphere_zero_iff_norm.1 hy ▸ hx)
  obtain ⟨u, hu⟩ : (sphere (0 : E) r).Nonempty := NormedSpace.sphere_nonempty.2 hr.le
  have hgu : g u ∈ frontier B := hfr' ▸ mem_image_of_mem g hu
  have huO : u ∈ O := by simp [O, mem_sphere_zero_iff_norm.1 hu, hδ]
  have hN : g '' O ∈ 𝓝 (g u) :=
    (isOpen_image_of_continuousOn_injOn hO hg hinj).mem_nhds (mem_image_of_mem g huO)
  have hcover : ∀ x ∈ O, g x ∈ g '' {x | ‖x‖ ∈ Ioo (r - δ) r} ∪ g '' {x | ‖x‖ ∈ Ioo r (r + δ)} ∪
      frontier B := fun x hx => by
    have h := abs_lt.1 (show |‖x‖ - r| < δ from hx)
    rcases lt_trichotomy ‖x‖ r with h' | h' | h'
    · exact Or.inl (Or.inl (mem_image_of_mem g (show ‖x‖ ∈ Ioo (r - δ) r from ⟨by linarith, h'⟩)))
    · exact Or.inr (hfr' ▸ mem_image_of_mem g (mem_sphere_zero_iff_norm.2 h'))
    · exact Or.inl (Or.inr (mem_image_of_mem g (show ‖x‖ ∈ Ioo r (r + δ) from ⟨h', by linarith⟩)))
  rcases hhalf _ isPreconnected_Ioo (Ioo_subset_Ioo le_rfl (by linarith)) (by simp) with hin | hin
    <;>
    rcases hhalf _ isPreconnected_Ioo (Ioo_subset_Ioo (by linarith) le_rfl)
      (fun h : r ∈ Ioo r (r + δ) => lt_irrefl r h.1) with hou | hou
  · refine absurd ?_ hgu.2
    refine mem_interior_iff_mem_nhds.2 (mem_of_superset hN ?_)
    rintro _ ⟨x, hx, rfl⟩
    rcases hcover x hx with (h | h) | h
    exacts [interior_subset (hin h), interior_subset (hou h), hBc.isClosed.frontier_subset h]
  · exact Or.inl ⟨hin, hou⟩
  · exact Or.inr ⟨hin, hou⟩
  · obtain ⟨z, ⟨x, hx, rfl⟩, hzi⟩ :=
      mem_closure_iff_nhds.1 (hcl.symm ▸ hBc.isClosed.frontier_subset hgu) _ hN
    rcases hcover x hx with (h | h) | h
    exacts [absurd (interior_subset hzi) (hin h), absurd (interior_subset hzi) (hou h),
      absurd hzi h.2]

/-- A continuous injective map given near the unit sphere extends to a continuous injective map of
the ball, equal to it near the sphere, if a linear functional is largest on the images of the inner
points at the image of a point of the sphere. -/
theorem exists_extension_closedBall (hrank : 1 < Module.rank ℝ E) {U : Set E} (hU : IsOpen U)
    (hSU : sphere 0 1 ⊆ U) {g : E → E} (hg : ContinuousOn g U) (hinj : InjOn g U)
    {ℓ : E →L[ℝ] ℝ} (hℓ : ℓ ≠ 0) {p : E} (hp : p ∈ sphere (0 : E) 1)
    (htop : ∀ x ∈ U ∩ closedBall 0 1, ℓ (g x) ≤ ℓ (g p)) :
    ∃ G : E → E, ContinuousOn G (closedBall 0 1) ∧ InjOn G (closedBall 0 1) ∧
      frontier (G '' closedBall 0 1) = g '' sphere 0 1 ∧
      G '' ball 0 1 = interior (G '' closedBall 0 1) ∧
      ∃ V, IsOpen V ∧ sphere 0 1 ⊆ V ∧ V ⊆ U ∧ EqOn G g (V ∩ closedBall 0 1) ∧
        ∀ x ∈ V \ closedBall 0 1, g x ∉ G '' closedBall 0 1 := by
  classical
  have : Nontrivial E := (rank_pos_iff_nontrivial (R := ℝ)).1 (zero_lt_one.trans hrank)
  obtain ⟨ε, hε, hεU⟩ := (isCompact_sphere (0 : E) 1).exists_thickening_subset_open hU hSU
  set δ := min (1 / 2) (ε / 2)
  have hδ : 0 < δ := lt_min one_half_pos (half_pos hε)
  have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
  have hshell : ∀ x : E, |‖x‖ - 1| < 2 * δ → x ∈ U := fun x hx => by
    have hx' := abs_lt.1 hx
    have hx0 : 0 < ‖x‖ := by linarith
    refine hεU (mem_thickening_iff.2 ⟨‖x‖⁻¹ • x,
      mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (norm_pos_iff.1 hx0)), ?_⟩)
    have heq : x - ‖x‖⁻¹ • x = (1 - ‖x‖⁻¹) • x := by rw [sub_smul, one_smul]
    rw [dist_eq_norm, heq, norm_smul, Real.norm_eq_abs]
    calc |1 - ‖x‖⁻¹| * ‖x‖ = |(1 - ‖x‖⁻¹) * ‖x‖| := by rw [abs_mul, abs_norm]
      _ = |‖x‖ - 1| := by rw [sub_mul, one_mul, inv_mul_cancel₀ hx0.ne']
      _ < ε := hx.trans_le (by linarith [min_le_right (1 / 2 : ℝ) (ε / 2)])
  have hO₁ : {x : E | |‖x‖ - 1| < δ} ⊆ U := fun x hx => hshell x (by
    rw [mem_ofPred_eq] at hx; linarith)
  have hr : δ / 4 < 1 - δ / 2 := by linarith
  have hO₂ : {x : E | |‖x‖ - (1 - δ / 2)| < δ / 4} ⊆ U := fun x hx => hshell x (by
    rw [mem_ofPred_eq, abs_lt] at hx; rw [abs_lt]; constructor <;> linarith [hx.1, hx.2])
  set r := 1 - δ / 2 with hrdef
  have hr0 : 0 < r := by linarith
  obtain ⟨B, hBc, hBfr, hBi, -, -, -, hside⟩ :=
    exists_ball_of_shell hrank hδ (by linarith) (hg.mono hO₁) (hinj.mono hO₁)
  set a := ℓ (g p)
  have hSin : sphere (0 : E) 1 ⊆ U ∩ closedBall 0 1 := subset_inter hSU sphere_subset_closedBall
  have hBa : B ⊆ {y | ℓ y ≤ a} := subset_of_frontier_subset hBc
    (convex_halfSpace_le ℓ.toLinearMap.isLinear a) (isClosed_le ℓ.continuous continuous_const)
    (by rw [hBfr]; exact image_subset_iff.2 fun x hx => htop x (hSin hx))
  have hlt : ∀ y ∈ interior B, ℓ y < a := fun y hy => by
    obtain ⟨z, hz, hyz⟩ := exists_apply_lt_of_mem_nhds hℓ (mem_interior_iff_mem_nhds.1 hy)
    exact hyz.trans_le (hBa hz)
  have hpO : p ∈ {x : E | |‖x‖ - 1| < δ} := by simp [mem_sphere_zero_iff_norm.1 hp, hδ]
  obtain ⟨hin, hout⟩ : g '' {x | ‖x‖ ∈ Ioo (1 - δ) 1} ⊆ interior B ∧
      g '' {x | ‖x‖ ∈ Ioo 1 (1 + δ)} ⊆ Bᶜ := by
    refine hside.resolve_right fun h => ?_
    have hN : g '' {x : E | |‖x‖ - 1| < δ} ⊆ {y | ℓ y ≤ a} := by
      rintro _ ⟨x, hx, rfl⟩
      have hx' := abs_lt.1 (show |‖x‖ - 1| < δ from hx)
      rcases le_or_gt ‖x‖ 1 with h1 | h1
      · exact htop x ⟨hO₁ hx, mem_closedBall_zero_iff.2 h1⟩
      · exact (hlt _ (h.2 (mem_image_of_mem g
          (show ‖x‖ ∈ Ioo 1 (1 + δ) from ⟨h1, by linarith⟩)))).le
    have hopen := (isOpen_image_of_continuousOn_injOn
      (isOpen_lt (continuous_norm.sub continuous_const).abs continuous_const)
      (hg.mono hO₁) (hinj.mono hO₁)).mem_nhds (mem_image_of_mem g hpO)
    obtain ⟨z, hz, hlt'⟩ := exists_apply_lt_of_mem_nhds hℓ hopen
    exact hlt'.not_ge (hN hz)
  -- the inner sphere bounds a ball, the outer side of which holds the image of `p`
  obtain ⟨B', hB'c, hB'fr, -, -, -, ⟨φ, hφ⟩, -⟩ :=
    exists_ball_of_shell hrank (show 0 < δ / 4 by linarith) hr (hg.mono hO₂) (hinj.mono hO₂)
  have hsphere_r : ∀ x ∈ sphere (0 : E) r, g x ∈ interior B := fun x hx => by
    refine hin (mem_image_of_mem g ?_)
    change ‖x‖ ∈ Ioo (1 - δ) 1
    rw [mem_sphere_zero_iff_norm.1 hx]
    constructor <;> linarith
  have hgp : g p ∉ B' := fun h => by
    have hfrlt : ∀ z ∈ frontier B', ℓ z < a := by
      rw [hB'fr]
      rintro _ ⟨x, hx, rfl⟩
      exact hlt _ (hsphere_r x hx)
    obtain ⟨u, hu⟩ : (sphere (0 : E) r).Nonempty := NormedSpace.sphere_nonempty.2 hr0.le
    obtain ⟨z, hz, hzmax⟩ := (hB'c.of_isClosed_subset isClosed_frontier
      hB'c.isClosed.frontier_subset).exists_isMaxOn
      ⟨g u, hB'fr ▸ mem_image_of_mem g hu⟩ ℓ.continuous.continuousOn
    have h1 := subset_of_frontier_subset hB'c (convex_halfSpace_le ℓ.toLinearMap.isLinear (ℓ z))
      (isClosed_le ℓ.continuous continuous_const) (fun w hw => hzmax hw) h
    exact (hfrlt z hz).not_ge h1
  have hA : ∀ x : E, ‖x‖ ∈ Ioc r 1 → g x ∈ B'ᶜ := by
    have hsub : {x : E | ‖x‖ ∈ Ioc r 1} ⊆ U := fun x hx => hshell x (by
      rw [abs_lt]; constructor <;> linarith [hx.1, hx.2])
    have hpre := (isPreconnected_setOf_norm_mem hrank isPreconnected_Ioc
      fun t ht => show (0 : ℝ) < t from hr0.trans ht.1).image g (hg.mono hsub)
    have hor := subset_interior_or_subset_compl hpre hB'c.isClosed (by
      rintro _ ⟨x, hx, rfl⟩ hxfr
      obtain ⟨y, hy, hyx⟩ : g x ∈ g '' sphere 0 r := hB'fr ▸ hxfr
      rw [hinj (hshell y (by
        rw [mem_sphere_zero_iff_norm.1 hy, abs_lt]; constructor <;> linarith)) (hsub hx) hyx] at hy
      exact hx.1.ne' (mem_sphere_zero_iff_norm.1 hy))
    have hpA : p ∈ {x : E | ‖x‖ ∈ Ioc r 1} := by
      rw [mem_ofPred_eq, mem_sphere_zero_iff_norm.1 hp]
      exact ⟨by linarith, le_rfl⟩
    exact fun x hx => (hor.resolve_left fun h => hgp (interior_subset (h (mem_image_of_mem g hpA))))
      (mem_image_of_mem g hx)
  -- the cone
  have hS : ∀ u : sphere (0 : E) 1, r • (u : E) ∈ sphere (0 : E) r := fun u =>
    mem_sphere_zero_iff_norm.2 (by
      rw [norm_smul, mem_sphere_zero_iff_norm.1 u.2, mul_one, Real.norm_of_nonneg hr0.le])
  have hSU' : sphere (0 : E) r ⊆ U := fun x hx => hshell x (by
    rw [mem_sphere_zero_iff_norm.1 hx, abs_lt]; constructor <;> linarith)
  have hgS : ∀ u : sphere (0 : E) 1, g (r • (u : E)) ∈ frontier B' := fun u =>
    hB'fr ▸ mem_image_of_mem g (hS u)
  let θ : sphere (0 : E) 1 → sphere (0 : E) 1 := fun u =>
    ⟨φ ⟨g (r • (u : E)), hB'c.isClosed.frontier_subset (hgS u)⟩,
      mem_sphere_zero_iff_norm.2 ((hφ _).2 (hgS u))⟩
  have hθ : Continuous θ := by
    refine (continuous_subtype_val.comp
      (φ.continuous.comp (Continuous.subtype_mk ?_ _))).subtype_mk _
    exact hg.comp_continuous (continuous_const.smul continuous_subtype_val) fun u => hSU' (hS u)
  have hθi : Function.Injective θ := fun u v h => by
    have hv : (θ u : E) = θ v := congrArg Subtype.val h
    have h' := φ.injective (Subtype.ext hv)
    exact Subtype.ext (smul_right_injective E hr0.ne'
      (hinj (hSU' (hS u)) (hSU' (hS v)) (congrArg Subtype.val h')))
  let Φ : E → E := fun y => if h : y ∈ closedBall (0 : E) 1 then φ.symm ⟨y, h⟩ else 0
  have hΦ : ∀ y (h : y ∈ closedBall (0 : E) 1), Φ y = φ.symm ⟨y, h⟩ := fun y h => dif_pos h
  have hΦc : ContinuousOn Φ (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert continuous_subtype_val.comp φ.symm.continuous using 1
    funext y
    exact hΦ y y.2
  let C : E → E := fun x => Φ (radialMap θ (r⁻¹ • x))
  let G : E → E := fun x => if ‖x‖ ≤ r then C x else g x
  have hrad : ∀ x : E, ‖radialMap θ (r⁻¹ • x)‖ = ‖x‖ / r := fun x => by
    rw [norm_radialMap, norm_smul, norm_inv, Real.norm_of_nonneg hr0.le, div_eq_inv_mul]
  have hradB : ∀ x : E, ‖x‖ ≤ r → radialMap θ (r⁻¹ • x) ∈ closedBall (0 : E) 1 := fun x hx => by
    rw [mem_closedBall_zero_iff, hrad, div_le_one hr0]
    exact hx
  have hCB : ∀ x : E, ‖x‖ ≤ r → C x ∈ B' := fun x hx => by
    simp only [C, hΦ _ (hradB x hx)]
    exact (φ.symm _).2
  have hCg : ∀ x : E, ‖x‖ = r → C x = g x := fun x hx => by
    set u : sphere (0 : E) 1 := ⟨r⁻¹ • x, mem_sphere_zero_iff_norm.2 (by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hr0.le, hx, inv_mul_cancel₀ hr0.ne'])⟩
    have hu : r • (u : E) = x := smul_inv_smul₀ hr0.ne' x
    simp only [C, hΦ _ (hradB x hx.le)]
    have h : (⟨radialMap θ (r⁻¹ • x), hradB x hx.le⟩ : closedBall (0 : E) 1) =
        φ ⟨g (r • (u : E)), hB'c.isClosed.frontier_subset (hgS u)⟩ :=
      Subtype.ext (radialMap_coe θ u)
    rw [h, φ.symm_apply_apply]
    exact congrArg g hu
  have hGg : ∀ x : E, r ≤ ‖x‖ → G x = g x := fun x hx => by
    by_cases h : ‖x‖ ≤ r
    · simp only [G, if_pos h]
      exact hCg x (le_antisymm h hx)
    · simp only [G, if_neg h]
  have hGC : ∀ x : E, ‖x‖ ≤ r → G x = C x := fun x hx => if_pos hx
  have hclU : closedBall (0 : E) 1 ∩ {x | r ≤ ‖x‖} ⊆ U := fun x hx => hshell x (by
    have h1 : r ≤ ‖x‖ := hx.2
    have h2 := mem_closedBall_zero_iff.1 hx.1
    rw [abs_lt]; constructor <;> linarith)
  have hGc : ContinuousOn G (closedBall 0 1) := by
    have hsplit : closedBall (0 : E) 1 =
        closedBall 0 r ∪ closedBall 0 1 ∩ {x | r ≤ ‖x‖} := by
      ext x
      simp only [mem_union, mem_inter_iff, mem_closedBall_zero_iff, mem_ofPred_eq]
      rcases le_total ‖x‖ r with h | h
      · exact ⟨fun _ => Or.inl h, fun _ => by linarith⟩
      · exact ⟨fun h' => Or.inr ⟨h', h⟩, fun h' => h'.elim (fun h'' => by linarith) And.left⟩
    rw [hsplit]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_closedBall
      (isClosed_closedBall.inter (isClosed_le continuous_const continuous_norm))
    · refine ContinuousOn.congr ?_ fun x hx => hGC x (mem_closedBall_zero_iff.1 hx)
      exact hΦc.comp ((continuous_radialMap hθ).comp (continuous_const_smul r⁻¹)).continuousOn
        fun x hx => hradB x (mem_closedBall_zero_iff.1 hx)
    · exact (hg.mono hclU).congr fun x hx => hGg x hx.2
  have hGi : InjOn G (closedBall 0 1) := by
    intro x hx y hy h
    rw [mem_closedBall_zero_iff] at hx hy
    rcases le_or_gt ‖x‖ r with hxr | hxr <;> rcases le_or_gt ‖y‖ r with hyr | hyr
    · rw [hGC x hxr, hGC y hyr] at h
      simp only [C, hΦ _ (hradB x hxr), hΦ _ (hradB y hyr)] at h
      have h' : radialMap θ (r⁻¹ • x) = radialMap θ (r⁻¹ • y) :=
        congrArg Subtype.val (φ.symm.injective (Subtype.ext h))
      have hn : ‖x‖ = ‖y‖ := by
        have := congrArg (fun v : E => ‖v‖) h'
        simp only [hrad] at this
        exact (div_left_inj' hr0.ne').1 this
      rcases eq_or_ne x 0 with rfl | hx0
      · exact (norm_eq_zero.1 (hn.symm.trans norm_zero)).symm
      have hy0 : y ≠ 0 := fun h0 => hx0 (norm_eq_zero.1 (by rw [hn, h0, norm_zero]))
      set u : sphere (0 : E) 1 := ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hx0)⟩
      set v : sphere (0 : E) 1 := ⟨‖y‖⁻¹ • y, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hy0)⟩
      have hxu : ‖x‖ • (u : E) = x := smul_inv_smul₀ (norm_ne_zero_iff.2 hx0) x
      have hyv : ‖y‖ • (v : E) = y := smul_inv_smul₀ (norm_ne_zero_iff.2 hy0) y
      have hx' : r⁻¹ • x = (r⁻¹ * ‖x‖) • (u : E) := by rw [mul_smul, hxu]
      have hy' : r⁻¹ • y = (r⁻¹ * ‖y‖) • (v : E) := by rw [mul_smul, hyv]
      rw [hx', hy',
        radialMap_smul _ (mul_nonneg (inv_nonneg.2 hr0.le) (norm_nonneg _)),
        radialMap_smul _ (mul_nonneg (inv_nonneg.2 hr0.le) (norm_nonneg _)), radialMap_coe,
        radialMap_coe, hn] at h'
      have huv := hθi (Subtype.ext (smul_right_injective E
        (mul_ne_zero (inv_ne_zero hr0.ne') (norm_ne_zero_iff.2 hy0)) h'))
      rw [← hxu, ← hyv, hn, huv]
    · rw [hGC x hxr, hGg y hyr.le] at h
      exact absurd (h ▸ hCB x hxr) (hA y ⟨hyr, hy⟩)
    · rw [hGg x hxr.le, hGC y hyr] at h
      exact absurd (h.symm ▸ hCB y hyr) (hA x ⟨hxr, hx⟩)
    · rw [hGg x hxr.le, hGg y hyr.le] at h
      exact hinj (hclU ⟨mem_closedBall_zero_iff.2 hx, hxr.le⟩)
        (hclU ⟨mem_closedBall_zero_iff.2 hy, hyr.le⟩) h
  -- the image is the ball of the outer sphere
  have hsph : ∀ x ∈ sphere (0 : E) 1, G x = g x := fun x hx =>
    hGg x (by rw [mem_sphere_zero_iff_norm.1 hx]; linarith)
  have hopen : IsOpen (G '' ball 0 1) := isOpen_image_of_continuousOn_injOn isOpen_ball
    (hGc.mono ball_subset_closedBall) (hGi.mono ball_subset_closedBall)
  have havoid : G '' ball 0 1 ⊆ (frontier B)ᶜ := by
    rintro _ ⟨x, hx, rfl⟩ hfr
    rw [hBfr] at hfr
    obtain ⟨y, hy, hyx⟩ := hfr
    rw [← hsph y hy] at hyx
    have := hGi (sphere_subset_closedBall hy) (ball_subset_closedBall hx) hyx
    rw [this] at hy
    exact (mem_ball_zero_iff.1 hx).ne (mem_sphere_zero_iff_norm.1 hy)
  obtain ⟨w, hw⟩ : ∃ w : E, ‖w‖ = 1 - δ / 3 := by
    exact (NormedSpace.sphere_nonempty (x := (0 : E)).2 (show 0 ≤ 1 - δ / 3 by linarith)).imp
      fun w hw => mem_sphere_zero_iff_norm.1 hw
  have hwi : G w ∈ interior B := by
    rw [hGg w (by rw [hw]; linarith)]
    exact hin (mem_image_of_mem g (show ‖w‖ ∈ Ioo (1 - δ) 1 by
      rw [hw]; constructor <;> linarith))
  have hwmem : G w ∈ G '' ball 0 1 :=
    mem_image_of_mem G (mem_ball_zero_iff.2 (by rw [hw]; linarith))
  have hsubint : G '' ball 0 1 ⊆ interior B := by
    have hor := subset_interior_or_subset_compl ((convex_ball (0 : E) 1).isPreconnected.image G
      (hGc.mono ball_subset_closedBall)) hBc.isClosed fun y hy => havoid hy
    exact hor.resolve_right fun h => h hwmem (interior_subset hwi)
  have himg : G '' closedBall 0 1 = G '' ball 0 1 ∪ frontier B := by
    rw [← ball_union_sphere, image_union, hBfr]
    congr 1
    exact image_congr hsph
  have hKc : IsCompact (G '' closedBall 0 1) :=
    (isCompact_closedBall 0 1).image_of_continuousOn hGc
  have hball : G '' ball 0 1 = interior B := by
    refine Subset.antisymm hsubint (hBi.subset_of_closure_inter_subset hopen
      ⟨G w, hwi, hwmem⟩ ?_)
    rintro y ⟨hy, hyi⟩
    have : y ∈ G '' closedBall 0 1 :=
      closure_minimal (image_mono ball_subset_closedBall) hKc.isClosed hy
    rw [himg] at this
    exact this.resolve_right fun h => h.2 hyi
  have hB : G '' closedBall 0 1 = B := by
    rw [himg, hball, ← closure_eq_interior_union_frontier, hBc.isClosed.closure_eq]
  refine ⟨G, hGc, hGi, by rw [hB, hBfr], by rw [hB, hball],
    {x | |‖x‖ - 1| < δ / 2}, isOpen_lt (continuous_norm.sub continuous_const).abs continuous_const,
    fun x hx => by simp [mem_sphere_zero_iff_norm.1 hx, hδ], fun x hx => hO₁ (by
      rw [mem_ofPred_eq] at hx ⊢; linarith), fun x hx => hGg x ?_, fun x hx => ?_⟩
  · have := (abs_lt.1 (show |‖x‖ - 1| < δ / 2 from hx.1)).1
    linarith
  · rw [hB]
    refine hout (mem_image_of_mem g ?_)
    have h1 := abs_lt.1 (show |‖x‖ - 1| < δ / 2 from hx.1)
    have h2 : 1 < ‖x‖ := not_le.1 fun h => hx.2 (mem_closedBall_zero_iff.2 h)
    exact ⟨h2, by linarith⟩

/-- A continuous injective map given near the frontier of a star-shaped compact body extends to a
continuous injective map of the body, equal to it near the frontier, if a linear functional is
largest on the images of the inner points at the image of a point of the frontier. The image of
the body is a compact set bounded by the image of the frontier, and nearby outer points go outside
of it. -/
theorem exists_extension_of_starShaped (hrank : 1 < Module.rank ℝ E) {K : Set E} {c : E}
    (hK : IsCompact K) (hc : c ∈ interior K)
    (hstar : ∀ x ∈ K, ∀ s ∈ Ico (0 : ℝ) 1, c + s • (x - c) ∈ interior K)
    {U : Set E} (hU : IsOpen U) (hKU : frontier K ⊆ U) {g : E → E} (hg : ContinuousOn g U)
    (hinj : InjOn g U) {ℓ : E →L[ℝ] ℝ} (hℓ : ℓ ≠ 0) {p : E} (hp : p ∈ frontier K)
    (htop : ∀ x ∈ U ∩ K, ℓ (g x) ≤ ℓ (g p)) :
    ∃ G : E → E, ContinuousOn G K ∧ InjOn G K ∧ frontier (G '' K) = g '' frontier K ∧
      G '' interior K = interior (G '' K) ∧ IsPreconnected (interior (G '' K)) ∧
      closure (interior (G '' K)) = G '' K ∧
      ∃ V, IsOpen V ∧ frontier K ⊆ V ∧ V ⊆ U ∧ EqOn G g (V ∩ K) ∧
        ∀ x ∈ V \ K, g x ∉ G '' K := by
  obtain ⟨ψ, hψ⟩ := exists_homeomorph_closedBall_of_starShaped hK hc hstar
  have : Nontrivial E := (rank_pos_iff_nontrivial (R := ℝ)).1 (zero_lt_one.trans hrank)
  have hψi : ψ '' interior K = ball 0 1 := by
    rw [ψ.image_interior, hψ, interior_closedBall _ one_ne_zero]
  have hψf : ψ '' frontier K = sphere 0 1 := by
    rw [ψ.image_frontier, hψ, frontier_closedBall _ one_ne_zero]
  have hmem : ∀ x, ψ x ∈ closedBall (0 : E) 1 ↔ x ∈ K := fun x => by
    rw [← hψ, ψ.injective.mem_set_image]
  obtain ⟨G, hGc, hGi, hGfr, hGint, V, hV, hSV, hVU, hVeq, hVout⟩ :=
    exists_extension_closedBall hrank (hU.preimage ψ.symm.continuous)
      (g := g ∘ ψ.symm) (fun y hy => by
        obtain ⟨x, hx, rfl⟩ := hψf.ge hy
        simpa using hKU hx)
      (hg.comp ψ.symm.continuous.continuousOn fun y hy => hy)
      (hinj.comp ψ.symm.injective.injOn fun y hy => hy) hℓ (p := ψ p)
      (hψf ▸ mem_image_of_mem ψ hp) (fun y hy => by
        have h := htop (ψ.symm y) ⟨hy.1, (hmem _).1 (by simpa using hy.2)⟩
        simpa using h)
  have himg : (G ∘ ψ) '' K = G '' closedBall 0 1 := by rw [image_comp, hψ]
  refine ⟨G ∘ ψ, hGc.comp ψ.continuous.continuousOn fun x hx => (hmem x).2 hx,
    hGi.comp ψ.injective.injOn fun x hx => (hmem x).2 hx, ?_, ?_, ?_, ?_,
    ψ ⁻¹' V, hV.preimage ψ.continuous, fun x hx => hSV (hψf ▸ mem_image_of_mem ψ hx),
    fun x hx => by simpa using hVU hx, fun x hx => ?_, fun x hx => ?_⟩
  · rw [himg, hGfr, ← hψf, ← image_comp]
    exact image_congr fun x _ => by simp
  · rw [himg, image_comp, hψi, hGint]
  · rw [himg, ← hGint]
    exact (convex_ball (0 : E) 1).isPreconnected.image G (hGc.mono ball_subset_closedBall)
  · rw [himg, ← hGint]
    refine Subset.antisymm (closure_minimal (image_mono ball_subset_closedBall)
      ((isCompact_closedBall 0 1).image_of_continuousOn hGc).isClosed) ?_
    conv_lhs => rw [← closure_ball (0 : E) one_ne_zero]
    exact ContinuousOn.image_closure (by rwa [closure_ball (0 : E) one_ne_zero])
  · simpa using hVeq ⟨hx.1, (hmem x).2 hx.2⟩
  · rw [himg]
    simpa using hVout (ψ x) ⟨hx.1, fun h => hx.2 ((hmem x).1 h)⟩

end Canon.Smoothing

end
