/-
The collapse of a manifold onto a component of the manifold after a surgery.
-/
import Canon.Lemmas.Riemannian.Elliptisation.SurgeryEffect
import Canon.Lemmas.Riemannian.Surgery.Existence.Proofs.PostTopology
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Order.Interval.Set.IsoIoo

/-!
# The collapse at a surgery

Let `B` complete the outer part of a closed three-manifold `A` cut along spheres, and let `W` be a
component of `B` over a component `U` of `A` with finite fundamental group.  Each sphere of `W`
separates `U`, so `U` is the part of `W` outside the caps, the spheres and one further side beyond
each of them.  Squeezing each shell radially onto its cap and sending the further sides to the
tips of the caps gives a smooth map `A → B`, which does not increase lengths if neither the
identification nor the squeezing of a shell does.

* `Riemannian.Surgery.exists_isCollapse_of_isCapped`: the collapse onto `W`.
* `Riemannian.Surgery.isSphericalSpaceForm_of_collapse`: so spherical space forms pass back over
  the surgery, as `Riemannian.Extinct.SurgeryEffect` asks.
-/

open Set Metric Topology Function TopologicalSpace Filter
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.Surgery

open Coord (Space)

section Sides

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (Space 3) M]
  {φ : Space 3 → M} {R : ℝ}

/-- In a component with finite fundamental group the middle sphere of a shell has two sides. -/
private theorem exists_sides_of_shell (hR : 1 < R)
    (hφl : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ φ {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R})
    (hφ : InjOn φ {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R}) (U : Opens M) (hU' : IsConnected (U : Set M))
    (hsub : φ '' {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R} ⊆ U) (q : U)
    (hq : Finite (FundamentalGroup U q)) :
    ∃ P N : Set M, IsOpen P ∧ IsOpen N ∧ Disjoint P N ∧ P ∪ N = (U : Set M) \ φ '' sphere 0 1 ∧
      IsPreconnected N ∧ (∀ x, 1 < ‖x‖ → ‖x‖ < R → φ x ∈ P) ∧
      ∀ x, R⁻¹ < ‖x‖ → ‖x‖ < 1 → φ x ∈ N := by
  set Ω : Set (Space 3) := {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R}
  have hR0 : 0 < R := one_pos.trans hR
  have hΩ : IsOpen Ω := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have : ConnectedSpace U := isConnected_iff_connectedSpace.1 hU'
  -- an increasing parametrisation of the interval of radii, one at zero
  let e : ℝ ≃o Ioo (-1 : ℝ) 1 := orderIsoIooNegOneOne ℝ
  let t₀ : ℝ := e.symm ⟨0, by simp⟩
  let ρ : ℝ → ℝ := fun t => Real.exp (Real.log R * (e (t + t₀) : ℝ))
  have hL : 0 < Real.log R := Real.log_pos hR
  have hρ0 : ρ 0 = 1 := by simp [ρ, t₀]
  have hρ : StrictMono ρ := fun s t h => Real.exp_lt_exp.2 (mul_lt_mul_of_pos_left
    (e.strictMono (add_lt_add_left h _)) hL)
  have hρR : ∀ t, R⁻¹ < ρ t ∧ ρ t < R := fun t => by
    obtain ⟨h1, h2⟩ := (e (t + t₀)).2
    constructor
    · rw [← Real.exp_log (inv_pos.2 hR0), Real.log_inv]
      exact Real.exp_lt_exp.2 (by nlinarith)
    · conv_rhs => rw [← Real.exp_log hR0]
      exact Real.exp_lt_exp.2 (by nlinarith)
  have hρsurj : ∀ r, R⁻¹ < r → r < R → ∃ t, ρ t = r := fun r h1 h2 => by
    have hr : 0 < r := (inv_pos.2 hR0).trans h1
    have hl : Real.log r / Real.log R ∈ Ioo (-1 : ℝ) 1 := by
      have h3 := Real.log_lt_log (inv_pos.2 hR0) h1
      have h4 := Real.log_lt_log hr h2
      rw [Real.log_inv] at h3
      exact ⟨(lt_div_iff₀ hL).2 (by linarith), (div_lt_one hL).2 h4⟩
    exact ⟨e.symm ⟨_, hl⟩ - t₀, by simp [ρ, mul_div_cancel₀ _ hL.ne', Real.exp_log hr]⟩
  have hρe : IsOpenEmbedding fun t => (⟨ρ t, Real.exp_pos _⟩ : Ioi (0 : ℝ)) :=
    IsOpenEmbedding.of_comp _ isOpen_Ioi.isOpenEmbedding_subtypeVal
      (Real.isOpenEmbedding_exp.comp ((Homeomorph.mulLeft₀ _ hL.ne').isOpenEmbedding.comp
        (isOpen_Ioo.isOpenEmbedding_subtypeVal.comp
          (e.toHomeomorph.isOpenEmbedding.comp (Homeomorph.addRight t₀).isOpenEmbedding))))
  -- the bicollar
  let pol : sphere (0 : Space 3) 1 × ℝ → Space 3 := fun p => ρ p.2 • (p.1 : Space 3)
  have hpol : IsOpenEmbedding pol := by
    have h := isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp
      ((homeomorphUnitSphereProd (Space 3)).symm.isOpenEmbedding.comp
        (IsOpenEmbedding.id.prodMap hρe))
    exact h
  have hnorm : ∀ p, ‖pol p‖ = ρ p.2 := fun p => by
    rw [norm_smul, mem_sphere_zero_iff_norm.1 p.1.2, mul_one,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  have hpolΩ : ∀ p, pol p ∈ Ω := fun p => by
    show R⁻¹ < ‖pol p‖ ∧ ‖pol p‖ < R
    rw [hnorm]
    exact hρR _
  have hpol_surj : ∀ x ∈ Ω, ∃ p, pol p = x := fun x hx => by
    obtain ⟨t, ht⟩ := hρsurj _ hx.1 hx.2
    have h0 : ‖x‖ ≠ 0 := ((inv_pos.2 hR0).trans hx.1).ne'
    exact ⟨(⟨‖x‖⁻¹ • x, by simp [norm_smul, h0]⟩, t), by simp [pol, ht, smul_smul, h0]⟩
  let c : sphere (0 : Space 3) 1 × ℝ → U := fun p =>
    ⟨φ (pol p), hsub (mem_image_of_mem φ (hpolΩ p))⟩
  have hc : IsOpenEmbedding c := by
    refine IsOpenEmbedding.of_comp _ U.2.isOpenEmbedding_subtypeVal ?_
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      (hφl.contMDiffOn.continuousOn.comp_continuous hpol.continuous hpolΩ)
      (fun p p' h => hpol.injective (hφ (hpolΩ p) (hpolΩ p') h)) fun s hs => ?_
    show IsOpen ((φ ∘ pol) '' s)
    rw [image_comp]
    exact Manifold.isOpen_image_of_isLocalDiffeomorphAt (hpol.isOpenMap s hs)
      fun z hz => hφl ⟨z, by obtain ⟨p, -, rfl⟩ := hz; exact hpolΩ p⟩
  obtain ⟨P, N, hP, hN, hPN, hu, -, hNc, hcP, hcN⟩ :=
    KneserMilnor.exists_sides hc (Manifold3.not_isPreconnected_compl_of_finite hc q hq)
  have hmid : ∀ u : U, (u : M) ∈ φ '' sphere 0 1 ↔ u ∈ range fun v => c (v, 0) := fun u => by
    constructor
    · rintro ⟨x, hx, hxu⟩
      exact ⟨⟨x, hx⟩, Subtype.ext (by simp [c, pol, hρ0, hxu])⟩
    · rintro ⟨v, rfl⟩
      exact ⟨v, v.2, by simp [c, pol, hρ0]⟩
  refine ⟨Subtype.val '' P, Subtype.val '' N, U.2.isOpenMap_subtype_val P hP,
    U.2.isOpenMap_subtype_val N hN, disjoint_image_of_injective Subtype.val_injective hPN, ?_,
    hNc.image _ continuous_subtype_val.continuousOn, fun x h1 h2 => ?_, fun x h1 h2 => ?_⟩
  · rw [← image_union, hu]
    ext y
    constructor
    · rintro ⟨u, hu', rfl⟩
      exact ⟨u.2, fun h => hu' ((hmid u).1 h)⟩
    · rintro ⟨hy, hy'⟩
      exact ⟨⟨y, hy⟩, fun h => hy' ((hmid ⟨y, hy⟩).2 h), rfl⟩
  · obtain ⟨p, rfl⟩ := hpol_surj x ⟨(inv_lt_one_of_one_lt₀ hR).trans h1, h2⟩
    refine ⟨c p, hcP p.1 p.2 (hρ.lt_iff_lt.1 ?_), rfl⟩
    rwa [hρ0, ← hnorm p]
  · obtain ⟨p, rfl⟩ := hpol_surj x ⟨h1, h2.trans hR⟩
    refine ⟨c p, hcN p.1 p.2 (hρ.lt_iff_lt.1 ?_), rfl⟩
    rwa [hρ0, ← hnorm p]

end Sides

variable {A B : ClosedThree.{0}} {ι : Type} [Finite ι] {φ : ι → Space 3 → A.carrier} {R : ℝ}
  {K : Set A.carrier} {jB : B.carrier → A.carrier} {ψ : ι → Space 3 → B.carrier}
  {gA : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
    (fun x : A.carrier => TangentSpace (𝓡 3) x)}
  {gB : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
    (fun x : B.carrier => TangentSpace (𝓡 3) x)} {k : Space 3 → Space 3} {σ : ℝ}

/-- A component stays connected without the closed caps. -/
private theorem isPreconnected_diff_caps (hR : 1 < R) (hB : IsCapped R φ K jB ψ)
    (W : Opens B.carrier) (hW : IsClosed (W : Set B.carrier))
    (hW' : IsConnected (W : Set B.carrier)) :
    IsPreconnected ((W : Set B.carrier) \ ⋃ a, ψ a '' closedBall 0 1) := by
  set F := (W : Set B.carrier) \ ⋃ a, ψ a '' closedBall 0 1
  set collar : Set (Space 3) := {x | 1 < ‖x‖ ∧ ‖x‖ < R}
  have hball : ∀ a, IsOpen (ψ a '' Metric.ball 0 R) := fun a =>
    Manifold.isOpen_image_of_isLocalDiffeomorphAt Metric.isOpen_ball
      fun z hz => hB.isLocalDiffeomorphOn_cap a ⟨z, hz⟩
  have hballW : ∀ a, (ψ a '' Metric.ball 0 R ∩ W).Nonempty → ψ a '' Metric.ball 0 R ⊆ W :=
    fun a h => ((convex_ball _ _).isPreconnected.image _
      (hB.isLocalDiffeomorphOn_cap a).contMDiffOn.continuousOn).subset_isClopen ⟨hW, W.2⟩ h
  have hcol : ∀ a, IsPreconnected (ψ a '' collar) := fun a => by
    have h : IsPreconnected collar := by
      simpa using Manifold.isPreconnected_norm_sub_mem_Ioo one_lt_rank_space (0 : Space 3)
        (b := R) zero_le_one
    exact h.image _ ((hB.isLocalDiffeomorphOn_cap a).contMDiffOn.continuousOn.mono
      fun x hx => mem_ball_zero_iff.2 hx.2)
  obtain ⟨e, he⟩ := exists_norm_eq (Space 3) (le_of_lt (show (0 : ℝ) < (1 + R) / 2 by linarith))
  have hecol : e ∈ collar := ⟨by rw [he]; linarith, by rw [he]; linarith⟩
  intro S T hS hT hsub hS' hT'
  by_contra hne
  have hdisj : Disjoint (F ∩ S) (F ∩ T) :=
    disjoint_left.2 fun x h h' => hne ⟨x, h.1, h.2, h'.2⟩
  have hFo : IsOpen F := W.2.sdiff (hB.isClosed_caps hR)
  have hFcol : ∀ a, ψ a '' Metric.ball 0 R ⊆ W → ψ a '' collar ⊆ F := by
    rintro a ha _ ⟨x, hx, rfl⟩
    exact ⟨ha (mem_image_of_mem _ (mem_ball_zero_iff.2 hx.2)), hB.apply_notMem hR hx.1 hx.2⟩
  -- each collar lies in one part, whose cap is added to it
  let J : Set ι := {a | ψ a '' Metric.ball 0 R ⊆ W ∧ ψ a '' collar ⊆ F ∩ S}
  let J' : Set ι := {a | ψ a '' Metric.ball 0 R ⊆ W ∧ ψ a '' collar ⊆ F ∩ T}
  have hJ : ∀ a, ψ a '' Metric.ball 0 R ⊆ W → a ∈ J ∨ a ∈ J' := fun a ha =>
    ((hcol a).subset_or_subset (hFo.inter hS) (hFo.inter hT) hdisj fun x hx => by
      rw [← inter_union_distrib_left]
      exact ⟨hFcol a ha hx, hsub (hFcol a ha hx)⟩).imp (⟨ha, ·⟩) (⟨ha, ·⟩)
  have hmeet : ∀ a, ∀ x ∈ F ∩ ψ a '' Metric.ball 0 R, x ∈ ψ a '' collar := by
    rintro a _ ⟨hxF, x, hx, rfl⟩
    exact ⟨x, ⟨not_le.1 fun h => hxF.2 (mem_iUnion.2 ⟨a, x, mem_closedBall_zero_iff.2 h, rfl⟩),
      mem_ball_zero_iff.1 hx⟩, rfl⟩
  have hbd : ∀ a b x, x ∈ ψ a '' Metric.ball 0 R → x ∈ ψ b '' Metric.ball 0 R → a = b := by
    rintro a b _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    exact ((Prod.mk.inj (hB.injOn_cap (x₁ := (b, y)) (x₂ := (a, x)) ⟨trivial, hy⟩ ⟨trivial, hx⟩
      hyx)).1).symm
  set S₁ := F ∩ S ∪ ⋃ a ∈ J, ψ a '' Metric.ball 0 R
  set T₁ := F ∩ T ∪ ⋃ a ∈ J', ψ a '' Metric.ball 0 R
  have hd : Disjoint S₁ T₁ := by
    refine disjoint_left.2 ?_
    rintro x (hx | hx) (hx' | hx')
    · exact disjoint_left.1 hdisj hx hx'
    · obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 hx'
      exact disjoint_left.1 hdisj hx (ha.2 (hmeet a x ⟨hx.1, hxa⟩))
    · obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 hx
      exact disjoint_left.1 hdisj (ha.2 (hmeet a x ⟨hx'.1, hxa⟩)) hx'
    · obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 hx
      obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.1 hx'
      obtain rfl := hbd a b x hxa hxb
      exact disjoint_left.1 hdisj (ha.2 (mem_image_of_mem _ hecol))
        (hb.2 (mem_image_of_mem _ hecol))
  have hcov : (W : Set B.carrier) ⊆ S₁ ∪ T₁ := fun x hx => by
    by_cases hxc : x ∈ ⋃ a, ψ a '' closedBall 0 1
    · obtain ⟨a, y, hy, hyx⟩ := mem_iUnion.1 hxc
      have hxa : x ∈ ψ a '' Metric.ball 0 R := ⟨y, Metric.closedBall_subset_ball hR hy, hyx⟩
      rcases hJ a (hballW a ⟨x, hxa, hx⟩) with h | h
      exacts [.inl (.inr (mem_iUnion₂.2 ⟨a, h, hxa⟩)), .inr (.inr (mem_iUnion₂.2 ⟨a, h, hxa⟩))]
    · exact (hsub ⟨hx, hxc⟩).imp (fun h => .inl ⟨⟨hx, hxc⟩, h⟩) fun h => .inl ⟨⟨hx, hxc⟩, h⟩
  obtain ⟨s, hs⟩ := hS'
  obtain ⟨t, ht⟩ := hT'
  rcases hW'.isPreconnected.subset_or_subset
    ((hFo.inter hS).union (isOpen_biUnion fun a _ => hball a))
    ((hFo.inter hT).union (isOpen_biUnion fun a _ => hball a)) hd hcov with h | h
  · exact disjoint_left.1 hd (h ht.1.1) (.inl ht)
  · exact disjoint_left.1 hd (.inl hs) (h hs.1.1)

/-- **The collapse at a surgery.**  If neither the identification of the outer part nor the
squeezing of a shell onto its cap increases lengths, `A` collapses onto each component of `B`
over a component of `A` with finite fundamental group. -/
theorem exists_isCollapse_of_isCapped (hR : 1 < R)
    (hφl : ∀ a, IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ (φ a) {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R})
    (hφ : InjOn (fun p : ι × Space 3 => φ p.1 p.2) (univ ×ˢ {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R}))
    (hKS : Disjoint K (⋃ a, φ a '' sphere 0 1)) (hB : IsCapped R φ K jB ψ)
    (hk : ContDiff ℝ ∞ k) (hk1 : ∀ x, 1 ≤ ‖x‖ → k x = x) (hσ : R⁻¹ < σ)
    (hk0 : ∀ x, ‖x‖ ≤ σ → k x = 0) (hkle : ∀ x, ‖k x‖ ≤ ‖x‖)
    (hiso : ∀ b, b ∉ (⋃ a, ψ a '' closedBall 0 1) → ∀ v,
      gB.inner b v v ≤
        gA.inner (jB b) (mfderiv (𝓡 3) (𝓡 3) jB b v) (mfderiv (𝓡 3) (𝓡 3) jB b v))
    (hcol : ∀ a x, R⁻¹ < ‖x‖ → ‖x‖ < R → ∀ u,
      gB.inner (ψ a (k x)) (mfderiv (𝓡 3) (𝓡 3) (fun y => ψ a (k y)) x u)
          (mfderiv (𝓡 3) (𝓡 3) (fun y => ψ a (k y)) x u) ≤
        gA.inner (φ a x) (mfderiv (𝓡 3) (𝓡 3) (φ a) x u) (mfderiv (𝓡 3) (𝓡 3) (φ a) x u))
    (U : Opens A.carrier) (hU : IsClosed (U : Set A.carrier))
    (hU' : IsConnected (U : Set A.carrier)) (q : U) (hq : Finite (FundamentalGroup U q))
    (W : Opens B.carrier) (hW : IsClosed (W : Set B.carrier))
    (hW' : IsConnected (W : Set B.carrier))
    (hWU : ∀ b ∈ W, b ∉ (⋃ a, ψ a '' closedBall 0 1) → jB b ∈ U) :
    ∃ c, ∃ y ∈ U, Extinct.IsCollapse gA gB c y ∧ c y ∈ W := by
  classical
  set Ω : Set (Space 3) := {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R} with hΩdef
  set caps := ⋃ a, ψ a '' closedBall 0 1 with hcaps
  have hR0 : 0 < R := one_pos.trans hR
  have hR1 : R⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR
  have hΩ : IsOpen Ω := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hφinj : ∀ a, InjOn (φ a) Ω := fun a x hx y hy h =>
    (Prod.mk.inj (hφ (x₁ := (a, x)) (x₂ := (a, y)) ⟨trivial, hx⟩ ⟨trivial, hy⟩ h)).2
  have hsame : ∀ a b x y, x ∈ Ω → y ∈ Ω → φ a x = φ b y → a = b := fun a b x y hx hy h =>
    (Prod.mk.inj (hφ (x₁ := (a, x)) (x₂ := (b, y)) ⟨trivial, hx⟩ ⟨trivial, hy⟩ h)).1
  have hΩc : IsPreconnected Ω := by
    simpa using Manifold.isPreconnected_norm_sub_mem_Ioo one_lt_rank_space (0 : Space 3)
      (b := R) (inv_nonneg.2 hR0.le)
  have hsph : ∀ {x : Space 3}, x ∈ sphere (0 : Space 3) 1 → x ∈ Ω := fun hx =>
    show R⁻¹ < _ ∧ _ < R by rw [mem_sphere_zero_iff_norm.1 hx]; exact ⟨hR1, hR⟩
  have hcol' : ∀ {x : Space 3}, 1 < ‖x‖ → ‖x‖ < R → x ∈ Ω := fun h1 h2 => ⟨hR1.trans h1, h2⟩
  obtain ⟨e, he⟩ := exists_norm_eq (Space 3) (le_of_lt (show (0 : ℝ) < (1 + R) / 2 by linarith))
  have he1 : 1 < ‖e‖ := by rw [he]; linarith
  have heR : ‖e‖ < R := by rw [he]; linarith
  -- the caps of the component and their shells
  let I : Set ι := {a | ψ a 0 ∈ W}
  have hballW : ∀ a ∈ I, ∀ x : Space 3, ‖x‖ < R → ψ a x ∈ W := fun a ha x hx =>
    ((convex_ball (0 : Space 3) R).isPreconnected.image _
      (hB.isLocalDiffeomorphOn_cap a).contMDiffOn.continuousOn).subset_isClopen ⟨hW, W.2⟩
      ⟨ψ a 0, mem_image_of_mem _ (Metric.mem_ball_self hR0), ha⟩
      (mem_image_of_mem _ (mem_ball_zero_iff.2 hx))
  have hinI : ∀ a (x : Space 3), ‖x‖ < R → ψ a x ∈ W → a ∈ I := fun a x hx h =>
    ((convex_ball (0 : Space 3) R).isPreconnected.image _
      (hB.isLocalDiffeomorphOn_cap a).contMDiffOn.continuousOn).subset_isClopen ⟨hW, W.2⟩
      ⟨ψ a x, mem_image_of_mem _ (mem_ball_zero_iff.2 hx), h⟩
      (mem_image_of_mem _ (Metric.mem_ball_self hR0))
  set F := (W : Set B.carrier) \ caps
  set Wk := jB '' F
  have hφWk : ∀ a ∈ I, ∀ x : Space 3, 1 < ‖x‖ → ‖x‖ < R → φ a x ∈ Wk := fun a ha x h1 h2 =>
    ⟨ψ a x, ⟨hballW a ha x h2, hB.apply_notMem hR h1 h2⟩, hB.apply_cap a x h1 h2⟩
  have hWkU : Wk ⊆ U := image_subset_iff.2 fun b hb => hWU b hb.1 hb.2
  have hWkK : Wk ⊆ K := fun x ⟨b, hb, hbx⟩ => hbx ▸ hB.image_eq.subset (mem_image_of_mem jB hb.2)
  have hWkS : ∀ a, Disjoint Wk (φ a '' sphere 0 1) := fun a =>
    hKS.mono hWkK (subset_iUnion (fun a => φ a '' sphere 0 1) a)
  have hshellU : ∀ a ∈ I, φ a '' Ω ⊆ U := fun a ha =>
    (hΩc.image _ (hφl a).contMDiffOn.continuousOn).subset_isClopen ⟨hU, U.2⟩
      ⟨φ a e, mem_image_of_mem _ (hcol' he1 heR), hWkU (hφWk a ha e he1 heR)⟩
  have hFc : IsPreconnected F := isPreconnected_diff_caps hR hB W hW hW'
  have hjc : ContinuousOn jB capsᶜ := hB.isLocalDiffeomorphOn.contMDiffOn.continuousOn
  have hWkc : IsPreconnected Wk := hFc.image _ (hjc.mono fun b hb => hb.2)
  -- the sides
  choose P N hP hN hPN hu hNc hφP hφN using fun a : I =>
    exists_sides_of_shell hR (hφl a) (hφinj a) U hU' (hshellU a a.2) q hq
  have hPU : ∀ a, P a ⊆ (U : Set A.carrier) \ φ a '' sphere 0 1 :=
    fun a => hu a ▸ subset_union_left
  have hNU : ∀ a, N a ⊆ (U : Set A.carrier) \ φ a '' sphere 0 1 :=
    fun a => hu a ▸ subset_union_right
  have hWkP : ∀ a, Wk ⊆ P a := fun a => by
    refine (hWkc.subset_or_subset (hP a) (hN a) (hPN a) fun x hx => ?_).resolve_right fun h => ?_
    · rw [hu a]
      exact ⟨hWkU hx, disjoint_left.1 (hWkS a) hx⟩
    · exact disjoint_left.1 (hPN a) (hφP a e he1 heR) (h (hφWk a a.2 e he1 heR))
  have hshellP : ∀ a b : I, a ≠ b → φ b '' Ω ⊆ P a := fun a b hab => by
    refine ((hΩc.image _ (hφl b).contMDiffOn.continuousOn).subset_or_subset (hP a) (hN a) (hPN a)
      ?_).resolve_right fun h => ?_
    · rw [hu a]
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨hshellU b b.2 (mem_image_of_mem _ hx), ?_⟩
      rintro ⟨y, hy, hyx⟩
      exact hab (Subtype.ext (hsame a b y x (hsph hy) hx hyx))
    · exact disjoint_left.1 (hPN a) (hWkP a (hφWk b b.2 e he1 heR))
        (h (mem_image_of_mem _ (hcol' he1 heR)))
  obtain ⟨e', he'⟩ := exists_norm_eq (Space 3)
    (le_of_lt (show (0 : ℝ) < (R⁻¹ + 1) / 2 by linarith [inv_pos.2 hR0]))
  have hNN : ∀ a b : I, a ≠ b → Disjoint (N a) (N b) := by
    suffices h : ∀ a b : I, a ≠ b → (N a ∩ N b).Nonempty → N a ⊆ N b by
      intro a b hab
      refine disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 fun hn => ?_)
      have he'' : φ b e' ∈ N b := hφN b e' (by rw [he']; linarith) (by rw [he']; linarith)
      exact disjoint_left.1 (hPN a) (hshellP a b hab (mem_image_of_mem _
          (show R⁻¹ < _ ∧ _ < R by rw [he']; constructor <;> linarith)))
        (h b a hab.symm (inter_comm (N a) (N b) ▸ hn) he'')
    intro a b hab hn
    refine ((hNc a).subset_or_subset (hP b) (hN b) (hPN b) fun x hx => ?_).resolve_left
      fun h => hn.elim fun x hx => disjoint_left.1 (hPN b) (h hx.1) hx.2
    rw [hu b]
    refine ⟨(hNU a hx).1, fun hxS => ?_⟩
    exact disjoint_left.1 (hPN a) (hshellP a b hab (image_mono (fun y hy => hsph hy) hxS)) hx
  -- the inverse of the identification
  obtain ⟨bW, hbW⟩ := hW'.1
  have : Nonempty B.carrier := ⟨bW⟩
  obtain ⟨old, holds, -, holdj, hcj, hcinv, -⟩ := hB.exists_old hR
  let g : OpenPartialHomeomorph A.carrier B.carrier := (old.restrOpen W W.2).symm
  have hgs : g.source = Wk := by
    show (old.restrOpen W W.2).target = Wk
    rw [← (old.restrOpen W W.2).image_source_eq_target, old.restrOpen_source, holds]
    show old '' (capsᶜ ∩ (W : Set B.carrier)) = Wk
    rw [holdj, inter_comm]
    rfl
  have hgj : ∀ b ∈ F, g (jB b) = b := fun b hb => by
    show old.symm (jB b) = b
    rw [← holdj]
    exact old.left_inv (holds ▸ hb.2)
  have hWko : IsOpen Wk := hgs ▸ g.open_source
  have hgc : ∀ x ∈ Wk, ContMDiffAt (𝓡 3) (𝓡 3) ∞ g x := by
    rintro _ ⟨b, hb, rfl⟩
    show ContMDiffAt (𝓡 3) (𝓡 3) ∞ old.symm (jB b)
    refine hcinv.contMDiffAt (old.open_target.mem_nhds ?_)
    rw [← holdj]
    exact old.map_source (by rw [holds]; exact hb.2)
  -- the inverses of the shells
  let τ : ι → A.carrier → Space 3 := fun a => invFunOn (φ a) Ω
  have hτ : ∀ a, ∀ z ∈ Ω, τ a (φ a z) = z := fun a z hz => (hφinj a).leftInvOn_invFunOn hz
  have hτd : ∀ a, ∀ z ∈ Ω, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (τ a) (φ a z) := fun a z hz =>
    Manifold.isLocalDiffeomorphAt_invFunOn hΩ (hφinj a) hz (hφl a ⟨z, hz⟩)
  have hψc : ∀ a, ∀ z : Space 3, ‖z‖ < R →
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ (fun y => ψ a (k y)) z := fun a z hz =>
    ((hB.isLocalDiffeomorphOn_cap a ⟨k z, mem_ball_zero_iff.2 ((hkle z).trans_lt hz)⟩).contMDiffAt
      ).comp z hk.contMDiff.contMDiffAt
  have hFo : IsOpen F := W.2.sdiff (hB.isClosed_caps hR)
  have hFne : F.Nonempty := by
    by_contra h
    obtain ⟨a, x, hx, hxb⟩ := mem_iUnion.1
      (not_not.1 fun hbc => h ⟨bW, hbW, hbc⟩ : bW ∈ caps)
    exact h ⟨ψ a e, hballW a (hinI a x (mem_closedBall_zero_iff.1 hx |>.trans_lt hR)
      (hxb ▸ hbW)) e heR, hB.apply_notMem hR he1 heR⟩
  -- two points of the component outside the caps
  obtain ⟨b₀, hb₀⟩ := hFne
  obtain ⟨b₁, hb₁, hb₁ne⟩ : ∃ b ∈ F, b ≠ b₀ := by
    let χ := chartAt (Space 3) b₀
    have hχ : b₀ ∈ χ.source := mem_chart_source _ b₀
    have hnhds : χ.target ∩ χ.symm ⁻¹' F ∈ 𝓝[≠] (χ b₀) :=
      mem_nhdsWithin_of_mem_nhds ((χ.isOpen_inter_preimage_symm hFo).mem_nhds
        ⟨χ.map_source hχ, by rw [mem_preimage, χ.left_inv hχ]; exact hb₀⟩)
    have : (𝓝[≠] (χ b₀)).NeBot := Module.punctured_nhds_neBot ℝ (Space 3) _
    obtain ⟨y, ⟨hy, hyF⟩, hy0⟩ := Filter.nonempty_of_mem (inter_mem hnhds self_mem_nhdsWithin)
    refine ⟨χ.symm y, hyF, fun h => hy0 ?_⟩
    rw [mem_singleton_iff, ← h, χ.right_inv hy]
  let c : A.carrier → B.carrier := fun x =>
    if x ∈ Wk then g x
    else if h : ∃ a : I, x ∈ φ a '' Ω then ψ h.choose (k (τ h.choose x))
    else if h : ∃ a : I, x ∈ N a then ψ h.choose 0
    else b₀
  have hNWk : ∀ a, ∀ x ∈ N a, x ∉ Wk := fun a x hx h => disjoint_left.1 (hPN a) (hWkP a h) hx
  have hcg : ∀ x ∈ Wk, c x = g x := fun x hx => if_pos hx
  have hcφ : ∀ (a : I), ∀ z ∈ Ω, c (φ a z) = ψ a (k z) := fun a z hz => by
    by_cases hzW : φ a z ∈ Wk
    · have hz1 : 1 < ‖z‖ := by
        rcases lt_trichotomy ‖z‖ 1 with h | h | h
        · exact absurd hzW (hNWk a _ (hφN a z hz.1 h))
        · exact absurd hzW fun h' => disjoint_left.1 (hWkS a) h'
            (mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 h))
        · exact h
      rw [hcg _ hzW, hk1 z hz1.le, ← hB.apply_cap a z hz1 hz.2]
      exact hgj _ ⟨hballW a a.2 z hz.2, hB.apply_notMem hR hz1 hz.2⟩
    · have h : ∃ b : I, φ a z ∈ φ b '' Ω := ⟨a, mem_image_of_mem _ hz⟩
      simp only [c, if_neg hzW, dif_pos h]
      obtain ⟨y, hy, hya⟩ := h.choose_spec
      have hb : h.choose = a := Subtype.ext (hsame _ _ y z hy hz hya)
      rw [hb, hτ a z hz]
  have hcN : ∀ (a : I), ∀ x ∈ N a, x ∉ φ a '' {z | σ ≤ ‖z‖ ∧ ‖z‖ ≤ 1} → c x = ψ a 0 := by
    intro a x hx hx'
    by_cases h : ∃ b : I, x ∈ φ b '' Ω
    · obtain ⟨b, z, hz, rfl⟩ := h
      obtain rfl : a = b := by_contra fun hab =>
        disjoint_left.1 (hPN a) (hshellP a b hab (mem_image_of_mem _ hz)) hx
      rw [hcφ a z hz, hk0 z (not_lt.1 fun hlt => hx' (mem_image_of_mem _ ⟨hlt.le, not_lt.1
        fun h1 => disjoint_left.1 (hPN a) (hφP a z h1 hz.2) hx⟩))]
    · have h' : ∃ b : I, x ∈ N b := ⟨a, hx⟩
      simp only [c, if_neg (hNWk a x hx), dif_neg h, dif_pos h']
      have hb : h'.choose = a := by_contra fun hab =>
        disjoint_left.1 (hNN _ _ hab) h'.choose_spec hx
      rw [hb]
  have hcout : ∀ x, x ∉ U → c x = b₀ := fun x hx => by
    have h1 : ¬ ∃ a : I, x ∈ φ a '' Ω := fun ⟨a, ha⟩ => hx (hshellU a a.2 ha)
    have h2 : ¬ ∃ a : I, x ∈ N a := fun ⟨a, ha⟩ => hx (hNU a ha).1
    simp only [c, if_neg (fun h => hx (hWkU h)), dif_neg h1, dif_neg h2]
  -- the component consists of the outer part, the shells and the further sides
  have hUcov : ∀ x ∈ U, x ∈ Wk ∨ ∃ a : I, x ∈ φ a '' sphere 0 1 ∪ N a := by
    set O := Wk ∪ ⋃ a : I, (φ a '' sphere 0 1 ∪ N a)
    have hOU : O ⊆ U := union_subset hWkU (iUnion_subset fun a => union_subset
      ((image_mono fun y hy => hsph hy).trans (hshellU a a.2)) fun y hy => (hNU a hy).1)
    have hOo : IsOpen O := by
      have : O = Wk ∪ ⋃ a : I, (φ a '' Ω ∪ N a) := by
        refine Subset.antisymm (union_subset_union_right _ (iUnion_mono fun a =>
          union_subset_union_left _ (image_mono fun y hy => hsph hy))) (union_subset
          subset_union_left (iUnion_subset fun a => union_subset ?_ ?_))
        · rintro _ ⟨z, hz, rfl⟩
          rcases lt_trichotomy ‖z‖ 1 with h | h | h
          · exact .inr (mem_iUnion.2 ⟨a, .inr (hφN a z hz.1 h)⟩)
          · exact .inr (mem_iUnion.2 ⟨a, .inl (mem_image_of_mem _
              (mem_sphere_zero_iff_norm.2 h))⟩)
          · exact .inl (hφWk a a.2 z h hz.2)
        · exact fun y hy => .inr (mem_iUnion.2 ⟨a, .inr hy⟩)
      rw [this]
      exact hWko.union (isOpen_iUnion fun a => (Manifold.isOpen_image_of_isLocalDiffeomorphAt hΩ
        fun z hz => hφl a ⟨z, hz⟩).union (hN a))
    set r := (1 + R) / 2 with hr
    have hrR : r < R := by linarith
    set F₁ := (W : Set B.carrier) \ ⋃ a : I, ψ a '' Metric.ball 0 r
    have hF₁F : F₁ ⊆ F := fun b hb => ⟨hb.1, fun hbc => by
      obtain ⟨a, y, hy, rfl⟩ := mem_iUnion.1 hbc
      have hy1 := mem_closedBall_zero_iff.1 hy
      exact hb.2 (mem_iUnion.2 ⟨⟨a, hinI a y (hy1.trans_lt hR) hb.1⟩,
        mem_image_of_mem _ (mem_ball_zero_iff.2 (hy1.trans_lt (by linarith)))⟩)⟩
    have hF₁ : IsCompact F₁ := (hW.sdiff (isOpen_iUnion fun a : I =>
      Manifold.isOpen_image_of_isLocalDiffeomorphAt Metric.isOpen_ball fun z hz =>
        hB.isLocalDiffeomorphOn_cap a ⟨z, Metric.ball_subset_ball hrR.le hz⟩)).isCompact
    have hclosed : IsClosed (jB '' F₁ ∪ ⋃ a : I, φ a '' {z | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ r}) := by
      refine (hF₁.image_of_continuousOn (hjc.mono fun b hb => (hF₁F hb).2)).isClosed.union
        (isClosed_iUnion_of_finite fun a => ?_)
      refine (IsCompact.image_of_continuousOn ?_ ((hφl a).contMDiffOn.continuousOn.mono
        fun z hz => ⟨hR1.trans_le hz.1, hz.2.trans_lt hrR⟩)).isClosed
      exact (isCompact_closedBall (0 : Space 3) r).of_isClosed_subset
        ((isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const))
        fun z hz => mem_closedBall_zero_iff.2 hz.2
    have hOc : IsClosed O := by
      have : O = (jB '' F₁ ∪ ⋃ a : I, φ a '' {z | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ r}) ∪
          ⋃ a : I, (φ a '' sphere 0 1 ∪ N a) := by
        refine Subset.antisymm (union_subset ?_ subset_union_right)
          (union_subset (union_subset ((image_mono hF₁F).trans subset_union_left) ?_)
            subset_union_right)
        · rintro _ ⟨b, hb, rfl⟩
          by_cases hb' : b ∈ F₁
          · exact .inl (.inl (mem_image_of_mem _ hb'))
          · obtain ⟨a, z, hz, rfl⟩ := mem_iUnion.1 (not_not.1 fun h => hb' ⟨hb.1, h⟩)
            have hzr := mem_ball_zero_iff.1 hz
            have hz1 : 1 < ‖z‖ := not_le.1 fun h => hb.2
              (mem_iUnion.2 ⟨a, z, mem_closedBall_zero_iff.2 h, rfl⟩)
            exact .inl (.inr (mem_iUnion.2 ⟨a, z, ⟨hz1.le, hzr.le⟩,
              (hB.apply_cap a z hz1 (hzr.trans hrR)).symm⟩))
        · refine iUnion_subset fun a => ?_
          rintro _ ⟨z, ⟨hz, hzr⟩, rfl⟩
          rcases hz.eq_or_lt with h | h
          · exact .inr (mem_iUnion.2 ⟨a, .inl (mem_image_of_mem _
              (mem_sphere_zero_iff_norm.2 h.symm))⟩)
          · exact .inl (hφWk a a.2 z h (hzr.trans_lt hrR))
      rw [this]
      refine hclosed.union (isClosed_iUnion_of_finite fun a => ?_)
      have : φ a '' sphere 0 1 ∪ N a = (U : Set A.carrier) \ P a := by
        ext y
        constructor
        · rintro (hy | hy)
          · exact ⟨hshellU a a.2 (image_mono (fun z hz => hsph hz) hy),
              fun h => (hPU a h).2 hy⟩
          · exact ⟨(hNU a hy).1, fun h => disjoint_left.1 (hPN a) h hy⟩
        · rintro ⟨hyU, hyP⟩
          by_cases hy : y ∈ φ a '' sphere 0 1
          · exact .inl hy
          · exact .inr (((hu a).superset ⟨hyU, hy⟩).resolve_left hyP)
      rw [this]
      exact hU.sdiff (hP a)
    intro x hx
    rcases hU'.isPreconnected.subset_isClopen ⟨hOc, hOo⟩
      ⟨jB b₀, hWkU (mem_image_of_mem _ hb₀), .inl (mem_image_of_mem _ hb₀)⟩ hx with h | h
    exacts [.inl h, .inr (mem_iUnion.1 h)]
  -- the three shapes of the map
  have hσΩ : {z : Space 3 | σ ≤ ‖z‖ ∧ ‖z‖ ≤ 1} ⊆ Ω := fun z hz =>
    ⟨hσ.trans_le hz.1, hz.2.trans_lt hR⟩
  have hshape : ∀ x, (x ∈ Wk ∧ c =ᶠ[𝓝 x] g) ∨
      (∃ (a : I) (z : Space 3), z ∈ Ω ∧ φ a z = x ∧ c =ᶠ[𝓝 x] fun y => ψ a (k (τ a y))) ∨
      ∃ b : B.carrier, c =ᶠ[𝓝 x] fun _ => b := by
    intro x
    by_cases hxU : x ∈ U
    · rcases hUcov x hxU with h | ⟨a, h⟩
      · exact .inl ⟨h, Filter.eventuallyEq_of_mem (hWko.mem_nhds h) hcg⟩
      · by_cases hxa : x ∈ φ a '' Ω
        · obtain ⟨z, hz, rfl⟩ := hxa
          refine .inr (.inl ⟨a, z, hz, rfl, ?_⟩)
          filter_upwards [(Manifold.isOpen_image_of_isLocalDiffeomorphAt hΩ
            fun w hw => hφl a ⟨w, hw⟩).mem_nhds (mem_image_of_mem _ hz)]
          rintro _ ⟨w, hw, rfl⟩
          rw [hcφ a w hw, hτ a w hw]
        · have hxN : x ∈ N a := h.resolve_left fun h' => hxa (image_mono (fun z hz => hsph hz) h')
          have hcl : IsClosed (φ a '' {z | σ ≤ ‖z‖ ∧ ‖z‖ ≤ 1}) := by
            refine (IsCompact.image_of_continuousOn ?_ ((hφl a).contMDiffOn.continuousOn.mono
              hσΩ)).isClosed
            exact (isCompact_closedBall (0 : Space 3) 1).of_isClosed_subset
              ((isClosed_le continuous_const continuous_norm).inter
                (isClosed_le continuous_norm continuous_const))
              fun z hz => mem_closedBall_zero_iff.2 hz.2
          refine .inr (.inr ⟨ψ a 0, ?_⟩)
          filter_upwards [(hN a).mem_nhds hxN, hcl.isOpen_compl.mem_nhds fun h' =>
            hxa (image_mono hσΩ h')] with y hy hy'
            using hcN a y hy hy'
    · exact .inr (.inr ⟨b₀, Filter.eventuallyEq_of_mem (hU.isOpen_compl.mem_nhds hxU) hcout⟩)
  have hcs : ContMDiff (𝓡 3) (𝓡 3) ∞ c := fun x => by
    rcases hshape x with ⟨hx, h⟩ | ⟨a, z, hz, rfl, h⟩ | ⟨b, h⟩
    · exact (hgc x hx).congr_of_eventuallyEq h
    · refine ContMDiffAt.congr_of_eventuallyEq ?_ h
      exact (hψc a _ ((hτ a z hz).symm ▸ hz.2)).comp _ (hτd a z hz).contMDiffAt
    · exact contMDiffAt_const.congr_of_eventuallyEq h
  let nB : B.carrier → Space 3 → ℝ := fun p w => gB.inner p w w
  have hle : ∀ x v, gB.inner (c x) (mfderiv (𝓡 3) (𝓡 3) c x v)
      (mfderiv (𝓡 3) (𝓡 3) c x v) ≤ gA.inner x v v := fun x v => by
    show nB (c x) (mfderiv (𝓡 3) (𝓡 3) c x v) ≤ _
    rcases hshape x with ⟨hx, h⟩ | ⟨a, z, hz, rfl, h⟩ | ⟨b, h⟩
    · obtain ⟨b, hb, rfl⟩ := hx
      rw [h.mfderiv_eq, h.eq_of_nhds, hgj b hb]
      refine (hiso b hb.2 _).trans ?_
      have hd : mfderiv (𝓡 3) (𝓡 3) jB b (mfderiv (𝓡 3) (𝓡 3) g (jB b) v) = v := by
        have h1 : jB ∘ g =ᶠ[𝓝 (jB b)] id := by
          filter_upwards [hWko.mem_nhds (mem_image_of_mem _ hb)] with y hy
          obtain ⟨b', hb', rfl⟩ := hy
          simp [hgj b' hb']
        have h2 := mfderiv_comp (jB b)
          (show MDifferentiableAt (𝓡 3) (𝓡 3) jB (g (jB b)) by
            rw [hgj b hb]
            exact (hB.isLocalDiffeomorphOn ⟨b, hb.2⟩).contMDiffAt.mdifferentiableAt (by simp))
          ((hgc _ (mem_image_of_mem _ hb)).mdifferentiableAt (by simp))
        rw [h1.mfderiv_eq, mfderiv_id, hgj b hb] at h2
        exact (DFunLike.congr_fun h2 v).symm
      exact (congrArg (fun w : Space 3 => gA.inner (jB b) w w) hd).le
    · rw [h.mfderiv_eq, h.eq_of_nhds, hτ a z hz]
      have hd : mfderiv (𝓡 3) (𝓡 3) (φ a) z (mfderiv (𝓡 3) (𝓡 3) (τ a) (φ a z) v) = v := by
        have h1 : φ a ∘ τ a =ᶠ[𝓝 (φ a z)] id := by
          filter_upwards [(Manifold.isOpen_image_of_isLocalDiffeomorphAt hΩ
            fun w hw => hφl a ⟨w, hw⟩).mem_nhds (mem_image_of_mem _ hz)]
          rintro _ ⟨w, hw, rfl⟩
          simp [hτ a w hw]
        have h2 := mfderiv_comp (φ a z)
          (show MDifferentiableAt (𝓡 3) (𝓡 3) (φ a) (τ a (φ a z)) by
            rw [hτ a z hz]
            exact (hφl a ⟨z, hz⟩).contMDiffAt.mdifferentiableAt (by simp))
          ((hτd a z hz).contMDiffAt.mdifferentiableAt (by simp))
        rw [h1.mfderiv_eq, mfderiv_id, hτ a z hz] at h2
        exact (DFunLike.congr_fun h2 v).symm
      have hcomp : mfderiv (𝓡 3) (𝓡 3) (fun y => ψ a (k (τ a y))) (φ a z) v =
          mfderiv (𝓡 3) (𝓡 3) (fun y => ψ a (k y)) z
            (mfderiv (𝓡 3) (𝓡 3) (τ a) (φ a z) v) := by
        have h2 := mfderiv_comp (φ a z)
          (show MDifferentiableAt (𝓡 3) (𝓡 3) (fun y => ψ a (k y)) (τ a (φ a z)) by
            rw [hτ a z hz]
            exact (hψc a z hz.2).mdifferentiableAt (by simp))
          ((hτd a z hz).contMDiffAt.mdifferentiableAt (by simp))
        rw [hτ a z hz] at h2
        exact DFunLike.congr_fun h2 v
      refine le_of_eq_of_le (congrArg (nB _) hcomp) ((hcol a z hz.1 hz.2 _).trans ?_)
      exact (congrArg (fun w : Space 3 => gA.inner (φ a z) w w) hd).le
    · rw [h.mfderiv_eq, mfderiv_const]
      show nB (c x) 0 ≤ _
      rw [show nB (c x) 0 = 0 from (gB.inner (c x) _).map_zero]
      rcases eq_or_ne v 0 with rfl | hv
      · simp
      · exact (gA.pos x v hv).le
  refine ⟨c, jB b₁, hWkU (mem_image_of_mem _ hb₁), ⟨hcs, hle, fun x hx => ?_, Wk, hWko,
    mem_image_of_mem _ hb₁, ?_⟩, ?_⟩
  · rw [hcg _ (mem_image_of_mem _ hb₁), hgj b₁ hb₁] at hx
    by_cases hxU : x ∈ U
    · rcases hUcov x hxU with h | ⟨a, h⟩
      · obtain ⟨b, hb, rfl⟩ := h
        rw [hcg _ (mem_image_of_mem _ hb), hgj b hb] at hx
        rw [hx]
      · by_cases hxa : x ∈ φ a '' Ω
        · obtain ⟨z, hz, rfl⟩ := hxa
          rw [hcφ a z hz] at hx
          have hkz : 1 < ‖k z‖ := not_le.1 fun h' => hb₁.2
            (hx ▸ mem_iUnion.2 ⟨(a : ι), k z, mem_closedBall_zero_iff.2 h', rfl⟩)
          have hz1 : 1 < ‖z‖ := hkz.trans_le (hkle z)
          rw [hk1 z hz1.le] at hx
          rw [← hx, hB.apply_cap a z hz1 hz.2]
        · have hxN : x ∈ N a := h.resolve_left fun h' => hxa (image_mono (fun z hz => hsph hz) h')
          rw [hcN a x hxN fun h' => hxa (image_mono
            hσΩ h')] at hx
          exact absurd (hx ▸ mem_iUnion.2 ⟨(a : ι), 0, Metric.mem_closedBall_self zero_le_one,
            rfl⟩) hb₁.2
    · exact absurd ((hcout x hxU).symm.trans hx).symm hb₁ne
  · have h := g.isOpenEmbedding_restrict
    rw [hgs] at h
    convert h using 1
    exact funext fun x => hcg x x.2
  · rw [hcg _ (mem_image_of_mem _ hb₁), hgj b₁ hb₁]
    exact hb₁.1

/-- **Space forms pass back over a surgery.**  If the discarded components with finite
fundamental groups are spherical space forms, a component with finite fundamental group is one as
soon as the components onto which it collapses are. -/
theorem isSphericalSpaceForm_of_collapse {C : ClosedThree.{0}} {D : Set A.carrier}
    {jC : C.carrier → A.carrier} {ψ' : ι → Space 3 → C.carrier} (hR : 1 < R)
    (hφl : ∀ a, IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ (φ a) {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R})
    (hφ : InjOn (fun p : ι × Space 3 => φ p.1 p.2) (univ ×ˢ {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R}))
    (hKD : Disjoint K D) (hu : K ∪ D = (⋃ a, φ a '' sphere 0 1)ᶜ) (hB : IsCapped R φ K jB ψ)
    (hC : IsCapped R (fun a x => φ a (EuclideanGeometry.inversion 0 1 x)) D jC ψ')
    (hgC : ∀ W : Opens C.carrier, IsClosed (W : Set C.carrier) → IsConnected (W : Set C.carrier) →
      ∀ q : W, Finite (FundamentalGroup W q) → IsSphericalSpaceForm 3 W)
    (hk : ContDiff ℝ ∞ k) (hk1 : ∀ x, 1 ≤ ‖x‖ → k x = x) (hσ : R⁻¹ < σ)
    (hk0 : ∀ x, ‖x‖ ≤ σ → k x = 0) (hkle : ∀ x, ‖k x‖ ≤ ‖x‖)
    (hiso : ∀ b, b ∉ (⋃ a, ψ a '' closedBall 0 1) → ∀ v,
      gB.inner b v v ≤
        gA.inner (jB b) (mfderiv (𝓡 3) (𝓡 3) jB b v) (mfderiv (𝓡 3) (𝓡 3) jB b v))
    (hcol : ∀ a x, R⁻¹ < ‖x‖ → ‖x‖ < R → ∀ u,
      gB.inner (ψ a (k x)) (mfderiv (𝓡 3) (𝓡 3) (fun y => ψ a (k y)) x u)
          (mfderiv (𝓡 3) (𝓡 3) (fun y => ψ a (k y)) x u) ≤
        gA.inner (φ a x) (mfderiv (𝓡 3) (𝓡 3) (φ a) x u) (mfderiv (𝓡 3) (𝓡 3) (φ a) x u))
    (U : Opens A.carrier) (hU : IsClosed (U : Set A.carrier))
    (hU' : IsConnected (U : Set A.carrier)) (q : U) (hq : Finite (FundamentalGroup U q))
    (hnext : ∀ V : Opens B.carrier, IsClosed (V : Set B.carrier) →
      IsConnected (V : Set B.carrier) → (∃ c, ∃ y ∈ U, Extinct.IsCollapse gA gB c y ∧ c y ∈ V) →
      ∀ p : V, Finite (FundamentalGroup V p) → IsSphericalSpaceForm 3 V) :
    IsSphericalSpaceForm 3 U :=
  isSphericalSpaceForm_of_isCapped hR hφ (fun a => (hφl a).contMDiffOn.continuousOn) hKD hu hB hC
    U hU hU'
    (fun W hW hW' hWU => hnext W hW hW' (exists_isCollapse_of_isCapped hR hφl hφ
      (subset_compl_iff_disjoint_right.1 (hu ▸ subset_union_left)) hB hk hk1 hσ hk0 hkle hiso hcol
      U hU hU' q hq W hW hW' hWU))
    hgC q hq

end Riemannian.Surgery

end
