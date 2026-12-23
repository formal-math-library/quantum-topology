import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.LevelSides
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.HandleCutGlue
import Canon.Other.Proofs.Lemmas.Manifold.DehnLemma.TubeCut
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CompactSide
import Canon.Other.Proofs.Lemmas.Topology.InjectiveUnion
import Mathlib.Analysis.Convex.Contractible

/-!
# A disc cut is injective on fundamental groups

The open side is the open cut side and the open middle of the slab, which meet in two open
cylinders with caps taken away, both contractible. So the inclusion of the cut side is injective
on fundamental groups.

## Main results

* `Canon.Chartwise.IsHandleCut.fundamentalGroup_map_injective`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Canon.Chartwise

/-- The glue function is monotone. -/
theorem expNegInvGlue_mono : Monotone expNegInvGlue := fun a b hab => by
  rcases le_total a 0 with ha | ha
  · rw [expNegInvGlue.zero_of_nonpos ha]
    exact expNegInvGlue.nonneg b
  · exact DehnLemma.strictMonoOn_expNegInvGlue.monotoneOn ha (show (0 : ℝ) ≤ b from ha.trans hab)
      hab

/-- The part of the cut solid cylinder at positive times the sign below the height `τ`. -/
def cutHalf (τ σ : ℝ) : Set (ℂ × ℝ) :=
  {p | σ * p.2 ∈ Ioo 0 τ ∧ 0 < handleModel τ p}

/-- Each half of the cut cylinder retracts to an interval of its axis. -/
theorem simplyConnectedSpace_cutHalf {τ σ : ℝ} (hσ : |σ| = 1)
    (hne : (cutHalf τ σ).Nonempty) : SimplyConnectedSpace (cutHalf τ σ) := by
  set J : Set ℝ := {t | ((0 : ℂ), t) ∈ cutHalf τ σ}
  have hle : ∀ {w : ℂ} {t : ℝ}, (w, t) ∈ cutHalf τ σ → ∀ s ∈ Icc (0 : ℝ) 1,
      (s • w, t) ∈ cutHalf τ σ := fun {w t} hp s hs => by
    refine ⟨hp.1, hp.2.trans_le ?_⟩
    have h1 : ‖s • w‖ ≤ ‖w‖ := by
      rw [norm_smul, Real.norm_of_nonneg hs.1]
      exact mul_le_of_le_one_left (norm_nonneg w) hs.2
    exact sub_le_sub_right (sub_le_sub_left (pow_le_pow_left₀ (norm_nonneg _) h1 2) 1) _
  have hJ : ∀ p ∈ cutHalf τ σ, p.2 ∈ J := fun p hp => by
    simpa [J] using hle (w := p.1) (t := p.2) hp 0 (left_mem_Icc.2 zero_le_one)
  have hJo : OrdConnected J := by
    refine ⟨fun a ha b hb t ht => ?_⟩
    have key : ∀ s ∈ J, σ * s ≤ σ * t → σ * t < τ → t ∈ J := fun s hs h1 h2 => by
      have hs0 : 0 < σ * s := hs.1.1
      refine ⟨⟨hs0.trans_le h1, h2⟩, hs.2.trans_le ?_⟩
      refine sub_le_sub_left (mul_le_mul_of_nonneg_left (expNegInvGlue_mono ?_) (by positivity)) _
      have h3 : s ^ 2 ≤ t ^ 2 := by
        have := pow_le_pow_left₀ hs0.le h1 2
        rw [mul_pow, mul_pow, ← sq_abs σ, hσ, one_pow, one_mul, one_mul] at this
        exact this
      simp only [div_pow]
      linarith [div_le_div_of_nonneg_right h3 (sq_nonneg τ)]
    rcases (abs_eq zero_le_one).1 hσ with rfl | rfl
    · exact key a ha (by linarith [ht.1]) ((by linarith [ht.2] : (1 : ℝ) * t ≤ 1 * b).trans_lt
        hb.1.2)
    · exact key b hb (by linarith [ht.2]) ((by linarith [ht.1] : (-1 : ℝ) * t ≤ -1 * a).trans_lt
        ha.1.2)
  obtain ⟨p₀, hp₀⟩ := hne
  have : ContractibleSpace J :=
    (convex_iff_ordConnected.2 hJo).contractibleSpace ⟨p₀.2, hJ p₀ hp₀⟩
  let f : C(cutHalf τ σ, J) := ⟨fun p => ⟨p.1.2, hJ p p.2⟩, by fun_prop⟩
  let g : C(J, cutHalf τ σ) := ⟨fun t => ⟨((0 : ℂ), (t : ℝ)), t.2⟩, by fun_prop⟩
  let H : ContinuousMap.HomotopyEquiv (cutHalf τ σ) J :=
    { toFun := f
      invFun := g
      left_inv := ⟨{
        toFun := fun q => ⟨((q.1 : ℝ) • q.2.1.1, q.2.1.2), hle q.2.2 _ q.1.2⟩
        continuous_toFun := by fun_prop
        map_zero_left := fun p => Subtype.ext (by simp [f, g])
        map_one_left := fun p => Subtype.ext (by simp) }⟩
      right_inv := by
        rw [show f.comp g = ContinuousMap.id J from ContinuousMap.ext fun t => rfl] }
  exact H.simplyConnectedSpace

variable {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {h h₁ : N → ℝ} {e : OpenPartialHomeomorph (ℂ × ℝ) N} {τ : ℝ}

/-- The inclusion of the open cut side in the open side is injective on fundamental groups. -/
theorem IsHandleCut.fundamentalGroup_map_injective (hc : IsHandleCut h e τ h₁)
    (he : IsMeridianChart h e) (x : {y // 0 < h₁ y}) :
    Injective (FundamentalGroup.map
      (⟨fun y => ⟨y, hc.pos_of_pos he y.2⟩, by fun_prop⟩ : C({y // 0 < h₁ y}, {y // 0 < h y})) x) :=
    by
  have hτ := hc.pos
  set R : Set (ℂ × ℝ) := ball 0 1 ×ˢ Ioo (-τ) τ
  have hR : R ⊆ e.source := fun p hp => hc.slab_subset
    ⟨mem_closedBall_zero_iff.2 ((mem_ball_zero_iff.1 hp.1).le.trans (by linarith)),
      Ioo_subset_Icc_self hp.2⟩
  set A : Set N := {y | 0 < h₁ y}
  set B : Set N := e '' R
  have hA : IsOpen A := isOpen_lt continuous_const hc.contMDiff.continuous
  have hB : IsOpen B := e.isOpen_image_of_subset_source (isOpen_ball.prod isOpen_Ioo) hR
  have hBV : B ⊆ {y | 0 < h y} := by
    rintro _ ⟨p, hp, rfl⟩
    exact (he.pos_iff p (hR hp)).2 (mem_ball_zero_iff.1 hp.1)
  have hcov : {y | 0 < h y} ⊆ A ∪ B := by
    intro y hy
    by_cases hs : y ∈ e '' slab τ
    swap
    · exact .inl ((hc.pos_iff y hs).2 hy)
    obtain ⟨p, hp, rfl⟩ := hs
    have hp1 : ‖p.1‖ < 1 := (he.pos_iff p (hc.slab_subset hp)).1 hy
    rcases (abs_le.2 hp.2).lt_or_eq with ht | ht
    · exact .inr ⟨p, ⟨mem_ball_zero_iff.2 hp1, abs_lt.1 ht⟩, rfl⟩
    · refine .inl ((hc.pos_iff_chart p (hc.slab_subset hp)).2 ?_)
      rw [handleModel_of_le hτ ht.ge]
      nlinarith [norm_nonneg p.1]
  -- the two pieces of the intersection are simply connected
  have hI : ∀ (C : Set N) (hC : A ∩ B ⊆ C) (z : (A ∩ B : Set N)),
      Injective (FundamentalGroup.map
        (⟨inclusion hC, continuous_inclusion _⟩ : C((A ∩ B : Set N), C)) z) := by
    intro C hC z
    refine (fundamentalGroup_map_injective_iff _ z).2 fun q _ => ?_
    induction q using Path.Homotopic.Quotient.ind with | mk γ =>
    have hmem : ∀ s, e.symm (γ s) ∈ R ∧ 0 < handleModel τ (e.symm (γ s)) ∧
        e (e.symm (γ s)) = γ s := fun s => by
      obtain ⟨p, hp, hpe⟩ := (γ s).2.2
      rw [← hpe, e.left_inv (hR hp)]
      exact ⟨hp, (hc.pos_iff_chart p (hR hp)).1 (hpe ▸ (γ s).2.1), rfl⟩
    have hne : ∀ s, (e.symm (γ s)).2 ≠ 0 := fun s h0 => by
      have h2 := (hmem s).2.1
      rw [← Prod.mk.eta (p := e.symm (γ s)), h0] at h2
      exact (handleModel_neg _).not_gt h2
    have hcont : Continuous fun s => e.symm (γ s : N) :=
      e.continuousOn_symm.comp_continuous (continuous_subtype_val.comp γ.continuous) fun s => by
        obtain ⟨p, hp, hpe⟩ := (γ s).2.2
        exact hpe ▸ e.map_source (hR hp)
    obtain ⟨σ, hσ, hsign⟩ : ∃ σ : ℝ, |σ| = 1 ∧ ∀ s, 0 < σ * (e.symm (γ s)).2 := by
      have hg : Continuous fun s => (e.symm (γ s : N)).2 := continuous_snd.comp hcont
      rcases (hne 0).lt_or_gt with h0 | h0
      · refine ⟨-1, by simp, fun s => ?_⟩
        by_contra hs
        obtain ⟨u, hu⟩ := intermediate_value_univ 0 s hg
          ⟨h0.le, by nlinarith [not_lt.1 hs]⟩
        exact hne u hu
      · refine ⟨1, by simp, fun s => ?_⟩
        by_contra hs
        obtain ⟨u, hu⟩ := intermediate_value_univ s 0 hg
          ⟨by nlinarith [not_lt.1 hs], h0.le⟩
        exact hne u hu
    have hU : ∀ s, e.symm (γ s) ∈ cutHalf τ σ := fun s => by
      refine ⟨⟨hsign s, lt_of_le_of_lt ?_ (abs_lt.2 (hmem s).1.2)⟩, (hmem s).2.1⟩
      calc σ * (e.symm (γ s)).2 ≤ |σ * (e.symm (γ s)).2| := le_abs_self _
        _ = |(e.symm (γ s)).2| := by rw [abs_mul, hσ, one_mul]
    have := simplyConnectedSpace_cutHalf hσ ⟨_, hU 0⟩
    have hcut : ∀ p ∈ cutHalf τ σ, p ∈ R := fun p hp => by
      refine ⟨mem_ball_zero_iff.2 ?_, abs_lt.1 ?_⟩
      · nlinarith [hp.2.trans_le (handleModel_le τ p), norm_nonneg p.1]
      · calc |p.2| = |σ * p.2| := by rw [abs_mul, hσ, one_mul]
          _ = σ * p.2 := abs_of_pos hp.1.1
          _ < τ := hp.1.2
    let back : C(cutHalf τ σ, (A ∩ B : Set N)) :=
      ⟨fun p => ⟨e p, (hc.pos_iff_chart _ (hR (hcut _ p.2))).2 p.2.2,
        mem_image_of_mem e (hcut _ p.2)⟩,
        (e.continuousOn.comp_continuous continuous_subtype_val
          fun p => hR (hcut _ p.2)).subtype_mk _⟩
    let δ : Path (⟨_, hU 0⟩ : cutHalf τ σ) ⟨_, hU 0⟩ :=
      { toFun := fun s => ⟨e.symm (γ s), hU s⟩
        continuous_toFun := hcont.subtype_mk _
        source' := rfl
        target' := Subtype.ext (by simp) }
    have hz : back ⟨_, hU 0⟩ = z := Subtype.ext ((hmem 0).2.2.trans (by simp))
    obtain ⟨K⟩ := SimplyConnectedSpace.paths_homotopic δ (Path.refl _)
    exact Path.Homotopic.Quotient.eq.2 ⟨{
      toFun := fun q => back (K q)
      continuous_toFun := back.continuous.comp K.continuous
      map_zero_left := fun s => by
        rw [K.apply_zero]
        exact Subtype.ext (hmem s).2.2
      map_one_left := fun s => by
        rw [K.apply_one]
        exact hz
      prop' := fun t s hs => (congrArg back (K.prop' t s hs)).trans
        (Subtype.ext (hmem s).2.2) }⟩
  exact fundamentalGroup_map_injective_of_union_subset hA hB
    (fun y hy => hc.pos_of_pos he hy) hBV hcov
    (fun y _ O hO => exists_simplyConnected_nhds y O hO) (hI A inter_subset_left)
    (hI B inter_subset_right) x

end Canon.Chartwise
