/-
The levels near a compact regular level in a side.
-/
import Canon.Other.Proofs.Lemmas.Manifold.ProductBox
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CyclicStack.GeneralPosition

/-!
# The levels near a compact level in a side

Near a compact regular level of a map in a side, transversal to the edge, the preimage of a small
set of values is the product of the level with the set.

## Main results

* `Manifold3.DoubleSum.exists_levelBox`
-/

noncomputable section

open Set Filter Topology Function Metric
open scoped Manifold ContDiff

namespace Manifold3.DoubleSum

open Canon Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- In a compact neighbourhood of a level in a side the small values are taken regularly and
their preimages are products with the level. -/
theorem exists_levelBox {W W₁ K C : Set N} {h : N → ℝ} {G : N → V} (hW : IsOpen W)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hG : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ G)
    (hC : C = {x | x ∈ W ∧ 0 ≤ h x ∧ G x = 0}) (hK : IsCompact K)
    (hW₁ : IsOpen W₁) (hKh : ∀ x ∈ K, 0 ≤ h x) (hKC : ∀ x ∈ K, G x = 0 → x ∈ C)
    (hCW₁ : C ⊆ W₁) (hW₁K : ∀ x ∈ W₁, 0 ≤ h x → x ∈ K)
    (hreg : ∀ x ∈ C, Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V) G x))
    (hregh : ∀ x ∈ C, h x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V × ℝ) (fun y => (G y, h y)) x)) :
    ∃ r > (0 : ℝ),
      (∀ x ∈ K, ‖G x‖ < r → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V) G x) ∧ x ∈ W₁ ∧
        (h x = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V × ℝ) (fun y => (G y, h y)) x))) ∧
      ∀ A ⊆ ball (0 : V) r, ∃ e : {x | x ∈ K ∧ G x ∈ A} ≃ₜ C × A,
        (∀ x, ((e x).2 : V) = G x.1) ∧ (∀ x, h x.1 = 0 ↔ h (e x).1.1 = 0) ∧
        ∀ x, x.1 ∈ C → (e x).1.1 = x.1 := by
  have hCc : IsCompact C := by
    convert hK.inter_right (isClosed_eq hG.continuous continuous_const) using 1
    ext x
    exact ⟨fun hx => ⟨hW₁K x (hCW₁ hx) (hC.subset hx).2.1, (hC.subset hx).2.2⟩,
      fun hx => hKC x hx.1 hx.2⟩
  obtain ⟨O, hO, hCO, hOW, r₀, hr₀, hbox⟩ := exists_productBox hW hG.contMDiffOn hh.contMDiffOn hC
    hCc hreg hregh
  -- an open set about the level in which all is regular
  set Ω₁ : Set N := interior {x | Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V) G x)}
  set Ω₂ : Set N := {x | h x ≠ 0} ∪
    interior {x | Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V × ℝ) (fun y => (G y, h y)) x)}
  set Ω := O ∩ W₁ ∩ Ω₁ ∩ Ω₂
  have hΩ : IsOpen Ω := ((hO.inter hW₁).inter isOpen_interior).inter
    ((isOpen_ne_fun hh.continuous continuous_const).union isOpen_interior)
  have hCΩ : C ⊆ Ω := fun x hx => by
    refine ⟨⟨⟨hCO hx, hCW₁ hx⟩,
      mem_interior_iff_mem_nhds.2 (eventually_surjective_mfderiv hG (hreg x hx))⟩, ?_⟩
    by_cases h0 : h x = 0
    · exact Or.inr (mem_interior_iff_mem_nhds.2
        (eventually_surjective_mfderiv (hG.prodMk_space hh) (hregh x hx h0)))
    · exact Or.inl h0
  have small : ∀ {Q : Set N}, IsCompact Q → (∀ x ∈ Q, G x = 0 → x ∈ Ω) →
      ∃ r > (0 : ℝ), ∀ x ∈ Q, ‖G x‖ < r → x ∈ Ω := by
    intro Q hQ hQ0
    rcases (Q \ Ω).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun x hx _ => by_contra fun hn => he.subset ⟨hx, hn⟩⟩
    obtain ⟨y, hy, hmin⟩ :=
      (hQ.diff hΩ).exists_isMinOn hne hG.continuous.norm.continuousOn
    refine ⟨‖G y‖, norm_pos_iff.2 fun h0 => hy.2 (hQ0 y hy.1 h0), fun x hx hlt => ?_⟩
    by_contra hn
    exact absurd (isMinOn_iff.1 hmin x ⟨hx, hn⟩) (not_le.2 hlt)
  obtain ⟨r₁, hr₁, hKr⟩ := small hK fun x hx h0 => hCΩ (hKC x hx h0)
  obtain ⟨e, he, heh, hefix⟩ := hbox r₀ ⟨hr₀, le_rfl⟩
  set Q : Set N := (fun q : C × ball (0 : V) r₀ => (e.symm q).1) ''
    (univ ×ˢ (Subtype.val ⁻¹' closedBall (0 : V) (r₀ / 2)))
  have hQc : IsCompact Q := by
    have := isCompact_iff_compactSpace.1 hCc
    refine (isCompact_univ.prod (Topology.IsEmbedding.subtypeVal.isCompact_preimage_iff ?_
      |>.2 (isCompact_closedBall _ _))).image (continuous_subtype_val.comp e.symm.continuous)
    rw [Subtype.range_coe]
    exact closedBall_subset_ball (half_lt_self hr₀)
  have hQmem : ∀ x, x ∈ O → 0 ≤ h x → ‖G x‖ ≤ r₀ / 2 → x ∈ Q := fun x hxO hxh hxG =>
    ⟨e ⟨x, hxO, hxh, mem_ball_zero_iff.2 (hxG.trans_lt (half_lt_self hr₀))⟩,
      ⟨mem_univ _, show ((e _).2 : V) ∈ closedBall (0 : V) (r₀ / 2) by
        rw [he, mem_closedBall_zero_iff]; exact hxG⟩,
      by simp⟩
  obtain ⟨r₂, hr₂, hQr⟩ := small hQc fun x hx h0 => by
    obtain ⟨q, -, rfl⟩ := hx
    exact hCΩ (hC.superset ⟨hOW (e.symm q).2.1, (e.symm q).2.2.1, h0⟩)
  set r := min r₁ (min r₂ (r₀ / 2))
  have hr : 0 < r := lt_min hr₁ (lt_min hr₂ (half_pos hr₀))
  have hmem : ∀ x, ‖G x‖ < r → (x ∈ K ↔ x ∈ O ∧ 0 ≤ h x) := fun x hx => by
    refine ⟨fun hxK => ⟨(hKr x hxK (hx.trans_le (min_le_left _ _))).1.1.1, hKh x hxK⟩,
      fun ⟨hxO, hxh⟩ => ?_⟩
    have hxQ := hQmem x hxO hxh
      (hx.le.trans ((min_le_right _ _).trans (min_le_right _ _)))
    exact hW₁K x (hQr x hxQ (hx.trans_le ((min_le_right _ _).trans (min_le_left _ _)))).1.1.2 hxh
  refine ⟨r, hr, fun x hx hlt => ?_, fun A hA => ?_⟩
  · obtain ⟨⟨⟨-, h1⟩, h2⟩, h3⟩ := hKr x hx (hlt.trans_le (min_le_left _ _))
    exact ⟨interior_subset (s := {x | Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V) G x)}) h2, h1,
      fun h0 => interior_subset (h3.resolve_left fun hn => hn h0)⟩
  have hA' : A ⊆ ball (0 : V) r₀ := hA.trans (ball_subset_ball
    (((min_le_right _ _).trans (min_le_right _ _)).trans (half_le_self hr₀.le)))
  let f : {x | x ∈ K ∧ G x ∈ A} → {x | x ∈ O ∧ 0 ≤ h x ∧ G x ∈ ball (0 : V) r₀} := fun x =>
    ⟨x.1, ((hmem x.1 (mem_ball_zero_iff.1 (hA x.2.2))).1 x.2.1).1, hKh _ x.2.1, hA' x.2.2⟩
  have hf : Continuous f := continuous_subtype_val.subtype_mk _
  let g : C × A → C × ball (0 : V) r₀ := fun q => (q.1, ⟨q.2.1, hA' q.2.2⟩)
  have hg : Continuous g :=
    continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
  have hGz : ∀ q, G (e.symm (g q)).1 = q.2.1 := fun q => by
    rw [← he (e.symm (g q)), e.apply_symm_apply]
  have hin : ∀ q, (e.symm (g q)).1 ∈ {x | x ∈ K ∧ G x ∈ A} := fun q =>
    ⟨(hmem _ (by rw [hGz]; exact mem_ball_zero_iff.1 (hA q.2.2))).2
      ⟨(e.symm (g q)).2.1, (e.symm (g q)).2.2.1⟩, show G _ ∈ A by rw [hGz]; exact q.2.2⟩
  have hout : ∀ x, ((e (f x)).2 : V) ∈ A := fun x => by rw [he]; exact x.2.2
  let E : {x | x ∈ K ∧ G x ∈ A} ≃ₜ C × A :=
    { toFun := fun x => ((e (f x)).1, ⟨_, hout x⟩)
      invFun := fun q => ⟨_, hin q⟩
      left_inv := fun x => Subtype.ext
        (congrArg Subtype.val (e.symm_apply_apply (f x)) :)
      right_inv := fun q => by
        have h1 : e (f ⟨_, hin q⟩) = g q := by
          rw [show f ⟨_, hin q⟩ = e.symm (g q) from Subtype.ext rfl, e.apply_symm_apply]
        exact Prod.ext (congrArg Prod.fst h1 :)
          (Subtype.ext (congrArg (fun p => (p.2 : V)) h1 :))
      continuous_toFun := (continuous_fst.comp (e.continuous.comp hf)).prodMk
        ((continuous_subtype_val.comp (continuous_snd.comp (e.continuous.comp hf))).subtype_mk _)
      continuous_invFun := (continuous_subtype_val.comp (e.symm.continuous.comp hg)).subtype_mk _ }
  exact ⟨E, fun x => he (f x), fun x => heh (f x), fun x hx => hefix (f x) hx⟩

end Manifold3.DoubleSum

end
