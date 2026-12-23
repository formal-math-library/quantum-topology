import Canon.Other.Proofs.Lemmas.Manifold.Open.Gluing
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ReciprocalTwist
import Canon.Other.Proofs.Manifold.StandardOrientation
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Gluing a solid torus back along a change of coordinates

The complement of a tube's knot in a compact oriented 3-manifold is glued to the tube along any
change of coordinates of the punctured tube which keeps the distance from the core, and the result
is again compact, Hausdorff and oriented. For the twist by `-n` this is surgery with coefficient
`1 / n`.

## Main results

* `Canon.IsOrientedTube.exists_gluing`
* `Canon.IsSeifertFramedTube.exists_isReciprocalGluing`
-/

noncomputable section

open Set Filter Topology Module Function
open scoped Manifold ContDiff

namespace Canon

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {K : Set M} {τ : Circle × ℂ → M}

namespace IsOrientedTube

/-- A change of coordinates of the solid torus carried to the manifold by a tube. -/
def tubeMap (τ : Circle × ℂ → M) (g : Circle × ℂ → Circle × ℂ) (p : M) : M :=
  τ (g (Function.invFun τ p))

/-- On the tube the carried map is the change of coordinates. -/
theorem tubeMap_tube (hτ : IsOrientedTube o K τ) (g : Circle × ℂ → Circle × ℂ) (q : Circle × ℂ) :
    tubeMap τ g (τ q) = τ (g q) := by
  rw [tubeMap, leftInverse_invFun hτ.isOpenEmbedding.injective]

/-- A point of the tube off the knot has a disc coordinate other than zero. -/
theorem snd_ne_zero (hτ : IsOrientedTube o K τ) {q : Circle × ℂ} (hq : τ q ∉ K) : q.2 ≠ 0 :=
  fun h => hq (hτ.range_core ▸ ⟨q.1, congrArg τ (Prod.ext rfl h.symm)⟩)

/-- A point of the knot lies in the tube, on its core. -/
theorem exists_of_mem (hτ : IsOrientedTube o K τ) {p : M} (hp : p ∈ K) :
    ∃ z : Circle, τ (z, 0) = p := by
  rwa [← hτ.range_core] at hp

/-- The carried map is smooth where the change of coordinates is. -/
theorem contMDiffAt_tubeMap (hτ : IsOrientedTube o K τ) {g : Circle × ℂ → Circle × ℂ}
    {q : Circle × ℂ} (hg : ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ g q) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ (tubeMap τ g) (τ q) := by
  refine (hτ.isLocalDiffeomorph q).contMDiffAt_comp_iff_o.1 ?_
  rw [show tubeMap τ g ∘ τ = τ ∘ g from funext (hτ.tubeMap_tube g)]
  exact (hτ.isLocalDiffeomorph.contMDiff _).comp q hg

/-- Every point of the open solid torus has coordinates. -/
theorem exists_solidTorusCoord (q : Circle × ℂ) : ∃ v, solidTorusCoord v = q :=
  ⟨!₂[(q.1 : ℂ).arg, q.2.re, q.2.im], by simp [solidTorusCoord, Circle.exp_arg]⟩

end IsOrientedTube

open IsOrientedTube

/-- A solid torus glued to the complement of the knot of a tube by a change of coordinates of the
punctured tube which keeps the distance from the core gives a compact oriented manifold. -/
theorem IsOrientedTube.exists_gluing [T2Space M] [CompactSpace M] (hτ : IsOrientedTube o K τ)
    {g g' : Circle × ℂ → Circle × ℂ}
    (hg : ∀ q, q.2 ≠ 0 → ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ g q)
    (hg' : ∀ q, q.2 ≠ 0 → ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ g' q)
    (hn : ∀ q, q.2 ≠ 0 → ‖(g q).2‖ = ‖q.2‖) (hn' : ∀ q, q.2 ≠ 0 → ‖(g' q).2‖ = ‖q.2‖)
    (hgg' : ∀ q, q.2 ≠ 0 → g (g' q) = q) (hg'g : ∀ q, q.2 ≠ 0 → g' (g q) = q) :
    ∃ (N : Type u) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N)
      (_ : IsManifold (𝓡 3) ∞ N) (o' : ManifoldOrientation (𝓡 3) N)
      (σ : Circle × ℂ → N) (ψ : M → N),
      T2Space N ∧ CompactSpace N ∧ IsOpenEmbedding σ ∧
      IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ σ ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ ψ Kᶜ ∧ InjOn ψ Kᶜ ∧
      ψ '' Kᶜ = (range fun z : Circle => σ (z, 0))ᶜ ∧
      (∀ p ∉ K, PreservesOrientationAt o o' ψ p) ∧
      ∀ q, q.2 ≠ 0 → σ q = ψ (τ (g q)) := by
  classical
  have hne : ∀ q, q.2 ≠ 0 → (g q).2 ≠ 0 := fun q hq =>
    norm_ne_zero_iff.1 (by rw [hn q hq]; exact norm_ne_zero_iff.2 hq)
  have hne' : ∀ q, q.2 ≠ 0 → (g' q).2 ≠ 0 := fun q hq =>
    norm_ne_zero_iff.1 (by rw [hn' q hq]; exact norm_ne_zero_iff.2 hq)
  let P : Set M := τ '' {q | q.2 ≠ 0}
  have hP : IsOpen P :=
    hτ.isOpenEmbedding.isOpenMap _ (isOpen_ne.preimage continuous_snd)
  have hPc : IsPreconnected P := by
    refine IsPreconnected.image ?_ _ hτ.isOpenEmbedding.continuous.continuousOn
    rw [show {q : Circle × ℂ | q.2 ≠ 0} = (univ : Set Circle) ×ˢ ({0}ᶜ : Set ℂ) by ext; simp]
    exact isPreconnected_univ.prod
      (isConnected_compl_singleton_of_one_lt_rank (by simp [Complex.rank_real_complex]) 0).2
  let G : PartialDiffeomorph (𝓡 3) (𝓡 3) M M ∞ :=
    { toFun := tubeMap τ g
      invFun := tubeMap τ g'
      source := P
      target := P
      map_source' := by
        rintro _ ⟨q, hq, rfl⟩
        rw [hτ.tubeMap_tube]
        exact mem_image_of_mem τ (hne q hq)
      map_target' := by
        rintro _ ⟨q, hq, rfl⟩
        rw [hτ.tubeMap_tube]
        exact mem_image_of_mem τ (hne' q hq)
      left_inv' := by
        rintro _ ⟨q, hq, rfl⟩
        rw [hτ.tubeMap_tube, hτ.tubeMap_tube, hg'g q hq]
      right_inv' := by
        rintro _ ⟨q, hq, rfl⟩
        rw [hτ.tubeMap_tube, hτ.tubeMap_tube, hgg' q hq]
      open_source := hP
      open_target := hP
      contMDiffOn_toFun := by
        rintro _ ⟨q, hq, rfl⟩
        exact (hτ.contMDiffAt_tubeMap (hg q hq)).contMDiffWithinAt
      contMDiffOn_invFun := by
        rintro _ ⟨q, hq, rfl⟩
        exact (hτ.contMDiffAt_tubeMap (hg' q hq)).contMDiffWithinAt }
  have hbij : ∀ y ∈ P, Bijective (differential (𝓡 3) (𝓡 3) (tubeMap τ g) y) := fun y hy =>
    bijective_differential (n := ∞) ⟨G, hy, fun _ _ => rfl⟩ (by simp)
  have hsm : ∀ y ∈ P, ContMDiffAt (𝓡 3) (𝓡 3) 1 (tubeMap τ g) y := fun y hy =>
    (G.contMDiffOn_toFun.contMDiffAt (hP.mem_nhds hy)).of_le (by simp)
  have hx₀ : τ (1, 1) ∈ P := mem_image_of_mem τ (x := ((1, 1) : Circle × ℂ)) one_ne_zero
  obtain ⟨oB, hoB⟩ : ∃ oB : ManifoldOrientation (𝓡 3) M,
      ∀ y ∈ P, PreservesOrientationAt oB o (tubeMap τ g) y := by
    rcases preservesOrientationAt_or_neg (o := o) (o' := o) (hbij _ hx₀) with hε | hε
    · exact ⟨o, fun y hy => hε.of_isPreconnected hPc hsm hbij hx₀ hy⟩
    · exact ⟨-o, fun y hy => preservesOrientationAt_neg_left_iff.2
        (hε.of_isPreconnected hPc hsm hbij hx₀ hy)⟩
  have hKc : IsClosed K := by
    rw [← hτ.range_core]
    exact (isCompact_range (hτ.isOpenEmbedding.continuous.comp
      (continuous_id.prodMk continuous_const))).isClosed
  let A : TopologicalSpace.Opens M := ⟨Kᶜ, hKc.isOpen_compl⟩
  let B : TopologicalSpace.Opens M := ⟨range τ, hτ.isOpenEmbedding.isOpen_range⟩
  let a₀ : A := ⟨τ (1, 1), hτ.notMem one_ne_zero⟩
  have hmaps : ∀ b : B, (b : M) ∉ K → tubeMap τ g b ∉ K := by
    rintro ⟨_, q, rfl⟩ hb
    rw [hτ.tubeMap_tube]
    exact hτ.notMem (hne q (hτ.snd_ne_zero (q := q) hb))
  let Φ : PartialDiffeomorph (𝓡 3) (𝓡 3) B A ∞ :=
    { toFun := fun b => if hb : (b : M) ∈ K then a₀ else ⟨tubeMap τ g b, hmaps b hb⟩
      invFun := fun a => ⟨tubeMap τ g' a, mem_range_self _⟩
      source := {b | (b : M) ∉ K}
      target := {a | (a : M) ∈ range τ}
      map_source' := fun b hb => by
        rw [mem_ofPred_eq, dif_neg hb]
        exact mem_range_self _
      map_target' := fun a ha => by
        obtain ⟨q, hq⟩ := ha
        show tubeMap τ g' a ∉ K
        rw [← hq, hτ.tubeMap_tube]
        exact hτ.notMem (hne' q (hτ.snd_ne_zero (q := q) (by rw [hq]; exact a.2)))
      left_inv' := by
        rintro ⟨_, q, rfl⟩ hb
        refine Subtype.ext ?_
        show tubeMap τ g' (Subtype.val (dite _ _ _)) = τ q
        rw [dif_neg hb]
        show tubeMap τ g' (tubeMap τ g (τ q)) = τ q
        rw [hτ.tubeMap_tube, hτ.tubeMap_tube, hg'g q (hτ.snd_ne_zero hb)]
      right_inv' := by
        rintro ⟨p, hp⟩ ⟨q, rfl⟩
        have hq : q.2 ≠ 0 := hτ.snd_ne_zero hp
        refine Subtype.ext ?_
        rw [dif_neg (by
          show tubeMap τ g' (τ q) ∉ K
          rw [hτ.tubeMap_tube]; exact hτ.notMem (hne' q hq))]
        show tubeMap τ g (tubeMap τ g' (τ q)) = τ q
        rw [hτ.tubeMap_tube, hτ.tubeMap_tube, hgg' q hq]
      open_source := hKc.isOpen_compl.preimage continuous_subtype_val
      open_target := hτ.isOpenEmbedding.isOpen_range.preimage continuous_subtype_val
      contMDiffOn_toFun := fun b (hb : (b : M) ∉ K) => ContMDiffAt.contMDiffWithinAt (by
        obtain ⟨_, q, rfl⟩ := b
        set f := fun b : B => if hb : (b : M) ∈ K then a₀ else
          (⟨tubeMap τ g b, hmaps b hb⟩ : A)
        have he : Subtype.val ∘ f =ᶠ[𝓝 (⟨τ q, mem_range_self q⟩ : B)]
            tubeMap τ g ∘ Subtype.val := by
          filter_upwards [(hKc.isOpen_compl.preimage continuous_subtype_val).mem_nhds hb]
            with y (hy : (y : M) ∉ K)
          simp only [f, comp_apply, dif_neg hy]
        have hc := ((hτ.contMDiffAt_tubeMap (hg q (hτ.snd_ne_zero hb))).comp
          (⟨τ q, mem_range_self q⟩ : B) contMDiff_subtype_val.contMDiffAt).congr_of_eventuallyEq he
        exact (A.isLocalDiffeomorph_val _).contMDiffAt_of_comp_o
          (IsInducing.subtypeVal.continuousAt_iff.2 hc.continuousAt) hc)
      contMDiffOn_invFun := fun a ha => ContMDiffAt.contMDiffWithinAt (by
        obtain ⟨q, hq⟩ : (a : M) ∈ range τ := ha
        set f := fun a : A => (⟨tubeMap τ g' a, mem_range_self _⟩ : B)
        have hc : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (Subtype.val ∘ f) a := by
          have h1 := hτ.contMDiffAt_tubeMap (hg' q (hτ.snd_ne_zero (q := q) (hq ▸ a.2)))
          rw [hq] at h1
          exact h1.comp a contMDiff_subtype_val.contMDiffAt
        exact (B.isLocalDiffeomorph_val _).contMDiffAt_of_comp_o
          (IsInducing.subtypeVal.continuousAt_iff.2 hc.continuousAt) hc) }
  have hΦval : ∀ (q : Circle × ℂ) (hq : τ q ∉ K),
      (Φ (⟨τ q, mem_range_self q⟩ : B) : M) = τ (g q) := fun q hq => by
    show Subtype.val (dite _ _ _) = _
    rw [dif_neg hq]
    exact hτ.tubeMap_tube _ _
  have hΦ : ∀ b ∈ Φ.source, PreservesOrientationAt (oB.restrict B) (o.restrict A) Φ b := by
    rintro ⟨_, q, rfl⟩ (hb : τ q ∉ K)
    have hd : MDifferentiableAt (𝓡 3) (𝓡 3) Φ (⟨τ q, mem_range_self q⟩ : B) :=
      Φ.mdifferentiableAt (by simp) hb
    have hqP : τ q ∈ P := mem_image_of_mem τ (hτ.snd_ne_zero hb)
    refine PreservesOrientationAt.of_comp_left (o'' := o) (g := Subtype.val)
      (o.isOrientationPreserving_restrict A _) ?_
      (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp)) hd
    have hval : PreservesOrientationAt (oB.restrict B) oB Subtype.val
        (⟨τ q, mem_range_self q⟩ : B) := oB.isOrientationPreserving_restrict B _
    refine (PreservesOrientationAt.comp (f := (Subtype.val : B → M)) (hoB _ hqP) hval
      ((hsm _ hqP).mdifferentiableAt (by simp))
      (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))).congr ?_
    filter_upwards [(hKc.isOpen_compl.preimage continuous_subtype_val).mem_nhds hb]
      with y (hy : (y : M) ∉ K)
    show Subtype.val (dite _ _ _) = _
    rw [dif_neg hy]
    rfl
  let σ : Circle × ℂ → OpenGluing Φ := fun q => OpenGluing.right Φ ⟨τ q, mem_range_self q⟩
  let ψ : M → OpenGluing Φ := fun p =>
    if hp : p ∈ K then σ (1, 0) else OpenGluing.left Φ ⟨p, hp⟩
  have hψA : ψ ∘ Subtype.val = (OpenGluing.left Φ : A → OpenGluing Φ) :=
    funext fun a => dif_neg (c := (a : M) ∈ K) a.2
  have hψc : ∀ p ∉ K, ContMDiffAt (𝓡 3) (𝓡 3) ∞ ψ p := fun p hp => by
    have h1 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (ψ ∘ Subtype.val) (⟨p, hp⟩ : A) := by
      rw [hψA]
      exact OpenGluing.isLocalDiffeomorph_left.contMDiff _
    exact (contMDiffAt_subtype_iff (f := ψ) (U := A) (x := ⟨p, hp⟩)).1 h1
  refine ⟨OpenGluing Φ, inferInstance, inferInstance, inferInstance, OpenGluing.orientation hΦ,
    σ, ψ, ?_, ?_, ?_, ?_, fun p hp => (hψc p hp).contMDiffWithinAt, ?_, ?_, ?_, ?_⟩
  · refine OpenGluing.t2Space fun a (ha : (a : M) ∉ range τ) b hb => ?_
    have hbK : (b : M) ∈ K := not_not.1 hb
    have hT : IsCompact (τ '' (univ ×ˢ Metric.closedBall 0 1)) :=
      (isCompact_univ.prod (isCompact_closedBall _ _)).image hτ.isOpenEmbedding.continuous
    refine ⟨Subtype.val ⁻¹' (τ '' (univ ×ˢ Metric.closedBall 0 1))ᶜ,
      (hT.isClosed.isOpen_compl.preimage continuous_subtype_val).mem_nhds fun ⟨q, _, e⟩ =>
        ha ⟨q, e⟩,
      Subtype.val ⁻¹' (τ '' (univ ×ˢ Metric.ball 0 1)),
      ((hτ.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod Metric.isOpen_ball)).preimage
        continuous_subtype_val).mem_nhds ?_, ?_⟩
    · obtain ⟨z, hz⟩ := hτ.exists_of_mem hbK
      exact ⟨(z, 0), ⟨mem_univ _, Metric.mem_ball_self one_pos⟩, hz⟩
    · rintro ⟨_, q, rfl⟩ ⟨q', hq', e⟩ hx hu
      obtain rfl := hτ.isOpenEmbedding.injective e
      refine hu ⟨g q', ⟨mem_univ _, ?_⟩, (hΦval q' hx).symm⟩
      rw [Metric.mem_closedBall, dist_zero_right, hn q' (hτ.snd_ne_zero hx)]
      exact (mem_ball_zero_iff.1 hq'.2).le
  · refine OpenGluing.compactSpace
      (K := Subtype.val ⁻¹' (τ '' (univ ×ˢ Metric.ball 0 1))ᶜ)
      (K' := Subtype.val ⁻¹' (τ '' (univ ×ˢ Metric.closedBall 0 1))) ?_ ?_ fun x => ?_
    · rw [Subtype.isCompact_iff, image_preimage_eq_of_subset]
      · exact (hτ.isOpenEmbedding.isOpenMap _
          (isOpen_univ.prod Metric.isOpen_ball)).isClosed_compl.isCompact
      · intro p hp
        refine ⟨⟨p, fun hK => hp ?_⟩, rfl⟩
        obtain ⟨z, hz⟩ := hτ.exists_of_mem hK
        exact ⟨(z, 0), ⟨mem_univ _, Metric.mem_ball_self one_pos⟩, hz⟩
    · rw [Subtype.isCompact_iff, image_preimage_eq_of_subset]
      · exact (isCompact_univ.prod (isCompact_closedBall _ _)).image
          hτ.isOpenEmbedding.continuous
      · rintro _ ⟨q, -, rfl⟩
        exact ⟨⟨τ q, mem_range_self q⟩, rfl⟩
    · obtain ⟨a, rfl⟩ | ⟨b, hb, rfl⟩ := OpenGluing.exists_left_or_right x
      · by_cases hab : (a : M) ∈ τ '' (univ ×ˢ Metric.ball 0 1)
        · obtain ⟨q, hq, hqa⟩ := hab
          have hq2 : q.2 ≠ 0 := hτ.snd_ne_zero (q := q) (by rw [hqa]; exact a.2)
          have hq0 : τ (g' q) ∉ K := hτ.notMem (hne' q hq2)
          refine Or.inr ⟨⟨τ (g' q), mem_range_self _⟩, ⟨g' q, ⟨mem_univ _, ?_⟩, rfl⟩, ?_⟩
          · rw [Metric.mem_closedBall, dist_zero_right, hn' q hq2]
            exact (mem_ball_zero_iff.1 hq.2).le
          refine (OpenGluing.left_eq_right_iff.2 ⟨hq0, Subtype.ext ?_⟩).symm
          rw [hΦval _ hq0, hgg' q hq2, hqa]
        · exact Or.inl ⟨a, hab, rfl⟩
      · have hbK : (b : M) ∈ K := not_not.1 hb
        obtain ⟨z, hz⟩ := hτ.exists_of_mem hbK
        exact Or.inr ⟨b, ⟨(z, 0), ⟨mem_univ _, Metric.mem_closedBall_self zero_le_one⟩, hz⟩, rfl⟩
  · exact OpenGluing.isOpenEmbedding_right.comp (.of_comp _ B.isOpenEmbedding' hτ.isOpenEmbedding)
  · intro q
    have hl : IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞
        (fun q => (⟨τ q, mem_range_self q⟩ : B)) q :=
      (B.isLocalDiffeomorph_val _).of_comp
        ((hτ.isOpenEmbedding.continuous.subtype_mk _).continuousAt) (hτ.isLocalDiffeomorph q)
    exact hl.comp (K := 𝓡 3) (P := OpenGluing Φ) (OpenGluing.isLocalDiffeomorph_right _)
  · intro p hp p' hp' e
    simp only [mem_compl_iff] at hp hp'
    simp only [ψ, dif_neg hp, dif_neg hp'] at e
    exact congrArg Subtype.val (OpenGluing.left_injective e)
  · ext y
    constructor
    · rintro ⟨p, hp, rfl⟩ ⟨z, hz⟩
      simp only [mem_compl_iff] at hp
      simp only [ψ, σ, dif_neg hp] at hz
      exact (OpenGluing.left_eq_right_iff.1 hz.symm).1 (hτ.range_core ▸ mem_range_self z)
    · intro hy
      obtain ⟨a, rfl⟩ | ⟨⟨_, q, rfl⟩, hb, rfl⟩ := OpenGluing.exists_left_or_right y
      · exact ⟨a, a.2, dif_neg (c := (a : M) ∈ K) a.2⟩
      · obtain ⟨z, hz⟩ := hτ.exists_of_mem (not_not.1 hb)
        exact absurd ⟨z, congrArg (OpenGluing.right Φ) (Subtype.ext hz)⟩ hy
  · intro p hp
    refine PreservesOrientationAt.of_comp_right (o := o.restrict A) (f := Subtype.val)
      (x := ⟨p, hp⟩) (o.isOrientationPreserving_restrict A _) ?_
      ((hψc p hp).mdifferentiableAt (by simp))
      (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
    rw [hψA]
    exact OpenGluing.isOrientationPreserving_left hΦ _
  · intro q hq
    have hb : τ q ∉ K := hτ.notMem hq
    simp only [ψ, σ, dif_neg (hτ.notMem (hne q hq))]
    rw [OpenGluing.right_of_mem (show (⟨τ q, mem_range_self q⟩ : B) ∈ Φ.source from hb)]
    exact congrArg _ (Subtype.ext (hΦval q hb))

/-- Every surgery with coefficient `1 / n` on a Seifert-framed tube in a compact oriented
3-manifold exists, and is compact and Hausdorff. -/
theorem IsSeifertFramedTube.exists_isReciprocalGluing [T2Space M] [CompactSpace M]
    (h : IsSeifertFramedTube o K τ) (n : ℤ) :
    ∃ (N : Type u) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N)
      (_ : IsManifold (𝓡 3) ∞ N) (o' : ManifoldOrientation (𝓡 3) N)
      (σ : Circle × ℂ → N) (ψ : M → N),
      T2Space N ∧ CompactSpace N ∧ IsReciprocalGluing o o' K n τ σ ψ := by
  obtain ⟨hτ, -⟩ := id h
  obtain ⟨N, _, _, _, o', σ, ψ, hT, hC, hσ, hσd, hψ, hi, him, ho, hglue⟩ :=
    hτ.exists_gluing (g := reciprocalTwist (-n)) (g' := reciprocalTwist n)
      (fun q hq => contMDiffAt_reciprocalTwist (-n) hq)
      (fun q hq => contMDiffAt_reciprocalTwist n hq) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun q _ => by rw [reciprocalTwist_reciprocalTwist, neg_add_cancel, reciprocalTwist_zero])
      (fun q _ => by rw [reciprocalTwist_reciprocalTwist, add_neg_cancel, reciprocalTwist_zero])
  refine ⟨N, inferInstance, inferInstance, inferInstance, o', σ, ψ, hT, hC,
    ⟨h, hσ, hσd, hψ, hi, him, ho, fun z x hx => ?_⟩⟩
  rw [hglue (reciprocalTwist n (z, x)) hx, reciprocalTwist_reciprocalTwist, neg_add_cancel,
    reciprocalTwist_zero]

end Canon

end
