import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.StageImage
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Components
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SegmentNetwork.ArcPhase
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.CollarShift
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Scaffold
import Canon.Other.Proofs.Lemmas.Topology.FibreHomeomorph
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# The scaffold of a side with one stage

A side that is itself a stage, with a connected edge, has a scaffold with one core: the side pushed
in along a collar everywhere but at a disc of the edge, where it sticks out. The sheet is the
shell over arcs that cut the rest of the edge into a plane.

## Main results

* `Canon.Sutured.exists_scaffold_of_collar`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

section Product

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- A map which in a collar is a linear function of the height and of a map of the surface has an
onto differential where that of the latter, with the height added, has onto image. -/
private theorem surjective_mfderiv_of_collar {κ : X × ℝ → N}
    (hκ : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ κ) {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {G : N → V} {B : X → W} {p : X}
    {s : ℝ} (hG : MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) G (κ (p, s)))
    {β : EuclideanSpace ℝ (Fin 2) →L[ℝ] W} (hB : HasMFDerivAt (𝓡 2) 𝓘(ℝ, W) B p β)
    {L : ℝ × W →L[ℝ] V}
    (hev : G ∘ κ =ᶠ[𝓝 (p, s)] fun z => L (z.2, B z.1))
    (hL : ∀ y, ∃ v u, L (v, β u) = y) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V) G (κ (p, s))) := by
  let T : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) κ (p, s)
  let M : EuclideanSpace ℝ (Fin 3) →L[ℝ] V := mfderiv (𝓡 3) 𝓘(ℝ, V) G (κ (p, s))
  have h1 : HasMFDerivAt ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ, V) (G ∘ κ) (p, s) (M.comp T) :=
    hG.hasMFDerivAt.comp (p, s) ((hκ.contMDiff _).mdifferentiableAt (by simp)).hasMFDerivAt
  have hs : HasMFDerivAt ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ, ℝ × W) (fun z : X × ℝ => (z.2, B z.1)) (p, s)
      ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).prod
        (β.comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ))) := by
    have ha := hasMFDerivAt_snd (I := 𝓡 2) (I' := 𝓘(ℝ)) (p, s)
    have hb := hB.comp (p, s) (hasMFDerivAt_fst (I := 𝓡 2) (I' := 𝓘(ℝ)) (p, s))
    exact ⟨ha.1.prodMk hb.1, ha.2.prodMk hb.2⟩
  have h2 := ((L.hasFDerivAt (x := (s, B p))).hasMFDerivAt.comp (p, s) hs).congr_of_eventuallyEq hev
  intro y
  obtain ⟨v, u, hy⟩ := hL y
  exact ⟨T (u, v), (DFunLike.congr_fun (hasMFDerivAt_unique h1 h2) (u, v)).trans hy⟩

end Product

namespace Sutured

variable {N : Type} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {h : N → ℝ}
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]

/-- A side that is a stage, with the edge a connected surface with a collar, has a scaffold with one
core, an image of the side in any neighbourhood of it containing the collar, the sheet map being
minus one outside. -/
theorem exists_scaffold_of_collar {κ : X × ℝ → N}
    (hκ : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ κ) (hi : Injective κ)
    (hpos : ∀ p s, 0 < h (κ (p, s)) ↔ 0 < s) (hzero : ∀ p s, h (κ (p, s)) = 0 ↔ s = 0)
    (hrange : {x | h x = 0} ⊆ range κ) (hh : Chartwise.IsCompactSide h)
    (hs : Chartwise.IsStage {x | 0 ≤ h x} h) {U : Set N} (hside : {x | 0 ≤ h x} ⊆ U)
    (hKU : κ '' (univ ×ˢ Icc (-2) 2) ⊆ U) :
    ∃ S : Scaffold h, ((∀ i, {x | 0 ≤ S.core i x} ⊆ U) ∧ ∀ x ∉ U, S.disc x = -1) ∧ S.card = 1 ∧
      ∀ i, ∃ Φ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, S.core i = h ∘ Φ.symm := by
  classical
  obtain ⟨c⟩ := nonempty_discArcs (X := X)
  obtain ⟨a, ha, hab, haw, hneg, hsph, hareg⟩ := c.exists_profile
  obtain ⟨f, hf, hf1, hfd, hfa⟩ := c.exists_phase ha haw hneg
  obtain ⟨Φ, hΦfix, hΦκ⟩ := exists_collarShift hκ hi ha hab
  set D := c.plane
  set r := c.radius
  have hr : 0 < r := c.radius_pos
  have hDc : Continuous D := c.isLocalDiffeomorph.contMDiff.continuous
  have hκc : Continuous κ := hκ.contMDiff.continuous
  have hκo : IsOpenEmbedding κ := hκ.isOpenEmbedding hi
  set k : N → ℝ := fun x => h (Φ.symm x)
  have hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k := hh.contMDiff.comp Φ.symm.contMDiff
  have hkκ : ∀ p s, (0 < k (κ (p, s)) ↔ a p < s) ∧ (k (κ (p, s)) = 0 ↔ s = a p) := fun p s => by
    obtain ⟨t, ht, ht1, ht2⟩ := hΦκ p s
    simp only [k, ht, hpos, hzero, ht1, ht2, and_self]
  have hkle : ∀ p s, k (κ (p, s)) ≤ 0 ↔ s ≤ a p := fun p s => by
    rw [← not_lt, (hkκ p s).1, not_lt]
  have hhle : ∀ p s, (0 ≤ h (κ (p, s)) ↔ 0 ≤ s) ∧ (h (κ (p, s)) ≤ 0 ↔ s ≤ 0) := fun p s =>
    ⟨by rw [le_iff_lt_or_eq, le_iff_lt_or_eq, hpos, eq_comm, hzero, @eq_comm _ (0 : ℝ)],
      by rw [← not_lt, hpos, not_lt]⟩
  have hkout : ∀ x ∉ range κ, k x = h x := fun x hx => by
    simp only [k, (hΦfix x fun h' => hx (image_subset_range _ _ h')).1]
  have hhout : ∀ x ∉ range κ, h x ≠ 0 := fun x hx h0 => hx (hrange h0)
  -- the sheet map
  obtain ⟨χ, hχ, hχ1, hχc, hχs⟩ := exists_contDiff_bump (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
    (isOpen_Ioo (a := (-2 : ℝ)) (b := 2)) (Icc_subset_Ioo (by norm_num) (by norm_num))
  set K := κ '' (univ ×ˢ Icc (-2 : ℝ) 2)
  have hKc : IsClosed K := ((isCompact_univ.prod isCompact_Icc).image hκc).isClosed
  have : Nonempty (X × ℝ) := ⟨(Classical.arbitrary X, 0)⟩
  let ψ : N → ℂ := fun x =>
    if x ∈ range κ then χ (invFun κ x).2 • (f (invFun κ x).1 + 1) - 1 else -1
  have hψκ : ∀ p s, ψ (κ (p, s)) = χ s • (f p + 1) - 1 := fun p s => by
    dsimp only [ψ]
    rw [if_pos (mem_range_self _), leftInverse_invFun hi]
  have hψout : ∀ x ∉ K, ψ x = -1 := fun x hx => by
    by_cases hx' : x ∈ range κ
    · obtain ⟨⟨p, s⟩, rfl⟩ := hx'
      rw [hψκ, image_eq_zero_of_notMem_tsupport fun h' =>
        hx (mem_image_of_mem κ ⟨mem_univ p, Ioo_subset_Icc_self (hχs h')⟩)]
      simp
    · exact if_neg hx'
  have hψs : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ ψ := fun x => by
    by_cases hx : x ∈ range κ
    · have hinv := (contMDiffOn_invFun_of_isLocalDiffeomorph hκ hi).contMDiffAt
        (hκ.isOpen_range.mem_nhds hx)
      refine ((((hχ.contMDiff.comp contMDiff_snd).contMDiffAt.comp x hinv).smul
        ((((hf.comp contMDiff_fst).contMDiffAt.comp x hinv)).add
          (contMDiffAt_const (c := (1 : ℂ))))).sub
        (contMDiffAt_const (c := (1 : ℂ)))).congr_of_eventuallyEq ?_
      exact eventually_of_mem (hκ.isOpen_range.mem_nhds hx) fun y hy => if_pos hy
    · exact contMDiffAt_const.congr_of_eventuallyEq (eventually_of_mem (hKc.isOpen_compl.mem_nhds
        fun h' => hx (image_subset_range _ _ h')) hψout)
  have hψ0 : ∀ p s, |s| ≤ 1 → ψ (κ (p, s)) = f p := fun p s hs => by
    simp [hψκ, hχ1.self_of_nhdsSet s (abs_le.1 hs)]
  -- the part off the core
  have hoff : ∀ x, x ∈ offCoresOf h (fun _ : Fin 1 => k) ↔
      ∃ p s, κ (p, s) = x ∧ 0 ≤ s ∧ s ≤ a p := fun x => by
    constructor
    · rintro ⟨h0, hk0⟩
      by_cases hx : x ∈ range κ
      · obtain ⟨⟨p, s⟩, rfl⟩ := hx
        exact ⟨p, s, rfl, (hhle p s).1.1 h0, (hkle p s).1 (hk0 0)⟩
      · exact absurd (le_antisymm ((hkout x hx).symm.le.trans (hk0 0)) h0) (hhout x hx)
    · rintro ⟨p, s, rfl, h0, h1⟩
      exact ⟨(hhle p s).1.2 h0, fun _ => (hkle p s).2 h1⟩
  have hsmall : ∀ {p s}, 0 ≤ s → s ≤ a p → |s| ≤ 1 := fun {p s} h0 h1 => by
    rw [abs_of_nonneg h0]
    linarith [(abs_lt.1 (hab p)).2]
  have hsheet : ∀ x, x ∈ sheetOf h (fun _ : Fin 1 => k) ψ ↔
      ∃ q, ∃ p ∈ c.arc q, ∃ s, κ (p, s) = x ∧ 0 ≤ s ∧ s ≤ a p := fun x => by
    constructor
    · rintro ⟨hx, h1⟩
      obtain ⟨p, s, rfl, h0, hsa⟩ := (hoff x).1 hx
      rw [mem_preimage, hψ0 p s (hsmall h0 hsa), mem_singleton_iff,
        (hf1 p (h0.trans hsa)).2, mem_iUnion] at h1
      obtain ⟨q, hq⟩ := h1
      exact ⟨q, p, hq, s, rfl, h0, hsa⟩
    · rintro ⟨q, p, hq, s, rfl, h0, hsa⟩
      refine ⟨(hoff _).2 ⟨p, s, rfl, h0, hsa⟩, ?_⟩
      rw [mem_preimage, hψ0 p s (hsmall h0 hsa), mem_singleton_iff, (hf1 p (h0.trans hsa)).2]
      exact mem_iUnion.2 ⟨q, hq⟩
  -- transversality
  let B : X → ℝ × ℝ := fun p => (a p, (f p).im)
  let S : N → ℝ := fun x => (invFun κ x).2
  let A : N → ℝ := fun x => (invFun κ x).2 - a (invFun κ x).1
  let I : N → ℝ := fun x => (ψ x).im
  have hIs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ I := Complex.imCLM.contMDiff.comp hψs
  have hinv : ∀ z, ContMDiffAt (𝓡 3) ((𝓡 2).prod 𝓘(ℝ)) ∞ (invFun κ) (κ z) := fun z =>
    (contMDiffOn_invFun_of_isLocalDiffeomorph hκ hi).contMDiffAt
      (hκ.isOpen_range.mem_nhds (mem_range_self z))
  have hSd : ∀ z, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) S (κ z) := fun z =>
    (contMDiff_snd.contMDiffAt.comp (κ z) (hinv z)).mdifferentiableAt (by simp)
  have hAd : ∀ z, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) A (κ z) := fun z =>
    ((contMDiff_snd.contMDiffAt.comp (κ z) (hinv z)).sub
      ((ha.comp contMDiff_fst).contMDiffAt.comp (κ z) (hinv z))).mdifferentiableAt (by simp)
  have hId : ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) I x := fun x =>
    (hIs x).mdifferentiableAt (by simp)
  have hhd : ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) h x := fun x =>
    (hh.contMDiff x).mdifferentiableAt (by simp)
  have hkd : ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) k x := fun x =>
    (hk x).mdifferentiableAt (by simp)
  have hSκ : ∀ z, S (κ z) = z.2 := fun z => by simp [S, leftInverse_invFun hi z]
  have hAκ : ∀ z, A (κ z) = z.2 - a z.1 := fun z => by simp [A, leftInverse_invFun hi z]
  have hIκ : ∀ p s, |s| < 1 → ∀ᶠ z in 𝓝 (p, s), I (κ z) = (f z.1).im := fun p s hs => by
    filter_upwards [(continuous_abs.comp continuous_snd).continuousAt.eventually_lt
      continuousAt_const hs] with z hz
    simp only [I, hψ0 z.1 z.2 hz.le]
  let dA : X → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := fun p => mfderiv (𝓡 2) 𝓘(ℝ, ℝ) a p
  let dI : X → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := fun p =>
    mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun y => (f y).im) p
  have hB : ∀ p, HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ) B p ((dA p).prod (dI p)) := fun p => by
    have h1 := ((ha p).mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)).hasMFDerivAt
    have h2 := (((Complex.imCLM.contMDiff.comp hf) p).mdifferentiableAt
      (by simp : (∞ : ℕ∞ω) ≠ 0)).hasMFDerivAt
    exact ⟨h1.1.prodMk h2.1, h1.2.prodMk h2.2⟩
  have swapS : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {G : N → V} {p : X},
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) G (κ (p, (0 : ℝ))) →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × V) (fun y => (S y, G y)) (κ (p, 0))) →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × V) (fun y => (h y, G y)) (κ (p, 0))) :=
    fun hG hsur => surjective_mfderiv_prodMk_congr (hSd _) (hhd _) hG (hSκ _) ((hzero _ _).2 rfl)
      (hh.regular _ ((hzero _ _).2 rfl))
      (eventually_of_mem (hκo.isOpen_range.mem_nhds (mem_range_self _)) fun y hy hy0 => by
        obtain ⟨⟨q, t⟩, rfl⟩ := hy
        exact ((hpos q t).2 (by rwa [hSκ] at hy0)).le) hsur
  have hkreg : ∀ x, k x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k x ≠ 0 := (hh.image Φ).regular
  have swapA : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {G : N → V} {p : X} {s : ℝ},
      s = a p → MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) G (κ (p, s)) →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × V) (fun y => (A y, G y)) (κ (p, s))) →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × V) (fun y => (k y, G y)) (κ (p, s))) :=
    fun hsa hG hsur => surjective_mfderiv_prodMk_congr (hAd _) (hkd _) hG
      (by rw [hAκ, hsa, sub_self]) ((hkκ _ _).2.2 hsa) (hkreg _ ((hkκ _ _).2.2 hsa))
      (eventually_of_mem (hκo.isOpen_range.mem_nhds (mem_range_self _)) fun y hy hy0 => by
        obtain ⟨⟨q, t⟩, rfl⟩ := hy
        rw [hAκ, sub_pos] at hy0
        exact ((hkκ q t).1.2 hy0).le) hsur
  let π₁ : ℝ × ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let π₂ : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let π₃ : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hswap : Surjective (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ : ℝ × ℝ →L[ℝ] ℝ × ℝ) :=
    fun v => ⟨(v.2, v.1), rfl⟩
  have hperm : Surjective (π₂.prod (π₁.prod π₃)) := fun v => ⟨(v.2.1, v.1, v.2.2), rfl⟩
  -- the height and the core
  have hhk : ∀ p, a p = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h y, k y)) (κ (p, 0))) := fun p hp => by
    have h1 : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (S y, A y)) (κ (p, 0))) := by
      refine surjective_mfderiv_of_collar hκ ((hSd _).prodMk_space (hAd _)) (hB p)
        (L := π₁.prod (π₁ - π₂)) (Eventually.of_forall fun z => by simp [π₁, π₂, B, hSκ, hAκ])
        fun y => ?_
      obtain ⟨u, hu⟩ : ∃ u, dA p u ≠ 0 := by
        by_contra! hall
        exact hareg p hp (ContinuousLinearMap.ext hall)
      refine ⟨y.1, ((y.1 - y.2) / dA p u) • u, ?_⟩
      rw [map_smul]
      refine Prod.ext rfl ?_
      show y.1 - (y.1 - y.2) / dA p u * dA p u = y.2
      rw [div_mul_cancel₀ _ hu, sub_sub_cancel]
    have h2 := surjective_mfderiv_clm_comp ((hhd _).prodMk_space (hAd _)) hswap
      (swapS (hAd _) h1)
    exact surjective_mfderiv_clm_comp ((hkd _).prodMk_space (hhd _)) hswap
      (swapA hp.symm (hhd _) h2)
  -- the phase with each
  have hI : ∀ q, ∀ p ∈ c.arc q, ∀ w : ℝ, ∃ u, dI p u = w := fun q p hp w => by
    obtain ⟨u, hu⟩ : ∃ u, dI p u ≠ 0 := by
      by_contra! hall
      exact hfd p (mem_iUnion.2 ⟨q, hp⟩) (ContinuousLinearMap.ext hall)
    refine ⟨(w / dI p u) • u, ?_⟩
    rw [map_smul]
    exact div_mul_cancel₀ _ hu
  have hlt : ∀ {p s}, 0 ≤ s → s ≤ a p → |s| < 1 := fun {p s} h0 h1 => by
    rw [abs_of_nonneg h0]
    exact h1.trans_lt (abs_lt.1 (hab p)).2
  have hIreg : ∀ q, ∀ p ∈ c.arc q, ∀ s, |s| < 1 →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) I (κ (p, s)) ≠ 0 := fun q p hp s hs h0 => by
    have hsur := surjective_mfderiv_of_collar hκ (hId (κ (p, s))) (hB p) (L := π₃)
      ((hIκ p s hs).mono fun z hz => by simpa [π₃, B] using hz) fun y => by
        obtain ⟨u, hu⟩ := hI q p hp y
        exact ⟨0, u, hu⟩
    obtain ⟨v, hv⟩ := hsur (1 : ℝ)
    rw [h0] at hv
    exact zero_ne_one (α := ℝ) hv
  have hhI : ∀ q, ∀ p ∈ c.arc q,
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h y, I y)) (κ (p, 0))) := fun q p hp =>
    swapS (hId _) (surjective_mfderiv_of_collar hκ ((hSd _).prodMk_space (hId _)) (hB p)
      (L := π₁.prod π₃) ((hIκ p 0 (by norm_num)).mono fun z hz => by simp [π₁, π₃, B, hSκ, hz])
      fun y => by
        obtain ⟨u, hu⟩ := hI q p hp y.2
        exact ⟨y.1, u, Prod.ext rfl hu⟩)
  have hkI : ∀ q, ∀ p ∈ c.arc q, ∀ s, |s| < 1 → s = a p →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (k y, I y)) (κ (p, s))) :=
    fun q p hp s hs hsa => swapA hsa (hId _)
      (surjective_mfderiv_of_collar hκ ((hAd _).prodMk_space (hId _)) (hB p)
        (L := (π₁ - π₂).prod π₃) ((hIκ p s hs).mono fun z hz => by
          simp [π₁, π₂, π₃, B, hAκ, hz])
        fun y => by
          obtain ⟨u, hu⟩ := hI q p hp y.2
          refine ⟨y.1 + dA p u, u, ?_⟩
          exact Prod.ext (add_sub_cancel_right y.1 (dA p u)) hu)
  have hhkI : ∀ q, ∀ p ∈ c.arc q, a p = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (h y, k y, I y)) (κ (p, 0))) :=
    fun q p hp hp0 => by
      have h1 : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
          (fun y => (S y, A y, I y)) (κ (p, 0))) := by
        refine surjective_mfderiv_of_collar hκ ((hSd _).prodMk_space ((hAd _).prodMk_space (hId _)))
          (hB p) (L := π₁.prod ((π₁ - π₂).prod π₃))
          ((hIκ p 0 (by norm_num)).mono fun z hz => by simp [π₁, π₂, π₃, B, hSκ, hAκ, hz])
          fun y => ?_
        obtain ⟨u, hu⟩ := hfa p (mem_iUnion.2 ⟨q, hp⟩) hp0 (y.1 - y.2.1, y.2.2)
        refine ⟨y.1, u, ?_⟩
        have hu' : (dA p).prod (dI p) u = (y.1 - y.2.1, y.2.2) :=
          (DFunLike.congr_fun (hB p).mfderiv u).symm.trans hu
        show π₁.prod ((π₁ - π₂).prod π₃) (y.1, (dA p).prod (dI p) u) = y
        rw [hu']
        exact Prod.ext rfl (Prod.ext (sub_sub_cancel _ _) rfl)
      have h2 := surjective_mfderiv_clm_comp ((hhd _).prodMk_space ((hAd _).prodMk_space (hId _)))
        hperm (swapS ((hAd _).prodMk_space (hId _)) h1)
      exact surjective_mfderiv_clm_comp ((hkd _).prodMk_space ((hhd _).prodMk_space (hId _)))
        hperm (swapA hp0.symm ((hhd _).prodMk_space (hId _)) h2)
  -- the arcs and their lenses
  have hend : ∀ q b, a ((c.segment q).point (c.endTime q b)) = 0 := fun q b =>
    (hsph _).2 (c.end_mem q b)
  have hin : ∀ q, ∀ t ∈ Ioo (c.endTime q false) (c.endTime q true),
      0 < a ((c.segment q).point t) := fun q t ht =>
    not_le.1 fun hle => c.outside q t ht ((hneg _).1 hle)
  let lens : Fin c.numArcs → ℂ → N := fun q w =>
    let p := (c.segment q).point ((c.endTime q false + c.endTime q true) / 2 +
      w.re * ((c.endTime q true - c.endTime q false) / 2))
    κ (p, a p * ((w.im / Real.sqrt (1 - w.re ^ 2) + 1) / 2))
  set τ : Fin c.numArcs → ℝ → ℝ := fun q x => (c.endTime q false + c.endTime q true) / 2 +
      x * ((c.endTime q true - c.endTime q false) / 2) with hτ
  have hτmem : ∀ q x, |x| ≤ 1 → τ q x ∈ Icc (c.endTime q false) (c.endTime q true) :=
    fun q x hx => by
      have := c.endTime_lt q
      obtain ⟨h1, h2⟩ := abs_le.1 hx
      constructor <;> simp only [τ] <;> nlinarith
  have hτend : ∀ q x, |x| = 1 → a ((c.segment q).point (τ q x)) = 0 := fun q x hx => by
    rcases abs_eq (zero_le_one' ℝ) |>.1 hx with rfl | rfl
    · rw [show τ q 1 = c.endTime q true by simp only [τ]; ring, hend]
    · rw [show τ q (-1) = c.endTime q false by simp only [τ]; ring, hend]
  have hτin : ∀ q x, |x| < 1 → 0 < a ((c.segment q).point (τ q x)) := fun q x hx => by
    have := c.endTime_lt q
    obtain ⟨h1, h2⟩ := abs_lt.1 hx
    exact hin q _ ⟨by simp only [τ]; nlinarith, by simp only [τ]; nlinarith⟩
  have hcoord : ∀ w : ℂ, ‖w‖ ≤ 1 → |w.re| ≤ 1 ∧ |w.im| ≤ Real.sqrt (1 - w.re ^ 2) := fun w hw =>
    ⟨(Complex.abs_re_le_norm w).trans hw, Real.abs_le_sqrt (by
      have := Complex.normSq_eq_norm_sq w
      rw [Complex.normSq_apply] at this
      nlinarith [norm_nonneg w])⟩
  have hfrac : ∀ w : ℂ, ‖w‖ ≤ 1 →
      (w.im / Real.sqrt (1 - w.re ^ 2) + 1) / 2 ∈ Icc (0 : ℝ) 1 := fun w hw => by
    have h0 := Real.sqrt_nonneg (1 - w.re ^ 2)
    have : |w.im / Real.sqrt (1 - w.re ^ 2)| ≤ 1 := by
      rw [abs_div, abs_of_nonneg h0]
      exact div_le_one_of_le₀ (hcoord w hw).2 h0
    obtain ⟨h1, h2⟩ := abs_le.1 this
    constructor <;> linarith
  have hpc : ∀ q, Continuous fun x => (c.segment q).point (τ q x) := fun q =>
    (c.segment q).contMDiff_point.continuous.comp (by fun_prop)
  have hlensc : ∀ q, ContinuousOn (lens q) (closedBall 0 1) := fun q => by
    refine hκc.comp_continuousOn (((hpc q).comp Complex.continuous_re).continuousOn.prodMk ?_)
    intro w hw
    rw [mem_closedBall_zero_iff] at hw
    rcases (hcoord w hw).1.lt_or_eq with hlt | heq
    · have hne : Real.sqrt (1 - w.re ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by
        nlinarith [abs_lt.1 hlt])).ne'
      exact (((ha.continuous.comp ((hpc q).comp Complex.continuous_re)).continuousAt).mul
        ((((Complex.continuous_im.continuousAt).div (by fun_prop) hne).add
          continuousAt_const).div_const 2)).continuousWithinAt
    · show ContinuousWithinAt (fun w : ℂ => a ((c.segment q).point (τ q w.re)) * _) _ w
      have h0 : a ((c.segment q).point (τ q w.re)) = 0 := hτend q _ heq
      refine Tendsto.congr' (f₁ := fun v : ℂ => a ((c.segment q).point (τ q v.re)) *
        ((v.im / Real.sqrt (1 - v.re ^ 2) + 1) / 2)) EventuallyEq.rfl ?_
      simp only [h0, zero_mul]
      refine squeeze_zero_norm' (a := fun v : ℂ => |a ((c.segment q).point (τ q v.re))|) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with v hv
        obtain ⟨h1, h2⟩ := hfrac v (mem_closedBall_zero_iff.1 hv)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1]
        exact mul_le_of_le_one_right (abs_nonneg _) h2
      · refine (Continuous.tendsto' ?_ w 0 ?_).mono_left nhdsWithin_le_nhds
        · exact (ha.continuous.comp ((hpc q).comp Complex.continuous_re)).abs
        · rw [h0, abs_zero]
  have hlensi : ∀ q, InjOn (lens q) (closedBall 0 1) := fun q v hv w hw hvw => by
    rw [mem_closedBall_zero_iff] at hv hw
    obtain ⟨hp, hsv⟩ := Prod.ext_iff.1 (hi hvw)
    have hre : v.re = w.re := by
      have h1 : τ q v.re = τ q w.re := (c.segment q).injective_point hp
      have := c.endTime_lt q
      simp only [τ] at h1
      nlinarith
    refine Complex.ext hre ?_
    rcases (hcoord v hv).1.lt_or_eq with hlt | heq
    · have hpos' := hτin q _ hlt
      have hne : Real.sqrt (1 - v.re ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by
        nlinarith [abs_lt.1 hlt])).ne'
      have h2 : a ((c.segment q).point (τ q v.re)) * ((v.im / Real.sqrt (1 - v.re ^ 2) + 1) / 2) =
          a ((c.segment q).point (τ q w.re)) * ((w.im / Real.sqrt (1 - w.re ^ 2) + 1) / 2) := hsv
      rw [← hre] at h2
      have h3 := mul_left_cancel₀ hpos'.ne' h2
      field_simp at h3
      linarith
    · have hz : ∀ u : ℂ, ‖u‖ ≤ 1 → |u.re| = 1 → u.im = 0 := fun u hu h1 => by
        have := (hcoord u hu).2
        rwa [← sq_abs, h1, one_pow, sub_self, Real.sqrt_zero, abs_nonpos_iff] at this
      rw [hz v hv heq, hz w hw (hre ▸ heq)]
  have hlensim : ∀ q, lens q '' closedBall 0 1 =
      {x | ∃ p ∈ c.arc q, ∃ s, κ (p, s) = x ∧ 0 ≤ s ∧ s ≤ a p} := fun q => by
    ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [mem_closedBall_zero_iff] at hw
      have ha0 : 0 ≤ a ((c.segment q).point (τ q w.re)) := by
        rcases (hcoord w hw).1.lt_or_eq with hlt | heq
        · exact (hτin q _ hlt).le
        · exact (hτend q _ heq).ge
      exact ⟨_, mem_image_of_mem _ (hτmem q _ (hcoord w hw).1), _, rfl,
        mul_nonneg ha0 (hfrac w hw).1, mul_le_of_le_one_right ha0 (hfrac w hw).2⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, s, rfl, h0, hsa⟩
      have hd := sub_pos.2 (c.endTime_lt q)
      set x₀ := (2 * t - c.endTime q false - c.endTime q true) /
        (c.endTime q true - c.endTime q false) with hx₀
      have hx : τ q x₀ = t := by simp only [τ, x₀]; field_simp; ring
      have hx1 : |x₀| ≤ 1 := by
        rw [hx₀, abs_div, abs_of_pos hd, div_le_one hd, abs_le]
        constructor <;> linarith [ht.1, ht.2]
      set y₀ := Real.sqrt (1 - x₀ ^ 2) * (2 * (s / a ((c.segment q).point t)) - 1)
      have hquot : s / a ((c.segment q).point t) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg h0 (h0.trans hsa), div_le_one_of_le₀ hsa (h0.trans hsa)⟩
      refine ⟨⟨x₀, y₀⟩, ?_, ?_⟩
      · rw [mem_closedBall_zero_iff, Complex.norm_def, Real.sqrt_le_one, Complex.normSq_mk]
        have h2 : (1 : ℝ) - x₀ ^ 2 ≥ 0 := by nlinarith [abs_le.1 hx1]
        have h3 : y₀ * y₀ ≤ 1 - x₀ ^ 2 := by
          simp only [y₀]
          nlinarith [Real.mul_self_sqrt h2, Real.sqrt_nonneg (1 - x₀ ^ 2),
            mul_nonneg hquot.1 (sub_nonneg.2 hquot.2)]
        nlinarith
      · show κ ((c.segment q).point (τ q x₀), a ((c.segment q).point (τ q x₀)) *
          ((y₀ / Real.sqrt (1 - x₀ ^ 2) + 1) / 2)) = _
        rw [hx]
        refine congrArg κ (Prod.ext rfl ?_)
        show a ((c.segment q).point t) * ((y₀ / Real.sqrt (1 - x₀ ^ 2) + 1) / 2) = s
        rcases hx1.lt_or_eq with hlt | heq
        · have hne : Real.sqrt (1 - x₀ ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by
            nlinarith [abs_lt.1 hlt])).ne'
          have hane := (hx ▸ hτin q _ hlt).ne'
          simp only [y₀]
          rw [mul_div_cancel_left₀ _ hne]
          field_simp
          ring
        · have ha0 : a ((c.segment q).point t) = 0 := hx ▸ hτend q _ heq
          rw [ha0, zero_mul]
          exact (le_antisymm (ha0 ▸ hsa) h0).symm
  set Ls : Fin c.numArcs → Set N := fun q => lens q '' closedBall 0 1
  have hLc : ∀ q, IsClosed (Ls q) := fun q =>
    ((isCompact_closedBall _ _).image_of_continuousOn (hlensc q)).isClosed
  have hLd : Pairwise fun q q' => Disjoint (Ls q) (Ls q') := fun q q' hne => by
    refine disjoint_left.2 fun x hx hx' => ?_
    rw [show Ls q = _ from hlensim q] at hx
    rw [show Ls q' = _ from hlensim q'] at hx'
    obtain ⟨p, hp, s, rfl, -⟩ := hx
    obtain ⟨p', hp', s', he, -⟩ := hx'
    obtain rfl : p' = p := congrArg Prod.fst (hi he)
    exact disjoint_left.1 (c.arcs_disjoint hne) hp hp'
  have hsheet' : sheetOf h (fun _ : Fin 1 => k) ψ = ⋃ q, Ls q := by
    ext x
    rw [hsheet, mem_iUnion]
    exact exists_congr fun q => (Set.ext_iff.1 (hlensim q) x).symm
  have hcomp : ∀ q, ∀ x ∈ Ls q,
      connectedComponentIn (sheetOf h (fun _ : Fin 1 => k) ψ) x = Ls q := fun q x hx => by
    have hrest : IsClosed (⋃ q' ∈ {q' | q' ≠ q}, Ls q') :=
      (toFinite _).isClosed_biUnion fun q' _ => hLc q'
    rw [hsheet', show ⋃ q', Ls q' = Ls q ∪ ⋃ q' ∈ {q' | q' ≠ q}, Ls q' from ?_]
    · exact connectedComponentIn_union_left (hLc q) hrest
        (disjoint_iUnion₂_right.2 fun q' hq' => hLd (Ne.symm hq'))
        ((convex_closedBall (0 : ℂ) 1).isPreconnected.image _ (hlensc q)) hx
    · ext y
      simp only [mem_iUnion, mem_union, mem_ofPred_eq, exists_prop]
      exact ⟨fun ⟨q', hy⟩ => (eq_or_ne q' q).imp (by rintro rfl; exact hy) fun hne => ⟨q', hne, hy⟩,
        fun h' => h'.elim (fun hy => ⟨q, hy⟩) fun ⟨q', _, hy⟩ => ⟨q', hy⟩⟩
  -- the region
  set M := D '' closedBall 0 r
  set U₀ := (M ∪ ⋃ q, c.arc q)ᶜ
  have hapos : ∀ p, 0 < a p ↔ p ∉ M := fun p => by rw [← not_le, hneg]
  have hfU : ∀ p, 0 < a p → (f p ≠ 1 ↔ p ∈ U₀) := fun p hp => by
    simp only [U₀, mem_compl_iff, mem_union, not_or, ne_eq, (hf1 p hp.le).2,
      (hapos p).1 hp, not_false_eq_true, true_and]
  have hreg : regionsOf h (fun _ : Fin 1 => k) ψ =
      (fun z : X × ℝ => κ (z.1, a z.1 * z.2)) '' (U₀ ×ˢ Ioo 0 1) := by
    ext x
    constructor
    · rintro ⟨hx, hk0, h1⟩
      by_cases hr : x ∈ range κ
      · obtain ⟨⟨p, s⟩, rfl⟩ := hr
        have hs0 := (hpos p s).1 hx
        have hsa : s < a p := by
          refine lt_of_le_of_ne ((hkle p s).1 (hk0 0).le) fun he => ?_
          exact (hk0 0).ne ((hkκ p s).2.2 he)
        have hap := hs0.trans hsa
        rw [hψ0 p s (hsmall hs0.le hsa.le), hfU p hap] at h1
        exact ⟨(p, s / a p), ⟨h1, div_pos hs0 hap, (div_lt_one hap).2 hsa⟩,
          congrArg κ (Prod.ext rfl (mul_div_cancel₀ _ hap.ne'))⟩
      · exact absurd (hkout x hr ▸ hk0 0 : h x < 0) hx.not_gt
    · rintro ⟨⟨p, u⟩, ⟨hp, hu⟩, rfl⟩
      have hap : 0 < a p := (hapos p).2 fun h' => hp (.inl h')
      have hs0 := mul_pos hap hu.1
      have hsa : a p * u < a p := mul_lt_of_lt_one_right hap hu.2
      refine ⟨(hpos _ _).2 hs0, fun _ => ((hkle _ _).2 hsa.le).lt_of_ne fun he =>
        hsa.ne ((hkκ _ _).2.1 he), ?_⟩
      rw [hψ0 p _ (hsmall hs0.le hsa.le), hfU p hap]
      exact hp
  have hU₀ : IsSimplyConnected U₀ := c.isSimplyConnected
  have hUc : IsPreconnected U₀ := hU₀.isPathConnected.isConnected.isPreconnected
  have hstretch : Continuous fun z : X × ℝ => κ (z.1, a z.1 * z.2) :=
    hκc.comp (continuous_fst.prodMk ((ha.continuous.comp continuous_fst).mul continuous_snd))
  have hregc : IsPreconnected (regionsOf h (fun _ : Fin 1 => k) ψ) :=
    hreg ▸ (hUc.prod isPreconnected_Ioo).image _ hstretch.continuousOn
  have hregs : IsSimplyConnected (regionsOf h (fun _ : Fin 1 => k) ψ) := by
    have : SimplyConnectedSpace U₀ := hU₀
    have := (convex_Ioo (0 : ℝ) 1).contractibleSpace ⟨1 / 2, by norm_num, by norm_num⟩
    obtain ⟨e₁⟩ := ContractibleSpace.hequiv_unit (Ioo (0 : ℝ) 1)
    have hprod : SimplyConnectedSpace (U₀ × Ioo (0 : ℝ) 1) :=
      (((ContinuousMap.HomotopyEquiv.refl U₀).prodCongr e₁).trans
        (Homeomorph.prodUnique U₀ Unit).toHomotopyEquiv).simplyConnectedSpace
    let P : U₀ × Ioo (0 : ℝ) 1 → N := fun z => κ (z.1.1, a z.1.1 * z.2.1)
    have hapU : ∀ p : U₀, 0 < a p.1 := fun p => (hapos _).2 fun h' => p.2 (.inl h')
    let W : Set (X × ℝ) := {y | 0 < a y.1}
    let G : U₀ × Ioo (0 : ℝ) 1 → W := fun z => ⟨(z.1.1, a z.1.1 * z.2.1), hapU z.1⟩
    have hGc : Continuous G := by
      have := ha.continuous
      exact Continuous.subtype_mk (by fun_prop) _
    have hG : IsEmbedding G := by
      refine IsEmbedding.of_comp hGc (g := fun y : W => ((y.1.1, y.1.2 / a y.1.1) : X × ℝ)) ?_ ?_
      · exact (continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_snd.comp continuous_subtype_val).div₀
            (ha.continuous.comp (continuous_fst.comp continuous_subtype_val)) fun y => y.2.ne')
      · convert IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal using 1
        funext z
        exact Prod.ext rfl (mul_div_cancel_left₀ _ (hapU z.1).ne')
    have hP : IsEmbedding P := hκo.isEmbedding.comp (IsEmbedding.subtypeVal.comp hG)
    rw [show regionsOf h (fun _ : Fin 1 => k) ψ = range P from ?_]
    · rw [← image_univ, hP.isSimplyConnected_image]
      exact (Homeomorph.Set.univ _).toHomotopyEquiv.simplyConnectedSpace
    · rw [hreg]
      ext x
      exact ⟨fun ⟨⟨p, u⟩, ⟨hp, hu⟩, he⟩ => ⟨(⟨p, hp⟩, ⟨u, hu⟩), he⟩,
        fun ⟨⟨⟨p, hp⟩, ⟨u, hu⟩⟩, he⟩ => ⟨(p, u), ⟨hp, hu⟩, he⟩⟩
  -- the finger
  let g : ℂ × ℝ → N := fun w => κ (D w.1, w.2)
  have hg : IsOpenEmbedding g := hκo.comp
    ((c.isLocalDiffeomorph.isOpenEmbedding c.injective_plane).prodMap IsOpenEmbedding.id)
  set e := hg.toOpenPartialHomeomorph g
  have hge : ∀ w, e w = g w := fun w => congrFun (hg.toOpenPartialHomeomorph_apply g) w
  set C : Set (ℂ × ℝ) := {w | ‖w.1‖ ^ 2 - r ^ 2 ≤ 10 * r ^ 2 * w.2 ∧ w.2 ≤ 0}
  have hr2 : 0 < 10 * r ^ 2 := by positivity
  have hCball : ∀ {w : ℂ × ℝ}, w ∈ C → ‖w.1‖ ≤ r := fun {w} hw =>
    pow_le_pow_iff_left₀ (norm_nonneg _) hr.le two_ne_zero |>.1
      (by nlinarith [hw.1, hw.2])
  have haC : ∀ {w : ℂ} {t : ℝ}, ‖w‖ ≤ r → (a (D w) ≤ t ↔ ‖w‖ ^ 2 - r ^ 2 ≤ 10 * r ^ 2 * t) :=
    fun {w t} hw => by rw [haw w (by linarith), div_le_iff₀ hr2, mul_comm t]
  have hk0' : ∀ p s, 0 ≤ k (κ (p, s)) ↔ a p ≤ s := fun p s => by
    rw [le_iff_lt_or_eq, le_iff_lt_or_eq, (hkκ p s).1, eq_comm, (hkκ p s).2, eq_comm]
  have hk0range : ∀ {x}, 0 ≤ k x → h x ≤ 0 → x ∈ range κ := fun {x} h1 h2 => by
    by_contra hx
    exact hhout x hx (h2.antisymm (hkout x hx ▸ h1))
  have he : IsLevelChart h e := by
    refine ⟨?_, ?_, fun w _ => ?_, fun w _ => ?_⟩
    · refine (hκ.contMDiff.comp ((c.isLocalDiffeomorph.contMDiff.comp contDiff_fst.contMDiff).prodMk
        contDiff_snd.contMDiff)).contMDiffOn.congr fun w _ => hge w
    · intro x hx
      obtain ⟨w, rfl⟩ : x ∈ range g := by simpa [e] using hx
      have h1 := hinv (D w.1, w.2)
      have h2 := (contMDiff_fst.contMDiffAt.comp (g w) h1)
      have h3 : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ (invFun D) (invFun κ (g w)).1 :=
        (contMDiffOn_invFun_of_isLocalDiffeomorph c.isLocalDiffeomorph c.injective_plane
          ).contMDiffAt (c.isLocalDiffeomorph.isOpen_range.mem_nhds
            (by simp only [g, leftInverse_invFun hi (D w.1, w.2)]; exact mem_range_self _))
      refine (((h3.comp (g w) h2).prodMk_space (contMDiff_snd.contMDiffAt.comp (g w) h1)
        ).congr_of_eventuallyEq ?_).contMDiffWithinAt
      refine eventually_of_mem (hg.isOpen_range.mem_nhds (mem_range_self w)) fun y hy => ?_
      obtain ⟨v, rfl⟩ := hy
      rw [hg.toOpenPartialHomeomorph_left_inv g]
      simp only [comp_apply, g, leftInverse_invFun hi (D v.1, v.2)]
      exact Prod.ext (leftInverse_invFun c.injective_plane v.1).symm rfl
    · rw [hge]; exact hpos _ _
    · rw [hge]; exact hzero _ _
  have hCv : Convex ℝ C := by
    intro x hx y hy u v hu hv huv
    refine ⟨?_, ?_⟩
    · have := norm_add_le (u • x.1) (v • y.1)
      rw [norm_smul_of_nonneg hu, norm_smul_of_nonneg hv] at this
      have h2 := pow_le_pow_left₀ (norm_nonneg _) this 2
      have h3 : v = 1 - u := by linarith
      simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      subst h3
      nlinarith [mul_le_mul_of_nonneg_left hx.1 hu, mul_le_mul_of_nonneg_left hy.1 hv,
        mul_nonneg (mul_nonneg hu hv) (sq_nonneg (‖x.1‖ - ‖y.1‖))]
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      nlinarith [mul_le_mul_of_nonneg_left hx.2 hu, mul_le_mul_of_nonneg_left hy.2 hv]
  have hCc : IsCompact C := by
    refine ((isCompact_closedBall (0 : ℂ) r).prod (isCompact_Icc (a := (-1 : ℝ)) (b := 0))
      ).of_isClosed_subset ?_ fun w hw => ⟨mem_closedBall_zero_iff.2 (hCball hw), ?_, hw.2⟩
    · exact (isClosed_le (f := fun w : ℂ × ℝ => ‖w.1‖ ^ 2 - r ^ 2)
        (g := fun w => 10 * r ^ 2 * w.2) (by fun_prop) (by fun_prop)).inter
        (isClosed_le continuous_snd continuous_const)
    · nlinarith [hw.1, sq_nonneg ‖w.1‖]
  have heC : e '' C = {x | 0 ≤ k x ∧ h x ≤ 0} := by
    ext x
    constructor
    · rintro ⟨⟨w, t⟩, hw, rfl⟩
      rw [hge]
      exact ⟨(hk0' _ _).2 ((haC (hCball hw)).2 hw.1), (hhle _ _).2.2 hw.2⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨⟨p, t⟩, rfl⟩ := hk0range h1 h2
      have ht := (hhle p t).2.1 h2
      have hat := (hk0' p t).1 h1
      obtain ⟨w, hw, rfl⟩ := (hneg p).1 (hat.trans ht)
      exact ⟨(w, t), ⟨(haC (mem_closedBall_zero_iff.1 hw)).1 hat, ht⟩, hge _⟩
  have hmouth : {x | h x = 0 ∧ 0 ≤ k x} = (fun w : ℂ => κ (D (r • w), 0)) '' closedBall 0 1 := by
    ext x
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨⟨p, t⟩, rfl⟩ := hrange h1
      obtain rfl := (hzero p t).1 h1
      obtain ⟨w, hw, rfl⟩ := (hneg p).1 ((hk0' p 0).1 h2)
      refine ⟨r⁻¹ • w, ?_, by simp [hr.ne']⟩
      rw [mem_closedBall_zero_iff] at hw ⊢
      rw [norm_smul_of_nonneg (inv_nonneg.2 hr.le), inv_mul_le_iff₀ hr, mul_one]
      exact hw
    · rintro ⟨w, hw, rfl⟩
      refine ⟨(hzero _ _).2 rfl, (hk0' _ _).2 ((hneg _).2 ⟨_, ?_, rfl⟩)⟩
      rw [mem_closedBall_zero_iff] at hw ⊢
      rw [norm_smul_of_nonneg hr.le]
      exact mul_le_of_le_one_right hr.le hw
  have homeo : ∀ {F : ℂ → N}, ContinuousOn F (closedBall 0 1) → InjOn F (closedBall 0 1) →
      Nonempty (F '' closedBall 0 1 ≃ₜ closedBall (0 : ℂ) 1) := fun {F} hF hFi => by
    obtain ⟨e', -⟩ := exists_homeomorph_image_of_fibres (isCompact_closedBall (0 : ℂ) 1) hF
      continuousOn_id fun x hx y hy => ⟨fun he' => hFi hx hy he', fun he' => congrArg F he'⟩
    exact ⟨e'.trans (Homeomorph.setCongr (image_id _))⟩
  have hedge : ∀ {x}, h x = 0 → ∀ {p s}, κ (p, s) = x → s = 0 := fun {_} h0 {p s} he =>
    (hzero p s).1 (he ▸ h0)
  have hcore : ∀ {x}, k x = 0 → ∀ {p s}, κ (p, s) = x → s = a p := fun {_} h0 {p s} he =>
    (hkκ p s).2.1 (he ▸ h0)
  have hretreat : Chartwise.DiscsRetreat {x | 0 ≤ h x} {x | 0 ≤ h x ∧ 0 ≤ k x} := by
    have hkge : ∀ p s, 0 ≤ k (κ (p, s)) ↔ a p ≤ s := fun p s => by
      rw [le_iff_lt_or_eq, (hkκ p s).1, eq_comm, (hkκ p s).2, @eq_comm _ s, ← le_iff_lt_or_eq]
    let μ : N → N := fun x => if x ∈ K then
      κ ((invFun κ x).1, max (invFun κ x).2 (a (invFun κ x).1)) else x
    have hμκ : ∀ p s, s ∈ Icc (-2 : ℝ) 2 → μ (κ (p, s)) = κ (p, max s (a p)) := fun p s hs => by
      dsimp only [μ]
      rw [if_pos (show κ (p, s) ∈ K from mem_image_of_mem κ (mk_mem_prod (mem_univ p) hs)),
        leftInverse_invFun hi]
    have hμfix : ∀ p s, 1 ≤ s → μ (κ (p, s)) = κ (p, s) := fun p s hs => by
      by_cases hK : κ (p, s) ∈ K
      · obtain ⟨⟨p', s'⟩, ⟨-, hs'⟩, he'⟩ := hK
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (hi he')
        rw [hμκ _ _ hs', max_eq_left (by linarith [(abs_lt.1 (hab p')).2])]
      · exact if_neg hK
    have hμmem : ∀ x, 0 ≤ h x → 0 ≤ h (μ x) ∧ 0 ≤ k (μ x) := fun x hx => by
      by_cases hK : x ∈ K
      · obtain ⟨⟨p, s⟩, ⟨-, hs⟩, rfl⟩ := hK
        rw [hμκ p s hs, (hhle _ _).1, hkge]
        exact ⟨((hhle p s).1.1 hx).trans (le_max_left _ _), le_max_right _ _⟩
      · rw [show μ x = x from if_neg hK]
        refine ⟨hx, ?_⟩
        rwa [show k x = h x from congrArg h ((hΦfix x hK).1)]
    have hμc : ContinuousOn μ {x | 0 ≤ h x} := by
      have hc1 : ContinuousOn μ K := by
        refine (ContinuousOn.congr ?_ fun x hx => if_pos hx)
        have hinvc : ContinuousOn (invFun κ) K :=
          (contMDiffOn_invFun_of_isLocalDiffeomorph hκ hi).continuousOn.mono
            (image_subset_range _ _)
        exact hκc.comp_continuousOn (hinvc.fst.prodMk
          (hinvc.snd.sup (ha.continuous.comp_continuousOn hinvc.fst)))
      have hopen : IsOpen (κ '' (univ ×ˢ Ioo (-2 : ℝ) 2)) :=
        hκo.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)
      have hc2 : ContinuousOn μ ({x | 0 ≤ h x} \ κ '' (univ ×ˢ Ioo (-2 : ℝ) 2)) := by
        refine continuousOn_id.congr fun x hx => ?_
        by_cases hK : x ∈ K
        · obtain ⟨⟨p, s⟩, ⟨-, hs⟩, rfl⟩ := hK
          refine hμfix p s (not_lt.1 fun hlt => hx.2 ⟨(p, s), ⟨mem_univ p, ?_, ?_⟩, rfl⟩)
          · linarith [(hhle p s).1.1 hx.1]
          · linarith
        · exact if_neg hK
      refine (hc1.union_of_isClosed hc2 hKc
        (((isClosed_le continuous_const hh.contMDiff.continuous).sdiff hopen))).mono fun x hx => ?_
      by_cases hK : x ∈ K
      exacts [.inl hK, .inr ⟨hx, fun ⟨z, hz, hzx⟩ =>
        hK (hzx ▸ mem_image_of_mem κ ⟨hz.1, Ioo_subset_Icc_self hz.2⟩)⟩]
    refine .of_retraction ⟨fun x => ⟨μ x, hμmem x x.2⟩, (hμc.domRestrict).subtype_mk _⟩
      fun x hx => ?_
    show μ x = x
    by_cases hK : (x : N) ∈ K
    · obtain ⟨⟨p, s⟩, ⟨-, hs⟩, he'⟩ := hK
      rw [← he', hμκ p s hs, max_eq_left ((hkge p s).1 (he' ▸ hx.2))]
    · exact if_neg hK
  refine ⟨
    { card := 1
      core := fun _ => k
      disc := ψ
      isStage := fun _ => ?_
      disjoint := fun i j hij => absurd (Subsingleton.elim i j) hij
      core_transverse := fun _ x h0 hk0 => ?_
      mouth := fun _ => ?_
      finger := fun _ => ⟨e, C, he, hCc, hCv, fun w _ => by simp [e],
        ⟨(0, 0), ⟨by simp [sq_nonneg], le_rfl⟩, rfl⟩, heC⟩
      discsRetreat := fun _ => hretreat
      contMDiff := hψs
      norm_eq_one := fun x hx => ?_
      regular := fun x hx => ?_
      transverse_edge := fun x hx h0 => ?_
      transverse_core := fun _ x hx hk0 => ?_
      transverse_mouth := fun _ x hx h0 hk0 => ?_
      isDisc := fun x hx => ?_
      simplyConnected := fun x hx => ?_
      isPreconnected_collar := fun _ => ?_
      isPreconnected_bottom := fun x hx => ?_
      essential := fun x hx hfree => ?_ }, ⟨fun _ x hx => ?_,
      fun x hx => hψout x fun h' => hx (hKU h')⟩, rfl, fun _ => ⟨Φ, rfl⟩⟩
  · rw [show {x | 0 ≤ k x} = Φ '' {x | 0 ≤ h x} from ?_]
    · exact hs.image Φ
    · ext x
      exact ⟨fun hx => ⟨_, hx, Φ.apply_symm_apply x⟩, by rintro ⟨y, hy, rfl⟩; simpa [k] using hy⟩
  · obtain ⟨⟨p, s⟩, rfl⟩ := hrange h0
    obtain rfl := hedge h0 rfl
    exact hhk p (hcore hk0 rfl).symm
  · rw [hmouth]
    refine homeo (hκc.comp ((hDc.comp (continuous_const_smul r)).prodMk continuous_const)
      ).continuousOn fun v _ w _ hvw => ?_
    exact smul_right_injective ℂ hr.ne' (c.injective_plane (congrArg Prod.fst (hi hvw)))
  · obtain ⟨p, s, rfl, h0, hsa⟩ := (hoff x).1 hx
    rw [hψ0 p s (hsmall h0 hsa)]
    exact (hf1 p (h0.trans hsa)).1
  · obtain ⟨q, p, hp, s, rfl, h0, hsa⟩ := (hsheet x).1 hx
    exact hIreg q p hp s (hlt h0 hsa)
  · obtain ⟨q, p, hp, s, rfl, -, -⟩ := (hsheet x).1 hx
    obtain rfl := hedge h0 rfl
    exact hhI q p hp
  · obtain ⟨q, p, hp, s, rfl, h0, hsa⟩ := (hsheet x).1 hx
    exact hkI q p hp s (hlt h0 hsa) (hcore hk0 rfl)
  · obtain ⟨q, p, hp, s, rfl, -, -⟩ := (hsheet x).1 hx
    obtain rfl := hedge h0 rfl
    exact hhkI q p hp (hcore hk0 rfl).symm
  · obtain ⟨q, hq⟩ := mem_iUnion.1 (hsheet' ▸ hx)
    rw [hcomp q x hq]
    exact homeo (hlensc q) (hlensi q)
  · rw [hregc.connectedComponentIn hx]
    exact hregs
  · rw [show {x | 0 < h x ∧ k x = 0 ∧ ψ x ≠ 1} = (fun p => κ (p, a p)) '' U₀ from ?_]
    · exact hUc.image _ (hκc.comp (continuous_id.prodMk ha.continuous)).continuousOn
    · ext x
      constructor
      · rintro ⟨h1, h2, h3⟩
        by_cases hx : x ∈ range κ
        · obtain ⟨⟨p, s⟩, rfl⟩ := hx
          obtain rfl := hcore h2 rfl
          have hap := (hpos p _).1 h1
          rw [hψ0 p _ (hsmall hap.le le_rfl), hfU p hap] at h3
          exact ⟨p, h3, rfl⟩
        · exact absurd (hkout x hx ▸ h2) h1.ne'
      · rintro ⟨p, hp, rfl⟩
        have hap : 0 < a p := (hapos p).2 fun h' => hp (.inl h')
        refine ⟨(hpos _ _).2 hap, (hkκ _ _).2.2 rfl, ?_⟩
        rw [hψ0 p _ (hsmall hap.le le_rfl), hfU p hap]
        exact hp
  · obtain ⟨q, hq⟩ := mem_iUnion.1 (hsheet' ▸ hx)
    rw [hcomp q x hq, show Ls q ∩ {y | ∃ _ : Fin 1, k y = 0} = (fun p => κ (p, a p)) '' c.arc q
      from ?_]
    · exact ((isPreconnected_Icc.image _
        (c.segment q).contMDiff_point.continuous.continuousOn).image _
        (hκc.comp (continuous_id.prodMk ha.continuous)).continuousOn)
    · ext y
      constructor
      · rintro ⟨hy, _, hk0⟩
        rw [show Ls q = _ from hlensim q] at hy
        obtain ⟨p, hp, s, rfl, -, -⟩ := hy
        exact ⟨p, hp, by rw [hcore hk0 rfl]⟩
      · rintro ⟨p, hp, rfl⟩
        refine ⟨?_, 0, (hkκ _ _).2.2 rfl⟩
        rw [show Ls q = _ from hlensim q]
        obtain ⟨t, ht, rfl⟩ := hp
        refine ⟨_, mem_image_of_mem _ ht, _, rfl, ?_, le_rfl⟩
        rcases ht.1.eq_or_lt with he' | hlt₁
        · rw [← he', hend]
        rcases ht.2.eq_or_lt with he' | hlt₂
        · rw [he', hend]
        · exact (hin q t ⟨hlt₁, hlt₂⟩).le
  · exfalso
    obtain ⟨q, hq⟩ := mem_iUnion.1 (hsheet' ▸ hx)
    rw [hcomp q x hq] at hfree
    refine disjoint_left.1 (hfree 0)
      (show κ ((c.segment q).point (c.endTime q false), 0) ∈ Ls q from ?_)
      ((hkκ _ _).2.2 (hend q false).symm)
    rw [show Ls q = _ from hlensim q]
    exact ⟨_, mem_image_of_mem _ (left_mem_Icc.2 (c.endTime_lt q).le), _, rfl, le_rfl,
      (hend q false).ge⟩
  · by_cases hxK : x ∈ K
    · exact hKU hxK
    · refine hside (show 0 ≤ h x from ?_)
      rw [← (hΦfix x hxK).1]
      exact hx

end Sutured

end Canon

end
