import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.ShellSlab
import Canon.Other.Proofs.Lemmas.Topology.CoreSeparation
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# One component of the zeros of a shell level separates the ends of the radii

The component of the zeros over the open middle through a meridian is the zero set of a function
on the image of the middle with the signs of the sides. Blended with the level this gives a shell
level whose zeros over the middle are that component and whose two sides there are connected.

## Main results

* `Canon.Smoothing.IsShellLevel.exists_separated`: that shell level.
-/

noncomputable section

open Set Filter Metric Topology Function
open scoped Manifold ContDiff

namespace Canon.Smoothing

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The open middle of the shell is connected. -/
theorem isConnected_shellMiddle : IsConnected shellMiddle := by
  have : shellMiddle = (fun p : ℝ × ℝ × Circle => shellPoint p.1 p.2.1 p.2.2) ''
      (Ioo (-2) 2 ×ˢ (Ioo 1 2 ×ˢ univ)) := by
    ext x
    refine ⟨fun hx => ⟨(x 0, cylinderRadius x, shellAngle x),
      ⟨abs_lt.1 hx.1, ⟨hx.2.1, hx.2.2⟩, mem_univ _⟩,
      shellPoint_coords (pos_of_mem_shellCylinder hx.2)⟩, ?_⟩
    rintro ⟨⟨t, r, z⟩, ⟨ht, hr, -⟩, rfl⟩
    exact ⟨by
      show |shellPoint t r z 0| < 2
      rw [shellPoint_apply_zero]
      exact abs_lt.2 ht, shellPoint_mem z hr.1 hr.2⟩
  rw [this]
  exact ((isConnected_Ioo (by norm_num)).prod ((isConnected_Ioo (by norm_num)).prod
    isConnected_univ)).image _ continuous_shellPoint.continuousOn

variable {N : Type*} [TopologicalSpace N] [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N] [T2Space N]
  [SecondCountableTopology N] {e : E3 → N} {H : N → ℝ}
  (he : IsOpenEmbedding (shellCylinder.domRestrict e))
include he

/-- A shell level has another one whose zeros over the open middle are a component of its own and
whose two sides there are connected. -/
theorem IsShellLevel.exists_separated (h : IsShellLevel e H) :
    ∃ H', IsShellLevel e H' ∧
      (∃ A : Set {y | y ∈ e '' shellMiddle ∧ H y = 0}, IsClopen A ∧
        {y | y ∈ e '' shellMiddle ∧ H' y = 0} = Subtype.val '' A) ∧
      IsConnected {y | y ∈ e '' shellMiddle ∧ H' y = 0} ∧
      IsConnected {y | y ∈ e '' shellMiddle ∧ H' y < 0} ∧
      IsConnected {y | y ∈ e '' shellMiddle ∧ 0 < H' y} := by
  classical
  obtain ⟨τ, hτ1, hτ2, hslab⟩ := h.slab
  obtain ⟨δ₀, hδ₀, hends⟩ := h.ends
  set W := e '' shellMiddle
  set S : Set N := {y | y ∈ W ∧ H y = 0}
  obtain ⟨c, hc, hcW, hsign, hc0, hclosed⟩ := h.exists_middleSlab he
  have hW : IsOpen W := isOpen_image_middle he
  have : LocallyConnectedSpace N := ChartedSpace.locallyConnectedSpace E3 N
  have : LocallyPathConnectedSpace S := h.locallyPathConnectedSpace_middle he
  -- the coordinates of the middle
  let σ : ℝ × ℝ × Circle → N := fun p => e (shellPoint p.1 p.2.1 p.2.2)
  set D : Set (ℝ × ℝ × Circle) := Ioo (-2) 2 ×ˢ (Ioo 1 2 ×ˢ univ)
  have hσW : ∀ p ∈ D, σ p ∈ W := fun p hp => mem_image_of_mem e ⟨by
    show |shellPoint p.1 p.2.1 p.2.2 0| < 2
    rw [shellPoint_apply_zero]
    exact abs_lt.2 hp.1, shellPoint_mem _ hp.2.1.1 hp.2.1.2⟩
  have hσc : ContinuousOn σ D := (continuousOn_shell he).comp continuous_shellPoint.continuousOn
    fun p hp => shellPoint_mem _ hp.2.1.1 hp.2.1.2
  have hσH : ∀ p ∈ D, τ ≤ |p.1| → H (σ p) = p.2.1 - 3 / 2 := fun p hp hτ => by
    rw [hslab _ (shellPoint_mem _ hp.2.1.1 hp.2.1.2) (by rwa [shellPoint_apply_zero]),
      cylinderRadius_shellPoint (by linarith [hp.2.1.1])]
  -- lines of the exact zeros lie in one component
  set t₀ := (τ + 2) / 2
  have ht₀ : τ < |t₀| ∧ |t₀| < 2 := by
    rw [abs_of_pos (by simp only [t₀]; linarith)]
    constructor <;> simp only [t₀] <;> linarith
  have hS : ∀ (t : ℝ) (z : Circle), τ < |t| → |t| < 2 → σ (t, 3 / 2, z) ∈ S := fun t z h1 h2 =>
    ⟨hσW _ ⟨abs_lt.1 h2, by norm_num, mem_univ _⟩, by
      rw [hσH _ ⟨abs_lt.1 h2, by norm_num, mem_univ _⟩ h1.le, sub_self]⟩
  set s₁ : S := ⟨_, hS t₀ 1 ht₀.1 ht₀.2⟩
  set A : Set S := connectedComponent s₁
  have hA : IsClopen A := isClopen_connectedComponent
  have hline : ∀ I : Set ℝ, IsPreconnected I → ∀ hI : (∀ t ∈ I, τ < |t| ∧ |t| < 2),
      ∀ t (ht : t ∈ I) z t' (ht' : t' ∈ I) z',
        (⟨_, hS t z (hI t ht).1 (hI t ht).2⟩ : S) ∈ A →
          (⟨_, hS t' z' (hI t' ht').1 (hI t' ht').2⟩ : S) ∈ A := by
    intro I hIc hI t ht z t' ht' z' hmem
    have := isPreconnected_iff_preconnectedSpace.1 hIc
    let m : I × Circle → S := fun q => ⟨_, hS q.1 q.2 (hI q.1 q.1.2).1 (hI q.1 q.1.2).2⟩
    have hm : Continuous m := (hσc.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_const.prodMk continuous_snd))
      fun q => ⟨abs_lt.1 (hI q.1 q.1.2).2, by norm_num, mem_univ _⟩).subtype_mk _
    show m (⟨t', ht'⟩, z') ∈ connectedComponent s₁
    rw [connectedComponent_eq hmem]
    exact (isPreconnected_range hm).subset_connectedComponent (mem_range_self (⟨t, ht⟩, z))
      (mem_range_self (⟨t', ht'⟩, z'))
  have hIp : ∀ t ∈ Ioo τ 2, τ < |t| ∧ |t| < 2 := fun t ht => by
    rw [abs_of_pos (by linarith [ht.1])]
    exact ht
  have ht₀' : t₀ ∈ Ioo τ 2 := ⟨by simp only [t₀]; linarith, by simp only [t₀]; linarith⟩
  have hplus : ∀ t (ht : t ∈ Ioo τ 2) z,
      (⟨_, hS t z (hIp t ht).1 (hIp t ht).2⟩ : S) ∈ A := fun t ht z =>
    hline _ isPreconnected_Ioo hIp t₀ ht₀' 1 t ht z mem_connectedComponent
  -- the separating function
  let cW : S × Ioo (-1 : ℝ) 1 → W := fun p => ⟨c p, hcW (mem_range_self p)⟩
  have hcWe : IsOpenEmbedding cW := hW.isOpenEmbedding_subtypeVal.of_comp _ hc
  have hcl : IsClosed (cW '' A ×ˢ {t : Ioo (-1 : ℝ) 1 | |(t : ℝ)| ≤ 1 / 2}) := by
    refine closure_subset_iff_isClosed.1 fun y hy => ?_
    rw [closure_subtype, ← image_comp] at hy
    obtain ⟨p, hp, hpe⟩ := hclosed A hA.1 ⟨hy, y.2⟩
    exact ⟨p, hp, Subtype.ext hpe⟩
  obtain ⟨f, hf⟩ := exists_homotopyEquiv_meridian he ht₀.2
  have hcore : ∀ z, f.toFun z ∈ cW '' A ×ˢ {⟨0, by simp⟩} := fun z =>
    ⟨(⟨_, hS t₀ z ht₀.1 ht₀.2⟩, _), ⟨hplus t₀ ht₀' z, rfl⟩,
      Subtype.ext ((hc0 _).trans (hf z).symm)⟩
  obtain ⟨G, hG0, hGs⟩ :=
    exists_separatingFun hcWe hA.2 isPreconnected_connectedComponent hcl f hcore
  have hGA : ∀ y : W, G y = 0 ↔ ∃ s ∈ A, (s : N) = y := fun y => by
    rw [hG0]
    constructor
    · rintro ⟨⟨s, t⟩, ⟨hs, rfl⟩, rfl⟩
      exact ⟨s, hs, (hc0 s).symm⟩
    · rintro ⟨s, hs, hsy⟩
      exact ⟨(s, _), ⟨hs, rfl⟩, Subtype.ext ((hc0 s).trans hsy)⟩
  have hGH : ∀ y : W, G y = 0 → H y = 0 := fun y hy => by
    obtain ⟨s, -, hs⟩ := (hGA y).1 hy
    rw [← hs]
    exact s.2.2
  have hGc : ∀ s ∈ A, ∀ t, (G (cW (s, t)) < 0 ↔ H (c (s, t)) < 0) ∧
      (0 < G (cW (s, t)) ↔ 0 < H (c (s, t))) := fun s hs t => by
    obtain ⟨h1, h2⟩ := hGs s hs t
    obtain ⟨h3, h4⟩ := hsign s t
    rcases lt_trichotomy (t : ℝ) 0 with ht | ht | ht
    · exact ⟨iff_of_true (h1 ht) (h3 ht), iff_of_false (h1 ht).le.not_gt (h3 ht).le.not_gt⟩
    · rw [show t = ⟨0, by simp⟩ from Subtype.ext ht, hc0, s.2.2,
        (hGA _).2 ⟨s, hs, (hc0 s).symm⟩]
      simp
    · exact ⟨iff_of_false (h2 ht).le.not_gt (h4 ht).le.not_gt, iff_of_true (h2 ht) (h4 ht)⟩
  let G' : N → ℝ := Subtype.val.extend G 0
  have hG' : ∀ y : W, G' y = G y := fun y => Subtype.val_injective.extend_apply _ _ y
  have hG'c : ContinuousOn G' W := continuousOn_iff_continuous_domRestrict.2 <| by
    rw [show W.domRestrict G' = G from funext hG']
    exact G.continuous
  have hk : ContinuousOn (G' ∘ σ) D := hG'c.comp hσc hσW
  have hneg : ∀ P ⊆ D, IsPreconnected P → (∀ p ∈ P, G' (σ p) ≠ 0) → ∀ a ∈ P, ∀ b ∈ P,
      G' (σ a) < 0 → G' (σ b) < 0 := fun P hPD hP hP0 a ha b hb hlt => by
    by_contra hb'
    obtain ⟨p, hp, hp0⟩ := hP.intermediate_value ha hb (hk.mono hPD) ⟨hlt.le, not_lt.1 hb'⟩
    exact hP0 p hp hp0
  have hpos : ∀ P ⊆ D, IsPreconnected P → (∀ p ∈ P, G' (σ p) ≠ 0) → ∀ a ∈ P, ∀ b ∈ P,
      0 < G' (σ a) → 0 < G' (σ b) := fun P hPD hP hP0 a ha b hb hlt => by
    refine lt_of_le_of_ne (le_of_not_gt fun hb' => ?_) (Ne.symm (hP0 b hb))
    exact hlt.not_gt (hneg P hPD hP hP0 b hb a ha hb')
  have hne : ∀ p ∈ D, H (σ p) ≠ 0 → G' (σ p) ≠ 0 := fun p hp hH hG =>
    hH (hGH ⟨σ p, hσW p hp⟩ ((hG' ⟨σ p, hσW p hp⟩).symm.trans hG))
  -- the two ends of the radii
  set δ := min δ₀ (1 / 4)
  have hδ : 0 < δ ∧ δ ≤ δ₀ ∧ δ ≤ 1 / 4 :=
    ⟨lt_min hδ₀ (by norm_num), min_le_left _ _, min_le_right _ _⟩
  have hends' : ∀ p ∈ D, (p.2.1 ≤ 1 + δ → H (σ p) < 0) ∧ (2 - δ ≤ p.2.1 → 0 < H (σ p)) :=
    fun p hp => by
    have := hends _ (shellPoint_mem p.2.2 hp.2.1.1 hp.2.1.2 (t := p.1))
    rw [cylinderRadius_shellPoint (by linarith [hp.2.1.1])] at this
    exact ⟨fun hle => this.1 (by linarith), fun hle => this.2 (by linarith)⟩
  set Pin : Set (ℝ × ℝ × Circle) := Ioo (-2) 2 ×ˢ (Ioc 1 (1 + δ) ×ˢ univ)
  set Pout : Set (ℝ × ℝ × Circle) := Ioo (-2) 2 ×ˢ (Ico (2 - δ) 2 ×ˢ univ)
  have hPin : Pin ⊆ D := fun p hp => ⟨hp.1, ⟨hp.2.1.1, by linarith [hp.2.1.2]⟩, hp.2.2⟩
  have hPout : Pout ⊆ D := fun p hp => ⟨hp.1, ⟨by linarith [hp.2.1.1], hp.2.1.2⟩, hp.2.2⟩
  -- the sign near the meridian
  have ht₀D : ∀ r ∈ Ioo (1 : ℝ) 2, (t₀, r, (1 : Circle)) ∈ D := fun r hr =>
    ⟨abs_lt.1 ht₀.2, hr, mem_univ _⟩
  have hnear : ∀ᶠ r in 𝓝 (3 / 2 : ℝ), r ∈ Ioo (1 : ℝ) 2 ∧ σ (t₀, r, 1) ∈ c '' A ×ˢ univ := by
    have hI : Ioo (1 : ℝ) 2 ∈ 𝓝 (3 / 2 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
    have hcomp : ContinuousAt (fun r : ℝ => σ (t₀, r, 1)) (3 / 2) :=
      (hσc.comp (Continuous.continuousOn (f := fun r : ℝ => (t₀, r, (1 : Circle))) (by fun_prop))
        ht₀D).continuousAt hI
    exact Filter.Eventually.and hI (hcomp.preimage_mem_nhds
      ((hc.isOpenMap _ (hA.2.prod isOpen_univ)).mem_nhds
        ⟨(s₁, ⟨0, by simp⟩), ⟨mem_connectedComponent, mem_univ _⟩, hc0 s₁⟩))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hnear
  have hseg : ∀ r, |r - 3 / 2| < ε → (r < 3 / 2 → G' (σ (t₀, r, 1)) < 0) ∧
      (3 / 2 < r → 0 < G' (σ (t₀, r, 1))) := fun r hr => by
    obtain ⟨hr', ⟨s, t⟩, ⟨hs, -⟩, hst⟩ := hball (show dist r (3 / 2) < ε by rwa [Real.dist_eq])
    have hH := hσH _ (ht₀D r hr') ht₀.1.le
    simp only at hH
    rw [← hst] at hH ⊢
    rw [show G' (c (s, t)) = G (cW (s, t)) from hG' (cW (s, t))]
    exact ⟨fun hlt => (hGc s hs t).1.2 (by linarith), fun hlt => (hGc s hs t).2.2 (by linarith)⟩
  have hlineneg : IsPreconnected ({t₀} ×ˢ (Ioo 1 (3 / 2) ×ˢ {(1 : Circle)}) : Set (ℝ × ℝ × Circle))
    := isPreconnected_singleton.prod (isPreconnected_Ioo.prod isPreconnected_singleton)
  have hlinepos : IsPreconnected ({t₀} ×ˢ (Ioo (3 / 2) 2 ×ˢ {(1 : Circle)}) : Set (ℝ × ℝ × Circle))
    := isPreconnected_singleton.prod (isPreconnected_Ioo.prod isPreconnected_singleton)
  have hin : ∀ p ∈ Pin, G' (σ p) < 0 := fun p hp => by
    set η := min (ε / 2) (1 / 4)
    have hη : 0 < η := lt_min (half_pos hε) (by norm_num)
    have h1 : G' (σ (t₀, 3 / 2 - η, 1)) < 0 := (hseg _ (by
      rw [sub_sub_cancel_left, abs_neg, abs_of_pos hη]
      linarith [min_le_left (ε / 2) (1 / 4)])).1 (by linarith)
    have h2 : G' (σ (t₀, 1 + δ, 1)) < 0 := by
      refine hneg _ ?_ hlineneg ?_ (t₀, 3 / 2 - η, 1) ⟨rfl, ⟨by
        linarith [min_le_right (ε / 2) (1 / 4)], by linarith⟩, rfl⟩
        (t₀, 1 + δ, 1) ⟨rfl, ⟨by linarith, by linarith⟩, rfl⟩ h1
      · rintro q ⟨hq1, hq2, -⟩
        exact ⟨hq1 ▸ abs_lt.1 ht₀.2, ⟨hq2.1, by linarith [hq2.2]⟩, mem_univ _⟩
      · rintro ⟨t, r, z⟩ ⟨rfl, hq2, rfl⟩
        refine hne _ (ht₀D r ⟨hq2.1, by linarith [hq2.2]⟩) ?_
        rw [hσH _ (ht₀D r ⟨hq2.1, by linarith [hq2.2]⟩) ht₀.1.le]
        exact ne_of_lt (sub_neg.2 hq2.2)
    exact hneg Pin hPin (isPreconnected_Ioo.prod (isPreconnected_Ioc.prod isPreconnected_univ))
      (fun q hq => hne q (hPin hq) ((hends' q (hPin hq)).1 hq.2.1.2).ne)
      (t₀, 1 + δ, 1) ⟨abs_lt.1 ht₀.2, ⟨by linarith, le_rfl⟩, mem_univ _⟩ p hp h2
  have hout : ∀ p ∈ Pout, 0 < G' (σ p) := fun p hp => by
    set η := min (ε / 2) (1 / 4)
    have hη : 0 < η := lt_min (half_pos hε) (by norm_num)
    have h1 : 0 < G' (σ (t₀, 3 / 2 + η, 1)) := (hseg _ (by
      rw [add_sub_cancel_left, abs_of_pos hη]
      linarith [min_le_left (ε / 2) (1 / 4)])).2 (by linarith)
    have h2 : 0 < G' (σ (t₀, 2 - δ, 1)) := by
      refine hpos _ ?_ hlinepos ?_ (t₀, 3 / 2 + η, 1) ⟨rfl, ⟨by linarith, by
        linarith [min_le_right (ε / 2) (1 / 4)]⟩, rfl⟩
        (t₀, 2 - δ, 1) ⟨rfl, ⟨by linarith, by linarith⟩, rfl⟩ h1
      · rintro q ⟨hq1, hq2, -⟩
        exact ⟨hq1 ▸ abs_lt.1 ht₀.2, ⟨by linarith [hq2.1], hq2.2⟩, mem_univ _⟩
      · rintro ⟨t, r, z⟩ ⟨rfl, hq2, rfl⟩
        refine hne _ (ht₀D r ⟨by linarith [hq2.1], hq2.2⟩) ?_
        rw [hσH _ (ht₀D r ⟨by linarith [hq2.1], hq2.2⟩) ht₀.1.le]
        exact ne_of_gt (sub_pos.2 hq2.1)
    exact hpos Pout hPout (isPreconnected_Ioo.prod (isPreconnected_Ico.prod isPreconnected_univ))
      (fun q hq => hne q (hPout hq) ((hends' q (hPout hq)).2 hq.2.1.1).ne')
      (t₀, 2 - δ, 1) ⟨abs_lt.1 ht₀.2, ⟨le_rfl, by linarith⟩, mem_univ _⟩ p hp h2
  -- the exact zeros all belong to the component
  have hIm : ∀ t ∈ Ioo (-2) (-τ), τ < |t| ∧ |t| < 2 := fun t ht => by
    rw [abs_of_neg (by linarith [ht.2])]
    constructor <;> linarith [ht.1, ht.2]
  have hzoneA : ∀ t z (h1 : τ < |t|) (h2 : |t| < 2), (⟨_, hS t z h1 h2⟩ : S) ∈ A := by
    intro t z h1 h2
    rcases lt_abs.1 h1 with h3 | h3
    · exact hplus t ⟨h3, (abs_lt.1 h2).2⟩ z
    have ht : t ∈ Ioo (-2) (-τ) := ⟨(abs_lt.1 h2).1, by linarith⟩
    by_contra hnot
    set P : Set (ℝ × ℝ × Circle) := Ioo (-2) (-τ) ×ˢ (Ioo 1 2 ×ˢ univ)
    have hPD : P ⊆ D := fun p hp => ⟨⟨hp.1.1, by linarith [hp.1.2]⟩, hp.2⟩
    have h0 : ∀ p ∈ P, G' (σ p) ≠ 0 := by
      rintro ⟨t', r, z'⟩ hp h0
      obtain ⟨s, hs, hsσ⟩ :=
        (hGA ⟨σ (t', r, z'), hσW _ (hPD hp)⟩).1 (by rw [← hG']; exact h0)
      have hr := hσH _ (hPD hp) (hIm _ hp.1).1.le
      simp only at hr hsσ
      rw [← hsσ, s.2.2] at hr
      obtain rfl : r = 3 / 2 := by linarith
      exact hnot (hline _ isPreconnected_Ioo hIm t' hp.1 z' t ht z
        ((Subtype.ext hsσ : s = ⟨_, hS t' z' (hIm t' hp.1).1 (hIm t' hp.1).2⟩) ▸ hs))
    have h5 := hneg P hPD (isPreconnected_Ioo.prod (isPreconnected_Ioo.prod isPreconnected_univ))
      h0 (t, 1 + δ, 1) ⟨ht, ⟨by linarith, by linarith⟩, mem_univ _⟩
      (t, 2 - δ, 1) ⟨ht, ⟨by linarith, by linarith⟩, mem_univ _⟩
      (hin _ ⟨abs_lt.1 h2, ⟨by linarith, le_rfl⟩, mem_univ _⟩)
    exact h5.not_gt (hout _ ⟨abs_lt.1 h2, ⟨le_rfl, by linarith⟩, mem_univ _⟩)
  -- so the function has the sign of the level in the exact zones
  have hzone : ∀ y : W, τ < |shellInverse e y 0| →
      G y = 0 ∧ H y = 0 ∨ 0 < G y * H y := by
    rintro ⟨_, x, hx, rfl⟩ hy
    rw [shellInverse_apply he hx.2] at hy
    have hr0 := pos_of_mem_shellCylinder hx.2
    set p : ℝ × ℝ × Circle := (x 0, cylinderRadius x, shellAngle x)
    have hpx : σ p = e x := congrArg e (shellPoint_coords hr0)
    have hpD : p ∈ D := ⟨abs_lt.1 hx.1, hx.2, mem_univ _⟩
    have hH := hσH p hpD hy.le
    rw [hpx] at hH
    have hGp : G ⟨e x, mem_image_of_mem e hx⟩ = G' (σ p) := by rw [hpx]; exact (hG' _).symm
    rcases lt_trichotomy (cylinderRadius x) (3 / 2) with hr | hr | hr
    · refine .inr (mul_pos_of_neg_of_neg (hGp ▸ ?_) (by rw [hH]; exact sub_neg.2 hr))
      refine hneg ({x 0} ×ˢ (Ioo 1 (3 / 2) ×ˢ univ)) ?_
        (isPreconnected_singleton.prod (isPreconnected_Ioo.prod isPreconnected_univ)) ?_
        (x 0, 1 + δ, shellAngle x) ⟨rfl, ⟨by linarith, by linarith⟩, mem_univ _⟩ p
        ⟨rfl, ⟨hx.2.1, hr⟩, mem_univ _⟩ (hin _ ⟨hpD.1, ⟨by linarith, le_rfl⟩, mem_univ _⟩)
      · rintro q ⟨hq1, hq2, hq3⟩
        exact ⟨hq1 ▸ hpD.1, ⟨hq2.1, by linarith [hq2.2]⟩, hq3⟩
      · rintro ⟨t, r, z⟩ ⟨rfl, hq2, hq3⟩
        refine hne (x 0, r, z) ⟨hpD.1, ⟨hq2.1, by linarith [hq2.2]⟩, hq3⟩ ?_
        rw [hσH (x 0, r, z) ⟨hpD.1, ⟨hq2.1, by linarith [hq2.2]⟩, hq3⟩ hy.le]
        exact ne_of_lt (sub_neg.2 hq2.2)
    · refine .inl ⟨(hGA _).2 ⟨_, hzoneA (x 0) (shellAngle x) hy hx.1, ?_⟩, ?_⟩
      · show σ (x 0, 3 / 2, shellAngle x) = e x
        rw [← hr]
        exact hpx
      · show H (e x) = 0
        rw [hH]
        exact sub_eq_zero.2 hr
    · refine .inr (mul_pos (hGp ▸ ?_) (by rw [hH]; exact sub_pos.2 hr))
      refine hpos ({x 0} ×ˢ (Ioo (3 / 2) 2 ×ˢ univ)) ?_
        (isPreconnected_singleton.prod (isPreconnected_Ioo.prod isPreconnected_univ)) ?_
        (x 0, 2 - δ, shellAngle x) ⟨rfl, ⟨by linarith, by linarith⟩, mem_univ _⟩ p
        ⟨rfl, ⟨hr, hx.2.2⟩, mem_univ _⟩ (hout _ ⟨hpD.1, ⟨le_rfl, by linarith⟩, mem_univ _⟩)
      · rintro q ⟨hq1, hq2, hq3⟩
        exact ⟨hq1 ▸ hpD.1, ⟨by linarith [hq2.1], hq2.2⟩, hq3⟩
      · rintro ⟨t, r, z⟩ ⟨rfl, hq2, hq3⟩
        refine hne (x 0, r, z) ⟨hpD.1, ⟨by linarith [hq2.1], hq2.2⟩, hq3⟩ ?_
        rw [hσH (x 0, r, z) ⟨hpD.1, ⟨by linarith [hq2.1], hq2.2⟩, hq3⟩ hy.le]
        exact ne_of_gt (sub_pos.2 hq2.1)
  -- blend the level with the sign of the function
  set τ' := (τ + 2) / 2
  let WO : TopologicalSpace.Opens N := ⟨W, hW⟩
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace E3 N
  have : LocallyCompactSpace WO := hW.locallyCompactSpace
  have hinv : Continuous fun y : WO => shellInverse e (y : N) :=
    (continuousOn_shellInverse he).comp_continuous continuous_subtype_val fun y =>
      ((mem_image_middle_iff he).1 y.2).1
  have hHW : Continuous fun y : WO => H y := h.smooth.continuousOn.comp_continuous
    continuous_subtype_val fun y => ((mem_image_middle_iff he).1 y.2).1
  set O : Set WO := {y | (y : N) ∈ c '' A ×ˢ univ} ∪ {y | 0 < G y * H y}
  have hO : IsOpen O := ((hc.isOpenMap _ (hA.2.prod isOpen_univ)).preimage
    continuous_subtype_val).union (isOpen_lt continuous_const (G.continuous.mul hHW))
  set C : Set WO := {y | G y = 0} ∪ {y | τ' ≤ |shellInverse e (y : N) 0|}
  have hC : IsClosed C := (isClosed_eq G.continuous continuous_const).union
    (isClosed_le continuous_const ((PiLp.continuous_apply 2 _ 0).comp hinv).abs)
  have hCO : C ⊆ interior O := by
    rw [hO.interior_eq]
    rintro y (hy | hy)
    · obtain ⟨s, hs, hsy⟩ := (hGA y).1 hy
      exact .inl ⟨(s, ⟨0, by simp⟩), ⟨hs, mem_univ _⟩, (hc0 s).trans hsy⟩
    · have hy' : τ' ≤ |shellInverse e (y : N) 0| := hy
      rcases hzone y (by simp only [τ'] at hy'; linarith) with hz | hz
      · obtain ⟨s, hs, hsy⟩ := (hGA y).1 hz.1
        exact .inl ⟨(s, ⟨0, by simp⟩), ⟨hs, mem_univ _⟩, (hc0 s).trans hsy⟩
      · exact .inr hz
  obtain ⟨φ, hφ1, hφ0, hφI⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (n := (⊤ : ℕ∞)) (𝓡 3) hC hCO
  let φ' : N → ℝ := Subtype.val.extend φ 0
  have hφ' : ∀ y : WO, φ' y = φ y := fun y => Subtype.val_injective.extend_apply _ _ y
  let H' : N → ℝ := fun y =>
    if y ∈ W then φ' y * H y + (1 - φ' y) * (if 0 < G' y then 1 else -1) else H y
  have hH'W : ∀ y : WO, H' y = φ y * H y + (1 - φ y) * (if 0 < G y then 1 else -1) := fun y => by
    simp only [H', if_pos (show (y : N) ∈ W from y.2), hφ', hG']
  have hone : ∀ y : WO, φ y = 1 → H' y = H y := fun y hy => by
    rw [hH'W, hy]
    ring
  have hsgn : ∀ y : WO, (0 < H' y ↔ 0 < G y) ∧ (H' y < 0 ↔ G y < 0) := fun y => by
    obtain ⟨hl, hu⟩ := hφI y
    rcases lt_trichotomy (G y) 0 with hg | hg | hg
    · have : H' y < 0 := by
        rw [hH'W, if_neg hg.not_gt]
        by_cases hy : y ∈ O
        · have hHy : H y < 0 := by
            rcases hy with ⟨⟨s, t⟩, ⟨hs, -⟩, hst⟩ | hy
            · rw [← hst]
              exact ((hGc s hs t).1).1 (by
                rwa [show cW (s, t) = y from Subtype.ext hst])
            · exact (neg_iff_neg_of_mul_pos (show 0 < G y * H y from hy)).1 hg
          rcases hl.eq_or_lt with h0 | h0
          · rw [← h0]
            norm_num
          · linarith [mul_neg_of_pos_of_neg h0 hHy]
        · rw [hφ0 y hy]
          norm_num
      exact ⟨iff_of_false this.le.not_gt hg.le.not_gt, iff_of_true this hg⟩
    · rw [hone y (hφ1.self_of_nhdsSet y (.inl hg)), hGH y hg, hg]
      simp
    · have : 0 < H' y := by
        rw [hH'W, if_pos hg]
        by_cases hy : y ∈ O
        · have hHy : 0 < H y := by
            rcases hy with ⟨⟨s, t⟩, ⟨hs, -⟩, hst⟩ | hy
            · rw [← hst]
              exact ((hGc s hs t).2).1 (by
                rwa [show cW (s, t) = y from Subtype.ext hst])
            · exact (pos_iff_pos_of_mul_pos (show 0 < G y * H y from hy)).1 hg
          rcases hl.eq_or_lt with h0 | h0
          · rw [← h0]
            norm_num
          · linarith [mul_pos h0 hHy]
        · rw [hφ0 y hy]
          norm_num
      exact ⟨iff_of_true this hg, iff_of_false this.le.not_gt hg.le.not_gt⟩
  have hzero : ∀ y : WO, H' y = 0 ↔ G y = 0 := fun y => by
    rcases lt_trichotomy (G y) 0 with hg | hg | hg
    · exact iff_of_false ((hsgn y).2.2 hg).ne hg.ne
    · refine iff_of_true ?_ hg
      rw [hone y (hφ1.self_of_nhdsSet y (.inl hg)), hGH y hg]
    · exact iff_of_false ((hsgn y).1.2 hg).ne' hg.ne'
  have hfar : ∀ x ∈ shellCylinder, τ' ≤ |x 0| → H' (e x) = H (e x) := fun x hx hx0 => by
    by_cases hxW : e x ∈ W
    · exact hone ⟨e x, hxW⟩ (hφ1.self_of_nhdsSet ⟨e x, hxW⟩ (.inr (by
        show τ' ≤ |shellInverse e (e x) 0|
        rwa [shellInverse_apply he hx])))
    · exact if_neg hxW
  have heqA : ∀ y ∈ e '' shellCylinder, H' y = 0 → H' =ᶠ[𝓝 y] H := fun y hy h0 => by
    by_cases hyW : y ∈ W
    · have hyC : (⟨y, hyW⟩ : WO) ∈ C := .inl ((hzero ⟨y, hyW⟩).1 h0)
      have := (eventually_nhdsSet_iff_forall.1 hφ1) _ hyC
      rw [nhds_subtype_eq_comap, eventually_comap] at this
      filter_upwards [this, hW.mem_nhds hyW] with z hz hzW
      exact hone ⟨z, hzW⟩ (hz ⟨z, hzW⟩ rfl)
    · obtain ⟨x, hx, rfl⟩ := hy
      have hx2 : τ' < |x 0| := by
        have : 2 ≤ |x 0| := not_lt.1 fun hlt => hyW (mem_image_of_mem e ⟨hlt, hx⟩)
        simp only [τ']
        linarith
      filter_upwards [(isOpen_image_shell he (isOpen_lt continuous_const
        (PiLp.continuous_apply 2 _ 0).abs)).mem_nhds
          ⟨x, ⟨hx2, hx⟩, rfl⟩] with z hz
      obtain ⟨w, ⟨hw2, hw⟩, rfl⟩ := hz
      exact hfar w hw (le_of_lt hw2)
  have hH' : IsShellLevel e H' := by
    refine ⟨fun y hy => ContMDiffAt.contMDiffWithinAt ?_, fun y hy h0 => ?_,
      ⟨τ', by simp only [τ']; linarith, by simp only [τ']; linarith, fun x hx hx0 => ?_⟩,
      δ, hδ.1, fun x hx => ?_⟩
    · have hHs := h.smooth.contMDiffAt ((isOpen_range_shell he).mem_nhds hy)
      by_cases hH0 : H' y = 0
      · exact hHs.congr_of_eventuallyEq (heqA y hy hH0)
      by_cases hyW : y ∈ W
      · have hφs : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ φ' y := by
          refine (contMDiffAt_subtype_iff (U := WO) (x := ⟨y, hyW⟩)).1 ?_
          rw [show (fun z : WO => φ' z) = φ from funext hφ']
          exact φ.contMDiff.contMDiffAt
        have hg : G' y ≠ 0 := fun hg => hH0 ((hzero ⟨y, hyW⟩).2 (by rwa [← hG' ⟨y, hyW⟩]))
        refine ((hφs.mul hHs).add (((contMDiffAt_const (c := (1 : ℝ))).sub hφs).mul
          (contMDiffAt_const (c := if 0 < G' y then (1 : ℝ) else -1)))).congr_of_eventuallyEq ?_
        have hGy : ContinuousAt G' y := hG'c.continuousAt (hW.mem_nhds hyW)
        have hev : ∀ᶠ z in 𝓝 y, (0 < G' z ↔ 0 < G' y) := by
          rcases hg.lt_or_gt with h' | h'
          · filter_upwards [hGy.eventually (gt_mem_nhds h')] with z hz
            exact iff_of_false hz.le.not_gt h'.le.not_gt
          · filter_upwards [hGy.eventually (lt_mem_nhds h')] with z hz
            exact iff_of_true hz h'
        filter_upwards [hW.mem_nhds hyW, hev] with z hz hz'
        simp only [H', if_pos hz, hz', Pi.add_apply, Pi.mul_apply]
      · obtain ⟨x, hx, rfl⟩ := hy
        refine hHs.congr_of_eventuallyEq ?_
        have hx2 : τ' < |x 0| := by
          have : 2 ≤ |x 0| := not_lt.1 fun hlt => hyW (mem_image_of_mem e ⟨hlt, hx⟩)
          simp only [τ']
          linarith
        filter_upwards [(isOpen_image_shell he (isOpen_lt continuous_const
          (PiLp.continuous_apply 2 _ 0).abs)).mem_nhds ⟨x, ⟨hx2, hx⟩, rfl⟩] with z hz
        obtain ⟨w, ⟨hw2, hw⟩, rfl⟩ := hz
        exact hfar w hw (le_of_lt hw2)
    · have hev := heqA y hy h0
      rw [hev.mfderiv_eq]
      exact h.regular y hy (hev.eq_of_nhds ▸ h0)
    · rw [hfar x hx hx0]
      exact hslab x hx (by simp only [τ'] at hx0; linarith)
    · by_cases hxW : e x ∈ W
      · have hxm : x ∈ shellMiddle := by
          obtain ⟨x', hx', hxe⟩ := hxW
          exact injOn_shell he hx'.2 hx hxe ▸ hx'
        set p : ℝ × ℝ × Circle := (x 0, cylinderRadius x, shellAngle x)
        have hpx : σ p = e x := congrArg e (shellPoint_coords (pos_of_mem_shellCylinder hx))
        rw [(hsgn ⟨e x, hxW⟩).1, (hsgn ⟨e x, hxW⟩).2, ← hG', show
          ((⟨e x, hxW⟩ : WO) : N) = σ p from hpx.symm]
        exact ⟨fun hle => hin p ⟨abs_lt.1 hxm.1, ⟨hx.1, hle⟩, mem_univ _⟩,
          fun hle => hout p ⟨abs_lt.1 hxm.1, ⟨hle, hx.2⟩, mem_univ _⟩⟩
      · rw [show H' (e x) = H (e x) from if_neg hxW]
        exact ⟨fun hle => (hends x hx).1 (by linarith), fun hle => (hends x hx).2 (by linarith)⟩
  -- the three pieces over the middle
  have hZ : {y | y ∈ W ∧ H' y = 0} = Subtype.val '' A := by
    ext y
    constructor
    · rintro ⟨hy, h0⟩
      obtain ⟨s, hs, hsy⟩ := (hGA ⟨y, hy⟩).1 ((hzero ⟨y, hy⟩).1 h0)
      exact ⟨s, hs, hsy⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s.2.1, (hzero ⟨s, s.2.1⟩).2 ((hGA ⟨s, s.2.1⟩).2 ⟨s, hs, rfl⟩)⟩
  have : LocallyConnectedSpace W := hW.locallyConnectedSpace
  have : ConnectedSpace W := Subtype.connectedSpace (isConnected_shellMiddle.image e
    ((continuousOn_shell he).mono inter_subset_right))
  have hside : ∀ (a b : ℝ), -1 ≤ a → b ≤ 1 → a < b →
      IsPreconnected (cW '' A ×ˢ {t : Ioo (-1 : ℝ) 1 | (t : ℝ) ∈ Ioo a b}) ∧
      (cW '' A ×ˢ {t : Ioo (-1 : ℝ) 1 | (t : ℝ) ∈ Ioo a b}).Nonempty := fun a b ha hb hab => by
    obtain ⟨u, hu⟩ := nonempty_Ioo.2 hab
    refine ⟨(isPreconnected_connectedComponent.prod ?_).image _ hcWe.continuous.continuousOn,
      ⟨_, mem_image_of_mem cW (show (s₁, (⟨u, by linarith [hu.1], by linarith [hu.2]⟩ :
        Ioo (-1 : ℝ) 1)) ∈ A ×ˢ _ from ⟨mem_connectedComponent, hu⟩)⟩⟩
    rw [← IsInducing.subtypeVal.isPreconnected_image]
    rw [show Subtype.val '' {t : Ioo (-1 : ℝ) 1 | (t : ℝ) ∈ Ioo a b} = Ioo a b by
      ext v
      exact ⟨fun ⟨t, ht, htv⟩ => htv ▸ ht,
        fun hv => ⟨⟨v, by linarith [hv.1], by linarith [hv.2]⟩, hv, rfl⟩⟩]
    exact isPreconnected_Ioo
  have hin' : ∀ (r : ℝ) (hr : r ∈ Ioo (1 : ℝ) 2), σ (t₀, r, 1) ∈ W := fun r hr => hσW _ (ht₀D r hr)
  have hcomp : ∀ y : W, G y = 0 → {z : W | (z : N) ∈ c '' A ×ˢ univ} ∈ 𝓝 y := fun y hy => by
    obtain ⟨s, hs, hsy⟩ := (hGA y).1 hy
    exact ((hc.isOpenMap _ (hA.2.prod isOpen_univ)).preimage continuous_subtype_val).mem_nhds
      ⟨(s, ⟨0, by simp⟩), ⟨hs, mem_univ _⟩, (hc0 s).trans hsy⟩
  have hup : IsConnected {y : W | 0 < G y} := by
    obtain ⟨hQ, hQne⟩ := hside 0 1 (by norm_num) le_rfl one_pos
    refine isConnected_pos_of_adherent G.continuous hQ hQne ?_
      (x₁ := ⟨_, hin' (1 + δ) ⟨by linarith, by linarith⟩⟩) ?_ fun y hy => ?_
    · rintro _ ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
      exact (hGs s hs t).2 ht.1
    · rw [← hG']
      exact (hin _ ⟨abs_lt.1 ht₀.2, ⟨by linarith, le_rfl⟩, mem_univ _⟩).le
    · filter_upwards [hcomp y hy] with z hz hzpos
      obtain ⟨⟨s, t⟩, ⟨hs, -⟩, hst⟩ := hz
      obtain rfl : cW (s, t) = z := Subtype.ext hst
      refine ⟨(s, t), ⟨hs, ?_, t.2.2⟩, rfl⟩
      by_contra hle
      rcases (not_lt.1 hle).lt_or_eq with h' | h'
      · exact ((hGs s hs t).1 h').not_gt hzpos
      · exact hzpos.ne' ((hG0 _).2 ⟨(s, t), ⟨hs, Subtype.ext h'⟩, rfl⟩)
  have hdown : IsConnected {y : W | 0 < -G y} := by
    obtain ⟨hQ, hQne⟩ := hside (-1) 0 le_rfl (by norm_num) (by norm_num)
    refine isConnected_pos_of_adherent G.continuous.neg hQ hQne ?_
      (x₁ := ⟨_, hin' (2 - δ) ⟨by linarith, by linarith⟩⟩) ?_ fun y hy => ?_
    · rintro _ ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
      exact neg_pos.2 ((hGs s hs t).1 ht.2)
    · rw [← hG', neg_nonpos]
      exact (hout _ ⟨abs_lt.1 ht₀.2, ⟨le_rfl, by linarith⟩, mem_univ _⟩).le
    · filter_upwards [hcomp y (neg_eq_zero.1 hy)] with z hz hzpos
      obtain ⟨⟨s, t⟩, ⟨hs, -⟩, hst⟩ := hz
      obtain rfl : cW (s, t) = z := Subtype.ext hst
      refine ⟨(s, t), ⟨hs, t.2.1, ?_⟩, rfl⟩
      by_contra hle
      rcases (not_lt.1 hle).lt_or_eq with h' | h'
      · exact ((hGs s hs t).2 h').not_gt (neg_pos.1 hzpos)
      · exact hzpos.ne' (neg_eq_zero.2 ((hG0 _).2 ⟨(s, t), ⟨hs, Subtype.ext h'.symm⟩, rfl⟩))
  refine ⟨H', hH', ⟨A, hA, hZ⟩, hZ ▸ isConnected_connectedComponent.image _
    continuous_subtype_val.continuousOn, ?_, ?_⟩
  · convert hdown.image Subtype.val continuous_subtype_val.continuousOn using 1
    ext y
    exact ⟨fun ⟨hy, hlt⟩ => ⟨⟨y, hy⟩, neg_pos.2 ((hsgn ⟨y, hy⟩).2.1 hlt), rfl⟩,
      fun ⟨w, hw, hwy⟩ => hwy ▸ ⟨w.2, (hsgn w).2.2 (neg_pos.1 hw)⟩⟩
  · convert hup.image Subtype.val continuous_subtype_val.continuousOn using 1
    ext y
    exact ⟨fun ⟨hy, hlt⟩ => ⟨⟨y, hy⟩, (hsgn ⟨y, hy⟩).1.1 hlt, rfl⟩,
      fun ⟨w, hw, hwy⟩ => hwy ▸ ⟨w.2, (hsgn w).1.2 hw⟩⟩

end Canon.Smoothing
