/-
Open maps to a disc with compact sublevel sets.
-/
import Mathlib.Analysis.Complex.Basic

/-!
# Open maps to a disc

A locally injective open map to a disc is a bijection, if its sublevel sets are compact and it has
exactly one zero.

## Main results

* `SeibergWitten.VortexSurface.bijOn_ball_of_isCompact`: the criterion.
* `SeibergWitten.VortexSurface.bijOn_prod_ball`: families of such maps.
-/

open Filter Set Topology

namespace SeibergWitten.VortexSurface

variable {X : Type*} [TopologicalSpace X] [T2Space X] {D : Set X} {ζ : X → ℂ}
  (hζ : ContinuousOn ζ D) (h2 : ∀ p ∈ D, ∀ N ∈ 𝓝 p, ζ '' (N ∩ D) ∈ 𝓝 (ζ p))
include hζ h2

private theorem injOn_of_isCompact
    (hD : ∀ p ∈ D, IsCompact {q | q ∈ D ∧ ‖ζ q‖ ≤ ‖ζ p‖})
    (h1 : ∀ p ∈ D, ∃ N ∈ 𝓝 p, InjOn ζ (N ∩ D))
    (h3 : ∀ p ∈ D, ∀ q ∈ D, ζ p = 0 → ζ q = 0 → p = q) : InjOn ζ D := by
  intro p hp p' hp' hpp'
  by_contra hne
  set K : Set X := {q | q ∈ D ∧ ‖ζ q‖ ≤ ‖ζ p‖}
  have hK : IsCompact K := hD p hp
  have hKζ : ContinuousOn ζ K := hζ.mono fun q hq => hq.1
  set P : Set (X × X) := {q | q ∈ K ×ˢ K ∧ ζ q.1 = ζ q.2 ∧ q.1 ≠ q.2}
  have hP : IsCompact P := by
    refine (hK.prod hK).of_isClosed_subset (isClosed_of_closure_subset fun q hq => ?_)
      fun q hq => hq.1
    have hqK : q ∈ K ×ˢ K := closure_minimal (fun q hq => hq.1) (hK.prod hK).isClosed hq
    have h4 : ζ q.1 = ζ q.2 := by
      have h5 : ContinuousOn (fun q : X × X => ζ q.1 - ζ q.2) (K ×ˢ K) :=
        (hKζ.comp continuousOn_fst fun q hq => hq.1).sub
          (hKζ.comp continuousOn_snd fun q hq => hq.2)
      have h6 : IsClosed ((K ×ˢ K) ∩ (fun q : X × X => ζ q.1 - ζ q.2) ⁻¹' {0}) :=
        h5.preimage_isClosed_of_isClosed (hK.prod hK).isClosed isClosed_singleton
      have h7 : P ⊆ (K ×ˢ K) ∩ (fun q : X × X => ζ q.1 - ζ q.2) ⁻¹' {0} := fun q hq =>
        ⟨hq.1, sub_eq_zero.2 hq.2.1⟩
      exact sub_eq_zero.1 (closure_minimal h7 h6 hq).2
    refine ⟨hqK, h4, fun h5 => ?_⟩
    obtain ⟨N, hN, hNi⟩ := h1 q.1 hqK.1.1
    obtain ⟨x, hx, hxP⟩ := mem_closure_iff_nhds.1 hq (N ×ˢ N) (prod_mem_nhds hN (h5 ▸ hN))
    have hx1 : x.1 ∈ N ∩ D := ⟨hx.1, hxP.1.1.1⟩
    have hx2 : x.2 ∈ N ∩ D := ⟨hx.2, hxP.1.2.1⟩
    exact hxP.2.2 (hNi hx1 hx2 hxP.2.1)
  have hP0 : (p, p') ∈ P := ⟨⟨⟨hp, le_rfl⟩, ⟨hp', hpp' ▸ le_rfl⟩⟩, hpp', hne⟩
  obtain ⟨q, hq, hm⟩ := hP.exists_isMinOn ⟨_, hP0⟩
    ((hKζ.comp continuousOn_fst fun q (hq : q ∈ P) => hq.1.1).norm)
  rcases eq_or_ne (ζ q.1) 0 with h0 | h0
  · exact hq.2.2 (h3 _ hq.1.1.1 _ hq.1.2.1 h0 (hq.2.1 ▸ h0))
  obtain ⟨A, B, hA, hB, hqA, hqB, hAB⟩ := t2_separation hq.2.2
  have h5 (z : ℂ) : Tendsto (fun s : ℝ => s * z) (𝓝[<] 1) (𝓝 z) := by
    have h6 : Tendsto (fun s : ℝ => s * z) (𝓝 1) (𝓝 z) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    exact h6.mono_left nhdsWithin_le_nhds
  have h4 : ∀ᶠ s : ℝ in 𝓝[<] 1, (s * ζ q.1 ∈ ζ '' (A ∩ D) ∧ s * ζ q.2 ∈ ζ '' (B ∩ D)) ∧
      s ∈ Ioo (0 : ℝ) 1 :=
    (((h5 _).eventually (h2 _ hq.1.1.1 A (hA.mem_nhds hqA))).and
      ((h5 _).eventually (h2 _ hq.1.2.1 B (hB.mem_nhds hqB)))).and (Ioo_mem_nhdsLT one_pos)
  obtain ⟨s, ⟨⟨x, hx, hxs⟩, y, hy, hys⟩, hs⟩ := h4.exists
  have h5 : ‖ζ x‖ < ‖ζ q.1‖ := by
    rw [hxs, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1.le]
    exact mul_lt_of_lt_one_left (norm_pos_iff.2 h0) hs.2
  have h6 : ζ x = ζ y := by rw [hxs, hys, hq.2.1]
  have h7 : ‖ζ x‖ ≤ ‖ζ p‖ := h5.le.trans hq.1.1.2
  exact (hm (a := (x, y)) ⟨⟨⟨hx.2, h7⟩, ⟨hy.2, h6 ▸ h7⟩⟩, h6, fun h : x = y =>
    disjoint_left.1 hAB hx.1 (h ▸ hy.1)⟩).not_gt h5

/-- **Open maps to a disc** with compact sublevel sets and one zero are bijections, if they are
locally injective. -/
theorem bijOn_ball_of_isCompact {r : ℝ} (hr : ∀ p ∈ D, ‖ζ p‖ < r)
    (hD : ∀ s < r, IsCompact {q | q ∈ D ∧ ‖ζ q‖ ≤ s})
    (h1 : ∀ p ∈ D, ∃ N ∈ 𝓝 p, InjOn ζ (N ∩ D)) {o : X} (ho : o ∈ D) (h0 : ζ o = 0)
    (h3 : ∀ p ∈ D, ζ p = 0 → p = o) : BijOn ζ D (Metric.ball 0 r) := by
  refine ⟨fun p hp => mem_ball_zero_iff.2 (hr p hp), injOn_of_isCompact hζ h2 (fun p hp => hD _
    (hr p hp)) h1 fun p hp q hq h4 h5 => (h3 p hp h4).trans (h3 q hq h5).symm, fun z hz => ?_⟩
  have hK := (hD ‖z‖ (mem_ball_zero_iff.1 hz)).image_of_continuousOn (hζ.mono fun q hq => hq.1)
  have hc : Continuous fun s : ℝ => (s : ℂ) * z := by fun_prop
  set T : Set ℝ := {s | (s : ℂ) * z ∈ ζ '' {q | q ∈ D ∧ ‖ζ q‖ ≤ ‖z‖}}
  have hT : IsClosed T := hK.isClosed.preimage hc
  have h4 : Icc (0 : ℝ) 1 ⊆ T := by
    refine (hT.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin
      ⟨o, ⟨ho, by simp [h0]⟩, by simp [h0]⟩ fun s hs => ?_
    obtain ⟨⟨p, hp, hps⟩, hs0, hs1⟩ := hs
    have h5 : ζ '' D ∈ 𝓝 ((s : ℂ) * z) := by
      simpa [hps] using h2 p hp.1 univ univ_mem
    filter_upwards [(hc.tendsto s).mono_left nhdsWithin_le_nhds |>.eventually h5,
      Ioo_mem_nhdsGT hs1] with x ⟨q, hq, hqx⟩ hx
    refine ⟨q, ⟨hq, ?_⟩, hqx⟩
    rw [hqx, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hs0.trans hx.1.le)]
    exact mul_le_of_le_one_left (norm_nonneg z) hx.2.le
  obtain ⟨q, hq, hqz⟩ := h4 (right_mem_Icc.2 zero_le_one)
  exact ⟨q, hq.1, by simpa using hqz⟩

omit hζ h2 in
/-- **Coordinates near a surface.** Let `foot` retract the set `W` onto the zeros of `ζ`, and let
`b` be constant on its fibres and injective on the zeros. If the pair of `b` and `ζ` is locally
injective and open, and the fibres are compact, then it is a bijection to a product with a disc. -/
theorem bijOn_prod_ball {X : Type*} [TopologicalSpace X] [T2Space X] {W : Set X} {b ζ : X → ℂ}
    {foot : X → X} {r : ℝ} (hζ : ContinuousOn ζ W) (hr : ∀ p ∈ W, ‖ζ p‖ < r)
    (hopen : ∀ p ∈ W, ∀ N ∈ 𝓝 p, (fun p => (b p, ζ p)) '' (N ∩ W) ∈ 𝓝 (b p, ζ p))
    (hinj : ∀ p ∈ W, ∃ N ∈ 𝓝 p, InjOn (fun p => (b p, ζ p)) (N ∩ W))
    (hfoot : ∀ p ∈ W, foot p ∈ W ∧ foot (foot p) = foot p ∧ ζ (foot p) = 0 ∧ b (foot p) = b p)
    (h0 : ∀ p ∈ W, ζ p = 0 → foot p = p)
    (hb : ∀ p ∈ W, ∀ q ∈ W, ζ p = 0 → ζ q = 0 → b p = b q → p = q)
    (hK : ∀ p ∈ W, ∀ s < r, IsCompact {q | q ∈ W ∧ foot q = foot p ∧ ‖ζ q‖ ≤ s}) :
    BijOn (fun p => (b p, ζ p)) W ((b '' W) ×ˢ Metric.ball 0 r) := by
  have h1 (p : X) (hp : p ∈ W) (q : X) (hq : q ∈ W) (h : b p = b q) : foot p = foot q := by
    obtain ⟨h2, -, h3, h4⟩ := hfoot p hp
    obtain ⟨h5, -, h6, h7⟩ := hfoot q hq
    exact hb _ h2 _ h5 h3 h6 (h4.trans (h.trans h7.symm))
  have h2 (p : X) (hp : p ∈ W) : BijOn ζ {q | q ∈ W ∧ foot q = foot p} (Metric.ball 0 r) := by
    obtain ⟨h2, h3, h4, -⟩ := hfoot p hp
    refine bijOn_ball_of_isCompact (hζ.mono fun q hq => hq.1) (fun q hq N hN => ?_)
      (fun q hq => hr q hq.1) (fun s hs => ?_) (fun q hq => ?_) (o := foot p) ⟨h2, h3⟩ h4
      fun q hq h5 => (h0 q hq.1 h5).symm.trans hq.2
    · have h5 : ∀ᶠ z in 𝓝 (ζ q), (b q, z) ∈ (fun p => (b p, ζ p)) '' (N ∩ W) :=
        (Continuous.prodMk_right (b q)).continuousAt.eventually (hopen q hq.1 N hN)
      filter_upwards [h5] with z ⟨x, hx, hxz⟩
      obtain ⟨h6, h7⟩ := Prod.mk.inj hxz
      exact ⟨x, ⟨hx.1, hx.2, (h1 x hx.2 q hq.1 h6).trans hq.2⟩, h7⟩
    · simpa only [mem_ofPred_eq, and_assoc] using hK p hp s hs
    · obtain ⟨N, hN, hNi⟩ := hinj q hq.1
      refine ⟨N, hN, fun x hx y hy hxy => hNi ⟨hx.1, hx.2.1⟩ ⟨hy.1, hy.2.1⟩ (Prod.ext ?_ hxy)⟩
      show b x = b y
      rw [← (hfoot x hx.2.1).2.2.2, ← (hfoot y hy.2.1).2.2.2, hx.2.2, hy.2.2]
  refine ⟨fun p hp => ⟨mem_image_of_mem b hp, mem_ball_zero_iff.2 (hr p hp)⟩,
    fun p hp q hq hpq => ?_, ?_⟩
  · obtain ⟨h3, h4⟩ := Prod.mk.inj hpq
    exact (h2 q hq).injOn ⟨hp, h1 p hp q hq h3⟩ ⟨hq, rfl⟩ h4
  · rintro ⟨-, z⟩ ⟨⟨p, hp, rfl⟩, hz⟩
    obtain ⟨q, hq, rfl⟩ := (h2 p hp).surjOn hz
    refine ⟨q, hq.1, Prod.ext ?_ rfl⟩
    show b q = b p
    rw [← (hfoot q hq.1).2.2.2, ← (hfoot p hp).2.2.2, hq.2]

end SeibergWitten.VortexSurface
