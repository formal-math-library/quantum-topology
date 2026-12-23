import Canon.Other.Proofs.Lemmas.Manifold.ConstrainedBand
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Flows along the band of a core

Where the height is regular on the band of a core, and independent of the core on its edge and of
the core and a third function on a closed set there, a field raises the height at unit speed,
keeps the core near its edge and the third function near the set. Its flow lines from the band
stay in it while the height does, and nearby lines change the three functions in the same way.

## Main results

* `Canon.Sutured.exists_bandField`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

omit [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- Along lines near one that runs in an open set where the field carries the function to a
constant, the function changes linearly. -/
private theorem eventually_map_flow {f : N → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) {v : ℝ}
    {X : (y : N) → TangentSpace (𝓡 3) y} {O : Set N} (hO : IsOpen O)
    (hX : ∀ y ∈ O, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f y (X y) = v) {Φ : ℝ → N → N}
    (h0 : ∀ x, Φ 0 x = x) (hint : ∀ x, IsMIntegralCurve (fun t => Φ t x) X)
    (hc : Continuous fun p : ℝ × N => Φ p.1 p.2) {t : ℝ} {x : N}
    (hmem : ∀ r ∈ Icc (0 : ℝ) 1, Φ (r * t) x ∈ O) :
    ∀ᶠ p in 𝓝 (t, x), f (Φ p.1 p.2) = f p.2 + p.1 * v := by
  have hev : ∀ᶠ p in 𝓝 (t, x), ∀ r ∈ Icc (0 : ℝ) 1, Φ (r * p.1) p.2 ∈ O :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun r hr =>
      ((hc.comp ((continuous_snd.mul (continuous_fst.comp continuous_fst)).prodMk
        (continuous_snd.comp continuous_fst))).tendsto ((t, x), r)).eventually_mem
          (hO.mem_nhds (hmem r hr))
  filter_upwards [hev] with p hp
  have hI : ∀ u ∈ uIcc 0 p.1, Φ u p.2 ∈ O := fun u hu => by
    rw [← segment_eq_uIcc, segment_eq_image'] at hu
    obtain ⟨r, hr, rfl⟩ := hu
    simpa using hp r hr
  have := map_curve_eq_add_smul (hint p.2) hf.continuous hO
    (fun y hy => ⟨(hf y).mdifferentiableAt (by simp), hX y hy⟩)
    (t₀ := 0) (left_mem_uIcc (a := (0 : ℝ)) (b := p.1)) (fun u hu _ => hI u hu) p.1 right_mem_uIcc
  simpa [h0, mul_comm] using this

/-- **A field along the band of a core.** -/
theorem exists_bandField {h k q : N → ℝ} (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k) (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ q) {η : ℝ}
    (hC : IsCompact {x | h x ∈ Icc 0 η ∧ 0 ≤ k x}) {Z : Set N} (hZ : IsClosed Z)
    (hdh : ∀ x, h x ∈ Icc 0 η → 0 ≤ k x → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0)
    (hhk : ∀ x, h x ∈ Icc 0 η → k x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h y, k y)) x))
    (hZk : ∀ x ∈ Z, k x = 0 ∧ q x = 0)
    (hhkq : ∀ x ∈ Z, h x ∈ Icc 0 η →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (h y, k y, q y)) x))
    (hZloc : ∀ x ∈ Z, h x ∈ Icc 0 η →
      ∀ᶠ y in 𝓝 x, h y ∈ Icc 0 η → k y = 0 → q y = 0 → y ∈ Z) :
    ∃ (X : (y : N) → TangentSpace (𝓡 3) y) (C V W : Set N),
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun y ↦ (⟨y, X y⟩ : TangentBundle (𝓡 3) N)) ∧
      IsCompact C ∧
      (∀ y ∉ C, X y = 0) ∧
      IsOpen V ∧ (∀ x, h x ∈ Icc 0 η → 0 ≤ k x → x ∈ V) ∧
      (∀ y ∈ V, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h y (X y) = (1 : ℝ)) ∧
      IsOpen W ∧ (∀ x, h x ∈ Icc 0 η → k x = 0 → x ∈ W) ∧
      (∀ y ∈ W, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k y (X y) = (0 : ℝ)) ∧
      ∀ Φ : ℝ → N → N, (∀ x, Φ 0 x = x) → (∀ x, IsMIntegralCurve (fun t => Φ t x) X) →
        (Continuous fun p : ℝ × N => Φ p.1 p.2) →
        ∀ x, h x ∈ Icc 0 η → 0 ≤ k x → ∀ t, h x + t ∈ Icc 0 η →
          0 ≤ k (Φ t x) ∧ h (Φ t x) = h x + t ∧ (k (Φ t x) = 0 ↔ k x = 0) ∧
          (Φ t x ∈ Z ↔ x ∈ Z) ∧
          ∀ᶠ p in 𝓝 (t, x), h (Φ p.1 p.2) = h p.2 + p.1 ∧ (k x = 0 → k (Φ p.1 p.2) = k p.2) ∧
            (x ∈ Z → q (Φ p.1 p.2) = q p.2) := by
  classical
  set σ : Bool → N → ℝ := fun b => cond b q k
  set S : Bool → Set N := fun b => cond b Z {x | k x = 0}
  have hσ : ∀ b, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (σ b) := fun b => by cases b; exacts [hk, hq]
  have hS : ∀ b, IsClosed (S b) := fun b => by
    cases b; exacts [isClosed_eq hk.continuous continuous_const, hZ]
  have heq : {x | 0 ≤ k x} ∩ h ⁻¹' Icc 0 η = {x | h x ∈ Icc 0 η ∧ 0 ≤ k x} := inter_comm _ _
  have hmd : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {G : N → V},
      ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ G → ∀ y, MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) G y :=
    fun hG y => (hG y).mdifferentiableAt (by simp)
  have hind : ∀ x ∈ {x | 0 ≤ k x} ∩ h ⁻¹' Icc 0 η, ∀ (c : ℝ) (v : Bool → ℝ), ∃ w,
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x w = c ∧
        ∀ b, x ∈ S b → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (σ b) x w = v b := by
    rintro x ⟨hx0, hxI⟩ c v
    by_cases hxZ : x ∈ Z
    · obtain ⟨w, hw, hwk, hwq⟩ := exists_mfderiv_triple (hmd hh x) (hmd hk x) (hmd hq x)
        (hhkq x hxZ hxI) c (v false) (v true)
      exact ⟨w, hw, fun b _ => by cases b; exacts [hwk, hwq]⟩
    · by_cases hxk : k x = 0
      · obtain ⟨w, hw, hwk⟩ := exists_mfderiv_pair (hmd hh x) (hmd hk x) (hhk x hxI hxk) c (v false)
        exact ⟨w, hw, fun b hb => by cases b; exacts [hwk, absurd hb hxZ]⟩
      · obtain ⟨w, hw⟩ := exists_mfderiv_single (hdh x hxI hx0) c
        exact ⟨w, hw, fun b hb => by cases b; exacts [absurd hb hxk, absurd hb hxZ]⟩
  obtain ⟨X, C, V, W, hX, hCc, hX0, hV, hBV, hXh, hW⟩ :=
    exists_constrained_field hh hσ (heq ▸ hC) hS hind
  refine ⟨X, C, V, W false, hX, hCc, hX0, hV, fun x hxI hx0 => hBV ⟨hx0, hxI⟩, hXh, (hW false).1,
    fun x hxI hx0 => (hW false).2.1 ⟨⟨hx0.ge, hxI⟩, hx0⟩, (hW false).2.2,
    fun Φ h0 hint hΦc x hxI hx0 t ht => ?_⟩
  have hline : ∀ u, h x + u ∈ Icc 0 η →
      Φ u x ∈ {x | 0 ≤ k x} ∧ h (Φ u x) = h x + u ∧ ∀ b, Φ u x ∈ S b ↔ x ∈ S b := fun u hu => by
    have key := mem_band_of_curve (σ := σ) (Z := S) (K := {x | 0 ≤ k x}) (J := {false}) (a := 0)
      (b := η) hh hσ (heq ▸ hC) hS
      (fun b y hy hyS => by cases b; exacts [hyS, (hZk y hyS).2])
      (fun y hy j hj => by obtain rfl := hj; exact ⟨hy.1, fun h => h⟩)
      (fun y hy => Eventually.of_forall fun z _ hz _ => hz false rfl)
      (fun b y hy hyS => by
        cases b
        · exact Eventually.of_forall fun z _ hz => hz false hyS
        · filter_upwards [hZloc y hyS hy.2] with z hz hzC hzσ
          exact hz hzC.2 (hzσ false (hZk y hyS).1) (hzσ true hyS))
      hV hBV hXh hW (hint x) (by simp only [h0]; exact ⟨hx0, hxI⟩) u
      ⟨by simp only [h0]; linarith [hu.1], by simp only [h0]; linarith [hu.2]⟩
    simpa only [h0] using key
  obtain ⟨hkt, hht, hSt⟩ := hline t ht
  have hseg : ∀ r ∈ Icc (0 : ℝ) 1, h x + r * t ∈ Icc 0 η := fun r hr =>
    (convex_Icc (0 : ℝ) η).add_smul_mem hxI ht hr
  have hband : ∀ r ∈ Icc (0 : ℝ) 1, Φ (r * t) x ∈ {x | 0 ≤ k x} ∩ h ⁻¹' Icc 0 η := fun r hr => by
    obtain ⟨h1, h2, -⟩ := hline _ (hseg r hr)
    exact ⟨h1, show h _ ∈ Icc 0 η by rw [h2]; exact hseg r hr⟩
  refine ⟨hkt, hht, hSt false, hSt true, ?_⟩
  have hev : ∀ b, x ∈ S b → ∀ᶠ p in 𝓝 (t, x), σ b (Φ p.1 p.2) = σ b p.2 := fun b hb => by
    have := eventually_map_flow (hσ b) (hW b).1 (hW b).2.2 h0 hint hΦc
      fun r hr => (hW b).2.1 ⟨hband r hr, ((hline _ (hseg r hr)).2.2 b).2 hb⟩
    simpa using this
  refine (show ∀ᶠ p in 𝓝 (t, x), h (Φ p.1 p.2) = h p.2 + p.1 from ?_).and
    (.and (eventually_imp_distrib_left.2 fun hb => hev false hb)
      (eventually_imp_distrib_left.2 fun hb => hev true hb))
  simpa using eventually_map_flow hh hV hXh h0 hint hΦc fun r hr => hBV (hband r hr)

end Canon.Sutured

end
