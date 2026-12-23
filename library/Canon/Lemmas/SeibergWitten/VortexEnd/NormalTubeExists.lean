/-
The normal section of a current has normal discs where the current is simple.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.CoreSheets
import Canon.Lemmas.SeibergWitten.VortexEnd.NormalTube
import Canon.Lemmas.SeibergWitten.VortexSurface.CurrentZeros
import Canon.Lemmas.SeibergWitten.VortexSurface.DiscRegion
import Canon.Lemmas.SeibergWitten.VortexSurface.SeamUnion
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.SeibergWitten.VortexEnd.NormalTubeExists.Basic

/-!
# Existence of normal discs

A section over the product of the line with a three-manifold has its zeros along a current. We show
that a normal section of the current has small discs where the current is simple: they meet only
neighbouring parts of this region, and at the ends their centres are on the sheets.

## Main results

* `SeibergWitten.VortexEnd.exists_isNormalTube`: the normal discs.
-/

open Complex Filter Manifold Polynomial SeibergWitten.LargeField SeibergWitten.VortexLine
open SeibergWitten.VortexSurface Set Topology
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : Y → Fin 3 → ℝ} {ι : Type*} [Finite ι]
  {T : ι → LinearTube e} {k m m' : ι → ℕ} {ν : ι → ℝ} {S₀ : ℝ}
  {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ} {Z : Set (ℝ × Y)}
  {σ₀ : ℝ → Y → ℍ[ℝ]} {c : (i : ι) → Fin (m i) → ℝ × ℝ → ℂ}
  {c' : (i : ι) → Fin (m' i) → ℝ × ℝ → ℂ} {x x' : Y → ℍ[ℝ]} {n n' : ι → ℤ}

omit [T2Space Y] [CompactSpace Y] [IsManifold (𝓡 3) ∞ Y] [Finite ι] in
/-- Points of a tube outside a smaller tube or in another one. -/
private theorem apply_notMem_image
    (hTd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    {i j : ι} {p : ℝ × ℂ} {ρ : ℝ} (hp : ‖p.2‖ < (T i).radius) (hρ : ρ ≤ (T j).radius)
    (h : j = i → ρ ≤ ‖p.2‖) : T i p ∉ (T j).image ρ := by
  rintro ⟨p', hp', h1⟩
  have h2 : ‖p'.2‖ < ρ := hp'
  rcases eq_or_ne j i with rfl | hij
  · rw [(((T j).eq_iff p' p (h2.trans_le hρ) hp).1 h1).1] at h2
    exact h2.not_ge (h rfl)
  · exact disjoint_left.1 (hTd hij) ⟨p', h2.trans_le hρ, h1⟩ ⟨p, hp, rfl⟩

include he in
omit [CompactSpace Y] in
/-- The boundary of the complement of the tubes. -/
private theorem exists_eq_of_mem_frontier {ρ : ι → ℝ} (hρ : ∀ i, ρ i < (T i).radius) {q : ℝ × Y}
    (hq : q ∈ frontier {q : ℝ × Y | ∀ i, q.2 ∉ (T i).image (ρ i)}) :
    (∀ i, q.2 ∉ (T i).image (ρ i)) ∧ ∃ i p, q.2 = T i p ∧ ‖p.2‖ = ρ i := by
  have h1 : IsClosed {q : ℝ × Y | ∀ i, q.2 ∉ (T i).image (ρ i)} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun i =>
      ((T i).isOpen_image he (hρ i).le).isClosed_compl.preimage continuous_snd
  have h2 : ∀ i, q.2 ∉ (T i).image (ρ i) := h1.frontier_subset hq
  refine ⟨h2, ?_⟩
  by_contra! h3
  refine hq.2 (mem_interior_iff_mem_nhds.2 ?_)
  have h4 (i : ι) : ∀ᶠ x in 𝓝 q, x.2 ∉ T i '' {p | ‖p.2‖ ≤ ρ i} := by
    refine continuous_snd.continuousAt.eventually_mem
      (((T i).isClosed_image_le (hρ i)).isOpen_compl.mem_nhds ?_)
    rintro ⟨p, hp, h5⟩
    exact h3 i p h5.symm (le_antisymm hp (not_lt.1 fun h6 => h2 i ⟨p, h6, h5⟩))
  filter_upwards [eventually_all.2 h4] with x hx i ⟨p, hp, hi⟩
  exact hx i ⟨p, (show ‖p.2‖ < ρ i from hp).le, hi⟩

omit [T2Space Y] in
/-- At one end the section is bounded below off the tubes, and its zeros are the sheets. -/
private theorem exists_end {ς : ℝ} (hσ : Continuous fun p : ℝ × Y => σ₀ p.1 p.2)
    (h0 : ∀ p : ℝ × Y, σ₀ p.1 p.2 = 0 → p ∈ Z ∨ ∃ i t, k i ≠ 0 ∧ p.2 = T i (t, 0))
    (hc : IsPolynomialEnd he u v T k Z ς c) (hx : HasPolynomialEnd T c n x fun s => σ₀ (ς * s))
    (hs : ∀ i, 1 < m i → HasSheets (T i) (ν i) ς S₀ (c i) (a i)) :
    ∃ b > 0, ∀ᶠ s in atTop, (∀ y, (∀ i, y ∉ (T i).image ((T i).radius / 2)) →
      b ≤ ‖σ₀ (ς * s) y‖) ∧ ∀ i, 1 < m i → ∀ p : ℝ × ℂ, 2 * ‖p.2‖ < (T i).radius →
        (σ₀ (ς * s) (T i p) = 0 ↔ ∃ j, exp (-(ν i * p.1 * I)) * p.2 = a i j ⟨s, ς * p.1⟩) := by
  obtain ⟨b, hb, h1⟩ := hx.exists_le_norm hσ h0 hc
  refine ⟨b, hb, h1.and (eventually_all.2 fun i => ?_)⟩
  filter_upwards [hx.eventually_eq_zero_iff (hc.exists_hasDecay i), eventually_gt_atTop S₀]
    with s h2 h3 hi p hp
  rw [h2 p hp, ← mul_eq_zero_iff_left (exp_ne_zero (-(m i * ν i * p.1 * I))),
    ← (hs i hi).eval_eq s p.1 p.2 h3, sheetPolynomial, eval_prod, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]

variable (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  (hTd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
  (hσ₀ : ∀ p, IsSectionAt he u v T k Z σ₀ p) (hc : IsPolynomialEnd he u v T k Z (-1) c)
  (hc' : IsPolynomialEnd he u v T k Z 1 c') (hx : HasPolynomialEnd T c n x fun s => σ₀ (-s))
  (hx' : HasPolynomialEnd T c' n' x' σ₀)
  (hs : ∀ i, 1 < m i → HasSheets (T i) (ν i) (-1) S₀ (c i) (a i))
  (hs' : ∀ i, 1 < m' i → HasSheets (T i) (ν i) 1 S₀ (c' i) (a' i))

include hn hn1 hv hv1 hTd hσ₀ hc hc' hx hx' hs hs'

/-- **The normal section of a current has normal discs** where the current is simple. -/
theorem exists_isNormalTube {l : ℝ} : (∀ i, k i ≤ m i ∧ k i ≤ m' i) ∧
    ∃ S₁ : ℝ, ∀ S, S₁ ≤ S → ∃ r₀ > 0, ∀ (r ε d : ℝ) (σ P B : ℝ → Y → ℍ[ℝ]) (foot : ℝ × Y → ℝ × Y)
      (R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]), let Ω := simpleRegion T k m m' (S + 2 * l) r (1 / 2)
      0 < r → r ≤ r₀ → IsNormalSection he u (fun _ => v) Ω σ P B → IsPositiveMultiple Ω ε σ₀ σ →
        IsRetraction e σ d foot R →
          ∃ d' ≤ d, IsNormalTube he u v T k m m' ν a a' S l r d' σ P B foot R := by
  have hk (i : ι) : k i ≤ m i ∧ k i ≤ m' i := by
    rcases Nat.eq_zero_or_pos (k i) with h | h
    · exact h ▸ ⟨Nat.zero_le _, Nat.zero_le _⟩
    · exact ⟨(hc.exists_card_eq (ν := ν) (.inr rfl) h).1,
        (hc'.exists_card_eq (ν := ν) (.inl rfl) h).1⟩
  refine ⟨hk, ?_⟩
  have hT (i : ι) := (T i).radius_pos
  have hσc : Continuous fun p : ℝ × Y => σ₀ p.1 p.2 := continuous_iff_continuousAt.2 fun p =>
    (hσ₀ p).eventually_contMDiffAt.self_of_nhds.continuousAt
  have h0 (p : ℝ × Y) (hp : σ₀ p.1 p.2 = 0) :=
    (hσ₀ p).eventually_eq_zero_iff.self_of_nhds.1 hp
  obtain ⟨b, hb, hL⟩ := exists_end (ς := -1) hσc h0 hc (by simpa using hx) hs
  obtain ⟨b', hb', hR⟩ := exists_end (ς := 1) hσc h0 hc' (by simpa using hx') hs'
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hL.and hR)
  refine ⟨max (N + 1) S₀, fun S hS => ?_⟩
  have hS0 := (le_max_right _ _).trans hS
  replace hS := (le_max_left _ _).trans hS
  -- the section is large off the tubes
  have hoff {q : ℝ × Y} (hq : ∀ i, q.2 ∉ (T i).image ((T i).radius / 2))
      (hqN : q.1 ≤ -N ∨ N ≤ q.1) : min b b' ≤ ‖σ₀ q.1 q.2‖ := by
    rcases hqN with h | h
    · simpa using (min_le_left b b').trans ((hN (-q.1) (by linarith)).1.1 q.2 hq)
    · simpa using (min_le_right b b').trans ((hN q.1 h).2.1 q.2 hq)
  -- the radius of tubes about the cores without other zeros
  have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, 2 * r < (T i).radius := eventually_all.2 fun i =>
    eventually_of_mem (Ioo_mem_nhdsGT (half_pos (hT i))) fun r hr => by linarith [hr.2]
  obtain ⟨r₀, ⟨h1, h2⟩, hr₀⟩ := ((h1.and (eventually_exists_le_norm hσc (fun _ _ _ _ => hσ₀ _)
    (S + 2 * l))).and self_mem_nhdsWithin).exists
  refine ⟨r₀ / 2, half_pos hr₀, ?_⟩
  intro r ε d σ P B foot R Ω hr hr' hσ hpm hd
  have hrT (i : ι) : 4 * r < (T i).radius := by linarith [h1 i]
  obtain ⟨β, hβ, hpm⟩ := hpm.exists_norm_le
  have hpm0 {q : ℝ × Y} (hq : q ∈ Ω) : σ q.1 q.2 = 0 ↔ σ₀ q.1 q.2 = 0 := by
    constructor <;> intro h
    · simpa [h] using (hpm q hq).1
    · simpa [h] using (hpm q hq).2
  -- a bound on the boundary of these tubes
  obtain ⟨b₀, hb₀, h4⟩ := h2 r hr
  have hle {q : ℝ × Y} (hq : q ∈ Ω) (h : min (min b b') b₀ ≤ ‖σ₀ q.1 q.2‖) :
      min (min b b') b₀ / (β + 1) ≤ ‖σ q.1 q.2‖ := by
    rw [div_le_iff₀' (by positivity)]
    linarith [(hpm q hq).1, norm_nonneg (σ q.1 q.2)]
  obtain ⟨d₁, hd₁, hd₁', hC⟩ := hd.exists_coordinate (v := fun _ => v) hn hn1
    (hv.comp contMDiff_snd) (exists_norm_pathDerivs_const_le he hv) (fun _ => hv1) hσ.contMDiff
    (fun l => (hσ.exists_norm_le l).imp fun C h t y => (h t y).1) hσ.imQ_mul
  obtain ⟨δ, hδ, h5⟩ := hσ.exists_foot_mem hn hn1 (hv.comp contMDiff_snd) (fun _ => hv1) hd₁' hC
    (c := min (min b b') b₀ / (β + 1)) (by positivity)
  have hmono {S₁ S₂ : ℝ} (h : S₁ ≤ S₂) : simpleRegion T k m m' S₁ r (1 / 2) ⊆
      simpleRegion T k m m' S₂ r (1 / 2) := fun q hq i =>
    ⟨(hq i).1, fun h1 h2 => (hq i).2.1 h1 (by linarith), fun h1 h2 => (hq i).2.2 h1 (by linarith)⟩
  have key (t S' : ℝ) (h6 : S ≤ S') (h7 : S' + 1 ≤ S + 2 * l) : ∃ O : Set (ℝ × Y),
      (∀ q ∈ frontier O, |q.1 - t| ≤ 1 → min (min b b') b₀ / (β + 1) ≤ ‖σ q.1 q.2‖) ∧
      (∀ q ∈ O, |q.1 - t| ≤ 1 → q ∈ simpleRegion T k m m' (S' + 1) r (1 / 2)) ∧
      ∀ q ∈ simpleRegion T k m m' S' r (1 / 2), q.1 = t → q ∈ O := by
    let ρ : ι → ℝ := fun i => if 1 < m i ∧ t < -S' ∨ 1 < m' i ∧ S' < t then (T i).radius / 2 else
      if 1 < k i then r else -1
    have hρ (i : ι) : ρ i < (T i).radius := by
      simp only [ρ]
      split_ifs <;> linarith [hT i, hrT i]
    have h8 (q : ℝ × Y) (hq : ∀ i, q.2 ∉ (T i).image (ρ i)) (hqt : |q.1 - t| ≤ 1) :
        q ∈ simpleRegion T k m m' (S' + 1) r (1 / 2) := by
      intro i
      have h9 := abs_le.1 hqt
      refine ⟨fun hi ⟨p, hp, h⟩ => hq i ⟨p, (show ‖p.2‖ < r from hp).trans_le ?_, h⟩,
        fun hi ht h => hq i ?_, fun hi ht h => hq i ?_⟩
      · simp only [ρ, if_pos hi]
        split_ifs <;> linarith [hrT i]
      · simp only [ρ]
        rwa [if_pos (Or.inl ⟨hi, by linarith⟩), ← one_div_mul_eq_div]
      · simp only [ρ]
        rwa [if_pos (Or.inr ⟨hi, by linarith⟩), ← one_div_mul_eq_div]
    refine ⟨{q | ∀ i, q.2 ∉ (T i).image (ρ i)}, fun q hq hqt => ?_, h8, fun q hq hqt i => ?_⟩
    · obtain ⟨h9, i, p, hqp, hpρ⟩ := exists_eq_of_mem_frontier (he := he) hρ hq
      refine hle (hmono h7 (h8 q h9 hqt)) ?_
      have hqt' := abs_le.1 hqt
      simp only [ρ] at hpρ
      split_ifs at hpρ with h10 h11
      · refine (min_le_left _ _).trans (hoff (fun j => ?_)
          (h10.imp (fun h => by linarith [h.2]) fun h => by linarith [h.2]))
        rw [hqp]
        exact apply_notMem_image hTd (by linarith [hT i]) (by linarith [hT j])
          (by rintro rfl; exact hpρ.ge)
      · have h12 : |q.1| ≤ S + 2 * l := by
          push Not at h10
          have h13 := h10.1 (h11.trans_le (hk i).1)
          have h14 := h10.2 (h11.trans_le (hk i).2)
          exact abs_le.2 ⟨by linarith, by linarith⟩
        rw [hqp]
        exact (min_le_right _ _).trans (h4 i (by omega) q.1 h12 p hpρ.ge (by linarith))
      · linarith [norm_nonneg p.2]
    · simp only [ρ]
      split_ifs with h10 h11
      · rw [← one_div_mul_eq_div]
        exact h10.elim (fun h => (hq i).2.1 h.1 (hqt ▸ h.2)) fun h => (hq i).2.2 h.1 (hqt ▸ h.2)
      · exact (hq i).1 h11
      · rintro ⟨p, hp, -⟩
        exact (norm_nonneg p.2).not_gt (lt_trans hp (by norm_num))
  refine ⟨min d₁ δ, (min_le_left _ _).trans hd₁, ?_⟩
  exact
    { pos := hr
      lt_radius := hrT
      isNormalSection := hσ
      isRetraction := hd₁'.mono (lt_min hd₁'.pos hδ) (min_le_left _ _)
      exists_norm_le := hC.imp fun C hC t y hp => hC t y (hp.trans_le (min_le_left _ _))
      eq_zero_iff_left := fun i s p hi hs hp h => by
        rw [hpm0 h]
        have h6 := (hN (-s) (by linarith)).1.2 i hi p hp
        rw [neg_one_mul, neg_neg, neg_one_mul] at h6
        exact h6
      eq_zero_iff_right := fun i s p hi hs hp h => by
        rw [hpm0 h]
        simpa only [one_mul] using (hN s (by linarith)).2.2 i hi p hp
      exists_large := by
        refine ⟨min (min b b') b₀ / (β + 1), by positivity, fun i s p h => ?_⟩
        rcases h with ⟨hi, hs, h6, h7⟩ | ⟨h, h6, h7⟩
        · have h8 := hrT i
          refine hle (q := (s, T i p)) (fun j => ⟨fun _ => ?_, fun _ h => ?_, fun _ h => ?_⟩)
            ((min_le_right _ _).trans (h4 i (by omega) s hs p h6 (by linarith)))
          · exact apply_notMem_image hTd (by linarith) (by linarith [hrT j]) fun _ => h6
          · exact absurd (abs_le.1 hs).1 h.not_ge
          · exact absurd (abs_le.1 hs).2 h.not_ge
        · have h8 := hT i
          have h9 {j : ι} {ρ : ℝ} (hρ : ρ ≤ (T j).radius / 2) : T i p ∉ (T j).image ρ :=
            apply_notMem_image hTd (by linarith) (by linarith [hT j]) (by rintro rfl; linarith)
          refine hle (q := (s, T i p)) (fun j => ⟨fun _ => h9 (by linarith [hrT j]),
            fun _ _ => h9 (by linarith), fun _ _ => h9 (by linarith)⟩) ((min_le_left _ _).trans
              (hoff (fun j => h9 le_rfl) (h.imp (fun h => ?_) fun h => ?_)))
          · show s ≤ -N
            linarith [h.2]
          · show N ≤ s
            linarith [h.2]
      exists_eq_zero := fun i hi => by
        have hk0 : 0 < k i := by omega
        obtain ⟨J, hJ, h6, -⟩ := (hc.exists_card_eq (.inr rfl) hk0).2 (hs i (hi.trans_le (hk i).1))
        obtain ⟨J', hJ', h6', -⟩ :=
          (hc'.exists_card_eq (.inl rfl) hk0).2 (hs' i (hi.trans_le (hk i).2))
        obtain ⟨j, hj⟩ := Finset.card_pos.1 (hJ ▸ hk0)
        obtain ⟨j', hj'⟩ := Finset.card_pos.1 (hJ' ▸ hk0)
        exact ⟨⟨j, fun b hb => h6 j hj b (hS0.trans_lt hb)⟩,
          j', fun b hb => h6' j' hj' b (hS0.trans_lt hb)⟩
      mem_simpleRegion := fun p s hp hs => by
        have hpδ := hp.trans_le (min_le_right _ _)
        constructor
        · intro h
          obtain ⟨O, hO1, hO2, hO3⟩ := key p.1 (S + s) (by linarith [hs.1]) (by linarith [hs.2])
          have h6 := (h5 p.1 O hO1 (fun q hq hq' => hmono (by linarith [hs.2]) (hO2 q hq hq')) p
            hpδ).1 rfl (hO3 p h rfl)
          exact hO2 _ h6.2 h6.1
        · intro h
          obtain ⟨O, hO1, hO2, hO3⟩ := key (foot p).1 (S + s) (by linarith [hs.1])
            (by linarith [hs.2])
          have h6 := (h5 (foot p).1 O hO1 (fun q hq hq' => hmono (by linarith [hs.2])
            (hO2 q hq hq')) p hpδ).2 rfl (hO3 _ h rfl)
          exact hO2 _ h6.2 h6.1 }

end SeibergWitten.VortexEnd
