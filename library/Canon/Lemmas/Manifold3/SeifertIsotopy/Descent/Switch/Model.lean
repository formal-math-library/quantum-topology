/-
Blocks with a top end at the bottom, and their bottom circle in the chart of the old level.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Switch.Flip
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Switch.SwapReal
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Switch.Upright

/-!
# The switched blocks

If turns make the gluing of the bottom end and that of a top end `i` units, the blocks with the
ends `0` and `i` exchanged have a middle level isotopic to that of the given ones, sides
included, and their bottom circle goes onto a line of the chart of the given level that is
homotopic off the spots to a band line of the part `i`.

## Main results

* `Manifold3.SeifertBlocks.exists_switched`
-/

open Set Function Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace Manifold3.SeifertBlocks

open SeifertIsotopy SeifertIsotopy.Blowup

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M}
  {α β a b : Fin 3 → ℤ} (B : SeifertBlocks o α β a b) {ε : ℝ}

omit [T2Space M] in
/-- The complement of the end exchanged with `0`. -/
theorem image_swap_pair (i : Fin 3) :
    Equiv.swap (0 : Fin 3) i '' {1, 2} = ({i}ᶜ : Set (Fin 3)) := by
  have e : ({1, 2} : Set (Fin 3)) = {0}ᶜ := by
    ext l
    fin_cases l <;> simp
  rw [e, Equiv.image_compl, image_singleton, Equiv.swap_apply_left]

/-- **The switched blocks.** If `α i + d β i` and `α 0 - (d + e) β 0` are `± 1`, the blocks with
the ends `0` and `i` exchanged have a middle level isotopic to that of `B` with its sides, round
tori isotopic to those of `B`, and a bottom circle on a line of the chart of `B` that is
homotopic off the spots to a band line of the part `i` with the winding `d`. -/
theorem exists_switched (hε : 0 < ε) (hε' : ε ≤ 1 / 8) (hg : IsSaddleProfile (Sweep.profile ε))
    {i : Fin 3} (hi : i ≠ 0) {d e : ℤ} (hd : α i + β i * d = 1 ∨ α i + β i * d = -1)
    (h0 : α 0 - (d + e) * β 0 = 1 ∨ α 0 - (d + e) * β 0 = -1) :
    ∃ (α' a' : Fin 3 → ℤ) (B' : SeifertBlocks o α' (β ∘ Equiv.swap 0 i) a' (b ∘ Equiv.swap 0 i))
      (ε' : ℝ) (hg' : IsSaddleProfile (Sweep.profile ε')), B'.IsSweep ε' ∧ ε' ≤ 1 / 8 ∧
      ∃ P : M ≃ₜ M, Homeomorph.IsotopicThrough ⊤ P 1 ∧
        P '' (B'.height ε' ⁻¹' Iic midValue) = B.height ε ⁻¹' Iic midValue ∧
        P '' (B'.height ε' ⁻¹' Ici midValue) = B.height ε ⁻¹' Ici midValue ∧
        (∀ (j : Fin 3) (r : ℝ), 0 < r → ∃ g : M ≃ₜ M, Homeomorph.IsotopicThrough ⊤ g 1 ∧
          ∃ r' > 0, g '' (B'.openTorus j '' {c | ‖c.1‖ = r}) ⊆
            B.openTorus (Equiv.swap 0 i j) '' {c | ‖c.1‖ = r'}) ∧
        ∃ g₀ g₁ : ℝ → ℂ, Continuous g₀ ∧
          (∀ t, g₀ (t + 1) = g₀ t + (β 0 + α 0 * Complex.I)) ∧ (∀ t, g₀ t ∉ spots) ∧
          (∀ s t, ∀ m n : ℤ, g₀ t = g₀ s + (m + n * Complex.I) → ∃ j : ℤ, t = s + j) ∧
          IsPeriodicHomotopy spots (β 0 + α 0 * Complex.I) g₀ g₁ ∧
          IsBandLine i d (β 0 + α 0 * Complex.I) g₁ ∧
          P '' (B'.bottomDisc hg' ∩ B'.height ε' ⁻¹' {midValue}) =
            range (B.levelChart hg ∘ g₀) := by
  set m : Fin 3 → ℤ := fun k => if k = i then d else e with hm
  have hmi : m i = d := if_pos rfl
  have hsum : m 1 + m 2 = d + e := by
    obtain rfl | rfl : i = 1 ∨ i = 2 := by fin_cases i <;> simp at hi ⊢
    · simp [m]
    · simp [m]
      ring
  have hti : ![m 1 + m 2, -m 1, -m 2] i = -d := by
    obtain rfl | rfl : i = 1 ∨ i = 2 := by fin_cases i <;> simp at hi ⊢
    · simp [m]
    · simp [m]
  obtain ⟨B₁, hpants₁, htorus₁, hheight₁⟩ := B.exists_resected m
  have h₁0 : α 0 - ![m 1 + m 2, -m 1, -m 2] 0 * β 0 = α 0 - (d + e) * β 0 := by simp [hsum]
  have h₁i : α i - ![m 1 + m 2, -m 1, -m 2] i * β i = α i + β i * d := by
    rw [hti]
    ring
  obtain ⟨B', sw, u₀, s, -, hswc, hswb, hswconj, hswr, hpants, htorus⟩ := B₁.exists_permuted i 0
  obtain ⟨ε₀, hε₀, hsweep⟩ := B'.exists_isSweep
  obtain ⟨ε₂, hε₂, hε₂', hprof⟩ := Sweep.exists_isSaddleProfile
  set ε' := min ε₀ ε₂
  have hpos : 0 < ε' := lt_min hε₀ hε₂
  have hle : ε' ≤ 1 / 8 := (min_le_right _ _).trans hε₂'
  have hg' := hprof ε' hpos (min_le_right _ _)
  set u := min u₀ (-4)
  have hu : u ≤ -4 := min_le_right _ _
  obtain ⟨k₂, hk₂, -, hlo₂, hhi₂, htrack, -⟩ := B'.exists_stage_track hpos hle hg' hu
  obtain ⟨X, hXc, hXp, hslit, hoff, K, hK, hKlo, hKhi, hKline⟩ :=
    B₁.exists_upright hg hε hε' hi (by rw [h₁0]; exact h0)
      (by rw [h₁i]; exact hd) hu
  obtain ⟨T, hTc, hTturn, hTline, hTper⟩ := exists_turn_lift hε hε' hg m
  have hswap : ∀ (S : Set (Fin 3)) h, B'.stdSide u S h =
      B₁.stdSide u (Equiv.swap (0 : Fin 3) i '' S) h := fun S h =>
    (B₁.stdSide_eq_of_swap B' (Equiv.swap (0 : Fin 3) i).surjective hswb hswr hpants
      (fun j => by
        obtain ⟨d, c, hdc⟩ := htorus j
        exact ⟨d, fun t => by simpa [turnShift] using hdc t 0 (by simpa using (Real.exp_pos _).le)⟩)
      (by linarith) (min_le_left _ _) S h).trans (by rw [zpow_zero, one_mul])
  rw [hswap, image_singleton, Equiv.swap_apply_left] at hlo₂
  rw [hswap, image_swap_pair] at hhi₂
  set P : M ≃ₜ M := K⁻¹ * k₂ with hP
  have hPim : ∀ S T, k₂ '' S = K '' T → P '' S = T := fun S T h => by
    have h' := congrArg (K.symm '' ·) h
    simp only [image_image, Homeomorph.symm_apply_apply, image_id'] at h'
    exact h'
  have hPlo : P '' (B'.height ε' ⁻¹' Iic midValue) = B.height ε ⁻¹' Iic midValue :=
    hPim _ _ (by rw [hlo₂, ← hheight₁, hKlo])
  have hPhi : P '' (B'.height ε' ⁻¹' Ici midValue) = B.height ε ⁻¹' Ici midValue :=
    hPim _ _ (by rw [hhi₂, ← hheight₁, hKhi])
  -- the bottom circle goes onto the real circle of the standard level
  have hcircle : k₂ '' (B'.bottomDisc hg' ∩ B'.height ε' ⁻¹' {midValue}) =
      (B₁.stdSide u {i} 1 ∩ B₁.stdSide u ({i}ᶜ) (-1)) ∩
        {x | ∃ φ, ∃ z ∈ domain, OuterInterval i z ∧ B₁.pants (φ, z) = x} := by
    have hseg : ∀ ψ s, InPants s → B'.height ε' (B'.middlePoint ψ s) = midValue →
        ∃ φ, ∃ z ∈ domain, k₂ (B'.middlePoint ψ s) = B₁.pants (φ, z) ∧
          (B'.middlePoint ψ s ∈ B'.bottomDisc hg' ↔ OuterInterval i z) := by
      intro ψ s hs hlev
      obtain ⟨φ, z, hz, he, haxis, hint, -⟩ := htrack (2 * π * ψ) _ hs hlev
      refine ⟨φ, sw z, hswb.mapsTo hz, ?_, ?_⟩
      · rw [middlePoint, he, hpants φ z hz]
        simp
      rw [B'.mem_bottomDisc_iff hpos hle hg' hs]
      refine Iff.trans ?_ (swap_middle_interval_iff hi hswc hswb hswconj hswr hz)
      have him : (Sweep.saddlePoint s).im = 3 / 8 * s.im := by
        simp [Sweep.saddlePoint, Sweep.saddle]
      have hne : ∀ {w : ℂ}, w ∈ domain → w.im = 0 → w.re ≠ 0 ∧ w.re ≠ 3 / 4 := fun {w} hw hw0 =>
        ⟨fun h => hw.2 (Or.inl (Complex.ext (by simp [h]) (by simp [hw0]))),
          fun h => hw.2 (Or.inr (Complex.ext (by simp [h]) (by simp [hw0])))⟩
      constructor
      · rintro ⟨hsi, hsr, -⟩
        have hz0 : z.im = 0 := haxis.1 (by rw [him, hsi, mul_zero])
        obtain ⟨j1, j2⟩ := hint (by rw [him, hsi, mul_zero])
        rw [saddlePoint_re] at j1 j2
        obtain ⟨h1, h2⟩ := abs_lt.1 hsr
        obtain ⟨n1, n2⟩ := hne hz hz0
        exact ⟨hz0, lt_of_le_of_ne (not_lt.1 fun h => by linarith [j1.2 h]) (Ne.symm n1),
          lt_of_le_of_ne (not_lt.1 fun h => by linarith [j2.2 h]) n2⟩
      · rintro ⟨hz0, h1, h2⟩
        have hsi := haxis.2 hz0
        obtain ⟨j1, j2⟩ := hint hsi
        obtain ⟨n1, n2⟩ := hne hs hsi
        have g1 : ¬(Sweep.saddlePoint s).re < 0 := fun h => by linarith [j1.1 h]
        have g2 : ¬3 / 4 < (Sweep.saddlePoint s).re := fun h => by linarith [j2.1 h]
        have g1' := lt_of_le_of_ne (not_lt.1 g1) (Ne.symm n1)
        have g2' := lt_of_le_of_ne (not_lt.1 g2) n2
        rw [saddlePoint_re] at g1' g2'
        rw [him, mul_eq_zero] at hsi
        exact ⟨hsi.resolve_left (by norm_num), abs_lt.2 ⟨by linarith, by linarith⟩, hlev.le⟩
    ext y
    constructor
    · rintro ⟨x, ⟨hxD, hx⟩, rfl⟩
      have hx' : B'.height ε' x = midValue := hx
      refine ⟨⟨hlo₂ ▸ mem_image_of_mem k₂ hx'.le, hhi₂ ▸ mem_image_of_mem k₂ hx'.ge⟩, ?_⟩
      obtain ⟨ψ, s, hs, rfl⟩ := B'.exists_middlePoint_of_mem_level hpos hle hx
      obtain ⟨φ, z, hz, he, hiff⟩ := hseg ψ s (inPants_of_mem_surface hpos hle hs) hx'
      exact ⟨φ, z, hz, hiff.1 hxD, he.symm⟩
    · rintro ⟨hy, φ₀, z₀, hz₀, hI, rfl⟩
      rw [← hlo₂, ← hhi₂, ← image_inter k₂.injective] at hy
      obtain ⟨x, ⟨hx1, hx2⟩, hkx⟩ := hy
      have hx' : B'.height ε' x = midValue := le_antisymm hx1 hx2
      obtain ⟨ψ, s, hs, rfl⟩ := B'.exists_middlePoint_of_mem_level hpos hle hx'
      obtain ⟨φ, z, hz, he, hiff⟩ := hseg ψ s (inPants_of_mem_surface hpos hle hs) hx'
      obtain ⟨rfl, -⟩ := (B₁.pants_eq_iff _ _ _ _ hz hz₀).1 (he.symm.trans hkx)
      exact ⟨_, ⟨hiff.2 hI, hx'⟩, hkx⟩
  refine ⟨_, _, B', ε', hg', hsweep ε' hpos (min_le_left _ _), hle, P, hK.inv_one.mul_one hk₂,
    hPlo, hPhi, fun j r hr => ?_, ?_⟩
  · refine B.exists_round_of_torus_eq B' (Real.exp_pos u) (fun t w hw => ?_) hr
    obtain ⟨d, c, hdc⟩ := htorus j
    obtain ⟨d', c', hdc'⟩ := htorus₁ (Equiv.swap 0 i j)
    have hnorm : ∀ (w : ℂ) (c : ℝ), ‖w * Complex.exp ((c : ℂ) * Complex.I)‖ = ‖w‖ := fun w c => by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    have h1 : ‖(turnShift d c (t, w)).2‖ ≤ Real.exp (-2) := by
      rw [turnShift, hnorm]
      exact hw.trans (Real.exp_le_exp.2 (by linarith))
    exact ⟨_, _, by simp only [hnorm],
      (hdc t w (hw.trans (Real.exp_le_exp.2 (min_le_left _ _)))).trans (hdc' _ _ h1)⟩
  -- the line of the chart
  obtain ⟨σ, hσ, hσ₁⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ α 0 - (d + e) * β 0 = σ :=
    ⟨_, h0, rfl⟩
  have hv : ((β 0 : ℂ) + (α 0 : ℂ) * Complex.I) = ((σ * ((α 0 - ![m 1 + m 2, -m 1, -m 2] 0 * β 0) * β 0) : ℤ) : ℂ) +
      ((σ * (1 + (m 1 + m 2) * ((α 0 - ![m 1 + m 2, -m 1, -m 2] 0 * β 0) * β 0)) : ℤ) : ℂ) *
        Complex.I := by
    have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> rfl
    rw [h₁0, hσ₁, hsum, ← mul_assoc, hσσ, one_mul,
      show σ * (1 + (d + e) * (σ * β 0)) = α 0 by
        linear_combination ((d + e) * β 0) * hσσ - hσ₁]
  obtain ⟨hgc, hper, hspot, hinj, hlift, g₁, hhom, hband⟩ :=
    exists_bandLine_of_turn hg m hi hXc hXp hslit hoff hTc hTturn hTline hTper hσ hv
  rw [hmi] at hband
  refine ⟨switchLine X T σ, g₁, hgc, hper, hspot, hinj, hhom, hband, hPim _ _ ?_⟩
  rw [hcircle, ← hKline]
  congr 1
  have hpt : ∀ t : ℝ, B₁.middlePoint (σ * t) (hg.fullSheet (X (σ * t), σ * t)) =
      B.levelChart hg (switchLine X T σ t) := fun t => by
    obtain ⟨k, hk⟩ := hTturn _ (hslit (σ * t))
    have hd := inPants_of_mem_surface hε hε' (hg.fullSheet_mem (hslit (σ * t)))
    rw [levelChart, (hlift t).2, (hlift t).1, middlePoint, hpants₁ _ _ hd, hk,
      ← B.middlePoint_add_int _ hd k, middlePoint]
    congr 2
    ring
  ext x
  constructor
  · rintro ⟨ψ, rfl⟩
    refine ⟨σ * ψ, ?_⟩
    have e : (σ : ℝ) * (σ * ψ) = ψ := by rcases hσ with rfl | rfl <;> simp
    have h := hpt (σ * ψ)
    rw [e] at h
    exact h.symm
  · rintro ⟨t, rfl⟩
    exact ⟨_, hpt t⟩

end Manifold3.SeifertBlocks

end
