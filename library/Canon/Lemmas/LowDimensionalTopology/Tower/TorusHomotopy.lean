/-
Bounded homotopies of maps of tori.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.TorusLift
import Canon.Lemmas.LowDimensionalTopology.MoveBound.TowerArith

/-!
# Bounded homotopies of maps of tori with equal periods

In flat coordinates two maps with equal periods differ by a bounded periodic map of the plane.
Adding this difference, clamped to a growing square, is a homotopy with boundedly many pieces.  In
particular a map that is bijective on periods is boundedly homotopic to the bijection given by the
linear map of its periods.

## Main results

* `LowDimensionalTopology.Tower.exists_clampHomotopy`
* `LowDimensionalTopology.Tower.exists_torus_homotopy`
* `LowDimensionalTopology.Tower.exists_torus_homotopy_of_periods`: both ends given.
-/

open Set Diagram Complex

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The coordinatewise clamp to a square with centre zero. -/
def clampSquare (m : ℝ) (u : ℂ) : ℂ :=
  (max (-m) (min m u.re) : ℝ) + (max (-m) (min m u.im) : ℝ) * I

/-- The clamp to the point is zero. -/
theorem clampSquare_zero (u : ℂ) : clampSquare 0 u = 0 := by
  simp [clampSquare]

/-- The clamp fixes the square. -/
theorem clampSquare_of_abs_le {m : ℝ} {u : ℂ} (h₁ : |u.re| ≤ m) (h₂ : |u.im| ≤ m) :
    clampSquare m u = u := by
  rw [abs_le] at h₁ h₂
  simp [clampSquare, min_eq_right h₁.2, min_eq_right h₂.2, max_eq_right h₁.1, max_eq_right h₂.1]

/-- The clamp lands in the square. -/
theorem abs_clampSquare_le {m : ℝ} (hm : 0 ≤ m) (u : ℂ) :
    |(clampSquare m u).re| ≤ m ∧ |(clampSquare m u).im| ≤ m := by
  constructor <;>
    simp [clampSquare, abs_le, neg_le_self hm]

/-- Clamping the difference of maps with `K` and `K'` pieces gives at most `9 * K * K'` pieces. -/
theorem hasPiecesOn_clamp {K K' : ℕ} {f f' : ℂ → ℂ} {X : Set ℂ} (hf : HasPiecesOn K f X)
    (hf' : HasPiecesOn K' f' X) (M : ℝ) (J : Set ℝ) :
    HasPiecesOn (K * K' * 9)
      (fun q : ℂ × ℝ => f q.1 + clampSquare (M * q.2) (f' q.1 - f q.1)) (X ×ˢ J) := by
  obtain ⟨F, hF⟩ := hf
  obtain ⟨F', hF'⟩ := hf'
  let time : ℂ × ℝ →ᵃ[ℝ] ℝ := (M • LinearMap.snd ℝ ℂ ℝ).toAffineMap
  let diff : Fin K → Fin K' → ℂ × ℝ →ᵃ[ℝ] ℂ := fun i k =>
    (F' k - F i).comp (LinearMap.fst ℝ ℂ ℝ).toAffineMap
  let choice : Fin 3 → (ℂ × ℝ →ᵃ[ℝ] ℝ) → ℂ × ℝ →ᵃ[ℝ] ℝ := fun j r => ![-time, time, r] j
  let piece : Fin K → Fin K' → Fin 3 × Fin 3 → ℂ × ℝ →ᵃ[ℝ] ℂ := fun i k j =>
    (F i).comp (LinearMap.fst ℝ ℂ ℝ).toAffineMap +
      ((LinearMap.toSpanSingleton ℝ ℂ 1).toAffineMap.comp
          (choice j.1 (reCLM.toLinearMap.toAffineMap.comp (diff i k))) +
        (LinearMap.toSpanSingleton ℝ ℂ I).toAffineMap.comp
          (choice j.2 (imCLM.toLinearMap.toAffineMap.comp (diff i k))))
  have hch : ∀ (m r : ℝ), ∃ j : Fin 3, max (-m) (min m r) = ![-m, m, r] j := fun m r => by
    rcases max_choice (-m) (min m r) with h | h
    · exact ⟨0, h⟩
    rcases min_choice m r with h' | h'
    · exact ⟨1, h.trans h'⟩
    · exact ⟨2, h.trans h'⟩
  let e : Fin (K * K' * 9) ≃ (Fin K × Fin K') × Fin 3 × Fin 3 :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  refine ⟨fun p => piece (e p).1.1 (e p).1.2 (e p).2, fun q hq => ?_⟩
  obtain ⟨i, hi⟩ := hF q.1 hq.1
  obtain ⟨k, hk⟩ := hF' q.1 hq.1
  obtain ⟨j₁, h₁⟩ := hch (M * q.2) (f' q.1 - f q.1).re
  obtain ⟨j₂, h₂⟩ := hch (M * q.2) (f' q.1 - f q.1).im
  refine ⟨e.symm ((i, k), j₁, j₂), ?_⟩
  have hval : ∀ (j : Fin 3) (r : ℂ × ℝ →ᵃ[ℝ] ℝ),
      choice j r q = ![-(M * q.2), M * q.2, r q] j := fun j r => by
    fin_cases j <;> simp [choice, time]
  simp only [Complex.sub_re, Complex.sub_im] at h₁ h₂
  simp [piece, hval, clampSquare, diff, ← hi, ← hk, h₁, h₂]

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {N : ℕ} {T : Set E} {L : Set W} {c : ℂ → E} {d : E → ℂ} {c' : ℂ → W}
  {d' : W → ℂ}

/-- **The clamped homotopy.**  Two maps of the plane with the same periods and bounded on the square
give homotopic maps of tori, by a homotopy with boundedly many pieces. -/
theorem exists_clampHomotopy (hT : IsTorusChart N T c d) (hL : IsTorusChart N L c' d')
    {f f' : C(ℂ, ℂ)} {P P' R : ℕ} (hP : HasPiecesOn P f (Icc 0 1 ×ℂ Icc 0 1))
    (hP' : HasPiecesOn P' f' (Icc 0 1 ×ℂ Icc 0 1))
    (hR : ∀ z ∈ Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1,
      |(f z).re| ≤ R ∧ |(f z).im| ≤ R ∧ |(f' z).re| ≤ R ∧ |(f' z).im| ≤ R)
    (hf : ∀ z (a b : ℤ), ∃ m n : ℤ, f (z + (a + b * I)) = f z + (m + n * I))
    (hff : ∀ z (a b : ℤ), f' (z + (a + b * I)) - f (z + (a + b * I)) = f' z - f z) :
    ∃ G : E × ℝ → W, ContinuousOn G (T ×ˢ Icc 0 1) ∧ MapsTo G (T ×ˢ Icc 0 1) L ∧
      HasPiecesOn ((2 * (3 * R + 1) + 1) ^ 2 * (N * 1) * (P * P' * 9 * N)) G (T ×ˢ Icc 0 1) ∧
      ∀ z, G (c z, 0) = c' (f z) ∧ G (c z, 1) = c' (f' z) := by
  let M : ℝ := 2 * R
  have hM : 0 ≤ M := by positivity
  have huM : ∀ z, |(f' z - f z).re| ≤ M ∧ |(f' z - f z).im| ≤ M := fun z => by
    have hz := sub_floor_mem_square z
    rw [← sub_add_cancel z ((⌊z.re⌋ : ℂ) + ⌊z.im⌋ * I), hff]
    generalize z - ((⌊z.re⌋ : ℂ) + ⌊z.im⌋ * I) = w at hz
    obtain ⟨h1, h2, h3, h4⟩ := hR w hz
    simp only [Complex.sub_re, Complex.sub_im, M]
    constructor <;> refine (abs_sub _ _).trans ?_ <;> linarith
  let g : ℂ × ℝ → ℂ := fun q => f q.1 + clampSquare (M * q.2) (f' q.1 - f q.1)
  have hginv : ∀ z w t, c z = c w → c' (g (z, t)) = c' (g (w, t)) := fun z w t hzw => by
    obtain ⟨a, b, hab⟩ := (hT.eq_iff z w).1 hzw
    obtain ⟨m, n, hmn⟩ := hf w a b
    have hg : g (z, t) = g (w, t) + (m + n * I) := by
      rw [show z = w + (a + b * I) by rw [← hab]; ring]
      simp only [g]
      rw [hff, hmn]
      ring
    rw [hg, hL.apply_add]
  let G : E × ℝ → W := fun p => c' (g (d p.1, p.2))
  have hGc : ∀ z t, G (c z, t) = c' (g (z, t)) :=
    fun z t => hginv _ _ t (hT.section_spec _ (hT.apply_mem z)).1
  refine ⟨G, ?_, fun p _ => hL.apply_mem _, ?_, fun z => ⟨?_, ?_⟩⟩
  · have hgc : Continuous g := by unfold g clampSquare; fun_prop
    rw [show T ×ˢ Icc (0 : ℝ) 1 =
      Prod.map c id '' ((Icc 0 1 ×ℂ Icc 0 1) ×ˢ Icc 0 1) by rw [prodMap_image_prod,
        hT.image_square, image_id]]
    refine continuousOn_image_of_comp ((isCompact_Icc.reProdIm isCompact_Icc).prod isCompact_Icc)
      (hT.continuous.prodMap continuous_id).continuousOn ?_
    rw [show G ∘ Prod.map c id = c' ∘ g from funext fun q => hGc q.1 q.2]
    exact (hL.continuous.comp hgc).continuousOn
  · obtain ⟨D, hD⟩ := hT.piecesSection
    have hdN : HasPiecesOn N (Prod.map d id) (T ×ˢ Icc (0 : ℝ) 1) :=
      ⟨fun i => (D i).prodMap (AffineMap.id ℝ ℝ), fun p hp => by
        obtain ⟨i, hi⟩ := hD p.1 hp.1
        exact ⟨i, by simp [Prod.map, hi]⟩⟩
    have hmaps : MapsTo (g ∘ Prod.map d id) (T ×ˢ Icc (0 : ℝ) 1)
        {z | |z.re| ≤ ((3 * R : ℕ) : ℝ) ∧ |z.im| ≤ ((3 * R : ℕ) : ℝ)} := fun p hp => by
      obtain ⟨h1, h2, -⟩ := hR _ (hT.section_spec _ hp.1).2
      obtain ⟨h3, h4⟩ := abs_clampSquare_le (mul_nonneg hM hp.2.1) (f' (d p.1) - f (d p.1))
      have h5 : M * p.2 ≤ M := mul_le_of_le_one_right hM hp.2.2
      simp only [Function.comp_apply, g, Prod.map, id, mem_ofPred_eq, Complex.add_re,
        Complex.add_im]
      simp only [M] at h3 h4 h5
      push_cast
      constructor <;> refine (abs_add_le _ _).trans ?_ <;> linarith
    exact (hL.hasPiecesOn_box _).comp ((hasPiecesOn_clamp hP hP' M (Icc 0 1)).comp hdN
      fun p hp => ⟨(hT.section_spec _ hp.1).2, hp.2⟩) hmaps
  · simp [hGc, g, clampSquare_zero]
  · simp [hGc, g, clampSquare_of_abs_le (huM z).1 (huM z).2]

/-- The bound on the pieces of the homotopies. -/
theorem pieces_arith {N a b : ℕ} :
    let R := 4 * 3 ^ (b * (N * N) ^ 2 + b * N ^ 2) + 1
    let P := (2 * (R + 1) + 1) ^ 2 * (1 * (N * (N * N))) + 1
    (2 * (3 * R + 1) + 1) ^ 2 * (N * 1) * (P * P * 9 * N) ≤
      iteratedExp 4 (N + a + b + 10) := by
  intro R P
  have hx : 10 ≤ N + a + b + 10 := by omega
  have hN : N ≤ N + a + b + 10 := by omega
  have hb : b ≤ N + a + b + 10 := by omega
  revert hx hN hb
  generalize N + a + b + 10 = x
  intro hx hN hb
  obtain ⟨K, hK_def⟩ : ∃ K, K = 3 ^ (b * (N * N) ^ 2 + b * N ^ 2) := ⟨_, rfl⟩
  have hpow : x ≤ 2 ^ x := Nat.lt_two_pow_self.le
  have hK : K ≤ 2 ^ (4 * x ^ 5) := by
    calc K ≤ 4 ^ (b * (N * N) ^ 2 + b * N ^ 2) :=
          hK_def ▸ Nat.pow_le_pow_left (by norm_num) _
      _ ≤ 4 ^ (x * (x * x) ^ 2 + x ^ 3 * x ^ 2) := by
        refine Nat.pow_le_pow_right (by norm_num) (add_le_add (by gcongr) ?_)
        exact Nat.mul_le_mul (hb.trans (Nat.le_self_pow (by omega) x)) (by gcongr)
      _ = 2 ^ (4 * x ^ 5) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]; ring_nf
  have hK1 : 1 ≤ K := hK_def ▸ Nat.one_le_pow _ _ (by norm_num)
  have hR : R = 4 * K + 1 := by simp [R, hK_def]
  have hP : P ≤ (64 * K) ^ 2 * (x * (x * x)) * 2 := by
    have h1 : (2 * (R + 1) + 1) ^ 2 * (1 * (N * (N * N))) ≤ (64 * K) ^ 2 * (x * (x * x)) := by
      rw [one_mul]
      gcongr
      omega
    have h2 : 1 ≤ (64 * K) ^ 2 * (x * (x * x)) :=
      Nat.one_le_iff_ne_zero.2 (by have : K ≠ 0 := by omega
                                   have : x ≠ 0 := by omega
                                   positivity)
    simp only [P]
    omega
  have h7 : 7 * x ≤ 2 ^ x := by
    obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hx
    have := (Nat.lt_two_pow_self : y < 2 ^ y)
    rw [pow_add]
    norm_num
    omega
  have hexp : 42 + 8 * x + 24 * x ^ 5 ≤ x ^ 7 := by
    have hxx : 100 ≤ x ^ 2 := (Nat.pow_le_pow_left hx 2).trans' (by norm_num)
    have h5 : x ≤ x ^ 5 := Nat.le_self_pow (by omega) x
    calc 42 + 8 * x + 24 * x ^ 5 ≤ 100 * x ^ 5 := by omega
      _ ≤ x ^ 2 * x ^ 5 := Nat.mul_le_mul_right _ hxx
      _ = x ^ 7 := by ring
  calc (2 * (3 * R + 1) + 1) ^ 2 * (N * 1) * (P * P * 9 * N)
      ≤ (64 * K) ^ 2 * (x * 1) *
          ((64 * K) ^ 2 * (x * (x * x)) * 2 * ((64 * K) ^ 2 * (x * (x * x)) * 2) * 16 * x) := by
        gcongr <;> omega
    _ = 2 ^ 42 * (x ^ 8 * K ^ 6) := by ring
    _ ≤ 2 ^ 42 * ((2 ^ x) ^ 8 * (2 ^ (4 * x ^ 5)) ^ 6) := by gcongr
    _ = 2 ^ (42 + 8 * x + 24 * x ^ 5) := by
        rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
        ring_nf
    _ ≤ 2 ^ 2 ^ 2 ^ x := Nat.pow_le_pow_right (by norm_num) (hexp.trans
        (((Nat.pow_le_pow_left hpow 7).trans_eq (pow_mul 2 x 7).symm).trans
          (Nat.pow_le_pow_right (by norm_num) (by omega))))
    _ = iteratedExp 3 x := by simp [iteratedExp_succ]
    _ ≤ iteratedExp 4 x := iteratedExp_le_iteratedExp (by norm_num) le_rfl

/-- A map of tori that is bijective on periods is boundedly homotopic to a bounded bijection. -/
theorem exists_torus_homotopy [FiniteDimensional ℝ W]
    (hT : IsTorusChart N T c d) (hL : IsTorusChart N L c' d') {φ : E → W}
    (hφ : ContinuousOn φ T) (hφm : MapsTo φ T L) (hφN : HasPiecesOn N φ T)
    (hper : ∀ f : C(ℂ, ℂ), (∀ z, c' (f z) = φ (c z)) →
      ∀ a b : ℤ, ∃! p : ℤ × ℤ, f (p.1 + p.2 * I) = f 0 + a + b * I) :
    let B := iteratedExp 4 (N + Module.finrank ℝ E + Module.finrank ℝ W + 10)
    ∃ (h : E → W) (G : E × ℝ → W),
      ContinuousOn G (T ×ˢ Icc 0 1) ∧ MapsTo G (T ×ˢ Icc 0 1) L ∧
      HasPiecesOn B G (T ×ˢ Icc 0 1) ∧ (∀ x ∈ T, G (x, 0) = φ x ∧ G (x, 1) = h x) ∧
      ContinuousOn h T ∧ BijOn h T L ∧ HasPiecesOn B h T := by
  intro B
  obtain ⟨f, A, hf, hAf, hAint, hR, hP⟩ := hL.exists_boundedLift hT hφ hφm hφN
  obtain ⟨G, hGcont, hGm, hGN, hGc⟩ := exists_clampHomotopy hT hL
    (f' := ⟨A, A.continuous⟩) (hP.mono (Nat.le_add_right _ 1))
    ((hasPiecesOn_affine A.toLinearMap.toAffineMap _).mono (Nat.le_add_left 1 _))
    hR (fun z a b => by obtain ⟨m, n, h⟩ := hAint a b; exact ⟨m, n, by rw [hAf, h]⟩)
    (fun z a b => by
      show A (z + (a + b * I)) - f (z + (a + b * I)) = A z - f z
      rw [map_add, hAf]
      ring)
  replace hGN : HasPiecesOn B G (T ×ˢ Icc 0 1) := hGN.mono pieces_arith
  have hG1 : ∀ z, G (c z, 1) = c' (A z) := fun z => (hGc z).2
  have hG0 : ∀ x ∈ T, G (x, 0) = φ x := fun x hx => by
    rw [← (hT.section_spec x hx).1, (hGc _).1, hf]
  have hbij : Function.Bijective A := by
    have hone : ∀ a b : ℤ, ∃ p : ℤ × ℤ, A (p.1 + p.2 * I) = a + b * I := fun a b => by
      obtain ⟨p, hp, -⟩ := hper f hf a b
      refine ⟨p, ?_⟩
      have := hAf 0 p.1 p.2
      rw [zero_add, hp] at this
      linear_combination -this
    have hsurj : Function.Surjective A.toLinearMap := fun w => by
      obtain ⟨p, hp⟩ := hone 1 0
      obtain ⟨q, hq⟩ := hone 0 1
      refine ⟨w.re • ((p.1 : ℂ) + p.2 * I) + w.im • ((q.1 : ℂ) + q.2 * I), ?_⟩
      rw [ContinuousLinearMap.coe_coe, map_add A, map_smul, map_smul, hp, hq]
      simp [Complex.real_smul, Complex.re_add_im]
    exact ⟨LinearMap.injective_iff_surjective.2 hsurj, hsurj⟩
  refine ⟨fun x => G (x, 1), G, hGcont, hGm, hGN, fun x hx => ⟨hG0 x hx, rfl⟩, ?_,
    ⟨fun x hx => hGm ⟨hx, right_mem_Icc.2 zero_le_one⟩, ?_, ?_⟩, ?_⟩
  · exact hGcont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun x hx => ⟨hx, right_mem_Icc.2 zero_le_one⟩
  · intro x hx y hy hxy
    rw [← hT.range_eq] at hx hy
    obtain ⟨z, rfl⟩ := hx
    obtain ⟨w, rfl⟩ := hy
    simp only [hG1] at hxy
    obtain ⟨a, b, hab⟩ := (hL.eq_iff _ _).1 hxy
    obtain ⟨p, hp, -⟩ := hper f hf a b
    have := hAf 0 p.1 p.2
    rw [zero_add, hp] at this
    refine (hT.eq_iff z w).2 ⟨p.1, p.2, hbij.1 ?_⟩
    rw [map_sub, hab]
    linear_combination this
  · intro x hx
    rw [← hL.range_eq] at hx
    obtain ⟨w, rfl⟩ := hx
    obtain ⟨z, rfl⟩ := hbij.2 w
    exact ⟨c z, hT.apply_mem z, hG1 z⟩
  · have := hGN.comp (hasPiecesOn_affine ((AffineMap.id ℝ E).prod (AffineMap.const ℝ E (1 : ℝ))) T)
      fun x hx => ⟨hx, right_mem_Icc.2 zero_le_one⟩
    rwa [mul_one] at this

/-- Two maps of tori with equal periods are boundedly homotopic. -/
theorem exists_torus_homotopy_of_periods [FiniteDimensional ℝ W]
    (hT : IsTorusChart N T c d) (hL : IsTorusChart N L c' d') {φ ψ : E → W}
    (hφ : ContinuousOn φ T) (hφm : MapsTo φ T L) (hφN : HasPiecesOn N φ T)
    (hψ : ContinuousOn ψ T) (hψm : MapsTo ψ T L) (hψN : HasPiecesOn N ψ T)
    (hper : ∀ f f' : C(ℂ, ℂ), (∀ z, c' (f z) = φ (c z)) → (∀ z, c' (f' z) = ψ (c z)) →
      ∀ a b : ℤ, f (a + b * I) - f 0 = f' (a + b * I) - f' 0) :
    let B := iteratedExp 4 (N + Module.finrank ℝ E + Module.finrank ℝ W + 10)
    ∃ G : E × ℝ → W, ContinuousOn G (T ×ˢ Icc 0 1) ∧ MapsTo G (T ×ˢ Icc 0 1) L ∧
      HasPiecesOn B G (T ×ˢ Icc 0 1) ∧ ∀ x ∈ T, G (x, 0) = φ x ∧ G (x, 1) = ψ x := by
  intro B
  obtain ⟨f, A, hf, hAf, hAint, hR, hP⟩ := hL.exists_boundedLift hT hφ hφm hφN
  obtain ⟨f', A', hf', hAf', -, hR', hP'⟩ := hL.exists_boundedLift hT hψ hψm hψN
  have heq : ∀ a b : ℤ, A (a + b * I) = A' (a + b * I) := fun a b => by
    have h1 := hAf 0 a b
    have h2 := hAf' 0 a b
    rw [zero_add] at h1 h2
    linear_combination (hper f f' hf hf' a b) - h1 + h2
  obtain ⟨G, hGcont, hGm, hGN, hGc⟩ := exists_clampHomotopy hT hL
    (hP.mono (Nat.le_add_right _ 1)) (hP'.mono (Nat.le_add_right _ 1))
    (fun z hz => ⟨(hR z hz).1, (hR z hz).2.1, (hR' z hz).1, (hR' z hz).2.1⟩)
    (fun z a b => by obtain ⟨m, n, h⟩ := hAint a b; exact ⟨m, n, by rw [hAf, h]⟩)
    (fun z a b => by rw [hAf, hAf', heq]; ring)
  refine ⟨G, hGcont, hGm, hGN.mono pieces_arith, fun x hx => ?_⟩
  rw [← (hT.section_spec x hx).1]
  exact ⟨(hGc _).1.trans (hf _), (hGc _).2.trans (hf' _)⟩

end LowDimensionalTopology.Tower
