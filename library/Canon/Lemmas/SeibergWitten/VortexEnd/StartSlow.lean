/-
The approximate solutions near a current change slowly along planes.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.StartPlanes
import Canon.Lemmas.SeibergWitten.VortexEnd.TubePieces
import Canon.Lemmas.SeibergWitten.VortexSurface.ConstantEnds
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveEquation
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveRegion
import Canon.Lemmas.SeibergWitten.VortexSurface.FarRegion
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowCover

/-!
# Slow directions at the start

The approximate solutions near a current change slowly along planes: along the curve where it is
simple, and along the sheets and the cylinders in the tubes. Cut-off functions for these parts give
estimates for the slow and the fast parts of variations on the whole product.

## Main results

* `SeibergWitten.VortexEnd.exists_isSlowPiece_of_isStart`: the cut-off functions.
* `SeibergWitten.VortexEnd.exists_hasSlowEstimates_of_isStart`: **the slow estimates**.
* `SeibergWitten.VortexEnd.exists_hasSlowCover_of_isStart`: **a cover with slow directions**.
-/

open Manifold MonopoleFloer SeibergWitten.LargeField SeibergWitten.VortexLine
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

omit [MeasurableSpace Y] [BorelSpace Y] in
/-- Cut-off functions for the parts of a current: near the curve, away from it, and in the tubes. -/
private theorem exists_pieceCutoffs
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ) {ι : Type*} [Fintype ι]
    {T : ι → LinearTube e} {k m m' : ι → ℕ} (hk : ∀ i, 1 < k i → 1 < m i ∧ 1 < m' i)
    {S r d : ℝ} (hS : 0 < S) (hr : 0 < r) (hrT : ∀ i, 4 * r < (T i).radius) (hd : 0 < d)
    {σ : ℝ → Y → ℍ[ℝ]} (hσ : HasBoundedDerivs e σ) :
    ∃ (K : ℝ) (χ : Option (Option (ι × Fin 3)) → ℝ → Y → ℝ), (∀ t y, ∑ j, χ j t y ^ 2 = 1) ∧
      (∀ j, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => χ j p.1 p.2) ∧
        ∀ t y i, |VortexSurface.pathDeriv e (χ j) t y (unit i)| ≤ K) ∧
      (tsupport (fun p : ℝ × Y => χ none p.1 p.2) ⊆
        simpleRegion T k m m' (S + 3 / 2) r (1 / 2) ∩ {p | ‖σ p.1 p.2‖ < d}) ∧
      (tsupport (fun p : ℝ × Y => χ (some none) p.1 p.2) ⊆
        simpleRegion T k m m' (S + 3 / 2) r (1 / 2) ∩ {p | d / 3 ≤ ‖σ p.1 p.2‖}) ∧ ∀ i,
      tsupport (fun p : ℝ × Y => χ (some (some (i, 0))) p.1 p.2) ⊆
        {q | 1 < k i ∧ |q.1| < S + 2 ∧ q.2 ∈ (T i).image (9 / 5 * r)} ∧
      tsupport (fun p : ℝ × Y => χ (some (some (i, 1))) p.1 p.2) ⊆
        {q | 1 < m i ∧ q.1 < -(S + 1) ∧ q.2 ∈ (T i).image (3 / 5 * (T i).radius)} ∧
      tsupport (fun p : ℝ × Y => χ (some (some (i, 2))) p.1 p.2) ⊆
        {q | 1 < m' i ∧ S + 1 < q.1 ∧ q.2 ∈ (T i).image (3 / 5 * (T i).radius)} := by
  obtain ⟨χ, hχ, hχs, hχ0, hχi⟩ := exists_startCutoffs he (T := T) hk (a := S + 1)
    (b := S + 3 / 2) (c := S + 2) (r := r) (r' := 9 / 5 * r) (α := 1 / 2) (α' := 3 / 5)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num)
    (by norm_num) fun i => by linarith [hrT i]
  have hχb (j : Option (ι × Fin 3)) : HasBoundedDerivs e (χ j) :=
    ⟨(hχs j).1, exists_norm_pathDerivs_le he (hχs j).1 (hχs j).2⟩
  have hF := contDiff_smoothTransition_norm (V := ℍ[ℝ]) hd
  have h1 {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
      HasBoundedDerivs e fun t y => g (Real.pi / 2 * tubeCutoff σ d t y) * χ none t y :=
    (hσ.prodMk he (hχb none)).comp he (Φ := fun x : ℍ[ℝ] × ℝ =>
      g (Real.pi / 2 * Real.smoothTransition (2 - 3 * ‖x.1‖ / d)) * x.2)
        ((hg.comp (contDiff_const.mul (hF.comp contDiff_fst))).mul contDiff_snd)
  let X (j : Option (Option (ι × Fin 3))) : ℝ → Y → ℝ := j.elim
    (fun t y => Real.sin (Real.pi / 2 * tubeCutoff σ d t y) * χ none t y) fun j => j.elim
      (fun t y => Real.cos (Real.pi / 2 * tubeCutoff σ d t y) * χ none t y) fun i => χ (some i)
  have hX : ∀ j, HasBoundedDerivs e (X j)
    | none => h1 Real.contDiff_sin
    | some none => h1 Real.contDiff_cos
    | some (some i) => hχb (some i)
  choose C hC using fun j => (hX j).exists_norm_le
  obtain ⟨K, hK⟩ := Finite.exists_le fun x : Option (Option (ι × Fin 3)) × Fin 4 => C x.1 [x.2]
  refine ⟨K, X, fun t y => ?_, fun j => ⟨(hX j).contMDiff, fun t y i =>
    (hC j [i] t y).trans (hK (j, i))⟩, ?_, ?_, hχi⟩
  · rw [← hχ t y, Fintype.sum_option, Fintype.sum_option, Fintype.sum_option, ← add_assoc]
    simp only [X, Option.elim, mul_pow, ← add_mul, Real.sin_sq_add_cos_sq, one_mul]
  · refine Set.subset_inter ((closure_mono fun p hp => ?_).trans hχ0) fun p hp => ?_
    · exact right_ne_zero_of_mul hp
    · refine lt_of_le_of_lt ?_ (by linarith : 2 * d / 3 < d)
      refine closure_minimal (t := {p : ℝ × Y | ‖σ p.1 p.2‖ ≤ 2 * d / 3}) (fun q hq => ?_)
        (isClosed_le hσ.contMDiff.continuous.norm continuous_const) hp
      refine (not_lt.1 fun h => hq ?_ : ‖σ q.1 q.2‖ ≤ 2 * d / 3)
      simp [X, tubeCutoff_eq_zero hd h.le]
  · refine Set.subset_inter ((closure_mono fun p hp => ?_).trans hχ0) fun p hp => ?_
    · exact right_ne_zero_of_mul hp
    · refine closure_minimal (t := {p : ℝ × Y | d / 3 ≤ ‖σ p.1 p.2‖}) (fun q hq => ?_)
        (isClosed_le continuous_const hσ.contMDiff.continuous.norm) hp
      refine (not_lt.1 fun h => hq ?_ : d / 3 ≤ ‖σ q.1 q.2‖)
      simp [X, tubeCutoff_eq_one hd h.le]

variable {v b₀ : Y → Fin 3 → ℝ} {κ : ℝ}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1) (hκ : 0 < κ)

include hu hu0 hv hv1 hκ

variable {ι : Type*} [Fintype ι] {T : ι → LinearTube e} {k m m' : ι → ℕ} {ν : ι → ℝ} {S₀ : ℝ}
  {f : ℂ → ℝ} {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ}
  (hf : IsProfile κ f) (hT : ∀ i, (T i).IsAdapted he u v b₀)
  (hTd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
  (hk : ∀ i, 1 < k i → 1 < m i ∧ 1 < m' i)
  (hν : ∀ i, 1 < m i ∨ 1 < m' i → ∀ t, (T i).rotation t = ν i ∧ (T i).shear t = 0)
  (ha : ∀ i, 1 < m i → IsSheets (T i).period (-ν i * (T i).period) S₀ (a i))
  (ha' : ∀ i, 1 < m' i → IsSheets (T i).period (ν i * (T i).period) S₀ (a' i))

include hf hT hTd hk hν ha ha'

/-- **The approximate solutions near a current change slowly along planes.** -/
theorem exists_isSlowPiece_of_isStart : ∃ S₁ ε : ℝ, 0 < ε ∧
    ∀ {S l r d : ℝ} {σ P B : ℝ → Y → ℍ[ℝ]} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
      {x x' : Y → ℍ[ℝ]}, S₁ ≤ S → 2 ≤ l → IsNormalTube he u v T k m m' ν a a' S l r d σ P B foot R →
      HasEnd e x (fun s => σ (-s)) → HasEnd e x' σ →
      ∀ M : ℝ, ∃ K : ℝ, 1 ≤ K ∧ ∀ τ : ℝ, 0 < τ → ∃ ρ₀ : ℝ, ∀ ρ, ρ₀ ≤ ρ → ∃ n : ℝ → Y → Fin 3 → ℝ,
        Continuous (fun p : ℝ × Y => n p.1 p.2) ∧ (∀ t y, n t y ⬝ᵥ n t y ≤ 1) ∧
        (∀ s ∈ ({-1, 1} : Set ℝ), ∀ t, ρ ^ τ ≤ t → ∀ y, n (s * t) y = n (s * ρ ^ τ) y) ∧
        ∀ A φ : ℝ → Y → ℍ[ℝ],
          IsStart he u v T k m m' ν κ ρ S (2 * l) r 1 ε M f σ P B a a' A φ →
            ∃ χ : Option (Option (ι × Fin 3)) → ℝ → Y → ℝ, (∀ t y, ∑ j, χ j t y ^ 2 = 1) ∧
              ∀ j, IsSlowPiece he u (fun _ => v) n K ρ A φ (χ j) := by
  obtain ⟨S₂, h1⟩ := exists_startPlanes (he := he) hTd hk hu hu0 hv hv1 hT hν ha ha'
  have hL (i : ι) (hi : 1 < m i) := IsSheets.exists_isSlowPiece (he := he) (v := fun _ => v) hu hu0
    hv hv1 hκ (fun _ => hT i) (hν i (.inl hi)) (ς := -1) (.inr rfl) (by lia : m i ≠ 0)
    (by simpa using ha i hi)
  have hR (i : ι) (hi : 1 < m' i) := IsSheets.exists_isSlowPiece (he := he) (v := fun _ => v) hu hu0
    hv hv1 hκ (fun _ => hT i) (hν i (.inr hi)) (ς := 1) (.inl rfl) (by lia : m' i ≠ 0)
    (by simpa using ha' i hi)
  choose εL SL hεL hL using hL
  choose εR SR hεR hR using hR
  obtain ⟨⟨ε₁, hε₁⟩, h2⟩ := Finite.exists_ge fun i : {i // 1 < m i} =>
    (⟨εL i.1 i.2, hεL i.1 i.2⟩ : Set.Ioi (0 : ℝ))
  obtain ⟨⟨ε₂, hε₂⟩, h3⟩ := Finite.exists_ge fun i : {i // 1 < m' i} =>
    (⟨εR i.1 i.2, hεR i.1 i.2⟩ : Set.Ioi (0 : ℝ))
  obtain ⟨S₃, h4⟩ := Finite.exists_le fun i : {i // 1 < m i} => SL i.1 i.2
  obtain ⟨S₄, h5⟩ := Finite.exists_le fun i : {i // 1 < m' i} => SR i.1 i.2
  obtain ⟨S₁, hS₁⟩ := Finset.exists_le ({1, S₂, S₃, S₄} : Finset ℝ)
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hS₁
  obtain ⟨hS1, hS2, hS3, hS4⟩ := hS₁
  refine ⟨S₁, min ε₁ ε₂, lt_min hε₁ hε₂, fun {S l r d σ P B foot R x x'} hS hl hN hx hx' M => ?_⟩
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  have hv' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.2 :=
    hv.comp contMDiff_snd
  have hvl := exists_norm_pathDerivs_const_le he hv
  have hσ := hN.isNormalSection
  obtain ⟨m₁, d', hm, hml, hm1, hd', hdd, hm2, hm3⟩ := hσ.exists_plane hn hn1 hv' hvl
    (fun _ => hv1) hN.isRetraction.pos
  obtain ⟨K₁, h6⟩ := h1 (hS2.trans hS) hl hN hx hx' hm hm1 hd' hm3
  have hsub {q : ℝ × Y} {c : ℝ} (hc : c ≤ 2 * l)
      (hq : q ∈ simpleRegion T k m m' (S + c) r (1 / 2)) :
      q ∈ simpleRegion T k m m' (S + 2 * l) r (1 / 2) := fun i =>
    ⟨(hq i).1, fun hi h => (hq i).2.1 hi (by linarith), fun hi h => (hq i).2.2 hi (by linarith)⟩
  -- near the curve
  obtain ⟨Ω, hΩ⟩ : ∃ Ω : Set (ℝ × Y), Ω = {p | ‖σ p.1 p.2‖ < d ∧
    foot p ∈ simpleRegion T k m m' (S + 5 / 2) r (1 / 2)} := ⟨_, rfl⟩
  have hΩ1 {p : ℝ × Y} (hp : p ∈ Ω) : p ∈ simpleRegion T k m m' (S + 7 / 2) r (1 / 2) := by
    rw [hΩ] at hp
    have h7 := (hN.mem_simpleRegion p (5 / 2) hp.1 ⟨by norm_num, by linarith⟩).2 hp.2
    rwa [show S + 5 / 2 + 1 = S + 7 / 2 by ring] at h7
  have hΩ2 : Ω ⊆ simpleRegion T k m m' (S + 2 * l) r (1 / 2) := fun p hp =>
    hsub (by linarith) (hΩ1 hp)
  have hσ' : IsNormalSection he u (fun _ => v) Ω σ P B := { hσ with
    exists_pathDirac_le := hσ.exists_pathDirac_le.imp fun C h t y hy => h t y (hΩ2 hy)
    exists_normalVector_le := hσ.exists_normalVector_le.imp fun C h t y hy => h t y (hΩ2 hy) }
  obtain ⟨K₂, ρ₂, h7⟩ := VortexSurface.exists_isSlowRegion hu hu0 hv' hvl (fun _ => hv1) hσ' hf hκ
    hm hml (hN.isRetraction.mono hd' hdd)
    (hN.exists_norm_le.imp fun C h t y hy => h t y (hy.trans_le hdd))
    (fun p q hp hq hpq h => by
      rw [hΩ] at h ⊢
      exact ⟨hq.trans_le hdd, hpq ▸ h.2⟩)
    (fun t y h => hm2 t y (hΩ2 h)) (hm3.imp fun C h t y hy => h t y (hΩ2 hy))
  -- away from the curve
  obtain ⟨K₃, ρ₃, h8⟩ := exists_isSlowRegion_of_le (m := fun _ _ => ![-1, 0, 0]) hu hu0 hv' hvl
    (fun _ => hv1) hσ hf hκ contMDiff_const (exists_norm_pathDerivs_const_le he contMDiff_const)
    (by simp) (c := d' / 3) (by positivity)
  obtain ⟨K₄, χ, hχ, hχs, hχ1, hχ2, hχ3⟩ := exists_pieceCutoffs he hk (by linarith : 0 < S) hN.pos
    hN.lt_radius hd' ⟨hσ.contMDiff, fun l => (hσ.exists_norm_le l).imp fun C h t y => (h t y).1⟩
  -- in the tubes
  have hL' (i : ι) (hi : 1 < m i) := hL i hi M
  have hR' (i : ι) (hi : 1 < m' i) := hR i hi M
  have hC (i : ι) (hi : 1 < k i) := exists_isSlowPiece_of_cylinder (he := he) (v := fun _ => v) hu
    hu0 hv hv1 hκ (fun _ => hT i) (hν i (.inl (hk i hi).1)) (by lia : k i ≠ 0) M
  choose KL ρL hL' using hL'
  choose KR ρR hR' using hR'
  choose KC ρC hC using hC
  obtain ⟨K₅, hK₅⟩ := Finite.exists_le fun i : {i // 1 < m i} => KL i.1 i.2
  obtain ⟨K₆, hK₆⟩ := Finite.exists_le fun i : {i // 1 < m' i} => KR i.1 i.2
  obtain ⟨K₇, hK₇⟩ := Finite.exists_le fun i : {i // 1 < k i} => KC i.1 i.2
  obtain ⟨ρ₅, hρ₅⟩ := Finite.exists_le fun i : {i // 1 < m i} => ρL i.1 i.2
  obtain ⟨ρ₆, hρ₆⟩ := Finite.exists_le fun i : {i // 1 < m' i} => ρR i.1 i.2
  obtain ⟨ρ₇, hρ₇⟩ := Finite.exists_le fun i : {i // 1 < k i} => ρC i.1 i.2
  obtain ⟨K, hK⟩ := Finset.exists_le ({2, K₁, K₂, K₃, K₄, K₅, K₆, K₇} : Finset ℝ)
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hK
  obtain ⟨hK0, hK1, hK2, hK3, hK4, hK5, hK6, hK7⟩ := hK
  have hK' : 1 ≤ K := one_le_two.trans hK0
  have hKK : K ≤ K ^ 3 := le_self_pow₀ hK' three_ne_zero
  refine ⟨K ^ 3, hK'.trans hKK, fun τ hτ => ?_⟩
  obtain ⟨ρ₁, h9⟩ := h6 τ hτ
  obtain ⟨ρ₀, hρ₀⟩ := Finset.exists_le ({1, ρ₁, ρ₂, ρ₃, ρ₅, ρ₆, ρ₇} : Finset ℝ)
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hρ₀
  obtain ⟨hρ0, hρ1, hρ2, hρ3, hρ5, hρ6, hρ7⟩ := hρ₀
  refine ⟨ρ₀, fun ρ hρ => ?_⟩
  have hρ' : 0 < ρ := by linarith
  obtain ⟨n, hn2, hn3, hn4, hn5, hn6⟩ := h9 ρ (hρ1.trans hρ)
  refine ⟨n, hn2, hn3, hn4, fun A φ h => ⟨χ, hχ, fun j => ?_⟩⟩
  have hχK (j : Option (Option (ι × Fin 3))) (t : ℝ) (y : Y) (i : Fin 4) :
      |VortexSurface.pathDeriv e (χ j) t y (unit i)| ≤ K := ((hχs j).2 t y i).trans hK4
  have hAφ {t : ℝ} {y : Y} (hp : (t, y) ∈ simpleRegion T k m m' (S + 2 * l) r (1 / 2)) :=
    (h.norm_sub_le (t, y) hp).imp hK'.trans' hK'.trans'
  have hfar (j : Option (Option (ι × Fin 3))) (hj : tsupport (fun p : ℝ × Y => χ j p.1 p.2) ⊆
      simpleRegion T k m m' (S + 3 / 2) r (1 / 2) ∩ {p | d' / 3 ≤ ‖σ p.1 p.2‖}) :
      IsSlowPiece he u (fun _ => v) n K ρ A φ (χ j) := by
    refine isSlowPiece_of_near ((h8 ρ (hρ3.trans hρ)).mono Set.inter_subset_right hK3 hρ'.le)
      (hχs j).1 hj (hχK j) fun t y hp => ?_
    obtain ⟨h10, h11⟩ := hAφ (hsub (by linarith) hp.1)
    refine ⟨h10, h11, (norm_sub_le_of_le (norm_le_one_of_dotProduct_self_le (hn3 t y))
      (norm_le_one_of_dotProduct_self_le (by simp))).trans ?_⟩
    have h12 : 0 < K * ρ⁻¹ := by positivity
    rw [abs_one, mul_add, mul_one]
    linarith
  rcases j with _ | _ | ⟨i, j⟩
  · refine (isSlowPiece_of_near ((h7 ρ (hρ2.trans hρ)).mono subset_rfl hK2 hρ'.le) (hχs none).1
      (fun p hp => ?_) (hχK none) fun t y hp => ?_).mono hKK hρ'.le
    · obtain ⟨h10, h11⟩ := hχ1 hp
      have h12 : ‖σ p.1 p.2‖ < d := lt_of_lt_of_le h11 hdd
      have h13 := (hN.mem_simpleRegion p (3 / 2) h12 ⟨by norm_num, by linarith⟩).1 h10
      rw [show S + 3 / 2 + 1 = S + 5 / 2 by ring] at h13
      exact ⟨by rw [hΩ]; exact ⟨h12, h13⟩, h11⟩
    · obtain ⟨h10, h11⟩ := hAφ (hΩ2 hp.1)
      refine ⟨h10, h11, (hn5 t y (hΩ1 hp.1)).trans (mul_le_mul hK1 (add_le_add_left
        (le_trans (Real.le_sqrt_of_sq_le ?_) (le_abs_self _)) _) (by positivity) (by linarith))⟩
      exact le_add_of_nonneg_right (by positivity)
  · exact (hfar _ hχ2).mono hKK hρ'.le
  · obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    · by_cases hi : 1 < k i
      · exact (hC i hi ((hρ₇ ⟨i, hi⟩).trans (hρ7.trans hρ)) hρ' hN.pos (hN.lt_radius i)
          (by linarith : S + 2 ≤ S + 2 * l) ((hK₇ ⟨i, hi⟩).trans hK7) hK'
          (h.isNearTubeField_core i hi) (fun s p hs hp => ((hn6 i s p).1 hi hs hp).trans
            (mul_le_mul_of_nonneg_right hK1 (by positivity))) (hχs _).1
          (fun q hq => ((hχ3 i).1 hq).2) (hχK _)).1
      · exact (hfar _ fun p hp => absurd ((hχ3 i).1 hp).1 hi).mono hKK hρ'.le
    · by_cases hi : 1 < m i
      · obtain ⟨g, hg1, hg2, hg3⟩ := h.exists_left i hi
        have h10 : {q : ℝ × ℝ × ℂ | S < -1 * q.1 ∧ ‖q.2.2‖ < 2 / 3 * (T i).radius} =
            {q | q.1 < -S ∧ ‖q.2.2‖ < 2 / 3 * (T i).radius} :=
          Set.ext fun q => and_congr_left' ⟨fun h => by linarith, fun h => by linarith⟩
        refine (hL' i hi (g := g) ((hρ₅ ⟨i, hi⟩).trans (hρ5.trans hρ)) hρ' ((h4 ⟨i, hi⟩).trans
          (hS3.trans hS)) ((hK₅ ⟨i, hi⟩).trans hK5) hK' ?_ hg2 ?_ (fun s p hs hp =>
            ((hn6 i s p).2.1 hi (by linarith) hp).trans (mul_le_mul_of_nonneg_right hK1
              (by positivity))) (hχs _).1 (fun q hq => ?_) (hχK _)).1.mono hKK hρ'.le
        · simpa using hg1.mono ((min_le_left _ _).trans (h2 ⟨i, hi⟩))
        · rw [h10]
          simpa using hg3
        · obtain ⟨-, h11, h12⟩ := (hχ3 i).2.1 hq
          exact ⟨by linarith, h12⟩
      · exact (hfar _ fun p hp => absurd ((hχ3 i).2.1 hp).1 hi).mono hKK hρ'.le
    · by_cases hi : 1 < m' i
      · obtain ⟨g, hg1, hg2, hg3⟩ := h.exists_right i hi
        refine (hR' i hi (g := g) ((hρ₆ ⟨i, hi⟩).trans (hρ6.trans hρ)) hρ' ((h5 ⟨i, hi⟩).trans
          (hS4.trans hS)) ((hK₆ ⟨i, hi⟩).trans hK6) hK' ?_ hg2 ?_ (fun s p hs hp =>
            ((hn6 i s p).2.2 hi (by linarith) hp).trans (mul_le_mul_of_nonneg_right hK1
              (by positivity))) (hχs _).1 (fun q hq => ?_) (hχK _)).1.mono hKK hρ'.le
        · simpa using hg1.mono ((min_le_right _ _).trans (h3 ⟨i, hi⟩))
        · simpa using hg3
        · obtain ⟨-, h11, h12⟩ := (hχ3 i).2.2 hq
          exact ⟨by linarith, h12⟩
      · exact (hfar _ fun p hp => absurd ((hχ3 i).2.2 hp).1 hi).mono hKK hρ'.le

omit [Fintype ι] in
/-- **The slow estimates at the start**, for planes that are constant in time from `ρ ^ τ` on. -/
theorem exists_hasSlowEstimates_of_isStart [Finite ι] : ∃ S₁ ε : ℝ, 0 < ε ∧
    ∀ {S l r d : ℝ} {σ P B : ℝ → Y → ℍ[ℝ]} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
      {x x' : Y → ℍ[ℝ]}, S₁ ≤ S → 2 ≤ l → IsNormalTube he u v T k m m' ν a a' S l r d σ P B foot R →
      HasEnd e x (fun s => σ (-s)) → HasEnd e x' σ →
      ∀ M : ℝ, ∃ K : ℝ, ∀ τ : ℝ, 0 < τ → ∃ ρ₀ : ℝ, ∀ ρ, ρ₀ ≤ ρ → ∃ n : ℝ → Y → Fin 3 → ℝ,
        Continuous (fun p : ℝ × Y => n p.1 p.2) ∧ (∀ t y, n t y ⬝ᵥ n t y ≤ 1) ∧
        (∀ s ∈ ({-1, 1} : Set ℝ), ∀ t, ρ ^ τ ≤ t → ∀ y, n (s * t) y = n (s * ρ ^ τ) y) ∧
        ∀ A φ : ℝ → Y → ℍ[ℝ],
          IsStart he u v T k m m' ν κ ρ S (2 * l) r 1 ε M f σ P B a a' A φ →
            HasSlowEstimates he u (fun _ => v) n Set.univ K ρ A φ := by
  have := Fintype.ofFinite ι
  obtain ⟨C, N, h1⟩ := exists_hasSlowEstimates_of_isSlowPiece (he := he) hu hu0
    (hv.comp contMDiff_snd) (exists_norm_pathDerivs_const_le he hv) fun _ => hv1
  obtain ⟨S₁, ε, hε, h2⟩ :=
    exists_isSlowPiece_of_isStart (he := he) hu hu0 hv hv1 hκ hf hT hTd hk hν ha ha'
  refine ⟨S₁, ε, hε, fun {S l r d σ P B foot R x x'} hS hl hN hx hx' M => ?_⟩
  obtain ⟨K, hK, h3⟩ := h2 hS hl hN hx hx' M
  obtain ⟨K', hK', hι⟩ := exists_ge_ge K (Fintype.card (Option (Option (ι × Fin 3))) : ℝ)
  refine ⟨C * K' ^ N, fun τ hτ => ?_⟩
  obtain ⟨ρ₀, h4⟩ := h3 τ hτ
  refine ⟨max 1 ρ₀, fun ρ hρ => ?_⟩
  obtain ⟨hρ1, hρ2⟩ := max_le_iff.1 hρ
  obtain ⟨n, hn, hn1, hn2, h5⟩ := h4 ρ hρ2
  refine ⟨n, hn, hn1, hn2, fun A φ h => ?_⟩
  obtain ⟨χ, hχ, h6⟩ := h5 A φ h
  exact h1 n K' ρ A φ χ (hK.trans hK') hρ1 hn h.contMDiff_form h.contMDiff_spinor hι hχ fun j =>
    (h6 j).mono hK' (zero_le_one.trans hρ1)

omit [Fintype ι] in
/-- **A cover with slow directions at the start.** -/
theorem exists_hasSlowCover_of_isStart [Finite ι] : ∃ S₁ ε : ℝ, 0 < ε ∧
    ∀ {S l r d : ℝ} {σ P B : ℝ → Y → ℍ[ℝ]} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
      {x x' : Y → ℍ[ℝ]}, S₁ ≤ S → 2 ≤ l → IsNormalTube he u v T k m m' ν a a' S l r d σ P B foot R →
      HasEnd e x (fun s => σ (-s)) → HasEnd e x' σ →
      ∀ M : ℝ, ∃ K ρ₀ : ℝ, ∀ (ρ : ℝ) (A φ : ℝ → Y → ℍ[ℝ]), ρ₀ ≤ ρ →
        IsStart he u v T k m m' ν κ ρ S (2 * l) r 1 ε M f σ P B a a' A φ →
          HasSlowCover he u (fun _ => v) K ρ A φ := by
  have := Fintype.ofFinite ι
  obtain ⟨S₁, ε, hε, h2⟩ :=
    exists_isSlowPiece_of_isStart (he := he) hu hu0 hv hv1 hκ hf hT hTd hk hν ha ha'
  refine ⟨S₁, ε, hε, fun {S l r d σ P B foot R x x'} hS hl hN hx hx' M => ?_⟩
  obtain ⟨K, -, h3⟩ := h2 hS hl hN hx hx' M
  obtain ⟨K', hK', hι⟩ := exists_ge_ge K (Fintype.card (Option (Option (ι × Fin 3))) : ℝ)
  obtain ⟨ρ₀, h4⟩ := h3 1 one_pos
  refine ⟨K', max 0 ρ₀, fun ρ A φ hρ h => ?_⟩
  obtain ⟨hρ1, hρ2⟩ := max_le_iff.1 hρ
  obtain ⟨n, -, -, -, h5⟩ := h4 ρ hρ2
  obtain ⟨χ, hχ, h6⟩ := h5 A φ h
  exact hasSlowCover_of_isSlowPiece hι hχ fun j => (h6 j).mono hK' hρ1

end SeibergWitten.VortexEnd
