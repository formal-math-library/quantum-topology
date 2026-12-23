/-
The explicit field of a normal section and the solutions in a tube.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.NearSheets
import Canon.Lemmas.SeibergWitten.VortexSurface.VacuumGauge

/-!
# The explicit field and the solutions in a tube

In a flat tube let a normal section be given by polynomials, up to a phase and a positive factor.
Its explicit field and the field of the solution with the same zeros are close where the section is
large, because both are close to the vacuum, and where it is small and holomorphic.

## Main results

* `SeibergWitten.VortexEnd.IsTubeSection.exists_norm_sub_tubeForm_le`: large sections.
* `SeibergWitten.VortexEnd.IsSheets.exists_norm_sub_tubeForm_le`: large or holomorphic sections.
-/

open Complex Filter Manifold MonopoleFloer Polynomial
open FurtherProofs.MonopoleKnot hiding pathDeriv
open SeibergWitten.PlaneVortex SeibergWitten.VortexLine SeibergWitten.VortexSurface Topology
open scoped ContDiff Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b₀ : Y → Fin 3 → ℝ} {T : LinearTube e}
  {κ ν ς S : ℝ} {m : ℕ} {a : Fin m → ℂ → ℂ} {f : ℂ → ℝ}
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  (hT : T.IsAdapted he u v b₀) (hκ : 0 < κ) (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0)
  (hf : IsProfile κ f) (hς : ς = 1 ∨ ς = -1) (ha : IsSheets T.period (ς * ν * T.period) S a)

include hn hn1 hv hv1 hT hκ hν hf hς ha

/-- **The explicit field of a large section** is close to the solution in a tube. -/
theorem IsTubeSection.exists_norm_sub_tubeForm_le [CompactSpace Y] {k c d : ℝ} {Ω : Set (ℝ × Y)}
    {σ σ₀ P B : ℝ → Y → ℍ[ℝ]} {R : Set (ℝ × ℝ × ℂ)} {θ h : ℝ → Y → ℝ}
    (hσ₀ : IsTubeSection he u T ν ς k a R σ₀ θ h) (hc : 0 < c) (hd : 0 < d)
    (hσ : IsNormalSection he u (fun _ => v) Ω σ P B) :
    ∃ C ρ₀ : ℝ, ∀ (ρ : ℝ) (g : ℂ → ℂ → ℝ), ρ₀ ≤ ρ →
      IsNearPotential κ ρ T.period (ς * ν * T.period) S 1 (sheetPolynomial ρ a) g →
      IsEndVortex κ ρ S (sheetPolynomial ρ a) g → ∀ s p, S + d < ς * s → ‖p.2‖ < T.radius →
      (∀ᶠ x : ℝ × ℝ × ℂ in 𝓝 (s, p), x ∈ R ∧ σ₀ x.1 (T x.2) = σ x.1 (T x.2)) →
      c ≤ ‖σ s (T p)‖ →
      ‖vortexForm he u (fun _ => v) f ρ P σ s (T p) - (tubeForm ν k ρ (fun b => g (ς * b)) s p -
          2 * pathGradient e θ s (T p))‖ ≤ C / ρ ∧
        ‖vortexSpinor κ f ρ σ B s (T p) - spinorSMul (direction he u (T p))
          (exp (θ s (T p) * I)) (tubeSpinor κ ν k ρ (fun b => sheetPolynomial ρ a (ς * b))
            (fun b => g (ς * b)) s p)‖ ≤ C / ρ := by
  obtain ⟨K, hK, hKa⟩ := ha.exists_norm_le_of_le T.period_pos hd
  obtain ⟨H, hH⟩ := hσ₀.exists_le []
  obtain ⟨c₀, hc₀, hh⟩ := hσ₀.exists_pos
  have hr := T.radius_pos
  -- the roots are far away
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ > 0, ∀ s p, S + d < ς * s → ‖p.2‖ < T.radius → (s, p) ∈ R →
      c ≤ ‖σ₀ s (T p)‖ → ∀ i, δ ≤ ‖exp (-(ν * p.1 * I)) * p.2 - a i ⟨ς * s, ς * p.1⟩‖ := by
    refine ⟨c / ((|H| + 1) * (1 + (T.radius + K)) ^ m), by positivity, fun s p hs hp hR hsc i => ?_⟩
    rw [div_le_iff₀ (by positivity)]
    rw [hσ₀.norm_eq hT hp hR, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)] at hsc
    have h1 : ‖exp (-(ν * p.1 * I)) * p.2‖ ≤ T.radius := by
      rw [norm_mul, ← neg_mul, ← ofReal_mul, ← ofReal_neg, norm_exp_ofReal_mul_I, one_mul]
      exact hp.le
    have h2 : ∏ j ∈ Finset.univ.erase i, ‖exp (-(ν * p.1 * I)) * p.2 - a j ⟨ς * s, ς * p.1⟩‖ ≤
        (1 + (T.radius + K)) ^ m := by
      refine (Finset.prod_le_prod (fun j _ => norm_nonneg _) fun j _ => (norm_sub_le_of_le h1
        (hKa j _ hs.le).1).trans (le_add_of_nonneg_left zero_le_one)).trans ?_
      rw [Finset.prod_const]
      refine pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) ?_
      exact (Finset.card_erase_le).trans (by simp)
    have h3 : h s (T p) ≤ |H| + 1 :=
      ((le_abs_self _).trans ((hH s (T p)).2.trans (le_abs_self H))).trans
        (le_add_of_nonneg_right zero_le_one)
    refine hsc.trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul h3 h2 (Finset.prod_nonneg fun j _ => norm_nonneg _)
      (by positivity)) (norm_nonneg _)
  obtain ⟨C₁, ρ₁, h1⟩ := hσ.exists_norm_sub_vacuumForm_le hn hn1 (hv.comp contMDiff_snd)
    (fun _ => hv1) hκ hf hc
  obtain ⟨C₂, ρ₂, h2⟩ := ha.exists_norm_sub_vacuumForm_le (v := v) hn hn1 hT hκ hν hς k
    (lt_min hd hδ)
  refine ⟨C₁ + C₂, max ρ₁ ρ₂, fun ρ g hρ hg hgv s p hs hp hR hsc => ?_⟩
  obtain ⟨hρ1, hρ2⟩ := max_le_iff.1 hρ
  obtain ⟨h3, h4⟩ := h1 ρ hρ1 s (T p) hsc
  set τ : ℝ → Y → ℍ[ℝ] := fun t y =>
    spinorSMul (direction he u y) (exp (-(θ t y * I))) ((h t y)⁻¹ • σ t y) with hτ
  have hrad : ∀ᶠ x : ℝ × ℝ × ℂ in 𝓝 (s, p), ‖x.2.2‖ < T.radius :=
    (isOpen_lt continuous_snd.snd.norm continuous_const).mem_nhds hp
  have hτσ : ∀ᶠ x : ℝ × ℝ × ℂ in 𝓝 (s, p), τ x.1 (T x.2) = orbitSpinor (exp (k * x.2.1 * I) *
      (sheetPolynomial 1 a ⟨ς * x.1, ς * x.2.1⟩).eval (exp (-(ν * x.2.1 * I)) * x.2.2)) := by
    filter_upwards [hR, hrad] with x hx hx'
    have h3 : (h x.1 (T x.2) : ℂ) ≠ 0 := ofReal_ne_zero.2 (hc₀.trans_le (hh _ _)).ne'
    rw [hτ]
    beta_reduce
    rw [← hx.2, hσ₀.eq_smul x.1 x.2 hx.1, hT.direction_eq x.2 hx', smul_orbitSpinor,
      spinorSMul_orbitSpinor, smul_orbitSpinor, spinorSMul_orbitSpinor, exp_neg, ofReal_inv]
    congr 1
    field_simp [exp_ne_zero]
  obtain ⟨hR1, hR2⟩ := hR.self_of_nhds
  have hsc' := hδ' s p hs hp hR1 (hsc.trans_eq (congrArg norm hR2.symm))
  obtain ⟨h5, h6⟩ := h2 ρ g τ hρ2 hg hgv s p ((add_le_add_right (min_le_left d δ) S).trans_lt hs) hp
    (fun i => (min_le_right d δ).trans (hsc' i)) hτσ
  have h7 := vacuumForm_gauge (v := fun _ => v) hn hn1 hσ.contMDiff hσ.imQ_mul hσ₀.contMDiff_phase
    hσ₀.contMDiff_factor (fun t y => hc₀.trans_le (hh t y)) (norm_pos_iff.1 (hc.trans_le hsc))
  rw [add_div]
  constructor
  · refine le_trans (le_of_eq (congrArg norm ?_)) (norm_sub_le_of_le h3 h5)
    rw [h7]
    abel
  · have h8 := hτσ.self_of_nhds
    have h9 := hσ₀.eq_smul s p hR1
    have h10 : 0 < h s (T p) := hc₀.trans_le (hh _ _)
    have h11 := norm_spinorSMul (by simpa [dotProduct, Fin.sum_univ_three, sq] using hn1 (T p))
      (norm_exp_ofReal_mul_I (θ s (T p)))
    have h12 : (ρ * √(2 * κ) / ‖σ s (T p)‖) • σ s (T p) = spinorSMul (direction he u (T p))
        (exp (θ s (T p) * I)) ((ρ * √(2 * κ) / ‖τ s (T p)‖) • τ s (T p)) := by
      rw [← hR2, h8, h9, h11, spinorSMul_smul, spinorSMul_smul, norm_smul,
        Real.norm_of_nonneg h10.le, smul_smul, div_mul_eq_mul_div, mul_comm (h s (T p)) ‖_‖,
        mul_div_mul_right _ _ h10.ne']
    refine le_trans (le_of_eq (congrArg norm ?_)) (norm_sub_le_of_le h4 ((h11 _).trans_le h6))
    have h13 (q q' : ℍ[ℝ]) : spinorSMul (direction he u (T p)) (exp (θ s (T p) * I)) (q - q') =
      spinorSMul (direction he u (T p)) (exp (θ s (T p) * I)) q -
        spinorSMul (direction he u (T p)) (exp (θ s (T p) * I)) q' := sub_mul _ _ _
    rw [h13, ← h12]
    abel

/-- **The explicit field and the solutions in a tube** are close where the normal section is given
by polynomials, and large or holomorphic. -/
theorem IsSheets.exists_norm_sub_tubeForm_le [CompactSpace Y] : ∃ S₀ : ℝ, S ≤ S₀ ∧
    ∀ {k c d : ℝ} {Ω : Set (ℝ × Y)} {σ σ₀ P B : ℝ → Y → ℍ[ℝ]} {R : Set (ℝ × ℝ × ℂ)}
      {θ h : ℝ → Y → ℝ}, 0 < c → 0 < d → IsNormalSection he u (fun _ => v) Ω σ P B →
      IsTubeSection he u T ν ς k a R σ₀ θ h →
      ∃ C ρ₀ : ℝ, ∀ (ρ : ℝ) (g : ℂ → ℂ → ℝ), ρ₀ ≤ ρ →
        IsNearPotential κ ρ T.period (ς * ν * T.period) S 1 (sheetPolynomial ρ a) g →
        IsEndVortex κ ρ S (sheetPolynomial ρ a) g → ∀ s p,
        (∀ s' p', |s' - s| ≤ d → ‖p' - p‖ ≤ d → S < ς * s' ∧ ‖p'.2‖ < T.radius ∧
          (s', p') ∈ R ∧ (s', T p') ∈ Ω ∧ σ₀ s' (T p') = σ s' (T p') ∧ (c ≤ ‖σ s' (T p')‖ ∨
            S₀ < ς * s' ∧ pathDirac he u P σ s' (T p') = 0 ∧ B s' (T p') = 0)) →
        ‖vortexForm he u (fun _ => v) f ρ P σ s (T p) - (tubeForm ν k ρ (fun b => g (ς * b)) s p -
            2 * pathGradient e θ s (T p))‖ ≤ C / ρ ∧
          ‖vortexSpinor κ f ρ σ B s (T p) - spinorSMul (direction he u (T p))
            (exp (θ s (T p) * I)) (tubeSpinor κ ν k ρ (fun b => sheetPolynomial ρ a (ς * b))
              (fun b => g (ς * b)) s p)‖ ≤ C / ρ := by
  obtain ⟨S₀, hS₀, H⟩ := ha.exists_norm_sub_tubeForm_le_of_simple hn hn1 hv hv1 hT hν hκ hf hς
  refine ⟨S₀, hS₀, fun {k c d Ω σ σ₀ P B R θ h} hc hd hσ hσ₀ => ?_⟩
  obtain ⟨c₁, hc₁, h1⟩ := hσ₀.exists_le_prod hT hν hς ha (half_pos hd) hσ
  choose M hM using fun i : Fin 4 => hσ.exists_norm_le [i]
  have hM' (t : ℝ) (y : Y) (i : Fin 4) :
      ‖VortexSurface.pathDeriv e σ t y (unit i)‖ ≤ ∑ i, |M i| :=
    ((hM i t y).1.trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun i => |M i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  have hr := T.radius_pos
  set L := (4 + 2 * |ν| * T.radius) * ∑ i, |M i|
  have hL : 0 ≤ L := by positivity
  set c' := min c c₁ / 2
  have hc' : 0 < c' := half_pos (lt_min hc hc₁)
  set d' := min (d / 2) (c' / (L + 1))
  have hd' : 0 < d' := lt_min (half_pos hd) (by positivity)
  obtain ⟨C₁, ρ₁, h2⟩ := H hc₁ hd' hσ hσ₀
  obtain ⟨C₂, ρ₂, h3⟩ := hσ₀.exists_norm_sub_tubeForm_le hn hn1 hv hv1 hT hκ hν hf hς ha hc'
    (half_pos hd) hσ
  refine ⟨max C₁ C₂, max 1 (max ρ₁ ρ₂), fun ρ g hρ hg hgv s p hq => ?_⟩
  obtain ⟨hρ0, hρ3⟩ := max_le_iff.1 hρ
  obtain ⟨hρ1, hρ2⟩ := max_le_iff.1 hρ3
  have h4 {s' : ℝ} {p' : ℝ × ℂ} (hs' : |s' - s| ≤ d / 2) (hp' : ‖p' - p‖ ≤ d / 2) :
      S + d / 2 < ς * s' ∧ ∀ᶠ x : ℝ × ℝ × ℂ in 𝓝 (s', p'),
        x ∈ R ∧ σ₀ x.1 (T x.2) = σ x.1 (T x.2) := by
    constructor
    · have h5 : |s' - ς * (d / 2) - s| ≤ d := by
        rw [abs_le] at hs' ⊢
        rcases hς with rfl | rfl <;> constructor <;> linarith
      have h6 := (hq _ p' h5 (hp'.trans (half_le_self hd.le))).1
      rcases hς with rfl | rfl <;> linarith
    · have h5 : ∀ᶠ x : ℝ × ℝ × ℂ in 𝓝 (s', p'), |x.1 - s| < d ∧ ‖x.2 - p‖ < d :=
        (((continuous_fst.sub continuous_const).abs.tendsto (s', p')).eventually_lt_const
          (hs'.trans_lt (half_lt_self hd))).and
            (((continuous_snd.sub continuous_const).norm.tendsto (s', p')).eventually_lt_const
              (hp'.trans_lt (half_lt_self hd)))
      filter_upwards [h5] with x hx
      obtain ⟨-, -, h6, -, h7, -⟩ := hq x.1 x.2 hx.1.le hx.2.le
      exact ⟨h6, h7⟩
  have h5 := hq s p (by simpa using hd.le) (by simpa using hd.le)
  rcases le_or_gt c' ‖σ s (T p)‖ with h6 | h6
  · obtain ⟨h7, h8⟩ := h4 (s' := s) (p' := p) (by simpa using (half_pos hd).le)
      (by simpa using (half_pos hd).le)
    obtain ⟨h9, h10⟩ := h3 ρ g hρ2 hg hgv s p h7 h5.2.1 h8 h6
    have h11 : C₂ / ρ ≤ max C₁ C₂ / ρ := by gcongr; exact le_max_right _ _
    exact ⟨h9.trans h11, h10.trans h11⟩
  · have h7 : C₁ / ρ ≤ max C₁ C₂ / ρ := by gcongr; exact le_max_left _ _
    refine (h2 ρ g hρ1 hg hgv s p fun s' p' hs' hp' => ?_).imp (le_trans · h7) (le_trans · h7)
    have h8 := hs'.trans (min_le_left _ _)
    have h9 := hp'.trans (min_le_left _ _)
    obtain ⟨-, h10, h11, h12, h13, h14⟩ := hq s' p' (h8.trans (half_le_self hd.le))
      (h9.trans (half_le_self hd.le))
    obtain ⟨h15, h16⟩ := h4 h8 h9
    have h17 : ‖σ s' (T p')‖ < min c c₁ := by
      have h18 : ‖σ s' (T p') - σ s (T p)‖ ≤ L * ‖((s', p') : ℝ × ℝ × ℂ) - (s, p)‖ :=
        norm_sub_le_of_pathDeriv_le he hν hσ.contMDiff hM' (q := (s, p)) (q' := (s', p')) h5.2.1 h10
      have h19 : L * ‖((s', p') : ℝ × ℝ × ℂ) - (s, p)‖ ≤ c' := by
        refine (mul_le_mul_of_nonneg_left (max_le hs' hp' |>.trans (min_le_right _ _)) hL).trans ?_
        rw [mul_div_left_comm]
        exact mul_le_of_le_one_right hc'.le ((div_le_one (by positivity)).2 (by linarith))
      exact ((norm_le_norm_add_norm_sub' _ _).trans_lt
        (add_lt_add_of_lt_of_le h6 (h18.trans h19))).trans_eq (add_halves _)
    obtain ⟨h18, h19, h20⟩ := h14.resolve_left (h17.trans_le (min_le_left _ _)).not_ge
    exact ⟨h18, by linarith [min_le_left (d / 2) (c' / (L + 1))], h10, h11, h12, h13, h19, h20,
      h1 s' p' h10 h15.le h12 h16 (h17.le.trans (min_le_right _ _))⟩

end SeibergWitten.VortexEnd
