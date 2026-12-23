/-
The mass of functions at the approximate solutions along a surface.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.CoreSheets
import Canon.Lemmas.SeibergWitten.VortexEnd.StartCutoffs
import Canon.Lemmas.SeibergWitten.VortexEnd.SurfaceParts
import Canon.Lemmas.SeibergWitten.VortexEnd.SurfaceScale
import Canon.Lemmas.SeibergWitten.VortexEnd.TubeMass
import Canon.Lemmas.SeibergWitten.VortexSurface.ConstantEnds
import Canon.Lemmas.SeibergWitten.VortexSurface.LocalScale
import Canon.Lemmas.SeibergWitten.VortexSurface.VortexMass
import Canon.Lemmas.SeibergWitten.ZeroLine.LineMass

/-!
# The mass of functions at the start

The approximate solutions along a surface are small near the surface and near the zeros of the
perturbation. Functions are not concentrated there: their square mean with the local scale as a
weight is bounded by their derivatives and by their product with the spinor.

## Main result

* `SeibergWitten.VortexEnd.StillSet.HasSurface.exists_pathMean_localScale_le`
-/

open Complex Manifold MonopoleFloer Polynomial FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.PlaneVortex SeibergWitten.VortexLine SeibergWitten.VortexSurface
open SeibergWitten.ZeroLine Set
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

/-- Large perturbations have a large local scale. -/
private theorem exists_le_localScale (Y : Type*) (C : ℝ) : ∃ ρ₀ : ℝ, ∀ ρ, ρ₀ ≤ ρ →
    ∀ (w : ℝ → Y → Fin 3 → ℝ) (t : ℝ) (y : Y), C ≤ localScale w (ρ ^ 2) t y := by
  refine ⟨(1 + |C|) ^ 2, fun ρ hρ w t y => ?_⟩
  have h1 : 0 ≤ |C| := abs_nonneg C
  have h2 := le_localScale_pow_three (w := w) (t := t) (y := y) (sq_nonneg ρ)
  have h3 : (1 + |C|) ^ 3 ≤ ρ ^ 2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hρ 2)
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by linarith) (by norm_num)
  have h4 : 0 ≤ localScale w (ρ ^ 2) t y :=
    le_trans (by positivity) (rpow_le_localScale (sq_nonneg ρ))
  have h5 := (pow_le_pow_iff_left₀ (by positivity) h4 three_ne_zero).1 (h3.trans h2)
  linarith [le_abs_self C]

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

section

variable (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

include he

/-- Cut-off functions for the parts of a surface. -/
private theorem exists_cutoffs {ι J : Type*} [Fintype ι] [Fintype J] {T : ι → LinearTube e}
    {k m m' : ι → ℕ} (hk : ∀ i, 1 < k i → 1 < m i ∧ 1 < m' i) {S r : ℝ} (hS : 0 < S) (hr : 0 < r)
    (hrT : ∀ i, 4 * r < (T i).radius) {η : Option J → Y → ℝ}
    (hη : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (η i)) (hη1 : ∀ y, ∑ i, η i y ^ 2 = 1) :
    ∃ (K : ℝ) (χ : Option (ι × Fin 3) ⊕ J → ℝ → Y → ℝ), 0 ≤ K ∧ (∀ t y, ∑ j, χ j t y = 1) ∧
      (∀ j, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => χ j p.1 p.2) ∧
        ∀ t y, |χ j t y| ≤ K ∧ ∀ i, |VortexSurface.pathDeriv e (χ j) t y (unit i)| ≤ K) ∧
      (tsupport (fun p : ℝ × Y => χ (.inl none) p.1 p.2) ⊆
        simpleRegion T k m m' (S + 3 / 2) r (1 / 2) ∩ {p | p.2 ∈ tsupport (η none)}) ∧
      (∀ j, tsupport (fun p : ℝ × Y => χ (.inr j) p.1 p.2) ⊆ {p | p.2 ∈ tsupport (η (some j))}) ∧
      ∀ i, tsupport (fun p : ℝ × Y => χ (.inl (some (i, 0))) p.1 p.2) ⊆
        {q | 1 < k i ∧ |q.1| < S + 2 ∧ q.2 ∈ (T i).image (9 / 5 * r)} ∧
      tsupport (fun p : ℝ × Y => χ (.inl (some (i, 1))) p.1 p.2) ⊆
        {q | 1 < m i ∧ q.1 < -(S + 1) ∧ q.2 ∈ (T i).image (3 / 5 * (T i).radius)} ∧
      tsupport (fun p : ℝ × Y => χ (.inl (some (i, 2))) p.1 p.2) ⊆
        {q | 1 < m' i ∧ S + 1 < q.1 ∧ q.2 ∈ (T i).image (3 / 5 * (T i).radius)} := by
  obtain ⟨χ, hχ, hχs, hχ0, hχi⟩ := exists_startCutoffs he (T := T) hk (a := S + 1)
    (b := S + 3 / 2) (c := S + 2) (r := r) (r' := 9 / 5 * r) (α := 1 / 2) (α' := 3 / 5)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num)
    (by norm_num) fun i => by linarith [hrT i]
  let X : Option (ι × Fin 3) ⊕ J → ℝ → Y → ℝ :=
    Sum.elim (fun j t y => (η none y * χ j t y) ^ 2) fun j _ y => η (some j) y ^ 2
  have hX : ∀ j, HasBoundedDerivs e (X j)
    | .inl j => ((hasBoundedDerivs_const he (hη none)).prodMk he ⟨(hχs j).1,
        exists_norm_pathDerivs_le he (hχs j).1 (hχs j).2⟩).comp he (Φ := fun x : ℝ × ℝ =>
          (x.1 * x.2) ^ 2) ((contDiff_fst.mul contDiff_snd).pow 2)
    | .inr j => (hasBoundedDerivs_const he (hη (some j))).comp he (contDiff_id.pow 2)
  choose C hC using fun j => (hX j).exists_norm_le
  obtain ⟨K, hK⟩ := Finite.exists_le fun x : (Option (ι × Fin 3) ⊕ J) × Option (Fin 4) =>
    C x.1 (x.2.elim [] fun i => [i])
  have h1 (j : Option (ι × Fin 3)) : tsupport (fun p : ℝ × Y => X (.inl j) p.1 p.2) ⊆
      tsupport fun p : ℝ × Y => χ j p.1 p.2 :=
    closure_mono fun p hp => right_ne_zero_of_mul (pow_ne_zero_iff two_ne_zero |>.1 hp)
  have h2 {f : ℝ × Y → ℝ} {i : Option J} (h : ∀ p, η i p.2 = 0 → f p = 0) :
      tsupport f ⊆ {p | p.2 ∈ tsupport (η i)} :=
    closure_minimal (fun p hp => subset_tsupport _ fun h' => hp (h p h'))
      ((isClosed_tsupport _).preimage continuous_snd)
  refine ⟨max 0 K, X, le_max_left _ _, fun t y => ?_, fun j => ⟨(hX j).contMDiff, fun t y =>
    ⟨((hC j [] t y).trans (hK (j, none))).trans (le_max_right _ _), fun i =>
      ((hC j [i] t y).trans (hK (j, some i))).trans (le_max_right _ _)⟩⟩,
        subset_inter ((h1 none).trans hχ0) (h2 fun p hp => by simp [X, hp]),
          fun j => h2 fun p hp => by simp [X, hp], fun i => ⟨(h1 _).trans (hχi i).1,
            (h1 _).trans (hχi i).2.1, (h1 _).trans (hχi i).2.2⟩⟩
  rw [← hη1 y, Fintype.sum_sum_type, Fintype.sum_option (f := fun i => η i y ^ 2)]
  simp only [X, Sum.elim_inl, Sum.elim_inr, mul_pow, ← Finset.mul_sum, hχ, mul_one]

end

variable [MeasurableSpace Y] [BorelSpace Y]
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {J ι : Type*} {N : StillSet he u J}
  {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ} {T : ι → LinearTube e} {k m m' : ι → ℕ} {ν : ι → ℝ}
  {V : Set Y} {Z : Set (ℝ × Y)} {a : (i : ι) → Fin (m i) → ℂ → ℂ}
  {a' : (i : ι) → Fin (m' i) → ℂ → ℂ} {σ₀ : ℝ → Y → ℍ[ℝ]}

omit [T2Space Y] in
/-- The estimate in the core, where the spinor is near the vacuum. -/
private theorem StillSet.exists_pathMean_mul_sq_le_of_core (N : StillSet he u J) {κ L : ℝ}
    (hκ : 0 < κ) (hL : 1 ≤ L) : ∃ C : ℝ, ∀ {ρ : ℝ} {φ : ℝ → Y → ℍ[ℝ]} {Λ : ℝ → Y → ℝ}, C ≤ ρ →
      Continuous (fun p : ℝ × Y => φ p.1 p.2) → (∀ t y, |Λ t y| ≤ L * ρ) →
      (∀ t, ∀ y ∈ N.core, ‖φ t y - (ρ * √(2 * κ)) • N.vacuum y‖ ≤ 1) → ∀ f : ℝ → Y → ℝ,
        IsTestField {p | p.2 ∈ N.core} f → pathMean e (fun t y => Λ t y * f t y) ^ 2 ≤
          C * ((∑ i, pathMean e (fun t y => VortexSurface.pathDeriv e f t y (unit i)) ^ 2) +
            pathMean e (fun t y => ‖φ t y‖ * f t y) ^ 2) := by
  obtain ⟨C, hC⟩ := N.isCompact_core.exists_bound_of_continuousOn (f := fun y => ‖N.vacuum y‖⁻¹)
    fun y hy => by
      obtain ⟨-, h1, h2, -⟩ := N.eventually_vacuum.self_of_nhdsSet y hy
      exact (h1.continuousAt.norm.inv₀ (norm_ne_zero_iff.2 h2)).continuousWithinAt
  obtain ⟨s, hs⟩ : ∃ s, s = √(2 * κ) := ⟨_, rfl⟩
  have hs0 : 0 < s := hs ▸ by positivity
  obtain ⟨C', hC'⟩ := exists_pathMean_mul_sq_le_of_hasMass he 1 (L := max L (|C| / s))
    (by positivity)
  refine ⟨max 1 C', fun {ρ φ Λ} hρ hφ hΛ hN f hf => ?_⟩
  obtain ⟨hρ0, hρ1⟩ := max_le_iff.1 hρ
  refine (hC' hρ1 (φ' := fun _ _ => (ρ : ℍ[ℝ])) (fun f hf => ?_) hφ (fun t y hy => ⟨(hΛ t y).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)), ?_⟩) f hf).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  · have h1 : pathMean e (fun t y => ‖(ρ : ℍ[ℝ])‖ * f t y) ^ 2 = ρ ^ 2 * pathMean e f ^ 2 := by
      simp only [pathMean_sq, norm_mul, mul_pow, MeasureTheory.integral_const_mul,
        Quaternion.norm_coe, Real.norm_eq_abs, sq_abs]
    rw [h1, one_mul]
    exact le_add_of_nonneg_left (by positivity)
  · have h1 : ρ * s * ‖N.vacuum y‖ ≤ ‖φ t y‖ + 1 := by
      have h2 := hN t y hy
      rw [← Real.norm_of_nonneg (by positivity : 0 ≤ ρ * s), ← norm_smul, hs]
      exact (norm_le_norm_add_norm_sub _ _).trans (by gcongr)
    have h2 : 1 ≤ |C| * ‖N.vacuum y‖ := by
      rw [← div_le_iff₀ (norm_pos_iff.2 (N.eventually_vacuum.self_of_nhdsSet y hy).2.2.1), one_div]
      exact (le_abs_self _).trans ((hC y hy).trans (le_abs_self C))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    rw [Quaternion.norm_coe, Real.norm_of_nonneg (by linarith), div_mul_eq_mul_div,
      le_div_iff₀ hs0]
    have h3 := mul_le_mul_of_nonneg_left h1 (abs_nonneg C)
    have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ ρ * s)
    linarith

variable [Finite J] [Finite ι]

/-- **Functions are not concentrated near the zeros of the start** of a surface: the local scale
bounds their mass. -/
theorem StillSet.HasSurface.exists_pathMean_localScale_le
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    (h : N.HasSurface v μ T k m m' ν V Z a a' σ₀) (hN : N.IsSlow 1) {κ : ℝ} (hκ : 0 < κ) {f : ℂ → ℝ}
    (hf : IsProfile κ f) {l ε : ℝ} (hl : 4 ≤ l) (hε : 4 * ε ≤ √(2 * κ)) :
    ∃ S₀ ε' : ℝ, 0 < ε' ∧ ∀ S, S₀ ≤ S → ∃ r₀ > 0, ∀ {r : ℝ} {σ P B : ℝ → Y → ℍ[ℝ]}, 0 < r →
      r ≤ r₀ → IsNormalSection he u v
        (simpleRegion T k m m' (S + l) r (1 / 2) \ {p | p.2 ∈ interior N.carrier}) σ P B →
      ∀ M : ℝ, ∃ K ρ₀ : ℝ, ∀ (ρ : ℝ) (w : ℝ → Y → Fin 3 → ℝ) (A φ : ℝ → Y → ℍ[ℝ]), ρ₀ ≤ ρ →
        N.IsPerturbation v μ κ ρ 1 0 w →
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ (fun p : ℝ × Y => w p.1 p.2) →
        (∀ t y i, ‖VortexSurface.pathDeriv e w t y (unit i)‖ ≤ M * ρ ^ 2) →
        IsSurfaceStart N v μ T k m m' ν κ ρ S l r 1 ε ε' M f σ P B a a' A φ →
        ∀ b : ℝ → Y → ℝ, IsTestField univ b →
          pathMean e (fun t y => localScale w (ρ ^ 2) t y * b t y) ^ 2 ≤
            K * ((∑ i, pathMean e (fun t y => VortexSurface.pathDeriv e b t y (unit i)) ^ 2) +
              pathMean e (fun t y => ‖φ t y‖ * b t y) ^ 2) := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite J
  have hv := h.isSteady_field.toHasBoundedDerivs
  have hv₀ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (v 0) :=
    hv.contMDiff.comp (contMDiff_const.prodMk contMDiff_id (f := fun _ : Y => (0 : ℝ)))
  have hv1 := h.dotProduct_self 0
  obtain ⟨S₁, hS₁⟩ := h.toIsSurfaceSection.exists_isSheets fun i =>
    (h.disjoint_domain i).mono_left subset_union_left
  have hk (i : ι) (hi : 1 < k i) : 1 < m i ∧ 1 < m' i :=
    ⟨((hS₁ i).2.2 hi).1, ((hS₁ i).2.2 hi).2.1⟩
  obtain ⟨K₁, ρ₁, hK₁, h1⟩ := h.exists_localScale_le hN hκ hu0
  obtain ⟨ε', S₀, hε', h2⟩ := exists_pathMean_mul_sq_le_of_isTubeStart (he := he) hu hu0 hv₀ hv1 hκ
    (fun i => h.isAdapted i 0) (fun i hi => (hk i hi).1) h.rotation_eq (fun i => (hS₁ i).1)
      (fun i => (hS₁ i).2.1) hK₁
  refine ⟨max 1 S₀, ε', hε', fun S hS => ?_⟩
  obtain ⟨hS0, hS1⟩ := max_le_iff.1 hS
  obtain ⟨⟨r₀, hr₀⟩, hr₁⟩ := Finite.exists_ge fun i : ι =>
    (⟨(T i).radius / 8, div_pos (T i).radius_pos (by norm_num)⟩ : Ioi (0 : ℝ))
  refine ⟨r₀, hr₀, fun {r σ P B} hr hrr hσ M => ?_⟩
  have hrT (i : ι) : 4 * r < (T i).radius := by
    have h6 : r₀ ≤ (T i).radius / 8 := hr₁ i
    linarith
  obtain ⟨C₂, h2⟩ := h2 M
  obtain ⟨M', D, η, η', hη, -, hη1, hη0, hηc, hηj⟩ := h.exists_partition
  obtain ⟨K₂, χ, hK₂, hχ1, hχ, hχ0, hχη, hχi⟩ :=
    exists_cutoffs he hk (S := S) (by linarith) hr hrT hη hη1
  have key (j : Option (ι × Fin 3) ⊕ Option J) : ∃ K ρ₀ : ℝ,
      ∀ (ρ : ℝ) (w : ℝ → Y → Fin 3 → ℝ) (A φ : ℝ → Y → ℍ[ℝ]), ρ₀ ≤ ρ →
        N.IsPerturbation v μ κ ρ 1 0 w →
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ (fun p : ℝ × Y => w p.1 p.2) →
        (∀ t y i, ‖VortexSurface.pathDeriv e w t y (unit i)‖ ≤ M * ρ ^ 2) →
        IsSurfaceStart N v μ T k m m' ν κ ρ S l r 1 ε ε' M f σ P B a a' A φ →
        ∀ b : ℝ → Y → ℝ, IsTestField (tsupport fun p : ℝ × Y => χ j p.1 p.2) b →
          pathMean e (fun t y => localScale w (ρ ^ 2) t y * b t y) ^ 2 ≤
            K * ((∑ i, pathMean e (fun t y => VortexSurface.pathDeriv e b t y (unit i)) ^ 2) +
              pathMean e (fun t y => ‖φ t y‖ * b t y) ^ 2) := by
    have hΛ (ρ : ℝ) (w : ℝ → Y → Fin 3 → ℝ) (hρ : ρ₁ ≤ ρ) (hρ1 : 1 ≤ ρ)
        (hw : N.IsPerturbation v μ κ ρ 1 0 w) (t : ℝ) (y : Y) :
        |localScale w (ρ ^ 2) t y| ≤ K₁ * ρ := by
      rw [abs_of_pos (localScale_pos (pow_pos (by linarith) 2))]
      exact (h1 ρ w hρ hw).1 t y
    rcases j with (_ | ⟨i, n⟩) | (_ | j)
    · obtain ⟨K₃, ρ₃, h7⟩ := hσ.exists_hasMass hu hu0 hv.contMDiff hv.exists_norm_le
        h.dotProduct_self hf hκ
      obtain ⟨c, hc, hcμ⟩ := h.exists_pos
      obtain ⟨C, hC⟩ := exists_pathMean_mul_sq_le_of_hasMass he K₃
        (L := max K₁ (√c)⁻¹) (by positivity)
      obtain ⟨ρ₀, hρ₀⟩ := Finset.exists_le ({1, ρ₁, ρ₃, C} : Finset ℝ)
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hρ₀
      obtain ⟨hρ0, hρ1, hρ3, hρC⟩ := hρ₀
      refine ⟨C, ρ₀, fun ρ w A φ hρ hw _ _ hφ b hb => hC (hρC.trans hρ) (h7 ρ (hρ3.trans hρ))
        hφ.contMDiff_spinor.continuous (fun t y hp => ⟨(hΛ ρ w (hρ1.trans hρ) (hρ0.trans hρ) hw t
          y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)), ?_⟩) b
            ⟨hb.1, hb.2.1, hb.2.2.trans fun p hp => ⟨?_, ?_⟩⟩⟩
      · have h8 := (hφ.norm_sub_le (t, y) hp.1 hp.2).2
        have h9 : √c * ‖vortexSpinor κ f ρ σ B t y‖ ≤ ‖φ t y‖ + 1 := by
          refine (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hcμ t y)) (norm_nonneg _)).trans ?_
          rw [← Real.norm_of_nonneg (Real.sqrt_nonneg (μ t y)), ← norm_smul]
          exact (norm_le_norm_add_norm_sub _ _).trans (by gcongr)
        refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
        rwa [inv_mul_eq_div, le_div_iff₀' (Real.sqrt_pos.2 hc)]
      · obtain ⟨h8, -⟩ := hχ0 hp
        exact fun i => ⟨(h8 i).1, fun hi hs => (h8 i).2.1 hi (by linarith), fun hi hs =>
          (h8 i).2.2 hi (by linarith)⟩
      · exact fun h8 => disjoint_left.1 hη0 (hχ0 hp).2 (interior_subset h8)
    · refine ⟨C₂, max (max 1 ρ₁) C₂, fun ρ w A φ hρ hw _ _ hφ b hb => ?_⟩
      obtain ⟨⟨hρ0, hρ1⟩, hρ2⟩ := (max_le_iff.trans (and_congr_left' max_le_iff)).1 hρ
      refine h2 hρ2 hS1 hr hrT hφ.toIsTubeStart (hΛ ρ w hρ1 hρ0 hw) i b ?_
      fin_cases n
      · exact .inl ⟨hb.1, hb.2.1, hb.2.2.trans ((hχi i).1.trans fun q hq => ⟨hq.1, by
          linarith [hq.2.1], hq.2.2⟩)⟩
      · exact .inr (.inl ⟨hb.1, hb.2.1, hb.2.2.trans (hχi i).2.1⟩)
      · exact .inr (.inr ⟨hb.1, hb.2.1, hb.2.2.trans (hχi i).2.2⟩)
    · obtain ⟨C, hC⟩ := N.exists_pathMean_mul_sq_le_of_core hκ hK₁
      refine ⟨C, max (max 1 ρ₁) C, fun ρ w A φ hρ hw _ _ hφ b hb => ?_⟩
      obtain ⟨⟨hρ0, hρ1⟩, hρ2⟩ := (max_le_iff.trans (and_congr_left' max_le_iff)).1 hρ
      exact hC hρ2 hφ.contMDiff_spinor.continuous (hΛ ρ w hρ1 hρ0 hw)
        (fun t y hy => (hφ.norm_sub_vacuum_le t y hy).2) b ⟨hb.1, hb.2.1,
          hb.2.2.trans ((hχη none).trans fun p hp =>
            show p.2 ∈ N.core from interior_subset (hηc hp))⟩
    · have hηD : tsupport (η (some (some j))) ⊆ (N.chart j).toFun '' (N.chart j).region := by
        obtain ⟨-, h7, -, -, h8, h9⟩ := hηj j
        intro y hy
        refine image_mono h7 (h9 (subset_tsupport _ ?_))
        rw [Function.mem_support, h8.self_of_nhdsSet y hy]
        exact one_ne_zero
      have hF := (N.chart j).isFlatLine.isFlatRegion
      have hD : (N.chart j).region ⊆ (N.chart j).source :=
        subset_closure.trans (N.chart j).closure_subset
      obtain ⟨C, hC⟩ := exists_pathMean_mul_sq_le_of_isNearSlices he
        ⟨(N.chart j).isOpen_region, hF.contMDiffOn.mono hD, hF.dotProduct_line, hF.dotProduct_plane,
          hF.dotProduct_eq_zero, fun p hp => hF.mfderiv_apply p (hD hp)⟩
        ((N.chart j).isFlatLine.injOn.mono hD) (isClosed_tsupport _) hηD hκ (max K₁ (2 * M))
      obtain ⟨ρ₂, hρ₂⟩ := exists_le_localScale Y C
      refine ⟨C, max (max 1 ρ₁) ρ₂, fun ρ w A φ hρ hw hw' hwM hφ b hb => ?_⟩
      obtain ⟨⟨hρ0, hρ1⟩, hρ2⟩ := (max_le_iff.trans (and_congr_left' max_le_iff)).1 hρ
      obtain ⟨g, hg⟩ := hφ.exists_isNearSlices j
      refine hC hε hg hφ.contMDiff_spinor.continuous (contMDiff_localScale (by positivity) hw')
        (fun t y => ⟨hρ₂ ρ hρ2 w t y, fun i => ?_⟩) (fun t p hp => ?_) b
          ⟨hb.1, hb.2.1, hb.2.2.trans (hχη (some j))⟩
      · exact (abs_pathDeriv_localScale_le (by positivity) hw' (hwM t y i)).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
      · exact ((h1 ρ w hρ1 hw).2.2 j t p (subset_closure hp)).1.trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  choose K ρ₂ hK using key
  obtain ⟨K₃, hK₃⟩ := Finite.exists_le K
  obtain ⟨ρ₃, hρ₃⟩ := Finite.exists_le ρ₂
  obtain ⟨C, hC⟩ := exists_pathMean_mul_sq_le_of_cover he (Option (ι × Fin 3) ⊕ Option J)
    (hK₂.trans (le_max_left K₂ K₃))
  obtain ⟨ρ₄, hρ₄⟩ := exists_le_localScale Y C
  obtain ⟨ρ₅, hρ₅⟩ := Finset.exists_le ({1, ρ₃, ρ₄} : Finset ℝ)
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hρ₅
  obtain ⟨hρ1, hρ3, hρ4⟩ := hρ₅
  refine ⟨C, ρ₅, fun ρ w A φ hρ hw hw' hwM hφ => hC _ _ χ ?_ hφ.contMDiff_spinor.continuous.norm
    (fun j => (hχ j).1) (fun t y => ⟨hρ₄ ρ (hρ4.trans hρ) w t y, hχ1 t y, fun j =>
      ⟨((hχ j).2 t y).1.trans (le_max_left _ _), fun i => (((hχ j).2 t y).2 i).trans
        (le_max_left _ _)⟩⟩) fun j b hb => ?_⟩
  · exact (contMDiff_localScale (pow_pos (by linarith) 2) hw').continuous
  · exact (hK j ρ w A φ ((hρ₃ j).trans (hρ3.trans hρ)) hw hw' hwM hφ b hb).trans
      (mul_le_mul_of_nonneg_right ((hK₃ j).trans (le_max_right _ _)) (by positivity))

end SeibergWitten.VortexEnd
