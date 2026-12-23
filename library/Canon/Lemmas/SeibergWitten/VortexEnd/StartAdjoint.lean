/-
The formal adjoint of the linearised Seiberg-Witten equations at an approximate solution.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.StartCut
import Canon.Lemmas.SeibergWitten.VortexEnd.StartSpinor
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveAdjoint
import Canon.Lemmas.SeibergWitten.VortexSurface.SectionRegion

/-!
# The adjoint equation at the start of a current

If the linearised equation of a current can be solved where it is simple, then the formal adjoint of
the Seiberg-Witten equations, linearised at an approximate solution near the current, is injective
with a uniform bound.

## Main result

* `SeibergWitten.VortexEnd.exists_pathMean_le_of_isStart`
-/

open FurtherProofs.MonopoleKnot
open SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

/-- The real inequalities. -/
private theorem le_of_cut {K L l x y b c w X Z D : ℝ} (hL : 2 ≤ L)
    (hl : 8 * (|K| * (1 + L)) + 4 ≤ l) (hx : 0 ≤ x) (hy : 0 ≤ y) (hb0 : 0 ≤ b) (hb : b ≤ y)
    (h1 : c ≤ K * (b + x / l) + 1 / (8 * (1 + L)) * (x + y))
    (h2 : D ≤ K * x / l + 1 / (8 * (1 + L)) * (x + y)) (h3 : w ≤ L * Z)
    (h4 : Z ≤ X + 1 / (8 * L) * w) (h5 : X ≤ D + y) (h6 : x ≤ c + w) :
    x ≤ 2 * (|K| + L + 1) * y := by
  have hl0 : 0 < l := by linarith [mul_nonneg (abs_nonneg K) (by linarith : 0 ≤ 1 + L)]
  have hx' : 0 ≤ x / l := div_nonneg hx hl0.le
  have k1 : |K| * (x / l) + L * (|K| * (x / l)) ≤ x / 8 := by
    rw [show |K| * (x / l) + L * (|K| * (x / l)) = |K| * (1 + L) * x / l by ring,
      div_le_div_iff₀ hl0 (by norm_num)]
    linarith [mul_le_mul_of_nonneg_left hl hx]
  have k2 : 1 / (8 * (1 + L)) * (x + y) + L * (1 / (8 * (1 + L)) * (x + y)) = (x + y) / 8 := by
    field_simp
  have k3 : L * (1 / (8 * L) * w) = w / 8 := by field_simp
  have k4 := mul_le_mul_of_nonneg_right (le_abs_self K) (add_nonneg hb0 hx')
  have k5 := mul_le_mul_of_nonneg_left hb (abs_nonneg K)
  have k6 : D ≤ |K| * (x / l) + 1 / (8 * (1 + L)) * (x + y) := by
    rw [mul_div_assoc] at h2
    linarith [mul_le_mul_of_nonneg_right (le_abs_self K) hx']
  have k7 := mul_le_mul_of_nonneg_left ((h4.trans (add_le_add_left h5 _)).trans
    (add_le_add_left (add_le_add_left k6 _) _)) (by linarith : 0 ≤ L)
  have k8 : 0 ≤ 1 / (8 * (1 + L)) * (x + y) := by positivity
  have k9 : 0 ≤ |K| * (x / l) := by positivity
  have k10 := mul_nonneg (abs_nonneg K) hy
  have k11 := mul_nonneg (by linarith : 0 ≤ L) hy
  linarith

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b₀ : Y → Fin 3 → ℝ} {ι : Type*}
  {T : ι → LinearTube e} {k m m' : ι → ℕ} {ν : ι → ℝ} {κ S₀ : ℝ} {f : ℂ → ℝ}
  {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  (hκ : 0 < κ) (hf : IsProfile κ f) (hT : ∀ i, (T i).IsAdapted he u v b₀)
  (hTd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
  (hk : ∀ i, 1 < k i → 1 < m i ∧ 1 < m' i)
  (hν : ∀ i, 1 < m i ∨ 1 < m' i → Irrational (ν i * (T i).period / (2 * Real.pi)) ∧
    ∀ t, (T i).rotation t = ν i ∧ (T i).shear t = 0)
  (ha : ∀ i, 1 < m i → IsSheets (T i).period (-ν i * (T i).period) S₀ (a i))
  (ha' : ∀ i, 1 < m' i → IsSheets (T i).period (ν i * (T i).period) S₀ (a' i))

include hu hu0 hv hv1 hκ hf

/-- **The adjoint estimate where the current is simple**, at the explicit fields. -/
theorem IsNormalTube.exists_pathMean_le {S l r d K : ℝ} {σ P B : ℝ → Y → ℍ[ℝ]}
    {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} (hl : 1 ≤ l)
    (h : IsNormalTube he u v T k m m' ν a a' S l r d σ P B foot R)
    (hs : IsSolvable he u (fun _ => v) σ P B d foot
      (curveRegion σ d foot (simpleRegion T k m m' (S + l) r (1 / 2)))
      (curveRegion σ d foot (simpleRegion T k m m' (S + 2 * l - 1) r (1 / 2))) K (1 / 4)) :
    ∃ ρ₀ : ℝ, ∀ ρ, ρ₀ ≤ ρ → ∀ U : ℝ → Y → SpinorPair,
      IsTestField (curveRegion σ d foot (simpleRegion T k m m' (S + l) r (1 / 2))) U →
        pathMean e U ≤ 2 * (|K| + 1) * pathMean e (pathHessian he u (-1)
          (vortexForm he u (fun _ => v) f ρ P σ) (vortexSpinor κ f ρ σ B) U) := by
  have hσ : IsNormalSection he u (fun _ => v)
      (curveRegion σ d foot (simpleRegion T k m m' (S + 2 * l - 1) r (1 / 2))) σ P B := by
    refine h.isNormalSection.of_forall_norm_lt (contMDiff_direction he u hu hu0)
      (fun y => dotProduct_direction_self he u (hu0 y)) (hv.comp contMDiff_snd)
      (exists_norm_pathDerivs_const_le he hv) h.isRetraction.pos fun p (hp : _ → _) hd => ?_
    have h1 := (h.mem_simpleRegion p (2 * l - 1) hd ⟨by linarith, le_rfl⟩).2
      (by rw [← add_sub_assoc]; exact hp hd)
    rwa [← add_sub_assoc, sub_add_cancel] at h1
  have hs' : IsSolvable he u (fun _ => v) σ P B d foot
      (curveRegion σ d foot (simpleRegion T k m m' (S + l) r (1 / 2)))
      (curveRegion σ d foot (simpleRegion T k m m' (S + 2 * l - 1) r (1 / 2))) |K| (1 / 4) := by
    simpa only [VortexSurface.IsSolvable, sq_abs] using hs
  have hl' : simpleRegion T k m m' (S + l) r (1 / 2) ⊆
      simpleRegion T k m m' (S + 2 * l - 1) r (1 / 2) := fun p hp i =>
    ⟨(hp i).1, fun h1 h2 => (hp i).2.1 h1 (by linarith), fun h1 h2 => (hp i).2.2 h1 (by linarith)⟩
  have hZ (Z : Set (ℝ × Y)) (p q : ℝ × Y) (hp : ‖σ p.1 p.2‖ < d) (_ : ‖σ q.1 q.2‖ < d)
      (hpq : foot p = foot q) (h1 : p ∈ curveRegion σ d foot Z) : q ∈ curveRegion σ d foot Z :=
    fun _ => hpq ▸ h1 hp
  exact hs'.exists_pathMean_le hu hu0 (hv.comp contMDiff_snd)
    (exists_norm_pathDerivs_const_le he hv) (fun _ => hv1) hσ h.isRetraction h.exists_norm_le (hZ _)
    hf hκ (fun p (hp : _ → _) hd => hl' (hp hd)) (hZ _) (abs_nonneg K)

include hT hTd hk hν ha ha'

/-- **The adjoint estimate at the start of a current.** -/
theorem exists_pathMean_le_of_isStart [Finite ι] (K : ℝ) : ∃ K' l₀ S₁ ε : ℝ, 0 < ε ∧
    ∀ {S l r d : ℝ} {σ P B : ℝ → Y → ℍ[ℝ]} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]},
      S₁ ≤ S → l₀ ≤ l → IsNormalTube he u v T k m m' ν a a' S l r d σ P B foot R →
      IsSolvable he u (fun _ => v) σ P B d foot
        (curveRegion σ d foot (simpleRegion T k m m' (S + l) r (1 / 2)))
        (curveRegion σ d foot (simpleRegion T k m m' (S + 2 * l - 1) r (1 / 2))) K (1 / 4) →
      ∀ M : ℝ, ∃ δ ρ₀ : ℝ, 0 < δ ∧ ∀ (ρ : ℝ) (A φ : ℝ → Y → ℍ[ℝ]), ρ₀ ≤ ρ →
        IsStart he u v T k m m' ν κ ρ S (2 * l) r δ ε M f σ P B a a' A φ →
          ∀ U : ℝ → Y → SpinorPair, IsTestField Set.univ U →
            pathMean e U ≤ K' * pathMean e (pathHessian he u (-1) A φ U) := by
  obtain ⟨K₀, S₁, ε, hε, hcut⟩ :=
    exists_cut_of_isStart (f := f) hu hu0 hv hv1 hκ hf hT hTd hk hν ha ha'
  obtain ⟨L, hL⟩ : ∃ L, L = 2 * (|K| + 1) := ⟨_, rfl⟩
  have hL0 : 2 ≤ L := by linarith [abs_nonneg K]
  refine ⟨2 * (|K₀| + L + 1), 8 * (|K₀| * (1 + L)) + 4, S₁, ε, hε,
    fun {S l r d σ P B foot R} hS hl h hs M => ?_⟩
  have hl4 : 4 ≤ l := le_trans (le_add_of_nonneg_left (by positivity)) hl
  obtain ⟨β, hβ, hβ01, -, hβ1, hβ2, hcut⟩ := hcut hS hl4 h
  obtain ⟨δ, ρ₀, hδ, hcut⟩ := hcut M (1 / (8 * (1 + L))) (by positivity)
  obtain ⟨ρ₁, hA⟩ := h.exists_pathMean_le hu hu0 hv hv1 hκ hf (by linarith) hs
  refine ⟨min δ (1 / (16 * L)), max ρ₀ ρ₁, lt_min hδ (by positivity), fun ρ A φ hρ hst U hU => ?_⟩
  obtain ⟨h1, h2⟩ :=
    hcut ρ A φ ((le_max_left _ _).trans hρ) (hst.mono (min_le_left _ _) le_rfl) U hU
  have h3 := hA ρ ((le_max_right _ _).trans hρ) _ (hU.smul_of_tsupport hβ hβ1)
  have hV := hU.pathHessian (he := he) hu hu0 hst.contMDiff_form hst.contMDiff_spinor (-1)
  have hW : IsTestField Set.univ fun t y => β t y • U t y :=
    hU.smul_of_tsupport hβ (Set.subset_univ _)
  have hW' := hW.pathHessian (he := he) hu hu0 hst.contMDiff_form hst.contMDiff_spinor (-1)
  have hβV : IsTestField Set.univ fun t y => β t y • pathHessian he u (-1) A φ U t y :=
    hV.smul_of_tsupport hβ (Set.subset_univ _)
  -- the explicit fields are near the start
  have h4 : pathMean e (pathHessian he u (-1) (vortexForm he u (fun _ => v) f ρ P σ)
      (vortexSpinor κ f ρ σ B) fun t y => β t y • U t y) ≤
        1 * pathMean e (pathHessian he u (-1) A φ fun t y => β t y • U t y) +
          1 / (8 * L) * pathMean e fun t y => β t y • U t y := by
    refine hW'.pathMean_le_add he hW zero_le_one (by positivity) fun t y => ?_
    rw [pathHessian_eq_add A φ, one_mul]
    refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
    refine (norm_fieldTerm_le (.inr rfl) (dotProduct_direction_self he u (hu0 y)) _ _ _).trans ?_
    obtain h4 | h4 := eq_or_ne (β t y) 0
    · simp [h4]
    · have h5 := hβ2 (subset_tsupport _ (show (t, y) ∈ _ from h4))
      obtain ⟨h6, h7⟩ := hst.norm_sub_le (t, y) fun i => ⟨(h5 i).1,
        fun h1 h2 => (h5 i).2.1 h1 (by linarith), fun h1 h2 => (h5 i).2.2 h1 (by linarith)⟩
      have h8 := min_le_right δ (1 / (16 * L))
      have h9 : 1 / (8 * L) = 1 / (16 * L) + 1 / (16 * L) := by field_simp; norm_num
      rw [norm_sub_rev] at h6 h7
      exact mul_le_mul_of_nonneg_right (by rw [h9]; linarith) (norm_nonneg _)
  have h5 : pathMean e (pathHessian he u (-1) A φ fun t y => β t y • U t y) ≤
      1 * pathMean e (fun t y => pathHessian he u (-1) A φ (fun s z => β s z • U s z) t y -
        β t y • pathHessian he u (-1) A φ U t y) +
          1 * pathMean e (pathHessian he u (-1) A φ U) := by
    refine (hW'.sub hβV).pathMean_le_add he hV zero_le_one zero_le_one fun t y => ?_
    rw [one_mul, one_mul]
    refine (norm_le_norm_sub_add _ (β t y • pathHessian he u (-1) A φ U t y)).trans
      (add_le_add_right ?_ _)
    rw [norm_smul, Real.norm_of_nonneg (hβ01 t y).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hβ01 t y).2
  have h6 : pathMean e U ≤ 1 * pathMean e (fun t y => U t y - β t y • U t y) +
      1 * pathMean e fun t y => β t y • U t y := by
    refine (hU.sub hW).pathMean_le_add he hW zero_le_one zero_le_one fun t y => ?_
    rw [one_mul, one_mul]
    exact norm_le_norm_sub_add _ _
  have h7 : pathMean e (fun t y => {t | β t y ≠ 1}.indicator (pathHessian he u (-1) A φ U · y) t) ≤
      1 * pathMean e (pathHessian he u (-1) A φ U) := by
    refine pathMean_le_mul he zero_le_one hV fun t y => ?_
    rw [one_mul]
    exact norm_indicator_le_norm_self _ _
  rw [one_mul] at h4 h6 h7
  rw [one_mul, one_mul] at h5
  rw [one_mul] at h6
  exact le_of_cut hL0 hl (pathMean_nonneg _) (pathMean_nonneg _) (pathMean_nonneg _) h7 h1 h2
    (hL ▸ h3) h4 h5 h6

end SeibergWitten.VortexEnd
