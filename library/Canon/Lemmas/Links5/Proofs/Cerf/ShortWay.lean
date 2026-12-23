/-
The new core of a slide differs by a slide from the core which returns near the band.
-/
import Canon.Lemmas.Links5.Proofs.Cerf.MeridianBand
import Canon.Lemmas.Links5.Proofs.Cerf.PushTop
import Canon.Lemmas.Links5.Proofs.Cerf.Retime
import Canon.Lemmas.Links5.Proofs.Cerf.SameCores
import Canon.Lemmas.Links5.Proofs.Cerf.SlideWindow
import Canon.Lemmas.Links5.Proofs.Cerf.StraightBand
import Canon.Lemmas.Links5.Proofs.Cerf.TopArc
import Canon.Lemmas.Links5.Proofs.Cerf.TurnArc

/-!
# The new core and the short way

The new core of a slide chart runs round the core `j`.  Pushed close to the core `j`, it differs by
a slide of the proof from a core which returns near the band instead.

## Main results

* `Links5.Cerf.exists_isSlide_of_short`.
-/

open Set Filter Function Metric Manifold HandleCalculus.Cerf
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Links5.Cerf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]

/-- Framed directions of tubes whose derivatives are multiples of each other. -/
theorem isFramed_iff_of_smul {K K' : ℝ × ℂ → M} {t s A B : ℝ} (hA : 0 < A) (hB : B ≠ 0)
    (h1 : frameVec K' t = A • frameVec K s) (h2 : coreVec K' t = B • coreVec K s)
    {v : EuclideanSpace ℝ (Fin 4)} : IsFramed K' t v ↔ IsFramed K s v := by
  constructor
  · rintro ⟨a, b, ha, rfl⟩
    exact ⟨a * A, b * B, mul_pos ha hA, by rw [h1, h2]; module⟩
  · rintro ⟨a, b, ha, rfl⟩
    refine ⟨a / A, b / B, div_pos ha hA, ?_⟩
    rw [h1, h2, smul_smul, smul_smul, div_mul_cancel₀ _ hA.ne', div_mul_cancel₀ _ hB]

/-- Tubes about the same core which push it off to the same side have the same framed directions. -/
theorem isFramed_iff_of_core_eq {K K' : ℝ × ℂ → M}
    (hK : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) ∞ K)
    (hK' : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) ∞ K') {a b t : ℝ} (hab : a < b)
    (ht : t ∈ Icc a b)
    (h : ∀ s ∈ Icc a b, K' (s, 0) = K (s, 0) ∧ IsFramed K' s (frameVec K s))
    {v : EuclideanSpace ℝ (Fin 4)} : IsFramed K' t v ↔ IsFramed K t v := by
  have hc := coreVec_eq hK hK' hab ht fun s hs => (h s hs).1
  exact ⟨((h t ht).2.symm hc.symm).trans hc, (h t ht).2.trans hc.symm⟩

/-- The framed directions of the wide tube. -/
theorem isFramed_wideTube_iff {S : Set M} {T : ℝ × ℂ → M} {φ p : ℝ → ℝ} {η : ℝ}
    (hT : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) ∞ T)
    (hW : IsTubeSystem S fun _ : Fin 1 => wideTube T φ p η) (hφ : ContDiff ℝ ∞ φ)
    (hφ' : ∀ t, 0 < deriv φ t) (hp : ContDiff ℝ ∞ p) (hp' : ∀ r, 0 < deriv p r) (hp0 : p 0 = 0)
    {t : ℝ} {v : EuclideanSpace ℝ (Fin 4)} :
    IsFramed (wideTube T φ p η) t v ↔ IsFramed T (φ t) v := by
  have e0 : ∀ s : ℝ, wideTube T φ p η (t, (s : ℂ)) = T (φ t, (p s : ℂ)) := fun s =>
    congrArg (fun w : ℂ => T (φ t, w)) (Complex.ext rfl (by simp))
  refine isFramed_iff_of_smul (hp' 0) (hφ' t).ne' ?_ (coreVec_param hT (hW.contMDiff 0) hφ
    (fun t => congrArg (fun w : ℂ => T (φ t, w)) (Complex.ext hp0 (by simp))) t)
  have hT' : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 4) ∞ T := contMDiff_prod_iff.1 hT
  have hW' : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 4) ∞ (wideTube T φ p η) :=
    contMDiff_prod_iff.1 (hW.contMDiff 0)
  have h1 := mfderiv_curve (f := wideTube T φ p η) (γ := fun s : ℝ => ((t, (s : ℂ)) : ℝ × ℂ))
    (t := 0) (hW'.mdifferentiable (by simp) _)
    ((hasDerivAt_const _ _).prodMk (hasDerivAt_id (0 : ℝ)).ofReal_comp)
  have h2 := mfderiv_curve (f := T) (γ := fun s : ℝ => ((φ t, (p s : ℂ)) : ℝ × ℂ)) (t := 0)
    (hT'.mdifferentiable (by simp) _)
    ((hasDerivAt_const _ _).prodMk ((hp.differentiable (by simp) 0).hasDerivAt).ofReal_comp)
  have he : wideTube T φ p η ∘ (fun s : ℝ => ((t, (s : ℂ)) : ℝ × ℂ)) =
      T ∘ fun s : ℝ => ((φ t, (p s : ℂ)) : ℝ × ℂ) := funext e0
  rw [he] at h1
  have key : ∀ {K : ℝ × ℂ → M} {s : ℝ} {w : ℂ} (r : ℝ), w = 0 →
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 4) K (s, w) ((0 : ℝ), (r : ℂ)) : EuclideanSpace ℝ (Fin 4)) =
        r • frameVec K s := by
    rintro K s _ r rfl
    rw [frameVec, mfderiv_prod_eq,
      show (((0 : ℝ), (r : ℂ)) : ℝ × ℂ) = r • ((0 : ℝ), (1 : ℂ)) by simp]
    exact map_smul _ _ _
  have h3 := (key 1 Complex.ofReal_zero).symm.trans ((h1.symm.trans h2).trans
    (key _ (by rw [hp0, Complex.ofReal_zero])))
  rwa [one_smul] at h3

variable [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M] {h : M → ℝ} {m : ℕ}

/-- **The new core is pushed close to the core `j`**, whose tube gets the parameter of the wide
tube. -/
theorem exists_pushed_core (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) h x ≠ 0) {T U : Fin m → ℝ × ℂ → M}
    (hT : IsTubeSystem {x | h x = 0} T) (hU : IsTubeSystem {x | h x = 0} U) {i j : Fin m}
    (hij : i ≠ j)
    (hk : ∀ k, k ≠ i → ∀ t, U k (t, 0) = T k (t, 0) ∧ IsFramed (U k) t (frameVec (T k) t))
    {β : ℝ × ℝ × ℝ → M} {δ ζ : ℝ} (hS : IsSlideChart h T i j (U i) β δ) {φ p : ℝ → ℝ} {η : ℝ}
    (hW : IsWide h (T j) (U i) β δ ζ φ p η) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {a b : ℝ} (hab : a < b)
    (hba : b < a + 2 * π) {x : ℝ → ℝ} (hx : ContDiffOn ℝ ∞ x (Ioo a b))
    (hx' : ∀ t ∈ Ioo a b, 0 < deriv x t) (hxi : x '' Ioo a b = Ioo (-14) 14)
    (hi : ∀ t ∈ Ioo a b,
      U i (t, 0) = meridianMap (wideTube (T j) φ p η) (ε * (π / 2)) ε 1 1 (arcPoint (x t), 0) ∧
      IsFramed (U i) t (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 4)
        (meridianMap (wideTube (T j) φ p η) (ε * (π / 2)) ε 1 1) (arcPoint (x t), 0)
        (Complex.I, (0 : ℝ)))) :
    ∃ U' : Fin m → ℝ × ℂ → M, AreIsotopicTubes {x | h x = 0} U U' ∧
      (∀ k, k ≠ i → ∀ t, ∃ s, (k = j → s = φ t) ∧ U' k (t, 0) = T k (s, 0) ∧
        ∀ v, IsFramed (U' k) t v ↔ IsFramed (T k) s v) ∧
      (∀ t ∈ Icc b (a + 2 * π), U' i =ᶠ[𝓝 (t, 0)] U i) ∧
      ∀ t ∈ Ioo a b, U' i (t, 0) =
          meridianMap (wideTube (T j) φ p η) (ε * (π / 2)) ε 1 1 (⟨x t, topGraph (x t)⟩, 0) ∧
        IsFramed (U' i) t (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 4)
          (meridianMap (wideTube (T j) φ p η) (ε * (π / 2)) ε 1 1) (⟨x t, topGraph (x t)⟩, 0)
          (Complex.I, (0 : ℝ))) := by
  classical
  -- the tube `j` in the parameter of the wide tube
  let θ : Fin m → ℝ → ℝ := fun k => if k = j then φ else id
  have hθj : θ j = φ := if_pos rfl
  have hθk : ∀ k, k ≠ j → θ k = id := fun k hk => if_neg hk
  have hθ : ∀ k, ContDiff ℝ ∞ (θ k) := fun k => by
    by_cases h : k = j
    · rw [h, hθj]; exact hW.contDiff_angle
    · rw [hθk k h]; exact contDiff_id
  have hθ' : ∀ k t, 0 < deriv (θ k) t := fun k t => by
    by_cases h : k = j
    · rw [h, hθj]; exact hW.deriv_angle_pos t
    · rw [hθk k h, deriv_id]; exact one_pos
  have hθp : ∀ k t, θ k (t + 2 * π) = θ k t + 2 * π := fun k t => by
    by_cases h : k = j
    · rw [h, hθj]; exact hW.angle_add t
    · rw [hθk k h]; rfl
  have hret := areIsotopicTubes_retime hU hθ hθ' hθp
  have hU₁ := isTubeSystem_retime hU hθ hθ' hθp
  set U₁ : Fin m → ℝ × ℂ → M := fun k q => U k (θ k q.1, q.2)
  have hU₁i : U₁ i = U i := by
    funext q
    show U i (θ i q.1, q.2) = _
    rw [hθk i hij]
    rfl
  have hpm := strictMono_of_deriv_pos hW.deriv_dist_pos
  have hp0 : ∀ {r : ℝ}, 0 < r → 0 < p r := fun h0 => hW.dist_zero ▸ hpm h0
  obtain ⟨U', hU', hk', hout, hin⟩ := exists_areIsotopicTubes_of_top hh hreg hU₁ i hW.isTubeSystem
    hε hab hba hx hx' hxi (fun t ht => by rw [hU₁i]; exact hi t ht)
    (fun t z hz hz' e => by
      rw [hU₁i, meridianMap_wideTube] at e
      exact hS.ne_inner hT hij t _ ⟨(hp0 (one_pos.trans hz)).le, hW.dist_twenty ▸ hpm hz'⟩ e)
    (fun k hki t z hz _ e => by
      rw [meridianMap_wideTube, show U₁ k (t, 0) = T k (θ k t, 0) from (hk k hki _).1] at e
      have h1 := (hT.injective _ _ _ _ _ _ e).2.1
      exact (hp0 (one_pos.trans hz)).ne (Complex.ofReal_injective h1))
  refine ⟨U', hret.trans hU', fun k hki t => ⟨θ k t, fun hkj => by rw [hkj, hθj],
    (hk' k hki t).self_of_nhds.trans (hk k hki _).1, fun v => ?_⟩, fun t ht => ?_, hin⟩
  · have h1 := frameVec_param (hU.contMDiff k) (hθ k) t
    have h2 := coreVec_param (hU.contMDiff k) (hU₁.contMDiff k) (hθ k) (fun _ => rfl) t
    rw [isFramed_congr (hk' k hki t), isFramed_iff_of_smul one_pos (hθ' k t).ne'
      (h1.trans (one_smul ℝ _).symm) h2]
    exact isFramed_iff_of_core_eq (hT.contMDiff k) (hU.contMDiff k) (sub_one_lt (θ k t))
      (right_mem_Icc.2 (sub_one_lt _).le) fun s _ => hk k hki s
  · rw [← hU₁i]
    exact hout t ht

/-- The graph of `topGraph` between the window and the circle. -/
theorem topGraph_mem {x : ℝ} (h13 : 13 ≤ |x|) :
    topGraph x ∈ Icc (-3) √(400 - x ^ 2) := by
  have h1 : slideGraph x = -3 := by
    rw [slideGraph, Real.smoothTransition.zero_of_nonpos (by nlinarith [sq_abs x])]
    norm_num
  have h2 := Real.smoothTransition.nonneg ((x ^ 2 - 169) / 24)
  have h3 := Real.smoothTransition.le_one ((x ^ 2 - 169) / 24)
  have h4 := Real.sqrt_nonneg (400 - x ^ 2)
  rw [topGraph, h1]
  constructor <;> nlinarith

/-- The points of the plane between the window and the circle lie in the chart of the slide. -/
theorem norm_mk_topGraph {x : ℝ} (h13 : 13 ≤ |x|) (h14 : |x| < 14) :
    13 ≤ ‖(⟨x, topGraph x⟩ : ℂ)‖ ∧ ‖(⟨x, topGraph x⟩ : ℂ)‖ ≤ 20 ∧
      topGraph x ≤ 77 / 100 * ‖(⟨x, topGraph x⟩ : ℂ)‖ ∧
      (‖(⟨x, topGraph x⟩ : ℂ)‖ = 20 → 0 < topGraph x) := by
  obtain ⟨h1, h2⟩ := topGraph_mem h13
  have hx2 : 169 ≤ x ^ 2 := by nlinarith [sq_abs x]
  have hx3 : x ^ 2 < 196 := by nlinarith [sq_abs x, abs_nonneg x]
  have h3 : √(400 - x ^ 2) ^ 2 = 400 - x ^ 2 := Real.sq_sqrt (by linarith)
  have h4 : 3 ≤ √(400 - x ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  have hn := Complex.sq_norm (⟨x, topGraph x⟩ : ℂ)
  rw [Complex.normSq_mk] at hn
  have hn0 := norm_nonneg (⟨x, topGraph x⟩ : ℂ)
  have hy : topGraph x ^ 2 ≤ 400 - x ^ 2 := by nlinarith
  refine ⟨h13.trans (Complex.abs_re_le_norm (⟨x, topGraph x⟩ : ℂ)), by nlinarith, ?_, fun h => ?_⟩
  · by_contra! h
    nlinarith
  · rw [h] at hn
    by_contra! h'
    nlinarith

/-- **The new core differs by a slide from a core which returns near the band.** -/
theorem exists_isSlide_of_short (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) h x ≠ 0) {T U : Fin m → ℝ × ℂ → M}
    (hT : IsTubeSystem {x | h x = 0} T) (hU : IsTubeSystem {x | h x = 0} U) {i j : Fin m}
    (hij : i ≠ j)
    (hk : ∀ k, k ≠ i → ∀ t, U k (t, 0) = T k (t, 0) ∧ IsFramed (U k) t (frameVec (T k) t))
    {β : ℝ × ℝ × ℝ → M} {δ ζ : ℝ} (hS : IsSlideChart h T i j (U i) β δ) (hζ : 0 < ζ) (hζδ : ζ < δ) :
    ∃ T' : Fin m → ℝ × ℂ → M, IsTubeSystem {x | h x = 0} T' ∧
      (∀ k, k ≠ i → ∀ t, ∃ s, T' k (t, 0) = T k (s, 0) ∧ IsFramed (T' k) t (frameVec (T k) s)) ∧
      IsShortWay (T' i) (U i) (T j) β δ ζ ∧
      ∃ A B : Node M, Relation.EqvGen IsProofIsotopy ⟨h, m, T'⟩ A ∧ A.IsSlide B ∧
        Relation.EqvGen IsProofIsotopy B ⟨h, m, U⟩ := by
  obtain ⟨φ, p, η, hW⟩ := exists_isWide hh hreg hT hU hij hS hζ hζδ
  have hV : IsTubeSystem {x | h x = 0} fun _ : Fin 1 => U i :=
    ⟨fun _ => hU.contMDiff i, fun _ => hU.periodic i, fun _ => hU.mfderiv_injective i,
      fun _ _ s t w w' e => ⟨Subsingleton.elim _ _, (hU.injective i i s t w w' e).2⟩,
      fun _ => hU.mem i⟩
  obtain ⟨ε, hε, a, b, x, hab, hba, hx, hx', hxi, hi⟩ := exists_top_coordinate hh hreg hT hV hS hW
  obtain ⟨U', hUU', hk', hout, hin⟩ :=
    exists_pushed_core hh hreg hT hU hij hk hS hW hε hab hba hx hx' hxi hi
  have hU' : IsTubeSystem {x | h x = 0} U' := by
    obtain ⟨H, -, hH, -, rfl⟩ := id hUU'
    exact hH 1
  -- the window
  have hxm : StrictMonoOn x (Ioo a b) := strictMonoOn_of_deriv_pos (convex_Ioo a b) hx.continuousOn
    (by rwa [interior_Ioo])
  obtain ⟨t₀, ht₀, hx₀⟩ : (-13 : ℝ) ∈ x '' Ioo a b := by rw [hxi]; norm_num
  obtain ⟨t₁, ht₁, hx₁⟩ : (13 : ℝ) ∈ x '' Ioo a b := by rw [hxi]; norm_num
  have h01 : t₀ < t₁ := (hxm.lt_iff_lt ht₀ ht₁).1 (by rw [hx₀, hx₁]; norm_num)
  have hsub : Ioo t₀ t₁ ⊆ Ioo a b := Ioo_subset_Ioo ht₀.1.le ht₁.2.le
  have hxI : ∀ t ∈ Ioo t₀ t₁, |x t| < 13 := fun t ht => abs_lt.2
    ⟨hx₀ ▸ hxm ht₀ (hsub ht) ht.1, hx₁ ▸ hxm (hsub ht) ht₁ ht.2⟩
  have hx14 : ∀ t ∈ Ioo a b, |x t| < 14 := fun t ht => abs_lt.2
    (show x t ∈ Ioo (-14 : ℝ) 14 from hxi ▸ mem_image_of_mem x ht)
  have hW0 : ∀ t, wideTube (T j) φ p η (t, 0) = T j (φ t, 0) := fun t =>
    congrArg (fun w : ℂ => T j (φ t, w)) (Complex.ext hW.dist_zero (by simp))
  have h1 : ((1 : ℝ) : ℂ) = 1 := Complex.ofReal_one
  -- outside the window the core is far from the core `j`
  have hfar : ∀ t ∈ Ioo a b, 13 ≤ |x t| → ∀ s w, ‖w‖ ≤ 12 →
      U' i (t, 0) ≠ wideTube (T j) φ p η (s, w) := fun t ht h13 s w hw e => by
    rw [(hin t ht).1] at e
    have h2 := (hW.isTubeSystem.injective 0 0 _ _ _ _ e).2.1
    have h3 := (norm_mk_topGraph h13 (hx14 t ht)).1
    rw [← h2] at hw
    norm_num at hw
    linarith
  obtain ⟨T', hT', hk₁, hout', hin', A, B, hA, hAB, hB⟩ := exists_isSlide_of_window hh hreg hU' hij
    hW.isTubeSystem (fun t => by
      obtain ⟨s, hs, e, hf⟩ := hk' j hij.symm t
      rw [hs rfl] at e hf
      exact ⟨e.trans (hW0 t).symm, (isFramed_wideTube_iff (hT.contMDiff j) hW.isTubeSystem
        hW.contDiff_angle hW.deriv_angle_pos hW.contDiff_dist hW.deriv_dist_pos hW.dist_zero).2
        ((hf _).1 (isFramed_frameVec _ _))⟩) (a := ε * (π / 2)) hε one_pos
    (by linarith [ht₀.1, ht₁.2]) (hx.mono hsub) (fun t ht => hx' t (hsub ht))
    (fun y hy => by
      obtain ⟨t, ht, rfl⟩ : y ∈ x '' Ioo a b := by
        rw [hxi]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
      exact ⟨t, ⟨(hxm.lt_iff_lt ht₀ ht).1 (by rw [hx₀]; linarith [hy.1]),
        (hxm.lt_iff_lt ht ht₁).1 (by rw [hx₁]; linarith [hy.2])⟩, rfl⟩)
    (fun t ht => by
      have h2 := hin t (hsub ht)
      rw [topGraph_of_abs_le (hxI t ht).le] at h2
      rwa [h1])
    (fun t ht s w hw => by
      rw [mul_one] at hw
      rcases lt_or_ge t b with h2 | h2
      · have h3 : t ∈ Ioo a b := ⟨ht₁.1.trans_le ht.1, h2⟩
        exact hfar t h3 (le_abs.2 (.inl (hx₁ ▸ (hxm.le_iff_le ht₁ h3).2 ht.1))) s w hw
      rcases le_or_gt t (a + 2 * π) with h3 | h3
      · rw [(hout t ⟨h2, h3⟩).self_of_nhds]
        exact hW.ne t s w hw
      · have h4 : t - 2 * π ∈ Ioo a b := ⟨by linarith, by linarith [ht.2, ht₀.2]⟩
        have h5 := hU'.periodic i (t - 2 * π) 0
        rw [sub_add_cancel] at h5
        rw [h5]
        exact hfar _ h4 (le_abs.2 (.inr (by
          linarith [(hxm.le_iff_le h4 ht₀).2 (by linarith [ht.2])]))) s w hw)
    (fun k hki hkj t s w _ e => by
      obtain ⟨s', -, e', -⟩ := hk' k hki t
      exact hkj (hT.injective _ _ _ _ _ _ (e'.symm.trans e)).1)
  have hreg' : ∀ {K : Fin m → ℝ × ℂ → M}, IsTubeSystem {x | h x = 0} K →
      (⟨h, m, K⟩ : Node M).IsRegular := fun hK => ⟨hh, hreg, hK⟩
  refine ⟨T', hT', fun k hki t => ?_, fun t => ?_, A, B, hA, hAB, .trans _ _ _ hB (.rel _ _
    ⟨hreg' hU', hreg' hU, .inr (.inl (isTubeIsotopy_of_areIsotopicTubes rfl rfl (Equiv.refl _)
      (Equiv.refl _) hUU'.symm))⟩)⟩
  · obtain ⟨s, -, e, hf⟩ := hk' k hki t
    exact ⟨s, (hk₁ k hki t).1.trans e, (isFramed_iff_of_core_eq (hU'.contMDiff k) (hT'.contMDiff k)
      (sub_one_lt t) (right_mem_Icc.2 (sub_one_lt t).le) fun s _ => hk₁ k hki s).2
        ((hf _).2 (isFramed_frameVec _ _))⟩
  -- it suffices to look at one period
  obtain ⟨k, hk₀, -⟩ := existsUnique_add_zsmul_mem_Ioc Real.two_pi_pos t t₀
  obtain ⟨t, hk, rfl⟩ : ∃ t' ∈ Ioc t₀ (t₀ + 2 * π), t = t' + ((-k : ℤ) : ℝ) * (2 * π) :=
    ⟨_, hk₀, by rw [zsmul_eq_mul]; push_cast; ring⟩
  simp only [apply_add_int (hT'.periodic i), apply_add_int (hU.periodic i),
    isFramed_add_int (hT'.contMDiff i) (hT'.periodic i),
    isFramed_add_int (hU.contMDiff i) (hU.periodic i)]
  have hval : ∀ t ∈ Ioo a b, ∃ s : ℝ, U i (t, 0) = T j (s, ((5 / 6 : ℝ) : ℂ)) := fun t ht => by
    have e := (hi t ht).1
    rw [meridianMap_wideTube, norm_arcPoint (abs_le.1 (hx14 t ht).le), hW.dist_twenty] at e
    exact ⟨_, e⟩
  -- the points of the plane outside the circle of the new core
  have hband : ∀ t, ∀ z : ℂ, 9 / 5 < ‖z‖ → ‖z‖ ≤ 20 → z.im ≤ 77 / 100 * ‖z‖ →
      (‖z‖ = 20 → 0 < z.im) →
      T' i (t, 0) = meridianMap (wideTube (T j) φ p η) (ε * (π / 2)) ε 1 1 (z, 0) →
      IsFramed (T' i) t (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 4)
        (meridianMap (wideTube (T j) φ p η) (ε * (π / 2)) ε 1 1) (z, 0) (Complex.I, (0 : ℝ))) →
      ∃ u ∈ Ioc (1 / 2 - δ) (1 / 2), ∃ τ ∈ Ioo (-ζ) (1 + ζ), T' i (t, 0) = β (u, 1, τ) ∧
        ∃ v : ℝ × ℝ × ℝ, IsFramed (T' i) t (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 4) β (u, 1, τ) v) ∧
          (u = 1 / 2 ∧ 0 < v.1 ∨ u < 1 / 2 ∧ v.2.1 = 0) := by
    intro t z h1 h2 h3 h4 e hf
    obtain ⟨u, hu, τ, hτ, e', v, hv, h5⟩ := hW.exists_chart hh hreg hT hS hε h1 h2 h3 h4
    exact ⟨u, hu, τ, hτ, e.trans e', v, (congrArg (IsFramed (T' i) t) hv).mp hf, h5⟩
  have hkeep : ∀ t ∈ Icc t₁ (t₀ + 2 * π), ∀ {v}, IsFramed (T' i) t v ↔ IsFramed (U' i) t v :=
    fun t ht v => isFramed_iff_of_core_eq (hU'.contMDiff i) (hT'.contMDiff i)
      (by linarith [ht₀.1, ht₁.2]) ht hout'
  rcases lt_or_ge t t₁ with h2 | h2
  · obtain ⟨e, hf⟩ := hin' t ⟨hk.1, h2⟩
    rw [h1] at e hf
    have hx3 := hxI t ⟨hk.1, h2⟩
    have hn := Complex.sq_norm (⟨x t, -3⟩ : ℂ)
    rw [Complex.normSq_mk] at hn
    have hn0 := norm_nonneg (⟨x t, -3⟩ : ℂ)
    have hn1 : ‖(⟨x t, -3⟩ : ℂ)‖ < 20 := by nlinarith [sq_abs (x t), abs_nonneg (x t)]
    exact .inr ⟨hval t (hsub ⟨hk.1, h2⟩), hband t ⟨x t, -3⟩ (by nlinarith) hn1.le
      (by show -3 ≤ _; linarith) (fun h => absurd h hn1.ne) e hf⟩
  have hm : t ∈ Icc t₁ (t₀ + 2 * π) := ⟨h2, hk.2⟩
  rcases lt_or_ge t b with h3 | h3
  · have h4 : t ∈ Ioo a b := ⟨ht₁.1.trans_le h2, h3⟩
    have h13 : 13 ≤ |x t| := le_abs.2 (.inl (hx₁ ▸ (hxm.le_iff_le ht₁ h4).2 h2))
    obtain ⟨n1, n2, n3, n4⟩ := norm_mk_topGraph h13 (hx14 t h4)
    obtain ⟨e, hf⟩ := hin t h4
    exact .inr ⟨hval t h4, hband t _ (by linarith) n2 n3 n4 ((hout' t hm).1.trans e)
      ((hkeep t hm).2 hf)⟩
  rcases le_or_gt t (a + 2 * π) with h4 | h4
  · refine .inl ⟨(hout' t hm).1.trans (hout t ⟨h3, h4⟩).self_of_nhds, fun v hv => (hkeep t hm).2
      ((isFramed_congr (hout t ⟨h3, h4⟩)).2 hv), fun s e => ?_⟩
    obtain ⟨s', e'⟩ : ∃ s', T j (s, ((5 / 6 : ℝ) : ℂ)) = T j (φ s', ((5 / 6 : ℝ) : ℂ)) := by
      obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ioc Real.two_pi_pos s (φ 0)
      rw [← hW.angle_add, zero_add, zsmul_eq_mul] at hk
      obtain ⟨s', -, hs'⟩ := intermediate_value_Icc Real.two_pi_pos.le
        hW.contDiff_angle.continuous.continuousOn (Ioc_subset_Icc_self hk)
      exact ⟨s', by rw [hs', apply_add_int (hT.periodic j)]⟩
    rcases le_or_gt (-(77 / 100)) (Real.cos s') with h5 | h5
    · obtain ⟨τ, hτ, -, e2⟩ := hW.low s' h5 20 (by norm_num)
      rw [hW.dist_twenty, show (3 * (5 / 6) - 2 : ℝ) = 1 / 2 by norm_num] at e2
      exact ⟨τ, hτ, e.trans (e'.trans e2)⟩
    · obtain ⟨y, hy, e2⟩ := hW.exists_arcPoint hε h5
      rw [← hxi] at hy
      obtain ⟨t', ht', rfl⟩ := hy
      obtain ⟨k, hk⟩ := (hU.injective i i t t' 0 0
        (e.trans (e'.trans (e2.trans (hi t' ht').1.symm)))).2.2
      have h0 := eq_of_sub_eq_period hk (abs_lt.2 ⟨by linarith [ht'.2], by linarith [ht'.1]⟩)
      linarith [ht'.2]
  · have h5 : t - 2 * π ∈ Ioo a b := ⟨by linarith, by linarith [hk.2, ht₀.2]⟩
    have h13 : 13 ≤ |x (t - 2 * π)| := le_abs.2 (.inr (by
      linarith [(hxm.le_iff_le h5 ht₀).2 (by linarith [hk.2])]))
    obtain ⟨n1, n2, n3, n4⟩ := norm_mk_topGraph h13 (hx14 _ h5)
    obtain ⟨e, hf⟩ := hin _ h5
    obtain ⟨s, hs⟩ := hval _ h5
    rw [← hU'.periodic i, sub_add_cancel] at e
    rw [← hU.periodic i, sub_add_cancel] at hs
    replace hf := (isFramed_add_period (hU'.contMDiff i) (hU'.periodic i)).2 hf
    rw [sub_add_cancel] at hf
    exact .inr ⟨⟨s, hs⟩, hband t _ (by linarith) n2 n3 n4 ((hout' t hm).1.trans e)
      ((hkeep t hm).2 hf)⟩

end Links5.Cerf
