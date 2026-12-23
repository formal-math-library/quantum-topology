/-
Retractions onto the zeros of a section.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.Foot
import Canon.Lemmas.SeibergWitten.VortexSurface.NormalMap
import Canon.Lemmas.SeibergWitten.VortexSurface.Steady

/-!
# Retractions onto the zeros of a section

The zeros of a section `σ` of the line bundle `v σ = σ n` with uniformly transverse zeros are a
retract of the set where `σ` is small, along surfaces that are normal to them, with bounds for all
derivatives.

## Main definitions

* `SeibergWitten.VortexSurface.Ambient.IsFoot`: zeros that are reached along normal vectors.

## Main results

* `SeibergWitten.VortexSurface.IsTransverseSection.exists_isRetraction`: the retraction.
-/

open Manifold Metric Set Topology
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

open VortexLine

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {σ : ℝ → Y → ℍ[ℝ]} [CompactSpace Y]
  [T2Space Y]

/-- The point `q` is reached from the point `p` along the normal vector of `w`, which solves the
equation for the zeros of the section. -/
def Ambient.IsFoot {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (A : Ambient e V)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (v : ℝ → Y → Fin 3 → ℝ) (σ : ℝ → Y → ℍ[ℝ]) (p : ℝ × Y)
    (w : ℍ[ℝ]) (q : ℝ × Y) : Prop :=
  let P := alphaCLM (v p.1 p.2) (direction he u p.2)
  let x : ℝ × V := (p.1, A.emb p.2) + A.frame p.2 (normalCLM e σ p.1 p.2 (P w))
  q = (x.1, A.retract x.2) ∧ P (σ q.1 q.2) + (w - P w) = 0

/-- The retraction onto the zeros of a section moves points by a multiple of the section only, and
along the normal vectors. -/
theorem IsTransverseSection.exists_isRetraction_norm_le (hσ : IsTransverseSection he u v σ)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv : HasBoundedDerivs e v) (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (A : Ambient e V) :
    ∃ (d C : ℝ) (foot : ℝ × Y → ℝ × Y) (R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]), IsRetraction e σ d foot R ∧
      (∀ p, ‖σ p.1 p.2‖ < d →
        ‖((foot p).1, A.emb (foot p).2) - (p.1, A.emb p.2)‖ ≤ C * ‖σ p.1 p.2‖) ∧
      ∃ c > 0, ∀ p, ‖σ p.1 p.2‖ < d →
        (∃ w q, c * ‖w‖ ≤ ‖σ p.1 p.2‖ ∧ A.IsFoot he u v σ p w q) ∧
          ∀ w q, c * ‖w‖ ≤ d → A.IsFoot he u v σ p w q → foot p = q := by
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  obtain ⟨δ, hδ, hδA⟩ := (isCompact_range A.contMDiff_emb.continuous).exists_cthickening_subset_open
    A.isOpen_dom (range_subset_iff.2 A.emb_mem)
  obtain ⟨c, hc, hc'⟩ := hσ.exists_le
  set P : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ] := fun t y => alphaCLM (v t y) (direction he u y)
  have hP : HasBoundedDerivs e P :=
    (hv.prodMk he (hasBoundedDerivs_const he hn)).comp he contDiff_alphaCLM
  have hPb := hP.hasPathBound univ
  have hσb : HasPathBound e (fun _ => 1) σ univ := fun l =>
    (hσ.exists_norm_le l).imp fun C hC p _ => by simpa using hC p.1 p.2
  obtain ⟨hN, hNb⟩ := hasPathBound_normalCLM he hσ.contMDiff (fun _ => zero_le_one) hσb
  have hMb := HasPathBound.bilin he hN hP.contMDiff (.compL ℝ ℍ[ℝ] ℍ[ℝ] ℍ[ℝ])
    (fun _ => zero_le_one) (fun _ => zero_le_one) hNb hPb
  simp only [mul_one] at hMb
  have hPf (t : ℝ) (y : Y) : P t y (σ t y) = σ t y := alphaCLM_eq_self (hn1 y) (hσ.imQ_mul t y)
  have hPP (t : ℝ) (y : Y) (w : ℍ[ℝ]) : P t y (P t y w) = P t y w :=
    alphaCLM_eq_self (hn1 y) (imQ_mul_alphaCLM (hv1 t y) (hn1 y) w)
  have hi (t : ℝ) (y : Y) (h : ‖σ t y‖ < min c (min (c ^ 2) 1)) (w : ℍ[ℝ]) :
      min c (min (c ^ 2) 1) * ‖w‖ ≤
        ‖P t y (pathDeriv e σ t y ((normalCLM e σ t y ∘L P t y) w)) + (w - P t y w)‖ := by
    rw [ContinuousLinearMap.comp_apply, normalCLM_apply]
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg w)).trans
      (le_norm_normalVector (hv1 t y) (hn1 y) hc.le (hc' t y (h.trans_le (min_le_left _ _))) w)
  obtain ⟨d, C, F, hd, hC, hF, hFb, hF'⟩ := A.exists_foot he hσ.contMDiff hσb
    (M := fun t y => normalCLM e σ t y ∘L P t y) (hN.clm_comp hP.contMDiff) hMb hP.contMDiff hPb hδ
      hδA hPf hPP (by positivity) hi
  have hιr : ContDiffOn ℝ ∞ (fun x => A.emb (A.retract x)) A.dom :=
    contMDiffOn_iff_contDiffOn.1 (A.contMDiff_emb.comp_contMDiffOn A.contMDiffOn_retract)
  obtain ⟨C₁, hC₁, h1⟩ := A.exists_norm_comp_sub_le he hP.contMDiff hPb hδA
  obtain ⟨C₂, hC₂, h2⟩ := A.exists_norm_sub_le A.contDiffOn_coframe hδA
  obtain ⟨C₃, hC₃, h3⟩ := A.exists_norm_sub_le hιr hδA
  obtain ⟨C₄, h4⟩ := (DerivBoundOn.of_isCompact (N := 0) A.isOpen_dom A.contDiffOn_coframe
    ((isCompact_range A.contMDiff_emb.continuous).cthickening (r := δ)) hδA).exists_norm_le
  obtain ⟨C₅, h5⟩ := HasPathBound.const he (A.contMDiff_frame he) (S := univ) []
  -- the points with a foot
  obtain ⟨η, hη, hη'⟩ : ∃ η > 0, ∀ s < η, 0 ≤ s → C * s < δ ∧ C₁ * (C * s) ≤ 1 / 2 ∧
      (|C₄| * C + C₂ * C * |C₅|) * s ≤ 1 / 2 := by
    set D := C + C₁ * C + (|C₄| * C + C₂ * C * |C₅|) + 1
    have hD : 0 < D := by positivity
    have hD1 : C ≤ D ∧ C₁ * C ≤ D ∧ |C₄| * C + C₂ * C * |C₅| ≤ D := by
      have h6 : 0 ≤ C₁ * C := by positivity
      have h7 : 0 ≤ |C₄| * C + C₂ * C * |C₅| := by positivity
      refine ⟨?_, ?_, ?_⟩ <;> simp only [D] <;> linarith
    refine ⟨min δ (1 / 2) / D, by positivity, fun s hs hs0 => ?_⟩
    have h6 : D * s < min δ (1 / 2) := by rwa [lt_div_iff₀ hD, mul_comm] at hs
    have h7 {a : ℝ} (ha : a ≤ D) : a * s ≤ D * s := mul_le_mul_of_nonneg_right ha hs0
    refine ⟨(h7 hD1.1).trans_lt (h6.trans_le (min_le_left _ _)), ?_,
      (h7 hD1.2.2).trans (h6.le.trans (min_le_right _ _))⟩
    rw [← mul_assoc]
    exact (h7 hD1.2.1).trans (h6.le.trans (min_le_right _ _))
  set foot : ℝ × Y → ℝ × Y := fun p =>
    ((F (p.1, A.emb p.2)).1, A.retract (F (p.1, A.emb p.2)).2)
  set R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ] := fun t y =>
    A.coframe (F (t, A.emb y)).2 ∘L fderiv ℝ F (t, A.emb y) ∘L A.frame y
  have key (t : ℝ) (y : Y) (h : ‖σ t y‖ < min d η) : (F (t, A.emb y)).2 ∈ A.dom ∧
      ‖(F (t, A.emb y)).2 - A.emb y‖ ≤ C * ‖σ t y‖ ∧ C * ‖σ t y‖ < δ := by
    obtain ⟨h6, -, h7, -⟩ := hF' t y (h.trans_le (min_le_left _ _))
    exact ⟨hδA (thickening_subset_cthickening _ _ h6), (norm_snd_le _).trans h7,
      (hη' _ (h.trans_le (min_le_right _ _)) (norm_nonneg _)).1⟩
  have hJ (t : ℝ) (y : Y) (h : ‖σ t y‖ < d) : (t, A.emb y) ∈ {x : ℝ × V |
      x.2 ∈ thickening δ (range A.emb) ∧ ‖σ x.1 (A.retract x.2)‖ < d} :=
    ⟨self_subset_thickening hδ _ ⟨y, rfl⟩, by rwa [A.retract_emb]⟩
  have hopen (d : ℝ) :
      IsOpen {x : ℝ × V | x.2 ∈ thickening δ (range A.emb) ∧ ‖σ x.1 (A.retract x.2)‖ < d} := by
    have h6 := ((A.contDiffOn_comp hσ.contMDiff).continuousOn.mono (prod_mono_right
      ((thickening_subset_cthickening _ _).trans hδA))).norm.isOpen_inter_preimage
        (isOpen_univ.prod isOpen_thickening) (isOpen_Iio (a := d))
    simpa [inter_def] using h6
  have hR : HasPathBound e (fun _ => 1) R {p | ‖σ p.1 p.2‖ < min d η} := by
    set O : Set (ℝ × V) := {x | x.2 ∈ thickening δ (range A.emb) ∧ ‖σ x.1 (A.retract x.2)‖ < d} ∩
      F ⁻¹' (univ ×ˢ A.dom)
    have hO : IsOpen O := hF.continuousOn.isOpen_inter_preimage (hopen d)
      (isOpen_univ.prod A.isOpen_dom)
    have hFO := hF.mono (inter_subset_left : O ⊆ _)
    have hOA : O ⊆ univ ×ˢ A.dom := fun x hx =>
      ⟨trivial, hδA (thickening_subset_cthickening _ _ hx.1.1)⟩
    set S := {p : ℝ × Y | ‖σ p.1 p.2‖ < min d η}
    have hSO (p : ℝ × Y) (hp : p ∈ S) : (p.1, A.emb p.2) ∈ O :=
      ⟨hJ p.1 p.2 (lt_of_lt_of_le hp (min_le_left _ _)), trivial, (key p.1 p.2 hp).1⟩
    have hc1 : ContDiffOn ℝ ∞ (fun x => A.coframe (F x).2) O :=
      A.contDiffOn_coframe.comp (contDiff_snd.comp_contDiffOn hFO) fun x hx => hx.2.2
    have hc2 : ContDiffOn ℝ ∞ (fderiv ℝ F) O := hFO.fderiv_of_isOpen hO (by simp)
    have hc3 : ContDiffOn ℝ ∞ (fun x => A.frame (A.retract x)) A.dom :=
      contMDiffOn_iff_contDiffOn.1 ((A.contMDiff_frame he).comp_contMDiffOn A.contMDiffOn_retract)
    have hc4 : ContDiffOn ℝ ∞ (fun x : ℝ × V => A.frame (A.retract x.2)) O :=
      hc3.comp contDiffOn_snd fun x hx => (hOA hx).2
    refine A.hasPathBound he hO hOA (hc1.clm_comp (hc2.clm_comp hc4)) hSO (fun _ => zero_le_one)
      (fun N => ?_) fun p hp => by simp only [R, A.retract_emb]
    have hJO : (fun p : ℝ × Y => (p.1, A.emb p.2)) '' S ⊆ O := image_subset_iff.2 hSO
    have hb (N : ℕ) := (hFb N).mono_set (hJO.trans inter_subset_left)
    have hb1 : DerivBoundOn N (fun _ => 1) (fun x => A.coframe (F x).2)
        ((fun p : ℝ × Y => (p.1, A.emb p.2)) '' S) := by
      refine .comp_of_lt (Φ := fun q : ℝ × V => A.coframe q.2) (V := univ ×ˢ A.dom)
        (T := univ ×ˢ cthickening δ (range A.emb)) hO hJO (isOpen_univ.prod A.isOpen_dom)
        (prod_mono_right hδA) (A.contDiffOn_coframe.comp contDiffOn_snd fun x hx => hx.2) hFO
        (fun x hx => hx.2) ?_ (.comp_snd A.isOpen_dom A.contDiffOn_coframe
          (isCompact_range A.contMDiff_emb.continuous).cthickening hδA) fun M _ => hb M
      rintro - ⟨p, hp, rfl⟩
      exact ⟨trivial, thickening_subset_cthickening _ _
        (hF' p.1 p.2 (lt_of_lt_of_le hp (min_le_left _ _))).1⟩
    have hb3 : DerivBoundOn N (fun _ => 1) (fun x : ℝ × V => A.frame (A.retract x.2))
        ((fun p : ℝ × Y => (p.1, A.emb p.2)) '' S) :=
      (DerivBoundOn.comp_snd A.isOpen_dom hc3 (isCompact_range A.contMDiff_emb.continuous)
        (range_subset_iff.2 A.emb_mem)).mono_set (image_subset_iff.2 fun p _ => ⟨trivial, p.2, rfl⟩)
    have hb4 := DerivBoundOn.bilinear hO hJO (ContinuousLinearMap.compL ℝ ℍ[ℝ] (ℝ × V) (ℝ × V))
      hc2 hc4 (fun _ _ => zero_le_one) (fun _ _ => zero_le_one) (hb N) hb3
    have hb5 := DerivBoundOn.bilinear hO hJO (ContinuousLinearMap.compL ℝ ℍ[ℝ] (ℝ × V) ℍ[ℝ])
      hc1 (hc2.clm_comp hc4) (fun _ _ => zero_le_one) (fun _ _ => by simp) hb1 hb4
    simpa using hb5
  refine ⟨min d η, (1 + C₃) * C, foot, R, ⟨lt_min hd hη, ?_, fun p hp => ?_, fun p hp => ?_,
    fun p hp h => ?_, fun t y w h0 => ?_, fun l => ?_, ?_⟩, fun p hp => ?_,
      min c (min (c ^ 2) 1) / 2, by positivity, fun p hp => ?_⟩
  · exact A.contMDiffOn_prod.comp ((contMDiffOn_iff_contDiffOn.2 hF).comp
      A.contMDiff_prod_emb.contMDiffOn fun p hp => hJ p.1 p.2 (hp.trans_le (min_le_left _ _)))
      fun p hp => ⟨trivial, (key p.1 p.2 hp).1⟩
  · obtain ⟨-, h8, h6, -⟩ := hF' p.1 p.2 (hp.trans_le (min_le_left _ _))
    have h9 := h1 p _ (h6.trans_lt (key p.1 p.2 hp).2.2)
    set z := σ (foot p).1 (foot p).2
    have h10 : z = (P (foot p).1 (foot p).2 - P p.1 p.2) z := by
      rw [sub_apply, hPf]
      exact (sub_eq_self.2 h8).symm
    have h11 := ((P (foot p).1 (foot p).2 - P p.1 p.2).le_of_opNorm_le
      (h9.trans (mul_le_mul_of_nonneg_left h6 hC₁)) z).trans (mul_le_mul_of_nonneg_right
        (hη' _ (hp.trans_le (min_le_right _ _)) (norm_nonneg _)).2.1 (norm_nonneg z))
    rw [← h10] at h11
    exact norm_le_zero_iff.1 (by linarith)
  · have hp' : ‖σ p.1 p.2‖ < d := by rwa [hp, norm_zero]
    obtain ⟨-, -, h8, -⟩ := hF' p.1 p.2 hp'
    rw [hp, norm_zero, mul_zero] at h8
    have h9 : F (p.1, A.emb p.2) = (p.1, A.emb p.2) := sub_eq_zero.1 (norm_le_zero_iff.1 h8)
    simp only [foot, h9, A.retract_emb]
  · set q := F (p.1, A.emb p.2) with hq
    have h6 := (A.contMDiff_prod_emb.mdifferentiableAt (by simp) (x := p)).hasMFDerivAt
    have h7 := ((hF.contDiffAt ((hopen d).mem_nhds (hJ p.1 p.2
      (hp.trans_le (min_le_left _ _))))).differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt
    have h8 := A.hasMFDerivAt_prod q.1 (key p.1 p.2 hp).1
    have h9 := (h8.comp (p.1, A.emb p.2) h7).comp p h6
    have h10 := pathDeriv_eq_mfderiv (e := e) (f := fun t y => (t, A.emb y)) h6 h
    rw [A.pathDeriv_emb] at h10
    have h11 := A.mfderiv_retract q.1 (key p.1 p.2 hp).1
      (fderiv ℝ F (p.1, A.emb p.2) (A.frame p.2 h))
    refine (congrArg (fun L : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) =>
      L (tangentVector e p h)) h9.mfderiv).trans (.trans ?_ h11)
    rw [h10]
    rfl
  · have h6 (a : ℍ[ℝ]) := imQ_mul_pathDeriv (p := (t, y)) hn hv.contMDiff
      (hσ.contMDiff.mdifferentiableAt (by simp)) (.of_forall fun q => hσ.imQ_mul q.1 q.2) h0 a
    have h7 : normalVector e σ t y (P t y w) = normalVector e σ t y w := by
      refine ext_inner_left ℝ fun a => ?_
      rw [← inner_pathDeriv, ← inner_pathDeriv]
      exact (inner_alphaCLM _ _ _ _).symm.trans (by rw [alphaCLM_eq_self (hn1 y) (h6 a)])
    obtain ⟨-, -, -, -, h8, -⟩ := hF' t y (by rwa [h0, norm_zero])
    have h9 := h8 h0 (P t y w) (hPP t y w) (alphaCLM_eq_self (hn1 y) (h6 _))
    rw [ContinuousLinearMap.comp_apply, hPP, normalCLM_apply, h7] at h9
    simp only [R, ContinuousLinearMap.comp_apply, h9, map_zero]
  · obtain ⟨B, hB⟩ := hR l
    exact ⟨B, fun t y hty => by simpa using hB (t, y) hty⟩
  · refine ⟨2 * (1 + |C₄| * C), fun t y hty h => ?_⟩
    obtain ⟨h6, h7, h8⟩ := key t y hty
    obtain ⟨-, -, -, h9, -⟩ := hF' t y (hty.trans_le (min_le_left _ _))
    set x : ℝ × V := (t, A.emb y)
    set a := A.frame y h
    have ha : ‖a‖ ≤ |C₅| * ‖h‖ := (A.frame y).le_of_opNorm_le
      ((h5 (t, y) trivial).trans (by simpa using le_abs_self C₅)) h
    have e1 : R t y h - h = A.coframe (F x).2 (fderiv ℝ F x a - a) +
        (A.coframe (F x).2 - A.coframe (A.emb y)) a := by
      rw [map_sub, sub_apply, A.coframe_frame he]
      simp only [R, ContinuousLinearMap.comp_apply]
      abel
    have e2 := (A.coframe (F x).2).le_of_opNorm_le ((h4 _ (thickening_subset_cthickening _ _
      (hF' t y (hty.trans_le (min_le_left _ _))).1)).trans (by simpa using le_abs_self C₄))
        (fderiv ℝ F x a - a)
    have e3 := (A.coframe (F x).2 - A.coframe (A.emb y)).le_of_opNorm_le
      (h2 y _ (h7.trans_lt h8)) a
    have e4 := (hη' _ (hty.trans_le (min_le_right _ _)) (norm_nonneg _)).2.2
    have e5 : ‖R t y h - h‖ ≤ |C₄| * C * ‖pathDeriv e σ t y h‖ + 1 / 2 * ‖h‖ := by
      calc _ ≤ |C₄| * (C * (‖pathDeriv e σ t y h‖ + ‖σ t y‖ * ‖h‖)) +
            C₂ * (C * ‖σ t y‖) * (|C₅| * ‖h‖) := e1 ▸ (norm_add_le _ _).trans (add_le_add
              (e2.trans (mul_le_mul_of_nonneg_left (h9 h) (abs_nonneg C₄)))
                (e3.trans (mul_le_mul (mul_le_mul_of_nonneg_left h7 hC₂) ha (norm_nonneg _)
                  (by positivity))))
        _ = |C₄| * C * ‖pathDeriv e σ t y h‖ +
            (|C₄| * C + C₂ * C * |C₅|) * ‖σ t y‖ * ‖h‖ := by ring
        _ ≤ _ := by gcongr
    have e6 := norm_sub_norm_le h (R t y h)
    rw [norm_sub_rev] at e6
    have e7 : 0 ≤ |C₄| * C * ‖R t y h‖ := by positivity
    linarith [norm_nonneg (pathDeriv e σ t y h)]
  · obtain ⟨-, h6, h7⟩ := key p.1 p.2 hp
    obtain ⟨-, -, h8, -⟩ := hF' p.1 p.2 (hp.trans_le (min_le_left _ _))
    have h9 := h3 p.2 _ (h6.trans_lt h7)
    rw [A.retract_emb] at h9
    have h10 : 0 ≤ C * ‖σ p.1 p.2‖ := by positivity
    rw [Prod.mk_sub_mk, Prod.norm_mk, mul_assoc, add_mul, one_mul]
    refine max_le ((norm_fst_le _).trans (h8.trans ?_)) (h9.trans ?_)
    · exact le_add_of_nonneg_right (by positivity)
    · exact (mul_le_mul_of_nonneg_left h6 hC₃).trans (le_add_of_nonneg_left h10)
  · obtain ⟨-, -, -, -, -, ⟨w, h6, h7⟩, h8⟩ := hF' p.1 p.2 (hp.trans_le (min_le_left _ _))
    have h9 (w : ℍ[ℝ]) (q : ℝ × Y) : A.IsFoot he u v σ p w q ↔
        q = ((A.point (fun t y => A.frame y ∘L normalCLM e σ t y ∘L P t y)
            ((p.1, A.emb p.2), w)).1,
          A.retract (A.point (fun t y => A.frame y ∘L normalCLM e σ t y ∘L P t y)
            ((p.1, A.emb p.2), w)).2) ∧
        A.footEquation σ (fun t y => normalCLM e σ t y ∘L P t y) P ((p.1, A.emb p.2), w) = 0 := by
      simp only [Ambient.IsFoot, Ambient.footEquation, Ambient.point, A.retract_emb]
      constructor <;> rintro ⟨rfl, h⟩ <;> exact ⟨rfl, h⟩
    refine ⟨⟨w, _, h6, (h9 w _).2 ⟨rfl, h7⟩⟩, fun w q hw hq => ?_⟩
    obtain ⟨h10, h11⟩ := (h9 w q).1 hq
    rw [h10]
    simp only [foot, h8 w (hw.trans (min_le_left _ _)) h11]

/-- The zeros of a section with uniformly transverse zeros are a retract of a neighbourhood. -/
theorem IsTransverseSection.exists_isRetraction (hσ : IsTransverseSection he u v σ)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv : HasBoundedDerivs e v) (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) :
    ∃ (d : ℝ) (foot : ℝ × Y → ℝ × Y) (R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]), IsRetraction e σ d foot R := by
  cases isEmpty_or_nonempty Y with
  | inl h =>
    exact ⟨1, id, 0, one_pos, contMDiffOn_id, fun p => h.elim p.2, fun p => h.elim p.2,
      fun p => h.elim p.2, fun _ y => h.elim y, fun _ => ⟨0, fun _ y => h.elim y⟩,
      0, fun _ y => h.elim y⟩
  | inr h =>
    obtain ⟨m, ⟨A⟩⟩ := exists_ambient he
    obtain ⟨d, -, foot, R, h, -⟩ := hσ.exists_isRetraction_norm_le hn hn1 hv hv1 A
    exact ⟨d, foot, R, h⟩

end SeibergWitten.VortexSurface
