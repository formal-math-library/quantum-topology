/-
Members of a continuous curve of paths without low discs are joined by steps.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.SmallChanges.Proofs.DataChanges
import Canon.Lemmas.RefinedNotions.SignedNaturality.SmallChanges.Proofs.Openness
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.BlendedNeck

/-!
# Continuous curves of paths as sequences of steps

Along a curve of marked surfaces let paths without low discs move continuously, each with data of
its own.  Near a time these paths are joined, by paths of their data, to paths of one and the same
data, and these to the continuation of the path at this time.  So any two of them are joined by
steps with one choice of the data each.

## Main results

* `RefinedNotions.SignedNaturality.HatDatum.isJoined_of_isPathJoining`: smooth curves over one surface.
* `RefinedNotions.SignedNaturality.isJoined_of_isContinuousCurve`: continuous curves.
-/

open Set Function Filter FloerAnalysis FloerAnalysis.Degeneration FloerAnalysis.Continuation
open FloerAnalysis.SymFamily
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open scoped Manifold ContDiff Topology

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {D : PointedDiagram} {S : Set D.Generator} {m : Fin D.k}

/-- **A smooth curve** of paths of one data over one marked surface is a step. -/
theorem HatDatum.isJoined_of_isPathJoining {Z : MarkedSurface D.Surface} {A : AnalyticData D}
    {K : ℝ → SurfacePath D Z} {P P' : SurfacePath D Z} {T : ℝ} (hK : IsPathJoining K P P' T)
    (hA : ∀ r, (markedData Z A).IsPath (K r)) (hlow : ∀ r, HasNoLowHatDiscs S m Z (K r))
    (hP : (markedData Z A).IsPath P) (hP' : (markedData Z A).IsPath P')
    (h : HasNoLowHatDiscs S m Z P) (h' : HasNoLowHatDiscs S m Z P') :
    HatDatum.IsJoined ⟨Z, A, P, hP, h⟩ ⟨Z, A, P', hP', h'⟩ := by
  obtain rfl := hK.eq_bot (-T) le_rfl
  obtain rfl := hK.eq_top T le_rfl
  refine .single (.curve (fun _ => Z) A K (fun t₀ => ?_) hA (-T) T fun s _ => hlow s)
  have hm : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin D.d → ℂ).tangent)
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin D.d → ℂ).tangent) ∞
      fun a : (ℝ × ℝ) × TangentBundle 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace Z.Carrier D.d) =>
        ((a.1.2, t₀ + a.1.1), a.2) :=
    ((contDiff_snd.prodMk (contDiff_const.add contDiff_fst)).contMDiff.comp contMDiff_fst).prodMk
      contMDiff_snd
  exact isContinuousCurve_of_contMDiffOn A.isOpen_nearDiagonal A.diagonal_subset Z
    (fun t s hs x hx => (hA (t₀ + t)).2.1 s hs x ((nearDiagonal_markedData Z A).ge hx))
    (hK.isAlmostComplexFamily.2.comp hm.contMDiffOn fun a ha => ⟨⟨ha.1.2, mem_univ _⟩, mem_univ _⟩)

variable (hk : D.k = 1)
  (hS : ∀ x ∈ S, ∀ y : D.Generator, Nonempty (Cls D.lower D.upper x y) → y ∈ S)
  (hanti : FlavourLevels.HasDomainAntichain D S) {c : ℝ → MarkedSurface D.Surface}
  {V : Set (SymmetricProductSpace D.Surface D.d)} (hV : IsOpen V)
  (hdiag : SymmetricProductSpace.mk '' {p : Fin D.d → D.Surface | ¬ Injective p} ⊆ V)
  {P : ∀ t, SurfacePath D (c t)}

include hk hS hanti hV hdiag

/-- Near a time the members of a continuous curve are joined. -/
theorem eventually_isJoined (hP : IsContinuousCurve V c P) {A : ℝ → AnalyticData D}
    (hA : ∀ t, (markedData (c t) (A t)).IsPath (P t))
    (hVP : ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ symmetricHomeomorph (c t).map '' V, ∀ v : Fin D.d → ℂ,
      P t s x v = Complex.I • v)
    (hlow : ∀ t, HasNoLowHatDiscs S m (c t) (P t)) : ∀ᶠ t in 𝓝 0,
    HatDatum.IsJoined ⟨c 0, A 0, P 0, hA 0, hlow 0⟩ ⟨c t, A t, P t, hA t, hlow t⟩ := by
  set V' := V ∩ (A 0).nearDiagonal with hV'
  have hV'o : IsOpen V' := hV.inter (A 0).isOpen_nearDiagonal
  have hdiag' : SymmetricProductSpace.mk '' {p : Fin D.d → D.Surface | ¬ Injective p} ⊆ V' :=
    subset_inter hdiag (A 0).diagonal_subset
  have hg (t) := (markedData (c t) (A 0)).toNearlySymmetricData.metric_mul_I
  obtain ⟨ε, τ, W, Φ, hε, hτ, hτid, -, hWV, hF⟩ :=
    hP.isSurfaceFamily.exists_isTrivialisedFamily isOpen_univ (mem_univ (0 : ℝ))
      (g := fun t => (markedData (c t) (A 0)).metric) (fun t _ => hg t)
      (fun t _ => metric_markedData (c t) (A 0)) ((symmetricHomeomorph (c 0).map).isOpenMap V' hV'o)
      (image_mk_subset_image_marking (c 0) hdiag')
  have hτev : ∀ᶠ a in 𝓝 (0 : ℝ), τ a = a := eventually_of_mem (Metric.ball_mem_nhds 0 hε) hτid
  obtain ⟨A₀, hVA₀, hA₀, hE⟩ := exists_nhds_joining_data hV'o hdiag' inter_subset_right (hA 0) hτev
    hWV hF
  obtain ⟨O₁, hO₁, hlow₁⟩ := exists_nhds_hasNoLowHatDiscs hk hS hanti hV'o hdiag' inter_subset_right
    (hA 0) (hlow 0) hWV hF
  obtain ⟨O₂, hO₂, hjoin⟩ := exists_nhds_joining (hWV.trans (image_mono hVA₀)) hF
    (hA₀ _ _ (hA 0)) hO₁
  obtain ⟨O₃, hO₃, hE⟩ := hE _ (inter_mem hO₁ hO₂)
  obtain ⟨R, hR₀, hR⟩ := exists_continuedPath hP.isSurfaceFamily
    (g := fun t => (markedData (c t) (A 0)).metric) hg (fun t => metric_markedData (c t) (A 0))
    (A 0).isOpen_nearDiagonal (A 0).diagonal_subset (b₀ := 0) (J₀ := P 0)
    (nearDiagonal_markedData (c 0) (A 0) ▸ hA 0)
  simp_rw [← nearDiagonal_markedData] at hR
  change ∀ᶠ t in 𝓝 0, (markedData (c t) (A 0)).IsPath (R t) ∧ _ at hR
  have hτ₀ : Tendsto τ (𝓝 0) (𝓝 0) := tendsto_id.congr' (hτev.mono fun _ h => h.symm)
  have hPO := (hP.tendsto τ W Φ _ _ hτ hτev (hWV.trans (image_mono inter_subset_left))
    hF).eventually hO₃
  have hRP : Tendsto (fun a => pullbackPath (Φ a) (R (τ a))) (𝓝 0) (𝓝 (P 0)) :=
    (hR.self_of_nhds.2 id contDiff_id rfl τ W Φ _ _ hτev.self_of_nhds
      (hWV.trans (image_mono inter_subset_right)) hF).trans (nhds_eq_of_eqOn_Icc hR₀).le
  have hRO := hRP.eventually (inter_mem hO₁ hO₂)
  have hVI {B : AnalyticData D} (hB : V' ⊆ B.nearDiagonal) {t : ℝ} {q : SurfacePath D (c t)}
      (hq : (markedData (c t) B).IsPath q) : ∀ s ∈ Icc (0 : ℝ) 1,
        ∀ x ∈ symmetricHomeomorph (c t).map '' V', ∀ v : Fin D.d → ℂ, q s x v = Complex.I • v :=
    fun s hs x hx => hq.2.1 s hs x ((nearDiagonal_markedData (c t) B).ge (image_mono hB hx))
  have key : ∀ᶠ t in 𝓝 0, ∃ (h : (markedData (c t) (A 0)).IsPath (R t))
      (h' : HasNoLowHatDiscs S m (c t) (R t)),
        HatDatum.IsJoined ⟨c t, A t, P t, hA t, hlow t⟩ ⟨c t, A 0, R t, h, h'⟩ := by
    suffices h : ∀ᶠ a in 𝓝 0, ∃ (h : (markedData (c (τ a)) (A 0)).IsPath (R (τ a)))
        (h' : HasNoLowHatDiscs S m (c (τ a)) (R (τ a))),
          HatDatum.IsJoined ⟨c (τ a), A (τ a), P (τ a), hA (τ a), hlow (τ a)⟩
            ⟨c (τ a), A 0, R (τ a), h, h'⟩ by
      filter_upwards [h, hτev] with a ha hτa
      rwa [hτa] at ha
    filter_upwards [hlow₁, hE, hjoin, hPO, hRO, hτ₀.eventually hR] with a h₁ h₂ h₃ h₄ h₅ h₆
    obtain ⟨K, hK, hKp, hK₁⟩ := h₂ (A (τ a)) (P (τ a)) (hA (τ a))
      (fun s hs x hx => hVP (τ a) s hs x (image_mono inter_subset_left hx)) h₄
    have hKl (r) := h₁ _ (K r) (hKp r).1 (hKp r).2.2 (hKp r).2.1.1
    obtain ⟨L, hL, hLp⟩ := h₃ (K 1) (R (τ a)) hK₁ (hA₀ _ _ h₆.1) (hKp 1).2.1.2 h₅.2
    have hLl (r) := h₁ A₀ (L r) (hLp r).1 (hVI hVA₀ (hLp r).1) (hLp r).2
    have hRl := h₁ (A 0) (R (τ a)) h₆.1 (hVI inter_subset_right h₆.1) h₅.1
    exact ⟨h₆.1, hRl, (HatDatum.isJoined_of_isPathJoining hK (fun r => (hKp r).1) hKl (hA (τ a))
      (hKp 1).1 (hlow (τ a)) (hKl 1)).trans <| .head (.data _ _ A₀ (K 1) (hKp 1).1 hK₁ (hKl 1)) <|
        (HatDatum.isJoined_of_isPathJoining hL (fun r => (hLp r).1) hLl hK₁ (hA₀ _ _ h₆.1) (hKl 1)
          hRl).tail (.data _ A₀ (A 0) _ _ h₆.1 hRl)⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hR.and key)
  filter_upwards [Metric.ball_mem_nhds 0 hδ] with t ht
  obtain ⟨h₀, h₀', hj₀⟩ := (hball 0 (Metric.mem_ball_self hδ)).2
  obtain ⟨h₁, h₁', hj₁⟩ := (hball t ht).2
  refine hj₀.trans (.trans ?_ hj₁.symm)
  have hγ (r : ℝ) : Real.smoothTransition r * t ∈ Metric.ball 0 δ := by
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at ht ⊢
    rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg r)]
    exact (mul_le_of_le_one_left (abs_nonneg t) (Real.smoothTransition.le_one r)).trans_lt ht
  have hγs (r : ℝ) : ContDiff ℝ ∞ fun r' => Real.smoothTransition (r + r') * t :=
    (Real.smoothTransition.contDiff.comp (contDiff_const.add contDiff_id)).mul contDiff_const
  have hstep := HatDatum.IsStep.curve (S := S) (m := m) (fun r => c (Real.smoothTransition r * t))
    (A 0) (fun r => R (Real.smoothTransition r * t)) (fun r =>
      isContinuousCurve_of_isContinuousPath (hP.isSurfaceFamily.comp (hγs r).contDiffOn
        (mapsTo_univ _ _)) ((hball _ (hγ r)).1.2 _ (hγs r) (by simp)))
    (fun r => (hball _ (hγ r)).1.1) 0 1 fun r _ => (hball _ (hγ r)).2.2.1
  have hconv {a b : ℝ} (ha : a = 0) (hb : b = t) {p p' q q'}
      (h : HatDatum.IsStep (S := S) (m := m) ⟨c a, A 0, R a, p, p'⟩ ⟨c b, A 0, R b, q, q'⟩) :
      HatDatum.IsJoined (S := S) (m := m) ⟨c 0, A 0, R 0, h₀, h₀'⟩ ⟨c t, A 0, R t, h₁, h₁'⟩ := by
    subst ha hb
    exact .single h
  exact hconv (by simp) (by simp) hstep

/-- **The members of a continuous curve are joined**, also when the data change with the time. -/
theorem isJoined_of_isContinuousCurve
    (hP : ∀ t₀, IsContinuousCurve V (fun t => c (t₀ + t)) fun t => P (t₀ + t))
    {A : ℝ → AnalyticData D} (hA : ∀ t, (markedData (c t) (A t)).IsPath (P t))
    (hVP : ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ symmetricHomeomorph (c t).map '' V, ∀ v : Fin D.d → ℂ,
      P t s x v = Complex.I • v)
    (hlow : ∀ t, HasNoLowHatDiscs S m (c t) (P t)) (t t' : ℝ) :
    HatDatum.IsJoined ⟨c t, A t, P t, hA t, hlow t⟩ ⟨c t', A t', P t', hA t', hlow t'⟩ := by
  let d (t : ℝ) : HatDatum S m := ⟨c t, A t, P t, hA t, hlow t⟩
  have : Std.Symm fun t t' => (d t).IsJoined (d t') := ⟨fun _ _ h => h.symm⟩
  refine PreconnectedSpace.induction₂ (fun t t' => (d t).IsJoined (d t')) (fun t₀ => ?_)
    ⟨fun _ _ _ h h' => h.trans h'⟩ t t'
  have h : ∀ᶠ t in 𝓝 0, (d (t₀ + 0)).IsJoined (d (t₀ + t)) :=
    eventually_isJoined hk hS hanti hV hdiag (hP t₀) (fun t => hA (t₀ + t))
      (fun t => hVP (t₀ + t)) fun t => hlow (t₀ + t)
  filter_upwards [((continuous_sub_right t₀).tendsto' t₀ 0 (sub_self t₀)).eventually h] with t ht
  rwa [add_zero, add_sub_cancel] at ht

end RefinedNotions.SignedNaturality
