import Canon.Lemmas.Skein.SLnCut.Crossings
import Canon.Lemmas.Skein.SLnCut.Diffeotopy
import Canon.Lemmas.Skein.SLnCut.SweepDefs

/-!
# Pushes into transverse position exist

Arbitrarily small pushes of a window put a web in transverse position to the wall: for almost
every `w` the level `x = -w` is regular on every curve and contains no end (Sard's lemma in one
variable), and then all but finitely many `ε` separate the heights of the finitely many crossings.

## Main results

* `Skein.SLnCut.IsSweepWindow.frequently_isTransversePosition`: good small parameters.
-/

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory

noncomputable section

namespace Skein.SLnCut.IsSweepWindow

open KRel Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] {o : Manifold.Orientation I S} {A : Set S}
  {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
  {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ} {χ : EuclideanSpace ℝ (Fin 3) → ℝ}
  {U : Set (EuclideanSpace ℝ (Fin 3))} {K : Set (S × ℝ)}
  (hw : IsSweepWindow o A e ψ χ U K)
include hw

/-- The chart coordinate across the wall of a pushed point of the window is shifted by `w`. -/
theorem chart_wallPush (a : ℝ × ℝ) {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ U) :
    (wallPush ψ χ a (ψ q)).1 ∈ e.source ∧ e (wallPush ψ χ a (ψ q)).1 0 = q 0 + a.1 := by
  have hF := hw.isWallChart.isFibreChart
  rw [hw.wallPush_apply a hq]
  refine ⟨hF.proj_mem_source _, ?_⟩
  rw [hF.chart_proj]
  simp

/-- The image of the window is open. -/
theorem isOpen_image : IsOpen (ψ '' U) := by
  have hF := hw.isWallChart.isFibreChart
  have hU : ψ '' U = range ψ ∩ fibreInv ψ ⁻¹' U := by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨mem_range_self q, by rw [mem_preimage, hF.fibreInv_apply]; exact hq⟩
    · rintro ⟨⟨q, rfl⟩, hq⟩
      rw [mem_preimage, hF.fibreInv_apply] at hq
      exact ⟨q, hq, rfl⟩
  rw [hU]
  exact ContinuousOn.isOpen_inter_preimage
    (fun x hx => (hF.contMDiffAt_fibreInv hx).continuousAt.continuousWithinAt) hF.isOpen_range
    hw.isOpen

variable {n nC nE : ℕ} {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {ed : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}

/-- For a regular level `-w` of the first coordinate of a curve in the window the pushed curve
crosses the wall transversally. -/
theorem isTransverseAtB_wallPush {a : ℝ × ℝ} {γ : ℝ → S × ℝ} {t : ℝ}
    (hγ : ContinuousAt γ t) (ht : γ t ∈ ψ '' U)
    (hd : deriv (fun s => fibreInv ψ (γ s) 0 + a.1) t ≠ 0) :
    IsTransverseAtB I A (fun s => (wallPush ψ χ a (γ s)).1) t := by
  obtain ⟨q, hq, hqt⟩ := ht
  have hsrc : (wallPush ψ χ a (γ t)).1 ∈ e.source := hqt ▸ (hw.chart_wallPush a hq).1
  refine isTransverseAtB_of_deriv_ne_zero hw.isWallChart hsrc (ne_of_eq_of_ne ?_ hd)
  refine EventuallyEq.deriv_eq ?_
  filter_upwards [hγ.preimage_mem_nhds (hw.isOpen_image.mem_nhds ⟨q, hq, hqt⟩)] with s hs
  obtain ⟨q', hq', hs'⟩ := hs
  rw [← hs', hw.isWallChart.isFibreChart.fibreInv_apply]
  exact (hw.chart_wallPush a hq').2

/-- **Good pushes exist.**  Arbitrarily small pushes put a web in `K` in transverse position. -/
theorem frequently_isTransversePosition [T2Space S] (h : IsWebParam n c ed)
    (hK : Sigma.fst '' webFrames c ed ⊆ K) :
    ∃ᶠ a : ℝ × ℝ in 𝓝 0, IsTransversePosition A
      (fun i t => tangentMap (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (wallPush ψ χ a) (c i t))
      fun j t => tangentMap (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (wallPush ψ χ a) (ed j t) := by
  classical
  have hF := hw.isWallChart.isFibreChart
  obtain ⟨r, hr, hfam⟩ := hw.exists_pos_forall_diffeomorph_family
  rw [frequently_iff]
  intro N hN
  obtain ⟨δ, hδ, hδN⟩ := Metric.mem_nhds_iff.1 (inter_mem hN (inter_mem
    (Metric.ball_mem_nhds (0 : ℝ × ℝ) hr) hw.eventually_fst_mem_iff))
  set γ : Fin nC ⊕ Fin nE → ℝ → S × ℝ :=
    Sum.elim (fun i t => (c i t).proj) fun j t => (ed j t).proj
  set D : Fin nC ⊕ Fin nE → Set ℝ := Sum.elim (fun _ => univ) fun _ => Ioo 0 1
  have hsm : ∀ k, ∀ s ∈ D k, ContMDiffAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (γ k) s := fun k s hs => by
    rcases k with i | j
    · exact (contMDiffOn_univ.1 (h.1 i).1.1) s
    · exact (h.2.1 j).1.1.contMDiffAt (Icc_mem_nhds hs.1 hs.2)
  have hsard : ∀ᵐ w ∂(volume : Measure ℝ), ∀ k, ∀ s ∈ {s ∈ D k | γ k s ∈ ψ '' U},
      fibreInv ψ (γ k s) 0 + w * 1 = 0 →
      deriv (fun t => fibreInv ψ (γ k t) 0 + w * 1) s ≠ 0 :=
    ae_all_iff.2 fun k => ae_forall_deriv_add_mul_ne_zero
      (x := fun t => fibreInv ψ (γ k t) 0) (f := fun _ => (1 : ℝ))
      (O := {s ∈ D k | γ k s ∈ ψ '' U})
      (fun s hs => by
        have h1 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
            (fun t => fibreInv ψ (γ k t)) s :=
          (hF.contMDiffAt_fibreInv (image_subset_range _ _ hs.2)).comp s (hsm k s hs.1)
        exact ((contDiff_piLp_apply (p := 2) (i := (0 : Fin 3))).contDiffAt.comp s
          h1.contDiffAt).differentiableAt (by simp))
      (fun s _ => differentiableAt_const _) fun s _ => one_ne_zero
  have hends : ∀ᵐ w ∂(volume : Measure ℝ),
      w ∉ range fun x => -(fibreInv ψ (endFrame ed x).proj 0) :=
    measure_eq_zero_iff_ae_notMem.1 ((finite_range _).measure_zero volume)
  obtain ⟨w, hwN, hws, hwe⟩ := Reidemeister.Smooth.exists_and_of_eventually_of_ae volume (0 : ℝ)
    (Metric.ball_mem_nhds (0 : ℝ) hδ) (hsard.and hends)
  simp only [mul_one] at hws
  have hball : ∀ ε : ℝ, |ε| < δ → (w, ε) ∈ N ∧ ‖(w, ε)‖ < r ∧ ∀ p ∈ K,
      (wallPush ψ χ (w, ε) p).1 ∈ A ↔ ∃ q ∈ U, ψ q = p ∧ q 0 + w = 0 := fun ε hε => by
    have h1 := hδN (show (w, ε) ∈ Metric.ball (0 : ℝ × ℝ) δ by
      rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
      exact ⟨mem_ball_zero_iff.1 hwN, hε⟩)
    exact ⟨h1.1, mem_ball_zero_iff.1 h1.2.1, h1.2.2⟩
  have hmemK : ∀ k, ∀ s ∈ (Sum.elim (fun _ => univ) fun _ => Icc (0 : ℝ) 1 :
      Fin nC ⊕ Fin nE → Set ℝ) k, γ k s ∈ K := fun k s hs => hK (mem_fst_webFrames_iff.2 (by
    rcases k with i | j
    exacts [.inl ⟨i, s, rfl⟩, .inr ⟨j, s, hs, rfl⟩]))
  have hend : ∀ ε, |ε| < δ → ∀ x, (wallPush ψ χ (w, ε) (endFrame ed x).proj).1 ∉ A := by
    rintro ε hε ⟨j, b⟩ hA
    have hb : endTime b ∈ Icc (0 : ℝ) 1 := by cases b <;> simp [endTime]
    obtain ⟨q, -, hq, hq0⟩ := ((hball ε hε).2.2 _ (hmemK (.inr j) _ hb)).1 hA
    refine hwe ⟨(j, b), ?_⟩
    show -(fibreInv ψ (endFrame ed (j, b)).proj 0) = w
    rw [show (endFrame ed (j, b)).proj = γ (.inr j) (endTime b) from rfl, ← hq, hF.fibreInv_apply]
    linarith
  have htr : ∀ ε, |ε| < δ → ∀ k, ∀ s ∈ D k, (wallPush ψ χ (w, ε) (γ k s)).1 ∈ A →
      IsTransverseAtB I A (fun t => (wallPush ψ χ (w, ε) (γ k t)).1) s := by
    intro ε hε k s hs hA
    have hsI : s ∈ (Sum.elim (fun _ => univ) fun _ => Icc (0 : ℝ) 1 :
        Fin nC ⊕ Fin nE → Set ℝ) k := by
      rcases k with i | j
      exacts [trivial, Ioo_subset_Icc_self hs]
    obtain ⟨q, hqU, hq, hq0⟩ := ((hball ε hε).2.2 _ (hmemK k s hsI)).1 hA
    have hsU : γ k s ∈ ψ '' U := ⟨q, hqU, hq⟩
    exact hw.isTransverseAtB_wallPush (hsm k s hs).continuousAt hsU
      (hws k s ⟨hs, hsU⟩ (by rw [← hq, hF.fibreInv_apply]; exact hq0))
  have hedge : ∀ ε, |ε| < δ → ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
      (wallPush ψ χ (w, ε) (ed j t).proj).1 ∈ A → t ∈ Ioo (0 : ℝ) 1 ∧
        IsTransverseAtB I A (fun t => (wallPush ψ χ (w, ε) (ed j t).proj).1) t := by
    intro ε hε j t ht hA
    have hint : t ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨lt_of_le_of_ne ht.1 fun h' => hend ε hε (j, false) ?_,
        lt_of_le_of_ne ht.2 fun h' => hend ε hε (j, true) ?_⟩
      · simpa [endFrame, endTime, ← h'] using hA
      · simpa [endFrame, endTime, ← h'] using hA
    exact ⟨hint, htr ε hε (.inr j) t hint hA⟩
  -- the finitely many crossings at the level
  set Q : Set (EuclideanSpace ℝ (Fin 3)) :=
    {q | q ∈ U ∧ ψ q ∈ Sigma.fst '' webFrames c ed ∧ q 0 + w = 0}
  have hQ : Q.Finite := by
    obtain ⟨-, hn, hiff⟩ := hball 0 (by simpa using hδ)
    obtain ⟨φ, -, hφ, hφb⟩ := hfam (w, 0) hn
    have hφ1 : ∀ x, φ 1 x = wallPush ψ χ (w, 0) x := fun x => by
      rw [hφ, Real.smoothTransition.one, one_smul]
    have hfin := finite_webPoints_over hw.isClosed_wall (h.tangentMap_diffeomorph (φ 1) (hφb 1))
      (fun i t ht => by
        simp only [tangentMap, hφ1] at ht ⊢
        exact htr 0 (by simpa using hδ) (.inl i) t trivial ht)
      (fun j t htI ht => by
        simp only [tangentMap, hφ1] at ht ⊢
        exact hedge 0 (by simpa using hδ) j t htI ht)
    refine Set.Finite.of_finite_image (f := fun q => φ 1 (ψ q)) (hfin.subset ?_)
      ((φ 1).injective.comp hF.injective).injOn
    rintro _ ⟨q, ⟨hqU, hqW, hq0⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rcases mem_fst_webFrames_iff.1 hqW with ⟨i, t, ht⟩ | ⟨j, t, ht, htq⟩
      · exact mem_fst_webFrames_iff.2 (.inl ⟨i, t, congrArg (φ 1) ht⟩)
      · exact mem_fst_webFrames_iff.2 (.inr ⟨j, t, ht, congrArg (φ 1) htq⟩)
    · show (φ 1 (ψ q)).1 ∈ A
      rw [hφ1]
      exact (hiff _ (hK hqW)).2 ⟨q, hqU, rfl, hq0⟩
  obtain ⟨ε, hεδ, hεB⟩ : ∃ ε ∈ Ioo (0 : ℝ) δ,
      ε ∉ (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
        -(z.1 2 - z.2 2) / (z.1 1 - z.2 1)) '' Q ×ˢ Q := by
    obtain ⟨ε, h1, h2⟩ := (Ioo_infinite hδ).exists_notMem_finset ((hQ.prod hQ).image
      fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
        -(z.1 2 - z.2 2) / (z.1 1 - z.2 1)).toFinset
    exact ⟨ε, h1, fun hε => h2 ((Finite.mem_toFinset _).2 hε)⟩
  have hεa : |ε| < δ := abs_lt.2 ⟨by linarith [hεδ.1], hεδ.2⟩
  obtain ⟨hεN, -, hiff⟩ := hball ε hεa
  refine ⟨(w, ε), hεN, hend ε hεa, fun i t ht => htr ε hεa (.inl i) t trivial ht,
    fun j t ht hA => htr ε hεa (.inr j) t ht hA, ?_⟩
  have hsrc : ∀ p ∈ Sigma.fst '' webFrames
      (fun i t => tangentMap (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (wallPush ψ χ (w, ε)) (c i t))
      (fun j t => tangentMap (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (wallPush ψ χ (w, ε)) (ed j t)),
      p.1 ∈ A → ∃ q ∈ Q, p = wallPush ψ χ (w, ε) (ψ q) := by
    intro p hp hpA
    obtain ⟨p₀, hp₀, rfl⟩ : ∃ p₀ ∈ Sigma.fst '' webFrames c ed,
        wallPush ψ χ (w, ε) p₀ = p := by
      rcases mem_fst_webFrames_iff.1 hp with ⟨i, t, ht⟩ | ⟨j, t, ht, htp⟩
      · exact ⟨_, mem_fst_webFrames_iff.2 (.inl ⟨i, t, rfl⟩), ht⟩
      · exact ⟨_, mem_fst_webFrames_iff.2 (.inr ⟨j, t, ht, rfl⟩), htp⟩
    obtain ⟨q, hqU, rfl, hq0⟩ := (hiff _ (hK hp₀)).1 hpA
    exact ⟨q, ⟨hqU, hp₀, hq0⟩, rfl⟩
  intro p hp q hq hpA hqA _ hpq
  obtain ⟨a, ha, rfl⟩ := hsrc p hp hpA
  obtain ⟨b, hb, rfl⟩ := hsrc q hq hqA
  refine congrArg (fun z => wallPush ψ χ (w, ε) (ψ z)) ?_
  rw [hw.wallPush_apply _ ha.1, hw.wallPush_apply _ hb.1, hw.isWallChart.height,
    hw.isWallChart.height] at hpq
  have hpq' : a 2 + ε * a 1 = b 2 + ε * b 1 := by simpa using hpq
  have h1 : a 1 = b 1 := by
    by_contra hne
    refine hεB ⟨(a, b), ⟨ha, hb⟩, ?_⟩
    rw [div_eq_iff (sub_ne_zero.2 hne)]
    linarith
  have h0 : a 0 = b 0 := by linarith [ha.2.2, hb.2.2]
  have h2 : a 2 = b 2 := by rw [h1] at hpq'; linarith
  ext i
  fin_cases i
  exacts [h0, h1, h2]

end Skein.SLnCut.IsSweepWindow
