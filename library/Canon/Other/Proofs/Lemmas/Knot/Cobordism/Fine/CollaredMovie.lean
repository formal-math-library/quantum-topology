import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.EventMoves
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Nice.FineExistence
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Nice.Shifted
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Nice.StableGeneric

/-!
# Movies reached by isotopies fixed near the ends

Event moves depend on the surface near their time only. So if the ends of a surface are in general
position, the small shift that makes it fine may be switched off near the ends, and the surface is
isotopic by an isotopy fixed near the ends to one with a movie.

## Main results

* `LinkCobordism.HasEventMove.congr`;
* `LinkCobordism.exists_movie_isotopicRelCollars`.
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff

namespace Canon.LinkCobordism

variable {L₀ L₁ : Link} {T T' : LinkCobordism L₀ L₁}

/-- A diffeomorphism carries an oriented surface to only one. -/
theorem eq_of_image_eq {e : SpaceTime ≃ SpaceTime} (he : Differentiable ℝ e)
    (he' : Differentiable ℝ e.symm) {G G' : LinkCobordism L₀ L₁}
    (hG : G.carrier = e '' T.carrier) (hG' : G'.carrier = e '' T.carrier)
    (h : ∀ p u v, T.IsPositiveFrame p u v →
      G.IsPositiveFrame (e p) (fderiv ℝ e p u) (fderiv ℝ e p v))
    (h' : ∀ p u v, T.IsPositiveFrame p u v →
      G'.IsPositiveFrame (e p) (fderiv ℝ e p u) (fderiv ℝ e p v)) : G = G' := by
  refine eq_of_isPositiveFrame_imp (hG.trans hG'.symm) fun q c d hf => ?_
  obtain ⟨p, hp, rfl⟩ := hG ▸ mem_carrier_of_isPositiveFrame G hf
  obtain ⟨hc, hd⟩ := mem_tangentSpan_of_isPositiveFrame G hf
  rw [hG, mem_tangentSpan_image_iff he he', Equiv.symm_apply_apply] at hc hd
  have hback : ∀ z, fderiv ℝ e p (fderiv ℝ e.symm (e p) z) = z := fun z =>
    EndFixed.fderiv_apply_fderiv_symm he he' p z
  have hind : LinearIndependent ℝ ![fderiv ℝ e.symm (e p) c, fderiv ℝ e.symm (e p) d] := by
    have hi := linearIndependent_of_isPositiveFrame G hf
    rw [LinearIndependent.pair_iff] at hi ⊢
    intro x y hxy
    refine hi x y ?_
    have := congrArg (fderiv ℝ e p) hxy
    simpa [hback] using this
  rcases T.isPositiveFrame_or_swap hp hc hd hind with hT | hT
  · simpa [hback] using h' _ _ _ hT
  · exact absurd (by simpa [hback] using h _ _ _ hT) (G.not_isPositiveFrame_swap hf)

/-- Event moves depend only on the surface near their time. -/
theorem HasEventMove.congr {t c d : ℝ} (h : T.HasEventMove t) (ht : t ∈ Ioo c d)
    (hcd : Icc c d ⊆ Icc 0 1)
    (hagree : ∀ p u v, p.2 ∈ Icc c d → (T.IsPositiveFrame p u v ↔ T'.IsPositiveFrame p u v)) :
    T'.HasEventMove t := by
  intro ε hε
  obtain ⟨a, b, F, hta, hat, htb, hbt, hF, hmove⟩ := h (min ε (min (t - c) (d - t)))
    (lt_min hε (lt_min (sub_pos.2 ht.1) (sub_pos.2 ht.2)))
  have h1 := min_le_left ε (min (t - c) (d - t))
  have h2 := (min_le_right ε _).trans (min_le_left (t - c) (d - t))
  have h3 := (min_le_right ε _).trans (min_le_right (t - c) (d - t))
  refine ⟨a, b, F, by linarith, hat, htb, by linarith, hF, fun G himg hfr => ?_⟩
  have hc : 0 ≤ c := (hcd (left_mem_Icc.2 (ht.1.trans ht.2).le)).1
  have hd : d ≤ 1 := (hcd (right_mem_Icc.2 (ht.1.trans ht.2).le)).2
  obtain ⟨Φ, hΦ⟩ := hF.exists_map (L₀ := L₀) (L₁ := L₁) (by linarith) (by linarith)
  obtain ⟨hi, hf, -, -, htr⟩ := hΦ T
  obtain ⟨hi', hf', -⟩ := hΦ T'
  rw [eq_of_image_eq ((contDiff_apply_one hF.contDiff).differentiable (by simp))
    ((contDiff_symm_apply_one hF.contDiff_symm).differentiable (by simp)) himg hi' hfr hf']
  exact (hmove (Φ T) hi hf).congr (hat.trans htb).le (htr T' (Icc a b) fun p u v hp =>
    hagree p u v ⟨by linarith [hp.1], by linarith [hp.2]⟩)

private theorem exists_plateau {δ : ℝ} (hδ : 0 < δ) :
    ∃ (f : SpaceTime → ℝ) (C : ℝ), ContDiff ℝ ∞ f ∧ 1 ≤ C ∧
      (∀ j ≤ 2, ∀ p, ‖iteratedFDeriv ℝ j f p‖ ≤ C) ∧
      (∀ p : SpaceTime, p.2 ∉ Ioo δ (1 - δ) → f p = 0) ∧
      ∀ p : SpaceTime, p.2 ∈ Icc (2 * δ) (1 - 2 * δ) → f p = 1 := by
  let χ : ℝ → ℝ := fun t =>
    Real.smoothTransition ((t - δ) / δ) * Real.smoothTransition ((1 - δ - t) / δ)
  have hχ : ContDiff ℝ ∞ χ := by
    refine ContDiff.mul ?_ ?_ <;>
      exact Real.smoothTransition.contDiff.comp (by fun_prop)
  have h0 : ∀ t, t ∉ Ioo δ (1 - δ) → χ t = 0 := fun t ht => by
    rcases le_or_gt t δ with h | h
    · simp [χ, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.2 h) hδ.le)]
    · have : 1 - δ ≤ t := not_lt.1 fun h' => ht ⟨h, h'⟩
      simp [χ, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.2 this) hδ.le)]
  have hsupp : HasCompactSupport χ := HasCompactSupport.intro' (isCompact_Icc (a := δ) (b := 1 - δ))
    isClosed_Icc fun t ht => h0 t fun h => ht (Ioo_subset_Icc_self h)
  choose K hK using fun j : Fin 3 => (hχ.continuous_iteratedFDeriv (m := (j : ℕ))
    (by exact_mod_cast le_top)).bounded_above_of_compact_support (hsupp.iteratedFDeriv j)
  set C := max 1 (Finset.univ.sup' Finset.univ_nonempty K)
  refine ⟨fun p => χ p.2, C, hχ.comp contDiff_snd, le_max_left _ _, fun j hj p => ?_,
    fun p hp => h0 _ hp, fun p hp => ?_⟩
  · rw [show (fun p : SpaceTime => χ p.2) = χ ∘ ⇑(ContinuousLinearMap.snd ℝ
      (EuclideanSpace ℝ (Fin 3)) ℝ) from rfl,
      ContinuousLinearMap.iteratedFDeriv_comp_right _ hχ _ (by exact_mod_cast le_top)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans ((hK ⟨j, by omega⟩ p.2).trans
      ((Finset.le_sup' K (Finset.mem_univ _)).trans (le_max_right _ _)))
    exact Finset.prod_le_one (fun i _ => norm_nonneg _)
      fun i _ => ContinuousLinearMap.norm_snd_le ℝ (EuclideanSpace ℝ (Fin 3)) ℝ
  · simp [χ, Real.smoothTransition.one_of_one_le ((one_le_div hδ).2 (show δ ≤ p.2 - δ by
      linarith [hp.1])), Real.smoothTransition.one_of_one_le ((one_le_div hδ).2
      (show δ ≤ 1 - δ - p.2 by linarith [hp.2]))]

private theorem smul_isSmallShift {f : SpaceTime → ℝ} {C ε : ℝ} {v : SpaceTime → SpaceTime}
    (hf : ContDiff ℝ ∞ f) (hfC : ∀ j ≤ 2, ∀ p, ‖iteratedFDeriv ℝ j f p‖ ≤ C)
    (hv : IsSmallShift ε v) : IsSmallShift (4 * C * ε) fun p => f p • v p := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hfC 0 (by norm_num) 0)
  have hjet : ∀ j ≤ 2, ∀ x, ‖iteratedFDeriv ℝ j v x‖ ≤ ε := fun j hj x => by
    interval_cases j
    · rw [norm_iteratedFDeriv_zero]; exact hv.norm_le x
    · rw [norm_iteratedFDeriv_one]; exact hv.norm_fderiv_le x
    · rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
      exact hv.norm_fderiv_fderiv_le x
  have hbound : ∀ n ≤ 2, ∀ x, ‖iteratedFDeriv ℝ n (fun p => f p • v p) x‖ ≤ 4 * C * ε := by
    intro n hn x
    refine (norm_iteratedFDeriv_smul_le hf hv.contDiff x (n := n)
      (by exact_mod_cast le_top)).trans ((Finset.sum_le_sum fun i hi => ?_).trans
        (show ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * C * ε ≤ 4 * C * ε from ?_))
    · have hin : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      gcongr
      · exact hfC i (hin.trans hn) x
      · exact hjet _ (by omega) x
    · have := mul_nonneg hC hv.nonneg
      interval_cases n <;> norm_num [Finset.sum_range_succ, mul_assoc] <;> linarith
  refine ⟨hf.smul hv.contDiff, fun x => by simp [hv.apply_zero], fun x => by simp [hv.apply_one],
    fun p => by simpa using hbound 0 (by norm_num) p,
    fun p => by simpa [norm_iteratedFDeriv_one] using hbound 1 (by norm_num) p,
    fun p => by
      simpa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] using hbound 2 le_rfl p⟩

/-- A surface with ends in general position is isotopic, by an isotopy fixed near the ends, to one
with a movie inside, so with one between any drawings of the ends. -/
theorem exists_movie_isotopicRelCollars (S : LinkCobordism L₀ L₁)
    (h₀ : S.IsGenericOver 0 univ) (h₁ : S.IsGenericOver 1 univ) :
    ∃ T : LinkCobordism L₀ L₁, S.IsIsotopicRelCollars T ∧ T.HasMovieInside := by
  obtain ⟨ε₀, hε₀, hstart⟩ := h₀.exists_stable isClosed_univ
  obtain ⟨ε₁, hε₁, hfinish⟩ := h₁.exists_stable isClosed_univ
  obtain ⟨δ, hδ, hδ₀, hδ₁, hδ8⟩ : ∃ δ > 0, 6 * δ ≤ ε₀ ∧ 6 * δ ≤ ε₁ ∧ δ ≤ 1 / 16 :=
    ⟨min (1 / 16) (min ε₀ ε₁ / 6), lt_min (by norm_num) (div_pos (lt_min hε₀ hε₁) (by norm_num)),
      by linarith [min_le_right (1 / 16) (min ε₀ ε₁ / 6), min_le_left ε₀ ε₁],
      by linarith [min_le_right (1 / 16) (min ε₀ ε₁ / 6), min_le_right ε₀ ε₁], min_le_left _ _⟩
  obtain ⟨f, C, hf, hC, hfC, hf0, hf1⟩ := exists_plateau hδ
  set η := δ / (4 * C)
  have hη : 0 < η := by positivity
  have hηδ : η ≤ δ := div_le_self hδ.le (by linarith)
  obtain ⟨v, hv, hfine⟩ := exists_shift_forall_isFine (fun _ : Unit => S) (fun _ => h₀)
    (fun _ => h₁) hη
  obtain ⟨T, -, hTc, hTf, hT⟩ := hfine ()
  set w := fun p => f p • v p
  have hw : IsSmallShift δ w :=
    (smul_isSmallShift hf hfC hv).mono (mul_div_cancel₀ δ (by positivity : 4 * C ≠ 0)).le
  obtain ⟨U, V, hU, hV, hVU, hUV, hU0, hU1, hmul⟩ := exists_displacement_isotopy hw.contDiff
    fun x => NNReal.coe_le_coe.1 ((hw.norm_fderiv_le x).trans (by norm_num; linarith))
  obtain ⟨G, hG⟩ : ∃ G, S.IsShifted w G :=
    let ⟨G, _, hG⟩ := S.exists_isShifted hw (by linarith)
    ⟨G, hG⟩
  let F : ℝ → SpaceTime ≃ SpaceTime := fun s => ⟨U s, V s, hVU s, hUV s⟩
  have hiso : S.IsIsotopicRelCollars G := by
    refine ⟨F, hU, hV, Equiv.ext hU0, ⟨δ, hδ, fun s p hp => ?_⟩, ?_, fun p a b h => ?_⟩
    · obtain ⟨c, h⟩ := hmul s
      simp [F, h, w, hf0 p fun h => hp (Ioo_subset_Icc_self h)]
    · rw [hG.carrier_eq]
      exact image_congr fun q _ => hU1 q
    · have hD : fderiv ℝ (F 1) p = ContinuousLinearMap.id ℝ SpaceTime + fderiv ℝ w p := by
        rw [show ⇑(F 1) = fun q => q + w q from funext hU1]
        exact (hw.hasFDerivAt p).fderiv
      simpa [hD, show F 1 p = p + w p from hU1 p] using hG.isPositiveFrame p a b h
  have hagree : ∀ q a b, q.2 ∈ Icc (4 * δ) (1 - 4 * δ) →
      (T.IsPositiveFrame q a b ↔ G.IsPositiveFrame q a b) := fun q a b hq => by
    refine IsShifted.isPositiveFrame_iff_of_notMem ⟨hTc, hTf⟩ hG (hv.mono hηδ) hw
      (by linarith) (A := {p : SpaceTime | p.2 ∈ (Ioo (2 * δ) (1 - 2 * δ))ᶜ})
      (isOpen_Ioo.isClosed_compl.preimage continuous_snd) (fun p hp => ?_) ?_
    · simp only [mem_compl_iff, mem_ofPred_eq, not_not] at hp
      simp [w, hf1 p (Ioo_subset_Icc_self hp)]
    · intro hmem
      rw [Metric.mem_cthickening_iff] at hmem
      have hge : ENNReal.ofReal (3 / 2 * δ) ≤ Metric.infEDist q
          {p : SpaceTime | p.2 ∈ (Ioo (2 * δ) (1 - 2 * δ))ᶜ} := by
        refine Metric.le_infEDist.2 fun p hp => ?_
        rw [edist_dist]
        refine ENNReal.ofReal_le_ofReal ((?_ : 3 / 2 * δ ≤ |q.2 - p.2|).trans ?_)
        · by_contra hlt
          rw [not_le, abs_lt] at hlt
          exact hp ⟨by linarith [hq.1, hlt.2], by linarith [hq.2, hlt.1]⟩
        · rw [← Real.dist_eq]
          exact le_max_right _ _
      have := (ENNReal.ofReal_le_ofReal_iff hδ.le).1 (hge.trans hmem)
      linarith
  have hgenG : ∀ τ ∈ Icc (0 : ℝ) 1, τ ∉ Ioo (5 * δ) (1 - 5 * δ) → G.IsGenericOver τ univ := by
    intro τ hτ hτ'
    rcases le_or_gt τ (5 * δ) with h | h
    · exact hstart w (hw.mono (by linarith)) G hG.carrier_eq τ
        (by rw [sub_zero, abs_of_nonneg hτ.1]; linarith)
    · have : 1 - 5 * δ ≤ τ := not_lt.1 fun h' => hτ' ⟨h, h'⟩
      exact hfinish w (hw.mono (by linarith)) G hG.carrier_eq τ
        (abs_le.2 ⟨by linarith, by linarith [hτ.2]⟩)
  have hgen : ∀ τ ∈ Ioo (5 * δ) (1 - 5 * δ), T.IsGenericOver τ univ → G.IsGenericOver τ univ :=
    fun τ hτ h => h.congr_of_isOpen (isOpen_Ioo.preimage continuous_snd)
      (fun z hz _ => by simpa [mem_preimage, hz] using hτ) fun z hz =>
        (mem_carrier_congr hagree ⟨by linarith [hz.1], by linarith [hz.2]⟩).symm
  have hsing : ∀ t ∈ Icc (0 : ℝ) 1, ¬ G.IsGenericOver t univ →
      t ∈ Ioo (5 * δ) (1 - 5 * δ) ∧ ¬ T.IsGenericOver t univ := fun t ht hg =>
    have hI : t ∈ Ioo (5 * δ) (1 - 5 * δ) := by_contra fun h => hg (hgenG t ht h)
    ⟨hI, fun h => hg (hgen t hI h)⟩
  obtain ⟨T', hGT', hmov⟩ := G.exists_movie_of_hasEventMove
    (h₀.of_isIsotopicRelBoundary (.inl rfl) hiso.isIsotopicRelBoundary)
    (h₁.of_isIsotopicRelBoundary (.inr rfl) hiso.isIsotopicRelBoundary)
    (hT.finite.subset fun t ⟨ht, hg⟩ => ⟨ht, (hsing t ht hg).2⟩) fun t ht hg =>
      (hT.hasEventMove ht (hsing t ht hg).2).congr (c := 4 * δ) (d := 1 - 4 * δ)
        ⟨by linarith [(hsing t ht hg).1.1], by linarith [(hsing t ht hg).1.2]⟩
        (Icc_subset_Icc (by linarith) (by linarith)) hagree
  exact ⟨T', hiso.trans hGT', hmov⟩

end Canon.LinkCobordism
