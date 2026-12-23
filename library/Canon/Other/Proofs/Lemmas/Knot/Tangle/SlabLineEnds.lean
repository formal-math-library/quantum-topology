import Canon.Other.Proofs.Lemmas.Analysis.MonotoneExtension
import Canon.Other.Proofs.Lemmas.Analysis.SmoothExtension
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabFramedPoints
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabBox
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabNumbering
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabStraightening
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Bands on the standard lines near the faces

A slab band that runs on the standard vertical lines near both faces, framed by the line of sight,
is a straight band after a change of its parameters.

## Main results

* `Canon.IsSlabBand.exists_straight_of_lines`
-/

noncomputable section

open scoped ContDiff
open Set Filter Topology Function

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {n m a l : ℕ} {e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m} {γ W : Fin a ⊕ Fin l → ℝ → E}

/-- An increasing germ fixing a point has an inverse germ with the same properties. -/
private lemma exists_inverse_fixing {G : ℝ → ℝ} {b : ℝ} (hG : ContDiff ℝ ∞ G) (hb : G b = b)
    (hpos : 0 < deriv G b) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ ψ b = b ∧ 0 < deriv ψ b ∧ ∀ᶠ t in 𝓝 b, G (ψ t) = t := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
    ((hG.continuous_deriv (by simp)).continuousAt.eventually_const_lt hpos)
  obtain ⟨H, hH, hHd, hHs, hHe⟩ := exists_extension_deriv_pos isOpen_univ
    (show b - r / 2 ≤ b + r / 2 by linarith) (subset_univ _) hG.contDiffOn fun t ht => hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2])
  set k := ((strictMono_of_deriv_pos hHd).orderIsoOfSurjective H hHs).toHomeomorph
  have hk : ContDiff ℝ ∞ k.symm := k.contDiff_symm_deriv (f' := deriv H) (fun x => (hHd x).ne')
    (fun x => (hH.differentiable (by simp) x).hasDerivAt) hH
  have hkb : k.symm b = b := by
    have h : H b = b := (hHe ⟨by linarith, by linarith⟩).trans hb
    exact (congrArg k.symm h.symm).trans (k.symm_apply_apply b)
  have hinv : ∀ t, H (k.symm t) = t := k.apply_symm_apply
  refine ⟨⇑k.symm, hk, hkb, ?_, ?_⟩
  · have hc := (hH.differentiable (by simp) (k.symm b)).hasDerivAt.comp b
      (hk.differentiable (by simp) b).hasDerivAt
    rw [funext hinv (f := H ∘ ⇑k.symm) (g := id)] at hc
    have h := hc.unique (hasDerivAt_id b)
    exact (mul_pos_iff_of_pos_left (hHd _)).1 (h.symm ▸ one_pos)
  · have hI : Icc (b - r / 2) (b + r / 2) ∈ 𝓝 (k.symm b) := by
      rw [hkb]; exact Icc_mem_nhds (by linarith) (by linarith)
    filter_upwards [hk.continuous.continuousAt.preimage_mem_nhds hI] with t ht
    exact (hHe ht).symm.trans (hinv t)

/-- A strictly increasing map of a finite linear order of indices to itself is the identity. -/
private lemma strictMono_eq_id {f : Fin n → Fin n} (hf : StrictMono f) : f = id :=
  (hf.range_inj strictMono_id).1
    ((Finite.injective_iff_surjective.1 hf.injective).range_eq.trans range_id.symm)

/-- At each end the band starts on the standard line of that end. -/
private lemma IsSlabBand.eventually_on_line (h : IsSlabBand e γ W) {η : ℝ} (hη : 0 < η)
    (hbot : ∀ d, ∀ t ∈ slabTimes d, γ d t 2 ≤ η →
      W d t = sightVector ∧ ∃ j : Fin n, γ d t 0 = ((j : ℕ) : ℝ) + 1 ∧ γ d t 1 = 0)
    (htop : ∀ d, ∀ t ∈ slabTimes d, 1 - η ≤ γ d t 2 →
      W d t = sightVector ∧ ∃ j : Fin m, γ d t 0 = ((j : ℕ) : ℝ) + 1 ∧ γ d t 1 = 0)
    (i : Fin a) (b : Fin 2) :
    γ (.inl i) ((b : ℕ) : ℝ) = tangleBoundaryPoint (e (i, b)) ∧
      ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] ((b : ℕ) : ℝ),
        γ (.inl i) t 0 = tangleBoundaryPoint (e (i, b)) 0 ∧ γ (.inl i) t 1 = 0 ∧
          W (.inl i) t = sightVector := by
  have hb : ∀ b : Fin 2, ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := fun b => by fin_cases b <;> simp
  have hlev : ∀ (i : Fin a) (b : Fin 2), γ (.inl i) ((b : ℕ) : ℝ) 2 =
      if (e (i, b)).isRight then 1 else 0 := fun i b => by
    rw [h.end_height, tangleBoundaryPoint_two]
  -- the index of an end
  choose g hg using fun j : Fin n => (hbot (.inl (e.symm (.inl j)).1) _ (hb (e.symm (.inl j)).2)
    (by rw [hlev, Prod.mk.eta, e.apply_symm_apply]; simpa using hη.le)).2
  choose g' hg' using fun j : Fin m => (htop (.inl (e.symm (.inr j)).1) _ (hb (e.symm (.inr j)).2)
    (by rw [hlev, Prod.mk.eta, e.apply_symm_apply]; simp; linarith)).2
  have hgi : g = id := strictMono_eq_id fun j k hjk => by
    have := h.bottom_strictMono hjk
    simpa [hg] using this
  have hgi' : g' = id := strictMono_eq_id fun j k hjk => by
    have := h.top_strictMono hjk
    simpa [hg'] using this
  have hend : γ (.inl i) ((b : ℕ) : ℝ) = tangleBoundaryPoint (e (i, b)) := by
    have h2 := h.end_height i b
    rcases hp : e (i, b) with j | j <;> rw [hp] at h2
    · have hj := hg j
      rw [show e.symm (.inl j) = (i, b) from e.symm_apply_eq.2 hp.symm, hgi] at hj
      ext k
      fin_cases k
      exacts [by simpa [tangleBoundaryPoint] using hj.1, by simpa [tangleBoundaryPoint] using hj.2,
        h2]
    · have hj := hg' j
      rw [show e.symm (.inr j) = (i, b) from e.symm_apply_eq.2 hp.symm, hgi'] at hj
      ext k
      fin_cases k
      exacts [by simpa [tangleBoundaryPoint] using hj.1, by simpa [tangleBoundaryPoint] using hj.2,
        h2]
  refine ⟨hend, ?_⟩
  have hc : ∀ k : Fin 3, Tendsto (fun t => γ (.inl i) t k) (𝓝[Icc (0 : ℝ) 1] ((b : ℕ) : ℝ))
      (𝓝 (tangleBoundaryPoint (e (i, b)) k)) := fun k => by
    have := (((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.continuousAt).comp_continuousWithinAt
      ((h.smooth (.inl i)).continuousOn _ (hb b))).tendsto
    simpa [Function.comp_def, hend, slabTimes] using this
  have hnat : ∀ {j k : ℕ} {x : ℝ}, x = (j : ℝ) + 1 → |x - ((k : ℝ) + 1)| < 1 → x = (k : ℝ) + 1 :=
    fun {j k x} hx hlt => by
      rw [hx] at hlt ⊢
      have : |((j : ℤ) : ℝ) - ((k : ℤ) : ℝ)| < 1 := by
        push_cast; rwa [add_sub_add_right_eq_sub] at hlt
      have : |(j : ℤ) - k| < 1 := by exact_mod_cast this
      rw [abs_lt] at this
      rw [show j = k by omega]
  have hnear := (Metric.tendsto_nhds.1 (hc 0)) 1 one_pos
  rcases hp : e (i, b) with j | j <;> simp only [hp] at hc hnear ⊢
  · filter_upwards [self_mem_nhdsWithin, hnear,
      (hc 2).eventually_lt_const (u := η) (by simpa [tangleBoundaryPoint] using hη)] with t ht h0 h2
    obtain ⟨hW, k, hk0, hk1⟩ := hbot (.inl i) t ht h2.le
    refine ⟨?_, hk1, hW⟩
    simpa [tangleBoundaryPoint] using hnat hk0 (k := (j : ℕ))
      (by simpa [tangleBoundaryPoint, Real.dist_eq] using h0)
  · filter_upwards [self_mem_nhdsWithin, hnear, (hc 2).eventually_const_lt (u := 1 - η)
      (by simpa [tangleBoundaryPoint] using hη)] with t ht h0 h2
    obtain ⟨hW, k, hk0, hk1⟩ := htop (.inl i) t ht h2.le
    refine ⟨?_, hk1, hW⟩
    simpa [tangleBoundaryPoint] using hnat hk0 (k := (j : ℕ))
      (by simpa [tangleBoundaryPoint, Real.dist_eq] using h0)

/-- A slab band that runs on the standard lines near both faces is a straight band after a change
of its parameters. -/
theorem IsSlabBand.exists_straight_of_lines (h : IsSlabBand e γ W) {η : ℝ} (hη : 0 < η)
    (hbot : ∀ d, ∀ t ∈ slabTimes d, γ d t 2 ≤ η →
      W d t = sightVector ∧ ∃ j : Fin n, γ d t 0 = ((j : ℕ) : ℝ) + 1 ∧ γ d t 1 = 0)
    (htop : ∀ d, ∀ t ∈ slabTimes d, 1 - η ≤ γ d t 2 →
      W d t = sightVector ∧ ∃ j : Fin m, γ d t 0 = ((j : ℕ) : ℝ) + 1 ∧ γ d t 1 = 0) :
    ∃ γ' W', IsStraightBand e γ' W' ∧ SlabHomotopic e (γ, W) (γ', W') ∧
      slabFramedPoints γ' W' = slabFramedPoints γ W := by
  have hb : ∀ b : Fin 2, ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := fun b => by fin_cases b <;> simp
  -- the inverse of the level at an end
  have hgerm : ∀ i (b : Fin 2), ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ ψ ((b : ℕ) : ℝ) = ((b : ℕ) : ℝ) ∧
      0 < deriv ψ ((b : ℕ) : ℝ) ∧ ∀ᶠ t in 𝓝 ((b : ℕ) : ℝ), ψ t ∈ Icc (0 : ℝ) 1 →
        γ (.inl i) (ψ t) 2 =
          tangleBoundaryPoint (e (i, b)) 2 + faceSign (e (i, b)) * slabEndParam b t := by
    intro i b
    have hs : ContDiffOn ℝ ∞ (fun t => γ (.inl i) t 2) (Icc 0 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp_contDiffOn (h.smooth (.inl i))
    obtain ⟨g, hg, hge⟩ := exists_contDiff_eqOn_Icc zero_lt_one hs
    set p := e (i, b)
    set s : ℝ := faceSign p * endDir b
    set G : ℝ → ℝ := fun t => s * (g t - tangleBoundaryPoint p 2) + ((b : ℕ) : ℝ)
    have hss : s * s = 1 := by
      show faceSign p * endDir b * (faceSign p * endDir b) = 1
      rw [mul_mul_mul_comm, faceSign_mul_self, endDir_mul_self, one_mul]
    have hGb : G ((b : ℕ) : ℝ) = ((b : ℕ) : ℝ) := by
      simp [G, hge (hb b), h.end_height i b, p]
    have hd : deriv g ((b : ℕ) : ℝ) =
        derivWithin (γ (.inl i)) (Icc (0 : ℝ) 1) ((b : ℕ) : ℝ) 2 := by
      have hu := uniqueDiffOn_Icc_zero_one _ (hb b)
      rw [← (hg.differentiable (by simp) _).derivWithin hu]
      exact (derivWithin_congr hge (hge (hb b))).trans
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivWithinAt _
          ((h.smooth (.inl i)).differentiableOn (by simp) _ (hb b)).hasDerivWithinAt
            |>.derivWithin hu)
    obtain ⟨ψ, hψ, hψb, hψd, hψG⟩ := exists_inverse_fixing (G := G)
      ((contDiff_const.mul (hg.sub contDiff_const)).add contDiff_const) hGb (by
        rw [((((hg.differentiable (by simp) _).hasDerivAt).sub_const _).const_mul s |>.add_const _
          ).deriv, hd]
        have := h.transverse i b
        simpa [s, p, mul_assoc] using this)
    refine ⟨ψ, hψ, hψb, hψd, hψG.mono fun t ht hI => ?_⟩
    refine (hge hI).symm.trans ?_
    simp only [G] at ht
    have e1 : g (ψ t) - tangleBoundaryPoint p 2 = s * (t - ((b : ℕ) : ℝ)) := by
      have := congrArg (fun x => s * (x - ((b : ℕ) : ℝ))) ht
      simp only [add_sub_cancel_right] at this
      rwa [← mul_assoc, hss, one_mul] at this
    simp only [s, mul_assoc] at e1
    rw [slabEndParam]
    linarith
  choose ψ hψ hψb hψd hψev using hgerm
  -- the change of parameters
  have hchange : ∀ i, ∃ H : ℝ → ℝ, ContDiff ℝ ∞ H ∧ (∀ t, 0 < deriv H t) ∧
      (∀ b : Fin 2, H ((b : ℕ) : ℝ) = ((b : ℕ) : ℝ)) ∧
      ∀ b : Fin 2, ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] ((b : ℕ) : ℝ), H t = ψ i b t := by
    intro i
    have h0 := hψb i 0
    have h1 := hψb i 1
    have d0 := hψd i 0
    have d1 := hψd i 1
    simp only [Fin.val_zero, Nat.cast_zero, Fin.val_one, Nat.cast_one] at h0 h1 d0 d1
    obtain ⟨k, hk, hk0, hk1, hkd⟩ := exists_increasing_germs zero_lt_one isOpen_univ (mem_univ _)
      (hψ i 0).contDiffOn isOpen_univ (mem_univ _) (hψ i 1).contDiffOn d0 d1
      (by rw [h0, h1]; exact one_pos)
    obtain ⟨H, hH, hHd, -, hHe⟩ := exists_extension_deriv_pos isOpen_univ
      (zero_le_one (α := ℝ)) (subset_univ _) hk.contDiffOn hkd
    refine ⟨H, hH, hHd, fun b => ?_, fun b => ?_⟩
    · rw [hHe (hb b)]
      fin_cases b
      exacts [by simpa using hk0.eq_of_nhds.trans h0, by simpa using hk1.eq_of_nhds.trans h1]
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        (show ∀ᶠ t in 𝓝 ((b : ℕ) : ℝ), k t = ψ i b t by
          fin_cases b
          exacts [by simpa [EventuallyEq] using hk0, by simpa [EventuallyEq] using hk1])]
        with t ht ht'
      exact (hHe ht).trans ht'
  choose H hH hHd hHb hHψ using hchange
  set φ : Fin a ⊕ Fin l → ℝ → ℝ := Sum.elim H fun _ => id with hφdef
  have hφ : IsSlabParam φ :=
    ⟨by rintro (i | i); exacts [hH i, contDiff_id],
      by rintro (i | i) t; exacts [hHd i t, by simp [φ]], hHb, fun i t => rfl⟩
  have hband := h.comp_param hφ
  have hline : ∀ i (b : Fin 2), ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] ((b : ℕ) : ℝ),
      γ (.inl i) (H i t) = endLine (e (i, b)) (slabEndParam b t) ∧
        W (.inl i) (H i t) = sightVector := by
    intro i b
    have hmaps : Tendsto (H i) (𝓝[Icc (0 : ℝ) 1] ((b : ℕ) : ℝ))
        (𝓝[Icc (0 : ℝ) 1] ((b : ℕ) : ℝ)) := by
      have := (hH i).continuous.continuousWithinAt.tendsto_nhdsWithin (x := ((b : ℕ) : ℝ))
        (hφ.mapsTo (.inl i))
      rwa [hHb i b] at this
    filter_upwards [self_mem_nhdsWithin, hmaps.eventually (h.eventually_on_line hη hbot htop i b).2,
      hHψ i b, nhdsWithin_le_nhds (hψev i b)] with t ht ⟨e0, e1, eW⟩ hHt hev
    refine ⟨?_, eW⟩
    have e2 := hev (hHt ▸ hφ.mapsTo (.inl i) ht)
    rw [← hHt] at e2
    have hy : tangleBoundaryPoint (e (i, b)) 1 = 0 := by
      rcases e (i, b) with j | j <;> simp [tangleBoundaryPoint]
    ext k
    fin_cases k
    exacts [by simpa [endLine] using e0, by simpa [endLine, hy] using e1,
      by simpa [endLine] using e2]
  obtain ⟨μ, hμ0, hμ1, hμ⟩ : ∃ μ > (0 : ℝ), μ < 1 / 2 ∧ ∀ i (b : Fin 2), ∀ t ∈ Icc (0 : ℝ) 1,
      |t - ((b : ℕ) : ℝ)| < μ → γ (.inl i) (H i t) = endLine (e (i, b)) (slabEndParam b t) ∧
        W (.inl i) (H i t) = sightVector := by
    have key : ∀ i (b : Fin 2), ∀ᶠ μ in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, |t - ((b : ℕ) : ℝ)| < μ →
        γ (.inl i) (H i t) = endLine (e (i, b)) (slabEndParam b t) ∧
          W (.inl i) (H i t) = sightVector := fun i b => by
      obtain ⟨r, hr, hr'⟩ := Metric.mem_nhdsWithin_iff.1 (hline i b)
      filter_upwards [Ioo_mem_nhdsGT hr] with μ hμ t ht htμ
      exact hr' ⟨by rw [Metric.mem_ball, Real.dist_eq]; linarith [hμ.2], ht⟩
    obtain ⟨μ, hμ, hI⟩ := ((eventually_all.2 fun i => eventually_all.2 (key i)).and
      (Ioo_mem_nhdsGT (one_half_pos (α := ℝ)))).exists
    exact ⟨μ, hI.1, hI.2, hμ⟩
  set γ₁ : Fin a ⊕ Fin l → ℝ → E := fun c t => γ c (φ c t)
  set W₁ : Fin a ⊕ Fin l → ℝ → E := fun c t => W c (φ c t)
  have hIco : ∀ t ∈ Ico (0 : ℝ) μ, t ∈ Icc (0 : ℝ) 1 ∧ |t - (((0 : Fin 2) : ℕ) : ℝ)| < μ :=
    fun t ht => ⟨⟨ht.1, by linarith [ht.2]⟩, by simp [abs_of_nonneg ht.1, ht.2]⟩
  have hIoc : ∀ t ∈ Ioc (1 - μ) 1, t ∈ Icc (0 : ℝ) 1 ∧ |t - (((1 : Fin 2) : ℕ) : ℝ)| < μ :=
    fun t ht => ⟨⟨by linarith [ht.1], ht.2⟩, by
      rw [Fin.val_one, Nat.cast_one, abs_lt]; constructor <;> linarith [ht.1, ht.2]⟩
  have hpull : ContDiff ℝ ∞ fun t : ℝ => (((0 : ℝ), t) : ℝ × ℝ) := contDiff_const.prodMk contDiff_id
  have hpair : ∀ {f : ℝ → E}, ContDiffOn ℝ ∞ f (Icc 0 1) →
      ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => f p.2) (univ ×ˢ Icc (0 : ℝ) 1) := fun hf =>
    hf.comp contDiff_snd.contDiffOn fun p hp => hp.2
  refine ⟨extendEnds e γ₁, extendSlabField W₁,
    ⟨hband.congr extendEnds_eqOn extendSlabField_eqOn, ?_, ?_, μ, hμ0, fun i b t ht => ?_⟩, ?_, ?_⟩
  · rintro (i | i)
    · exact (contDiff_extension (hpair (hband.smooth (.inl i)))
        ((contDiff_endLine _).comp ((contDiff_slabEndParam 0).comp contDiff_snd))
        ((contDiff_endLine _).comp ((contDiff_slabEndParam 1).comp contDiff_snd)) hμ0 hμ1
        (fun _ t ht => (hμ i 0 t (hIco t ht).1 (hIco t ht).2).1)
        (fun _ t ht => (hμ i 1 t (hIoc t ht).1 (hIoc t ht).2).1)).comp hpull
    · exact contDiffOn_univ.1 (hband.smooth (.inr i))
  · rintro (i | i)
    · exact (contDiff_extension (hpair (hband.smooth_field (.inl i))) contDiff_const contDiff_const
        hμ0 hμ1 (fun _ t ht => (hμ i 0 t (hIco t ht).1 (hIco t ht).2).2)
        (fun _ t ht => (hμ i 1 t (hIoc t ht).1 (hIoc t ht).2).2)).comp hpull
    · exact contDiffOn_univ.1 (hband.smooth_field (.inr i))
  · have ht' := abs_lt.1 ht
    simp only [extendEnds, extendSlabField]
    obtain rfl | rfl : b = 0 ∨ b = 1 := by fin_cases b <;> simp
    · simp only [Fin.val_zero, Nat.cast_zero, sub_zero] at ht'
      simp only [if_neg (show ¬ 1 < t by linarith)]
      by_cases h0 : t < 0
      · simp [h0]
      · simp only [if_neg h0]
        exact hμ i 0 t ⟨not_lt.1 h0, by linarith⟩ ht
    · simp only [Fin.val_one, Nat.cast_one] at ht'
      simp only [if_neg (show ¬ t < 0 by linarith)]
      by_cases h1 : 1 < t
      · simp [h1]
      · simp only [if_neg h1]
        exact hμ i 1 t ⟨by linarith, not_lt.1 h1⟩ ht
  · exact (SlabHomotopic.comp_param h hφ).symm.trans
      (SlabHomotopic.of_eqOn hband extendEnds_eqOn extendSlabField_eqOn)
  · have himg : ∀ c, φ c '' slabTimes c = slabTimes c := by
      rintro (i | i)
      · refine (hφ.mapsTo (.inl i)).image_subset.antisymm fun y hy => ?_
        refine intermediate_value_Icc zero_le_one (hH i).continuous.continuousOn ?_
        simpa [slabTimes, show H i 0 = 0 by simpa using hHb i 0,
          show H i 1 = 1 by simpa using hHb i 1] using hy
      · exact image_id _
    simp only [slabFramedPoints]
    refine iUnion_congr fun c => ?_
    conv_rhs => rw [← himg c]
    rw [image_image]
    exact image_congr fun t ht =>
      Prod.ext (extendEnds_eqOn (γ := γ₁) c ht) (extendSlabField_eqOn (W := W₁) c ht)

end Canon

end
