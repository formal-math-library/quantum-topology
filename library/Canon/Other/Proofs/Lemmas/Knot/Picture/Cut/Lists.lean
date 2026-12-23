import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.Runs
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Numbering the ends at a rim

A circle that the picture crosses transversally, at no crossing, meets it in finitely many points,
which can be numbered by their angles.

## Main results

* `Link.exists_isRimList`
-/

noncomputable section

open Set Function Filter Topology

namespace Canon.Link

variable {L : Link} {c : ℝ × ℝ} {r : ℝ}

/-- The parameters at which a component crosses a circle transversally are isolated. -/
lemma finite_rimParams (hne : ∀ i s, ((L.shadow i s).1 - c.1) ^ 2 + ((L.shadow i s).2 - c.2) ^ 2 =
      r ^ 2 → L.radialSpeed c i s ≠ 0) (i : Fin L.numComponents) :
    {s ∈ Icc (0 : ℝ) 1 |
      ((L.shadow i s).1 - c.1) ^ 2 + ((L.shadow i s).2 - c.2) ^ 2 = r ^ 2}.Finite := by
  set g : ℝ → ℝ := fun s => ((L.shadow i s).1 - c.1) ^ 2 + ((L.shadow i s).2 - c.2) ^ 2
  have hd : ∀ s, HasDerivAt g (2 * L.radialSpeed c i s) s := fun s => by
    have h := ((L.contDiff_shadow_infty i).differentiable (by simp) s).hasDerivAt
    have h₁ : HasDerivAt (fun t => (L.shadow i t).1) (deriv (L.shadow i) s).1 s := by
      simpa [comp_def] using
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s h
    have h₂ : HasDerivAt (fun t => (L.shadow i t).2) (deriv (L.shadow i) s).2 s := by
      simpa [comp_def] using
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s h
    refine (((h₁.sub_const c.1).pow 2).add ((h₂.sub_const c.2).pow 2)).congr_deriv ?_
    simp [radialSpeed]
    ring
  refine (isCompact_Icc.induction_on (p := fun K => (K ∩ {s | g s = r ^ 2}).Finite) (by simp)
    (fun K K' hKK' h => h.subset (inter_subset_inter_left _ hKK'))
    (fun K K' h h' => by rw [union_inter_distrib_right]; exact h.union h')
    fun s _ => ?_).subset fun s hs => ⟨hs.1, hs.2⟩
  have hev : ∀ᶠ t in 𝓝 s, g t = r ^ 2 → t = s := by
    by_cases hon : g s = r ^ 2
    · have := (hd s).eventually_ne (c := r ^ 2) (mul_ne_zero two_ne_zero (hne i s hon))
      rw [eventually_nhdsWithin_iff] at this
      filter_upwards [this] with t ht h
      by_contra hts
      exact ht hts h
    · filter_upwards [(hd s).continuousAt.eventually_ne hon] with t ht h
      exact absurd h ht
  obtain ⟨U, hU, hUs⟩ := hev.exists_mem
  exact ⟨U, mem_nhdsWithin_of_mem_nhds hU,
    (finite_singleton s).subset fun t ht => hUs t ht.1 ht.2⟩

/-- A circle crossed transversally, at no crossing, has its ends numbered by the angle. -/
theorem exists_isRimList (hr : 0 < r)
    (hne : ∀ i s, ((L.shadow i s).1 - c.1) ^ 2 + ((L.shadow i s).2 - c.2) ^ 2 = r ^ 2 →
      L.radialSpeed c i s ≠ 0)
    (hinj : ∀ i j s t, ((L.shadow i s).1 - c.1) ^ 2 + ((L.shadow i s).2 - c.2) ^ 2 = r ^ 2 →
      L.shadow i s = L.shadow j t → L.curve i s = L.curve j t) :
    ∃ (m : ℕ) (e : Fin m → PictureEnd), L.IsRimList c r e := by
  classical
  let T : Finset ((_ : Fin L.numComponents) × ℝ) :=
    Finset.univ.sigma fun i => (L.finite_rimParams hne i).toFinset
  let angle : EuclideanSpace ℝ (Fin 3) → ℝ := fun x =>
    Complex.arg ⟨x 0 - c.1, x 1 - c.2⟩
  let S : Finset ℝ := T.image fun p => angle (L.curve p.1 p.2)
  let θ := S.orderEmbOfFin rfl
  have hθ : ∀ j, ∃ i s, ((L.shadow i s).1 - c.1) ^ 2 + ((L.shadow i s).2 - c.2) ^ 2 = r ^ 2 ∧
      angle (L.curve i s) = θ j := fun j => by
    obtain ⟨p, hp, hpθ⟩ := Finset.mem_image.1 (S.orderEmbOfFin_mem rfl j)
    simp only [T, Finset.mem_sigma, Finite.mem_toFinset] at hp
    exact ⟨p.1, p.2, hp.2.2, hpθ⟩
  choose i s hon hangle using hθ
  -- a point over the circle is given back by its angle
  have hpolar : ∀ a u, ((L.shadow a u).1 - c.1) ^ 2 + ((L.shadow a u).2 - c.2) ^ 2 = r ^ 2 →
      L.shadow a u = (c.1 + r * Real.cos (angle (L.curve a u)),
        c.2 + r * Real.sin (angle (L.curve a u))) := fun a u h => by
    set z : ℂ := ⟨L.curve a u 0 - c.1, L.curve a u 1 - c.2⟩
    have hz : ‖z‖ = r := by
      rw [Complex.norm_def, Complex.normSq_apply]
      show Real.sqrt ((L.curve a u 0 - c.1) * (L.curve a u 0 - c.1) +
        (L.curve a u 1 - c.2) * (L.curve a u 1 - c.2)) = r
      rw [← pow_two, ← pow_two, show (L.curve a u 0 - c.1) ^ 2 + (L.curve a u 1 - c.2) ^ 2 =
        r ^ 2 from h, Real.sqrt_sq hr.le]
    refine Prod.ext ?_ ?_
    · show L.curve a u 0 = c.1 + r * Real.cos (Complex.arg z)
      rw [← hz, Complex.norm_mul_cos_arg z]; simp [z]
    · show L.curve a u 1 = c.2 + r * Real.sin (Complex.arg z)
      rw [← hz, Complex.norm_mul_sin_arg z]; simp [z]
  refine ⟨S.card, fun j => (L.curve (i j) (s j), decide (0 < L.radialSpeed c (i j) (s j))),
    fun j => ⟨i j, s j, rfl, hne _ _ (hon j), decide_eq_true_iff⟩, fun a u hu => ?_,
    θ, θ.strictMono, fun a b => ?_, fun j => ?_⟩
  · obtain ⟨j, hj⟩ : angle (L.curve a u) ∈ range θ := by
      rw [show range θ = (S : Set ℝ) from S.range_orderEmbOfFin rfl]
      refine Finset.mem_image.2 ⟨⟨a, Int.fract u⟩, ?_, ?_⟩
      · simp only [T, Finset.mem_sigma, Finite.mem_toFinset, Finset.mem_univ, true_and]
        refine ⟨⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩, ?_⟩
        rwa [show Int.fract u = u + ((-⌊u⌋ : ℤ) : ℝ) by rw [Int.fract]; push_cast; ring,
          L.shadow_add_int]
      · simp only
        rw [show Int.fract u = u + ((-⌊u⌋ : ℤ) : ℝ) by rw [Int.fract]; push_cast; ring,
          L.curve_add_int]
    refine ⟨j, hinj _ _ _ _ (hon j) ?_⟩
    rw [hpolar _ _ (hon j), hpolar _ _ hu, hangle, hj]
  · have ha := Complex.arg_le_pi ⟨(L.curve (i b) (s b)) 0 - c.1, (L.curve (i b) (s b)) 1 - c.2⟩
    have hb := Complex.neg_pi_lt_arg ⟨(L.curve (i a) (s a)) 0 - c.1, (L.curve (i a) (s a)) 1 - c.2⟩
    rw [show Complex.arg _ = θ b from hangle b] at ha
    rw [show Complex.arg _ = θ a from hangle a] at hb
    linarith
  · show L.shadow (i j) (s j) = _
    rw [hpolar _ _ (hon j), hangle]

end Canon.Link

end
