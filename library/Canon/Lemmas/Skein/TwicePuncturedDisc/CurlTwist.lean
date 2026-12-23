/-
The twist formula for the kinked outer loop of the twice punctured disc.
-/
import Canon.Lemmas.Skein.ThreadFamily
import Canon.Lemmas.Skein.ThreadIsotopy
import Canon.Lemmas.Skein.TwicePuncturedDisc.CurlGerm
import Canon.Lemmas.Skein.TwicePuncturedDisc.HelixTwist

/-!
# The twist formula for the kinked outer loop

Threading the Chebyshev polynomial `T_N` along the kinked outer loop `curlLoop` of the twice
punctured disc is a scalar multiple of threading it along the outer loop, when `A ^ (4 N) = 1`.
The proof joins the pieces of the neighbouring files:

* the kinked loop is squeezed into the collar of the outer loop
  (`Skein.TwicePuncturedDisc.thread_curlLoop_eq_collar`);
* in the coordinates of the collar covering, the squeezed band is isotopic to the helix band of
  slope `(1, 1)` (`Skein.TwicePuncturedDisc.isotopicB_helix_curlBand`);
* the helix bands are the images of the bands over the curves of slopes `(1, 1)` and `(1, 0)` of
  the torus under the shell, an embedding of the thickened torus which kills the meridian, so
  that the twist formula of the torus applies (`Skein.thread_comp_torusSlopeBand_one_one`);
* the helix band of slope `(1, 0)` is a straight band over the outer loop.

## Main results

* `Skein.TwicePuncturedDisc.thread_helixBand_one_zero`: threading along the image of the helix
  band of slope `(1, 0)` is threading along the outer loop.
* `Skein.TwicePuncturedDisc.thread_curlLoop_eq_helix`: threading along the kinked outer loop is
  threading along the image of the helix band of slope `(1, 1)`.
* `Skein.TwicePuncturedDisc.thread_curlLoop_of_regular`: the twist formula, over a ring in which
  `A ^ (4 N) = 1` and `A⁴ - 1` acts injectively on the skein module.
* `Skein.TwicePuncturedDisc.thread_curlLoop_of_ne_one`: the twist formula over `ℂ`, when `ξ⁴` is
  a primitive `N`-th root of unity and `N ≠ 1`.
* `Skein.TwicePuncturedDisc.thread_curlLoop`: the twist formula over `ℂ`, when `ξ⁴` is a
  primitive `N`-th root of unity.  For `N = 1` it is the framing relation for one twist of the
  outer loop (`Skein.TwicePuncturedDisc.thread_X_helix_one_one`).
-/

open Real Set TopologicalSpace Polynomial
open scoped Manifold ContDiff

noncomputable section

namespace Skein.TwicePuncturedDisc

/-! ### The straight band -/

/-- The radial profile `(1 - u) exp t + u t / 4` between the exponential and a linear function
is increasing. -/
theorem straightProfile_lt {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {t t' : ℝ} (h : t < t') :
    (1 - u) * Real.exp t + u * (t / 4) < (1 - u) * Real.exp t' + u * (t' / 4) := by
  have h1 : Real.exp t < Real.exp t' := Real.exp_lt_exp.2 h
  rcases hu.1.eq_or_lt with rfl | hpos
  · simpa using h1
  · have e1 : 0 ≤ (1 - u) * (Real.exp t' - Real.exp t) :=
      mul_nonneg (sub_nonneg.2 hu.2) (sub_nonneg.2 h1.le)
    have e2 : 0 < u * (t' - t) := mul_pos hpos (sub_pos.2 h)
    linarith

/-- The straight bands along the third axis of the coordinates of the collar covering, with the
radial profiles between the exponential and a linear function, are bands modulo the lattice. -/
theorem isBandFamilyMod_straight {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsBandFamilyMod collarLattice fun _ : Fin 1 => fun x : ℝ × ℝ =>
      (!₂[(1 - u) * Real.exp x.2 + u * (x.2 / 4), 0, x.1] : EuclideanSpace ℝ (Fin 3)) := by
  have hsm : ContDiff ℝ ∞ fun x : ℝ × ℝ =>
      (!₂[(1 - u) * Real.exp x.2 + u * (x.2 / 4), 0, x.1] : EuclideanSpace ℝ (Fin 3)) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact (contDiff_const.mul (Real.contDiff_exp.comp contDiff_snd)).add
        (contDiff_const.mul (contDiff_snd.div_const 4))
    · exact contDiff_const
    · exact contDiff_fst
  refine ⟨fun _ => hsm, fun _ s t => ?_, fun _ s t _ => ?_, fun i j s t s' t' _ _ h => ?_⟩
  · exact (mem_collarLattice_iff _).2 ⟨1, by simp, by simp, by simp⟩
  · have hT : HasDerivAt (fun r : ℝ => (!₂[(1 - u) * Real.exp t + u * (t / 4), 0, r] :
        EuclideanSpace ℝ (Fin 3))) !₂[0, 0, 1] s :=
      hasDerivAt_euclidean_three (hasDerivAt_const s _) (hasDerivAt_const s _) (hasDerivAt_id s)
    have hW : HasDerivAt (fun r : ℝ => (!₂[(1 - u) * Real.exp r + u * (r / 4), 0, s] :
        EuclideanSpace ℝ (Fin 3))) !₂[(1 - u) * Real.exp t + u * (1 / 4), 0, 0] t :=
      hasDerivAt_euclidean_three
        (((Real.hasDerivAt_exp t).const_mul (1 - u)).add
          (((hasDerivAt_id t).div_const 4).const_mul u))
        (hasDerivAt_const t _) (hasDerivAt_const t _)
    refine injective_fderiv_of_hasDerivAt (hsm.differentiable (by simp) _) hT hW
      fun a b hab => ?_
    have h0 := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v.ofLp) hab) 0
    have h2 := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v.ofLp) hab) 2
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, mul_zero,
      mul_one, zero_add, add_zero] at h0 h2
    have hpos : 0 < (1 - u) * Real.exp t + u * (1 / 4) := by
      have e1 : 0 ≤ (1 - u) * Real.exp t := mul_nonneg (sub_nonneg.2 hu.2) (Real.exp_pos t).le
      rcases hu.1.eq_or_lt with rfl | hpos
      · simpa using Real.exp_pos t
      · linarith
    exact ⟨h2, (mul_eq_zero.1 h0).resolve_right hpos.ne'⟩
  · obtain ⟨k, h0, -, h2⟩ := (mem_collarLattice_iff _).1 h
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] at h0 h2
    refine ⟨Subsingleton.elim i j, ?_, -k, by push_cast; linarith⟩
    rcases lt_trichotomy t t' with hlt | heq | hgt
    · exact absurd h0 (by have := straightProfile_lt hu hlt; linarith)
    · exact heq
    · exact absurd h0 (by have := straightProfile_lt hu hgt; linarith)

variable {R : Type*} [CommRing R]

/-- **The straight piece.**  Threading polynomials along the image under the collar covering of
the helix band of slope `(1, 0)`, a straight band along the third axis, is threading them along
the outer loop. -/
theorem thread_helixBand_one_zero (A : Rˣ) (P : Fin 1 → R[X]) :
    threadFamily (thickenedOrientation orientation) A P
        (fun _ => fun x => collarCover (helixBand 1 0 x)) =
      threadFamily (thickenedOrientation orientation) A P fun _ => outerLoop := by
  have hB : ∀ i : Fin 1, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      fun p : ℝ × ℝ × ℝ => collarCover
        !₂[(1 - p.1) * Real.exp p.2.2 + p.1 * (p.2.2 / 4), 0, p.2.1] := by
    intro i
    refine contMDiff_collarCover.comp (ContDiff.contMDiff ?_)
    rw [contDiff_euclidean]
    intro k
    fin_cases k
    · exact ((contDiff_const.sub contDiff_fst).mul
        (Real.contDiff_exp.comp (contDiff_snd.comp contDiff_snd))).add
        (contDiff_fst.mul ((contDiff_snd.comp contDiff_snd).div_const 4))
    · exact contDiff_const
    · exact contDiff_fst.comp contDiff_snd
  have key := thread_eq_of_family (thickenedOrientation orientation) A
    (B := fun u _ x => collarCover !₂[(1 - u) * Real.exp x.2 + u * (x.2 / 4), 0, x.1]) hB
    (fun u hu => isLatticeCover_collarCover.isBandFamily (isBandFamilyMod_straight hu)) P
  have e0 : (fun (_ : Fin 1) (x : ℝ × ℝ) => collarCover (helixBand 1 0 x)) =
      fun _ x => collarCover !₂[(1 - 0) * Real.exp x.2 + 0 * (x.2 / 4), 0, x.1] := by
    funext _ x
    congr 1
    unfold helixBand
    congr 1
    ext k
    fin_cases k <;> simp
  have e1 : (fun (_ : Fin 1) => outerLoop) =
      fun _ x => collarCover !₂[(1 - 1) * Real.exp x.2 + 1 * (x.2 / 4), 0, x.1] := by
    funext _ x
    rw [← collarCover_straight]
    congr 1
    congr 1
    ext k
    fin_cases k <;> simp
  rw [e0, e1]
  exact key

/-! ### The twist formula -/

/-- The image under the collar covering of the helix band of slope `(1, 1)` is a family of
bands. -/
theorem isBandFamily_collarCover_helixBand :
    IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ)) fun _ : Fin 1 => fun x =>
      collarCover (helixBand 1 1 x) := by
  have h := (isBandFamily_torusSlopeBand (isCoprime_one_left :
    IsCoprime (1 : ℤ) 1)).comp_of_preserves contMDiff_shell injective_shell preserves_shell
  simpa only [shell_torusSlopeBand] using h

/-- **The kinked outer loop is the curve of slope `(1, 1)` of the shell.**  Threading a
polynomial along the kinked outer loop is threading it along the image under the collar covering
of the helix band of slope `(1, 1)`. -/
theorem thread_curlLoop_eq_helix (A : Rˣ) (p : R[X]) :
    threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => p) (fun _ => curlLoop) =
      threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => p)
        fun _ => fun x => collarCover (helixBand 1 1 x) := by
  let L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ) :=
    ⟨bandSet fun _ : Fin 1 => fun x => collarCover (helixBand 1 1 x), 1, _,
      isBandFamily_collarCover_helixBand, rfl⟩
  let L' : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ) :=
    ⟨bandSet fun _ : Fin 1 => fun x => collarCover (curlBand x), 1, _,
      isBandFamily_collarCover_curlBand, rfl⟩
  have hiso : L.IsotopicB L' := isotopicB_helix_curlBand rfl rfl
  rw [thread_curlLoop_eq_collar]
  exact (thread_knot_eq_of_isotopicB (thickenedOrientation orientation) A
    isBandFamily_collarCover_helixBand isBandFamily_collarCover_curlBand (L := L) (L' := L')
    rfl rfl hiso p).symm

/-- **The twist formula for the kinked outer loop, regular case.**  If `A ^ (4 N) = 1` and
`A⁴ - 1` acts injectively on the skein module of the thickened twice punctured disc, then
threading `T_N` along the kinked outer loop is `(-1) ^ N A⁻¹ ^ (N² + 2 N)` times threading it
along the outer loop. -/
theorem thread_curlLoop_of_regular (A : Rˣ) {N : ℕ} (hN : (A : R) ^ (4 * N) = 1)
    (hreg : ∀ y : SkeinModule (thickenedOrientation orientation) R A,
      ((A : R) ^ 4 - 1) • y = 0 → y = 0) :
    threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => Chebyshev.C R N)
        (fun _ => curlLoop) =
      ((-1) ^ N * ((A⁻¹ : Rˣ) : R) ^ (N ^ 2 + 2 * N)) •
        threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => Chebyshev.C R N)
          fun _ => outerLoop := by
  have h2 := thread_comp_torusSlopeBand_one_one A (thickenedOrientation orientation)
    contMDiff_shell injective_shell preserves_shell (map_shell_mul_meridian A) hN hreg
  simp only [shell_torusSlopeBand] at h2
  rw [thread_curlLoop_eq_helix, h2, thread_helixBand_one_zero]

/-- **The twist formula for the kinked outer loop, over the complex numbers, `N ≠ 1`.**  If
`ξ⁴` is a primitive `N`-th root of unity and `N ≠ 1`, then threading `T_N` along the kinked
outer loop is `(-1) ^ N ξ ^ (-(N² + 2 N))` times threading it along the outer loop. -/
theorem thread_curlLoop_of_ne_one {N : ℕ} (hN : N ≠ 1) (ξ : ℂˣ)
    (hξ : IsPrimitiveRoot ((ξ : ℂ) ^ 4) N) :
    threadFamily (thickenedOrientation orientation) ξ (fun _ : Fin 1 => Chebyshev.C ℂ N)
        (fun _ => curlLoop) =
      ((-1) ^ N * (ξ : ℂ) ^ (-((N : ℤ) ^ 2 + 2 * N))) •
        threadFamily (thickenedOrientation orientation) ξ (fun _ : Fin 1 => Chebyshev.C ℂ N)
          fun _ => outerLoop := by
  have h4 : (ξ : ℂ) ^ 4 - 1 ≠ 0 := by
    intro h
    have h1 : (ξ : ℂ) ^ 4 = 1 := sub_eq_zero.1 h
    rw [h1] at hξ
    exact hN (hξ.unique IsPrimitiveRoot.one)
  have hpow : (ξ : ℂ) ^ (4 * N) = 1 := by
    rw [pow_mul]
    exact hξ.pow_eq_one
  have key := thread_curlLoop_of_regular ξ hpow fun y hy => by
    have h := congrArg (fun z => ((ξ : ℂ) ^ 4 - 1)⁻¹ • z) hy
    simpa [smul_smul, inv_mul_cancel₀ h4] using h
  rw [key]
  congr 2
  rw [show ((N : ℤ) ^ 2 + 2 * N) = ((N ^ 2 + 2 * N : ℕ) : ℤ) by push_cast; ring, zpow_neg,
    zpow_natCast, Units.val_inv_eq_inv_val, inv_pow]

/-- **The twist formula for the kinked outer loop.**  If `ξ⁴` is a primitive `N`-th root of
unity, then threading `T_N` along the kinked outer loop of the twice punctured disc is
`(-1) ^ N ξ ^ (-(N² + 2 N))` times threading it along the outer loop. -/
theorem thread_curlLoop {N : ℕ} (ξ : ℂˣ) (hξ : IsPrimitiveRoot ((ξ : ℂ) ^ 4) N) :
    threadFamily (thickenedOrientation orientation) ξ (fun _ : Fin 1 => Chebyshev.C ℂ N)
        (fun _ => curlLoop) =
      ((-1) ^ N * (ξ : ℂ) ^ (-((N : ℤ) ^ 2 + 2 * N))) •
        threadFamily (thickenedOrientation orientation) ξ (fun _ : Fin 1 => Chebyshev.C ℂ N)
          fun _ => outerLoop := by
  rcases eq_or_ne N 1 with rfl | hN
  · simp only [Nat.cast_one, Chebyshev.C_one]
    rw [thread_curlLoop_eq_helix, thread_X_helix_one_one]
    congr 1
    rw [Units.val_zpow_eq_zpow_val, Units.val_neg, Units.val_pow_eq_pow_val]
    norm_num
  · exact thread_curlLoop_of_ne_one hN ξ hξ

end Skein.TwicePuncturedDisc
