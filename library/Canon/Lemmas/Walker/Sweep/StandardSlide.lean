/-
The common characters along the sweep, for the standard slopes.
-/
import Canon.Lemmas.Walker.Assembly.Words
import Canon.Lemmas.Walker.CorrectionSum.Standard
import Canon.Lemmas.Walker.Passage.Characters
import Canon.Lemmas.Walker.Sweep.ArcEnd
import Canon.Lemmas.Walker.Sweep.BentCharacters
import Canon.Lemmas.Walker.Sweep.Slide

/-!
# The characters along the sweep, for the standard slopes

The second side of a splitting has the slope `(1, 0)` on all handles but one.  On the last handle it
is bent, from the slope `(1, 1)` to the slopes `(1, 0)` and `(0, 1)`.  The characters of the
representations that it has in common with the first side slide along a one-parameter group.

## Main results

* `ComparisonTheorems.Walker.exists_slide_standard`: the common characters slide with the bent sides.
* `ComparisonTheorems.Walker.eventually_slide_standard`: where they are at the end of the sweep.
-/

open Casson.IsCassonOrientation Function Set Filter Topology
open Matrix (specialUnitaryGroup)
open scoped Real

noncomputable section

namespace ComparisonTheorems.Walker

variable {g : ℕ} {u : Fin (2 * g) → FreeGroup (Fin g)} {s : Fin g → ℤ × ℤ} {j : Fin g} {δ e : ℝ}

/-- The characters of the representations that the first side and a bent side have in common. -/
theorem setOf_abelianRep_mem_bentSide (hu : FreeGroup.lift u (boundaryWord g) = 1)
    (su : Surjective (FreeGroup.lift u)) (hs : ∀ i, s i = (1, 0)) (he : |e| = 1) (hδ : 0 < δ)
    (hδ' : δ ≤ 1) (t : ℝ) :
    {χ | abelianRep χ ∈ movedRestrictions (PresentedGroup.mk {boundaryWord g}) (wordHom u hu) id ∧
        abelianRep χ ∈ (fun ρ => ρ.comp (PresentedGroup.mk {boundaryWord g})) ''
          range fun σ : FreeGroup (Fin g) →* specialUnitaryGroup (Fin 2) ℂ =>
            Sweep.sideRep (isStandardGenerators_surfaceGroup g) j (Sweep.bendBy δ e t)
              (fun A => (Sweep.bendBy δ (-e) t A)⁻¹) (σ ∘ FreeGroup.of)} =
      {χ | χ ∈ handleCharacters u s j ∧ ∃ θ ∈ Icc (-(1 / 2)) (1 / 2),
        χ (evenTerms FreeGroup.of j) =
          Circle.exp (2 * π * (Sweep.bendAngle δ e t (2 * π * θ) / (2 * π))) ∧
        χ (oddTerms FreeGroup.of j) =
          Circle.exp (2 * π * -(Sweep.bendAngle δ (-e) t (2 * π * θ) / (2 * π)))} := by
  have hp : Surjective (PresentedGroup.mk {boundaryWord g}) := PresentedGroup.mk_surjective _
  have hj : Surjective (wordHom u hu) := fun x => by
    obtain ⟨y, rfl⟩ := su x
    exact ⟨PresentedGroup.mk _ y, rfl⟩
  have key := fun χ : SurfaceGroup g →* Circle => Sweep.abelianRep_mem_range_bentSide_iff
    (isStandardGenerators_surfaceGroup g) hδ hδ' he (FreeGroupBasis.ofFreeGroup (Fin g))
    (χ := χ) (i := j) (s := t)
  have h1 : ∀ χ, χ ∈ handleCharacters u s j ↔
      (∃ ψ : FreeGroup (Fin g) →* Circle, ψ.comp (FreeGroup.lift u) = χ) ∧
        ∀ i ≠ j, χ (oddTerms FreeGroup.of i) = 1 := fun χ => by
    simp [mem_handleCharacters, slopeValue_apply, hs]
  ext χ
  refine Iff.trans ?_ ((and_congr_left fun _ => h1 χ).trans and_assoc).symm
  constructor
  · rintro ⟨h2, ρ, h3, h4⟩
    obtain ⟨ψ, rfl⟩ := exists_comp_eq_of_abelianRep_mem hp hj h2
    obtain rfl : ρ = abelianRep (ψ.comp (wordHom u hu)) := (MonoidHom.cancel_right hp).1 h4
    exact ⟨⟨ψ, rfl⟩, (key _).1 h3⟩
  · rintro ⟨⟨ψ, rfl⟩, h2⟩
    exact ⟨⟨abelianRep ψ, rfl⟩, abelianRep (ψ.comp (wordHom u hu)), (key _).2 h2, rfl⟩

/-- **The common characters slide with the bent sides.** -/
theorem exists_slide_standard (hu : FreeGroup.lift u (boundaryWord g) = 1)
    (su : Surjective (FreeGroup.lift u)) (hs : ∀ i, s i = (1, 0))
    (h : 0 < slopeDet u (update s j (1, 0)) * slopeDet u (update s j (0, 1))) (he : |e| = 1)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ η Θ : (FreeGroup (Fin (2 * g)) →* Circle) → C(ℝ, ℝ),
      (∀ χ ∈ slopeCharacters u (update s j (1, 1)), ∀ t, η χ t ∈ Icc (-(1 / 2)) (1 / 2) ∧
        Sweep.bendAngle δ e t (2 * π * η χ t) / (2 * π) =
          turn (χ (evenTerms FreeGroup.of j)) + Θ χ t * slopeDet u (update s j (0, 1)) ∧
        -(Sweep.bendAngle δ (-e) t (2 * π * η χ t) / (2 * π)) =
          -turn (χ (evenTerms FreeGroup.of j)) + Θ χ t * slopeDet u (update s j (1, 0))) ∧
      (∀ t, BijOn (fun χ => χ * character (Θ χ t • handleLine u s j))
        (slopeCharacters u (update s j (1, 1)))
        {χ | abelianRep χ ∈ movedRestrictions (PresentedGroup.mk {boundaryWord g})
            (wordHom u hu) id ∧
          abelianRep χ ∈ (fun ρ => ρ.comp (PresentedGroup.mk {boundaryWord g})) ''
            range fun σ : FreeGroup (Fin g) →* specialUnitaryGroup (Fin 2) ℂ =>
              Sweep.sideRep (isStandardGenerators_surfaceGroup g) j (Sweep.bendBy δ e t)
                (fun A => (Sweep.bendBy δ (-e) t A)⁻¹) (σ ∘ FreeGroup.of)}) ∧
      ∀ χ ∈ slopeCharacters u (update s j (1, 1)), Θ χ 0 = 0 ∧
        ((∀ t γ, ((χ * character (Θ χ t • handleLine u s j)) γ : ℂ) ^ 2 = 1) ∨
          ∀ t, ∃ γ, ((χ * character (Θ χ t • handleLine u s j)) γ : ℂ) ^ 2 ≠ 1) := by
  classical
  have hodd : ∀ e t θ, Sweep.bendAngle δ e t (2 * π * -θ) = -Sweep.bendAngle δ e t (2 * π * θ) :=
    fun e t θ => by rw [mul_neg, Sweep.bendAngle_neg]
  have he' : |(-e)| = 1 := by rwa [abs_neg]
  simp only [setOf_abelianRep_mem_bentSide hu su hs he hδ hδ']
  -- the two slopes with their signs
  obtain ⟨σ, τ, n, d, hd, hn, hσ, hτ, ⟨ε, hε, hε2, hεσ⟩, hS, hval, hline, hset⟩ :
      ∃ (σ τ : ℤ × ℤ) (n d : ℝ), |d| = 1 ∧ (n = 1 ∨ n = -1) ∧
      0 < slopeDet u (update s j σ) ∧ 0 < slopeDet u (update s j τ) ∧
      (∃ ε ∈ handleCharacters u s j, ε * ε = 1 ∧ slopeValue j σ ε = -1) ∧
      slopeCharacters u (update s j (σ + τ)) = slopeCharacters u (update s j (1, 1)) ∧
      (∀ χ ∈ slopeCharacters u (update s j (1, 1)),
        (n = 1 → slopeValue j σ χ = χ (evenTerms FreeGroup.of j)) ∧
        (n = -1 → slopeValue j σ χ = (χ (evenTerms FreeGroup.of j))⁻¹)) ∧
      (∀ t θ y T, Sweep.bendAngle δ d t (2 * π * θ) / (2 * π) =
          y + slopeDet u (update s j σ) * T →
        Sweep.bendAngle δ (-d) t (2 * π * θ) / (2 * π) = y - slopeDet u (update s j τ) * T →
        Sweep.bendAngle δ e t (2 * π * (n * θ)) / (2 * π) =
          n * y + T * slopeDet u (update s j (0, 1)) ∧
        -(Sweep.bendAngle δ (-e) t (2 * π * (n * θ)) / (2 * π)) =
          -(n * y) + T * slopeDet u (update s j (1, 0))) ∧
      ∀ (χ : FreeGroup (Fin (2 * g)) →* Circle) t θ,
        slopeValue j σ χ =
            Circle.exp (2 * π * (Sweep.bendAngle δ d t (2 * π * θ) / (2 * π))) ∧
          slopeValue j τ χ =
            Circle.exp (2 * π * -(Sweep.bendAngle δ (-d) t (2 * π * θ) / (2 * π))) ↔
        χ (evenTerms FreeGroup.of j) =
            Circle.exp (2 * π * (Sweep.bendAngle δ e t (2 * π * (n * θ)) / (2 * π))) ∧
          χ (oddTerms FreeGroup.of j) =
            Circle.exp (2 * π * -(Sweep.bendAngle δ (-e) t (2 * π * (n * θ)) / (2 * π))) := by
    have hinv : ∀ {z : Circle} {x : ℝ}, z⁻¹ = Circle.exp (2 * π * x) ↔
        z = Circle.exp (2 * π * -x) := fun {z x} => by
      rw [inv_eq_iff_eq_inv, ← Circle.exp_neg, mul_neg]
    have hm : ∀ χ ∈ slopeCharacters u (update s j (1, 1)),
        χ (oddTerms FreeGroup.of j) = (χ (evenTerms FreeGroup.of j))⁻¹ := fun χ hχ =>
      eq_inv_of_mul_eq_one_right (by simpa [slopeValue_apply] using hχ.2 j)
    have hneg := fun c => slopeDet_update_neg (u := u) (s := s) (j := j) c
    have hadd : ∀ c d : ℤ × ℤ, c + d = (1, 1) →
        slopeCharacters u (update s j (-c + -d)) = slopeCharacters u (update s j (1, 1)) :=
      fun c d hcd => by rw [← neg_add, hcd, slopeCharacters_update_neg]
    obtain ⟨ε, hε, hε2, h1 | h1⟩ := exists_involution (s := s) (j := j) (σ := (1, 0)) (τ := (0, 1))
      (by simpa [boundaryWord, ← Casson.map_commutatorWord] using hu) su
      (fun i => by rw [hs i]; exact isCoprime_one_left) (by norm_num)
    · rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨hQ, hP⟩ | ⟨hQ, hP⟩
      · refine ⟨(1, 0), (0, 1), -1, -e, he', .inr rfl, hQ, hP, ⟨ε, hε, hε2, h1⟩, rfl,
          fun χ hχ => ⟨fun h => ?_, fun _ => ?_⟩, fun t θ y T e1 e2 => ?_, fun χ t θ => ?_⟩
        · norm_num at h
        · simp [slopeValue_apply, hm χ hχ]
        · rw [neg_neg] at e2
          rw [neg_one_mul, neg_one_mul, hodd, hodd, neg_div, neg_div, neg_neg, e1, e2]
          constructor <;> ring
        · simp [slopeValue_apply, Sweep.bendAngle_neg, neg_div, and_comm]
      · refine ⟨-(1, 0), -(0, 1), 1, -e, he', .inl rfl, ?_, ?_, ⟨ε, hε, hε2, ?_⟩,
          hadd _ _ rfl, fun χ hχ => ⟨fun _ => ?_, fun h => ?_⟩, fun t θ y T e1 e2 => ?_,
          fun χ t θ => ?_⟩
        · rw [hneg]; omega
        · rw [hneg]; omega
        · simpa [slopeValue_apply, inv_eq_iff_eq_inv] using h1
        · simp [slopeValue_apply, hm χ hχ]
        · norm_num at h
        · rw [hneg] at e1 e2
          rw [neg_neg] at e2
          rw [one_mul, one_mul, e1, e2]
          push_cast
          constructor <;> ring
        · simp [slopeValue_apply, hinv, and_comm]
    · rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨hQ, hP⟩ | ⟨hQ, hP⟩
      · refine ⟨(0, 1), (1, 0), 1, e, he, .inl rfl, hP, hQ, ⟨ε, hε, hε2, h1⟩, rfl,
          fun χ hχ => ⟨fun _ => ?_, fun h => ?_⟩, fun t θ y T e1 e2 => ?_, fun χ t θ => ?_⟩
        · simp [slopeValue_apply]
        · norm_num at h
        · rw [one_mul, one_mul, e1, e2]
          constructor <;> ring
        · simp [slopeValue_apply]
      · refine ⟨-(0, 1), -(1, 0), -1, e, he, .inr rfl, ?_, ?_, ⟨ε, hε, hε2, ?_⟩,
          hadd _ _ rfl, fun χ hχ => ⟨fun h => ?_, fun _ => ?_⟩, fun t θ y T e1 e2 => ?_,
          fun χ t θ => ?_⟩
        · rw [hneg]; omega
        · rw [hneg]; omega
        · simpa [slopeValue_apply, inv_eq_iff_eq_inv] using h1
        · norm_num at h
        · simp [slopeValue_apply]
        · rw [hneg] at e1 e2
          rw [neg_one_mul, neg_one_mul, hodd, hodd, neg_div, neg_div, e1, e2]
          push_cast
          constructor <;> ring
        · simp [slopeValue_apply, Sweep.bendAngle_neg, hinv, neg_div]
  have harc := Sweep.movingArc_bend hδ hδ' hd
  have hnn : ∀ x, n * (n * x) = x := fun x => by
    rcases hn with rfl | rfl <;> ring
  have hIcc : ∀ {x}, x ∈ Icc (-(1 / 2) : ℝ) (1 / 2) → n * x ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := by
    rintro x ⟨h1, h2⟩
    rcases hn with rfl | rfl <;> constructor <;> linarith
  obtain ⟨θ, T, e1, e2, e3⟩ := Sweep.exists_slide_bend hσ hτ rfl rfl hδ hδ' hd hε hε2 hεσ
  rw [hS] at e1 e2 e3
  have hT : ∀ χ ∈ slopeCharacters u (update s j (1, 1)), χ (evenTerms FreeGroup.of j) = -1 →
      ∀ t, T χ t = 0 := fun χ hχ h t => by
    obtain ⟨h1, h2, h3⟩ := e1 χ hχ t
    have h4 : turn (slopeValue j σ χ) = 1 / 2 := by
      rw [← turn_neg_one]
      rcases hn with hn | hn
      · rw [(hval χ hχ).1 hn, h]
      · rw [(hval χ hχ).2 hn, h, inv_neg, inv_one]
    obtain ⟨h5, h6⟩ := harc.mem_Icc (t := t) h1
    simp only [h2, h3, h4] at h5 h6
    have h7 : (0 : ℝ) < slopeDet u (update s j σ) := by exact_mod_cast hσ
    have h8 : (0 : ℝ) < slopeDet u (update s j τ) := by exact_mod_cast hτ
    nlinarith [h5.2, h6.2]
  refine ⟨fun χ => if χ (evenTerms FreeGroup.of j) = -1 then ContinuousMap.const ℝ (1 / 2)
    else n • θ χ, T, fun χ hχ t => ?_, fun t => ?_, fun χ hχ => ⟨(e3 χ hχ).1, ?_⟩⟩
  · beta_reduce
    split_ifs with h1
    · rw [hT χ hχ h1, h1, turn_neg_one]
      simp only [ContinuousMap.const_apply]
      have h2 : ∀ e, Sweep.bendAngle δ e t (2 * π * (1 / 2)) / (2 * π) = 1 / 2 := fun e => by
        rw [show 2 * π * (1 / 2) = π by ring, Sweep.bendAngle_pi]
        field_simp
      rw [h2, h2]
      norm_num
    · obtain ⟨h2, h3, h4⟩ := e1 χ hχ t
      have h5 : n * turn (slopeValue j σ χ) = turn (χ (evenTerms FreeGroup.of j)) := by
        rcases hn with hn | hn
        · rw [(hval χ hχ).1 hn, hn, one_mul]
        · rw [(hval χ hχ).2 hn, hn, turn_inv h1, neg_one_mul, neg_neg]
      have h6 := hline t _ _ _ h3 h4
      rw [h5] at h6
      exact ⟨hIcc h2, h6⟩
  · convert e2 t using 1
    ext χ
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨θ, hθ, h1⟩
      refine ⟨n * θ, hIcc hθ, (hset χ t _).2 ?_⟩
      rwa [hnn]
    · rintro ⟨θ, hθ, h1⟩
      exact ⟨n * θ, hIcc hθ, (hset χ t _).1 h1⟩
  · simpa only [← Circle.coe_pow, Circle.coe_eq_one, ne_eq] using (e3 χ hχ).2.2

/-- **The end of the sweep.**  If the sides are bent far enough, the common characters have reached
the slope `(1, 0)` or the slope `(0, 1)` at time `1`, or they are near the corner. -/
theorem eventually_slide_standard (su : Surjective (FreeGroup.lift u))
    (h : 0 < slopeDet u (update s j (1, 0)) * slopeDet u (update s j (0, 1))) (he : |e| = 1) {r : ℝ}
    (hr : 0 < r) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ χ ∈ slopeCharacters u (update s j (1, 1)),
      ∀ η ∈ Icc (-(1 / 2) : ℝ) (1 / 2), ∀ Θ,
      Sweep.bendAngle δ e 1 (2 * π * η) / (2 * π) =
          turn (χ (evenTerms FreeGroup.of j)) + Θ * slopeDet u (update s j (0, 1)) →
      -(Sweep.bendAngle δ (-e) 1 (2 * π * η) / (2 * π)) =
          -turn (χ (evenTerms FreeGroup.of j)) + Θ * slopeDet u (update s j (1, 0)) →
      ∀ x y θ : ℝ, x = turn (χ (evenTerms FreeGroup.of j)) + θ * slopeDet u (update s j (0, 1)) →
        y = -turn (χ (evenTerms FreeGroup.of j)) + θ * slopeDet u (update s j (1, 0)) →
        |x| ≤ 1 / 2 → |y| ≤ 1 / 2 → x * y ≤ 0 →
        ((Circle.exp (2 * π * y) : ℂ) = e → (Circle.exp (2 * π * x) : ℂ) ≠ -e → Θ = θ) ∧
        ((Circle.exp (2 * π * x) : ℂ) = -e → (Circle.exp (2 * π * y) : ℂ) ≠ e → Θ = θ) ∧
        ((Circle.exp (2 * π * x) : ℂ) = -e → (Circle.exp (2 * π * y) : ℂ) = e →
          Θ ≠ θ ∧ |Θ - θ| < r) := by
  have hfin : (slopeCharacters u (update s j (1, 1))).Finite := by
    have h1 := det_slopeMatrix_update (α := classMatrix (evenTerms u))
      (β := classMatrix (oddTerms u)) (s := s) j 1 1 (1, 0) (0, 1)
    rw [one_smul, one_smul, one_mul, one_mul] at h1
    have h2 : slopeDet u (update s j (1, 1)) ≠ 0 := by
      have h3 : slopeDet u (update s j (1, 1)) =
        slopeDet u (update s j (1, 0)) + slopeDet u (update s j (0, 1)) := h1
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with h | h <;> omega
    have : Finite (slopeCharacters u (update s j (1, 1))) := Nat.finite_of_card_ne_zero (by
      rw [natCard_slopeCharacters su h2]
      exact Int.natAbs_ne_zero.2 h2)
    exact toFinite _
  refine (eventually_all_finite hfin).2 fun χ _ => ?_
  have hPQ : (0 : ℝ) < slopeDet u (update s j (1, 0)) * slopeDet u (update s j (0, 1)) := by
    exact_mod_cast h
  rcases eq_or_eq_neg_of_abs_eq he with rfl | rfl
  · filter_upwards [Sweep.eventually_arc_end (by rwa [mul_comm] at hPQ) hr
      (turn (χ (evenTerms FreeGroup.of j)))] with δ h1 η hη Θ e1 e2 x y θ hx hy hx' hy' hxy
    have hy1 : turn (χ (evenTerms FreeGroup.of j)) - slopeDet u (update s j (1, 0)) * θ = -y := by
      rw [hy]
      ring
    have h2 := h1 η hη Θ (by rw [e1]; ring) (by linarith) θ
    rw [hy1, mul_comm _ θ, ← hx, mul_neg, neg_nonneg, neg_eq_zero, neg_ne_zero] at h2
    simp only [Complex.ofReal_one, ne_eq, coe_exp_eq_one_iff hy', coe_exp_eq_neg_one_iff hx']
    exact h2 hx' hxy
  · filter_upwards [Sweep.eventually_arc_end (by rwa [← neg_mul_neg] at hPQ) hr
      (turn (χ (evenTerms FreeGroup.of j)))] with δ h1 η hη Θ e1 e2 x y θ hx hy hx' hy' hxy
    have hy1 : turn (χ (evenTerms FreeGroup.of j)) + -slopeDet u (update s j (1, 0)) * θ = -y := by
      rw [hy]
      ring
    have hx1 : turn (χ (evenTerms FreeGroup.of j)) - -slopeDet u (update s j (0, 1)) * θ = x := by
      rw [hx]
      ring
    rw [neg_neg] at e2
    have h2 := h1 η hη Θ (by linarith) (by rw [e1]; ring) θ
    rw [hy1, hx1, abs_neg, neg_mul, neg_nonneg, mul_comm] at h2
    have h3 := h2 hy' hxy
    simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_neg, ne_eq, coe_exp_eq_one_iff hx',
      coe_exp_eq_neg_one_iff hy']
    exact ⟨h3.2.1, fun h4 h5 => h3.1 h4 h5, fun h4 h5 => h3.2.2 h5 h4⟩

end ComparisonTheorems.Walker
