/-
Product neighbourhoods of proper arcs in a disc.
-/
import Canon.Lemmas.SkeinStructure.Guts.BallSplit
import Canon.Lemmas.SkeinStructure.Guts.DiscChords

/-!
# Collars of chords

A straight chord of the disc has the parallel chords for a product neighbourhood; a straightening
carries it to every proper arc, inside any given neighbourhood of the arc.

## Main results

* `SkeinStructure.Guts.exists_segment_collar`, `SkeinStructure.Guts.exists_chord_collar`.
-/

open Set Topology Metric
open scoped unitInterval ComplexConjugate

noncomputable section

namespace SkeinStructure.Guts

/-- The line squeezed into `(-η, η)`. -/
theorem exists_line_squeeze {η : ℝ} (hη : 0 < η) :
    ∃ L : ℝ → ℝ, IsOpenEmbedding L ∧ range L = Ioo (-η) η ∧ L 0 = 0 := by
  refine ⟨fun t => η / 2 * squeeze 2 t,
    (Homeomorph.mulLeft₀ (η / 2) (by positivity)).isOpenEmbedding.comp
      (isOpenEmbedding_squeeze one_lt_two), ?_, by simp [squeeze]⟩
  rw [show (fun t => η / 2 * squeeze 2 t) = (η / 2 * ·) ∘ squeeze 2 from rfl, range_comp,
    range_squeeze one_lt_two, image_mul_left_Ioo (by positivity)]
  congr 1 <;> ring

/-- Parallel chords make a product neighbourhood of a chord. -/
theorem exists_segment_collar {p q : ℂ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : p ≠ q) :
    ∃ ψ : I × ℝ → closedBall (0 : ℂ) 1, IsOpenEmbedding ψ ∧
      ∀ u : I, (ψ (u, 0) : ℂ) = AffineMap.lineMap p q (u : ℝ) := by
  set d : ℝ := ‖q - p‖ with hd
  have hd0 : 0 < d := norm_pos_iff.2 (sub_ne_zero.2 hpq.symm)
  set n : ℂ := -Complex.I * ((q - p) / d) with hn
  have hn1 : ‖n‖ = 1 := by
    simp [hn, hd, (norm_pos_iff.2 (sub_ne_zero.2 hpq.symm)).ne']
  have hnn : n * conj n = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn1]
    simp
  have hqp : q = p + n * (d * Complex.I) := by
    have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast hd0.ne'
    rw [hn]
    field_simp
    linear_combination (q - p) * Complex.I_mul_I
  set c : ℝ := (p * conj n).re with hc
  set s : ℝ := d / 2 with hs
  have hsq : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := fun w => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hp' : p * conj n = ⟨c, -s⟩ := by
    have e1 : ‖p * conj n‖ ^ 2 = 1 := by simp [hn1, hp]
    have e2 : ‖p * conj n + d * Complex.I‖ ^ 2 = 1 := by
      rw [show p * conj n + d * Complex.I = q * conj n from ?_]
      · simp [hn1, hq]
      · rw [hqp]
        linear_combination -((d : ℂ) * Complex.I) * hnn
    rw [hsq] at e1 e2
    set w := p * conj n with hw
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im] at e2
    refine Complex.ext (by simp [hc, hw]) ?_
    have : d * (2 * w.im + d) = 0 := by linear_combination e2 - e1
    have := (mul_eq_zero.1 this).resolve_left hd0.ne'
    simp only [hs]
    linarith
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    have e := hsq (p * conj n)
    rw [norm_mul, Complex.norm_conj, hn1, hp, hp'] at e
    simpa using e.symm
  have hs0 : 0 < s := by positivity
  have hc1 : -1 < c ∧ c < 1 := by constructor <;> nlinarith
  set η : ℝ := min (1 - c) (1 + c) with hη
  have hη0 : 0 < η := lt_min (by linarith) (by linarith)
  obtain ⟨L, hL, hLr, hL0⟩ := exists_line_squeeze hη0
  have hlev : ∀ t, 0 < 1 - (c + L t) ^ 2 := fun t => by
    have h := hLr.subset (mem_range_self t)
    have h1 := h.1
    have h2 := h.2
    have := min_le_left (1 - c) (1 + c)
    have := min_le_right (1 - c) (1 + c)
    nlinarith [mul_pos (show 0 < 1 - (c + L t) by linarith) (show 0 < 1 + (c + L t) by linarith)]
  let R : Set (closedBall (0 : ℂ) 1) := {z | ((z : ℂ) * conj n).re - c ∈ Ioo (-η) η}
  have hR : IsOpen R := isOpen_Ioo.preimage (by fun_prop)
  have hin : ∀ (u : I) t,
      n * ⟨c + L t, (2 * (u : ℝ) - 1) * √(1 - (c + L t) ^ 2)⟩ ∈ closedBall (0 : ℂ) 1 := by
    intro u t
    rw [mem_closedBall_zero_iff, norm_mul, hn1, one_mul]
    refine (sq_le_one_iff₀ (norm_nonneg _)).1 ?_
    rw [hsq]
    simp only [mul_pow, Real.sq_sqrt (hlev t).le]
    nlinarith [mul_nonneg (mul_nonneg u.2.1 (sub_nonneg.2 u.2.2)) (hlev t).le]
  let ψ : I × ℝ → closedBall (0 : ℂ) 1 := fun x =>
    ⟨n * ⟨c + L x.2, (2 * (x.1 : ℝ) - 1) * √(1 - (c + L x.2) ^ 2)⟩, hin x.1 x.2⟩
  have hψn : ∀ x, (ψ x : ℂ) * conj n =
      ⟨c + L x.2, (2 * (x.1 : ℝ) - 1) * √(1 - (c + L x.2) ^ 2)⟩ := fun x => by
    show n * _ * conj n = _
    rw [mul_comm n, mul_assoc, hnn, mul_one]
  have hψc : Continuous ψ := by
    refine Continuous.subtype_mk (continuous_const.mul ?_) _
    have hLc := hL.continuous
    exact Complex.equivRealProdCLM.symm.continuous.comp
      ((by fun_prop : Continuous fun x : I × ℝ => c + L x.2).prodMk
        (by fun_prop : Continuous fun x : I × ℝ => (2 * (x.1 : ℝ) - 1) * √(1 - (c + L x.2) ^ 2)))
  have hψR : ∀ x, ψ x ∈ R := fun x => by
    show ((ψ x : ℂ) * conj n).re - c ∈ Ioo (-η) η
    rw [hψn]
    simpa using hLr.subset (mem_range_self x.2)
  have hbij : ∀ z ∈ R, ∃ x, ψ x = z := by
    intro z hz
    obtain ⟨t, ht⟩ := hLr.symm.subset hz
    set w : ℂ := (z : ℂ) * conj n with hw
    have hre : w.re = c + L t := by rw [ht]; ring
    have hr := hlev t
    have him : w.im ^ 2 ≤ 1 - (c + L t) ^ 2 := by
      have h1 : ‖w‖ ≤ 1 := by
        rw [hw, norm_mul, Complex.norm_conj, hn1, mul_one]
        exact mem_closedBall_zero_iff.1 z.2
      have h2 := hsq w
      rw [hre] at h2
      nlinarith [norm_nonneg w]
    have hab : |w.im| ≤ √(1 - (c + L t) ^ 2) := Real.abs_le_sqrt him
    set r := √(1 - (c + L t) ^ 2) with hr'
    have hr0 : 0 < r := Real.sqrt_pos.2 hr
    refine ⟨(⟨(w.im / r + 1) / 2, ?_, ?_⟩, t), Subtype.ext ?_⟩
    · have := (le_div_iff₀ hr0).2 (show -1 * r ≤ w.im by linarith [(abs_le.1 hab).1])
      linarith
    · have := (div_le_one hr0).2 (abs_le.1 hab).2
      linarith
    · show n * _ = (z : ℂ)
      have e : (⟨c + L t, (2 * ((w.im / r + 1) / 2) - 1) * r⟩ : ℂ) = w := by
        refine Complex.ext hre.symm ?_
        field_simp
        ring
      rw [← hr', e, hw, mul_comm (z : ℂ), ← mul_assoc, hnn, one_mul]
  have hψi : Function.Injective ψ := by
    rintro ⟨u, t⟩ ⟨u', t'⟩ h
    have h' := congrArg (fun z : closedBall (0 : ℂ) 1 => (z : ℂ) * conj n) h
    simp only [hψn] at h'
    obtain rfl : t = t' := hL.injective (by simpa using congrArg Complex.re h')
    have := congrArg Complex.im h'
    simp only at this
    have := mul_right_cancel₀ (Real.sqrt_pos.2 (hlev t)).ne' this
    exact Prod.ext (Subtype.ext (by linarith)) rfl
  have hopen : IsOpenMap ψ := by
    intro O hO
    have hinv : ∃ g : R → I × ℝ, Continuous g ∧ ∀ z, ψ (g z) = z := by
      choose g hg using hbij
      refine ⟨fun z : R => g z.1 z.2, ?_, fun z => hg z.1 z.2⟩
      have e2 : (fun z : R => L (g z z.2).2) = fun z => ((z.1 : ℂ) * conj n).re - c := by
        funext z
        have h := hψn (g z z.2)
        rw [hg] at h
        rw [h]
        simp
      have h2 : Continuous fun z : R => (g z z.2).2 :=
        hL.isEmbedding.continuous_iff.2
          (show Continuous (fun z : R => L (g z z.2).2) by rw [e2]; fun_prop)
      have h1 : Continuous fun z : R => ((g z z.2).1 : ℝ) := by
        have e1 : (fun z : R => ((g z z.2).1 : ℝ)) = fun z : R =>
            (((z.1 : ℂ) * conj n).im / √(1 - (c + L (g z z.2).2) ^ 2) + 1) / 2 := by
          funext z
          have h := congrArg Complex.im (hψn (g z z.2))
          rw [hg] at h
          simp only at h
          rw [h, mul_div_cancel_right₀ _ (Real.sqrt_pos.2 (hlev _)).ne']
          ring
        rw [e1]
        have hLc := hL.continuous
        exact ((Continuous.div (by fun_prop) (by fun_prop)
          fun z => (Real.sqrt_pos.2 (hlev _)).ne').add continuous_const).div_const 2
      exact (IsInducing.subtypeVal.continuous_iff.2 h1).prodMk h2
    obtain ⟨g, hgc, hg⟩ := hinv
    have : ψ '' O = Subtype.val '' (g ⁻¹' O) := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨ψ x, hψR x⟩, by rw [mem_preimage, hψi (hg ⟨ψ x, hψR x⟩)]; exact hx, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨g y, hy, hg y⟩
    rw [this]
    exact hR.isOpenMap_subtype_val _ (hO.preimage hgc)
  refine ⟨ψ, .of_continuous_injective_isOpenMap hψc hψi hopen, fun u => ?_⟩
  show n * _ = _
  have hsqrt : √(1 - (c + L 0) ^ 2) = s := by
    rw [hL0, add_zero, show 1 - c ^ 2 = s ^ 2 by linarith, Real.sqrt_sq hs0.le]
  rw [hsqrt]
  simp only [hL0, add_zero]
  have e : (⟨c, (2 * (u : ℝ) - 1) * s⟩ : ℂ) = ⟨c, -s⟩ + (u : ℝ) * (d * Complex.I) := by
    refine Complex.ext (by simp) ?_
    simp [hs]
    ring
  rw [e, ← hp', AffineMap.lineMap_apply_module', Complex.real_smul, hqp]
  linear_combination p * hnn

/-- **A proper arc of the disc has a product neighbourhood in every neighbourhood of it.** -/
theorem exists_chord_collar (α : C(I, closedBall (0 : ℂ) 1)) (hα : IsEmbedding α)
    (hrim : ∀ s, ‖(α s : ℂ)‖ = 1 ↔ s = 0 ∨ s = 1) {U : Set (closedBall (0 : ℂ) 1)}
    (hU : IsOpen U) (hαU : range α ⊆ U) :
    ∃ ψ : I × ℝ → closedBall (0 : ℂ) 1, IsOpenEmbedding ψ ∧ range ψ ⊆ U ∧
      ∀ u, ψ (u, 0) = α u := by
  have hp := (hrim 0).2 (Or.inl rfl)
  have hq := (hrim 1).2 (Or.inr rfl)
  have hpq : (α 0 : ℂ) ≠ α 1 := fun h => zero_ne_one (α := I) (hα.injective (Subtype.ext h))
  obtain ⟨Φ, -, hΦ⟩ := exists_homeomorph_chord α hα hrim
  obtain ⟨ψ, hψ, hψ0⟩ := exists_segment_collar hp hq hpq
  have hseg : ∀ z : closedBall (0 : ℂ) 1,
      chordMap (α 0) (α 1) z = 0 ↔ ∃ v : I, ψ (v, 0) = z := by
    intro z
    have h := Set.ext_iff.1 (setOf_chordMap_eq_zero hp hq hpq) z
    rw [segment_eq_image_lineMap] at h
    constructor
    · intro hz
      obtain ⟨v, hv, e⟩ := h.1 ⟨z.2, hz⟩
      exact ⟨⟨v, hv⟩, Subtype.ext ((hψ0 _).trans e)⟩
    · rintro ⟨v, rfl⟩
      exact (h.2 ⟨v, v.2, (hψ0 v).symm⟩).2
  have hv : ∀ u, ∃ v : I, ψ (v, 0) = Φ (α u) := fun u =>
    (hseg _).1 (hΦ.subset ⟨α u, mem_range_self u, rfl⟩)
  choose g hg using hv
  have hgc : Continuous g := (hψ.isEmbedding.comp (isEmbedding_prodMkLeft 0)).continuous_iff.2 <| by
    rw [show (ψ ∘ fun v => (v, 0)) ∘ g = Φ ∘ α from funext hg]
    exact Φ.continuous.comp α.continuous
  have hgi : Function.Injective g := fun a b h =>
    hα.injective (Φ.injective (by rw [← hg, ← hg, h]))
  have hgs : Function.Surjective g := fun v => by
    obtain ⟨_, ⟨u, rfl⟩, hu⟩ := hΦ.symm.subset ((hseg _).2 ⟨v, rfl⟩)
    exact ⟨u, congrArg Prod.fst (hψ.injective ((hg u).trans hu))⟩
  let G : I ≃ₜ I :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨hgi, hgs⟩) hgc
  let ψ₁ : I × ℝ → closedBall (0 : ℂ) 1 := fun x => Φ.symm (ψ (G x.1, x.2))
  have hψ₁ : IsOpenEmbedding ψ₁ :=
    Φ.symm.isOpenEmbedding.comp (hψ.comp (G.isOpenEmbedding.prodMap IsOpenEmbedding.id))
  have hψ₁0 : ∀ u, ψ₁ (u, 0) = α u := fun u => by
    show Φ.symm (ψ (g u, 0)) = α u
    rw [hg, Φ.symm_apply_apply]
  obtain ⟨A, B, -, hB, hA, hB0, hAB⟩ := generalized_tube_lemma (isCompact_univ (X := I))
    (isCompact_singleton (x := (0 : ℝ))) (hU.preimage hψ₁.continuous) (fun x hx => by
      obtain ⟨u, t⟩ := x
      obtain rfl : t = 0 := hx.2
      exact mem_preimage.2 (hψ₁0 u ▸ hαU (mem_range_self u)))
  obtain ⟨η, hη, hηB⟩ := Metric.isOpen_iff.1 hB 0 (hB0 rfl)
  obtain ⟨L, hL, hLr, hL0⟩ := exists_line_squeeze hη
  refine ⟨fun x => ψ₁ (x.1, L x.2), hψ₁.comp (IsOpenEmbedding.id.prodMap hL), ?_,
    fun u => by simp only [hL0, hψ₁0]⟩
  rintro _ ⟨x, rfl⟩
  refine hAB ⟨hA (mem_univ _), hηB ?_⟩
  rw [mem_ball_zero_iff, Real.norm_eq_abs]
  exact abs_lt.2 (hLr.subset (mem_range_self _))

end SkeinStructure.Guts

end
