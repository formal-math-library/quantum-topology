import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.HumpGeometry
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.CrossedChords
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Two crossed chords in the Kontsevich integral of the hump

The coefficient of two crossed chords in the integrand of the hump is supported where both levels
lie in `(1, 5/4)`, factors there, and integrates to `-π²/6`.
-/

noncomputable section

open Real Set MeasureTheory

namespace Canon.Kontsevich

open FiniteType

/-- In the lower half, two parameters with one height add up to `3/2`. -/
lemma add_eq_of_heightAt_eq {s s' : ℝ} (hs : s ∈ Ico (1 / 2 : ℝ) 1) (hs' : s' ∈ Ico (1 / 2 : ℝ) 1)
    (hne : s ≠ s') (h : heightAt humpFamily (0, s) = heightAt humpFamily (0, s')) :
    s + s' = 3 / 2 := by
  rw [heightAt_humpFamily, heightAt_humpFamily] at h
  have hn : ∀ x ∈ Ico (1 / 2 : ℝ) 1, sin (2 * π * x) ≤ 0 := fun x hx => by
    have := sin_nonneg_of_nonneg_of_le_pi (x := 2 * π * x - π) (by nlinarith [pi_pos, hx.1])
      (by nlinarith [pi_pos, hx.2])
    rw [sin_sub_pi] at this
    linarith
  have hsin : sin (2 * π * s) = sin (2 * π * s') := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show (sin (2 * π * s) - 1 / 2) ^ 2 =
      (sin (2 * π * s') - 1 / 2) ^ 2 by linarith) with h' | h' <;>
      [linarith; linarith [hn s hs, hn s' hs']]
  obtain ⟨k, hk | hk⟩ := Real.sin_eq_sin_iff.1 hsin.symm
  · have hsk : s = (k : ℝ) + s' := by field_simp at hk; linarith
    have h1 : (k : ℝ) < 1 := by linarith [hs.2, hs'.1]
    have h2 : (-1 : ℝ) < k := by linarith [hs.1, hs'.2]
    have h1' : k < 1 := by exact_mod_cast h1
    have h2' : -1 < k := by exact_mod_cast h2
    obtain rfl : k = 0 := by omega
    simp [hsk] at hne
  · have hsk : s + s' = (k : ℝ) + 1 / 2 := by field_simp at hk; linarith
    have h1 : (k : ℝ) < 2 := by linarith [hs.2, hs'.2]
    have h2 : (0 : ℝ) < k := by
      rcases lt_or_gt_of_ne hne with h | h <;> linarith [hs.1, hs'.1]
    have h1' : k < 2 := by exact_mod_cast h1
    have h2' : 0 < k := by exact_mod_cast h2
    obtain rfl : k = 1 := by omega
    norm_num at hsk ⊢
    linarith

lemma levels_humpFamily : levels humpFamily = Ioo (-1) 1 ∪ Ioo 1 (5 / 4) := by
  have hb : ∀ a, -1 ≤ heightAt humpFamily a ∧ heightAt humpFamily a ≤ 5 / 4 := fun a => by
    rw [heightAt_humpFamily]
    constructor <;> nlinarith [sin_le_one (2 * π * a.2), neg_one_le_sin (2 * π * a.2)]
  have h34 : sin (2 * π * (3 / 4)) = -1 ∧ cos (2 * π * (3 / 4)) = 0 := by
    rw [show 2 * π * (3 / 4) = π / 2 + π by ring, sin_add_pi, cos_add_pi]
    simp
  ext t
  constructor
  · rintro ⟨⟨a, rfl⟩, h⟩
    obtain ⟨hlo, hhi⟩ := hb a
    have h₁ : heightAt humpFamily a ≠ -1 := fun he =>
      h (0, 3 / 4) (by rw [he, heightAt_humpFamily, h34.1]; norm_num)
        (by rw [heightSpeed_humpFamily, h34.2]; ring)
    have h₂ : heightAt humpFamily a ≠ 1 := fun he =>
      h (0, 1 / 4) (by
        rw [he, heightAt_humpFamily, show 2 * π * (1 / 4) = π / 2 by ring, sin_pi_div_two]
        norm_num)
        (by rw [heightSpeed_humpFamily, show 2 * π * (1 / 4) = π / 2 by ring, cos_pi_div_two]; ring)
    have h₃ : heightAt humpFamily a ≠ 5 / 4 := fun he =>
      h (0, 1 / 12) (by
        rw [he, heightAt_humpFamily, show 2 * π * (1 / 12) = π / 6 by ring, sin_pi_div_six]
        norm_num)
        (by
          rw [heightSpeed_humpFamily, show 2 * π * (1 / 12) = π / 6 by ring, sin_pi_div_six]
          ring)
    rcases lt_or_gt_of_ne h₂ with h' | h'
    · exact Or.inl ⟨lt_of_le_of_ne hlo (Ne.symm h₁), h'⟩
    · exact Or.inr ⟨h', lt_of_le_of_ne hhi h₃⟩
  · intro ht
    have ht' : -1 < t ∧ t < 5 / 4 ∧ t ≠ 1 := by
      rcases ht with h | h <;> obtain ⟨p, q⟩ := h <;> refine ⟨?_, ?_, ?_⟩ <;> linarith
    refine ⟨?_, ?_⟩
    · have hc : Continuous fun s => heightAt humpFamily (0, s) := by
        simp only [heightAt_humpFamily]; fun_prop
      have := intermediate_value_univ (3 / 4 : ℝ) (1 / 12) hc (show t ∈ Icc _ _ by
        rw [heightAt_humpFamily, heightAt_humpFamily, h34.1,
          show 2 * π * (1 / 12) = π / 6 by ring, sin_pi_div_six]
        norm_num; exact ⟨ht'.1.le, ht'.2.1.le⟩)
      obtain ⟨s, hs⟩ := this
      exact ⟨(0, s), hs⟩
    · intro a ha h0
      rw [heightSpeed_humpFamily] at h0
      rw [heightAt_humpFamily] at ha
      rcases mul_eq_zero.1 h0 with h | h
      swap; · exact absurd h (by positivity)
      rcases mul_eq_zero.1 h with h | h
      · have := sin_sq_add_cos_sq (2 * π * a.2)
        rw [h] at this
        rcases sq_eq_one_iff.1 (show sin (2 * π * a.2) ^ 2 = 1 by linarith) with h' | h' <;>
          rw [h'] at ha <;> norm_num at ha
        · exact ht'.2.2 ha.symm
        · linarith [ht'.1]
      · rw [show sin (2 * π * a.2) = 1 / 2 by linarith] at ha
        norm_num at ha
        linarith [ht'.2.1]

/-- A point of the band of levels, as a chord end. -/
def bandChord (t : ℝ) (c : Fin 4 × Fin 4) : (Fin 1 × ℝ) × (Fin 1 × ℝ) :=
  ((0, bandPoint t c.1), (0, bandPoint t c.2))

/-- The six chords at a level of the band. -/
def bandPairs : Finset (Fin 4 × Fin 4) := {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)}

lemma mem_bandPairs {c : Fin 4 × Fin 4} : c ∈ bandPairs ↔ c.1 < c.2 := by
  revert c; decide

lemma chordsAt_band {t : ℝ} (ht : t ∈ Ioo 1 (5 / 4 : ℝ)) :
    chordsAt humpFamily t = bandChord t '' bandPairs := by
  ext ⟨⟨i, s⟩, ⟨j, s'⟩⟩
  obtain rfl := Fin.fin_one_eq_zero i
  obtain rfl := Fin.fin_one_eq_zero j
  have hm := bandPoint_strictMono ht
  constructor
  · rintro ⟨hs, hs', he, he', hlt⟩
    simp only [lt_self_iff_false, true_and, false_or] at hlt
    obtain ⟨k, rfl⟩ := exists_bandPoint_eq ht hs he
    obtain ⟨l, rfl⟩ := exists_bandPoint_eq ht hs' he'
    exact ⟨(k, l), Finset.mem_coe.2 (mem_bandPairs.2 (hm.lt_iff_lt.1 hlt)), rfl⟩
  · rintro ⟨⟨k, l⟩, hkl, he⟩
    simp only [bandChord, Prod.mk.injEq, true_and] at he
    obtain ⟨rfl, rfl⟩ := he
    have hk := bandPoint_mem ht k
    have hl := bandPoint_mem ht l
    exact ⟨⟨hk.1.le, by linarith [hk.2]⟩, ⟨hl.1.le, by linarith [hl.2]⟩, heightAt_bandPoint ht k,
      heightAt_bandPoint ht l, Or.inr ⟨rfl, hm (mem_bandPairs.1 hkl)⟩⟩

/-- The crossed coefficient of the weighted diagram of a pairing. -/
def crossedTerm (P : Fin 2 → (Fin 1 × ℝ) × (Fin 1 × ℝ)) : ℂ :=
  crossedCoeff (pairingWeight humpFamily P • ChordSpace.ofDiagram ℂ (pairingDiagram P))

lemma parameter_lt {t : ℝ} {c : (Fin 1 × ℝ) × (Fin 1 × ℝ)} (hc : c ∈ chordsAt humpFamily t) :
    c.1.2 < c.2.2 :=
  hc.2.2.2.2.resolve_left (by simp [Subsingleton.elim c.1.1 c.2.1]) |>.2

/-- With a level below `1` every pairing of the hump has an isolated chord. -/
lemma ofDiagram_eq_zero_of_lt_one {m : ℕ} {t : Fin m → ℝ} (ht : StrictAnti t)
    (hlev : ∀ i, t i ∈ levels humpFamily) {j : Fin m} (hj : t j < 1)
    {P : Fin m → (Fin 1 × ℝ) × (Fin 1 × ℝ)} (hP : P ∈ pairings humpFamily t) :
    ChordSpace.ofDiagram ℂ (pairingDiagram P) = 0 := by
  refine ChordSpace.satisfiesOneTerm_ofDiagram ℂ _ ?_
  have hlow : ∀ i, t i < 1 → 1 / 2 < (P i).1.2 ∧ 1 / 2 < (P i).2.2 ∧
      (P i).1.2 + (P i).2.2 = 3 / 2 := fun i hi => by
    obtain ⟨hs, hs', he, he', -⟩ := hP i
    have z₁ : (P i).1 = (0, (P i).1.2) := Prod.ext (Subsingleton.elim _ _) rfl
    have z₂ : (P i).2 = (0, (P i).2.2) := Prod.ext (Subsingleton.elim _ _) rfl
    rw [z₁] at he
    rw [z₂] at he'
    have g₁ := half_lt_of_heightAt_lt hs (he ▸ hi)
    have g₂ := half_lt_of_heightAt_lt hs' (he' ▸ hi)
    exact ⟨g₁, g₂, add_eq_of_heightAt_eq ⟨g₁.le, hs.2⟩ ⟨g₂.le, hs'.2⟩
      (parameter_lt (hP i)).ne (he.trans he'.symm)⟩
  refine hasIsolatedChord_pairingDiagram (endpoints_injective _ ht.injective hP) j
    (Subsingleton.elim _ _) (parameter_lt (hP j)) fun i _ => ?_
  simp only [Subsingleton.elim (P i).1.1 (P j).1.1, Subsingleton.elim (P i).2.1 (P j).1.1,
    true_and, mem_Ioo]
  obtain ⟨a1, a2, a3⟩ := hlow j hj
  have := parameter_lt (hP i)
  have := parameter_lt (hP j)
  by_cases hi : t i < 1
  · obtain ⟨b1, b2, b3⟩ := hlow i hi
    constructor <;> rintro ⟨u, v⟩ <;> constructor <;> linarith
  · have hb : t i ∈ Ioo 1 (5 / 4 : ℝ) := by
      have := hlev i
      rw [levels_humpFamily] at this
      exact this.resolve_left fun h => hi h.2
    obtain ⟨⟨k, l⟩, -, he⟩ := (chordsAt_band hb) ▸ hP i
    have g₁ := (bandPoint_mem hb k).2
    have g₂ := (bandPoint_mem hb l).2
    simp only [← he, bandChord]
    constructor <;> rintro ⟨u, v⟩ <;> constructor <;> linarith

/-- The ranks of the four points of an upper and of a lower level among all eight. -/
def bandRank : Fin 2 → Fin 4 → Fin 8 := ![![1, 2, 5, 6], ![0, 3, 4, 7]]

lemma bandRank_lt_iff {x y : ℝ} (hx : x ∈ Ioo 1 (5 / 4 : ℝ)) (hy : y ∈ Ioo 1 (5 / 4 : ℝ))
    (hyx : y < x) (i j : Fin 4) :
    (bandPoint y i < bandPoint x j ↔ bandRank 1 i < bandRank 0 j) ∧
    (bandPoint x j < bandPoint y i ↔ bandRank 0 j < bandRank 1 i) := by
  obtain ⟨a0, a1, a2⟩ := arcsin_band hx
  obtain ⟨b0, b1, b2⟩ := arcsin_band hy
  obtain ⟨u0, u1⟩ := sqrt_band_mem hx
  obtain ⟨v0, v1⟩ := sqrt_band_mem hy
  have huv : √(5 / 4 - x) < √(5 / 4 - y) := sqrt_lt_sqrt (by linarith [hx.2]) (by linarith)
  have hp : 0 < 2 * π := by positivity
  have c1 : arcsin (1 / 2 - √(5 / 4 - y)) / (2 * π) < arcsin (1 / 2 - √(5 / 4 - x)) / (2 * π) :=
    div_lt_div_of_pos_right (strictMonoOn_arcsin ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ (by linarith)) hp
  have c2 : arcsin (1 / 2 + √(5 / 4 - x)) / (2 * π) < arcsin (1 / 2 + √(5 / 4 - y)) / (2 * π) :=
    div_lt_div_of_pos_right (strictMonoOn_arcsin ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ (by linarith)) hp
  fin_cases i <;> fin_cases j <;> simp [bandPoint, bandRank] <;>
    norm_num at * <;> (try constructor) <;> (try linarith)

/-- In the band the crossed coefficient factors. -/
lemma crossedCoeff_integrand_band {t : Fin 2 → ℝ} (hx : t 0 ∈ Ioo 1 (5 / 4 : ℝ))
    (hy : t 1 ∈ Ioo 1 (5 / 4 : ℝ)) (hyx : t 1 < t 0) :
    crossedCoeff (integrand humpFamily 2 t) =
      ((-(crossRatioDeriv (t 0) / crossRatio (t 0)) *
        (crossRatioDeriv (t 1) / (1 - crossRatio (t 1))) : ℝ) : ℂ) := by
  have ht : StrictAnti t := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢; exact hyx
  set mkP : (Fin 4 × Fin 4) × (Fin 4 × Fin 4) → Fin 2 → (Fin 1 × ℝ) × (Fin 1 × ℝ) :=
    fun c => ![bandChord (t 0) c.1, bandChord (t 1) c.2] with hmk
  have himg : pairings humpFamily t = mkP '' ↑(bandPairs ×ˢ bandPairs) := by
    ext P
    simp only [pairings, mem_ofPred_eq, Fin.forall_fin_two, chordsAt_band hx, chordsAt_band hy,
      Finset.coe_product, mem_image, mem_prod]
    constructor
    · rintro ⟨⟨a, ha, e0⟩, ⟨b, hb, e1⟩⟩
      exact ⟨(a, b), ⟨ha, hb⟩, by funext i; fin_cases i <;> simp [hmk, e0, e1]⟩
    · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩
  have hinj : InjOn mkP ↑(bandPairs ×ˢ bandPairs) := by
    intro c _ c' _ h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [hmk, bandChord, (bandPoint_strictMono hx).injective.eq_iff,
      (bandPoint_strictMono hy).injective.eq_iff] at h0 h1
    exact Prod.ext (Prod.ext h0.1 h0.2) (Prod.ext h1.1 h1.2)
  have hterm : ∀ c ∈ bandPairs ×ˢ bandPairs, crossedTerm (mkP c) =
      if (bandRank 0 c.1.1 < bandRank 1 c.2.1 ∧ bandRank 1 c.2.1 < bandRank 0 c.1.2 ↔
          bandRank 0 c.1.1 < bandRank 1 c.2.2 ∧ bandRank 1 c.2.2 < bandRank 0 c.1.2)
        then 0 else bandTerm (t 0) c.1.1 c.1.2 * bandTerm (t 1) c.2.1 c.2.2 := by
    intro c hc
    have hP : mkP c ∈ pairings humpFamily t := himg ▸ ⟨c, hc, rfl⟩
    rw [crossedTerm, map_smul, crossedCoeff_pairingDiagram
      (endpoints_injective humpFamily ht.injective hP) (parameter_lt (hP 0)) (parameter_lt (hP 1))]
    simp only [hmk, bandChord, Matrix.cons_val_zero, Matrix.cons_val_one, mem_Ioo,
      bandRank_lt_iff hx hy hyx]
    split_ifs <;> simp [pairingWeight, Fin.prod_univ_two, bandTerm]
  rw [integrand, himg, finsum_mem_image hinj, finsum_mem_coe_finset, map_sum]
  show ∑ x ∈ bandPairs ×ˢ bandPairs, crossedTerm (mkP x) = _
  rw [Finset.sum_congr rfl hterm, Complex.ofReal_mul, ← bandTerm_sum_upper hx,
    ← bandTerm_sum_lower hy, Finset.sum_product]
  simp [bandPairs, bandRank]
  ring

/-- The crossed coefficient of the degree-two integrand of the hump is integrable and has integral
`-π²/6`. -/
lemma integral_crossedCoeff_hump :
    IntegrableOn (fun t => crossedCoeff (integrand humpFamily 2 t)) (simplex humpFamily 2) ∧
    ∫ t in simplex humpFamily 2, crossedCoeff (integrand humpFamily 2 t) =
      ((-(π ^ 2 / 6) : ℝ) : ℂ) := by
  obtain ⟨hi, hv⟩ := isRiseFromZeroToOne_crossRatio.integral_dilogDensity
  set e := MeasurableEquiv.finTwoArrow (α := ℝ)
  have hm := volume_preserving_finTwoArrow ℝ
  have hsm : MeasurableSet (simplex humpFamily 2) := by
    have hs : simplex humpFamily 2 = {t | t 1 < t 0} ∩
        ((fun t : Fin 2 → ℝ => t 0) ⁻¹' levels humpFamily ∩
          (fun t : Fin 2 → ℝ => t 1) ⁻¹' levels humpFamily) := by
      ext t
      simp only [simplex, mem_ofPred_eq, Fin.forall_fin_two, mem_inter_iff, mem_preimage]
      refine and_congr ⟨fun h => h (by decide), fun h i j hij => ?_⟩ Iff.rfl
      fin_cases i <;> fin_cases j <;> simp at hij ⊢; exact h
    have hl : MeasurableSet (levels humpFamily) := by
      rw [levels_humpFamily]; exact measurableSet_Ioo.union measurableSet_Ioo
    rw [hs]
    exact (measurableSet_lt (measurable_pi_apply 1) (measurable_pi_apply 0)).inter
      ((measurable_pi_apply 0 hl).inter (measurable_pi_apply 1 hl))
  have heq : (simplex humpFamily 2).indicator
      (fun t => crossedCoeff (integrand humpFamily 2 t)) =
      fun t => ((dilogDensity 1 (5 / 4) crossRatio crossRatioDeriv (e t) : ℝ) : ℂ) := by
    funext t
    have het : e t = (t 0, t 1) := rfl
    by_cases ht : t ∈ simplex humpFamily 2
    · rw [indicator_of_mem ht, het]
      obtain ⟨hanti, hlev⟩ := ht
      simp only [levels_humpFamily] at hlev
      have h10 : t 1 < t 0 := hanti (by decide)
      rcases hlev 1 with h1 | h1
      · rw [show dilogDensity 1 (5 / 4) crossRatio crossRatioDeriv (t 0, t 1) = 0 from
          indicator_of_notMem (fun h => by linarith [h.2.1, h1.2]) _]
        rw [Complex.ofReal_zero, integrand]
        rw [← finsum_mem_inter_support]
        rcases (pairings humpFamily t ∩ Function.support fun P => pairingWeight humpFamily P •
            ChordSpace.ofDiagram ℂ (pairingDiagram P)).finite_or_infinite with hf | hf
        · rw [finsum_mem_eq_finite_toFinset_sum _ hf, map_sum]
          refine Finset.sum_eq_zero fun P hP => ?_
          rw [ofDiagram_eq_zero_of_lt_one hanti (by simpa only [levels_humpFamily] using hlev)
            h1.2 (hf.mem_toFinset.1 hP).1, smul_zero, map_zero]
        · rw [finsum_mem_eq_zero_of_infinite (by rwa [Set.inter_assoc, Set.inter_self]), map_zero]
      · have h0 : t 0 ∈ Ioo 1 (5 / 4 : ℝ) :=
          (hlev 0).resolve_left fun h => by linarith [h.2, h1.1]
        rw [crossedCoeff_integrand_band h0 h1 h10, dilogDensity, indicator_of_mem]
        exact ⟨h0, h1.1, h10⟩
    · rw [indicator_of_notMem ht, het, show dilogDensity 1 (5 / 4) crossRatio crossRatioDeriv
        (t 0, t 1) = 0 from ?_, Complex.ofReal_zero]
      refine indicator_of_notMem (fun h => ht ⟨fun i j hij => ?_, ?_⟩) _
      · fin_cases i <;> fin_cases j <;> simp at hij ⊢; exact h.2.2
      · rw [levels_humpFamily]
        intro i; fin_cases i
        · exact Or.inr h.1
        · exact Or.inr ⟨h.2.1, h.2.2.trans h.1.2⟩
  rw [← integrable_indicator_iff hsm, ← integral_indicator hsm, heq]
  refine ⟨((hm.integrable_comp_emb e.measurableEmbedding).2 hi).ofReal, ?_⟩
  rw [← hv, ← hm.integral_comp e.measurableEmbedding, integral_complex_ofReal]

/-- The coefficient of two crossed chords in the integral of the hump is `1/24`. -/
lemma crossedCoeff_hump {Z : ∀ m, ChordSpace ℂ Skeleton.circle m}
    (hZ : hump.IsKontsevichIntegral Z) : crossedCoeff (Z 2) = 1 / 24 := by
  rw [(hZ.2 2 crossedCoeff).2, prefactor, show (fun _ : Fin 1 => hump.curve) = humpFamily from rfl,
    integral_crossedCoeff_hump.2]
  push_cast
  have : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  field_simp
  rw [Complex.I_sq]
  ring

end Canon.Kontsevich
