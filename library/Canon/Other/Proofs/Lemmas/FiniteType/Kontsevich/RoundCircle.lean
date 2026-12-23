import Canon.Other.Proofs.FiniteType.Kontsevich.Integral
import Canon.Other.Proofs.FiniteType.UnframedCircleAlgebra
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.PairingDiagram
import Canon.Other.Proofs.Lemmas.FiniteType.Circle.UnframedSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.MeasureTheory.Integral.Pi

/-!
# The round circle, and first properties of the Kontsevich integral

The integral is unique and starts with the empty circle; that of a round vertical circle is the
empty circle alone.
-/

noncomputable section

open scoped ContDiff
open Real Set MeasureTheory

namespace Canon.Kontsevich

open FiniteType
open UnframedCircleSeries (mk component)

/-- A round circle in a vertical plane. -/
def roundKnot : Knot := Knot.ofCurve
  (fun s => !₂[cos (2 * π * s), 0, sin (2 * π * s)])
  (contDiff_euclidean.2 fun j => by fin_cases j <;> simp <;> fun_prop)
  (fun s => by ext j; fin_cases j <;> simp [mul_add, cos_add_two_pi, sin_add_two_pi])
  (fun s h0 => by
    have ha : HasDerivAt (fun u : ℝ => 2 * π * u) (2 * π) s := by
      simpa using (hasDerivAt_id s).const_mul (2 * π)
    have hc : ContDiff ℝ ∞ (fun s : ℝ => !₂[cos (2 * π * s), 0, sin (2 * π * s)]) :=
      contDiff_euclidean.2 fun j => by fin_cases j <;> simp <;> fun_prop
    have hs := (hc.differentiable (by simp) s).hasDerivAt
    have hj : ∀ j : Fin 3, HasDerivAt
        (fun u => (!₂[cos (2 * π * u), 0, sin (2 * π * u)] : EuclideanSpace ℝ (Fin 3)) j) 0 s :=
      fun j => by
        have h := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt s hs
        rw [h0, map_zero] at h
        exact h
    have h1 := (hj 0).unique (by simpa using ha.cos)
    have h2 := (hj 2).unique (by simpa using ha.sin)
    have := sin_sq_add_cos_sq (2 * π * s)
    simp_all [pi_ne_zero])
  (fun s t h => by
    have h0 : cos (2 * π * s) = cos (2 * π * t) := by
      simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
    have h2 : sin (2 * π * s) = sin (2 * π * t) := by
      simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp
      (Real.Angle.cos_sin_inj h0 h2 : ((2 * π * s : ℝ) : Real.Angle) = (2 * π * t : ℝ))
    have : t = s + ((-k : ℤ) : ℝ) := by
      apply mul_left_cancel₀ (by positivity : (2 * π) ≠ 0)
      push_cast
      linear_combination -hk
    rw [this]
    refine QuotientAddGroup.eq.2 ⟨-k, ?_⟩
    simp)

lemma height_round : height ∘ roundKnot.curve = fun s => sin (2 * π * s) := by
  funext s; simp [Knot.curve, roundKnot, Knot.ofCurve, height]

lemma heightSpeed_round (s : ℝ) :
    heightSpeed (fun _ : Fin 1 => roundKnot.curve) (0, s) = cos (2 * π * s) * (2 * π) := by
  have ha : HasDerivAt (fun u : ℝ => 2 * π * u) (2 * π) s := by
    simpa using (hasDerivAt_id s).const_mul (2 * π)
  rw [heightSpeed, height_round]
  exact ha.sin.deriv

theorem isMorse_round : roundKnot.1.IsMorse := by
  intro i s h
  have hi : roundKnot.1.curve i = roundKnot.curve := rfl
  rw [hi, height_round] at h ⊢
  have hd : deriv (fun u => sin (2 * π * u)) = fun u => cos (2 * π * u) * (2 * π) :=
    funext fun u => (((hasDerivAt_id u).const_mul (2 * π)).congr_deriv (mul_one _)).sin.deriv
  rw [hd] at h ⊢
  have ha : HasDerivAt (fun u : ℝ => 2 * π * u) (2 * π) s := by
    simpa using (hasDerivAt_id s).const_mul (2 * π)
  rw [(ha.cos.mul_const (2 * π)).deriv]
  have hc : cos (2 * π * s) = 0 := by simpa [pi_ne_zero] using h
  have := sin_sq_add_cos_sq (2 * π * s)
  rw [hc] at this
  intro h'
  simp [pi_ne_zero] at h'
  rw [h'] at this
  norm_num at this

/-- Two points of the round circle at one height have parameters adding up to `1/2` or `3/2`. -/
lemma round_add_eq {s s' : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (hs' : s' ∈ Ico (0 : ℝ) 1)
    (h : sin (2 * π * s) = sin (2 * π * s')) (hlt : s < s') :
    (s + s' = 1 / 2 ∧ s' ≤ 1 / 2) ∨ (s + s' = 3 / 2 ∧ 1 / 2 ≤ s) := by
  obtain ⟨k, hk | hk⟩ := Real.sin_eq_sin_iff.1 h
  · have hsk : s' = (k : ℝ) + s := by field_simp at hk; linarith
    have h1 : (k : ℝ) < 1 := by linarith [hs.1, hs'.2]
    have h2 : (0 : ℝ) < k := by linarith
    have h1' : k < 1 := by exact_mod_cast h1
    have h2' : 0 < k := by exact_mod_cast h2
    omega
  · have hsk : s + s' = (k : ℝ) + 1 / 2 := by field_simp at hk; linarith
    have h1 : (k : ℝ) < 2 := by linarith [hs.2, hs'.2]
    have h2 : (-1 : ℝ) < k := by linarith [hs.1, hs'.1]
    have h1' : k < 2 := by exact_mod_cast h1
    have h2' : -1 < k := by exact_mod_cast h2
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · exact Or.inl ⟨by simpa using hsk, by push_cast at hsk; linarith [hs.1]⟩
    · exact Or.inr ⟨by push_cast at hsk; linarith, by push_cast at hsk; linarith [hs'.2]⟩

lemma heightAt_round (a : Fin 1 × ℝ) :
    heightAt (fun _ : Fin 1 => roundKnot.curve) a = sin (2 * π * a.2) :=
  congrFun height_round a.2

/-- On the round circle every pairing with a chord has an isolated one. -/
lemma ofDiagram_round {m : ℕ} {t : Fin (m + 1) → ℝ} (ht : StrictAnti t)
    {P : Fin (m + 1) → (Fin 1 × ℝ) × (Fin 1 × ℝ)}
    (hP : P ∈ pairings (fun _ : Fin 1 => roundKnot.curve) t) :
    ChordSpace.ofDiagram ℂ (pairingDiagram P) = 0 := by
  refine ChordSpace.satisfiesOneTerm_ofDiagram ℂ _ ?_
  have hlt : ∀ i, (P i).1.2 < (P i).2.2 := fun i =>
    ((hP i).2.2.2.2.resolve_left (by simp [Subsingleton.elim (P i).1.1 (P i).2.1])).2
  have hsum : ∀ i, ((P i).1.2 + (P i).2.2 = 1 / 2 ∧ (P i).2.2 ≤ 1 / 2) ∨
      ((P i).1.2 + (P i).2.2 = 3 / 2 ∧ 1 / 2 ≤ (P i).1.2) := fun i => by
    obtain ⟨hs, hs', he, he', -⟩ := hP i
    rw [heightAt_round] at he he'
    exact round_add_eq hs hs' (he.trans he'.symm) (hlt i)
  refine hasIsolatedChord_pairingDiagram (endpoints_injective _ ht.injective hP) 0
    (Subsingleton.elim _ _) (hlt 0) fun i _ => ?_
  simp only [Subsingleton.elim (P i).1.1 (P 0).1.1, Subsingleton.elim (P i).2.1 (P 0).1.1,
    true_and, mem_Ioo]
  have := hlt i
  have := hlt 0
  rcases hsum i with ⟨a, a'⟩ | ⟨a, a'⟩ <;> rcases hsum 0 with ⟨b, b'⟩ | ⟨b, b'⟩ <;>
    constructor <;> rintro ⟨u, v⟩ <;> constructor <;> linarith

lemma integrand_round {m : ℕ} {t : Fin (m + 1) → ℝ}
    (ht : t ∈ simplex (fun _ : Fin 1 => roundKnot.curve) (m + 1)) :
    integrand (fun _ : Fin 1 => roundKnot.curve) (m + 1) t = 0 :=
  finsum_mem_eq_zero_of_forall_eq_zero fun P hP => by rw [ofDiagram_round ht.1 hP, smul_zero]

/-- The diagram without chords on the circle. -/
def noChords : ChordDiagram Skeleton.circle 0 := .mk ⟨fun _ => [], fun a => a.elim0⟩

lemma eq_noChords (D : ChordDiagram Skeleton.circle 0) : D = noChords := by
  obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
  refine ChordDiagram.mk_eq_mk.2 ⟨Equiv.refl _, fun c => .of_eq ?_⟩
  show (w.word c).map _ = []
  have h := w.length_word_le c
  simp at h
  simp [h]

lemma integrand_degree_zero {n : ℕ} (γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) (t : Fin 0 → ℝ) :
    integrand γ 0 t = ChordSpace.ofDiagram ℂ (pairingDiagram Fin.elim0) := by
  have h : pairings γ t = {Fin.elim0} :=
    Set.eq_singleton_iff_unique_mem.2 ⟨fun j => j.elim0, fun P _ => funext fun j => j.elim0⟩
  rw [integrand, h, finsum_mem_singleton]
  simp [pairingWeight]

/-- In degree zero every Kontsevich integral is the diagram without chords. -/
theorem isKontsevichIntegral_apply_zero {K : Knot} {Z : ∀ m, ChordSpace ℂ Skeleton.circle m}
    (h : K.IsKontsevichIntegral Z) : Z 0 = ChordSpace.ofDiagram ℂ noChords := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro φ
  obtain ⟨-, he⟩ := h.2 0 φ
  have hs : simplex (fun _ : Fin 1 => K.curve) 0 = univ :=
    eq_univ_of_forall fun t => ⟨fun i => i.elim0, fun i => i.elim0⟩
  simp only [integrand_degree_zero, eq_noChords, hs, setIntegral_const] at he
  rw [map_sub, he]
  simp [prefactor, Measure.real, volume_pi, Measure.pi_empty_univ]

/-- The preliminary integral is unique. -/
theorem isKontsevichIntegral_unique {K : Knot} {Z Z' : ∀ m, ChordSpace ℂ Skeleton.circle m}
    (h : K.IsKontsevichIntegral Z) (h' : K.IsKontsevichIntegral Z') : Z = Z' := by
  funext m
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro φ
  rw [map_sub, (h.2 m φ).2, (h'.2 m φ).2, sub_self]

/-- The series with the diagram without chords in degree zero and nothing above. -/
def trivialSeries : ∀ m, ChordSpace ℂ Skeleton.circle m
  | 0 => ChordSpace.ofDiagram ℂ noChords
  | _ + 1 => 0

/-- The integral of a round vertical circle is the diagram without chords. -/
theorem isKontsevichIntegral_roundKnot : roundKnot.IsKontsevichIntegral trivialSeries := by
  refine ⟨isMorse_round, fun m φ => ?_⟩
  cases m with
  | zero =>
    have hs : simplex (fun _ : Fin 1 => roundKnot.curve) 0 = univ :=
      eq_univ_of_forall fun t => ⟨fun i => i.elim0, fun i => i.elim0⟩
    refine ⟨?_, ?_⟩
    · simp only [integrand_degree_zero, hs]
      exact integrableOn_const (by simp [volume_pi])
    · simp only [integrand_degree_zero, eq_noChords, hs, setIntegral_const, trivialSeries]
      simp [prefactor, Measure.real, volume_pi, Measure.pi_empty_univ]
  | succ k =>
    have hz : EqOn (fun t => φ (integrand (fun _ : Fin 1 => roundKnot.curve) (k + 1) t)) 0
        (simplex (fun _ : Fin 1 => roundKnot.curve) (k + 1)) := fun t ht => by
      simp [integrand_round ht]
    have hsm : MeasurableSet (levels (fun _ : Fin 1 => roundKnot.curve)) := by
      have hl : levels (fun _ : Fin 1 => roundKnot.curve) = Ioo (-1) 1 := by
        ext t
        constructor
        · rintro ⟨⟨a, rfl⟩, h⟩
          rw [heightAt_round]
          have hc : cos (2 * π * a.2) ≠ 0 := fun hc => h a rfl (by
            rw [show a = (0, a.2) from Prod.ext (Subsingleton.elim _ _) rfl, heightSpeed_round, hc,
              zero_mul])
          have := sin_sq_add_cos_sq (2 * π * a.2)
          have := sq_pos_of_ne_zero hc
          constructor <;> nlinarith
        · rintro ⟨h1, h2⟩
          refine ⟨⟨(0, arcsin t / (2 * π)), ?_⟩, ?_⟩
          · rw [heightAt_round]
            simp [mul_div_cancel₀, pi_ne_zero, sin_arcsin h1.le h2.le]
          · intro a ha h0
            rw [heightAt_round] at ha
            rw [show a = (0, a.2) from Prod.ext (Subsingleton.elim _ _) rfl, heightSpeed_round]
              at h0
            have hc : cos (2 * π * a.2) = 0 := by simpa [pi_ne_zero] using h0
            have := sin_sq_add_cos_sq (2 * π * a.2)
            rw [hc, ha] at this
            nlinarith
      rw [hl]; exact measurableSet_Ioo
    have hm : MeasurableSet (simplex (fun _ : Fin 1 => roundKnot.curve) (k + 1)) := by
      have : simplex (fun _ : Fin 1 => roundKnot.curve) (k + 1) =
          (⋂ (i) (j) (_ : i < j), {t : Fin (k + 1) → ℝ | t j < t i}) ∩
            ⋂ i, (fun t : Fin (k + 1) → ℝ => t i) ⁻¹' levels
                (fun _ : Fin 1 => roundKnot.curve) := by
        ext t; simp [simplex, StrictAnti]
      rw [this]
      exact (MeasurableSet.iInter fun i => .iInter fun j => .iInter fun _ =>
        measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)).inter
          (.iInter fun i => measurable_pi_apply i hsm)
    refine ⟨integrableOn_zero.congr_fun hz.symm hm, ?_⟩
    rw [setIntegral_congr_fun hm hz]
    simp [trivialSeries]

lemma ofDiagram_noChords :
    ChordSpace.ofDiagram ℂ noChords = (ChordSpace.circleOne : ChordSpace ℂ Skeleton.circle 0) := by
  rw [ChordSpace.circleOne, FramedChordSpace.circleOne, FramedChordSpace.one,
    FramedChordSpace.closeUpEquiv_ofDiagram, ChordSpace.ofFramed_ofDiagram]
  exact congrArg _ (eq_noChords _).symm

lemma component_one (n : ℕ) : component ℂ n (1 : UnframedCircleSeries ℂ) = trivialSeries n := by
  show DirectSum.component ℂ ℕ _ n (GradedCompletion.component n (1 : UnframedCircleSeries ℂ)) = _
  rw [GradedCompletion.component_one]
  cases n with
  | zero =>
    rw [if_pos rfl, trivialSeries, ofDiagram_noChords]
    exact DirectSum.component.lof_self ℂ (M := ChordSpace ℂ Skeleton.circle) 0 _
  | succ n => simp [trivialSeries]

lemma mk_trivialSeries : mk trivialSeries = (1 : UnframedCircleSeries ℂ) :=
  UnframedCircleSeries.ext fun n => by rw [UnframedCircleSeries.component_mk, component_one]

/-- Every integral starts with the empty circle, so one can divide by it. -/
theorem isUnit_mk_of_isKontsevichIntegral {K : Knot} {Z : ∀ m, ChordSpace ℂ Skeleton.circle m}
    (h : K.IsKontsevichIntegral Z) : IsUnit (mk Z) :=
  UnframedCircleSeries.isUnit_of_component_zero (by
    rw [UnframedCircleSeries.component_mk, isKontsevichIntegral_apply_zero h,
      ofDiagram_noChords])

/-- The height has two critical points on the round circle. -/
theorem numCriticalPoints_roundKnot : roundKnot.numCriticalPoints = 2 := by
  have h : {s ∈ Ico (0 : ℝ) 1 | deriv (height ∘ roundKnot.curve) s = 0} = {1 / 4, 3 / 4} := by
    ext s
    have hs : deriv (height ∘ roundKnot.curve) s = cos (2 * π * s) * (2 * π) :=
      heightSpeed_round s
    simp only [mem_ofPred_eq, hs, mem_insert_iff, mem_singleton_iff, mem_Ico]
    constructor
    · rintro ⟨⟨h0, h1⟩, h⟩
      obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.1
        ((mul_eq_zero.1 h).resolve_right (by positivity))
      have hsk : s = (2 * (k : ℝ) + 1) / 4 := by field_simp at hk; linarith
      have hk1 : (-1 : ℝ) < k := by linarith
      have hk2 : (k : ℝ) < 2 := by linarith
      have hk1' : (-1 : ℤ) < k := by exact_mod_cast hk1
      have hk2' : k < (2 : ℤ) := by exact_mod_cast hk2
      interval_cases k <;> norm_num [hsk]
    · rintro (rfl | rfl)
      · norm_num [show 2 * π * (1 / 4) = π / 2 by ring]
      · norm_num [show 2 * π * (3 / 4) = π / 2 + π by ring, cos_add_pi]
  rw [Knot.numCriticalPoints, h, ncard_pair (by norm_num)]

/-- A diagram with one chord vanishes modulo the one-term relation. -/
lemma eq_zero_degree_one (x : ChordSpace ℂ Skeleton.circle 1) : x = 0 := by
  have h : (LinearMap.id : ChordSpace ℂ Skeleton.circle 1 →ₗ[ℂ] _) = 0 :=
    ChordSpace.linearMap_ext fun D => by
      obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
      refine ChordSpace.satisfiesOneTerm_ofDiagram ℂ _
        (ChordDiagram.hasIsolatedChord_mk.2 ⟨0, .inl 0, [], [], [], .of_eq ?_, by simp⟩)
      have hc : (w.word (.inl 0)).count 0 = 2 := by
        simpa [Fintype.sum_sum_type] using w.count_eq_two 0
      have hl : w.word (.inl 0) = List.replicate (w.word (.inl 0)).length 0 :=
        List.eq_replicate_iff.2 ⟨rfl, fun b _ => Subsingleton.elim _ _⟩
      rw [hl, List.count_replicate_self] at hc
      rw [hl, hc]; rfl
  simpa using LinearMap.congr_fun h x

end Canon.Kontsevich
