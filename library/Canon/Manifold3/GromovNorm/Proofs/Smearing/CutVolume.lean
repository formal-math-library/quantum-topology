/-
The signed volume of a straight simplex inside an invariant set, smeared.
-/
import Canon.Manifold3.GromovNorm.Proofs.Smearing.Weight
import Canon.Manifold3.GromovNorm.Proofs.SimplexBound
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Smeared volumes

The signed volume of the part of a straight simplex inside a set invariant under the group is a
bounded observable of the four vertices which satisfies the cocycle relation of five points.
Moving the vertices by an equivariant map therefore changes it by a sum of observables of three
vertices, so does not change its odd average; and the odd average of the part of a simplex inside
the set is, by Fubini, twice its volume times the measure of the isometries carrying the base
point into the set.

Route: Thurston's smearing; the cocycle relation replaces small moves of the vertices.

## Main results

* `Manifold3.GromovThurston.oddAverage_cutVolume_comp`: the smeared cut volume of moved vertices.
-/

noncomputable section

open MeasureTheory Measure Matrix Set
open scoped MatrixGroups

namespace Manifold3.GromovThurston

open Canon Canon.UpperHalfSpace3

attribute [local instance] borelSpecialLinear

variable {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {D W : Set UpperHalfSpace3}

/-- The signed volume of the straight simplex on four points inside a set. -/
def cutVolume (W : Set UpperHalfSpace3) (v : Fin 4 → UpperHalfSpace3) : ℝ :=
  ∫ p in W, (coneSign (fun l => lorentzPoint (v l)) (lorentzPoint p) : ℝ) ∂hyperbolicMeasure

/-- The hyperbolic measure is finite on compact sets. -/
theorem isFiniteMeasureOnCompacts_hyperbolicMeasure :
    IsFiniteMeasureOnCompacts hyperbolicMeasure :=
  ⟨fun _ hK => (hyperbolicMeasure_ne_top_of_isCompact hK).lt_top⟩

/-- The hyperbolic measure is σ-finite. -/
theorem sigmaFinite_hyperbolicMeasure : SigmaFinite hyperbolicMeasure := by
  have := isFiniteMeasureOnCompacts_hyperbolicMeasure
  infer_instance

/-- The count is measurable in the forms and the point together. -/
theorem measurable_coneSign_prod :
    Measurable fun q : (Fin 4 → UpperHalfSpace3) × UpperHalfSpace3 =>
      (coneSign (fun l => lorentzPoint (q.1 l)) (lorentzPoint q.2) : ℝ) := by
  classical
  set w : (Fin 4 → UpperHalfSpace3) × UpperHalfSpace3 → Fin 4 → Fin 4 → ℝ :=
    fun q l => lorentzPoint (q.1 l)
  have hw : Continuous fun q => Matrix.of (w q) :=
    continuous_pi fun l => continuous_lorentzPoint.comp ((continuous_apply l).comp continuous_fst)
  have hd : Measurable fun q => (Matrix.of (w q)).det := hw.matrix_det.measurable
  have hm : ∀ k, Measurable fun q : (Fin 4 → UpperHalfSpace3) × UpperHalfSpace3 =>
      coneMinor (w q) (lorentzPoint q.2) k := fun k =>
    (hw.matrix_updateRow k (continuous_lorentzPoint.comp continuous_snd)).matrix_det.measurable
  have e : (fun q : (Fin 4 → UpperHalfSpace3) × UpperHalfSpace3 =>
      (coneSign (w q) (lorentzPoint q.2) : ℝ)) = fun q =>
        if ∀ k, 0 < (Matrix.of (w q)).det * coneMinor (w q) (lorentzPoint q.2) k then
          (if 0 < (Matrix.of (w q)).det then 1 else -1) else 0 := by
    funext q
    unfold coneSign
    split_ifs with h h'
    · simp [sign_pos h']
    · have hne : (Matrix.of (w q)).det ≠ 0 := fun h0 => by simpa [h0] using h 0
      simp [sign_neg (lt_of_le_of_ne (not_lt.1 h') hne)]
    · simp
  rw [show (fun q : (Fin 4 → UpperHalfSpace3) × UpperHalfSpace3 =>
    (coneSign (fun l => lorentzPoint (q.1 l)) (lorentzPoint q.2) : ℝ)) = _ from e]
  refine Measurable.ite ?_ (Measurable.ite (measurableSet_lt measurable_const hd)
    measurable_const measurable_const) measurable_const
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun k => measurableSet_lt measurable_const (hd.mul (hm k))

/-- The forms of points are forms of the cone. -/
theorem isConeForm_vertices (v : Fin 4 → UpperHalfSpace3) :
    ∀ l, IsConeForm (lorentzPoint (v l)) :=
  fun _ => (lorentzPoint_mem _).1

/-- The total count of a straight simplex is at most `v₃`. -/
theorem integral_abs_coneSign_le {w : Fin 4 → Fin 4 → ℝ} (hw : ∀ l, IsConeForm (w l)) :
    ∫ p, |(coneSign w (lorentzPoint p) : ℝ)| ∂hyperbolicMeasure ≤ Hyperbolic.v3 := by
  set s : ℝ := ((SignType.sign (Matrix.of w).det : ℤ) : ℝ)
  have h : (fun p => |(coneSign w (lorentzPoint p) : ℝ)|) =
      fun p => s * (coneSign w (lorentzPoint p) : ℝ) := by
    funext p
    unfold coneSign
    split_ifs with h
    · rcases lt_trichotomy (Matrix.of w).det 0 with hd | hd | hd <;>
        simp [s, sign_neg, sign_pos, hd]
    · simp
  have hs : |s| ≤ 1 := by
    simp only [s]
    cases SignType.sign (Matrix.of w).det <;> simp
  rw [h, integral_const_mul]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans (abs_straightVolume_le_v3 hw)

/-- The cut volume is an observable. -/
theorem isConfigObservable_cutVolume (hlift : ∀ γ : Γ, ∃ a : SL(2, ℂ), toIsometryEquiv a = γ.1)
    (hW : ∀ γ ∈ Γ, ∀ p, γ p ∈ W ↔ p ∈ W) : IsConfigObservable Γ (cutVolume W) where
  measurable := by
    have := sigmaFinite_hyperbolicMeasure
    exact (measurable_coneSign_prod.stronglyMeasurable.integral_prod_right'
      (ν := hyperbolicMeasure.restrict W)).measurable
  bounded := ⟨Hyperbolic.v3, fun v => (abs_integral_le_integral_abs).trans
    ((setIntegral_le_integral (integrable_coneSign (isConeForm_vertices v)).abs
      (.of_forall fun _ => abs_nonneg _)).trans
        (integral_abs_coneSign_le (isConeForm_vertices v)))⟩
  invariant γ hγ v := by
    obtain ⟨a, ha⟩ := hlift ⟨γ, hγ⟩
    change toIsometryEquiv a = γ at ha
    unfold cutVolume
    have hpre : toIsometryEquiv a ⁻¹' W = W := by ext p; rw [ha]; exact hW γ hγ p
    rw [← (measurePreserving_smul a).setIntegral_preimage_emb
      (toIsometryEquiv a).toHomeomorph.measurableEmbedding _ W, hpre]
    refine integral_congr_ae (.of_forall fun p => ?_)
    simp only [← ha, toIsometryEquiv_apply, lorentzPoint_smul,
      coneSign_map (det_congrMatrix_pos a)]

/-- Among the faces of five points the cut volumes cancel. -/
theorem sum_cutVolume_succAbove (u : Fin 5 → UpperHalfSpace3) :
    ∑ i : Fin 5, (-1 : ℝ) ^ (i : ℕ) * cutVolume W (u ∘ i.succAbove) = 0 := by
  simp only [cutVolume, ← integral_const_mul]
  rw [← integral_finsetSum _ fun (i : Fin 5) _ =>
    ((integrable_coneSign (isConeForm_vertices (u ∘ i.succAbove))).const_mul _).integrableOn]
  refine integral_eq_zero_of_ae (ae_restrict_of_ae ((ae_all_iff.2 fun i : Fin 5 =>
    ae_isOffSpan fun l => lorentzPoint (u (i.succAbove l))).mono fun p hp => ?_))
  have h := sum_coneSign_succAbove (fun l => lorentzPoint (u l)) formTrace
    (fun l => (lorentzPoint_mem (u l)).1.2.2.2) fun i => isOffFaces_of_isOffSpan (hp i)
  simpa [Function.comp_def] using congrArg (Int.cast : ℤ → ℝ) h

/-- The prism between three points and their images under a map, for a function of four. -/
def prismSum {A : Type*} (F : (Fin 4 → A) → ℝ) (s : A → A) (a : Fin 3 → A) : ℝ :=
  F ![a 0, s (a 0), s (a 1), s (a 2)] - F ![a 0, a 1, s (a 1), s (a 2)] +
    F ![a 0, a 1, a 2, s (a 2)]

/-- A function of four points with the cocycle relation changes, under a map of the points, by
the prisms on the faces. -/
theorem sub_eq_sum_prismSum {A : Type*} (F : (Fin 4 → A) → ℝ)
    (hF : ∀ u : Fin 5 → A, ∑ i : Fin 5, (-1 : ℝ) ^ (i : ℕ) * F (u ∘ i.succAbove) = 0)
    (s : A → A) (v : Fin 4 → A) :
    F (s ∘ v) - F v = ∑ i : Fin 4, (-1 : ℝ) ^ (i : ℕ) * prismSum F s (v ∘ i.succAbove) := by
  have face5 : ∀ a b c d e : A,
      F ![b, c, d, e] - F ![a, c, d, e] + F ![a, b, d, e] - F ![a, b, c, e] + F ![a, b, c, d] =
        0 := fun a b c d e => by
    have h := hF ![a, b, c, d, e]
    have e' : ∀ i : Fin 5, (![a, b, c, d, e] : Fin 5 → A) ∘ i.succAbove =
        ![![b, c, d, e], ![a, c, d, e], ![a, b, d, e], ![a, b, c, e], ![a, b, c, d]] i :=
      fun i => by
      funext j
      fin_cases i <;> fin_cases j <;> rfl
    simp only [e', Fin.sum_univ_five] at h
    simp at h
    linarith
  have face4 : ∀ i : Fin 4, v ∘ i.succAbove =
      ![![v 1, v 2, v 3], ![v 0, v 2, v 3], ![v 0, v 1, v 3], ![v 0, v 1, v 2]] i := fun i => by
    funext j
    fin_cases i <;> fin_cases j <;> rfl
  have e4 : ∀ w : Fin 4 → A, w = ![w 0, w 1, w 2, w 3] := fun w => by
    funext j; fin_cases j <;> rfl
  simp only [face4, Fin.sum_univ_four, prismSum]
  rw [e4 (s ∘ v)]
  conv_lhs => rw [e4 v]
  simp
  linarith [face5 (v 0) (s (v 0)) (s (v 1)) (s (v 2)) (s (v 3)),
    face5 (v 0) (v 1) (s (v 1)) (s (v 2)) (s (v 3)),
    face5 (v 0) (v 1) (v 2) (s (v 2)) (s (v 3)),
    face5 (v 0) (v 1) (v 2) (v 3) (s (v 3))]

/-- The prism of the cut volume is an observable of three points. -/
theorem IsConfigObservable.prismSum {F : (Fin 4 → UpperHalfSpace3) → ℝ}
    (hF : IsConfigObservable Γ F) {s : UpperHalfSpace3 → UpperHalfSpace3} (hs : Measurable s)
    (hsΓ : ∀ γ ∈ Γ, ∀ p, s (γ p) = γ (s p)) : IsConfigObservable Γ (prismSum F s) where
  measurable := by
    have h0 : ∀ i : Fin 3, Measurable fun a : Fin 3 → UpperHalfSpace3 => a i := measurable_pi_apply
    refine ((hF.measurable.comp ?_).sub (hF.measurable.comp ?_)).add (hF.measurable.comp ?_) <;>
      refine measurable_pi_lambda _ fun l => ?_ <;> fin_cases l <;>
        simp <;> first | exact h0 _ | exact hs.comp (h0 _)
  bounded := by
    obtain ⟨C, hC⟩ := hF.bounded
    exact ⟨C + C + C, fun a => (abs_add_le _ _).trans
      (add_le_add ((abs_sub _ _).trans (add_le_add (hC _) (hC _))) (hC _))⟩
  invariant γ hγ a := by
    have h : ∀ b c d e : UpperHalfSpace3, F ![γ b, γ c, γ d, γ e] = F ![b, c, d, e] :=
      fun b c d e => by
        rw [← hF.invariant γ hγ ![b, c, d, e]]
        congr 1
        funext l
        fin_cases l <;> rfl
    simp only [Manifold3.GromovThurston.prismSum, hsΓ γ hγ, h]

/-- The odd average of the cut volume of moved vertices is that of the vertices. -/
theorem oddAverage_comp_eq {F : (Fin 4 → UpperHalfSpace3) → ℝ} (hF : IsConfigObservable Γ F)
    (hcocycle : ∀ u : Fin 5 → UpperHalfSpace3,
      ∑ i : Fin 5, (-1 : ℝ) ^ (i : ℕ) * F (u ∘ i.succAbove) = 0)
    (hD : IsSmearDomain Γ D) {s : UpperHalfSpace3 → UpperHalfSpace3} (hs : Measurable s)
    (hsΓ : ∀ γ ∈ Γ, ∀ p, s (γ p) = γ (s p)) (x : Fin 4 → UpperHalfSpace3) :
    oddAverage D (fun v => F (s ∘ v)) x = oddAverage D F x := by
  have hFs : IsConfigObservable Γ fun v => F (s ∘ v) :=
    { measurable := hF.measurable.comp
        (measurable_pi_lambda _ fun l => hs.comp (measurable_pi_apply l))
      bounded := hF.bounded.imp fun _ hC _ => hC _
      invariant := fun γ hγ v => by
        rw [← hF.invariant γ hγ (s ∘ v)]
        exact congrArg F (funext fun l => hsΓ γ hγ (v l)) }
  have hP := hF.prismSum hs hsΓ
  have h := hFs.oddAverage_sub hF hD x
  simp only [sub_eq_sum_prismSum F hcocycle s] at h
  rw [oddAverage_sum Finset.univ _ (fun i _ => hP.comp_face i) hD x] at h
  simp only [oddAverage_comp_face hP hD, mul_zero, Finset.sum_const_zero] at h
  linarith

/-- The indicator of an invariant set is an observable of one point. -/
theorem isConfigObservable_indicator_single (hW : MeasurableSet W)
    (hWΓ : ∀ γ ∈ Γ, ∀ p, γ p ∈ W ↔ p ∈ W) :
    IsConfigObservable Γ fun p : Fin 1 → UpperHalfSpace3 => W.indicator (fun _ => (1 : ℝ)) (p 0) :=
  isConfigObservable_indicator (hW.preimage (measurable_pi_apply 0)) fun γ hγ v => hWΓ γ hγ (v 0)

/-- The measure of the translates of a point into the domain and an invariant set does not depend
on the point. -/
theorem windowIntegral_indicator_single (hD : IsSmearDomain Γ D) (hW : MeasurableSet W)
    (hWΓ : ∀ γ ∈ Γ, ∀ p, γ p ∈ W ↔ p ∈ W) (z : UpperHalfSpace3) :
    windowIntegral D (fun p : Fin 1 → UpperHalfSpace3 => W.indicator (fun _ => 1) (p 0))
        (fun _ => z) = (haar : Measure SL(2, ℂ)).real (orbitWindow (D ∩ W)) := by
  obtain ⟨s, hs, -⟩ := exists_smul_swap z
  have h := (isConfigObservable_indicator_single hW hWΓ).windowIntegral_smul hD s
    fun _ => (default : UpperHalfSpace3)
  simp only [hs] at h
  rw [h]
  simp only [windowIntegral]
  have hWin : MeasurableSet {g : SL(2, ℂ) | g • (default : UpperHalfSpace3) ∈ W} :=
    hW.preimage (continuous_orbitMap _).measurable
  have e : (fun g : SL(2, ℂ) => W.indicator (fun _ => (1 : ℝ))
      (g • (default : UpperHalfSpace3))) =
        {g : SL(2, ℂ) | g • (default : UpperHalfSpace3) ∈ W}.indicator fun _ => 1 :=
    funext fun g => by by_cases hg : g • (default : UpperHalfSpace3) ∈ W <;> simp [hg]
  rw [e, setIntegral_indicator hWin, setIntegral_const, smul_eq_mul, mul_one]
  congr 1

/-- Fubini: the average of the cut volume is the volume times the measure of the isometries
carrying the base point into the domain and the set. -/
theorem windowIntegral_cutVolume (hD : IsSmearDomain Γ D) (hW : MeasurableSet W)
    (hWΓ : ∀ γ ∈ Γ, ∀ p, γ p ∈ W ↔ p ∈ W) (x : Fin 4 → UpperHalfSpace3) :
    windowIntegral D (cutVolume W) x =
      (haar : Measure SL(2, ℂ)).real (orbitWindow (D ∩ W)) *
        straightVolume fun l => lorentzPoint (x l) := by
  have := sigmaFinite_hyperbolicMeasure
  set ind : (Fin 1 → UpperHalfSpace3) → ℝ := fun p => W.indicator (fun _ => 1) (p 0)
  have hind : IsConfigObservable Γ ind := isConfigObservable_indicator_single hW hWΓ
  have hconst := windowIntegral_indicator_single hD hW hWΓ
  set K : SL(2, ℂ) → UpperHalfSpace3 → ℝ := fun g z =>
    ind (fun _ => g • z) * (coneSign (fun l => lorentzPoint (x l)) (lorentzPoint z) : ℝ) with hK
  have hchange : ∀ g : SL(2, ℂ),
      cutVolume W (fun l => g • x l) = ∫ z, K g z ∂hyperbolicMeasure := by
    intro g
    rw [cutVolume, ← integral_indicator hW,
      ← (UpperHalfSpace3.measurePreserving_smul g).integral_comp
        (toIsometryEquiv g).toHomeomorph.measurableEmbedding]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [toIsometryEquiv_apply, hK, ind]
    by_cases h : g • z ∈ W
    · simp [h, lorentzPoint_smul, coneSign_map (det_congrMatrix_pos g)]
    · simp [h]
  have hwin : MeasurableSet (orbitWindow D) :=
    hD.measurableSet.preimage (continuous_orbitMap _).measurable
  have : IsFiniteMeasure ((haar : Measure SL(2, ℂ)).restrict (orbitWindow D)) :=
    isFiniteMeasure_restrict.2 hD.haar_orbitWindow_ne_top
  have hKm : Measurable (Function.uncurry K) := by
    exact (hind.measurable.comp (g := ind)
      (f := fun (q : SL(2, ℂ) × UpperHalfSpace3) (_ : Fin 1) => q.1 • q.2)
      (measurable_pi_lambda _ fun _ => continuous_smul_point.measurable)).mul
      ((measurable_coneSign fun l => lorentzPoint (x l)).comp measurable_snd)
  have hKi : Integrable (Function.uncurry K)
      (((haar : Measure SL(2, ℂ)).restrict (orbitWindow D)).prod hyperbolicMeasure) := by
    refine Integrable.mono' ((integrable_coneSign (isConeForm_vertices x)).abs.comp_snd _)
      hKm.aestronglyMeasurable (.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, Function.uncurry, hK, abs_mul]
    refine mul_le_of_le_one_left (abs_nonneg _) ?_
    by_cases h : q.1 • q.2 ∈ W <;> simp [ind, h]
  rw [windowIntegral]
  simp only [hchange]
  rw [integral_integral_swap hKi, straightVolume, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [hK, integral_mul_const]
  rw [← hconst z]
  rfl

/-- **The smeared cut volume.** The odd average of the cut volume of equivariantly moved vertices
is twice the volume of the simplex times the measure of the translates into the set. -/
theorem oddAverage_cutVolume_comp (hD : IsSmearDomain Γ D) (hW : MeasurableSet W)
    (hWΓ : ∀ γ ∈ Γ, ∀ p, γ p ∈ W ↔ p ∈ W) {s : UpperHalfSpace3 → UpperHalfSpace3}
    (hs : Measurable s) (hsΓ : ∀ γ ∈ Γ, ∀ p, s (γ p) = γ (s p)) (x : Fin 4 → UpperHalfSpace3) :
    oddAverage D (fun v => cutVolume W (s ∘ v)) x =
      2 * (haar : Measure SL(2, ℂ)).real (orbitWindow (D ∩ W)) *
        straightVolume fun l => lorentzPoint (x l) := by
  rw [oddAverage_comp_eq (isConfigObservable_cutVolume hD.lift hWΓ) sum_cutVolume_succAbove hD hs
    hsΓ x, oddAverage, windowIntegral_cutVolume hD hW hWΓ, windowIntegral_cutVolume hD hW hWΓ,
    show (fun l => lorentzPoint (mirror x l)) = fun l => flipLast (lorentzPoint (x l)) from
      funext fun l => (lorentzPoint_conjugation (x l)).trans (flipLast_apply _).symm,
    straightVolume_flipLast fun l => lorentzPoint_timelike (x l)]
  ring

end Manifold3.GromovThurston
