import Canon.Lemmas.Links3.Proofs.Tangle.SlabToBox
import Canon.Lemmas.Tangle.FramedNormalForm
import Canon.Other.Proofs.Lemmas.Knot.Tangle.FramedMotion

/-!
# Framings of tangles in the slab

A field along the components of a tangle in the slab that frames it and points towards the eye near
the ends becomes the framing of an official framed tangle when the tangle is put into a box.  The
official framings need the direction towards the eye only at the end points; each of them can be
deformed into one that has it near the end points.

## Main results

* `Published3.Links.Slab.isEndFramed_iff`
* `Published3.Links.Slab.exists_isEndFramed`
-/

noncomputable section

open Set Canon
open scoped ContDiff

namespace Published3.Links.Slab

variable {n m : ℕ} {T : Canon.Tangle n m} {γ W : T.Component → ℝ → EuclideanSpace ℝ (Fin 3)}
  {R η : ℝ}

/-- The vector at a point of the box that belongs to a vector at a point of the slab: the image
under the derivative of `boxMap R`, multiplied by `R`.  The line of sight keeps its unit vector. -/
def boxVector (R : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : ℝ × ℝ × ℝ :=
  (R * v 0, v 1, R * v 2)

/-- The inverse of `boxVector R`. -/
def slabVector (R : ℝ) (p : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p.1 / R, p.2.1, p.2.2 / R]

/-- Taking a vector to the box and back. -/
theorem slabVector_boxVector (hR : 0 < R) (v : EuclideanSpace ℝ (Fin 3)) :
    slabVector R (boxVector R v) = v := by
  ext i
  fin_cases i <;> simp [slabVector, boxVector, hR.ne']

/-- Taking a vector of the box to the slab and back. -/
theorem boxVector_slabVector (hR : 0 < R) (p : ℝ × ℝ × ℝ) :
    boxVector R (slabVector R p) = p := by
  simp [slabVector, boxVector, mul_div_cancel₀ _ hR.ne']

/-- The map of vectors to the box is smooth. -/
theorem contDiff_boxVector : ContDiff ℝ ∞ (boxVector R) := by
  unfold boxVector
  fun_prop

/-- The map of vectors to the slab is smooth. -/
theorem contDiff_slabVector : ContDiff ℝ ∞ (slabVector R) := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [slabVector] <;> fun_prop

/-- The line of sight has the same direction in the box. -/
theorem boxVector_sightVector : boxVector R sightVector = (0, -1, 0) := by
  simp [boxVector, sightVector]

/-- A vector is tangent to a curve exactly when the vector in the box is tangent to the curve in
the box. -/
theorem exists_boxVector_eq_iff (hR : 0 < R) {c : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hc : DifferentiableAt ℝ c t) {w : EuclideanSpace ℝ (Fin 3)} :
    (∃ a : ℝ, boxVector R w = a • deriv (fun s => boxMap R (c s)) t) ↔
      ∃ a : ℝ, w = a • deriv c t := by
  rw [(hasDerivAt_boxMap hc.hasDerivAt).deriv]
  constructor
  · rintro ⟨a, ha⟩
    simp only [boxVector, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at ha
    have h1 : w 1 = a / R * deriv c t 1 := by
      rw [ha.2.1]
      ring
    have h0 : w 0 = a / R * deriv c t 0 := by
      field_simp
      linarith [ha.1]
    have h2 : w 2 = a / R * deriv c t 2 := by
      field_simp
      linarith [ha.2.2]
    refine ⟨a / R, ?_⟩
    ext i
    fin_cases i
    exacts [h0, h1, h2]
  · rintro ⟨a, rfl⟩
    refine ⟨a * R, ?_⟩
    simp only [boxVector, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq, PiLp.smul_apply]
    refine ⟨by ring, by field_simp, by ring⟩

/-- A field that frames the curves of the components does so at every parameter of a circle. -/
private theorem ne_smul_of_param (hγ : T.Admits γ) (hW : T.IsEndFramed γ η W) {c : T.Component}
    {t : ℝ} (ht : ∀ i, c = .inl i → t ∈ Icc (0 : ℝ) 1) (a : ℝ) : W c t ≠ a • deriv (γ c) t := by
  rcases c with i | j
  · exact hW.ne_smul _ t (ht i rfl) a
  · have h1 : W (.inr j) (Int.fract t) = W (.inr j) t := by
      have h := (hW.periodic j).sub_zsmul_eq ⌊t⌋ (x := t)
      rwa [zsmul_one, Int.self_sub_floor] at h
    have h2 : deriv (γ (.inr j)) (Int.fract t) = deriv (γ (.inr j)) t := by
      have h : (fun u => γ (.inr j) (u - ⌊t⌋)) = γ (.inr j) := funext fun u => by
        simpa only [zsmul_one] using (hγ.periodic j).sub_zsmul_eq ⌊t⌋ (x := u)
      have h' := deriv_comp_sub_const (γ (.inr j)) (⌊t⌋ : ℝ) t
      rw [h] at h'
      exact h'.symm
    rw [← h1, ← h2]
    exact hW.ne_smul _ _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩ a

/-- **Framings in the slab and in the box.**  A field `W` along the components frames the tangle
with the curves `γ` and points towards the eye within `η` of the ends exactly when the vectors that
belong to it in the box are the framing of an official framed tangle over the tangle in the box,
and it points towards the eye within `η` of the ends. -/
theorem isEndFramed_iff (hγ : T.Admits γ) (h : IsBound (T.withCurves γ hγ) R) (hη : 0 < η) :
    T.IsEndFramed γ η W ↔
      (∃ F : FramedTangleB T.numArcs T.numCircles, F.toTangleB = toBox h ∧
        (∀ i t, F.arcFrame i t = boxVector R (W (.inl i) t)) ∧
        ∀ j t, F.circleFrame j t = boxVector R (W (.inr j) t)) ∧
      ∀ i (b : Fin 2) t, |t - ((b : ℕ) : ℝ)| < η → W (.inl i) t = sightVector := by
  have hd (c : T.Component) (t : ℝ) : DifferentiableAt ℝ (γ c) t :=
    (hγ.contDiff c).differentiable (by simp) t
  constructor
  · intro hW
    have hne {c : T.Component} {t : ℝ} (ht : ∀ i, c = .inl i → t ∈ Icc (0 : ℝ) 1) (a : ℝ) :
        boxVector R (W c t) ≠ a • deriv (fun s => boxMap R (γ c s)) t := fun e => by
      obtain ⟨b, hb⟩ := (exists_boxVector_eq_iff h.1 (hd c t)).1 ⟨a, e⟩
      exact ne_smul_of_param hγ hW ht b hb
    have hend (i : Fin T.numArcs) (b : Fin 2) :
        boxVector R (W (.inl i) ((b : ℕ) : ℝ)) = (0, -1, 0) := by
      rw [hW.end_eq i b _ (by simpa using hη), boxVector_sightVector]
    exact ⟨⟨{
      toTangleB := toBox (T := T.withCurves γ hγ) h
      arcFrame := fun i t => boxVector R (W (.inl i) t)
      circleFrame := fun j t => boxVector R (W (.inr j) t)
      arcFrame_not_tangent := fun i t ht a => hne (c := .inl i) (fun _ _ => ht) a
      arcFrame_zero := fun i => by simpa using hend i 0
      arcFrame_one := fun i => by simpa using hend i 1
      arcFrame_contDiff := fun i => contDiff_boxVector.comp (hW.contDiff (.inl i))
      circleFrame_not_tangent := fun j t a => hne (c := .inr j) (by simp) a
      circleFrame_periodic := fun j t => congrArg (boxVector R) (hW.periodic j t)
      circleFrame_contDiff := fun j => contDiff_boxVector.comp (hW.contDiff (.inr j)) },
      rfl, fun _ _ => rfl, fun _ _ => rfl⟩, hW.end_eq⟩
  · rintro ⟨⟨F, hF, ha, hc⟩, hend⟩
    have harc (i : Fin T.numArcs) : F.arc i = fun t => boxMap R (γ (.inl i) t) := by
      rw [hF]
      rfl
    have hcirc (j : Fin T.numCircles) : F.circle j = fun t => boxMap R (γ (.inr j) t) := by
      rw [hF]
      rfl
    have hWa (i : Fin T.numArcs) : W (.inl i) = fun t => slabVector R (F.arcFrame i t) :=
      funext fun t => by rw [ha, slabVector_boxVector h.1]
    have hWc (j : Fin T.numCircles) : W (.inr j) = fun t => slabVector R (F.circleFrame j t) :=
      funext fun t => by rw [hc, slabVector_boxVector h.1]
    refine ⟨fun c => ?_, fun j t => ?_, fun c t ht a e => ?_, hend⟩
    · rcases c with i | j
      · rw [hWa]
        exact contDiff_slabVector.comp (F.arcFrame_contDiff i)
      · rw [hWc]
        exact contDiff_slabVector.comp (F.circleFrame_contDiff j)
    · rw [hWc]
      exact congrArg (slabVector R) (F.circleFrame_periodic j t)
    · obtain ⟨b, hb⟩ := (exists_boxVector_eq_iff h.1 (hd c t)).2 ⟨a, e⟩
      rcases c with i | j
      · exact F.arcFrame_not_tangent i t ht b (by rw [ha, harc, hb])
      · exact F.circleFrame_not_tangent j t b (by rw [hc, hcirc, hb])

/-- **Every framing of the tangle in the box comes from the slab, up to isotopy.**  An official
framed tangle over the tangle in the box can be deformed, without moving the tangle or the framing
vectors at the end points, into one whose framing belongs to a field in the slab that points towards
the eye near the ends. -/
theorem exists_isEndFramed (hγ : T.Admits γ) (h : IsBound (T.withCurves γ hγ) R)
    {F : FramedTangleB T.numArcs T.numCircles} (hF : F.toTangleB = toBox h) :
    ∃ (η : ℝ) (W : T.Component → ℝ → EuclideanSpace ℝ (Fin 3))
      (F' : FramedTangleB T.numArcs T.numCircles),
      0 < η ∧ T.IsEndFramed γ η W ∧ F.FixedEndIsotopic F' ∧ F'.toTangleB = toBox h ∧
        (∀ i t, F'.arcFrame i t = boxVector R (W (.inl i) t)) ∧
        ∀ j t, F'.circleFrame j t = boxVector R (W (.inr j) t) := by
  have harc (i : Fin T.numArcs) : F.arc i = fun t => boxMap R (γ (.inl i) t) := by
    rw [hF]
    rfl
  have hvert (i : Fin T.numArcs) (b : Fin 2) : (deriv (F.arc i) ((b : ℕ) : ℝ)).2.2 ≠ 0 := by
    rw [harc, (hasDerivAt_boxMap
      ((hγ.contDiff (.inl i)).differentiable (by simp) _).hasDerivAt).deriv]
    exact (hγ.deriv_end_eq_zero i b).2
  obtain ⟨G, hGF, hFG, hG⟩ := FramedTangleB.exists_fixedEndIsotopic_hasBlackboardEnds
    fun i => ⟨by simpa using hvert i 0, by simpa using hvert i 1⟩
  obtain ⟨ε, hε, hG⟩ := hG.exists_forall
  let χ : ℝ → ℝ := fun t => Real.smoothTransition (t / ε) * Real.smoothTransition ((1 - t) / ε)
  have hχ : ContDiff ℝ ∞ χ :=
    (Real.smoothTransition.contDiff.comp (contDiff_id.div_const ε)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const ε))
  let A : Fin T.numArcs → ℝ → ℝ × ℝ × ℝ := fun i t =>
    (0, -1, 0) + χ t • (G.arcFrame i t - (0, -1, 0))
  have hA : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, A i t = G.arcFrame i t := by
    intro i t ht
    by_cases h' : t ∈ Icc 0 ε ∪ Icc (1 - ε) 1
    · simp [A, hG i t h']
    · simp only [mem_union, mem_Icc, not_or, not_and, not_le] at h'
      have h0 : 1 ≤ t / ε := (one_le_div hε).2 (h'.1 ht.1).le
      have h1 : 1 ≤ (1 - t) / ε := by
        rw [one_le_div hε]
        by_contra hlt
        linarith [h'.2 (by linarith), ht.2]
      simp [A, χ, Real.smoothTransition.one_of_one_le h0, Real.smoothTransition.one_of_one_le h1]
  have hA' : ∀ i t, t < ε ∨ 1 - ε < t → A i t = (0, -1, 0) := by
    intro i t ht
    rcases lt_or_ge t 0 with h0 | h0
    · have : χ t = 0 := mul_eq_zero_of_left
        (Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg h0.le hε.le)) _
      simp [A, this]
    rcases lt_or_ge 1 t with h1 | h1
    · have : χ t = 0 := mul_eq_zero_of_right _ (Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le))
      simp [A, this]
    rw [hA i t ⟨h0, h1⟩]
    exact hG i t (ht.imp (fun h => ⟨h0, h.le⟩) fun h => ⟨h.le, h1⟩)
  let F' : FramedTangleB T.numArcs T.numCircles :=
    { G with
      arcFrame := A
      arcFrame_not_tangent := fun i t ht a => hA i t ht ▸ G.arcFrame_not_tangent i t ht a
      arcFrame_zero := fun i => hA' i 0 (Or.inl hε)
      arcFrame_one := fun i => hA' i 1 (Or.inr (by linarith))
      arcFrame_contDiff := fun i =>
        contDiff_const.add (hχ.smul ((G.arcFrame_contDiff i).sub contDiff_const)) }
  have hF' : F'.toTangleB = toBox h := hGF.trans hF
  have hGF' : G.IsReparam F' := FramedTangleB.isReparam_of_eqOn rfl rfl (fun _ _ _ => rfl)
    (fun _ _ => rfl) hA fun _ _ => rfl
  let W : T.Component → ℝ → EuclideanSpace ℝ (Fin 3)
    | .inl i, t => slabVector R (A i t)
    | .inr j, t => slabVector R (G.circleFrame j t)
  refine ⟨ε, W, F', hε, (isEndFramed_iff hγ h hε).2 ⟨⟨F', hF', fun i t => ?_, fun j t => ?_⟩,
    fun i b t ht => ?_⟩, hFG.trans hGF'.fixedEndIsotopic, hF', fun i t => ?_, fun j t => ?_⟩
  · exact (boxVector_slabVector h.1 _).symm
  · exact (boxVector_slabVector h.1 _).symm
  · have : A i t = boxVector R sightVector := by
      rw [boxVector_sightVector]
      refine hA' i t ?_
      fin_cases b
      · exact Or.inl (by simpa using (abs_lt.1 ht).2)
      · exact Or.inr (by have := (abs_lt.1 ht).1; simp at this; linarith)
    show slabVector R (A i t) = _
    rw [this, slabVector_boxVector h.1]
  · exact (boxVector_slabVector h.1 _).symm
  · exact (boxVector_slabVector h.1 _).symm

end Published3.Links.Slab
