/-
Fields on the strip that carry a path of form-tamed structures to tamed ones.
-/
import Canon.Lemmas.FloerApplications.Signs.Moving.EndFields
import Canon.Lemmas.RefinedNotions.SignedNaturality.FormTamed.EndGauges

/-!
# Tamed lifts

On the strip a path of complex structures is given that begins with `i` and stands still at late
times.  On the edges forms tame them for which the real vectors are isotropic, and at each end one
form tames all structures for which the two tangent spaces at the crossing are isotropic.  Then
there are invertible fields that carry them to tamed structures, keep the real vectors on the edges
and come late from one map at each crossing.

## Main definitions

* `RefinedNotions.SignedNaturality.realExtension`: the complex linear extension of a real map.
* `RefinedNotions.SignedNaturality.edgeLift`: the fields on the first edge.
* `RefinedNotions.SignedNaturality.liftRim`: the fields on the rim.

## Main results

* `RefinedNotions.SignedNaturality.exists_tamedLift`: the fields on the strip.
-/

open scoped ContDiff
open Set HeegaardFloer FloerAnalysis FloerAnalysis.Orientation FarFloer.Signs

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {d : ℕ}

section Extension

variable {T : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- The complex linear map with the values of `T` at real vectors. -/
def realExtension (T : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  T * Gauge.realPart d + Gauge.mulI d * (T * Gauge.imagPart d)

/-- The parts of a vector. -/
theorem realPart_add_mulI_imagPart (v : Fin d → ℂ) :
    Gauge.realPart d v + Gauge.mulI d (Gauge.imagPart d v) = v ∧
      Gauge.realPart d v ∈ realVectors d ∧ Gauge.imagPart d v ∈ realVectors d :=
  ⟨re_add_mulI_im v, fun _ => Complex.ofReal_im _, fun _ => Complex.ofReal_im _⟩

/-- It commutes with `i`. -/
theorem commute_realExtension (T : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    Commute (realExtension T) (Gauge.mulI d) := by
  have h₁ : ∀ v, Gauge.realPart d (Gauge.mulI d v) = -Gauge.imagPart d v := fun v => by ext k; simp
  have h₂ : ∀ v, Gauge.imagPart d (Gauge.mulI d v) = Gauge.realPart d v := fun v => by ext k; simp
  refine ContinuousLinearMap.ext fun v => ?_
  show T (Gauge.realPart d (Gauge.mulI d v)) +
      Gauge.mulI d (T (Gauge.imagPart d (Gauge.mulI d v))) =
    Gauge.mulI d (T (Gauge.realPart d v) + Gauge.mulI d (T (Gauge.imagPart d v)))
  rw [h₁, h₂, map_neg, map_add]
  simp only [Gauge.mulI_apply, smul_smul, Complex.I_mul_I, neg_one_smul]
  exact add_comm _ _

/-- Its values at real vectors. -/
theorem realExtension_real {v : Fin d → ℂ} (hv : v ∈ realVectors d) : realExtension T v = T v := by
  have h₁ : Gauge.realPart d v = v := funext fun k => Complex.ext rfl (hv k).symm
  have h₂ : Gauge.imagPart d v = 0 := funext fun k => by simp [hv k]
  show T (Gauge.realPart d v) + Gauge.mulI d (T (Gauge.imagPart d v)) = T v
  rw [h₁, h₂, map_zero, map_zero, add_zero]

/-- A map of the real vectors that is injective has an invertible extension. -/
theorem realExtension_spec (hT : ∀ v ∈ realVectors d, T v ∈ realVectors d)
    (h₀ : ∀ v ∈ realVectors d, T v = 0 → v = 0) : IsUnit (realExtension T) ∧
      ∀ v, realExtension T v ∈ realVectors d → v ∈ realVectors d := by
  have key : ∀ v, realExtension T v ∈ realVectors d → Gauge.imagPart d v = 0 := fun v h => by
    obtain ⟨-, hr, hi⟩ := realPart_add_mulI_imagPart v
    refine h₀ _ hi (funext fun k => Complex.ext ?_ (hT _ hi k))
    have := h k
    change (T (Gauge.realPart d v) k + Complex.I * T (Gauge.imagPart d v) k).im = 0 at this
    simpa [hT _ hr k] using this
  have hreal : ∀ v, Gauge.imagPart d v = 0 → v ∈ realVectors d := fun v h k => by
    simpa using congrFun h k
  refine ⟨Gauge.isUnit_of_injective fun v hv => ?_, fun v hv => hreal v (key v hv)⟩
  have h := hreal v (key v (hv ▸ fun _ => Complex.zero_im))
  exact h₀ v h ((realExtension_real h).symm.trans hv)

end Extension

/-- Maps that carry `i` to one structure agree when they agree at real vectors. -/
theorem eq_of_real {A V W : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hV : A * V = V * Gauge.mulI d)
    (hW : A * W = W * Gauge.mulI d) (h : ∀ v ∈ realVectors d, V v = W v) : V = W := by
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨e, hr, hi⟩ := realPart_add_mulI_imagPart v
  have eV : ∀ w, V (Gauge.mulI d w) = A (V w) := fun w => (DFunLike.congr_fun hV w).symm
  have eW : ∀ w, W (Gauge.mulI d w) = A (W w) := fun w => (DFunLike.congr_fun hW w).symm
  rw [← e, map_add, map_add, eV, eW, h _ hr, h _ hi]

/-- The imaginary part of a structure `A`, moved to a map that is positive with it, is injective at
real vectors. -/
theorem eq_zero_of_pos {A B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    (hA : ∃ β : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ, (∀ v ≠ 0, 0 < β v (A v)) ∧ IsIsotropicReal β)
    (hB : ∀ v ∈ realVectors d, B v ∈ realVectors d)
    (hpos : c ≠ 0 → ∀ v ∈ realVectors d, v ≠ 0 → 0 < standardForm d (B v) (A v)) {v : Fin d → ℂ}
    (hv : v ∈ realVectors d) (h : (1 - c) • Gauge.imagPart d (A v) + c • B v = 0) : v = 0 := by
  by_contra hv₀
  obtain ⟨e, hr, hi⟩ := realPart_add_mulI_imagPart (A v)
  by_cases hc₀ : c = 0
  · obtain ⟨β, hβ, hβ'⟩ := hA
    rw [hc₀, sub_zero, one_smul, zero_smul, add_zero] at h
    rw [h, map_zero, add_zero] at e
    exact (hβ v hv₀).ne' (hβ' v (A v) hv (e ▸ hr))
  · have h₁ := hpos hc₀ v hv hv₀
    have h₂ : standardForm d (B v) (A v) =
        standardForm d (B v) (Gauge.mulI d (Gauge.imagPart d (A v))) := by
      conv_lhs => rw [← e, map_add, isIsotropicReal_standardForm d _ _ (hB v hv) hr, zero_add]
    have h₃ : B v ≠ 0 := fun h => by
      rw [h, map_zero, zero_apply] at h₁
      exact lt_irrefl _ h₁
    have h₄ := (isTamingForm_standardForm d).pos (B v) h₃
    have h₅ : (1 - c) * standardForm d (B v) (A v) +
        c * standardForm d (B v) (Complex.I • B v) = 0 := by
      have := congrArg (fun w => standardForm d (B v) (Gauge.mulI d w)) h
      simp only [map_add, map_smul, map_zero, smul_eq_mul] at this
      rw [h₂]
      exact this
    have h₆ : 0 < c := lt_of_le_of_ne hc.1 (Ne.symm hc₀)
    nlinarith [mul_pos h₆ h₄, mul_nonneg (sub_nonneg.2 hc.2) h₁.le]

/-- A smooth step from zero at `R` to one at `R + 1`. -/
def lateStep (R t : ℝ) : ℝ := Real.smoothTransition (t - R)

/-- Its values. -/
theorem lateStep_spec (R t : ℝ) : lateStep R t ∈ Icc (0 : ℝ) 1 ∧ (t ≤ R → lateStep R t = 0) ∧
    (R + 1 ≤ t → lateStep R t = 1) :=
  ⟨⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    fun h => Real.smoothTransition.zero_of_nonpos (by linarith),
    fun h => Real.smoothTransition.one_of_one_le (by linarith)⟩

/-- It is smooth. -/
theorem contDiff_lateStep (R : ℝ) : ContDiff ℝ ∞ (lateStep R) :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

section Edge

variable {R : ℝ} {κ : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {θm θp : Fin d → ℝ}
  {U U' : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- The map of the real vectors on the first edge: late the maps `U a` and `U' a` of the ends, and
between them the imaginary part of the structure. -/
def edgeTurn (R : ℝ) (κ : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (U U' : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (a t : ℝ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  (1 - lateStep R (-t) - lateStep R t) • (Gauge.imagPart d * κ a (0, t)) +
    (lateStep R (-t) • U a + lateStep R t • U' a)

/-- The maps at an end keep the real vectors. -/
theorem IsEndTurn.mem_realVectors {θ : Fin d → ℝ} {k : ℝ → ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (h : IsEndTurn θ k U) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) {v : Fin d → ℂ}
    (hv : v ∈ realVectors d) : U a v ∈ realVectors d := fun k => by
  have := h.real a ha v k
  rwa [Pi.sub_apply, Complex.sub_im, hv k, sub_zero] at this

variable (h : IsStructurePath R κ) (hm : IsEndTurn θm (fun a s => κ a (s, -R)) U)
  (hp : IsEndTurn θp (fun a s => κ a (s, R)) U')
  (hedge : ∀ a ∈ Icc (0 : ℝ) 1, ∀ p ∈ strip, p.1 = 0 ∨ p.1 = 1 →
    ∃ β : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ, (∀ v ≠ 0, 0 < β v (κ a p v)) ∧ IsIsotropicReal β)
  {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
include h hm hp ha

omit h in
/-- It keeps the real vectors. -/
theorem edgeTurn_mem {v : Fin d → ℂ} (hv : v ∈ realVectors d) (t : ℝ) :
    edgeTurn R κ U U' a t v ∈ realVectors d := fun k => by
  have h₁ := hm.mem_realVectors ha hv k
  have h₂ := hp.mem_realVectors ha hv k
  show ((1 - lateStep R (-t) - lateStep R t) • Gauge.imagPart d (κ a (0, t) v) k +
    (lateStep R (-t) • U a v k + lateStep R t • U' a v k)).im = 0
  simp [h₁, h₂]

include hedge in
/-- It is injective there. -/
theorem edgeTurn_eq_zero {v : Fin d → ℂ} (hv : v ∈ realVectors d) {t : ℝ}
    (h₀ : edgeTurn R κ U U' a t v = 0) : v = 0 := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hA := hedge a ha (0, t) ⟨h0, mem_univ _⟩ (Or.inl rfl)
  obtain ⟨hc, hc₀, -⟩ := lateStep_spec R (-t)
  obtain ⟨hc', hc₀', -⟩ := lateStep_spec R t
  rcases le_total t 0 with ht | ht
  · have e : lateStep R t = 0 := hc₀' (ht.trans h.pos.le)
    change (1 - lateStep R (-t) - lateStep R t) • Gauge.imagPart d (κ a (0, t) v) +
      (lateStep R (-t) • U a v + lateStep R t • U' a v) = 0 at h₀
    rw [e, sub_zero, zero_smul, add_zero] at h₀
    refine eq_zero_of_pos hc hA (fun v hv => hm.mem_realVectors ha hv) (fun hn w hw hw₀ => ?_) hv h₀
    have : t ≤ -R := not_lt.1 fun h' => hn (hc₀ (by linarith))
    rw [(h.isStill a ha 0 h0 t).1 this]
    exact hm.pos ha hw hw₀
  · have e : lateStep R (-t) = 0 := hc₀ (by linarith [h.pos])
    change (1 - lateStep R (-t) - lateStep R t) • Gauge.imagPart d (κ a (0, t) v) +
      (lateStep R (-t) • U a v + lateStep R t • U' a v) = 0 at h₀
    rw [e, sub_zero, zero_smul, zero_add] at h₀
    refine eq_zero_of_pos hc' hA (fun v hv => hp.mem_realVectors ha hv) (fun hn w hw hw₀ => ?_) hv
      h₀
    have : R ≤ t := not_lt.1 fun h' => hn (hc₀' h'.le)
    rw [(h.isStill a ha 0 h0 t).2 this]
    exact hp.pos ha hw hw₀

omit h hm hp ha

/-- Late it is the map of the end. -/
theorem edgeTurn_apply_late (hR : 0 ≤ R) {t : ℝ} {A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (h : t ≤ -(R + 1) ∧ U a = A ∨ R + 1 ≤ t ∧ U' a = A) (v : Fin d → ℂ) :
    edgeTurn R κ U U' a t v = A v := by
  show (1 - lateStep R (-t) - lateStep R t) • Gauge.imagPart d (κ a (0, t) v) +
      (lateStep R (-t) • U a v + lateStep R t • U' a v) = A v
  rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · rw [(lateStep_spec R (-t)).2.2 (by linarith), (lateStep_spec R t).2.1 (by linarith)]
    simp
  · rw [(lateStep_spec R (-t)).2.1 (by linarith), (lateStep_spec R t).2.2 h]
    simp

/-- The field on the first edge that carries `i` to the structures `κ a`. -/
def edgeLift (R : ℝ) (κ : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (U U' : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (a t : ℝ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  Gauge.edgeMap (κ a (0, t)) * Ring.inverse (realExtension (edgeTurn R κ U U' a t))

include h hedge in
/-- The fields on an edge that fix the real vectors. -/
theorem isEdgePath_edgeMap {c : ℝ} (hc : c = 0 ∨ c = 1) :
    IsEdgePath univ (fun a t => κ a (c, t)) fun a t => Gauge.edgeMap (κ a (c, t)) := by
  have hcI : c ∈ Icc (0 : ℝ) 1 := by
    rcases hc with rfl | rfl
    exacts [left_mem_Icc.2 zero_le_one, right_mem_Icc.2 zero_le_one]
  have hs : ∀ t : ℝ, (c, t) ∈ strip := fun t => ⟨hcI, mem_univ _⟩
  refine ⟨?_, fun a ha => ?_, fun a ha t _ => ?_, fun a ha t _ => ?_⟩
  · exact continuousOn_const.add ((h.continuousOn.comp (f := fun q : ℝ × ℝ => (q.1, (c, q.2)))
      (by fun_prop) fun q hq => ⟨hq.1, hs _⟩).clm_comp continuousOn_const)
  · exact contDiffOn_const.add (((h.contDiffOn a ha).comp (f := fun t : ℝ => (c, t))
      (contDiff_const.prodMk contDiff_id).contDiffOn fun t _ => hs t).clm_comp contDiffOn_const)
  · obtain ⟨β, hβ, hβ'⟩ := hedge a ha (c, t) (hs t) hc
    exact Gauge.isUnit_edgeMap hβ hβ'
  · exact ContinuousLinearMap.ext fun v =>
      (Gauge.edgeMap_I (DFunLike.congr_fun (h.mul_self a ha (c, t) (hs t))) v).symm

include h hm hp hedge in
/-- **The fields on the first edge** are invertible and carry `i` to the structures. -/
theorem isEdgePath_edgeLift : IsEdgePath univ (fun a t => κ a (0, t)) (edgeLift R κ U U') := by
  have hs : ∀ t : ℝ, ((0 : ℝ), t) ∈ strip := fun t => ⟨left_mem_Icc.2 zero_le_one, mem_univ _⟩
  have hE := isEdgePath_edgeMap h hedge (Or.inl rfl)
  have hu : ∀ a ∈ Icc (0 : ℝ) 1, ∀ t, IsUnit (realExtension (edgeTurn R κ U U' a t)) :=
    fun a ha t => (realExtension_spec (fun v hv => edgeTurn_mem hm hp ha hv t)
      fun v hv h₀ => edgeTurn_eq_zero h hm hp hedge ha hv h₀).1
  refine ⟨?_, fun a ha => ?_, fun a ha t _ => ?_, fun a ha t _ => ?_⟩
  · have hT : ContinuousOn (fun q : ℝ × ℝ => edgeTurn R κ U U' q.1 q.2) (Icc 0 1 ×ˢ univ) := by
      have hl := (contDiff_lateStep R).continuous
      have h₁ : ContinuousOn (fun q : ℝ × ℝ => lateStep R (-q.2)) (Icc 0 1 ×ˢ univ) :=
        (hl.comp (continuous_neg.comp continuous_snd)).continuousOn
      have h₂ : ContinuousOn (fun q : ℝ × ℝ => lateStep R q.2) (Icc 0 1 ×ˢ univ) :=
        (hl.comp continuous_snd).continuousOn
      exact (((continuousOn_const.sub h₁).sub h₂).smul (continuousOn_const.clm_comp
        (h.continuousOn.comp (f := fun q : ℝ × ℝ => (q.1, ((0 : ℝ), q.2))) (by fun_prop)
          fun q hq => ⟨hq.1, hs _⟩))).add
        ((h₁.smul (hm.continuousOn.comp continuous_fst.continuousOn fun q hq => hq.1)).add
          (h₂.smul (hp.continuousOn.comp continuous_fst.continuousOn fun q hq => hq.1)))
    have hX : ContinuousOn (fun q : ℝ × ℝ => realExtension (edgeTurn R κ U U' q.1 q.2))
        (Icc 0 1 ×ˢ univ) :=
      (hT.clm_comp continuousOn_const).add (continuousOn_const.clm_comp
        (hT.clm_comp continuousOn_const))
    exact hE.continuousOn.mul (continuousOn_inverse hX fun q hq => hu q.1 hq.1 q.2)
  · have hl : ContDiffOn ℝ ∞ (lateStep R) univ := (contDiff_lateStep R).contDiffOn
    have hl' : ContDiffOn ℝ ∞ (fun t => lateStep R (-t)) univ :=
      ((contDiff_lateStep R).comp contDiff_neg).contDiffOn
    have hT : ContDiffOn ℝ ∞ (edgeTurn R κ U U' a) univ :=
      (((contDiffOn_const.sub hl').sub hl).smul (contDiffOn_const.clm_comp
        ((h.contDiffOn a ha).comp (f := fun t : ℝ => ((0 : ℝ), t))
          (contDiff_const.prodMk contDiff_id).contDiffOn fun t _ => hs t))).add
        ((hl'.smul contDiffOn_const).add (hl.smul contDiffOn_const))
    have hX : ContDiffOn ℝ ∞ (fun t => realExtension (edgeTurn R κ U U' a t)) univ :=
      (hT.clm_comp contDiffOn_const).add (contDiffOn_const.clm_comp (hT.clm_comp contDiffOn_const))
    exact (hE.contDiffOn a ha).mul (contDiffOn_inverse hX fun t _ => hu a ha t)
  · exact (hE.isUnit a ha t (mem_univ _)).mul (hu a ha t).ringInverse
  · obtain ⟨w, hw⟩ := hu a ha t
    have hc : Commute (Ring.inverse (realExtension (edgeTurn R κ U U' a t))) (Gauge.mulI d) := by
      have := commute_realExtension (edgeTurn R κ U U' a t)
      rw [← hw] at this ⊢
      rw [Ring.inverse_unit]
      exact this.units_inv_left
    rw [edgeLift, ← mul_assoc, hE.map_mulI a ha t (mem_univ _), mul_assoc, ← hc.eq, mul_assoc]

/-- Its values at real vectors, where the turn is a map `A`. -/
theorem edgeLift_real (h : IsStructurePath R κ) (hm : IsEndTurn θm (fun a s => κ a (s, -R)) U)
    (hp : IsEndTurn θp (fun a s => κ a (s, R)) U')
    (hedge : ∀ a ∈ Icc (0 : ℝ) 1, ∀ p ∈ strip, p.1 = 0 ∨ p.1 = 1 →
      ∃ β : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ,
        (∀ v ≠ 0, 0 < β v (κ a p v)) ∧ IsIsotropicReal β) (ha : a ∈ Icc (0 : ℝ) 1) {t : ℝ}
    {v : Fin d → ℂ} (hv : v ∈ realVectors d) :
    edgeLift R κ U U' a t v ∈ realVectors d ∧
      edgeTurn R κ U U' a t (edgeLift R κ U U' a t v) = v := by
  obtain ⟨hu, hr⟩ := realExtension_spec (fun v hv => edgeTurn_mem hm hp ha hv t)
    fun v hv h₀ => edgeTurn_eq_zero h hm hp hedge ha hv h₀
  have e : ∀ v, realExtension (edgeTurn R κ U U' a t)
      (Ring.inverse (realExtension (edgeTurn R κ U U' a t)) v) = v :=
    DFunLike.congr_fun (Ring.mul_inverse_cancel _ hu)
  have hw := hr _ ((e v).symm ▸ hv)
  have e' : edgeLift R κ U U' a t v = Ring.inverse (realExtension (edgeTurn R κ U U' a t)) v :=
    Gauge.edgeMap_of_real _ hw
  rw [e']
  exact ⟨hw, (realExtension_real hw).symm.trans (e v)⟩

/-- The field on the rim of the strip up to the time `R + 1` that carries `i` to the structures. -/
def liftRim (R : ℝ) (κ : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (θm θp : Fin d → ℝ)
    (U U' : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (a : ℝ) :
    ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  edgeFill (R + 1) (edgeLift R κ U U' a) (fun t => Gauge.edgeMap (κ a (1, t)))
    (endLift θm (fun a s => κ a (s, -R)) U a) (endLift θp (fun a s => κ a (s, R)) U' a)

/-- The structures at an end. -/
theorem IsStructurePath.atEnd (h : IsStructurePath R κ) (t : ℝ) :
    ContinuousOn (fun q : ℝ × ℝ => κ q.1 (q.2, t)) (Icc 0 1 ×ˢ Icc 0 1) ∧
      ∀ a ∈ Icc (0 : ℝ) 1, ContDiffOn ℝ ∞ (fun s => κ a (s, t)) (Icc 0 1) :=
  ⟨h.continuousOn.comp (f := fun q : ℝ × ℝ => (q.1, (q.2, t))) (by fun_prop)
    fun q hq => ⟨hq.1, hq.2, mem_univ _⟩, fun a ha => (h.contDiffOn a ha).comp
      (f := fun s : ℝ => (s, t)) (contDiff_id.prodMk contDiff_const).contDiffOn
      fun s hs => ⟨hs, mem_univ _⟩⟩

/-- A path that stands still after `R` does so after later times. -/
theorem IsStructurePath.mono (h : IsStructurePath R κ) {R' : ℝ} (hR : R ≤ R') :
    IsStructurePath R' κ :=
  ⟨h.pos.trans_le hR, h.continuousOn, h.contDiffOn, h.mul_self, fun a ha s hs t =>
    ⟨fun ht => ((h.isStill a ha s hs t).1 (by linarith)).trans
      ((h.isStill a ha s hs (-R')).1 (by linarith)).symm,
    fun ht => ((h.isStill a ha s hs t).2 (by linarith)).trans
      ((h.isStill a ha s hs R').2 hR).symm⟩⟩

include h hm hp hedge ha in
/-- The fields on the edges and at the ends fit together. -/
theorem edgeLift_eq_endLift (t : ℝ) :
    (t ≤ -(R + 1) → edgeLift R κ U U' a t = endLift θm (fun a s => κ a (s, -R)) U a 0 ∧
      Gauge.edgeMap (κ a (1, t)) = endLift θm (fun a s => κ a (s, -R)) U a 1) ∧
    (R + 1 ≤ t → edgeLift R κ U U' a t = endLift θp (fun a s => κ a (s, R)) U' a 0 ∧
      Gauge.edgeMap (κ a (1, t)) = endLift θp (fun a s => κ a (s, R)) U' a 1) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hE := (isEdgePath_edgeLift h hm hp hedge).map_mulI a ha t (mem_univ _)
  have hE' := (isEdgePath_edgeMap h hedge (Or.inr rfl)).map_mulI a ha t (mem_univ _)
  have hM := (hm.isEdgePath (h.atEnd (-R)).1 (h.atEnd (-R)).2).map_mulI a ha
  have hP := (hp.isEdgePath (h.atEnd R).1 (h.atEnd R).2).map_mulI a ha
  have hinv : ∀ {A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {v w : Fin d → ℂ}, IsUnit A → A w = v →
      Ring.inverse A v = w := fun hA e =>
    e ▸ DFunLike.congr_fun (Ring.inverse_mul_cancel _ hA) _
  refine ⟨fun ht => ⟨?_, ?_⟩, fun ht => ⟨?_, ?_⟩⟩
  · refine eq_of_real hE ((h.isStill a ha 0 h0 t).1 (by linarith) ▸ hM 0 h0) fun v hv => ?_
    obtain ⟨-, e⟩ := edgeLift_real h hm hp hedge ha (t := t) hv
    rw [edgeTurn_apply_late h.pos.le (Or.inl ⟨ht, rfl⟩)] at e
    rw [(hm.endLift_real ha hv).1]
    exact (hinv (hm.isUnit a ha) e).symm
  · exact eq_of_real hE' ((h.isStill a ha 1 h1 t).1 (by linarith) ▸ hM 1 h1) fun v hv =>
      (Gauge.edgeMap_of_real _ hv).trans (hm.endLift_real ha hv).2.symm
  · refine eq_of_real hE ((h.isStill a ha 0 h0 t).2 (by linarith) ▸ hP 0 h0) fun v hv => ?_
    obtain ⟨-, e⟩ := edgeLift_real h hm hp hedge ha (t := t) hv
    rw [edgeTurn_apply_late h.pos.le (Or.inr ⟨ht, rfl⟩)] at e
    rw [(hp.endLift_real ha hv).1]
    exact (hinv (hp.isUnit a ha) e).symm
  · exact eq_of_real hE' ((h.isStill a ha 1 h1 t).2 (by linarith) ▸ hP 1 h1) fun v hv =>
      (Gauge.edgeMap_of_real _ hv).trans (hp.endLift_real ha hv).2.symm

include h hm hp hedge in
/-- It is such a field. -/
theorem isRimPath_liftRim : IsRimPath (R + 1) κ (liftRim R κ θm θp U U') := by
  have hM := hm.isEdgePath (h.atEnd (-R)).1 (h.atEnd (-R)).2
  have hP := hp.isEdgePath (h.atEnd R).1 (h.atEnd R).2
  refine (h.mono (by linarith)).isRimPath (isEdgePath_edgeLift h hm hp hedge)
    (isEdgePath_edgeMap h hedge (Or.inr rfl))
    ⟨hM.continuousOn, hM.contDiffOn, hM.isUnit, fun a ha s hs => ?_⟩
    ⟨hP.continuousOn, hP.contDiffOn, hP.isUnit, fun a ha s hs => ?_⟩
    fun a ha t => edgeLift_eq_endLift h hm hp hedge ha t
  · rw [(h.isStill a ha s hs _).1 (show -(R + 1) ≤ -R by linarith)]
    exact hM.map_mulI a ha s hs
  · rw [(h.isStill a ha s hs _).2 (show R ≤ R + 1 by linarith)]
    exact hP.map_mulI a ha s hs

include h hm hp hedge ha in
/-- Where nothing moves on the rim it is one. -/
theorem liftRim_eq_one (hU : U a = 1) (hU' : U' a = 1)
    (hκ : ∀ p ∈ stripRim R, κ a p = Gauge.mulI d) {p : ℝ × ℝ} (hpr : p ∈ strip) :
    liftRim R κ θm θp U U' a p = 1 := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hκ₀ : ∀ t, κ a (0, t) = Gauge.mulI d := fun t => hκ _ ⟨⟨h0, mem_univ _⟩, Or.inl rfl⟩
  have hκ₁ : ∀ t, κ a (1, t) = Gauge.mulI d := fun t => hκ _ ⟨⟨h1, mem_univ _⟩, Or.inr (Or.inl rfl)⟩
  have e₀ : ∀ t, edgeLift R κ U U' a t = 1 := fun t =>
    eq_of_real ((isEdgePath_edgeLift h hm hp hedge).map_mulI a ha t (mem_univ _))
      (by rw [hκ₀, one_mul, mul_one]) fun v hv => by
        obtain ⟨hw, e⟩ := edgeLift_real h hm hp hedge ha (t := t) hv
        refine Eq.trans ?_ e
        set w := edgeLift R κ U U' a t v
        have hi : Gauge.imagPart d (Gauge.mulI d w) = w := funext fun k => by
          refine Complex.ext (by simp) ?_
          simp [hw k]
        show w = (1 - lateStep R (-t) - lateStep R t) • Gauge.imagPart d (κ a (0, t) w) +
          (lateStep R (-t) • U a w + lateStep R t • U' a w)
        rw [hκ₀, hi, hU, hU']
        show w = (1 - lateStep R (-t) - lateStep R t) • w + (lateStep R (-t) • w + lateStep R t • w)
        module
  have e₁ : ∀ t, Gauge.edgeMap (κ a (1, t)) = 1 := fun t => by rw [hκ₁, Gauge.edgeMap_mulI]
  have hM := (endLift_eq_one (θ := θm) (k := fun a s => κ a (s, -R)) hU fun s hs =>
    hκ _ ⟨⟨hs, mem_univ _⟩, Or.inr (Or.inr (by simp [abs_of_pos h.pos]))⟩).2
  have hP := (endLift_eq_one (θ := θp) (k := fun a s => κ a (s, R)) hU' fun s hs =>
    hκ _ ⟨⟨hs, mem_univ _⟩, Or.inr (Or.inr (le_abs_self R))⟩).2
  simp only [liftRim, edgeFill, e₀, e₁, hM _ hpr.1, hM 0 h0, hM 1 h1, hP _ hpr.1, hP 0 h0, hP 1 h1]
  module

end Edge

/-- **Tamed lifts.** The structures `κ a` on the strip begin with `i`, forms tame them on the edges
and at the ends.  Invertible fields `V a` carry them to tamed structures and keep the real vectors
on the edges; late they are maps `U a` and `U' a` at the crossings, turned by the rotations.  If the
path is `i` again on the rim for `a = 1`, `V 1` is one there and carries `κ 1` to `i`. -/
theorem exists_tamedLift {θm θp : Fin d → ℝ} (hθm : IsGeneric θm) (hθp : IsGeneric θp)
    {κ : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {R : ℝ} (h : IsStructurePath R κ)
    (hκ₀ : ∀ p ∈ strip, κ 0 p = Gauge.mulI d)
    (hedge : ∀ a ∈ Icc (0 : ℝ) 1, ∀ p ∈ strip, p.1 = 0 ∨ p.1 = 1 →
      ∃ β : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ, (∀ v ≠ 0, 0 < β v (κ a p v)) ∧
        IsIsotropicReal β)
    (hm : ∀ a ∈ Icc (0 : ℝ) 1, IsFormTamedEnd θm fun s => κ a (s, -R))
    (hp : ∀ a ∈ Icc (0 : ℝ) 1, IsFormTamedEnd θp fun s => κ a (s, R)) :
    ∃ (V : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
      (U U' : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (R' : ℝ), R ≤ R' ∧
      ContinuousOn (fun q : ℝ × (ℝ × ℝ) => V q.1 q.2) (Icc 0 1 ×ˢ strip) ∧
      (∀ p ∈ strip, V 0 p = 1) ∧
      ((∀ p ∈ strip, p.1 = 0 ∨ p.1 = 1 ∨ R ≤ |p.2| → κ 1 p = Gauge.mulI d) →
        ∀ p ∈ strip, V 1 p * κ 1 p = Gauge.mulI d * V 1 p ∧
          (p.1 = 0 ∨ p.1 = 1 ∨ R' ≤ |p.2| → V 1 p = 1)) ∧
      ∀ a ∈ Icc (0 : ℝ) 1, ContDiffOn ℝ ∞ (V a) strip ∧ (∀ p ∈ strip, IsUnit (V a p)) ∧
        (∀ p ∈ strip, p.1 = 0 ∨ p.1 = 1 → V a p '' realVectors d = realVectors d) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ t,
          (t ≤ -R' → V a (s, t) = TR.endRotation θm (-s) * U a * TR.endRotation θm s) ∧
          (R' ≤ t → V a (s, t) = TR.endRotation θp (-s) * U' a * TR.endRotation θp s)) ∧
        ∃ Km Kp, IsTamedField θm θp (fun p => V a p * κ a p * Ring.inverse (V a p)) Km Kp := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨U, hU⟩ := exists_isEndTurn hθm (k := fun a s => κ a (s, -R)) (h.atEnd (-R)).1
    (fun a ha s hs => h.mul_self a ha (s, -R) ⟨hs, mem_univ _⟩)
    (fun s hs => hκ₀ (s, -R) ⟨hs, mem_univ _⟩) hm
  obtain ⟨U', hU'⟩ := exists_isEndTurn hθp (k := fun a s => κ a (s, R)) (h.atEnd R).1
    (fun a ha s hs => h.mul_self a ha (s, R) ⟨hs, mem_univ _⟩)
    (fun s hs => hκ₀ (s, R) ⟨hs, mem_univ _⟩) hp
  have hrim := isRimPath_liftRim h hU hU' hedge
  obtain ⟨G, hG0, hGc, hG⟩ := hrim.exists_lifts (g := fun _ => 1) ⟨contDiffOn_const,
    fun _ _ => isUnit_one, fun p hp => by rw [hκ₀ p hp, one_mul, mul_one],
    fun p hp => (liftRim_eq_one h hU hU' hedge h0 hU.zero hU'.zero (fun q hq => hκ₀ q hq.1)
      hp.1).symm⟩
  have hrim' := fun a ha => edgeFill_eq (by linarith [h.pos] : 0 < R + 1)
    (edgeLift_eq_endLift h hU hU' hedge (a := a) ha)
  -- the gauges of the structures at the ends
  set J : ℝ → ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun a =>
    endStructure θm (fun s => κ a (s, -R)) (U a) with hJ
  set J' : ℝ → ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun a =>
    endStructure θp (fun s => κ a (s, R)) (U' a) with hJ'
  set P : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun a p =>
    scaledGauge (J a) (lateStep (R + 1) (-p.2), p.1) *
      scaledGauge (J' a) (lateStep (R + 1) p.2, p.1) with hP
  have hJt : ∀ a ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, IsTamedBy (standardForm d) (J a s) :=
    fun a ha s hs => hU.isTamedBy ha hs
  have hJt' : ∀ a ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, IsTamedBy (standardForm d) (J' a s) :=
    fun a ha s hs => hU'.isTamedBy ha hs
  have hstep := fun t => (lateStep_spec (R + 1) t).1
  have hPu : ∀ a ∈ Icc (0 : ℝ) 1, ∀ p ∈ strip, IsUnit (P a p) := fun a ha p hp =>
    (scaledGauge_spec (hJt a ha) ⟨hstep _, hp.1⟩).1.mul
      (scaledGauge_spec (hJt' a ha) ⟨hstep _, hp.1⟩).1
  have hPm : ∀ a ∈ Icc (0 : ℝ) 1, ∀ p ∈ strip, p.2 ≤ 0 →
      P a p = scaledGauge (J a) (lateStep (R + 1) (-p.2), p.1) := fun a ha p hp ht => by
    simp only [hP, (lateStep_spec (R + 1) p.2).2.1 (by linarith [h.pos]),
      scaledGauge_zero (hJt' a ha) hp.1, mul_one]
  have hPp : ∀ a ∈ Icc (0 : ℝ) 1, ∀ p ∈ strip, 0 ≤ p.2 →
      P a p = scaledGauge (J' a) (lateStep (R + 1) p.2, p.1) := fun a ha p hp ht => by
    simp only [hP, (lateStep_spec (R + 1) (-p.2)).2.1 (by linarith [h.pos]),
      scaledGauge_zero (hJt a ha) hp.1, one_mul]
  have hP1 : ∀ a, U a = 1 → U' a = 1 → (∀ p ∈ stripRim R, κ a p = Gauge.mulI d) →
      ∀ p ∈ strip, P a p = 1 := fun a hUa hUa' hκ p hp => by
    simp only [hP, hJ, hJ']
    rw [(endLift_eq_one (θ := θm) (k := fun a s => κ a (s, -R)) hUa fun s hs =>
        hκ _ ⟨⟨hs, mem_univ _⟩, Or.inr (Or.inr (by simp [abs_of_pos h.pos]))⟩).1 _ hp.1,
      (endLift_eq_one (θ := θp) (k := fun a s => κ a (s, R)) hUa' fun s hs =>
        hκ _ ⟨⟨hs, mem_univ _⟩, Or.inr (Or.inr (le_abs_self R))⟩).1 _ hp.1, mul_one]
  have hPc : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => P q.1 q.2) (Icc 0 1 ×ˢ strip) := by
    have hl := (contDiff_lateStep (R + 1)).continuous
    exact ((continuousOn_scaledGauge hJt (hU.continuousOn_endStructure (h.atEnd (-R)).1).2.2).comp
      (f := fun q : ℝ × (ℝ × ℝ) => (q.1, (lateStep (R + 1) (-q.2.2), q.2.1))) (by fun_prop)
      fun q hq => ⟨hq.1, hstep _, hq.2.1⟩).mul
      ((continuousOn_scaledGauge hJt' (hU'.continuousOn_endStructure (h.atEnd R).1).2.2).comp
        (f := fun q : ℝ × (ℝ × ℝ) => (q.1, (lateStep (R + 1) q.2.2, q.2.1))) (by fun_prop)
        fun q hq => ⟨hq.1, hstep _, hq.2.1⟩)
  have hPs : ∀ a ∈ Icc (0 : ℝ) 1, ContDiffOn ℝ ∞ (P a) strip := fun a ha => by
    have hl := contDiff_lateStep (R + 1)
    exact ((contDiffOn_scaledGauge (hJt a ha)
      (hU.contDiffOn_endStructure ha ((h.atEnd (-R)).2 a ha))).comp
      (f := fun p : ℝ × ℝ => (lateStep (R + 1) (-p.2), p.1))
      ((hl.comp contDiff_snd.neg).prodMk contDiff_fst).contDiffOn
      fun p hp => ⟨hstep _, hp.1⟩).mul
      ((contDiffOn_scaledGauge (hJt' a ha)
        (hU'.contDiffOn_endStructure ha ((h.atEnd R).2 a ha))).comp
        (f := fun p : ℝ × ℝ => (lateStep (R + 1) p.2, p.1))
        ((hl.comp contDiff_snd).prodMk contDiff_fst).contDiffOn fun p hp => ⟨hstep _, hp.1⟩)
  have hGi : ∀ a ∈ Icc (0 : ℝ) 1, ∀ p ∈ strip,
      Ring.inverse (G a p) * κ a p = Gauge.mulI d * Ring.inverse (G a p) := fun a ha p hp => by
    have hu := (hG a ha).isUnit p hp
    calc Ring.inverse (G a p) * κ a p =
        Ring.inverse (G a p) * (κ a p * G a p) * Ring.inverse (G a p) := by
          rw [mul_assoc, mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]
      _ = _ := by
        rw [(hG a ha).map_mulI p hp, ← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]
  have hloop' : (∀ p ∈ strip, p.1 = 0 ∨ p.1 = 1 ∨ R ≤ |p.2| → κ 1 p = Gauge.mulI d) →
      U 1 = 1 ∧ U' 1 = 1 := fun hl =>
    ⟨hU.one fun s hs => hl (s, -R) ⟨hs, mem_univ _⟩ (Or.inr (Or.inr (by simp [abs_of_pos h.pos]))),
      hU'.one fun s hs => hl (s, R) ⟨hs, mem_univ _⟩ (Or.inr (Or.inr (le_abs_self R)))⟩
  have hPr : ∀ a ∈ Icc (0 : ℝ) 1, ∀ p ∈ strip, p.1 = 0 ∨ p.1 = 1 → ∀ v ∈ realVectors d,
      P a p v = v := by
    rintro a ha ⟨s, t⟩ - hs v hv
    obtain ⟨e₀, e₁⟩ := scaledGauge_real (hJt a ha) (hstep (-t)) hv
    obtain ⟨e₀', e₁'⟩ := scaledGauge_real (hJt' a ha) (hstep t) hv
    rcases hs with rfl | rfl
    · simp only [hP, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, e₀', e₀]
    · simp only [hP, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, e₁', e₁]
  have hend : ∀ {N Γ : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}, IsUnit N → IsUnit Γ →
      Γ * Ring.inverse (Ring.inverse N * Γ) = N := fun {N Γ} hN hΓ => by
    calc Γ * Ring.inverse (Ring.inverse N * Γ) =
        N * (Ring.inverse N * Γ * Ring.inverse (Ring.inverse N * Γ)) := by
          rw [← mul_assoc, ← mul_assoc, Ring.mul_inverse_cancel _ hN, one_mul]
      _ = N := by rw [Ring.mul_inverse_cancel _ (hN.ringInverse.mul hΓ), mul_one]
  clear_value P
  refine ⟨fun a p => P a p * Ring.inverse (G a p), U, U', R + 2, by linarith,
    hPc.mul (continuousOn_inverse hGc fun q hq => (hG q.1 hq.1).isUnit q.2 hq.2), fun p hp => ?_,
    fun hloop p hp => ⟨?_, fun hpr => ?_⟩, fun a ha => ⟨(hPs a ha).mul (contDiffOn_inverse
      (hG a ha).contDiffOn (hG a ha).isUnit), fun p hp => ?_, fun p hp hpe => ?_,
    fun s hs t => ⟨fun ht => ?_, fun ht => ?_⟩, J a, J' a, ?_⟩⟩
  · show P 0 p * Ring.inverse (G 0 p) = 1
    rw [hP1 0 hU.zero hU'.zero (fun q hq => hκ₀ q hq.1) p hp, hG0 p hp, Ring.inverse_one, one_mul]
  · obtain ⟨e, e'⟩ := hloop' hloop
    show P 1 p * Ring.inverse (G 1 p) * κ 1 p = Gauge.mulI d * (P 1 p * Ring.inverse (G 1 p))
    rw [hP1 1 e e' (fun q hq => hloop q hq.1 hq.2) p hp, one_mul, hGi 1 h1 p hp]
  · obtain ⟨e, e'⟩ := hloop' hloop
    have hκ₁ : ∀ q ∈ stripRim R, κ 1 q = Gauge.mulI d := fun q hq => hloop q hq.1 hq.2
    show P 1 p * Ring.inverse (G 1 p) = 1
    rw [hP1 1 e e' hκ₁ p hp, (hG 1 h1).eq_rim p ⟨hp, hpr.imp_right (Or.imp_right fun ht => by
      linarith)⟩, liftRim_eq_one h hU hU' hedge h1 e e' hκ₁ hp, Ring.inverse_one, one_mul]
  · exact (hPu a ha p hp).mul ((hG a ha).isUnit p hp).ringInverse
  · -- the real vectors on the edges
    have hl : ∀ w, Ring.inverse (G a p) (G a p w) = w :=
      DFunLike.congr_fun (Ring.inverse_mul_cancel _ ((hG a ha).isUnit p hp))
    have hPv := hPr a ha p hp hpe
    obtain ⟨hGv, hGv'⟩ : (∀ v ∈ realVectors d, G a p v ∈ realVectors d) ∧
        ∀ v ∈ realVectors d, ∃ w ∈ realVectors d, G a p w = v := by
      rw [(hG a ha).eq_rim p ⟨hp, hpe.imp_right Or.inl⟩]
      obtain ⟨s, t⟩ := p
      rcases hpe with rfl | rfl
      · rw [liftRim, ((hrim' a ha).1 t).1]
        refine ⟨fun v hv => (edgeLift_real h hU hU' hedge ha hv).1, fun v hv =>
          ⟨edgeTurn R κ U U' a t v, edgeTurn_mem hU hU' ha hv t, ?_⟩⟩
        obtain ⟨hx, e⟩ := edgeLift_real h hU hU' hedge ha (t := t) (edgeTurn_mem hU hU' ha hv t)
        refine sub_eq_zero.1 (edgeTurn_eq_zero h hU hU' hedge ha (t := t) (fun k => ?_) ?_)
        · rw [Pi.sub_apply, Complex.sub_im, hx k, hv k, sub_zero]
        · rw [map_sub, e, sub_self]
      · rw [liftRim, ((hrim' a ha).1 t).2]
        have e : ∀ v ∈ realVectors d, Gauge.edgeMap (κ a (1, t)) v = v := fun v hv =>
          Gauge.edgeMap_of_real _ hv
        exact ⟨fun v hv => (e v hv).symm ▸ hv, fun v hv => ⟨v, hv, e v hv⟩⟩
    have hV : ∀ w ∈ realVectors d, (P a p * Ring.inverse (G a p)) (G a p w) = w := fun w hw =>
      (congrArg (P a p) (hl w)).trans (hPv w hw)
    refine Subset.antisymm ?_ fun w hw => ⟨G a p w, hGv w hw, hV w hw⟩
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨w, hw, rfl⟩ := hGv' v hv
    exact (hV w hw).symm ▸ hw
  · show P a (s, t) * Ring.inverse (G a (s, t)) = turnedMap θm (U a) s
    rw [hPm a ha (s, t) ⟨hs, mem_univ _⟩ (by linarith [h.pos]),
      (lateStep_spec (R + 1) (-t)).2.2 (by linarith), (hG a ha).eq_rim (s, t)
        ⟨⟨hs, mem_univ _⟩, Or.inr (Or.inr (le_abs'.2 (Or.inl (by linarith))))⟩, liftRim,
      ((hrim' a ha).2 s t).1 (by linarith)]
    exact hend (isUnit_turnedMap (hU.isUnit a ha) s) (scaledGauge_spec (hJt a ha) ⟨h1, hs⟩).1
  · show P a (s, t) * Ring.inverse (G a (s, t)) = turnedMap θp (U' a) s
    rw [hPp a ha (s, t) ⟨hs, mem_univ _⟩ (by linarith [h.pos]),
      (lateStep_spec (R + 1) t).2.2 (by linarith), (hG a ha).eq_rim (s, t)
        ⟨⟨hs, mem_univ _⟩, Or.inr (Or.inr (le_abs'.2 (Or.inr (by linarith))))⟩, liftRim,
      ((hrim' a ha).2 s t).2 (by linarith)]
    exact hend (isUnit_turnedMap (hU'.isUnit a ha) s) (scaledGauge_spec (hJt' a ha) ⟨h1, hs⟩).1
  · have hV := (hPs a ha).mul (contDiffOn_inverse (hG a ha).contDiffOn (hG a ha).isUnit)
    have hVu : ∀ p ∈ strip, IsUnit (P a p * Ring.inverse (G a p)) := fun p hp =>
      (hPu a ha p hp).mul ((hG a ha).isUnit p hp).ringInverse
    have key : ∀ p ∈ strip, ∀ {A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)},
        A * P a p = P a p * Gauge.mulI d → P a p * Ring.inverse (G a p) * κ a p *
          Ring.inverse (P a p * Ring.inverse (G a p)) = A := fun p hp A hA => by
      rw [mul_assoc (P a p), hGi a ha p hp, ← mul_assoc (P a p), ← hA, mul_assoc A,
        mul_assoc A, Ring.mul_inverse_cancel _ (hVu p hp), mul_one]
    have key₁ : ∀ p ∈ strip, p.2 ≤ 0 → P a p * Ring.inverse (G a p) * κ a p *
        Ring.inverse (P a p * Ring.inverse (G a p)) =
          Scaling.scaleToI (lateStep (R + 1) (-p.2)) (J a p.1) := fun p hp ht => by
      refine key p hp ?_
      rw [hPm a ha p hp ht]
      exact (scaledGauge_spec (q := (lateStep (R + 1) (-p.2), p.1)) (hJt a ha) ⟨hstep _, hp.1⟩).2
    have key₂ : ∀ p ∈ strip, 0 ≤ p.2 → P a p * Ring.inverse (G a p) * κ a p *
        Ring.inverse (P a p * Ring.inverse (G a p)) =
          Scaling.scaleToI (lateStep (R + 1) p.2) (J' a p.1) := fun p hp ht => by
      refine key p hp ?_
      rw [hPp a ha p hp ht]
      exact (scaledGauge_spec (q := (lateStep (R + 1) p.2, p.1)) (hJt' a ha) ⟨hstep _, hp.1⟩).2
    have hone : ∀ {A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}, IsTamedBy (standardForm d) A →
        Scaling.scaleToI 1 A = A := fun hA => Scaling.scaleToI_one hA.sq (hA.isUnit h1).1
    have hJs : ContDiffOn ℝ ∞ (J a) (Icc 0 1) :=
      hU.contDiffOn_endStructure ha ((h.atEnd (-R)).2 a ha)
    have hJs' : ContDiffOn ℝ ∞ (J' a) (Icc 0 1) :=
      hU'.contDiffOn_endStructure ha ((h.atEnd R).2 a ha)
    have hJe : IsTamedEnd θm (J a) := hU.isTamedEnd ha
    have hJe' : IsTamedEnd θp (J' a) := hU'.isTamedEnd ha
    clear_value J J'
    refine ⟨(hV.mul (h.contDiffOn a ha)).mul (contDiffOn_inverse hV hVu), ?_, ?_, fun p hp => ?_,
      hJe, hJe'⟩
    · refine (EndLimit.of_fst hJs (-1)).congr (T₀ := R + 2) fun p hp ht => ?_
      have ht' : p.2 ≤ -(R + 2) := by
        push_cast at ht
        linarith
      rw [key₁ p hp (by linarith [h.pos]), (lateStep_spec (R + 1) (-p.2)).2.2 (by linarith),
        hone (hJt a ha p.1 hp.1)]
    · refine (EndLimit.of_fst hJs' 1).congr (T₀ := R + 2) fun p hp ht => ?_
      have ht' : R + 2 ≤ p.2 := by simpa using ht
      rw [key₂ p hp (by linarith [h.pos]), (lateStep_spec (R + 1) p.2).2.2 (by linarith),
        hone (hJt' a ha p.1 hp.1)]
    · refine ⟨standardForm d, ?_, fun _ => isIsotropicReal_standardForm d⟩
      rcases le_total p.2 0 with ht | ht
      · rw [key₁ p hp ht]
        exact (hJt a ha p.1 hp.1).scale (hstep _)
      · rw [key₂ p hp ht]
        exact (hJt' a ha p.1 hp.1).scale (hstep _)

end RefinedNotions.SignedNaturality
