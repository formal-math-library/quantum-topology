/-
Signs of operators on a cylinder between two perturbations.
-/
import Canon.Lemmas.MonopoleFloer.Levels.Nearby
import Canon.Lemmas.MonopoleFloer.Signs.ChangedLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Continuation.Signs
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cylinder.LineSigns

/-!
# Signs on a cylinder between two perturbations

Two regular data which differ in their perturbations and in their allowed pairs are joined by a
cylinder.  The signs of the linearised monopole equations on it are signs in normal form for all
limits, up to one sign for each limit and up to one sign for the cylinder.

## Main definition

* `FurtherProofs.MonopoleKnot.SpincBundle.Continuation.labels s t`: the limits at the two ends.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.Continuation.exists_isMultiple_limits`: **the signs on
  the cylinder**.
-/

open scoped ContDiff
open Set Filter Function MeasureTheory MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.Continuation

open InstantonKnot

section Factors

variable {ι E F E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace E] [CompleteSpace F] {l : Filter ι}
  [l.NeBot] {P : ι → Pieces E F (E₁ × E₂) (F₁ × F₂)} {χ c c₁ c₂ : ℤ} {𝒟 : Set (E →L[ℝ] F)}
  {σ τ : BorderFunction E F} {𝒟₁ : Set (E₁ →L[ℝ] F₁)} {σ₁ τ₁ : BorderFunction E₁ F₁}
  {𝒟₂ : Set (E₂ →L[ℝ] F₂)} {σ₂ τ₂ : BorderFunction E₂ F₂}

/-- Signs which multiply in the same way differ by factors which multiply. -/
private theorem eq_mul_of_multiplies (h : IsGlueing l P 𝒟 𝒟₁ 𝒟₂) (h₁ : Orients 𝒟₁ σ₁)
    (h₂ : Orients 𝒟₂ σ₂) (hτ : Multiplies l P χ 𝒟 τ 𝒟₁ τ₁ 𝒟₂ τ₂)
    (hσ : Multiplies l P χ 𝒟 σ 𝒟₁ σ₁ 𝒟₂ σ₂) (m : IsMultiple c 𝒟 τ σ) (m₁ : IsMultiple c₁ 𝒟₁ τ₁ σ₁)
    (m₂ : IsMultiple c₂ 𝒟₂ τ₂ σ₂) (hc₁ : c₁ * c₁ = 1) (hc₂ : c₂ * c₂ = 1) (hχ : χ * χ = 1) :
    c = c₁ * c₂ := by
  have h1 := h.multiplies_unique h₁ h₂ (h.multiplies_of_isMultiple hτ m m₁ m₂ hc₁ hc₂) hσ
  linear_combination χ * c₁ * c₂ * h1 - c * (χ * χ * (c₂ * c₂) * hc₁ + χ * χ * hc₂ + hχ) +
    c₁ * c₂ * hχ

omit [CompleteSpace E] [CompleteSpace F] in
private theorem isMultiple_of_mul {σ₀ : BorderFunction E F} (h : IsMultiple c 𝒟 σ₀ σ)
    (h' : IsMultiple (c₁ * c₂) 𝒟 σ₀ τ) (hc₁ : c₁ * c₁ = 1) (hc₂ : c₂ = 1) :
    IsMultiple (c * c₁) 𝒟 τ σ := fun p q S hS i => by
  rw [h S hS i, h' S hS i, hc₂]
  linear_combination -c * σ₀ S * hc₁

end Factors

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M 4} {S : SpincBundle T} {N N' : CountedDatum}

/-- The limits `s` and `t` at the two ends. -/
def labels (s : N.Label) (t : N'.Label) : ∀ k, (slices N N' k).Label
  | .inl _ => s
  | .inr _ => t

theorem update_labels_inl (s s' : N.Label) (t : N'.Label) :
    update (labels s t) (.inl ()) s' = labels s' t :=
  funext fun
    | .inl _ => update_self ..
    | .inr _ => update_of_ne Sum.inr_ne_inl ..

theorem update_labels_inr (s : N.Label) (t t' : N'.Label) :
    update (labels s t) (.inr ()) t' = labels s t' :=
  funext fun
    | .inl _ => update_of_ne Sum.inl_ne_inr ..
    | .inr _ => update_self ..

/-- The signs of the datum multiply over the cylinder. -/
private theorem multiplies_line (N : CountedDatum) (a : ℝ) (r s t : N.Label) :
    Multiplies atTop (N.cuts 1 (one_mul 1) a)
      ((-1) ^ ((r.degree N.parity + s.degree N.parity) *
        (s.degree N.parity + t.degree N.parity)).val)
      (N.lines 1 (one_mul 1) r.term t.term) (N.normalSigns.line t r)
      (N.lines 1 (one_mul 1) r.term s.term) (N.normalSigns.line s r)
      (N.lines 1 (one_mul 1) s.term t.term) (N.normalSigns.line t s) := by
  have h := SliceDatum.multiplies_endSigns (N.normalSigns.isNormalLine (by norm_num)) (one_mul 1)
    N.isRegular (N.hasParity_lines N.isRegular.hasRegularLines N.orientation (p := N.parity)
      (fun _ => rfl) _ _) a r s t
  rwa [if_pos rfl, endSigns_one, endSigns_one, endSigns_one] at h

private theorem orients_line (N : CountedDatum) (s t : N.Label) :
    Orients (N.lines 1 (one_mul 1) s.term t.term) (N.normalSigns.line t s) := by
  have h := SliceDatum.orients_endSigns (N.normalSigns.isNormalLine (by norm_num)) (one_mul 1) s t
  rwa [endSigns_one] at h

section Ends

variable {W : S.Continuation N N'} {φ : ∀ k, (slices N N' k).metric.FormTerm} {o : FormSigns T}
  (σ : W.NormalSigns (fun _ => 0) parity (endSigns N N') φ o)

/-- The signs multiply at the first end. -/
private theorem multiplies_inl (h : (-1 : ℝ) * -1 = 1) (s s' : N.Label) (t : N'.Label) :
    Multiplies atTop (W.pieces (.inl ())) 1 (W.operators (labels s' t) 1)
      (σ.sign (labels s' t) 1) (W.operators (labels s t) 1) (σ.sign (labels s t) 1)
      (N.lines (-1) h s.term s'.term) (N.normalSigns.line s s') := by
  have h1 := σ.areCoherent.multiplies (labels s t) (.inl ()) s' 1
  have h2 : endSign (Sum.elim (fun _ => -1) fun _ => 1) (fun _ => 0)
      (fun k s => SliceDatum.Label.degree (parity k) s) σ.parity (labels s t) (.inl ()) s' = 1 := by
    have h1 : (-1 : ℝ) ≠ 1 := by norm_num
    simp [endSign, h1]
  rw [update_labels_inl, h2] at h1
  have h3 := endSigns_neg_one (σ := N.normalSigns.line) s s'
  exact h3 ▸ h1

/-- The signs multiply at the second end. -/
private theorem multiplies_inr (s : N.Label) (t t' : N'.Label) :
    Multiplies atTop (W.pieces (.inr ()))
      ((-1) ^ ((t.degree N'.parity + t'.degree N'.parity) * σ.parity (labels s t)).val)
      (W.operators (labels s t') 1) (σ.sign (labels s t') 1) (W.operators (labels s t) 1)
      (σ.sign (labels s t) 1) (N'.lines 1 (one_mul 1) t.term t'.term)
      (N'.normalSigns.line t' t) := by
  have h1 := σ.areCoherent.multiplies (labels s t) (.inr ()) t' 1
  have h2 : endSign (Sum.elim (fun _ => -1) fun _ => 1) (fun _ => 0)
      (fun k s => SliceDatum.Label.degree (parity k) s) σ.parity (labels s t) (.inr ()) t' =
      (-1) ^ ((t.degree N'.parity + t'.degree N'.parity) * σ.parity (labels s t)).val := by
    simp only [endSign, Sum.elim_inr, if_true, lt_irrefl, and_false, finsum_false, finsum_zero,
      mul_zero, ZMod.val_zero, pow_zero, mul_one]
    rfl
  rw [update_labels_inr, h2] at h1
  have h3 := endSigns_one (σ := N'.normalSigns.line) t t'
  exact h3 ▸ h1

end Ends

variable {D : SliceDatum} {c c' : D.Change} {hc : c.datum.IsRegular} {hc' : c'.datum.IsRegular}
  {d : c.datum.OrientationData} {d' : c'.datum.OrientationData}
  {W : S.Continuation (hc.counted d) (hc'.counted d')}
  {j : OpenPartialHomeomorph (ℝ × D.Slice) M} (hj : D.spinc.pairs.IsIdentification S.pairs j)
  (hs : j.source = univ) (ht : j.target = univ) {r r' : ℝ}
  (hl : ∀ p, 0 < -1 * p.1 → W.toEnds.map (.inl ()) p = j (p.1 + -1 * r, p.2))
  (hr : ∀ p, 0 < 1 * p.1 → W.toEnds.map (.inr ()) p = j (p.1 + 1 * r', p.2))

include hl hr in
/-- Operators between two limits over the cylinder have these limits over the four-manifold. -/
theorem carriedOperator_mem_labels {s : c.datum.Label} {t : c'.datum.Label}
    {K : D.spinc.pairs.jets →L[ℝ] Lp PairSpace 2 D.metric.cylinder.volume}
    (hK : K ∈ D.lines (-1) (by norm_num) t.term s.term) :
    carriedOperator hj hs ht K ∈
      W.operators (labels (N := hc.counted d) (N' := hc'.counted d') s t) 1 := by
  have h2 : K ∈ D.lines 1 (one_mul 1) s.term t.term :=
    (SliceDatum.lines_of_neg (N := D) (by norm_num) (one_mul 1) (neg_neg 1).symm _ _).ge hK
  have h3 := W.isSplitting_carriedOperator (k := .inl ()) hj hs ht hl (s := s) hK
  have h4 := W.isSplitting_carriedOperator (k := .inr ()) hj hs ht hr (s := t) h2
  obtain ⟨b, -, -, rfl⟩ := hK
  exact carriedOperator_mem_operators hj hs ht rfl (Sum.rec (fun _ => h3) fun _ => h4)

variable {ρ : D.Limit → D.Limit →
    BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
  (hρ : D.IsLimitLine ρ) {e : c.datum.Label → ℤ} {e' : c'.datum.Label → ℤ}
  (he : c.IsLimitSign hc.hasRegularLines ρ (hc.counted d).normalSigns.line e)
  (he' : c'.IsLimitSign hc'.hasRegularLines ρ (hc'.counted d').normalSigns.line e')
  {φ : ∀ k, (slices (hc.counted d) (hc'.counted d') k).metric.FormTerm} {o : FormSigns T}
  (σ : W.NormalSigns (fun _ => 0) parity (endSigns (hc.counted d) (hc'.counted d')) φ o)

include hl hr hρ he he' in
/-- **The signs on the cylinder** are signs in normal form for all limits, up to one sign for each
limit and up to one sign for the cylinder. -/
theorem exists_isMultiple_limits : ∃ η : ℤ, η * η = 1 ∧ ∀ (s : c.datum.Label) (t : c'.datum.Label),
    IsMultiple (η * (e s * e' t)) (D.lines (-1) (by norm_num) t.term s.term)
      (ρ (c'.toLimit hc'.hasRegularLines t) (c.toLimit hc.hasRegularLines s))
      (Cobordism.carriedSigns hj hs ht
        (σ.sign (labels (N := hc.counted d) (N' := hc'.counted d') s t) 1)) := by
  have h0 (s : c.datum.Label) (t : c'.datum.Label) :
      IsOperatorClass (D.lines (-1) (by norm_num) t.term s.term) := by
    have h := (SliceDatum.isGlueing_limits 0 (c'.toLimit hc'.hasRegularLines t)
      (c'.toLimit hc'.hasRegularLines t) (c.toLimit hc.hasRegularLines s)).whole
    rwa [SliceDatum.Change.term_toLimit, SliceDatum.Change.term_toLimit] at h
  have h1 (s : c.datum.Label) (t : c'.datum.Label) :
      Orients (D.lines (-1) (by norm_num) t.term s.term)
        (ρ (c'.toLimit hc'.hasRegularLines t) (c.toLimit hc.hasRegularLines s)) := by
    have h := hρ.orients (c'.toLimit hc'.hasRegularLines t) (c.toLimit hc.hasRegularLines s)
    rwa [SliceDatum.Change.term_toLimit, SliceDatum.Change.term_toLimit] at h
  have h2 (s : c.datum.Label) (t : c'.datum.Label) :
      Orients (D.lines (-1) (by norm_num) t.term s.term) (Cobordism.carriedSigns hj hs ht
        (σ.sign (labels (N := hc.counted d) (N' := hc'.counted d') s t) 1)) :=
    ⟨fun hS hS' => (((σ.areCoherent.orientsMoving _).orients 1).carried
      ((σ.areCoherent.orientsMoving _).isOperatorClass 1)).mul_eq_sign
        (carriedOperator_mem_labels hj hs ht hl hr hS)
        (carriedOperator_mem_labels hj hs ht hl hr hS')⟩
  choose f hf hf' using fun s t => (h1 s t).exists_isMultiple (h2 s t) (h0 s t)
  have h3 (s s' : c.datum.Label) (t : c'.datum.Label) : f s' t = f s t * (e s * e s') := by
    have g1 := W.multiplies_carried (k := .inl ()) hj hs ht hl
      (𝒟' := D.lines (-1) (by norm_num) t.term s'.term)
      (𝒟₁' := D.lines (-1) (by norm_num) t.term s.term)
      (multiplies_inl (N := hc.counted d) (N' := hc'.counted d') σ (by norm_num) s s' t)
      (fun K hK => carriedOperator_mem_labels hj hs ht hl hr hK)
      fun K hK => carriedOperator_mem_labels hj hs ht hl hr hK
    have g2 := hρ.multiplies_cuts (-(3 + r) / 2) (c'.toLimit hc'.hasRegularLines t)
      (c.toLimit hc.hasRegularLines s) (c.toLimit hc.hasRegularLines s')
    have g3 := SliceDatum.isGlueing_limits (-(3 + r) / 2) (c'.toLimit hc'.hasRegularLines t)
      (c.toLimit hc.hasRegularLines s) (c.toLimit hc.hasRegularLines s')
    simp only [SliceDatum.Change.term_toLimit] at g2 g3
    have g4 := ((hc.counted d).normalSigns.isNormalLine (by norm_num)).orients s s'
    have g5 : e s * e s' * (e s * e s') = 1 := by
      rw [mul_mul_mul_comm, he.mul_self, he.mul_self, one_mul]
    exact eq_mul_of_multiplies g3 (h2 s t) g4 g2 g1 (hf' s' t) (hf' s t) (he.isMultiple s s')
      (hf s t) g5 (one_mul 1)
  obtain ⟨β⟩ : Nonempty D.ComplexTerm := inferInstance
  have h4 (t t' : c'.datum.Label) : f (.inr β) t' * e' t' = f (.inr β) t * e' t := by
    have a1 (t : c'.datum.Label) : D.lines 1 (one_mul 1) β.1 t.term =
        D.lines (-1) (by norm_num) t.term β.1 :=
      SliceDatum.lines_of_neg (by norm_num) (one_mul 1) (neg_neg 1).symm _ _
    have g1 := W.multiplies_carried (k := .inr ()) hj hs ht hr
      (𝒟' := D.lines 1 (one_mul 1) β.1 t'.term) (𝒟₁' := D.lines 1 (one_mul 1) β.1 t.term)
      (multiplies_inr (N := hc.counted d) (N' := hc'.counted d') σ (.inr β) t t')
      (fun K hK => carriedOperator_mem_labels hj hs ht hl hr ((a1 t').le hK))
      fun K hK => carriedOperator_mem_labels hj hs ht hl hr ((a1 t).le hK)
    have g2 := multiplies_line (hc'.counted d') (-(3 + r') / 2) (.inr β) t t'
    have g3 := SliceDatum.isGlueing_lines hc'.hasRegularLines 1 (one_mul 1) (-(3 + r') / 2)
      (.inr β) t t'
    have a2 : σ.parity (labels (N := hc.counted d) (N' := hc'.counted d') (.inr β) t) =
        t.degree (hc'.counted d').parity := by
      obtain ⟨p, q, K, hK, i⟩ := (h0 (.inr β) t).exists_isInvertible
      have h1 := σ.hasParity _ 1 (corner_carried_symm_mem
        (a := (hj.jetEquiv hs ht).toContinuousLinearEquiv)
        (b := (hj.toIsIdentification.lpEquiv PairSpace hs ht).toContinuousLinearEquiv)
        (carriedOperator_mem_labels hj hs ht hl hr hK)) (isInvertible_carried i)
      have h2 := c'.datum.hasParity_lines hc'.hasRegularLines d' (p := (hc'.counted d').parity)
        (fun _ => rfl) (-1) (by norm_num) t (.inr β) hK i
      exact h1.symm.trans (h2.trans (add_zero _))
    have a3 : (-1 : ℤ) ^ ((t.degree (hc'.counted d').parity + t'.degree (hc'.counted d').parity) *
        σ.parity (labels (N := hc.counted d) (N' := hc'.counted d') (.inr β) t)).val =
        (-1) ^ ((SliceDatum.Label.degree (hc'.counted d').parity (.inr β) +
          t.degree (hc'.counted d').parity) * (t.degree (hc'.counted d').parity +
            t'.degree (hc'.counted d').parity)).val := by
      rw [a2, mul_comm]
      exact congrArg (fun a : ZMod 2 => (-1 : ℤ) ^ (a * _).val) (zero_add _).symm
    rw [a3] at g1
    have a4 (t : c'.datum.Label) := isMultiple_of_mul (hf' (.inr β) t) (he'.isMultiple t (.inr β))
      (he'.mul_self t) (he'.eq_one β)
    have a5 (t : c'.datum.Label) : f (.inr β) t * e' t * (f (.inr β) t * e' t) = 1 := by
      rw [mul_mul_mul_comm, hf, he'.mul_self, one_mul]
    exact (eq_mul_of_multiplies g3 ((congrArg (Orients · _) (a1 t)).mpr (h2 (.inr β) t))
      (orients_line (hc'.counted d') t t') g2 g1
      ((congrArg (IsMultiple _ · _ _) (a1 t')).mpr (a4 t'))
      ((congrArg (IsMultiple _ · _ _) (a1 t)).mpr (a4 t)) (.refl _ _) (a5 t) (one_mul 1)
      (neg_one_pow_mul_self _)).trans (mul_one _)
  refine ⟨f (.inr β) (.inr β), hf _ _, fun s t => ?_⟩
  have h5 : f s t = f (.inr β) (.inr β) * (e s * e' t) := by
    have h5 := h4 (.inr β) t
    have h6 : e (.inr β) = 1 := he.eq_one β
    have h7 : e' (.inr β) = 1 := he'.eq_one β
    rw [h3 (.inr β) s t, h6]
    rw [h7] at h5
    linear_combination e s * e' t * h5 - f (.inr β) t * e s * he'.mul_self t
  exact h5 ▸ hf' s t

end FurtherProofs.MonopoleKnot.SpincBundle.Continuation
