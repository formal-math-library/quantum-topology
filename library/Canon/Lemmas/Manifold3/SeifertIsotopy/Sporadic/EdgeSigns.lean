/-
Signs of a height between its crossings of a level on an edge.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.StripTransport
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.SideArc

/-!
# Signs between crossings

Where a height crosses a level transversally its sign alternates between the crossings. So a low
cap and a high cap next to the arcs of a spanning level sit at gaps of opposite parity.

## Main results

* `Manifold3.SeifertIsotopy.IsCrossings.deriv_ne_zero_of_isRegularLevel`
* `Manifold3.SeifertIsotopy.IsCrossings.even_sub_of_caps`
* `Manifold3.SeifertIsotopy.IsCrossings.lt_of_even`
-/

open Set Function Filter Topology

noncomputable section

namespace Manifold3.SeifertIsotopy

open Thin

namespace IsCrossings

variable {f : ℝ → ℝ} {t : ℝ} {θ : ℤ → ℝ}

/-- Between neighbouring crossings the height stays on one side. -/
theorem lt_iff_lt (hθ : IsCrossings f t θ) (hf : Continuous f) {i : ℤ} {x y : ℝ}
    (hx : x ∈ Ioo (θ i) (θ (i + 1))) (hy : y ∈ Ioo (θ i) (θ (i + 1))) : f x < t ↔ f y < t := by
  have key : ∀ {x y}, x ∈ Ioo (θ i) (θ (i + 1)) → y ∈ Ioo (θ i) (θ (i + 1)) → f x < t →
      f y < t := fun {x y} hx hy hlt => by
    by_contra hge
    obtain ⟨z, hz, hzt⟩ := intermediate_value_uIcc hf.continuousOn
      (mem_uIcc.2 (Or.inl ⟨hlt.le, not_lt.1 hge⟩) : t ∈ uIcc (f x) (f y))
    obtain ⟨l, rfl⟩ := (hθ.iff z).1 hzt
    have hI := ordConnected_Ioo.uIcc_subset hx hy hz
    have h1 := hθ.mono.lt_iff_lt.1 hI.1
    have h2 := hθ.mono.lt_iff_lt.1 hI.2
    omega
  exact ⟨key hx hy, key hy hx⟩

/-- **The sides alternate**, so gaps on opposite sides differ by an odd number. -/
theorem even_sub (hθ : IsCrossings f t θ) (hf : Continuous f) (hd : ∀ i, deriv f (θ i) ≠ 0)
    {k l : ℤ} {x y : ℝ} (hx : x ∈ Ioo (θ k) (θ (k + 1))) (hlt : f x < t)
    (hy : y ∈ Ioo (θ l) (θ (l + 1))) (hgt : t < f y) : Even (l - (k + 1)) := by
  let P : ℤ → Prop := fun i => ∀ z ∈ Ioo (θ i) (θ (i + 1)), f z < t
  have hstep : ∀ i, P (i + 1) ↔ ¬P i := fun i => by
    have h0 : f (θ (i + 1)) = t := (hθ.iff _).2 ⟨_, rfl⟩
    have hsl := (differentiableAt_of_deriv_ne_zero (hd (i + 1))).hasDerivAt.tendsto_slope
    have hl := hθ.mono (lt_add_one i)
    have hr := hθ.mono (lt_add_one (i + 1))
    rcases (hd (i + 1)).lt_or_gt with hneg | hpos
    · obtain ⟨a, ha, haI⟩ := (((hsl.mono_left (nhdsLT_le_nhdsNE _)).eventually
        (gt_mem_nhds hneg)).and (Ioo_mem_nhdsLT hl)).exists
      obtain ⟨b, hb, hbI⟩ := (((hsl.mono_left (nhdsGT_le_nhdsNE _)).eventually
        (gt_mem_nhds hneg)).and (Ioo_mem_nhdsGT hr)).exists
      rw [slope_def_field, h0, div_lt_iff_of_neg (sub_neg.2 haI.2), zero_mul, sub_pos] at ha
      rw [slope_def_field, h0, div_lt_iff₀ (sub_pos.2 hbI.1), zero_mul, sub_neg] at hb
      exact iff_of_true (fun z hz => (hθ.lt_iff_lt hf hbI hz).1 hb)
        fun h' => (h' a haI).not_gt ha
    · obtain ⟨a, ha, haI⟩ := (((hsl.mono_left (nhdsLT_le_nhdsNE _)).eventually
        (lt_mem_nhds hpos)).and (Ioo_mem_nhdsLT hl)).exists
      obtain ⟨b, hb, hbI⟩ := (((hsl.mono_left (nhdsGT_le_nhdsNE _)).eventually
        (lt_mem_nhds hpos)).and (Ioo_mem_nhdsGT hr)).exists
      rw [slope_def_field, h0, lt_div_iff_of_neg (sub_neg.2 haI.2), zero_mul, sub_neg] at ha
      rw [slope_def_field, h0, lt_div_iff₀ (sub_pos.2 hbI.1), zero_mul, sub_pos] at hb
      exact iff_of_false (fun h' => (h' b hbI).not_gt hb)
        (not_not.2 fun z hz => (hθ.lt_iff_lt hf haI hz).1 ha)
  have hpar : ∀ d : ℤ, (P (k + d) ↔ Even d) := fun d => by
    induction d using Int.induction_on with
    | zero => simpa [P] using fun z hz => (hθ.lt_iff_lt hf hx hz).1 hlt
    | succ d ih => rw [Int.even_add_one, ← add_assoc, hstep, ih]
    | pred d ih =>
      have h := hstep (k + (-(d : ℤ) - 1))
      rw [show k + (-(d : ℤ) - 1) + 1 = k + -(d : ℤ) by ring, ih] at h
      rw [Int.even_sub, show Even (1 : ℤ) ↔ False by simp, iff_false, h]
      tauto
  have hodd : ¬Even (l - k) := fun he => ((hpar (l - k)).2 he y (by simpa using hy)).not_gt hgt
  rw [show l - (k + 1) = l - k - 1 by ring]
  rw [← Int.even_add_one] at hodd
  simpa [Int.even_sub, Int.even_add] using hodd

/-- Gaps that differ by an even number are on one side. -/
theorem lt_of_even (hθ : IsCrossings f t θ) (hf : Continuous f) (hd : ∀ i, deriv f (θ i) ≠ 0)
    {k l : ℤ} (hkl : Even (l - k)) {x y : ℝ} (hx : x ∈ Ioo (θ k) (θ (k + 1))) (hlt : f x < t)
    (hy : y ∈ Ioo (θ l) (θ (l + 1))) : f y < t := by
  rcases lt_trichotomy (f y) t with h | h | h
  · exact h
  · obtain ⟨i, rfl⟩ := (hθ.iff y).1 h
    have h1 := hθ.mono.lt_iff_lt.1 hy.1
    have h2 := hθ.mono.lt_iff_lt.1 hy.2
    omega
  · have h1 := hkl.sub (hθ.even_sub hf hd hx hlt hy h)
    rw [show l - k - (l - (k + 1)) = 1 by ring] at h1
    simp at h1

/-- **Caps on opposite sides sit at gaps of opposite parity.** The segments to the crossings of
the low cap stay in `[t₁, t]` and those to the crossings of the high cap in `[t, t₂]`. -/
theorem even_sub_of_caps (hθ : IsCrossings f t θ) (hf : Continuous f)
    (hd : ∀ i, deriv f (θ i) ≠ 0) {k l : ℤ} {t₁ t₂ p₁ p₂ q₁ q₂ : ℝ}
    (hp : p₁ < p₂) (hlow : ∀ z ∈ Ioo p₁ p₂, f z < t₁) (ht₁ : t₁ ≤ t)
    (h₁ : ∀ z ∈ uIcc p₁ (θ k), f z ∈ Icc t₁ t) (h₂ : ∀ z ∈ uIcc p₂ (θ (k + 1)), f z ∈ Icc t₁ t)
    (hq : q₁ < q₂) (hhigh : ∀ z ∈ Ioo q₁ q₂, t₂ < f z) (ht₂ : t ≤ t₂)
    (h₃ : ∀ z ∈ uIcc q₁ (θ l), f z ∈ Icc t t₂) (h₄ : ∀ z ∈ uIcc q₂ (θ (l + 1)), f z ∈ Icc t t₂) :
    Even (l - (k + 1)) := by
  have key : ∀ {x p q a b : ℝ}, x ∈ Ioo p q → x ∉ uIcc p a → x ∉ uIcc q b → x ∈ Ioo a b := by
    intro x p q a b hx ha hb
    simp only [mem_uIcc, not_or, not_and, not_le] at ha hb
    exact ⟨ha.1 hx.1.le, lt_of_not_ge fun hbx => (hb.2 hbx).not_ge hx.2.le⟩
  have hm : ∀ {p q : ℝ}, p < q → (p + q) / 2 ∈ Ioo p q := fun h => ⟨by linarith, by linarith⟩
  have hl := hlow _ (hm hp)
  have hh := hhigh _ (hm hq)
  exact hθ.even_sub hf hd
    (key (hm hp) (fun h => hl.not_ge (h₁ _ h).1) fun h => hl.not_ge (h₂ _ h).1)
    (hl.trans_le ht₁) (key (hm hq) (fun h => hh.not_ge (h₃ _ h).2) fun h => hh.not_ge (h₄ _ h).2)
    (ht₂.trans_lt hh)

/-- The height crosses a regular level transversally on the left edge. -/
theorem deriv_ne_zero_of_isRegularLevel {g : ℝ × ℝ → ℝ} (hg : IsRegularLevel g t)
    (hθ : IsCrossings (fun x => g (-1, x)) t θ) (i : ℤ) :
    deriv (fun x => g (-1, x)) (θ i) ≠ 0 := by
  have h0 : g (-1, θ i) = t := (hθ.iff _).2 ⟨i, rfl⟩
  have h1 := hg.edge (-1, θ i) (by simp) h0
  convert h1 using 1
  exact (((hg.smooth.differentiable (by simp) (-1, θ i)).hasFDerivAt.comp_hasDerivAt (θ i)
    ((hasDerivAt_const (θ i) (-1 : ℝ)).prodMk (hasDerivAt_id (θ i)))).deriv)

end IsCrossings

end Manifold3.SeifertIsotopy

end
