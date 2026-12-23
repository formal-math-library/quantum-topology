/-
The signed length under a change of horocycles.
-/
import Canon.Lemmas.Teichmuller.Penner.SignedLengthUnique

/-!
# Changing the horocycles

At two points of decorated Teichmüller space over the same point of Teichmüller space an arc has
signed lengths which differ by the logarithms of the ratios of the horocycles at its two ends,
and the pair of ends belongs to the arc alone.

## Main results

* `Teichmuller.DecoratedSpace.HasSignedLength.exists_change`: the change of the signed length.
* `Teichmuller.DecoratedSpace.eq_or_swap_of_ends`: the ends of an arc.
-/

open UpperHalfPlane Topology Filter Set
open scoped MatrixGroups

noncomputable section

namespace Teichmuller.DecoratedSpace

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar}
  {A : Set S}

/-- **Longer horocycles, shorter arcs.**  The arc with ends `q₀`, `q₁` and signed length `δ` at
`x` has at a point `x'` with the same underlying point the signed length
`δ + log h₀ + log h₁ - log h₀' - log h₁'`. -/
theorem HasSignedLength.exists_change {x : DecoratedSpace ι} {δ : ℝ}
    (h : HasSignedLength x A δ) :
    ∃ (a : C(ℝ, S)) (q₀ q₁ : Puncture ι), IsEmbedding a ∧ range a = A ∧
      Tendsto (fun t => ι (a t)) atBot (𝓝 q₀.1) ∧ Tendsto (fun t => ι (a t)) atTop (𝓝 q₁.1) ∧
      ∀ x' : DecoratedSpace ι, x'.forget = x.forget →
        HasSignedLength x' A (δ + Real.log (x.horocycleLength q₀ : ℝ) +
          Real.log (x.horocycleLength q₁ : ℝ) - Real.log (x'.horocycleLength q₀ : ℝ) -
          Real.log (x'.horocycleLength q₁ : ℝ)) := by
  obtain ⟨p, hp, a, l, γ, g₀, g₁, q₀, q₁, hx, ha, hA, hl, hc₀, hc₁, hγ, hl₀, hl₁, hγ₀, hγ₁,
    he₀, he₁⟩ := h
  have hend : ∀ {g : SL(2, ℝ)} {q : Puncture ι} {L : Filter ℝ}, IsCuspCoordinate ι p q g →
      Tendsto (fun t => g⁻¹ • l t) L atImInfty → Tendsto (fun t => ι (a t)) L (𝓝 q.1) := by
    intro g q L hc ht
    simpa [Function.comp_def, hl] using hc.1.comp ht
  refine ⟨a, q₀, q₁, ha, hA, hend hc₀ hl₀, hend hc₁ hl₁, fun x' hx' => ?_⟩
  rw [mem_liftedHorocycle_iff] at he₀ he₁
  set h₀ := (x.horocycleLength q₀ : ℝ) with hh₀
  set h₁ := (x.horocycleLength q₁ : ℝ) with hh₁
  set k₀ := (x'.horocycleLength q₀ : ℝ) with hk₀
  set k₁ := (x'.horocycleLength q₁ : ℝ) with hk₁
  have p₀ : 0 < h₀ := (x.horocycleLength q₀).2
  have p₁ : 0 < h₁ := (x.horocycleLength q₁).2
  have r₀ : 0 < k₀ := (x'.horocycleLength q₀).2
  have r₁ : 0 < k₁ := (x'.horocycleLength q₁).2
  have hdown : ∀ t, (g₀⁻¹ • γ t).im = 1 / h₀ * Real.exp (-t) := fun t => by
    rw [(geodesic_re_im (γ := fun t => g₀⁻¹ • γ t) ((isometry_smul ℍ g₀⁻¹).comp hγ) hγ₀ t).2, he₀]
  have hup : ∀ t, (g₁⁻¹ • γ t).im = 1 / h₁ * Real.exp (t - δ) := fun t => by
    have hrev : Isometry fun s : ℝ => δ - s := Isometry.of_dist_eq fun s u => by
      rw [Real.dist_eq, Real.dist_eq, show δ - s - (δ - u) = -(s - u) by ring, abs_neg]
    have hto : Tendsto (fun s : ℝ => δ - s) atBot atTop :=
      tendsto_atTop_add_const_left _ δ tendsto_neg_atBot_atTop
    have := (geodesic_re_im (γ := fun s => g₁⁻¹ • γ (δ - s))
      ((isometry_smul ℍ g₁⁻¹).comp (hγ.comp hrev)) (hγ₁.comp hto) (δ - t)).2
    simp only [sub_zero, sub_sub_cancel] at this
    rw [this, he₁, neg_sub]
  set τ := Real.log k₀ - Real.log h₀ with hτ
  have hshift : Isometry fun t : ℝ => t + τ := Isometry.of_dist_eq fun s u => dist_add_right s u τ
  refine ⟨p, hp, a, l, fun t => γ (t + τ), g₀, g₁, q₀, q₁, hx.trans hx'.symm, ha, hA, hl, hc₀,
    hc₁, hγ.comp hshift, hl₀, hl₁, hγ₀.comp (tendsto_atBot_add_const_right _ τ tendsto_id),
    hγ₁.comp (tendsto_atTop_add_const_right _ τ tendsto_id), ?_, ?_⟩
  · rw [mem_liftedHorocycle_iff]
    simp only [zero_add]
    rw [hdown, hτ, neg_sub, Real.exp_sub, Real.exp_log r₀,
      Real.exp_log p₀, ← hk₀]
    field_simp
  · have e : δ + Real.log h₀ + Real.log h₁ - Real.log k₀ - Real.log k₁ + τ - δ =
        Real.log h₁ - Real.log k₁ := by
      rw [hτ]; ring
    rw [mem_liftedHorocycle_iff]
    simp only
    rw [hup, e, Real.exp_sub, Real.exp_log r₁, Real.exp_log p₁, ← hk₁]
    field_simp

/-- **The ends of an arc** do not depend on a parametrisation. -/
theorem eq_or_swap_of_ends [T2Space Sbar] {a a' : C(ℝ, S)} (ha : IsEmbedding a)
    (ha' : IsEmbedding a') (hA : range a' = range a) {v₀ v₁ w₀ w₁ : Sbar}
    (h₀ : Tendsto (fun t => ι (a t)) atBot (𝓝 v₀)) (h₁ : Tendsto (fun t => ι (a t)) atTop (𝓝 v₁))
    (k₀ : Tendsto (fun t => ι (a' t)) atBot (𝓝 w₀))
    (k₁ : Tendsto (fun t => ι (a' t)) atTop (𝓝 w₁)) :
    w₀ = v₀ ∧ w₁ = v₁ ∨ w₀ = v₁ ∧ w₁ = v₀ := by
  let e := ha'.toHomeomorph.trans ((Homeomorph.setCongr hA).trans ha.toHomeomorph.symm)
  have hae : ∀ t, a (e t) = a' t := fun t =>
    congrArg Subtype.val (ha.toHomeomorph.apply_symm_apply _)
  rcases e.continuous.strictMono_of_inj e.injective with hmono | hanti
  · have hbot : Tendsto e atBot atBot :=
      (hmono.orderIsoOfSurjective _ e.surjective).tendsto_atBot
    have htop : Tendsto e atTop atTop :=
      (hmono.orderIsoOfSurjective _ e.surjective).tendsto_atTop
    refine Or.inl ⟨tendsto_nhds_unique k₀ ?_, tendsto_nhds_unique k₁ ?_⟩
    · simpa [Function.comp_def, hae] using h₀.comp hbot
    · simpa [Function.comp_def, hae] using h₁.comp htop
  · have hneg : StrictMono fun t => e (-t) := fun s t hst => hanti (neg_lt_neg hst)
    have hsurj : Function.Surjective fun t => e (-t) := fun y => by
      obtain ⟨t, rfl⟩ := e.surjective y
      exact ⟨-t, by simp⟩
    have hbot : Tendsto e atBot atTop := by
      simpa [Function.comp_def] using
        (hneg.orderIsoOfSurjective _ hsurj).tendsto_atTop.comp tendsto_neg_atBot_atTop
    have htop : Tendsto e atTop atBot := by
      simpa [Function.comp_def] using
        (hneg.orderIsoOfSurjective _ hsurj).tendsto_atBot.comp tendsto_neg_atTop_atBot
    refine Or.inr ⟨tendsto_nhds_unique k₀ ?_, tendsto_nhds_unique k₁ ?_⟩
    · simpa [Function.comp_def, hae] using h₁.comp hbot
    · simpa [Function.comp_def, hae] using h₀.comp htop

end Teichmuller.DecoratedSpace

end
