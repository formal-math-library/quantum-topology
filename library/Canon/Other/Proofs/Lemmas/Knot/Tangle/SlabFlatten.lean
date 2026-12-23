import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabCapLayer
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabField
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabCompanion

/-!
# Fields made horizontal where a band consists of graphs

Where the framed points of a slab band with vertical parts in their fields lie on graphs over the
level, with fields whose horizontal parts along and off the tangents are in the half plane of the
ends, the vertical parts can be reduced by any weight of the level.

## Main definitions

* `Canon.flattenField`

## Main results

* `Canon.IsSlabBand.exists_flattened`
-/

noncomputable section

open scoped ContDiff
open Set Filter Topology Function

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- A framed point with the vertical part of its vector reduced by a weight of the level. -/
def flattenField (χ : ℝ → ℝ) (x : E × E) : E × E :=
  (x.1, !₂[x.2 0, x.2 1, (1 - χ (x.1 2)) * x.2 2])

/-- A framed point with a horizontal vector is kept. -/
lemma flattenField_eq_self {χ : ℝ → ℝ} {x : E × E} (h : x.2 2 = 0 ∨ χ (x.1 2) = 0) :
    flattenField χ x = x := by
  refine Prod.ext rfl ?_
  ext j
  fin_cases j <;> simp [flattenField]
  rcases h with h | h <;> simp [h]

variable {n m a l k : ℕ} {e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m} {γ W : Fin a ⊕ Fin l → ℝ → E}
  {Q V : Fin k → ℝ → E} {s : Set ℝ}

/-- On a graph the tangent of a band is a non-zero multiple of that of the graph. -/
lemma IsSlabBand.exists_derivWithin_eq_smul_graph (h : IsSlabBand e γ W)
    (hQ : ∀ j, ContDiff ℝ ∞ (Q j)) {c : Fin a ⊕ Fin l} {t : ℝ} (ht : t ∈ slabTimes c)
    {j : Fin k} (hj : γ c t = Q j (γ c t 2))
    (hinj : Injective fun j => Q j (γ c t 2) 0)
    (hmem : ∀ᶠ t' in 𝓝[slabTimes c] t, ∃ i, γ c t' = Q i (γ c t' 2)) :
    ∃ r ≠ (0 : ℝ), derivWithin (γ c) (slabTimes c) t = r • deriv (Q j) (γ c t 2) := by
  set u : ℝ → ℝ := fun t' => γ c t' 2
  have hγ : ContinuousWithinAt (γ c) (slabTimes c) t := (h.smooth c).continuousOn t ht
  have hu : ContinuousWithinAt u (slabTimes c) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.continuousAt.comp_continuousWithinAt hγ
  have hj' : ∀ᶠ t' in 𝓝[slabTimes c] t, γ c t' = Q j (u t') := by
    have hne : ∀ i, i ≠ j → ∀ᶠ t' in 𝓝[slabTimes c] t, γ c t' ≠ Q i (u t') := fun i hi => by
      have hcont : ContinuousWithinAt (fun t' => γ c t' 0 - Q i (u t') 0) (slabTimes c) t :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.continuousAt.comp_continuousWithinAt
          hγ).sub (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp
            (hQ i).continuous).continuousAt.comp_continuousWithinAt hu)
      have h0 : γ c t 0 - Q i (u t) 0 ≠ 0 := by
        rw [hj]
        simp only [u]
        exact sub_ne_zero.2 fun he => hi (hinj he).symm
      filter_upwards [hcont.eventually_ne h0] with t' ht' he
      exact ht' (by rw [he]; simp)
    filter_upwards [hmem, eventually_all.2 fun i : Fin k => show
      ∀ᶠ t' in 𝓝[slabTimes c] t, i ≠ j → γ c t' ≠ Q i (u t') by
        by_cases hi : i = j
        · exact .of_forall fun _ h => absurd hi h
        · exact (hne i hi).mono fun _ h _ => h] with t' ⟨i, hi⟩ hall
    by_contra hne'
    exact hall i (fun hij => hne' (hij ▸ hi)) hi
  have hud : HasDerivWithinAt u (derivWithin (γ c) (slabTimes c) t 2) (slabTimes c) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivWithinAt t
      ((h.smooth c).differentiableOn (by simp) t ht).hasDerivWithinAt
  have hd : HasDerivWithinAt (γ c)
      (derivWithin (γ c) (slabTimes c) t 2 • deriv (Q j) (γ c t 2)) (slabTimes c) t :=
    (((hQ j).differentiable (by simp) _).hasDerivAt.scomp_hasDerivWithinAt t
      hud).congr_of_eventuallyEq
      hj' hj
  refine ⟨_, fun h0 => ?_, hd.derivWithin (uniqueDiffOn_slabTimes c t ht)⟩
  refine h.deriv_ne_zero c ht ?_
  rw [hd.derivWithin (uniqueDiffOn_slabTimes c t ht), h0, zero_smul]

/-- **Fields made horizontal.** Where the framed points with vertical parts lie on graphs whose
fields, with or without these parts, are in the half plane of the ends along the tangents, any
weight of the level supported there reduces the vertical parts by a homotopy. -/
theorem IsSlabBand.exists_flattened (h : IsSlabBand e γ W) (hQ : ∀ j, ContDiff ℝ ∞ (Q j))
    (hQ2 : ∀ j z, Q j z 2 = z) (hinj : ∀ z ∈ s, Injective fun j => Q j z 0)
    (hhalf : ∀ z ∈ s, ∀ j,
      V j z 1 - V j z 2 * deriv (Q j) z 1 < V j z 0 - V j z 2 * deriv (Q j) z 0)
    (hflat : ∀ z ∈ s, ∀ j, V j z 1 < V j z 0)
    (hpts : ∀ x ∈ slabFramedPoints γ W, x.1 2 ∈ s →
      x.2 2 = 0 ∨ ∃ j, x = (Q j (x.1 2), V j (x.1 2)))
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχI : ∀ z, χ z ∈ Icc (0 : ℝ) 1)
    (hχs : ∀ z, χ z ≠ 0 → z ∈ s) :
    ∃ W', IsSlabBand e γ W' ∧ SlabHomotopic e (γ, W) (γ, W') ∧
      slabFramedPoints γ W' = flattenField χ '' slabFramedPoints γ W := by
  set W' : Fin a ⊕ Fin l → ℝ → E := fun c t => (flattenField χ (γ c t, W c t)).2
  have hdQ : ∀ j z, deriv (Q j) z 2 = 1 := fun j z => by
    have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt z
      ((hQ j).differentiable (by simp) z).hasDerivAt).deriv
    have h2 : (fun z => Q j z 2) = fun z => z := funext (hQ2 j)
    simp only [Function.comp_def, PiLp.proj_apply] at h1
    rw [h2, deriv_id''] at h1
    exact h1.symm
  -- the vertical part reduced by any share stays off the tangent
  have hli : ∀ c, ∀ t ∈ slabTimes c, ∀ r ∈ Icc (0 : ℝ) 1,
      LinearIndependent ℝ ![derivWithin (γ c) (slabTimes c) t, (1 - r) • W c t + r • W' c t] := by
    intro c t ht r hr
    have hkeep : W c t 2 = 0 ∨ χ (γ c t 2) = 0 →
        (1 - r) • W c t + r • W' c t = W c t := fun hk => by
      have : W' c t = W c t := congrArg Prod.snd (flattenField_eq_self (x := (γ c t, W c t)) hk)
      rw [this]
      module
    by_cases hk : W c t 2 = 0 ∨ χ (γ c t 2) = 0
    · rw [hkeep hk]
      exact h.independent c t ht
    push Not at hk
    obtain ⟨hW, hχ0⟩ := hk
    obtain ⟨j, hj⟩ := (hpts (γ c t, W c t) (mem_slabFramedPoints.2 ⟨c, t, ht, rfl⟩)
      (hχs _ hχ0)).resolve_left hW
    obtain ⟨hjQ, hjV⟩ := Prod.ext_iff.1 hj
    have hmem : ∀ᶠ t' in 𝓝[slabTimes c] t, ∃ i, γ c t' = Q i (γ c t' 2) := by
      have h1 : ContinuousWithinAt (fun t' => W c t' 2) (slabTimes c) t :=
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.continuousAt.comp_continuousWithinAt
          ((h.smooth_field c).continuousOn t ht)
      have h2 : ContinuousWithinAt (fun t' => χ (γ c t' 2)) (slabTimes c) t :=
        hχ.continuous.continuousAt.comp_continuousWithinAt
          ((EuclideanSpace.proj (𝕜 := ℝ)
            (2 : Fin 3)).continuous.continuousAt.comp_continuousWithinAt
            ((h.smooth c).continuousOn t ht))
      filter_upwards [h1.eventually_ne hW, h2.eventually_ne hχ0, self_mem_nhdsWithin]
        with t' hW' hχ' ht'
      obtain ⟨i, hi⟩ := (hpts (γ c t', W c t') (mem_slabFramedPoints.2 ⟨c, t', ht', rfl⟩)
        (hχs _ hχ')).resolve_left hW'
      exact ⟨i, congrArg Prod.fst hi⟩
    obtain ⟨u, hu, hd⟩ := h.exists_derivWithin_eq_smul_graph hQ ht hjQ
      (hinj _ (hχs _ hχ0)) hmem
    set z := γ c t 2
    have hw := linearIndependent_graph (v := deriv (Q j) z)
      (w := (1 - r) • W c t + r • W' c t) (hdQ j z) (by
        have h1 := hhalf z (hχs _ hχ0) j
        have h2 := hflat z (hχs _ hχ0) j
        have hWV : W c t = V j z := hjV
        have e0 : ((1 - r) • V j z + r • W' c t) 0 = V j z 0 := by
          simp [W', flattenField, hWV]; ring
        have e1 : ((1 - r) • V j z + r • W' c t) 1 = V j z 1 := by
          simp [W', flattenField, hWV]; ring
        have e2 : ((1 - r) • V j z + r • W' c t) 2 = (1 - r * χ z) * V j z 2 := by
          simp [W', flattenField, hWV, z]; ring
        rw [hWV, e0, e1, e2]
        have hs0 : 0 ≤ r * χ z := mul_nonneg hr.1 (hχI z).1
        have hs1 : r * χ z ≤ 1 := mul_le_one₀ hr.2 (hχI z).1 (hχI z).2
        rcases hs1.lt_or_eq with hlt | heq
        · nlinarith [mul_lt_mul_of_pos_left h1 (sub_pos.2 hlt), mul_le_mul_of_nonneg_left h2.le hs0]
        · rw [heq]; simpa using h2)
    refine LinearIndependent.pair_iff.2 fun x y he => ?_
    have := LinearIndependent.pair_iff.1 hw (x * u) y (by rw [← he, hd, smul_smul])
    exact ⟨(mul_eq_zero.1 this.1).resolve_right hu, this.2⟩
  have hband : IsSlabBand e γ W' :=
    { h with
      smooth_field := fun c => by
        have hz : ContDiffOn ℝ ∞ (fun t => γ c t 2) (slabTimes c) :=
          (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp_contDiffOn (h.smooth c)
        refine (contDiffOn_piLp 2).2 fun i => ?_
        have hW : ∀ i : Fin 3, ContDiffOn ℝ ∞ (fun t => W c t i) (slabTimes c) := fun i =>
          (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn (h.smooth_field c)
        fin_cases i
        exacts [by simpa [W', flattenField] using hW 0, by simpa [W', flattenField] using hW 1,
          by simpa [W', flattenField] using
            (contDiffOn_const.sub (hχ.comp_contDiffOn hz)).mul (hW 2)]
      periodic_field := fun i t => by simp only [W', h.periodic i t, h.periodic_field i t]
      independent := fun c t ht => by simpa using hli c t ht 1 ⟨zero_le_one, le_rfl⟩
      end_field := fun i b => by
        obtain ⟨h2, h1⟩ := h.end_field i b
        simpa [W', flattenField, h2] using h1 }
  refine ⟨W', hband, SlabHomotopic.of_fields h hband fun c t ht r hr =>
    hli c t ht r ⟨hr.1.le, hr.2.le⟩, ?_⟩
  simp only [slabFramedPoints, image_iUnion, image_image]
  rfl

end Canon

end
