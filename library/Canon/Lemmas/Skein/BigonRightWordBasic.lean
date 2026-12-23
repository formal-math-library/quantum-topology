/-
The word of states on the right edge of a stated tangle of the bigon: existence, uniqueness,
invariance under isotopy, and the parallel arcs.
-/
import Canon.Lemmas.Skein.BigonRightEnds
import Canon.Lemmas.Skein.TangleEndOrder

/-!
# The word on the right edge of a stated tangle of the bigon

Every stated tangle `T` of the bigon has a word of states on its right edge, and every word of
the same length can be put in its place (`Skein.Bigon.IsRightRelabel`).  The word and the
relabelled tangle do not depend on the parametrisation of `T`.  During an isotopy an end stays on
its edge and two ends on the right edge keep the order of their heights, so the list of the ends
on the right edge does not change: isotopic tangles have the same word, and their relabellings
by one word are isotopic.  For parallel arcs the word on the right edge is the sequence of the
states on the right, and relabelling replaces this sequence.

## Main statements

* `Skein.Bigon.exists_isRightRelabel`: the word exists and can be replaced.
* `Skein.Bigon.IsRightRelabel.unique`: uniqueness.
* `Skein.Bigon.rightEnds_eq_of_deformation`: the ends on the right edge along an isotopy.
* `Skein.Bigon.IsRightRelabel.isotopicB`: invariance under isotopy.
* `Skein.Bigon.isRightRelabel_arcs`: the parallel arcs.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

namespace Bigon

/-- Every stated tangle of the strip has a word on the right edge, and every word
of the same length can be put in its place. -/
theorem exists_isRightRelabel
    (T : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)) :
    ∃ μ : List ℤˣ, ∀ s : List ℤˣ, s.length = μ.length → ∃ T', IsRightRelabel T T' μ s := by
  obtain ⟨n, m, c, a, σ, hpar, hB, he⟩ := T.2
  refine ⟨rightWord a σ, fun s hs => ⟨⟨(bandSystemSet c a, bandEnds a (relabelRight a σ s)),
    ⟨n, m, c, a, _, hpar, rfl, rfl⟩⟩, n, m, c, a, σ, hpar, Prod.ext hB he, rfl, hs, rfl⟩⟩

/-- The word on the right edge and the relabelled tangle do not depend on the
parametrisation. -/
theorem IsRightRelabel.unique
    {T T₁ T₂ : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)}
    {μ₁ μ₂ s₁ s₂ : List ℤˣ} (h₁ : IsRightRelabel T T₁ μ₁ s₁) (h₂ : IsRightRelabel T T₂ μ₂ s₂) :
    μ₁ = μ₂ ∧ (s₁ = s₂ → T₁ = T₂) := by
  obtain ⟨n, m, c, a, σ, hpar, hT, rfl, -, hT₁⟩ := h₁
  obtain ⟨hμ, -, hT₂⟩ := (isRightRelabel_iff hpar hT).1 h₂
  refine ⟨hμ.symm, fun hs => Subtype.ext ?_⟩
  rw [hT₁, hT₂, hs]

/-! ### The ends on the right edge along an isotopy -/

section deformation

variable {n m : ℕ} {c : ℝ → Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a : ℝ → Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}

/-- The middle point of an end moves continuously along a deformation. -/
theorem continuousOn_endMid_of_deformation
    (hsm : IsSmoothBandDeformation (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) c a)
    (e : Fin m × Bool) :
    ContinuousOn (fun u : ℝ => a u e.1 (endParam e.2, 0)) (Icc 0 1) :=
  (hsm.2 e.1).continuousOn.comp (f := fun u : ℝ => (u, (endParam e.2, (0 : ℝ))))
    (by fun_prop) fun u _ => ⟨mem_univ _, endParam_mem_bandRect e.2 ⟨by norm_num, by norm_num⟩⟩

/-- **An end stays on its edge.**  Along a deformation through stated tangles of the strip, an
end that is on the right edge at one time is on the right edge at all times. -/
theorem isRightEnd_of_deformation
    (hsm : IsSmoothBandDeformation (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) c a)
    (hpar : ∀ u ∈ Icc (0 : ℝ) 1, IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) (c u) (a u))
    (e : Fin m × Bool) {u₀ u₁ : ℝ} (hu₀ : u₀ ∈ Icc (0 : ℝ) 1) (hu₁ : u₁ ∈ Icc (0 : ℝ) 1)
    (he : IsRightEnd (a u₀) e) : IsRightEnd (a u₁) e := by
  have hx : ∀ u ∈ Icc (0 : ℝ) 1, ((a u e.1 (endParam e.2, 0)).1.1 : ℝ) = 0 ∨
      ((a u e.1 (endParam e.2, 0)).1.1 : ℝ) = 1 := fun u hu =>
    (mem_boundary_strip_iff _).1
      ((hpar u hu).2.1 e.1 _ (endParam_mem e.2) 0 ⟨by norm_num, by norm_num⟩).1
  have hproj : Continuous fun p : (Icc (0 : ℝ) 1 × ℝ) × ℝ => ((p.1.1 : ℝ) - 1 / 2) := by
    fun_prop
  have hc : ContinuousOn (fun u : ℝ => ((a u e.1 (endParam e.2, 0)).1.1 : ℝ) - 1 / 2)
      (Icc 0 1) := hproj.comp_continuousOn (continuousOn_endMid_of_deformation hsm e)
  have hne : ∀ u ∈ Icc (0 : ℝ) 1, ((a u e.1 (endParam e.2, 0)).1.1 : ℝ) - 1 / 2 ≠ 0 := by
    intro u hu
    rcases hx u hu with h | h <;> rw [h] <;> norm_num
  have hpos := pos_of_continuousOn_of_ne_zero hc hne hu₀ hu₁
    (by rw [show ((a u₀ e.1 (endParam e.2, 0)).1.1 : ℝ) = 1 from he]; norm_num)
  rcases hx u₁ hu₁ with h | h
  · rw [h] at hpos
    norm_num at hpos
  · exact h

/-- **Two ends on the right edge keep the order of their heights** along a deformation through
stated tangles of the strip. -/
theorem endHeight_lt_of_deformation
    (hsm : IsSmoothBandDeformation (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) c a)
    (hpar : ∀ u ∈ Icc (0 : ℝ) 1, IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) (c u) (a u))
    {e e' : Fin m × Bool} {u₀ u₁ : ℝ} (hu₀ : u₀ ∈ Icc (0 : ℝ) 1) (hu₁ : u₁ ∈ Icc (0 : ℝ) 1)
    (he : IsRightEnd (a u₀) e) (he' : IsRightEnd (a u₀) e')
    (hlt : endHeight (a u₀) e < endHeight (a u₀) e') :
    endHeight (a u₁) e < endHeight (a u₁) e' := by
  have hne : e ≠ e' := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
  have hc : ContinuousOn (fun u : ℝ => endHeight (a u) e' - endHeight (a u) e) (Icc 0 1) :=
    (continuous_snd.comp_continuousOn (continuousOn_endMid_of_deformation hsm e')).sub
      (continuous_snd.comp_continuousOn (continuousOn_endMid_of_deformation hsm e))
  have hnz : ∀ u ∈ Icc (0 : ℝ) 1, endHeight (a u) e' - endHeight (a u) e ≠ 0 := by
    intro u hu h0
    exact (hpar u hu).snd_ne_snd_of_connectedComponentIn_eq hne
      ((isRightEnd_of_deformation hsm hpar e hu₀ hu he).connectedComponentIn_eq
        (isRightEnd_of_deformation hsm hpar e' hu₀ hu he'))
      (endMid_mem (a u) e) (endMid_mem (a u) e') (sub_eq_zero.1 h0).symm
  exact sub_pos.1 (pos_of_continuousOn_of_ne_zero hc hnz hu₀ hu₁ (sub_pos.2 hlt))

/-- **The list of the ends on the right edge does not change along a deformation** through
stated tangles of the strip. -/
theorem rightEnds_eq_of_deformation
    (hsm : IsSmoothBandDeformation (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) c a)
    (hpar : ∀ u ∈ Icc (0 : ℝ) 1, IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) (c u) (a u)) :
    rightEnds (a 0) = rightEnds (a 1) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine eq_rightEnds (hpar 1 h1) (fun e => ?_) ?_
  · rw [mem_rightEnds]
    exact ⟨isRightEnd_of_deformation hsm hpar e h0 h1,
      isRightEnd_of_deformation hsm hpar e h1 h0⟩
  · exact (pairwise_rightEnds (hpar 0 h0)).imp_of_mem fun he he' hlt =>
      endHeight_lt_of_deformation hsm hpar h0 h1 (mem_rightEnds.1 he) (mem_rightEnds.1 he') hlt

end deformation

/-- An isotopy keeps the word on the right edge and carries relabelled tangles to
relabelled tangles (an end stays on its edge, and two ends of one edge keep the order of their
heights). -/
theorem IsRightRelabel.isotopicB
    {T T' T₁ T₁' : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)}
    {μ μ' s s' : List ℤˣ} (hT : T.IsotopicB T') (h : IsRightRelabel T T₁ μ s)
    (h' : IsRightRelabel T' T₁' μ' s') : μ = μ' ∧ (s = s' → T₁.IsotopicB T₁') := by
  obtain ⟨n, m, c, a, σ, hsm, hpar, hT0, hT1⟩ := hT
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨hμ, -, hT₁⟩ := (isRightRelabel_iff (hpar 0 h0) hT0).1 h
  obtain ⟨hμ', -, hT₁'⟩ := (isRightRelabel_iff (hpar 1 h1) hT1).1 h'
  have hre := rightEnds_eq_of_deformation hsm hpar
  have hrel : ∀ w : List ℤˣ, relabelRight (a 1) σ w = relabelRight (a 0) σ w := by
    intro w
    funext j b
    by_cases he : IsRightEnd (a 0) (j, b)
    · exact (relabelRight_of_isRightEnd σ w
        (isRightEnd_of_deformation hsm hpar (j, b) h0 h1 he)).trans
          (by rw [← hre]; exact (relabelRight_of_isRightEnd σ w he).symm)
    · exact (relabelRight_of_not_isRightEnd σ w
        (fun h => he (isRightEnd_of_deformation hsm hpar (j, b) h1 h0 h))).trans
          (relabelRight_of_not_isRightEnd σ w he).symm
  refine ⟨by rw [hμ, hμ', rightWord, rightWord, hre], fun hs => ?_⟩
  subst hs
  exact ⟨n, m, c, a, relabelRight (a 0) σ s, hsm, hpar, hT₁, by rw [hT₁', hrel]⟩

/-! ### Parallel arcs -/

section arcs

variable {n : ℕ}

/-- An end of the parallel bands is on the right edge exactly when it is the end `t = 1`. -/
theorem isRightEnd_band_iff (hl hr : Fin n → ℝ) (e : Fin n × Bool) :
    IsRightEnd (band hl hr) e ↔ e.2 = true := by
  obtain ⟨j, b⟩ := e
  unfold IsRightEnd
  cases b
  · have h : ((band hl hr j (endParam false, 0)).1.1 : ℝ) = 0 :=
      path_fst_coe _ (left_mem_Icc.2 zero_le_one)
    rw [h]
    simp
  · have h : ((band hl hr j (endParam true, 0)).1.1 : ℝ) = 1 :=
      path_fst_coe _ (right_mem_Icc.2 zero_le_one)
    rw [h]
    simp

/-- The height of the end `t = 1` of the `j`-th parallel band is `hr j`. -/
theorem endHeight_band_true (hl hr : Fin n → ℝ) (j : Fin n) :
    endHeight (band hl hr) (j, true) = hr j := by
  show hl j + (hr j - hl j) * 1 + 1 / 4 * 0 = hr j
  ring

/-- The ends on the right edge of parallel bands whose heights on the right increase with the
band: the ends `t = 1` of the bands, in the order of the bands. -/
theorem rightEnds_band {hl hr : Fin n → ℝ} {c : Fin 0 → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hpar : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c (band hl hr))
    (hr' : StrictMono hr) :
    rightEnds (band hl hr) = (List.finRange n).map fun j => (j, true) := by
  refine (eq_rightEnds hpar (fun e => ?_) ?_).symm
  · rw [isRightEnd_band_iff, List.mem_map]
    constructor
    · rintro ⟨j, -, rfl⟩
      rfl
    · intro h
      exact ⟨e.1, List.mem_finRange _, Prod.ext rfl h.symm⟩
  · rw [List.pairwise_map]
    refine (List.pairwise_lt_finRange n).imp fun {j j'} h => ?_
    rw [endHeight_band_true, endHeight_band_true]
    exact hr' h

/-- The states of parallel bands relabelled by a sequence of signs: the end `t = 1` of the
`j`-th band gets the `j`-th sign, the other ends keep their states. -/
theorem relabelRight_band {hl hr : Fin n → ℝ} {c : Fin 0 → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hpar : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c (band hl hr))
    (hr' : StrictMono hr) (σ : Fin n → Bool → ℤˣ) (s : Fin n → ℤˣ) :
    relabelRight (band hl hr) σ (List.ofFn s) = fun j e => bif e then s j else σ j false := by
  funext j b
  cases b
  · exact relabelRight_of_not_isRightEnd σ _ (e := (j, false))
      (fun h => by simpa using (isRightEnd_band_iff hl hr (j, false)).1 h)
  · refine (relabelRight_of_isRightEnd σ _ (e := (j, true))
      ((isRightEnd_band_iff hl hr (j, true)).2 rfl)).trans ?_
    have hinj : Function.Injective fun j : Fin n => ((j, true) : Fin n × Bool) :=
      fun j j' h => congrArg Prod.fst h
    rw [rightEnds_band hpar hr']
    change (List.ofFn s).getD (List.idxOf ((fun j : Fin n => ((j, true) : Fin n × Bool)) j)
      (List.map (fun j => (j, true)) (List.finRange n))) 1 = s j
    rw [idxOf_map_of_injective hinj j (List.finRange n), List.idxOf_finRange,
      List.getD_eq_getElem _ _ (by simp)]
    simp

/-- Parallel arcs: the word on the right edge is `μ`, and replacing it by `s`
gives the parallel arcs with the states `s` on the right. -/
theorem isRightRelabel_arcs {n : ℕ} (η μ s : Fin n → ℤˣ) :
    IsRightRelabel (arcs.tangle 1 η μ) (arcs.tangle 1 η s) (List.ofFn μ) (List.ofFn s) := by
  have hpar := isTangleParam_band (hl := fun j : Fin n => (((1 : ℤˣ) : ℤ) : ℝ) * ((j : ℕ) : ℝ))
    (hr := fun j : Fin n => ((j : ℕ) : ℝ)) (fun _ _ h => one_le_abs_units_mul_sub 1 h)
    (fun _ _ h => one_le_abs_sub h) (fun i : Fin 0 => i.elim0)
  have hmono : StrictMono fun j : Fin n => ((j : ℕ) : ℝ) := fun j j' h =>
    Nat.cast_lt.2 (Fin.lt_def.1 h)
  refine (isRightRelabel_iff hpar (σ := fun j e => bif e then μ j else η j) rfl).2 ⟨?_, ?_, ?_⟩
  · rw [rightWord, rightEnds_band hpar hmono, List.map_map, List.ofFn_eq_map]
    rfl
  · rw [List.length_ofFn, List.length_ofFn]
  · rw [relabelRight_band hpar hmono]
    rfl

end arcs

end Bigon

end Skein
