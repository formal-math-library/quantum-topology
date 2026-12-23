/-
The sides of an embedded circle of a triple are free of the circles.
-/
import Canon.Lemmas.NegativeDefiniteFilling.Lattice.TripleShift
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Free sides of embedded circles

A continuous injective closed curve is met by its normal segment at a point with non-zero velocity
only there.  So at such a point off all the other circles both sides are off the triple, and
intersection numbers of triply periodic domains see only the values off the circles.

## Main results

* `FloerAnalysis.eventually_sides_not_mem_range`: the normal segment leaves the curve.
* `FloerAnalysis.hasFreeSides_of_exists_point`: free sides of the circles of a triple.
-/

open scoped Manifold Topology
open Set Filter HeegaardFloer

noncomputable section

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] {γ : Circle → S}
  {s : Circle}

omit [ChartedSpace ℂ S] in
/-- A point of the curve near `γ s` is near `s`. -/
theorem exists_param_near (hc : Continuous γ) (hinj : Function.Injective γ) (W : Set Circle)
    (hW : W ∈ 𝓝 s) : ∀ᶠ p in 𝓝 (γ s), p ∈ range γ → p ∈ γ '' W := by
  obtain ⟨O, hOW, hO, hs⟩ := mem_nhds_iff.1 hW
  have hK : IsClosed (γ '' Oᶜ) := (hO.isClosed_compl.isCompact.image hc).isClosed
  have hn : γ s ∉ γ '' Oᶜ := fun ⟨t, ht, e⟩ => ht (hinj e ▸ hs)
  filter_upwards [hK.isOpen_compl.mem_nhds hn] with p hp
  rintro ⟨t, rfl⟩
  exact ⟨t, hOW (by_contra fun h => hp ⟨t, h, rfl⟩), rfl⟩

/-- **At a point of non-zero velocity the normal segment of an injective curve meets it only at
the point.** -/
theorem eventually_sides_not_mem_range (hc : Continuous γ) (hinj : Function.Injective γ)
    (hv : velocity γ s ≠ 0) (ε : ℝ) (hε : ε ≠ 0) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      (chartAt ℂ (γ s)).symm (chartAt ℂ (γ s) (γ s) + (ε * r : ℝ) * (Complex.I * velocity γ s)) ∉
        range γ := by
  set e := chartAt ℂ (γ s)
  set v := velocity γ s
  set w : ℝ → ℂ := fun θ => e (γ (s * Circle.exp θ))
  have hd : HasDerivAt w v 0 := (differentiableAt_of_deriv_ne_zero hv).hasDerivAt
  have hw0 : w 0 = e (γ s) := by simp [w]
  -- the curve near `s` is within half a radian of its tangent line
  have hlin : ∀ᶠ θ in 𝓝 (0 : ℝ), ‖w θ - w 0 - θ • v‖ ≤ ‖v‖ / 2 * ‖θ‖ := by
    have := (hasDerivAt_iff_isLittleO.1 hd).def (half_pos (norm_pos_iff.2 hv))
    simpa using this
  have hW : (fun θ => s * Circle.exp θ) '' {θ | ‖w θ - w 0 - θ • v‖ ≤ ‖v‖ / 2 * ‖θ‖} ∈ 𝓝 s := by
    have h1 := Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap
    have h2 : IsOpenMap fun θ => s * Circle.exp θ := (Homeomorph.mulLeft s).isOpenMap.comp h1
    have := h2.image_mem_nhds hlin
    rwa [Circle.exp_zero, mul_one] at this
  have ht : Tendsto (fun r : ℝ => e.symm (e (γ s) + (ε * r : ℝ) * (Complex.I * v))) (𝓝[>] 0)
      (𝓝 (γ s)) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    have h3 : ContinuousAt (fun r : ℝ => e (γ s) + (ε * r : ℝ) * (Complex.I * v)) 0 :=
      (by fun_prop : Continuous fun r : ℝ =>
        e (γ s) + (ε * r : ℝ) * (Complex.I * v)).continuousAt
    have h4 : ContinuousAt e.symm (e (γ s) + ((ε * (0 : ℝ) : ℝ) : ℂ) * (Complex.I * v)) := by
      simpa using e.continuousAt_symm (e.map_source (mem_chart_source ℂ (γ s)))
    have h5 := ContinuousAt.comp (g := e.symm)
      (f := fun r : ℝ => e (γ s) + ((ε * r : ℝ) : ℂ) * (Complex.I * v)) h4 h3
    simpa [e, ContinuousAt, Function.comp_def] using h5
  have htgt : ∀ᶠ r : ℝ in 𝓝[>] 0, e (γ s) + (ε * r : ℝ) * (Complex.I * v) ∈ e.target := by
    refine Eventually.filter_mono nhdsWithin_le_nhds ((Continuous.tendsto' (by fun_prop) _ _
      (by simp)).eventually (e.open_target.mem_nhds (e.map_source (mem_chart_source ℂ (γ s)))))
  filter_upwards [ht.eventually (exists_param_near hc hinj _ hW), htgt,
    self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with r hr hrt hr0 hmem
  obtain ⟨_, ⟨θ, hθ, rfl⟩, hp⟩ := hr hmem
  have hwθ : w θ = w 0 + (ε * r : ℝ) * (Complex.I * v) := by
    rw [hw0]
    show e (γ (s * Circle.exp θ)) = _
    rw [hp, e.right_inv hrt]
  have hbound : ‖w θ - w 0 - θ • v‖ ≤ ‖v‖ / 2 * ‖θ‖ := hθ
  rw [hwθ, show w 0 + ((ε * r : ℝ) : ℂ) * (Complex.I * v) - w 0 - θ • v =
    (((ε * r : ℝ) : ℂ) * Complex.I - θ) * v by rw [Complex.real_smul]; ring, norm_mul] at hbound
  have h1 : ‖((ε * r : ℝ) : ℂ) * Complex.I - θ‖ ≤ |θ| / 2 := by
    have hv' := norm_pos_iff.2 hv
    rw [Real.norm_eq_abs] at hbound
    nlinarith
  have h2 := (Complex.abs_re_le_norm (((ε * r : ℝ) : ℂ) * Complex.I - θ)).trans h1
  have h3 := (Complex.abs_im_le_norm (((ε * r : ℝ) : ℂ) * Complex.I - θ)).trans h1
  simp at h2 h3
  have hθ0 : θ = 0 := abs_eq_zero.1 (le_antisymm (by linarith [abs_nonneg θ]) (abs_nonneg θ))
  have hr1 : (0 : ℝ) < r := hr0
  simp [hθ0] at h3
  have := mul_pos (abs_pos.2 hε) (abs_pos.2 hr1.ne')
  linarith

variable {d : ℕ} {a b c : Fin d → Circle → S}

/-- A point of a circle off all the others, with non-zero velocity, is a free point. -/
theorem hasFreePoint_of_point {U others : Set S} (hU : (others ∪ range γ)ᶜ ⊆ U)
    (ho : IsClosed others) (hc : Continuous γ) (hinj : Function.Injective γ)
    (hs : γ s ∉ others) (hv : velocity γ s ≠ 0) : HasFreePoint U others γ := by
  refine ⟨s, hs, Eventually.frequently ?_⟩
  have ht : ∀ ε : ℝ, ∀ᶠ r : ℝ in 𝓝[>] 0, (chartAt ℂ (γ s)).symm
      (chartAt ℂ (γ s) (γ s) + (ε * r : ℝ) * (Complex.I * velocity γ s)) ∉ others := fun ε => by
    refine Eventually.filter_mono nhdsWithin_le_nhds ?_
    refine ((ContinuousAt.comp (g := (chartAt ℂ (γ s)).symm) (f := fun r : ℝ =>
      chartAt ℂ (γ s) (γ s) + ((ε * r : ℝ) : ℂ) * (Complex.I * velocity γ s)) (x := 0) ?_
        (by fun_prop)).eventually_mem (ho.isOpen_compl.mem_nhds ?_))
    · simpa using (chartAt ℂ (γ s)).continuousAt_symm
        ((chartAt ℂ (γ s)).map_source (mem_chart_source ℂ (γ s)))
    · simpa using hs
  filter_upwards [ht 1, ht (-1), eventually_sides_not_mem_range hc hinj hv 1 one_ne_zero,
    eventually_sides_not_mem_range hc hinj hv (-1) (by norm_num)] with r h1 h2 h3 h4
  simp only [one_mul, neg_mul, Complex.ofReal_neg, ← sub_eq_add_neg] at h1 h2 h3 h4
  exact ⟨hU fun h => h.elim h1 h3, hU fun h => h.elim h2 h4⟩

/-- **The circles of a triple have free sides** when they are injective and continuous and each
of the second and third family has a point off the other circles where its velocity is not
zero. -/
theorem hasFreeSides_of_exists_point (ha : ∀ i, Continuous (a i)) (hb : ∀ i, Continuous (b i))
    (hc : ∀ i, Continuous (c i)) (hbi : ∀ i, Function.Injective (b i))
    (hci : ∀ i, Function.Injective (c i))
    (hbp : ∀ i, ∃ s, b i s ∉ otherCircles b (Manifold3.circleSet a ∪ Manifold3.circleSet c) i ∧
      velocity (b i) s ≠ 0)
    (hcp : ∀ i, ∃ s, c i s ∉ otherCircles c (Manifold3.circleSet a ∪ Manifold3.circleSet b) i ∧
      velocity (c i) s ≠ 0) : HasFreeSides a b c := by
  have hset : ∀ g : Fin d → Circle → S, (∀ i, Continuous (g i)) →
      IsClosed (Manifold3.circleSet g) := fun g hg =>
    isClosed_iUnion_of_finite fun i => (isCompact_range (hg i)).isClosed
  have hother : ∀ (g : Fin d → Circle → S) (T : Set S) (i : Fin d), (∀ i, Continuous (g i)) →
      IsClosed T → IsClosed (otherCircles g T i) := fun g T i hg hT =>
    hT.union ((Set.toFinite _).isClosed_biUnion fun j _ => (isCompact_range (hg j)).isClosed)
  refine ⟨fun i => ?_, fun i => ?_⟩
  · obtain ⟨s, hs, hv⟩ := hbp i
    refine hasFreePoint_of_point ?_ (hother b _ i hb ((hset a ha).union (hset c hc))) (hb i)
      (hbi i) hs hv
    intro p hp h
    simp only [otherCircles, Manifold3.circleSet, mem_compl_iff, mem_union, mem_iUnion] at hp h
    rcases h with (h | ⟨j, hj⟩) | h
    · exact hp (Or.inl (Or.inl (Or.inl h)))
    · by_cases hji : j = i
      · exact hp (Or.inr (hji ▸ hj))
      · exact hp (Or.inl (Or.inr ⟨j, hji, hj⟩))
    · exact hp (Or.inl (Or.inl (Or.inr h)))
  · obtain ⟨s, hs, hv⟩ := hcp i
    refine hasFreePoint_of_point ?_ (hother c _ i hc ((hset a ha).union (hset b hb))) (hc i)
      (hci i) hs hv
    intro p hp h
    simp only [otherCircles, Manifold3.circleSet, mem_compl_iff, mem_union, mem_iUnion] at hp h
    rcases h with (h | h) | ⟨j, hj⟩
    · exact hp (Or.inl (Or.inl (Or.inl h)))
    · exact hp (Or.inl (Or.inl (Or.inr h)))
    · by_cases hji : j = i
      · exact hp (Or.inr (hji ▸ hj))
      · exact hp (Or.inl (Or.inr ⟨j, hji, hj⟩))

end FloerAnalysis
