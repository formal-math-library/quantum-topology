import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabCompanion
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabStackTurns

/-!
# A band cut at the middle level is generic

A straight band that consists of the framed points of two bands with generic projections, one in
each half of the slab, has a generic projection: on the middle level it has only standard points.

## Main results

* `Canon.IsStraightBand.isGeneric_of_halves`
-/

noncomputable section

open scoped ContDiff
open Set Filter Topology Function
open Canon.Link (planeCross)

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {n m k a l a' l' : ℕ} {e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m} {γ W : Fin a ⊕ Fin l → ℝ → E}
  {e' : Fin a' × Fin 2 ≃ Fin k ⊕ Fin m} {γ' W' : Fin a' ⊕ Fin l' → ℝ → E}

@[simp] lemma slabHalf_apply_zero (i : Fin 2) (x : E) : slabHalf i x 0 = x 0 := by simp [slabHalf]

@[simp] lemma slabHalf_apply_one (i : Fin 2) (x : E) : slabHalf i x 1 = x 1 := by simp [slabHalf]

@[simp] lemma slabHalf_apply_two (i : Fin 2) (x : E) :
    slabHalf i x 2 = (x 2 + (i : ℕ)) / 2 := by simp [slabHalf]

namespace IsStraightBand

/-- The points on the faces are standard, so in the plane of the feet. -/
lemma apply_one_eq_zero (h : IsStraightBand e γ W) {c : Fin a ⊕ Fin l} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hz : γ c t 2 = 0 ∨ γ c t 2 = 1) : γ c t 1 = 0 := by
  obtain ⟨hc, hb⟩ := (h.level c ht).2 hz
  rcases c with i | i
  swap
  · cases hc
  obtain ⟨b, rfl⟩ : ∃ b : Fin 2, t = ((b : ℕ) : ℝ) := by
    rcases hb with rfl | rfl
    exacts [⟨0, by simp⟩, ⟨1, by simp⟩]
  have := h.tangle.arc_endpoint i b
  simp only [IsStraightBand.tangle_arc] at this
  rw [this]
  rcases h.tangle.endpoint (i, b) with j | j <;> simp [tangleBoundaryPoint]

/-- Where a band follows a band pushed into a half of the slab its direction is the pushed one. -/
lemma exists_deriv_eq_of_half (h : IsStraightBand e γ W) {a₀ l₀ p q : ℕ}
    {e₀ : Fin a₀ × Fin 2 ≃ Fin p ⊕ Fin q} {γ₀ W₀ : Fin a₀ ⊕ Fin l₀ → ℝ → E}
    (h₀ : IsStraightBand e₀ γ₀ W₀) {i : Fin 2}
    (hsub : slabHalfPoint i '' slabFramedPoints γ₀ W₀ ⊆ slabFramedPoints γ W)
    {c : Fin a ⊕ Fin l} {t : ℝ} (ht : t ∈ slabTimes c) (hz : γ c t 2 ∈ Ioo (0 : ℝ) 1)
    {d : Fin a₀ ⊕ Fin l₀} {s : ℝ} (hs : s ∈ slabTimes d)
    (he : slabHalf i (γ₀ d s) = γ c t) :
    ∃ r : ℝ, r ≠ 0 ∧ deriv (γ c) t = r • slabHalfLinear (deriv (γ₀ d) s) := by
  have hd : HasDerivAt (fun u => slabHalf i (γ₀ d u)) (slabHalfLinear (deriv (γ₀ d) s)) s :=
    (hasFDerivAt_slabHalf i _).comp_hasDerivAt s
      ((h₀.contDiff d).differentiable (by simp) s).hasDerivAt
  have hu := uniqueDiffOn_slabTimes d s hs
  have hinj : slabHalfLinear (deriv (γ₀ d) s) ≠ 0 := fun h0 => h₀.deriv_ne_zero d hs <| by
    rw [h₀.derivWithin_eq d hs]
    ext j
    have := congrArg (fun v : E => v j) h0
    fin_cases j <;> simpa using this
  have hsmooth : ContDiff ℝ ∞ fun u => slabHalf i (γ₀ d u) := by
    rw [contDiff_euclidean]
    intro j
    have hj : ∀ j, ContDiff ℝ ∞ fun u => γ₀ d u j := fun j =>
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp (h₀.contDiff d)
    fin_cases j <;> simp only [slabHalf]
    exacts [hj 0, hj 1, ((hj 2).add contDiff_const).div_const _]
  obtain ⟨c', σ, hσ, hσd, hσs, hev⟩ := h.toIsSlabBand.exists_param (g := γ) h.contDiff
    (fun _ => eqOn_refl _ _) (κ := fun u => slabHalf i (γ₀ d u)) hu hs hsmooth.contDiffWithinAt
    (by rw [hd.hasDerivWithinAt.derivWithin hu]; exact hinj)
    (by show slabHalf i (γ₀ d s) 2 ∈ _; rwa [he])
    (eventually_nhdsWithin_of_forall fun u hu' => by
      obtain ⟨c', v, hv, e'⟩ :=
        mem_slabFramedPoints.1 (hsub ⟨_, mem_slabFramedPoints.2 ⟨d, u, hu', rfl⟩, rfl⟩)
      exact ⟨c', v, hv, congrArg Prod.fst e'⟩)
  obtain ⟨rfl, hper⟩ := h.eq_imp c' c (σ s) hσs t ht
    ((hev.self_of_nhdsWithin hs).2.trans he)
  have hderiv : deriv (γ c') (σ s) = deriv (γ c') t := by
    rcases hper with hper | ⟨⟨i', rfl⟩, j, hj⟩
    · rw [hper]
    · rw [hj]
      conv_lhs => rw [show γ (.inr i') = fun u => γ (.inr i') (u + j) from funext fun u => by
        simpa using ((h.periodic i').int_mul j u).symm]
      exact deriv_comp_add_const (f := γ (.inr i')) (j : ℝ) _
  have e1 : slabHalfLinear (deriv (γ₀ d) s) =
      derivWithin σ (slabTimes d) s • deriv (γ c') (σ s) := by
    rw [← hd.hasDerivWithinAt.derivWithin hu]
    refine HasDerivWithinAt.derivWithin ?_ hu
    exact (((h.contDiff c').differentiable (by simp) (σ s)).hasDerivAt.scomp_hasDerivWithinAt s
      (hσ.differentiableWithinAt (by simp)).hasDerivWithinAt).congr_of_eventuallyEq
      (hev.mono fun u hu' => hu'.2.symm) (hev.self_of_nhdsWithin hs).2.symm
  exact ⟨_, inv_ne_zero hσd, by rw [e1, hderiv, inv_smul_smul₀ hσd]⟩

/-- A band that consists of two bands with generic projections in the halves of the slab has a
generic projection. -/
theorem isGeneric_of_halves {a₀ l₀ a₁ l₁ : ℕ} {e₀ : Fin a₀ × Fin 2 ≃ Fin n ⊕ Fin k}
    {γ₀ W₀ : Fin a₀ ⊕ Fin l₀ → ℝ → E} {e₁ : Fin a₁ × Fin 2 ≃ Fin k ⊕ Fin m}
    {γ₁ W₁ : Fin a₁ ⊕ Fin l₁ → ℝ → E} (h₀ : IsStraightBand e₀ γ₀ W₀)
    (h₁ : IsStraightBand e₁ γ₁ W₁) (h : IsStraightBand e γ W) (hg₀ : h₀.tangle.IsGeneric)
    (hg₁ : h₁.tangle.IsGeneric) (hpts : slabFramedPoints γ W =
      slabHalfPoint 0 '' slabFramedPoints γ₀ W₀ ∪ slabHalfPoint 1 '' slabFramedPoints γ₁ W₁) :
    h.tangle.IsGeneric := by
  have G₀ := Tangle.isGeneric_iff_isGenericOff.1 hg₀
  have G₁ := Tangle.isGeneric_iff_isGenericOff.1 hg₁
  rw [h₀.tangle_curve] at G₀
  rw [h₁.tangle_curve] at G₁
  have hsub₀ := (subset_union_left).trans hpts.superset
  have hsub₁ := (subset_union_right).trans hpts.superset
  -- a point off the faces is one of a half, with the direction pushed
  have hcase : ∀ c, ∀ t ∈ Icc (0 : ℝ) 1,
      (∃ d, ∃ s ∈ Icc (0 : ℝ) 1, γ c t = slabHalf 0 (γ₀ d s) ∧ γ c t 2 ≤ 1 / 2 ∧
        (γ c t 2 ∈ Ioo (0 : ℝ) 1 →
          ∃ r : ℝ, r ≠ 0 ∧ deriv (γ c) t = r • slabHalfLinear (deriv (γ₀ d) s))) ∨
      (∃ d, ∃ s ∈ Icc (0 : ℝ) 1, γ c t = slabHalf 1 (γ₁ d s) ∧ 1 / 2 ≤ γ c t 2 ∧
        (γ c t 2 ∈ Ioo (0 : ℝ) 1 →
          ∃ r : ℝ, r ≠ 0 ∧ deriv (γ c) t = r • slabHalfLinear (deriv (γ₁ d) s))) := by
    intro c t ht
    rcases hpts.subset (mem_iUnion.2 ⟨c, t, Icc_subset_slabTimes c ht, rfl⟩) with
      ⟨q, hq, e⟩ | ⟨q, hq, e⟩
    · obtain ⟨d, s, hs, rfl⟩ := h₀.exists_mem_Icc hq
      have he : slabHalf 0 (γ₀ d s) = γ c t := congrArg Prod.fst e
      refine .inl ⟨d, s, hs, he.symm, ?_, fun hz => h.exists_deriv_eq_of_half h₀ hsub₀
        (Icc_subset_slabTimes c ht) hz (Icc_subset_slabTimes d hs) he⟩
      rw [← he]
      simp
      linarith [(h₀.level d hs).1.2]
    · obtain ⟨d, s, hs, rfl⟩ := h₁.exists_mem_Icc hq
      have he : slabHalf 1 (γ₁ d s) = γ c t := congrArg Prod.fst e
      refine .inr ⟨d, s, hs, he.symm, ?_, fun hz => h.exists_deriv_eq_of_half h₁ hsub₁
        (Icc_subset_slabTimes c ht) hz (Icc_subset_slabTimes d hs) he⟩
      rw [← he]
      simp
      linarith [(h₁.level d hs).1.1]
  -- on the three special levels the points are standard
  have hflat : ∀ c, ∀ t ∈ Icc (0 : ℝ) 1,
      γ c t 2 = 0 ∨ γ c t 2 = 1 ∨ γ c t 2 = 1 / 2 → γ c t 1 = 0 := by
    intro c t ht hz
    rcases hz with hz | hz | hz
    · exact h.apply_one_eq_zero ht (.inl hz)
    · exact h.apply_one_eq_zero ht (.inr hz)
    rcases hcase c t ht with ⟨d, s, hs, he, -⟩ | ⟨d, s, hs, he, -⟩ <;>
      rw [he] at hz ⊢ <;> simp at hz ⊢
    · exact h₀.apply_one_eq_zero hs (.inr (by linarith))
    · exact h₁.apply_one_eq_zero hs (.inl (by linarith))
  -- two distinct points seen at one place are both in the inside of the same half
  have hmeet : ∀ {c d : Fin a ⊕ Fin l} {t u : ℝ}, t ∈ Icc (0 : ℝ) 1 → u ∈ Icc (0 : ℝ) 1 →
      frontProjection (γ c t) = frontProjection (γ d u) → γ c t ≠ γ d u →
      γ c t 2 ∈ Ioo (0 : ℝ) 1 ∧ γ c t 2 ≠ 1 / 2 ∧ γ d u 2 = γ c t 2 := by
    intro c d t u ht hu he hne
    obtain ⟨e0, e2⟩ := Prod.ext_iff.1 he
    simp only [frontProjection_apply] at e0 e2
    have hnot : ¬ (γ c t 2 = 0 ∨ γ c t 2 = 1 ∨ γ c t 2 = 1 / 2) := fun hz => hne <| by
      ext i
      fin_cases i
      exacts [e0, (hflat c t ht hz).trans (hflat d u hu (e2 ▸ hz)).symm, e2]
    push Not at hnot
    obtain ⟨hl, -⟩ := h.level c ht
    exact ⟨⟨hl.1.lt_of_ne' hnot.1, hl.2.lt_of_ne hnot.2.1⟩, hnot.2.2, e2.symm⟩
  have hfront : ∀ (i : Fin 2) {x y : E}, frontProjection (slabHalf i x) =
      frontProjection (slabHalf i y) → frontProjection x = frontProjection y := fun i x y he => by
    simpa [frontProjection_apply] using he
  refine Tangle.isGeneric_iff_isGenericOff.2 ?_
  rw [h.tangle_curve]
  refine ⟨fun c t ht _ h0 => ?_, fun P Q hP hQ _ he hne => ?_,
    fun P Q R hP hQ hR _ he he' => ?_⟩
  · by_cases hz : γ c t 2 ∈ Ioo (0 : ℝ) 1
    · rcases hcase c t ht with ⟨d, s, hs, -, -, hd⟩ | ⟨d, s, hs, -, -, hd⟩ <;>
        obtain ⟨r, hr, e⟩ := hd hz <;>
        rw [e, map_smul, smul_eq_zero, or_iff_right hr] at h0
      · refine G₀.immersed d s hs (notMem_empty s) ?_
        simpa [frontProjection_apply] using h0
      · refine G₁.immersed d s hs (notMem_empty s) ?_
        simpa [frontProjection_apply] using h0
    · have hor : γ c t 2 = 0 ∨ γ c t 2 = 1 := by
        obtain ⟨hl, -⟩ := h.level c ht
        by_contra hor
        push Not at hor
        exact hz ⟨hl.1.lt_of_ne' hor.1, hl.2.lt_of_ne hor.2⟩
      obtain ⟨hc, hb⟩ := (h.level c ht).2 hor
      rcases c with i | i
      · obtain ⟨b, rfl⟩ : ∃ b : Fin 2, t = ((b : ℕ) : ℝ) := by
          rcases hb with rfl | rfl
          exacts [⟨0, by simp⟩, ⟨1, by simp⟩]
        exact (h.end_vertical i b).2.1 (congrArg Prod.snd h0)
      · cases hc
  · obtain ⟨hz, hh, e2⟩ := hmeet hP hQ he hne
    intro h0
    rcases hcase P.1 P.2 hP with ⟨c, s, hs, ec, lc, dc⟩ | ⟨c, s, hs, ec, lc, dc⟩ <;>
      rcases hcase Q.1 Q.2 hQ with ⟨d, u, hu, ed, ld, dd⟩ | ⟨d, u, hu, ed, ld, dd⟩
    all_goals first
      | exact hh (le_antisymm (by linarith) (by linarith))
      | obtain ⟨r, hr, er⟩ := dc hz
        obtain ⟨r', hr', er'⟩ := dd (e2 ▸ hz)
        rw [ec, ed] at he hne
        rw [er, er'] at h0
    · refine G₀.transverse (c, s) (d, u) hs hu (fun x => x.1.elim) (hfront 0 he)
        (fun x => hne (congrArg _ x)) ?_
      simp [planeCross, frontProjection_apply] at h0 ⊢
      refine (mul_eq_zero.1 ?_).resolve_left (mul_ne_zero hr hr')
      linear_combination 2 * h0
    · refine G₁.transverse (c, s) (d, u) hs hu (fun x => x.1.elim) (hfront 1 he)
        (fun x => hne (congrArg _ x)) ?_
      simp [planeCross, frontProjection_apply] at h0 ⊢
      refine (mul_eq_zero.1 ?_).resolve_left (mul_ne_zero hr hr')
      linear_combination 2 * h0
  · by_contra hall
    push Not at hall
    obtain ⟨hz, hh, e2⟩ := hmeet hP hQ he hall.1
    obtain ⟨-, -, f2⟩ := hmeet hP hR he' hall.2.1
    rcases hcase P.1 P.2 hP with ⟨c, s, hs, ec, lc, -⟩ | ⟨c, s, hs, ec, lc, -⟩ <;>
      rcases hcase Q.1 Q.2 hQ with ⟨d, u, hu, ed, ld, -⟩ | ⟨d, u, hu, ed, ld, -⟩ <;>
      rcases hcase R.1 R.2 hR with ⟨g, v, hv, eg, lg, -⟩ | ⟨g, v, hv, eg, lg, -⟩
    all_goals first
      | exact hh (le_antisymm (by linarith) (by linarith))
      | skip
    all_goals
      rw [ec, ed] at he hall
      rw [ec, eg] at he'
      rw [eg] at hall
    · rcases G₀.double (c, s) (d, u) (g, v) hs hu hv (fun x => x.1.elim) (hfront 0 he)
        (hfront 0 he') with x | x | x
      exacts [hall.1 (congrArg _ x), hall.2.1 (congrArg _ x), hall.2.2 (congrArg _ x)]
    · rcases G₁.double (c, s) (d, u) (g, v) hs hu hv (fun x => x.1.elim) (hfront 1 he)
        (hfront 1 he') with x | x | x
      exacts [hall.1 (congrArg _ x), hall.2.1 (congrArg _ x), hall.2.2 (congrArg _ x)]

end IsStraightBand

end Canon
