/-
The cores of a family of germs of tangles of the bigon near the ends of the arcs.
-/
import Canon.Lemmas.Skein.BigonCollarBasic

/-!
# The cores of a family of germs near the ends of the arcs

Two compactness statements on a family of germs of tangles of the thickened strip, uniform in
the time, in the coordinates `Skein.Bigon.coords`:

* `Skein.Bigon.exists_pos_forall_dist_end_lt`: the points of a core at parameters close to an
  end of an arc are close to the end point;
* `Skein.Bigon.exists_pos_forall_eq_of_dist_end_lt`: a point of a core which is close to an end
  point of an arc lies on this arc, at a parameter close to the end, and not on a closed
  component.
-/

open scoped Manifold ContDiff
open Set Skein.KRel

noncomputable section

namespace Skein

namespace Bigon

variable {n m : ℕ} {C : ℝ → Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {A : ℝ → Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}

/-- The distance of two continuous maps into the space of coordinates is continuous. -/
theorem continuousOn_dist_coords {Y : Type*} [TopologicalSpace Y] {f g : Y → ℝ × ℝ × ℝ}
    {s : Set Y} (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun y => dist (f y) (g y)) s :=
  continuous_dist.comp_continuousOn (hf.prodMk hg)

/-- The cores of the arcs of a family of germs depend continuously, in coordinates, on the time
and the parameter. -/
theorem continuousOn_coords_arc
    (h : IsTangleGermFamily ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) C A) (j : Fin m) :
    ContinuousOn (fun q : ℝ × ℝ => coords (A q.1 j (q.2, 0))) (univ ×ˢ Icc (0 : ℝ) 1) := by
  have h1 := (contDiffOn_coords_comp (h.contMDiffOn j)).continuousOn
  have h2 : Continuous fun q : ℝ × ℝ => ((q.1, q.2, (0 : ℝ)) : ℝ × ℝ × ℝ) := by fun_prop
  exact h1.comp h2.continuousOn fun q hq => ⟨mem_univ _, hq.2, mem_univ _⟩

/-- The cores of the closed components of a family of germs depend continuously, in
coordinates, on the time and the parameter. -/
theorem continuous_coords_closed
    (h : IsTangleGermFamily ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) C A) (i : Fin n) :
    Continuous fun q : ℝ × ℝ => coords (C q.1 i (q.2, 0)) := by
  have h1 : Continuous fun q : ℝ × ℝ × ℝ => coords (C q.1 i q.2) :=
    (contMDiff_coords.comp (h.contMDiff i)).continuous
  have h2 : Continuous fun q : ℝ × ℝ => ((q.1, q.2, (0 : ℝ)) : ℝ × ℝ × ℝ) := by fun_prop
  exact h1.comp h2

/-- **Closeness to the ends.**  The points of the cores of the arcs of a family of germs at
parameters within `δ` of an end are within `ε` of the end point, for a `δ` which does not depend
on the time. -/
theorem exists_pos_forall_dist_end_lt
    (h : IsTangleGermFamily ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) C A) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, ∀ e ∈ ({0, 1} : Set ℝ), ∀ τ ∈ Icc (0 : ℝ) 1,
      |τ - e| ≤ δ → dist (coords (A u j (τ, 0))) (coords (A u j (e, 0))) < ε := by
  have key : ∀ (j : Fin m) (e : ℝ), e ∈ Icc (0 : ℝ) 1 → ∃ δ : ℝ, 0 < δ ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc (0 : ℝ) 1, |τ - e| ≤ δ →
        dist (coords (A u j (τ, 0))) (coords (A u j (e, 0))) < ε := by
    intro j e he
    have hG := continuousOn_coords_arc h j
    have hsq : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ⊆ (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 :=
      fun q hq => ⟨mem_univ _, hq.2⟩
    have hGe : ContinuousOn (fun q : ℝ × ℝ => coords (A q.1 j (e, 0)))
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
      have h2 : Continuous fun q : ℝ × ℝ => ((q.1, e) : ℝ × ℝ) := by fun_prop
      exact hG.comp h2.continuousOn fun q _ => ⟨mem_univ _, he⟩
    have hψ : ContinuousOn (fun q : ℝ × ℝ =>
        dist (coords (A q.1 j (q.2, 0))) (coords (A q.1 j (e, 0))))
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := continuousOn_dist_coords (hG.mono hsq) hGe
    have hKc : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
    have hK : IsCompact ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩ (fun q : ℝ × ℝ =>
        dist (coords (A q.1 j (q.2, 0))) (coords (A q.1 j (e, 0)))) ⁻¹' Ici ε) :=
      hKc.of_isClosed_subset (hψ.preimage_isClosed_of_isClosed hKc.isClosed isClosed_Ici)
        inter_subset_left
    obtain ⟨δ, hδ, hle⟩ := exists_pos_forall_le_of_isCompact hK
      (h := fun q : ℝ × ℝ => |q.2 - e|) (by fun_prop) fun q hq => by
        refine abs_pos.2 fun h0 => ?_
        have h1 : q.2 = e := by linarith
        have h2 : ε ≤ dist (coords (A q.1 j (q.2, 0))) (coords (A q.1 j (e, 0))) := hq.2
        rw [h1, dist_self] at h2
        linarith
    refine ⟨δ / 2, half_pos hδ, fun u hu τ hτ hτe => ?_⟩
    by_contra hcon
    have := hle (u, τ) ⟨⟨hu, hτ⟩, not_lt.1 hcon⟩
    have h3 : |τ - e| ≤ δ / 2 := hτe
    have h4 : δ ≤ |τ - e| := this
    linarith
  have key' : ∀ p : Fin m × Bool, ∃ δ : ℝ, 0 < δ ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc (0 : ℝ) 1, |τ - (if p.2 then 1 else 0)| ≤ δ →
        dist (coords (A u p.1 (τ, 0))) (coords (A u p.1 ((if p.2 then 1 else 0), 0))) < ε :=
    fun p => key p.1 _ (by split_ifs <;> simp)
  choose δ hδ hδs using key'
  obtain ⟨δ₀, hδ₀, hle⟩ := exists_pos_forall_le_of_finite hδ
  refine ⟨δ₀, hδ₀, fun u hu j e he τ hτ hτe => ?_⟩
  rcases he with rfl | rfl
  · have := hδs (j, false) u hu τ hτ (by simpa using hτe.trans (hle (j, false)))
    simpa using this
  · have := hδs (j, true) u hu τ hτ (by simpa using hτe.trans (hle (j, true)))
    simpa using this

/-- **Localisation at the ends.**  A point of a core of a family of germs which is within `ε`
of an end point of an arc lies on this arc, at a parameter within `ρ` of the end, and not on a
closed component, for an `ε` which does not depend on the time. -/
theorem exists_pos_forall_eq_of_dist_end_lt
    (h : IsTangleGermFamily ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) C A) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ Icc (0 : ℝ) 1,
      (∀ j j', ∀ e ∈ ({0, 1} : Set ℝ), ∀ τ' ∈ Icc (0 : ℝ) 1,
        dist (coords (A u j' (τ', 0))) (coords (A u j (e, 0))) < ε → j' = j ∧ |τ' - e| < ρ) ∧
      ∀ i s j, ∀ e ∈ ({0, 1} : Set ℝ),
        ε ≤ dist (coords (C u i (s, 0))) (coords (A u j (e, 0))) := by
  have hKc : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hsq : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ⊆ (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 :=
    fun q hq => ⟨mem_univ _, hq.2⟩
  have hGe : ∀ (j : Fin m) (e : ℝ), e ∈ Icc (0 : ℝ) 1 →
      ContinuousOn (fun q : ℝ × ℝ => coords (A q.1 j (e, 0)))
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    intro j e he
    have h2 : Continuous fun q : ℝ × ℝ => ((q.1, e) : ℝ × ℝ) := by fun_prop
    exact (continuousOn_coords_arc h j).comp h2.continuousOn fun q _ => ⟨mem_univ _, he⟩
  -- the arcs
  have keyA : ∀ (j j' : Fin m) (e : ℝ), e ∈ ({0, 1} : Set ℝ) → ∃ ε : ℝ, 0 < ε ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ τ' ∈ Icc (0 : ℝ) 1,
        dist (coords (A u j' (τ', 0))) (coords (A u j (e, 0))) < ε → j' = j ∧ |τ' - e| < ρ := by
    intro j j' e he
    have he' : e ∈ Icc (0 : ℝ) 1 := by rcases he with rfl | rfl <;> simp
    have hφ : ContinuousOn (fun q : ℝ × ℝ =>
        dist (coords (A q.1 j' (q.2, 0))) (coords (A q.1 j (e, 0))))
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
      continuousOn_dist_coords ((continuousOn_coords_arc h j').mono hsq) (hGe j e he')
    have hcl : IsClosed {q : ℝ × ℝ | j' ≠ j ∨ ρ ≤ |q.2 - e|} := by
      by_cases hj : j' = j
      · have : {q : ℝ × ℝ | j' ≠ j ∨ ρ ≤ |q.2 - e|} = {q : ℝ × ℝ | ρ ≤ |q.2 - e|} := by
          ext q
          simp [hj]
        rw [this]
        exact isClosed_le continuous_const (by fun_prop)
      · have : {q : ℝ × ℝ | j' ≠ j ∨ ρ ≤ |q.2 - e|} = univ := by
          ext q
          simp [hj]
        rw [this]
        exact isClosed_univ
    have hK : IsCompact ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩
        {q : ℝ × ℝ | j' ≠ j ∨ ρ ≤ |q.2 - e|}) := hKc.inter_right hcl
    obtain ⟨ε, hε, hle⟩ := exists_pos_forall_le_of_isCompact hK
      (hφ.mono inter_subset_left) fun q hq => by
        refine dist_pos.2 fun heq => ?_
        obtain ⟨hj, hτ⟩ := (h.isTangleGerm hq.1.1).arc_injective j' j q.2 hq.1.2 e he'
          (coords_injective heq)
        rcases hq.2 with hne | hge
        · exact hne hj
        · rw [hτ, sub_self, abs_zero] at hge
          linarith
    refine ⟨ε, hε, fun u hu τ' hτ' hlt => ?_⟩
    by_contra hcon
    have hmem : ((u, τ') : ℝ × ℝ) ∈ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩
        {q : ℝ × ℝ | j' ≠ j ∨ ρ ≤ |q.2 - e|} := by
      refine ⟨⟨hu, hτ'⟩, ?_⟩
      by_cases hj : j' = j
      · exact Or.inr (not_lt.1 fun hlt' => hcon ⟨hj, hlt'⟩)
      · exact Or.inl hj
    have := hle (u, τ') hmem
    exact absurd hlt (not_lt.2 this)
  -- the closed components
  have keyC : ∀ (j : Fin m) (i : Fin n) (e : ℝ), e ∈ ({0, 1} : Set ℝ) → ∃ ε : ℝ, 0 < ε ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ s, ε ≤ dist (coords (C u i (s, 0))) (coords (A u j (e, 0))) := by
    intro j i e he
    have he' : e ∈ Icc (0 : ℝ) 1 := by rcases he with rfl | rfl <;> simp
    have hφ : ContinuousOn (fun q : ℝ × ℝ =>
        dist (coords (C q.1 i (q.2, 0))) (coords (A q.1 j (e, 0))))
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
      continuousOn_dist_coords (continuous_coords_closed h i).continuousOn (hGe j e he')
    obtain ⟨ε, hε, hle⟩ := exists_pos_forall_le_of_isCompact hKc hφ fun q hq =>
      dist_pos.2 fun heq =>
        (h.isTangleGerm hq.1).closed_ne_arc i q.2 j e he' (coords_injective heq)
    refine ⟨ε, hε, fun u hu s => ?_⟩
    obtain ⟨s₀, hs₀, hs⟩ := h.exists_mem_Icc_sumElim_eq hu (Sum.inl i) (s := s) (mem_univ _)
    have h1 : C u i (s, 0) = C u i (s₀, 0) := hs 0
    rw [h1]
    exact hle (u, s₀) ⟨hu, hs₀⟩
  have keyA' : ∀ p : Fin m × Fin m × Bool, ∃ ε : ℝ, 0 < ε ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ τ' ∈ Icc (0 : ℝ) 1,
        dist (coords (A u p.2.1 (τ', 0))) (coords (A u p.1 ((if p.2.2 then 1 else 0), 0))) < ε →
          p.2.1 = p.1 ∧ |τ' - (if p.2.2 then 1 else 0)| < ρ :=
    fun p => keyA p.1 p.2.1 _ (by split_ifs <;> simp)
  have keyC' : ∀ p : Fin m × Fin n × Bool, ∃ ε : ℝ, 0 < ε ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ s,
        ε ≤ dist (coords (C u p.2.1 (s, 0))) (coords (A u p.1 ((if p.2.2 then 1 else 0), 0))) :=
    fun p => keyC p.1 p.2.1 _ (by split_ifs <;> simp)
  choose εA hεA hA using keyA'
  choose εC hεC hC using keyC'
  obtain ⟨ε₁, hε₁, hle₁⟩ := exists_pos_forall_le_of_finite hεA
  obtain ⟨ε₂, hε₂, hle₂⟩ := exists_pos_forall_le_of_finite hεC
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun u hu =>
    ⟨fun j j' e he τ' hτ' hlt => ?_, fun i s j e he => ?_⟩⟩
  · rcases he with rfl | rfl
    · have := hA (j, j', false) u hu τ' hτ'
        (by simpa using hlt.trans_le ((min_le_left _ _).trans (hle₁ (j, j', false))))
      simpa using this
    · have := hA (j, j', true) u hu τ' hτ'
        (by simpa using hlt.trans_le ((min_le_left _ _).trans (hle₁ (j, j', true))))
      simpa using this
  · rcases he with rfl | rfl
    · have := hC (j, i, false) u hu s
      exact ((min_le_right _ _).trans (hle₂ (j, i, false))).trans (by simpa using this)
    · have := hC (j, i, true) u hu s
      exact ((min_le_right _ _).trans (hle₂ (j, i, true))).trans (by simpa using this)

end Bigon

end Skein
