/-
Passing a tangency event of a smooth family of tangles pushes one strand over another, as a
local change of parametrised tangles.
-/
import Canon.Lemmas.Tangle.EventBigon
import Canon.Lemmas.Tangle.EventChain
import Canon.Lemmas.Tangle.EventCurlChange
import Canon.Lemmas.Tangle.EventTriangleChange

/-!
# Passing a tangency event, with parameters

`TangleB.IsTangencyEvent.exists_isTangencyMove` compares the images of the member of a family
shortly before a tangency event and of the hybrid shortly after it.  This file proves the same
statement for the parametrised tangles: the two differ by a local change in two windows of
parameters, the windows on which the two branches of the tangency cross a small rectangle, and
in one of the two tangles the windows cross exactly twice, with opposite orientations
(`TangleB.IsTangencyEvent.exists_isBigonChange`).

The proof follows that of `TangleB.EventBigon.exists_isTangencyMove_of_lt` and keeps the
intervals of parameters on which the branches cross the rectangle.  Outside these intervals the
cut-off function of the hybrid vanishes, so that the hybrid and the earlier member are the same
parametrised curves there; a point outside the intervals that lies over the rectangle is an end
of one of the two strands, and the strands do not meet over the boundary of the rectangle.

The auxiliary statements live in the namespace `TangleB.EventBigon`.
-/

open Set Filter Topology Reidemeister.Smooth
open scoped ContDiff

namespace TangleB.EventBigon

variable {a c : ℕ}

/-! ### Parameters of one tangle -/

/-- Two parameters of a tangle with the same point belong to the same component and give the same
point of it. -/
theorem sameParam_of_curve_eq (T : TangleB a c) {y y' : Fin a ⊕ Fin c} {τ τ' : ℝ}
    (hτ : τ ∈ familyDomain y) (hτ' : τ' ∈ familyDomain y') (h : T.curve y τ = T.curve y' τ') :
    y = y' ∧ SameParam y τ τ' := by
  cases y with
  | inl i =>
    cases y' with
    | inl i' =>
      obtain ⟨h1, h2⟩ := T.arc_injective i i' τ hτ τ' hτ' h
      exact ⟨by rw [h1], h2⟩
    | inr j' => exact absurd h (T.arc_ne_circle i j' τ hτ τ')
  | inr j =>
    cases y' with
    | inl i' => exact absurd h.symm (T.arc_ne_circle i' j τ' hτ' τ)
    | inr j' =>
      obtain ⟨h1, n, hn⟩ := exists_int_of_familyCurve_eq (fun _ => T) 0 (k := Sum.inr j)
        (k' := Sum.inr j') hτ hτ' h
      exact ⟨h1, n, by linarith⟩

/-- The points of the components of a tangle lie on it. -/
theorem curve_mem_carrier (T : TangleB a c) {y : Fin a ⊕ Fin c} {τ : ℝ}
    (hτ : τ ∈ familyDomain y) : T.curve y τ ∈ T.carrier := by
  have h := familyCurve_mem_carrier (fun _ => T) 0 y hτ
  cases y <;> exact h

/-! ### Points outside the two strands -/

namespace IsTwoStrands

variable {T T' : TangleB a c} {ra rb : ℝ × ℝ} {k₁ k₂ : Fin a ⊕ Fin c} {lo₁ hi₁ lo₂ hi₂ : ℝ}

/-- A point of a tangle with two strands over a rectangle whose parameter is outside the two open
intervals of the strands and which lies over the rectangle is an end of one of the strands: it
lies over the boundary of the rectangle. -/
theorem exists_curve_eq_of_mem_rect
    (h : IsTwoStrands T ra rb (T.curve k₁) lo₁ hi₁ (T.curve k₂) lo₂ hi₂)
    (hd₁ : Icc lo₁ hi₁ ⊆ familyDomain k₁) (hd₂ : Icc lo₂ hi₂ ⊆ familyDomain k₂)
    {y : Fin a ⊕ Fin c} {τ : ℝ} (hτ : τ ∈ familyDomain y)
    (hw₁ : k₁ = y → ¬ InWindow y lo₁ hi₁ τ) (hw₂ : k₂ = y → ¬ InWindow y lo₂ hi₂ τ)
    (hr : proj (T.curve y τ) ∈ rect ra rb) :
    ((∃ σ ∈ Icc lo₁ hi₁, T.curve k₁ σ = T.curve y τ) ∨
        ∃ σ ∈ Icc lo₂ hi₂, T.curve k₂ σ = T.curve y τ) ∧
      proj (T.curve y τ) ∉ openRect ra rb := by
  rcases h.cover ⟨curve_mem_carrier T hτ, hr⟩ with ⟨σ, hσ, hσe⟩ | ⟨σ, hσ, hσe⟩
  · refine ⟨Or.inl ⟨σ, hσ, hσe⟩, ?_⟩
    obtain ⟨hk, hsp⟩ := sameParam_of_curve_eq T (hd₁ hσ) hτ hσe
    have hnot : σ ∉ Ioo lo₁ hi₁ := fun hI => hw₁ hk ⟨σ, hI, hk ▸ hsp⟩
    rw [← hσe]
    rcases eq_or_lt_of_le hσ.1 with h1 | h1
    · rw [← h1]
      exact h.lo_mem₁.2
    rcases eq_or_lt_of_le hσ.2 with h2 | h2
    · rw [h2]
      exact h.hi_mem₁.2
    exact absurd ⟨h1, h2⟩ hnot
  · refine ⟨Or.inr ⟨σ, hσ, hσe⟩, ?_⟩
    obtain ⟨hk, hsp⟩ := sameParam_of_curve_eq T (hd₂ hσ) hτ hσe
    have hnot : σ ∉ Ioo lo₂ hi₂ := fun hI => hw₂ hk ⟨σ, hI, hk ▸ hsp⟩
    rw [← hσe]
    rcases eq_or_lt_of_le hσ.1 with h1 | h1
    · rw [← h1]
      exact h.lo_mem₂.2
    rcases eq_or_lt_of_le hσ.2 with h2 | h2
    · rw [h2]
      exact h.hi_mem₂.2
    exact absurd ⟨h1, h2⟩ hnot

/-- In a tangle with two strands over a rectangle whose projections do not meet over the boundary
of the rectangle, no point of a strand lies over or under a point of the tangle whose parameter
is outside the two open intervals of the strands. -/
theorem proj_curve_ne
    (h : IsTwoStrands T ra rb (T.curve k₁) lo₁ hi₁ (T.curve k₂) lo₂ hi₂)
    (hd₁ : Icc lo₁ hi₁ ⊆ familyDomain k₁) (hd₂ : Icc lo₂ hi₂ ⊆ familyDomain k₂)
    (hint : ∀ σ₁ ∈ Icc lo₁ hi₁, ∀ σ₂ ∈ Icc lo₂ hi₂,
      proj (T.curve k₁ σ₁) = proj (T.curve k₂ σ₂) → proj (T.curve k₁ σ₁) ∈ openRect ra rb)
    {y : Fin a ⊕ Fin c} {τ : ℝ} (hτ : τ ∈ familyDomain y)
    (hw₁ : k₁ = y → ¬ InWindow y lo₁ hi₁ τ) (hw₂ : k₂ = y → ¬ InWindow y lo₂ hi₂ τ) :
    (∀ σ ∈ Icc lo₁ hi₁, T.curve k₁ σ ≠ T.curve y τ →
        proj (T.curve k₁ σ) ≠ proj (T.curve y τ)) ∧
      ∀ σ ∈ Icc lo₂ hi₂, T.curve k₂ σ ≠ T.curve y τ →
        proj (T.curve k₂ σ) ≠ proj (T.curve y τ) := by
  constructor
  · intro σ hσ hne heq
    have hr : proj (T.curve y τ) ∈ rect ra rb := heq ▸ h.mem_rect₁ hσ
    obtain ⟨hor, hnot⟩ := h.exists_curve_eq_of_mem_rect hd₁ hd₂ hτ hw₁ hw₂ hr
    rcases hor with ⟨σ', hσ', hσe⟩ | ⟨σ', hσ', hσe⟩
    · have h1 : σ = σ' := h.injOn₁ hσ hσ' (by
        show proj (T.curve k₁ σ) = proj (T.curve k₁ σ')
        rw [hσe, heq])
      exact hne (by rw [h1, hσe])
    · have h1 := hint σ hσ σ' hσ' (by rw [hσe, heq])
      rw [heq] at h1
      exact hnot h1
  · intro σ hσ hne heq
    have hr : proj (T.curve y τ) ∈ rect ra rb := heq ▸ h.mem_rect₂ hσ
    obtain ⟨hor, hnot⟩ := h.exists_curve_eq_of_mem_rect hd₁ hd₂ hτ hw₁ hw₂ hr
    rcases hor with ⟨σ', hσ', hσe⟩ | ⟨σ', hσ', hσe⟩
    · have h1 := hint σ' hσ' σ hσ (by rw [hσe, heq])
      rw [hσe] at h1
      exact hnot h1
    · have h1 : σ = σ' := h.injOn₂ hσ hσ' (by
        show proj (T.curve k₂ σ) = proj (T.curve k₂ σ')
        rw [hσe, heq])
      exact hne (by rw [h1, hσe])

/-- Two tangles with two strands over a rectangle, on the same intervals of parameters, that are
the same parametrised curves outside the open intervals differ by a local change in the two
intervals, provided that in neither tangle the projections of the strands meet over the boundary
of the rectangle. -/
theorem isLocalChange
    (hT : IsTwoStrands T ra rb (T.curve k₁) lo₁ hi₁ (T.curve k₂) lo₂ hi₂)
    (hT' : IsTwoStrands T' ra rb (T'.curve k₁) lo₁ hi₁ (T'.curve k₂) lo₂ hi₂)
    (hw : T'.width = T.width) (hh : T'.height = T.height) (hg : T.HasGenericProjection)
    (hg' : T'.HasGenericProjection)
    (hmem₁ : Sum.elim (fun _ => 0 < lo₁ ∧ hi₁ < 1) (fun _ => hi₁ - lo₁ < 1) k₁)
    (hmem₂ : Sum.elim (fun _ => 0 < lo₂ ∧ hi₂ < 1) (fun _ => hi₂ - lo₂ < 1) k₂)
    (hd₁ : Icc lo₁ hi₁ ⊆ familyDomain k₁) (hd₂ : Icc lo₂ hi₂ ⊆ familyDomain k₂)
    (heq : ∀ y, ∀ τ ∈ familyDomain y, (k₁ = y → ¬ InWindow y lo₁ hi₁ τ) →
      (k₂ = y → ¬ InWindow y lo₂ hi₂ τ) → T'.curve y τ = T.curve y τ)
    (hint : ∀ σ₁ ∈ Icc lo₁ hi₁, ∀ σ₂ ∈ Icc lo₂ hi₂,
      proj (T.curve k₁ σ₁) = proj (T.curve k₂ σ₂) → proj (T.curve k₁ σ₁) ∈ openRect ra rb)
    (hint' : ∀ σ₁ ∈ Icc lo₁ hi₁, ∀ σ₂ ∈ Icc lo₂ hi₂,
      proj (T'.curve k₁ σ₁) = proj (T'.curve k₂ σ₂) → proj (T'.curve k₁ σ₁) ∈ openRect ra rb) :
    IsLocalChange T T' ![k₁, k₂] ![lo₁, lo₂] ![hi₁, hi₂] where
  width_eq := hw
  height_eq := hh
  generic := hg
  generic' := hg'
  lt := by
    rw [Fin.forall_fin_two]
    exact ⟨hT.lt₁, hT.lt₂⟩
  mem := by
    rw [Fin.forall_fin_two]
    exact ⟨hmem₁, hmem₂⟩
  disjoint := by
    have key : ∀ σ ∈ Icc lo₁ hi₁, ∀ τ ∈ Icc lo₂ hi₂, k₁ = k₂ → T.curve k₁ σ ≠ T.curve k₁ τ := by
      intro σ hσ τ hτ hk heq'
      have h1 := hT.front σ hσ τ hτ
      rw [← hk, heq'] at h1
      exact lt_irrefl _ h1
    intro j j' hjj' hx σ hσ τ hτ hsp
    fin_cases j <;> fin_cases j'
    · exact hjj' rfl
    · exact key σ hσ τ hτ hx (curve_eq_of_sameParam T hsp)
    · have hx' : k₂ = k₁ := hx
      have hsp' : SameParam k₁ σ τ := hx' ▸ hsp
      exact key τ hτ σ hσ hx'.symm (curve_eq_of_sameParam T hsp').symm
    · exact hjj' rfl
  curve_eq := by
    intro y τ hτ hwin
    rw [Fin.forall_fin_two] at hwin
    exact heq y τ hτ hwin.1 hwin.2
  separated := by
    intro j σ hσ y τ hτ hwin
    rw [Fin.forall_fin_two] at hwin
    obtain ⟨h1, h2⟩ := hT.proj_curve_ne hd₁ hd₂ hint hτ hwin.1 hwin.2
    fin_cases j
    · exact h1 σ hσ
    · exact h2 σ hσ
  separated' := by
    intro j σ hσ y τ hτ hwin
    rw [Fin.forall_fin_two] at hwin
    obtain ⟨h1, h2⟩ := hT'.proj_curve_ne hd₁ hd₂ hint' hτ hwin.1 hwin.2
    fin_cases j
    · exact h1 σ hσ
    · exact h2 σ hσ

/-- Two tangles with two strands over a rectangle, on the same intervals of parameters, that are
the same parametrised curves outside the open intervals: if the strands of the first do not cross
and those of the second cross exactly twice, inside the rectangle, with opposite orientations,
the first crossing coming first on the first strand, then the second tangle is the first with
the first strand pushed over the second. -/
theorem isBigonChange_of_lt
    (hT : IsTwoStrands T ra rb (T.curve k₁) lo₁ hi₁ (T.curve k₂) lo₂ hi₂)
    (hT' : IsTwoStrands T' ra rb (T'.curve k₁) lo₁ hi₁ (T'.curve k₂) lo₂ hi₂)
    (hw : T'.width = T.width) (hh : T'.height = T.height) (hg : T.HasGenericProjection)
    (hg' : T'.HasGenericProjection)
    (hmem₁ : Sum.elim (fun _ => 0 < lo₁ ∧ hi₁ < 1) (fun _ => hi₁ - lo₁ < 1) k₁)
    (hmem₂ : Sum.elim (fun _ => 0 < lo₂ ∧ hi₂ < 1) (fun _ => hi₂ - lo₂ < 1) k₂)
    (hd₁ : Icc lo₁ hi₁ ⊆ familyDomain k₁) (hd₂ : Icc lo₂ hi₂ ⊆ familyDomain k₂)
    (heq : ∀ y, ∀ τ ∈ familyDomain y, (k₁ = y → ¬ InWindow y lo₁ hi₁ τ) →
      (k₂ = y → ¬ InWindow y lo₂ hi₂ τ) → T'.curve y τ = T.curve y τ)
    (hnone : ∀ τ ∈ Icc lo₁ hi₁, ∀ τ' ∈ Icc lo₂ hi₂, proj (T.curve k₁ τ) ≠ proj (T.curve k₂ τ'))
    {τa τb τa' τb' : ℝ} (ha : τa ∈ Ioo lo₁ hi₁) (hb : τb ∈ Ioo lo₂ hi₂)
    (ha' : τa' ∈ Ioo lo₁ hi₁) (hb' : τb' ∈ Ioo lo₂ hi₂) (hlt : τa < τa')
    (hab : proj (T'.curve k₁ τa) = proj (T'.curve k₂ τb))
    (hab' : proj (T'.curve k₁ τa') = proj (T'.curve k₂ τb'))
    (honly : ∀ τ ∈ Icc lo₁ hi₁, ∀ τ' ∈ Icc lo₂ hi₂,
      proj (T'.curve k₁ τ) = proj (T'.curve k₂ τ') → (τ = τa ∧ τ' = τb) ∨ (τ = τa' ∧ τ' = τb'))
    (hdet : det2 (proj (deriv (T'.curve k₁) τa)) (proj (deriv (T'.curve k₂) τb)) *
      det2 (proj (deriv (T'.curve k₁) τa')) (proj (deriv (T'.curve k₂) τb')) < 0) :
    IsBigonChange T T' ![k₁, k₂] ![lo₁, lo₂] ![hi₁, hi₂] ![τa, τa'] ![τb, τb'] where
  base := by
    refine hT.isLocalChange hT' hw hh hg hg' hmem₁ hmem₂ hd₁ hd₂ heq
      (fun σ₁ hσ₁ σ₂ hσ₂ h => absurd h (hnone σ₁ hσ₁ σ₂ hσ₂)) fun σ₁ hσ₁ σ₂ hσ₂ h => ?_
    rcases honly σ₁ hσ₁ σ₂ hσ₂ h with ⟨h1, -⟩ | ⟨h1, -⟩
    · rw [h1]
      exact hT'.mem_openRect₁ τa ha
    · rw [h1]
      exact hT'.mem_openRect₁ τa' ha'
  injOn := by
    rw [Fin.forall_fin_two]
    exact ⟨hT.injOn₁, hT.injOn₂⟩
  disjoint := hnone
  injOn' := by
    rw [Fin.forall_fin_two]
    exact ⟨hT'.injOn₁, hT'.injOn₂⟩
  mem₀ := by
    rw [Fin.forall_fin_two]
    exact ⟨ha, ha'⟩
  mem₁ := by
    rw [Fin.forall_fin_two]
    exact ⟨hb, hb'⟩
  lt := hlt
  proj_eq := by
    rw [Fin.forall_fin_two]
    exact ⟨hab, hab'⟩
  unique := by
    intro s hs t ht h
    rcases honly s hs t ht h with h1 | h1
    · exact ⟨0, h1⟩
    · exact ⟨1, h1⟩
  front := by
    rw [Fin.forall_fin_two]
    exact ⟨hT'.front τa (Ioo_subset_Icc_self ha) τb (Ioo_subset_Icc_self hb),
      hT'.front τa' (Ioo_subset_Icc_self ha') τb' (Ioo_subset_Icc_self hb')⟩
  det_mul_neg := hdet

/-- Two tangles with two strands over a rectangle, on the same intervals of parameters, that are
the same parametrised curves outside the open intervals: if the strands of the first do not cross
and those of the second cross exactly twice, inside the rectangle, with opposite orientations,
then the second tangle is the first with the first strand pushed over the second. -/
theorem exists_isBigonChange
    (hT : IsTwoStrands T ra rb (T.curve k₁) lo₁ hi₁ (T.curve k₂) lo₂ hi₂)
    (hT' : IsTwoStrands T' ra rb (T'.curve k₁) lo₁ hi₁ (T'.curve k₂) lo₂ hi₂)
    (hw : T'.width = T.width) (hh : T'.height = T.height) (hg : T.HasGenericProjection)
    (hg' : T'.HasGenericProjection)
    (hmem₁ : Sum.elim (fun _ => 0 < lo₁ ∧ hi₁ < 1) (fun _ => hi₁ - lo₁ < 1) k₁)
    (hmem₂ : Sum.elim (fun _ => 0 < lo₂ ∧ hi₂ < 1) (fun _ => hi₂ - lo₂ < 1) k₂)
    (hd₁ : Icc lo₁ hi₁ ⊆ familyDomain k₁) (hd₂ : Icc lo₂ hi₂ ⊆ familyDomain k₂)
    (heq : ∀ y, ∀ τ ∈ familyDomain y, (k₁ = y → ¬ InWindow y lo₁ hi₁ τ) →
      (k₂ = y → ¬ InWindow y lo₂ hi₂ τ) → T'.curve y τ = T.curve y τ)
    (hnone : ∀ τ ∈ Icc lo₁ hi₁, ∀ τ' ∈ Icc lo₂ hi₂, proj (T.curve k₁ τ) ≠ proj (T.curve k₂ τ'))
    {τa τb τa' τb' : ℝ} (ha : τa ∈ Ioo lo₁ hi₁) (hb : τb ∈ Ioo lo₂ hi₂)
    (ha' : τa' ∈ Ioo lo₁ hi₁) (hb' : τb' ∈ Ioo lo₂ hi₂)
    (hab : proj (T'.curve k₁ τa) = proj (T'.curve k₂ τb))
    (hab' : proj (T'.curve k₁ τa') = proj (T'.curve k₂ τb'))
    (honly : ∀ τ ∈ Icc lo₁ hi₁, ∀ τ' ∈ Icc lo₂ hi₂,
      proj (T'.curve k₁ τ) = proj (T'.curve k₂ τ') → (τ = τa ∧ τ' = τb) ∨ (τ = τa' ∧ τ' = τb'))
    (hdet : det2 (proj (deriv (T'.curve k₁) τa)) (proj (deriv (T'.curve k₂) τb)) *
      det2 (proj (deriv (T'.curve k₁) τa')) (proj (deriv (T'.curve k₂) τb')) < 0) :
    ∃ x lo hi σ τ, IsBigonChange T T' x lo hi σ τ := by
  have hne : τa ≠ τa' := by
    intro h
    have h1 : τb = τb' := hT'.injOn₂ (Ioo_subset_Icc_self hb) (Ioo_subset_Icc_self hb') (by
      show proj (T'.curve k₂ τb) = proj (T'.curve k₂ τb')
      rw [← hab, ← hab', h])
    rw [← h, ← h1] at hdet
    exact absurd hdet (not_lt.2 (mul_self_nonneg _))
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact ⟨_, _, _, _, _, hT.isBigonChange_of_lt hT' hw hh hg hg' hmem₁ hmem₂ hd₁ hd₂ heq hnone
      ha hb ha' hb' hlt hab hab' honly hdet⟩
  · exact ⟨_, _, _, _, _, hT.isBigonChange_of_lt hT' hw hh hg hg' hmem₁ hmem₂ hd₁ hd₂ heq hnone
      ha' hb' ha hb hlt hab' hab (fun τ hτ τ' hτ' h => (honly τ hτ τ' hτ' h).symm)
      (by rwa [mul_comm])⟩

end IsTwoStrands

/-! ### The tangency count on closed windows, with orientations -/

section Tangency

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : E →L[ℝ] E →L[ℝ] ℝ}
  {γ₁ γ₂ : ℝ → ℝ → E}

/-- The common points of two moving plane curves near a nondegenerate tangency, counted on closed
windows of parameters, as in `TangleB.EventBigon.exists_tangency_window`, with the orientations
of the two common points: the areas spanned by the velocities at the two points have opposite
signs. -/
theorem exists_tangency_window_area (hA : IsAreaForm A)
    (hγ₁ : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ₁ p.1 p.2)
    (hγ₂ : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ₂ p.1 p.2) {s₀ t₁ t₂ : ℝ}
    (h0 : γ₁ s₀ t₁ = γ₂ s₀ t₂) (hv₁ : deriv (γ₁ s₀) t₁ ≠ 0)
    (htan : A (deriv (γ₁ s₀) t₁) (deriv (γ₂ s₀) t₂) = 0)
    (hnd : Function.Injective (fderiv ℝ (tangencyMap A γ₁ γ₂) (s₀, t₁, t₂))) :
    ∃ κ : ℝ, κ ≠ 0 ∧ ∀ w₀ > 0, ∃ w, 0 < w ∧ w ≤ w₀ ∧
      (∀ τ τ', |τ - t₁| ≤ w → |τ' - t₂| ≤ w → γ₁ s₀ τ = γ₂ s₀ τ' → τ = t₁ ∧ τ' = t₂) ∧
      ∀ᶠ s in 𝓝 s₀,
        (κ * (s - s₀) < 0 → ∀ τ τ', |τ - t₁| ≤ w → |τ' - t₂| ≤ w → γ₁ s τ ≠ γ₂ s τ') ∧
        (0 < κ * (s - s₀) → ∃ a b a' b' : ℝ, |a - t₁| ≤ w ∧ |b - t₂| ≤ w ∧ |a' - t₁| ≤ w ∧
          |b' - t₂| ≤ w ∧ γ₁ s a = γ₂ s b ∧ γ₁ s a' = γ₂ s b' ∧
          A (deriv (γ₁ s) a) (deriv (γ₂ s) b) * A (deriv (γ₁ s) a') (deriv (γ₂ s) b') < 0 ∧
          ∀ τ τ', |τ - t₁| ≤ w → |τ' - t₂| ≤ w → γ₁ s τ = γ₂ s τ' →
            (τ = a ∧ τ' = b) ∨ (τ = a' ∧ τ' = b')) := by
  obtain ⟨κ, hκ, H⟩ := exists_tangency hA hγ₁ hγ₂ h0 hv₁ htan hnd
  refine ⟨κ, hκ, fun w₀ hw₀ => ?_⟩
  obtain ⟨δ₁, hδ₁, hδ₁w, ε₁, hε₁, hi₁, hii₁, hiii₁⟩ := H w₀ hw₀
  obtain ⟨δ₂, hδ₂, hδ₂', ε₂, hε₂, -, -, hiii₂⟩ := H (δ₁ / 2) (half_pos hδ₁)
  refine ⟨δ₁ / 2, half_pos hδ₁, by linarith, fun τ τ' hτ hτ' h =>
    hi₁ τ τ' (by linarith) (by linarith) h, ?_⟩
  filter_upwards [Metric.ball_mem_nhds s₀ hε₁, Metric.ball_mem_nhds s₀ hε₂] with s hs1 hs2
  rw [Metric.mem_ball, Real.dist_eq] at hs1 hs2
  refine ⟨fun hneg τ τ' hτ hτ' => hii₁ s hs1 hneg τ τ' (by linarith) (by linarith), fun hpos => ?_⟩
  obtain ⟨a, b, a', b', ha, hb, ha', hb', hab, hab', hdp, hdn, -⟩ := hiii₂ s hs2 hpos
  obtain ⟨p, q, p', q', -, -, -, -, -, -, -, -, hall⟩ := hiii₁ s hs1 hpos
  have hne : a ≠ a' ∨ b ≠ b' := by
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    rw [hcon.1, hcon.2] at hdp
    exact lt_asymm hdp hdn
  refine ⟨a, b, a', b', by linarith, by linarith, by linarith, by linarith, hab, hab',
    mul_neg_of_pos_of_neg hdp hdn, fun τ τ' hτ hτ' h => ?_⟩
  have h1 := hall a b (by linarith) (by linarith) hab
  have h2 := hall a' b' (by linarith) (by linarith) hab'
  have h3 := hall τ τ' (by linarith) (by linarith) h
  rcases h1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases h2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
  · rcases hne with h' | h'
    · exact absurd (h1a.trans h2a.symm) h'
    · exact absurd (h1b.trans h2b.symm) h'
  · rcases h3 with ⟨h3a, h3b⟩ | ⟨h3a, h3b⟩
    · exact Or.inl ⟨h3a.trans h1a.symm, h3b.trans h1b.symm⟩
    · exact Or.inr ⟨h3a.trans h2a.symm, h3b.trans h2b.symm⟩
  · rcases h3 with ⟨h3a, h3b⟩ | ⟨h3a, h3b⟩
    · exact Or.inr ⟨h3a.trans h2a.symm, h3b.trans h2b.symm⟩
    · exact Or.inl ⟨h3a.trans h1a.symm, h3b.trans h1b.symm⟩
  · rcases hne with h' | h'
    · exact absurd (h1a.trans h2a.symm) h'
    · exact absurd (h1b.trans h2b.symm) h'

end Tangency

/-! ### Passing the event -/

section Family

variable {F : ℝ → TangleB a c}

/-- A parameter of the window whose point at time `e` projects close to the centre of the
rectangle lies inside the interval on which the branch crosses the rectangle. -/
theorem mem_Ioo_of_dist_lt {e : ℝ} {x₀ : ℝ × ℝ} {b : Bool} {ρ : ℝ} (hρ : 0 < ρ) {s : ℝ}
    {k : Fin a ⊕ Fin c} {τ lo hi τm τp : ℝ}
    (hcc : CrossesCleanly (projCurve F k s) (x₀ - bandSize b (3 * ρ))
      (x₀ + bandSize b (3 * ρ)) lo hi τm τp)
    (hτ : τ ∈ Icc lo hi) (hclose : dist (familyCurve F k s τ) (familyCurve F k e τ) < ρ / 2)
    (hd : dist (projCurve F k e τ) x₀ < ρ / 2) : τ ∈ Ioo τm τp := by
  have hmem : projCurve F k s τ ∈
      openRect (x₀ - bandSize b (3 * ρ)) (x₀ + bandSize b (3 * ρ)) := by
    refine ball_subset_openRect_band b x₀ (by positivity) ?_
    rw [Metric.mem_ball]
    have h2 : dist (projCurve F k s τ) (projCurve F k e τ) < ρ / 2 :=
      lt_of_le_of_lt (dist_proj_le _ _) hclose
    have h3 := dist_triangle (projCurve F k s τ) (projCurve F k e τ) x₀
    linarith
  have hI := (hcc.mem_rect_iff τ hτ).1 (openRect_subset_rect _ _ hmem)
  refine ⟨lt_of_le_of_ne hI.1 ?_, lt_of_le_of_ne hI.2 ?_⟩
  · rintro rfl
    exact hcc.notMem_lo hmem
  · rintro rfl
    exact hcc.notMem_hi hmem

/-- At a parameter whose point at time `e` projects into the ball on which the cut-off function
is `1`, the projected velocity of a hybrid is that of the member at the second time of the
hybrid. -/
theorem proj_deriv_curve_of_isHybrid (hF : IsSmoothFamily F) {e : ℝ} {χ : ℝ × ℝ → ℝ}
    {x₀ : ℝ × ℝ} {ρ : ℝ} (hχ1 : ∀ x ∈ Metric.closedBall x₀ ρ, χ x = 1) {p : ℝ × ℝ}
    {H : TangleB a c} (hH : IsHybrid F e χ p H) {k : Fin a ⊕ Fin c} {τ : ℝ}
    (hd : dist (projCurve F k e τ) x₀ < ρ) :
    proj (deriv (H.curve k) τ) = deriv (projCurve F k p.2) τ := by
  rw [hH.curve_eq k, deriv_projCurve]
  congr 1
  apply Filter.EventuallyEq.deriv_eq
  have hc : Continuous fun τ' : ℝ => projCurve F k e τ' :=
    (hF.contDiff_projCurve k).continuous.comp (continuous_const.prodMk continuous_id)
  filter_upwards [hc.continuousAt.eventually
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball.2 hd))] with τ' hτ'
  have h1 : χ (projCurve F k e τ') = 1 := hχ1 _ (Metric.ball_subset_closedBall hτ')
  simp [hybridCurve, hybridTime, h1]

/-- Passing a tangency event at which the first branch is in front of the second one: of the
member of the family shortly before the event and the hybrid shortly after it, one is the other
with the first branch pushed over the second. -/
theorem exists_isBigonChange_of_lt (hF : IsSmoothFamily F) {e : ℝ} {k₁ k₂ : Fin a ⊕ Fin c}
    {t₁ t₂ : ℝ} (h : IsTangencyEvent F e k₁ t₁ k₂ t₂)
    (hx : projCurve F k₁ e t₁ ∈ Ioo 0 (F e).width ×ˢ Ioo 0 (F e).height)
    (hlt : (familyCurve F k₁ e t₁).2.1 < (familyCurve F k₂ e t₂).2.1) :
    ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∀ χ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ χ →
      (∀ x ∈ Metric.closedBall (projCurve F k₁ e t₁) ρ, χ x = 1) →
      (∀ x, x ∉ Metric.ball (projCurve F k₁ e t₁) (2 * ρ) → χ x = 0) →
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) →
      ∃ δ > 0, ∀ s t, e - δ < s → s < e → e < t → t < e + δ →
        (F s).HasGenericProjection → ∀ H : TangleB a c, IsHybrid F e χ (s, t) H →
          H.HasGenericProjection →
          ∃ x lo hi σ τ, IsBigonChange (F s) H x lo hi σ τ ∨ IsBigonChange H (F s) x lo hi σ τ := by
  -- the direction of the rectangle and the clean crossings of the two branches
  obtain ⟨b, ⟨hv₁, hdom₁⟩, hv₂, hdom₂⟩ :=
    exists_dominant_coord h.deriv_ne_zero₁ h.deriv_ne_zero₂ h.det_eq_zero
  obtain ⟨wa, hwa, m₁, hm₁, hder₁, hcross₁⟩ := exists_crossesCleanly hF e k₁ t₁ hv₁ hdom₁
  obtain ⟨wb, hwb, m₂, hm₂, hder₂, hcross₂⟩ := exists_crossesCleanly hF e k₂ t₂ hv₂ hdom₂
  rw [← h.proj_eq] at hcross₂
  -- the depths of the two branches
  obtain ⟨wc, hwc, hdepth₁⟩ := exists_window_depth_lt hF e k₁ t₁
    (show (familyCurve F k₁ e t₁).2.1 <
      ((familyCurve F k₁ e t₁).2.1 + (familyCurve F k₂ e t₂).2.1) / 2 by linarith)
  obtain ⟨wd, hwd, hdepth₂⟩ := exists_window_lt_depth hF e k₂ t₂
    (show ((familyCurve F k₁ e t₁).2.1 + (familyCurve F k₂ e t₂).2.1) / 2 <
      (familyCurve F k₂ e t₂).2.1 by linarith)
  -- the windows of parameters
  obtain ⟨we, hwe, hdomain₁⟩ := exists_window_subset_Ioo F h.mem₁ hx
  obtain ⟨wf, hwf, hdomain₂⟩ := exists_window_subset_Ioo F h.mem₂ (h.proj_eq ▸ hx)
  -- the normal form of the tangency
  obtain ⟨κ, hκ, htan⟩ := exists_tangency_window_area isAreaForm_det2L
    (hF.contDiff_projCurve k₁) (hF.contDiff_projCurve k₂) h.proj_eq h.deriv_ne_zero₁
    (by rw [det2L_apply]; exact h.det_eq_zero) h.injective_fderiv
  obtain ⟨w, hw, hww₀, huniq, hcount⟩ :=
    htan (min (min (min wa wb) (min (min wc wd) (min we wf))) (1 / 4))
      (lt_min (lt_min (lt_min hwa hwb) (lt_min (lt_min hwc hwd) (lt_min hwe hwf)))
        (by norm_num))
  have hww₁ : w ≤ min (min wa wb) (min (min wc wd) (min we wf)) := hww₀.trans (min_le_left _ _)
  have hw4 : w ≤ 1 / 4 := hww₀.trans (min_le_right _ _)
  have hwwa : w ≤ wa := hww₁.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hwwb : w ≤ wb := hww₁.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hwwc : w ≤ wc :=
    hww₁.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hwwd : w ≤ wd :=
    hww₁.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hwwe : w ≤ we :=
    hww₁.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hwwf : w ≤ wf :=
    hww₁.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hwin : ∀ {t₀ τ : ℝ}, |τ - t₀| ≤ w → τ ∈ Icc (t₀ - w) (t₀ + w) := fun hτ =>
    ⟨by linarith [(abs_le.1 hτ).1], by linarith [(abs_le.1 hτ).2]⟩
  have hdm₁ : ∀ τ, |τ - t₁| ≤ w → k₁.isLeft = true → τ ∈ Ioo (0 : ℝ) 1 := fun τ hτ =>
    hdomain₁ τ (hτ.trans hwwe)
  have hdm₂ : ∀ τ, |τ - t₂| ≤ w → k₂.isLeft = true → τ ∈ Ioo (0 : ℝ) 1 := fun τ hτ =>
    hdomain₂ τ (hτ.trans hwwf)
  have hdomW : ∀ {k : Fin a ⊕ Fin c} {t₀ : ℝ},
      (∀ τ, |τ - t₀| ≤ w → k.isLeft = true → τ ∈ Ioo (0 : ℝ) 1) →
      ∀ τ, |τ - t₀| ≤ w → τ ∈ familyDomain k := by
    intro k t₀ hd τ hτ
    cases k with
    | inl i => exact Ioo_subset_Icc_self (hd τ hτ rfl)
    | inr j => exact mem_univ _
  have hD₁ := hdomW hdm₁
  have hD₂ := hdomW hdm₂
  -- localisation and the strip
  obtain ⟨r₁, hr₁, hloc⟩ := exists_eventually_window hF h hw
  obtain ⟨ε₀, hε₀, hstrip⟩ := Metric.isOpen_iff.1 (isOpen_Ioo.prod isOpen_Ioo) _ hx
  refine ⟨min (min (r₁ / 6) (ε₀ / 7)) (min (m₁ * w / 3) (m₂ * w / 3)),
    lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity)), ?_⟩
  intro ρ hρ hρρ₀ χ hχ hχ1 hχ0 hχ01
  have hρ1 : 6 * ρ ≤ r₁ := by
    have := hρρ₀.trans ((min_le_left _ _).trans (min_le_left _ _))
    linarith
  have hρ3 : 3 * ρ ≤ m₁ * w := by
    have := hρρ₀.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hρ4 : 3 * ρ ≤ m₂ * w := by
    have := hρρ₀.trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  have h3ρ : 0 < 3 * ρ := by positivity
  -- pairs of points of the two branches far from the tangency
  obtain ⟨μ, hμ, hfar⟩ := exists_le_dist_of_far hF hρ rfl h.proj_eq.symm huniq
  -- what holds for all times close to the event time
  have hcl := eventually_dist_familyCurve_lt hF e (lt_min (half_pos hρ) (half_pos hμ))
  have hcr₁ := hcross₁ w hw hwwa (3 * ρ) h3ρ hρ3
  have hcr₂ := hcross₂ w hw hwwb (3 * ρ) h3ρ hρ4
  obtain ⟨δ₁, hδ₁, hU⟩ := Metric.eventually_nhds_iff.1
    (hcl.and (hloc.and (hcr₁.and (hcr₂.and (hdepth₁.and (hdepth₂.and hcount))))))
  obtain ⟨δ₂, hδ₂, hP⟩ := Metric.eventually_nhds_iff.1
    ((eventually_injOn_hybridCurve hF e k₁ t₁ b hm₁ hder₁ hχ hχ01).and
      (eventually_injOn_hybridCurve hF e k₂ t₂ b hm₂ hder₂ hχ hχ01))
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  intro s t hs1 hs2 ht1 ht2 hgenS H hH hgenH
  have hδle₁ : min δ₁ δ₂ ≤ δ₁ := min_le_left _ _
  have hδle₂ : min δ₁ δ₂ ≤ δ₂ := min_le_right _ _
  have hsI : s ∈ Ioo (e - min δ₁ δ₂) (e + min δ₁ δ₂) := ⟨hs1, by linarith⟩
  have htI : t ∈ Ioo (e - min δ₁ δ₂) (e + min δ₁ δ₂) := ⟨by linarith, ht2⟩
  have hUu : ∀ u ∈ Ioo (e - min δ₁ δ₂) (e + min δ₁ δ₂), dist u e < δ₁ := by
    intro u hu
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hPp : ∀ u ∈ Ioo (e - min δ₁ δ₂) (e + min δ₁ δ₂),
      ∀ u' ∈ Ioo (e - min δ₁ δ₂) (e + min δ₁ δ₂), dist (u, u') (e, e) < δ₂ := by
    intro u hu u' hu'
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
    exact ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩, ⟨by linarith [hu'.1], by linarith [hu'.2]⟩⟩
  have hclose : ∀ u ∈ Ioo (e - min δ₁ δ₂) (e + min δ₁ δ₂), ∀ k τ, τ ∈ familyDomain k →
      dist (familyCurve F k u τ) (familyCurve F k e τ) < ρ / 2 := fun u hu k τ hτ =>
    lt_of_lt_of_le ((hU (hUu u hu)).1 k τ hτ) (min_le_left _ _)
  have hclose' : ∀ u ∈ Ioo (e - min δ₁ δ₂) (e + min δ₁ δ₂), ∀ k τ, τ ∈ familyDomain k →
      dist (familyCurve F k u τ) (familyCurve F k e τ) < μ / 2 := fun u hu k τ hτ =>
    lt_of_lt_of_le ((hU (hUu u hu)).1 k τ hτ) (min_le_right _ _)
  have hlocU : ∀ u ∈ Ioo (e - min δ₁ δ₂) (e + min δ₁ δ₂), ∀ k, ∀ τ ∈ Icc (0 : ℝ) 1,
      dist (projCurve F k u τ) (projCurve F k₁ e t₁) ≤ 6 * ρ →
        ∃ n : ℤ, (k = k₁ ∧ |τ - n - t₁| < w) ∨ (k = k₂ ∧ |τ - n - t₂| < w) :=
    fun u hu k τ hτ hd => (hU (hUu u hu)).2.1 k τ hτ (hd.trans hρ1)
  obtain ⟨τm₁, τp₁, hcc₁⟩ := (hU (hUu s hsI)).2.2.1
  obtain ⟨τm₂, τp₂, hcc₂⟩ := (hU (hUu s hsI)).2.2.2.1
  have hy₁ : ∀ u ∈ Ioo (e - min δ₁ δ₂) (e + min δ₁ δ₂), ∀ τ, |τ - t₁| ≤ w →
      (familyCurve F k₁ u τ).2.1 <
        ((familyCurve F k₁ e t₁).2.1 + (familyCurve F k₂ e t₂).2.1) / 2 :=
    fun u hu τ hτ => (hU (hUu u hu)).2.2.2.2.1 τ (hτ.trans hwwc)
  have hy₂ : ∀ u ∈ Ioo (e - min δ₁ δ₂) (e + min δ₁ δ₂), ∀ τ, |τ - t₂| ≤ w →
      ((familyCurve F k₁ e t₁).2.1 + (familyCurve F k₂ e t₂).2.1) / 2 <
        (familyCurve F k₂ u τ).2.1 :=
    fun u hu τ hτ => (hU (hUu u hu)).2.2.2.2.2.1 τ (hτ.trans hwwd)
  have hinjW : ∀ t' ∈ Ioo (e - min δ₁ δ₂) (e + min δ₁ δ₂),
      InjOn (fun τ => coordL b (proj (hybridCurve F e χ k₁ (s, t') τ)))
        (Icc (t₁ - w) (t₁ + w)) ∧
      InjOn (fun τ => coordL b (proj (hybridCurve F e χ k₂ (s, t') τ)))
        (Icc (t₂ - w) (t₂ + w)) := by
    intro t' ht'
    obtain ⟨h1, h2⟩ := hP (hPp s hsI t' ht')
    exact ⟨h1.mono (Icc_subset_Icc (by linarith) (by linarith)),
      h2.mono (Icc_subset_Icc (by linarith) (by linarith))⟩
  -- both tangles are hybrids, and hybrids consist of two strands over the rectangle
  have two : ∀ t' ∈ Ioo (e - min δ₁ δ₂) (e + min δ₁ δ₂), ∀ T' : TangleB a c,
      IsHybrid F e χ (s, t') T' →
      IsTwoStrands T' (projCurve F k₁ e t₁ - bandSize b (3 * ρ))
        (projCurve F k₁ e t₁ + bandSize b (3 * ρ))
        (T'.curve k₁) τm₁ τp₁ (T'.curve k₂) τm₂ τp₂ := by
    intro t' ht' T' hT'
    rw [hT'.curve_eq k₁, hT'.curve_eq k₂]
    exact isTwoStrands_of_isHybrid hF hχ hρ hχ0 hχ01 hclose hlocU hdm₁ hdm₂ hy₁
      hy₂ hsI ht' hcc₁ hcc₂ (hinjW t' ht').1 (hinjW t' ht').2 hT'
  -- common points of the projections of the strands
  have pairs : ∀ t' ∈ Ioo (e - min δ₁ δ₂) (e + min δ₁ δ₂), ∀ τ τ', |τ - t₁| ≤ w →
      |τ' - t₂| ≤ w →
      (proj (hybridCurve F e χ k₁ (s, t') τ) = proj (hybridCurve F e χ k₂ (s, t') τ') ↔
        projCurve F k₁ t' τ = projCurve F k₂ t' τ') := fun t' ht' τ τ' hτ hτ' =>
    proj_hybridCurve_eq_iff hρ hχ1 hχ01 hfar hclose' hsI ht' hτ hτ' (hD₁ τ hτ) (hD₂ τ' hτ')
  have near : ∀ t' ∈ Ioo (e - min δ₁ δ₂) (e + min δ₁ δ₂), ∀ τ τ', |τ - t₁| ≤ w →
      |τ' - t₂| ≤ w → projCurve F k₁ t' τ = projCurve F k₂ t' τ' →
      dist (projCurve F k₁ e τ) (projCurve F k₁ e t₁) < ρ / 2 ∧
        dist (projCurve F k₂ e τ') (projCurve F k₁ e t₁) < ρ / 2 :=
    fun t' ht' τ τ' hτ hτ' heq =>
      dist_lt_of_projCurve_eq hfar hclose' ht' ht' hτ hτ' (hD₁ τ hτ) (hD₂ τ' hτ') heq
  have inIoo : ∀ t' ∈ Ioo (e - min δ₁ δ₂) (e + min δ₁ δ₂), ∀ τ τ', |τ - t₁| ≤ w →
      |τ' - t₂| ≤ w → projCurve F k₁ t' τ = projCurve F k₂ t' τ' →
      τ ∈ Ioo τm₁ τp₁ ∧ τ' ∈ Ioo τm₂ τp₂ := by
    intro t' ht' τ τ' hτ hτ' heq
    obtain ⟨h1, h2⟩ := near t' ht' τ τ' hτ hτ' heq
    exact ⟨mem_Ioo_of_dist_lt hρ hcc₁ (hwin hτ) (hclose s hsI k₁ τ (hD₁ τ hτ)) h1,
      mem_Ioo_of_dist_lt hρ hcc₂ (hwin hτ') (hclose s hsI k₂ τ' (hD₂ τ' hτ')) h2⟩
  have hwin₁ : ∀ τ ∈ Icc τm₁ τp₁, |τ - t₁| ≤ w := fun τ hτ =>
    abs_le.2 ⟨by linarith [hτ.1, hcc₁.lo_lt], by linarith [hτ.2, hcc₁.lt_hi]⟩
  have hwin₂ : ∀ τ ∈ Icc τm₂ τp₂, |τ - t₂| ≤ w := fun τ hτ =>
    abs_le.2 ⟨by linarith [hτ.1, hcc₂.lo_lt], by linarith [hτ.2, hcc₂.lt_hi]⟩
  have hdI₁ : Icc τm₁ τp₁ ⊆ familyDomain k₁ := fun τ hτ => hD₁ τ (hwin₁ τ hτ)
  have hdI₂ : Icc τm₂ τp₂ ⊆ familyDomain k₂ := fun τ hτ => hD₂ τ (hwin₂ τ hτ)
  have hmem₁ := window_mem_of_subset_familyDomain (k := k₁) (by linarith)
    (fun τ hτ => hD₁ τ (abs_le.2 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)) hcc₁.lo_lt
    hcc₁.lt_hi (by linarith [hcc₁.lo_lt, hcc₁.lt_hi])
  have hmem₂ := window_mem_of_subset_familyDomain (k := k₂) (by linarith)
    (fun τ hτ => hD₂ τ (abs_le.2 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)) hcc₂.lo_lt
    hcc₂.lt_hi (by linarith [hcc₂.lo_lt, hcc₂.lt_hi])
  -- outside the two intervals every hybrid is the member at the first time
  have hHs : IsHybrid F e χ (s, s) (F s) := isHybrid_diag hF e χ s
  have hFs := two s hsI (F s) hHs
  have hsame : ∀ t' ∈ Ioo (e - min δ₁ δ₂) (e + min δ₁ δ₂), ∀ T' : TangleB a c,
      IsHybrid F e χ (s, t') T' → ∀ y, ∀ τ ∈ familyDomain y,
      (k₁ = y → ¬ InWindow y τm₁ τp₁ τ) → (k₂ = y → ¬ InWindow y τm₂ τp₂ τ) →
      T'.curve y τ = familyCurve F y s τ := by
    intro t' ht' T' hT' y τ hτ hw₁ hw₂
    have h0 : χ (projCurve F y e τ) = 0 := by
      by_contra hne
      have h1 := projCurve_mem_openRect_of_ne_zero b hρ hχ0 (hclose s hsI y τ hτ) hne
      have h2 : projCurve F y s τ = proj ((F s).curve y τ) := by
        cases y <;> rfl
      rw [h2] at h1
      exact (hFs.exists_curve_eq_of_mem_rect hdI₁ hdI₂ hτ hw₁ hw₂
        (openRect_subset_rect _ _ h1)).2 h1
    rw [hT'.curve_eq y]
    simp [hybridCurve, hybridTime, h0]
  -- a pair of crossings appears between a time without common points and a time with two
  have change : ∀ u ∈ Ioo (e - min δ₁ δ₂) (e + min δ₁ δ₂),
      ∀ u' ∈ Ioo (e - min δ₁ δ₂) (e + min δ₁ δ₂), ∀ T T' : TangleB a c,
      IsHybrid F e χ (s, u) T → IsHybrid F e χ (s, u') T' → T.HasGenericProjection →
      T'.HasGenericProjection → κ * (u - e) < 0 → 0 < κ * (u' - e) →
      ∃ x lo hi σ τ, IsBigonChange T T' x lo hi σ τ := by
    intro u hu u' hu' T T' hT hT' hgT hgT' hneg hpos
    have hnone := (hU (hUu u hu)).2.2.2.2.2.2.1 hneg
    obtain ⟨a₀, b₀, a₀', b₀', ha, hb, ha', hb', hab, hab', hdet, honly⟩ :=
      (hU (hUu u' hu')).2.2.2.2.2.2.2 hpos
    obtain ⟨haI, hbI⟩ := inIoo u' hu' a₀ b₀ ha hb hab
    obtain ⟨haI', hbI'⟩ := inIoo u' hu' a₀' b₀' ha' hb' hab'
    obtain ⟨hna, hnb⟩ := near u' hu' a₀ b₀ ha hb hab
    obtain ⟨hna', hnb'⟩ := near u' hu' a₀' b₀' ha' hb' hab'
    have hc₁ := hT.curve_eq k₁
    have hc₂ := hT.curve_eq k₂
    have hc₁' := hT'.curve_eq k₁
    have hc₂' := hT'.curve_eq k₂
    have hpd : ∀ (k : Fin a ⊕ Fin c) (τ : ℝ),
        dist (projCurve F k e τ) (projCurve F k₁ e t₁) < ρ / 2 →
        proj (deriv (T'.curve k) τ) = deriv (projCurve F k u') τ := fun k τ hd =>
      proj_deriv_curve_of_isHybrid hF hχ1 hT' (hd.trans (by linarith))
    refine (two u hu T hT).exists_isBigonChange (two u' hu' T' hT') (hT'.1.trans hT.1.symm)
      (hT'.2.1.trans hT.2.1.symm) hgT hgT' hmem₁ hmem₂ hdI₁ hdI₂
      (fun y τ hτ hw₁ hw₂ => (hsame u' hu' T' hT' y τ hτ hw₁ hw₂).trans
        (hsame u hu T hT y τ hτ hw₁ hw₂).symm) ?_ haI hbI haI' hbI' ?_ ?_ ?_ ?_
    · intro τ hτ τ' hτ' heq
      rw [hc₁, hc₂] at heq
      exact hnone τ τ' (hwin₁ τ hτ) (hwin₂ τ' hτ')
        ((pairs u hu τ τ' (hwin₁ τ hτ) (hwin₂ τ' hτ')).1 heq)
    · rw [hc₁', hc₂']
      exact (pairs u' hu' a₀ b₀ ha hb).2 hab
    · rw [hc₁', hc₂']
      exact (pairs u' hu' a₀' b₀' ha' hb').2 hab'
    · intro τ hτ τ' hτ' heq
      rw [hc₁', hc₂'] at heq
      exact honly τ τ' (hwin₁ τ hτ) (hwin₂ τ' hτ')
        ((pairs u' hu' τ τ' (hwin₁ τ hτ) (hwin₂ τ' hτ')).1 heq)
    · rw [hpd k₁ a₀ hna, hpd k₂ b₀ hnb, hpd k₁ a₀' hna', hpd k₂ b₀' hnb', ← det2L_apply,
        ← det2L_apply]
      exact hdet
  rcases lt_or_gt_of_ne hκ with hκneg | hκpos
  · obtain ⟨x, lo, hi, σ, τ, hc⟩ := change t htI s hsI H (F s) hH hHs hgenH hgenS
      (mul_neg_of_neg_of_pos hκneg (by linarith)) (mul_pos_of_neg_of_neg hκneg (by linarith))
    exact ⟨x, lo, hi, σ, τ, Or.inr hc⟩
  · obtain ⟨x, lo, hi, σ, τ, hc⟩ := change s hsI t htI (F s) H hHs hH hgenS hgenH
      (mul_neg_of_pos_of_neg hκpos (by linarith)) (mul_pos hκpos (by linarith))
    exact ⟨x, lo, hi, σ, τ, Or.inl hc⟩

end Family

end TangleB.EventBigon

namespace TangleB

variable {k l : ℕ}

open EventBigon in
/-- **Passing a tangency event pushes one strand over another.**  Let the family `F` have a
tangency event at the time `e`, over a point `x₀` of the open strip.  For every small radius `ρ`
and every cut-off function `χ` that is `1` on the closed ball of radius `ρ` round `x₀` and
vanishes outside the ball of radius `2 * ρ`, the member `F s` shortly before the event and the
hybrid that follows the family up to a time `t` shortly after the event near `x₀`, and only up to
the time `s` away from `x₀`, differ as parametrised tangles by a local change in two windows of
parameters: in one of the two tangles the windows do not cross, and in the other the window of
the branch in front crosses the other window exactly twice, with opposite orientations. -/
theorem IsTangencyEvent.exists_isBigonChange {F : ℝ → TangleB k l} (hF : IsSmoothFamily F)
    {e : ℝ} {c₁ c₂ : Fin k ⊕ Fin l} {t₁ t₂ : ℝ} (h : IsTangencyEvent F e c₁ t₁ c₂ t₂)
    (hx : projCurve F c₁ e t₁ ∈ Ioo 0 (F e).width ×ˢ Ioo 0 (F e).height) :
    ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∀ χ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ χ →
      (∀ x ∈ Metric.closedBall (projCurve F c₁ e t₁) ρ, χ x = 1) →
      (∀ x, x ∉ Metric.ball (projCurve F c₁ e t₁) (2 * ρ) → χ x = 0) →
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) →
      ∃ δ > 0, ∀ s t, e - δ < s → s < e → e < t → t < e + δ →
        (F s).HasGenericProjection → ∀ H : TangleB k l, IsHybrid F e χ (s, t) H →
          H.HasGenericProjection →
          ∃ x lo hi σ τ, IsBigonChange (F s) H x lo hi σ τ ∨ IsBigonChange H (F s) x lo hi σ τ := by
  rcases lt_trichotomy (familyCurve F c₁ e t₁).2.1 (familyCurve F c₂ e t₂).2.1 with
    hlt | heq | hgt
  · exact exists_isBigonChange_of_lt hF h hx hlt
  · exfalso
    have h1 : (projCurve F c₁ e t₁).1 = (projCurve F c₂ e t₂).1 := congrArg Prod.fst h.proj_eq
    have h2 : (projCurve F c₁ e t₁).2 = (projCurve F c₂ e t₂).2 := congrArg Prod.snd h.proj_eq
    exact h.ne (Prod.ext h1 (Prod.ext heq h2))
  · have hx' : projCurve F c₂ e t₂ ∈ Ioo 0 (F e).width ×ˢ Ioo 0 (F e).height := h.proj_eq ▸ hx
    have key := exists_isBigonChange_of_lt hF (isTangencyEvent_symm h) hx' hgt
    rw [← h.proj_eq] at key
    exact key

end TangleB
