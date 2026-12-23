import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.ErasureMatch
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.LocalMerge

/-!
# The edge that cuts off a small circle

Where one local state is another with a small circle cut off, the edge between their extensions is
the saddle that merges the small circle into the curve through it, or the one that splits it off.
-/

namespace Canon.UnorientedVirtualTangleDiagram

open Sum BarNatan BarNatan.Cobordism

variable {b : ℕ} {D : UnorientedVirtualTangleDiagram b} {O : Type} [Fintype O] [DecidableEq O]
  {o : O ↪ Fin D.numCrossings} {σ τ : Finset (Fin D.numCrossings)} {x₀ : D.Place}
  {φ : D.Place → D.Place}

namespace LocalMatch

/-- A local state matches itself. -/
def refl (hτ : ∀ i, o i ∉ τ) : LocalMatch D D o o τ τ Empty where
  outer := hτ
  outer' := hτ
  outerRel_eq := rfl
  circles := (Equiv.sumEmpty _ _).symm

theorem circleEquiv₀_refl (hD : D.IsPlanar) (hτ : ∀ i, o i ∉ τ) (B : Finset O) :
    (LocalMatch.refl hτ).circleEquiv₀ hD hD B = Equiv.refl _ := by
  ext c
  obtain ⟨q, rfl⟩ := (circleMap_bijective hD hτ (rfl : D.outerRel o τ = _) B).2 c
  rcases q with q | z
  · exact (LocalMatch.refl hτ).circleEquiv₀_outer hD hD B q
  · refine ((LocalMatch.refl hτ).circleEquiv₀_local hD hD B z).trans ?_
    simp [LocalMatch.refl]

theorem relabel₀_refl (hD : D.IsPlanar) (hτ : ∀ i, o i ∉ τ) (B : Finset O) :
    (LocalMatch.refl hτ).relabel₀ hD hD B = Cobordism.id _ := by
  refine Cobordism.ext ?_
  show (idComponents _).map
    (ComponentData.map (atomMap id ((LocalMatch.refl hτ).circleEquiv₀ hD hD B)
    id)) = idComponents _
  rw [circleEquiv₀_refl]
  conv_rhs => rw [← Multiset.map_id' (idComponents _)]
  exact Multiset.map_congr rfl fun p _ => ComponentData.ext (by simp [atomMap]) rfl rfl

theorem curveAt_refl (hD : D.IsPlanar) (hτ : ∀ i, o i ∉ τ) (B : Finset O) (y : D.Place) :
    (LocalMatch.refl hτ).curveAt hD hD B y = stateAtom hD (D.joinState o τ B) y := by
  rw [curveAt, circleEquiv₀_refl]
  simp

end LocalMatch

namespace IsCut

variable (h : IsCut o σ τ x₀ φ)

include h

omit [DecidableEq O] in
/-- The small circle runs into the crossing at which the two states differ. -/
theorem localSetoid_changed {c : Fin D.numCrossings} (hτ : ∀ a ≠ c, a ∈ τ ↔ a ∈ σ)
    (hc : ¬(c ∈ τ ↔ c ∈ σ)) (houter : ∀ i, o i ≠ c) :
    D.localSetoid o τ x₀ (inl (c, 0)) := by
  have hp : ∀ r, D.localSetoid o τ (inl (c, r)) (D.localPartner o σ (inl (c, r))) := fun r =>
    h.le (.rel _ _ (.inr rfl))
  have hq : ∀ r, D.localSetoid o τ (inl (c, r)) (D.localPartner o τ (inl (c, r))) := fun r =>
    .rel _ _ (.inr rfl)
  have hP : ∀ (S : Finset (Fin D.numCrossings)) (r : Fin 4), D.localPartner o S (inl (c, r)) =
      inl (c, if c ∈ S then ![3, 2, 1, 0] r else ![1, 0, 3, 2] r) := fun S r =>
    if_neg fun hw => by
      obtain ⟨i, hi⟩ := (D.exists_outerPlace_eq_inl o).1 hw
      exact houter i hi
  have hall : ∀ r, D.localSetoid o τ (inl (c, r)) (inl (c, 0)) := by
    have h01 : D.localSetoid o τ (inl (c, 0)) (inl (c, 1)) ∧
        D.localSetoid o τ (inl (c, 0)) (inl (c, 3)) ∧
        D.localSetoid o τ (inl (c, 1)) (inl (c, 2)) := by
      have a := hp 0; have b := hp 1; have a' := hq 0; have b' := hq 1
      have d := hp 2; have d' := hq 2
      simp only [hP] at a b a' b' d d'
      by_cases hcσ : c ∈ σ
      · have hcτ : c ∉ τ := fun e => hc ⟨fun _ => hcσ, fun _ => e⟩
        rw [if_pos hcσ] at a b
        rw [if_neg hcτ] at a'
        exact ⟨a', a, b⟩
      · have hcτ : c ∈ τ := by_contra fun e => hc ⟨fun x => absurd x e, fun x => absurd x hcσ⟩
        rw [if_neg hcσ] at a
        rw [if_pos hcτ] at a' b'
        exact ⟨a, a', b'⟩
    intro r
    obtain ⟨h01, h03, h12⟩ := h01
    fin_cases r
    exacts [.refl _, .symm _ _ h01, .symm _ _ (.trans _ _ _ h01 h12), .symm _ _ h03]
  by_contra hx
  have hoff : ∀ x, D.localSetoid o τ x₀ x → D.localPartner o τ x = D.localPartner o σ x := by
    rintro (⟨a, r⟩ | i) hxa
    · have ha : a ≠ c := fun e => hx (.trans _ _ _ hxa (e ▸ hall r))
      simp only [localPartner]
      split_ifs
      · rfl
      · simp [smoothPartner, hτ a ha]
    · simp [localPartner]
  have hle : D.localSetoid o τ ≤
      Setoid.ker fun x => D.localSetoid o τ x₀ x ∧ D.localSetoid o σ x₀ x := by
    refine Setoid.eqvGen_le ?_
    rintro x y hxy
    refine propext ?_
    rcases hxy with rfl | rfl
    · have e₁ : D.localSetoid o τ x (D.edge x) := .rel _ _ (.inl rfl)
      have e₂ : D.localSetoid o σ x (D.edge x) := .rel _ _ (.inl rfl)
      exact ⟨fun hx => ⟨.trans _ _ _ hx.1 e₁, .trans _ _ _ hx.2 e₂⟩,
        fun hx => ⟨.trans _ _ _ hx.1 (.symm _ _ e₁), .trans _ _ _ hx.2 (.symm _ _ e₂)⟩⟩
    · have e₁ : D.localSetoid o τ x (D.localPartner o τ x) := .rel _ _ (.inr rfl)
      refine ⟨fun hx => ?_, fun hx => ?_⟩ <;>
        have hxτ : D.localSetoid o τ x₀ x := by
          first | exact hx.1 | exact .trans _ _ _ hx.1 (.symm _ _ e₁)
      all_goals
        have e₂ : D.localSetoid o σ x (D.localPartner o τ x) :=
          hoff x hxτ ▸ .rel _ _ (.inr rfl)
      · exact ⟨.trans _ _ _ hx.1 e₁, .trans _ _ _ hx.2 e₂⟩
      · exact ⟨hxτ, .trans _ _ _ hx.2 (.symm _ _ e₂)⟩
  exact h.not_rel x₀
    ((Setoid.ker_def.1 (hle (h.rel_self x₀))).mp ⟨.refl _, .refl _⟩).2

omit [DecidableEq O] in
/-- A cut is a merge into the state without the small circle. -/
theorem isMerge (hσ : ∀ i, o i ∉ σ) (hτ : ∀ i, o i ∉ τ) {c : Fin D.numCrossings}
    (hcov : σ ⋖ τ ∧ τ \ σ = {c} ∨ τ ⋖ σ ∧ σ \ τ = {c}) :
    LocalMatch.IsMerge (h.localMatch hσ hτ) (LocalMatch.refl hτ) c x₀ := by
  have hd : (∀ a ≠ c, a ∈ τ ↔ a ∈ σ) ∧ ¬(c ∈ τ ↔ c ∈ σ) ∧ ∀ i, o i ≠ c := by
    rcases hcov with ⟨hl, e⟩ | ⟨hl, e⟩
    all_goals
      have hs := hl.le
      have hm := fun a => Finset.ext_iff.1 e a
      simp only [Finset.mem_sdiff, Finset.mem_singleton] at hm
      have hc := (hm c).2 rfl
      refine ⟨fun a ha => ?_, fun he => hc.2 (by first | exact he.1 hc.1 | exact he.2 hc.1),
        fun i hi => by first | exact hτ i (hi ▸ hc.1) | exact hσ i (hi ▸ hc.1)⟩
      first
        | exact ⟨fun h' => by_contra fun h'' => ha ((hm a).1 ⟨h', h''⟩), fun h' => hs h'⟩
        | exact ⟨fun h' => hs h', fun h' => by_contra fun h'' => ha ((hm a).1 ⟨h', h''⟩)⟩
  refine ⟨h.le, ?_, h.localSetoid_changed hd.1 hd.2.1 hd.2.2, fun z z' hz => ?_⟩
  · exact ⟨_, (Equiv.eq_symm_apply _).1
      (show _ = (h.localMatch hσ hτ).circles.symm (inr ()) from rfl),
      (D.mem_localClass_iff o σ).2 (.refl _)⟩
  · obtain rfl : z = h.circleMap (inl z') := by
      rw [← h.localMatch_circles_symm hσ hτ, ← hz, Equiv.symm_apply_apply]
    show Sum.LiftRel _ _ _ z'
    rcases z' with K | k
    exacts [.inl Finset.sdiff_subset, .inr rfl]

/-- The edge into the state without the small circle merges it. -/
theorem stateSaddle_eq_mergeAt (hD : D.IsPlanar) (hσ : ∀ i, o i ∉ σ) (hτ : ∀ i, o i ∉ τ)
    (hστ : σ ⋖ τ) {B : Finset O} (hB : D.joinState o σ B ⋖ D.joinState o τ B) :
    stateSaddle hD hB = ((h.localMatch hσ hτ).relabel hD hD B).comp
      (mergeAt (stateSmoothing hD (D.joinState o τ B))
        (stateAtom hD (D.joinState o τ B) x₀)) := by
  obtain ⟨c, hc, e⟩ := Finset.covBy_iff_exists_insert.1 hστ
  have hd : τ \ σ = {c} := by rw [← e, Finset.insert_sdiff_cancel hc]
  rw [← LocalMatch.curveAt_refl hD hτ,
    (h.isMerge hσ hτ (.inl ⟨hστ, hd⟩)).relabel_comp_mergeAt hD hD _ _ hd hB,
    LocalMatch.relabel₀_refl, comp_id]

/-- The edge out of the state without the small circle splits it off. -/
theorem stateSaddle_comp_relabel (hD : D.IsPlanar) (hσ : ∀ i, o i ∉ σ) (hτ : ∀ i, o i ∉ τ)
    (hτσ : τ ⋖ σ) {B : Finset O} (hB : D.joinState o τ B ⋖ D.joinState o σ B) :
    (stateSaddle hD hB).comp ((h.localMatch hσ hτ).relabel hD hD B) =
      splitAt (stateSmoothing hD (D.joinState o τ B))
        (stateAtom hD (D.joinState o τ B) x₀) := by
  obtain ⟨c, hc, e⟩ := Finset.covBy_iff_exists_insert.1 hτσ
  have hd : σ \ τ = {c} := by rw [← e, Finset.insert_sdiff_cancel hc]
  rw [← LocalMatch.curveAt_refl hD hτ,
    ← (h.isMerge hσ hτ (.inr ⟨hτσ, hd⟩)).relabel_comp_splitAt hD hD _ _ hd hB,
    LocalMatch.relabel₀_refl, id_comp]

end IsCut

end Canon.UnorientedVirtualTangleDiagram
