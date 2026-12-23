/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Pattern.FlagReplace
import Canon.Lemmas.Combinatorics.FlagSurfaceCover

/-!
# Leaving out points with two sides

A set of flags is kept; at every other point exactly two sides meet.  The kept flags form a flag
surface when the end is changed along the chains of left out flags.  Components that keep no flag
are spheres made of two polygons, so the defect is the same.

## Main definitions

* `NormalSurfaces.FlagMove.ChainEnd`: two flags are joined by a chain of left out flags.
* `NormalSurfaces.FlagMove.IsContraction`: the kept flags with their three involutions.

## Main results

* `NormalSurfaces.FlagMove.IsContraction.isFlagSurface`: the kept flags are a flag surface.
* `NormalSurfaces.FlagMove.IsContraction.defect_eq`: the defect does not change.
* `NormalSurfaces.FlagMove.IsContraction.isSpherical`: spheres stay spheres.
-/

open Equiv StateCircles FlagSurface

namespace NormalSurfaces.FlagMove

variable {Φ Ψ : Type*}

/-- One step of a chain: the end is changed, or a left out flag is passed. -/
noncomputable def chainStep (σ : Perm Φ) (j : Ψ → Φ) (u : Φ) : Φ :=
  haveI := Classical.dec (u ∈ Set.range j)
  if u ∈ Set.range j then u else σ u

/-- Two flags are joined by changes of the end and passages through left out flags. -/
noncomputable def ChainEnd (r₀ σ : Perm Φ) (j : Ψ → Φ) : Setoid Φ :=
  circleSetoid r₀ (chainStep σ j)

/-- An equivalence of the kept flags, carried along chains: the classes at the ends of the chain
through a flag. -/
def endClasses (r₀ σ : Perm Φ) (j : Ψ → Φ) (L : Setoid Ψ) (u : Φ) : Set (Quotient L) :=
  {q | ∃ x, Quotient.mk L x = q ∧ ChainEnd r₀ σ j u (j x)}

/-- Steps along chains keep the ends. -/
theorem endClasses_eq_of_chain {r₀ σ : Perm Φ} {j : Ψ → Φ} (L : Setoid Ψ) {u v : Φ}
    (e : ChainEnd r₀ σ j u v) : endClasses r₀ σ j L u = endClasses r₀ σ j L v := by
  ext q
  exact ⟨fun ⟨x, hx, hc⟩ => ⟨x, hx, Setoid.trans' _ (Setoid.symm' _ e) hc⟩,
    fun ⟨x, hx, hc⟩ => ⟨x, hx, Setoid.trans' _ e hc⟩⟩

/-- Where no circle reaches a kept flag the circles are the chains. -/
theorem chainEnd_of_circle {r₀ σ : Perm Φ} {j : Ψ → Φ} {u : Φ}
    (hu : ∀ x, ¬ circleSetoid r₀ σ u (j x)) {v : Φ} (e : circleSetoid r₀ σ u v) :
    ChainEnd r₀ σ j u v := by
  classical
  refine circleSetoid_of_agree_on (K := {w | ∀ x, ¬ circleSetoid r₀ σ w (j x)})
    (fun a b e' ha x hx => ha x (Setoid.trans' _ e' hx)) (fun w hw => ?_) hu e
  have : w ∉ Set.range j := fun ⟨x, hx⟩ => hw x (hx ▸ Setoid.refl' _ _)
  simp [chainStep, this]

/-- The kept flags `j` of the surface `r₀, σ, r₂`, with the involutions `s₀, s₁, s₂`: the side and
the polygon are changed as before, and the end along a chain.  At each left out point two sides
meet, and a chain stays on one of the two `ρ`-halves of the polygons. -/
structure IsContraction (r₀ σ r₂ : Perm Φ) (j : Ψ → Φ) (s₀ s₁ s₂ : Perm Ψ) : Prop where
  /-- The surface before. -/
  surface : IsFlagSurface r₀ σ r₂
  /-- No flag is kept twice. -/
  injective : Function.Injective j
  /-- The change of the side is kept. -/
  map₁ : ∀ x, j (s₁ x) = σ (j x)
  /-- The change of the polygon is kept. -/
  map₂ : ∀ x, j (s₂ x) = r₂ (j x)
  /-- The new end is another flag. -/
  ne₀ : ∀ x, s₀ x ≠ x
  /-- The new end is the end of the chain. -/
  chain : ∀ x, ChainEnd r₀ σ j (j x) (j (s₀ x))
  /-- At a left out point two sides meet. -/
  comm : ∀ u, u ∉ Set.range j → σ (r₂ u) = r₂ (σ u) ∧ σ u ≠ r₂ u
  /-- The two halves. -/
  halves : ∃ ρ : Φ → Bool, (∀ u, ρ (r₀ u) = ρ u) ∧ (∀ u, ρ (r₂ u) = !ρ u) ∧
    ∀ u, u ∉ Set.range j → ρ (σ u) = ρ u

namespace IsContraction

variable {r₀ σ r₂ : Perm Φ} {j : Ψ → Φ} {s₀ s₁ s₂ : Perm Ψ}

variable (h : IsContraction r₀ σ r₂ j s₀ s₁ s₂)
include h

/-- The changed side of a kept flag is kept, and conversely. -/
theorem mem_range_iff (u : Φ) :
    (σ u ∈ Set.range j ↔ u ∈ Set.range j) ∧ (r₂ u ∈ Set.range j ↔ u ∈ Set.range j) := by
  refine ⟨⟨fun ⟨x, hx⟩ => ⟨s₁ x, ?_⟩, fun ⟨x, hx⟩ => ⟨s₁ x, by rw [h.map₁, hx]⟩⟩,
    ⟨fun ⟨x, hx⟩ => ⟨s₂ x, ?_⟩, fun ⟨x, hx⟩ => ⟨s₂ x, by rw [h.map₂, hx]⟩⟩⟩
  · rw [h.map₁, hx, h.surface.invol₁]
  · rw [h.map₂, hx, h.surface.invol₂]

/-- A chain step undoes itself. -/
theorem chainStep_chainStep (u : Φ) : chainStep σ j (chainStep σ j u) = u := by
  classical
  by_cases hu : u ∈ Set.range j
  · simp [chainStep, hu]
  · have : σ u ∉ Set.range j := fun e => hu ((h.mem_range_iff u).1.1 e)
    simp [chainStep, hu, this, h.surface.invol₁]

/-- A chain step fixes exactly the kept flags. -/
theorem chainStep_eq_self_iff (u : Φ) : chainStep σ j u = u ↔ u ∈ Set.range j := by
  classical
  by_cases hu : u ∈ Set.range j
  · simp [chainStep, hu]
  · simp [chainStep, hu, h.surface.ne₁ u]

/-- Changing the polygon carries chains to chains. -/
theorem chainEnd_map {u v : Φ} (e : ChainEnd r₀ σ j u v) :
    ChainEnd r₀ σ j (r₂ u) (r₂ v) := by
  classical
  have hle : ChainEnd r₀ σ j ≤ Setoid.comap r₂ (ChainEnd r₀ σ j) := by
    refine circleSetoid_le (fun x => ?_) fun x => ?_
    · show ChainEnd r₀ σ j (r₂ x) (r₂ (r₀ x))
      rw [← h.surface.comm]
      exact circleSetoid_left _ _ _
    · show ChainEnd r₀ σ j (r₂ x) (r₂ (chainStep σ j x))
      by_cases hx : x ∈ Set.range j
      · rw [(h.chainStep_eq_self_iff x).2 hx]
      · have hx' : r₂ x ∉ Set.range j := fun e => hx ((h.mem_range_iff x).2.1 e)
        have : r₂ (chainStep σ j x) = chainStep σ j (r₂ x) := by
          simp [chainStep, hx, hx', (h.comm x hx).1]
        rw [this]
        exact circleSetoid_right _ _ _
  exact hle e

/-- Chains lie in the circles of the surface. -/
theorem chainEnd_le : ChainEnd r₀ σ j ≤ circleSetoid r₀ σ := by
  classical
  refine circleSetoid_le (fun x => circleSetoid_left _ _ x) fun x => ?_
  by_cases hx : x ∈ Set.range j
  · rw [(h.chainStep_eq_self_iff x).2 hx]
  · simpa [chainStep, hx] using circleSetoid_right r₀ σ x

/-- Chains lie in the components of the surface. -/
theorem chainEnd_le_flagSetoid : ChainEnd r₀ σ j ≤ flagSetoid r₀ σ r₂ :=
  h.chainEnd_le.trans le_sup_left

variable [Finite Φ]

/-- A chain has no further kept flag. -/
theorem eq_or_eq_of_chain {x y : Ψ} (e : ChainEnd r₀ σ j (j x) (j y)) : y = x ∨ y = s₀ x := by
  let c : Perm Φ := Function.Involutive.toPerm _ h.chainStep_chainStep
  obtain ⟨v, -, -, -, huniq, -⟩ := exists_partner (τ := c) h.surface.invol₀ h.surface.ne₀
    h.chainStep_chainStep ((h.chainStep_eq_self_iff (j x)).2 ⟨x, rfl⟩)
  have hfix : ∀ z, c (j z) = j z := fun z => (h.chainStep_eq_self_iff _).2 ⟨z, rfl⟩
  rcases huniq (j y) e (hfix y) with e₁ | e₁
  · exact Or.inl (h.injective e₁)
  rcases huniq (j (s₀ x)) (h.chain x) (hfix _) with e₂ | e₂
  · exact absurd (h.injective e₂) (h.ne₀ x)
  · exact Or.inr (h.injective (e₁.trans e₂.symm))

/-- **The kept flags form a flag surface.** -/
theorem isFlagSurface : IsFlagSurface s₀ s₁ s₂ where
  invol₀ x := by
    rcases h.eq_or_eq_of_chain (Setoid.symm' _ (h.chain x)) with e | e
    · exact absurd e.symm (h.ne₀ x)
    · exact e.symm
  invol₁ x := h.injective (by rw [h.map₁, h.map₁, h.surface.invol₁])
  invol₂ x := h.injective (by rw [h.map₂, h.map₂, h.surface.invol₂])
  ne₀ := h.ne₀
  ne₁ x e := h.surface.ne₁ (j x) (by rw [← h.map₁, e])
  ne₂ x e := h.surface.ne₂ (j x) (by rw [← h.map₂, e])
  comm x := by
    have e := h.chainEnd_map (h.chain x)
    rw [← h.map₂, ← h.map₂] at e
    rcases h.eq_or_eq_of_chain e with e' | e'
    · exact absurd (h.injective (r₂.injective (by rw [← h.map₂, ← h.map₂, e']))) (h.ne₀ x)
    · exact e'.symm
  ne₀₂ x e := by
    obtain ⟨ρ, hρ₀, hρ₂, hρ₁⟩ := h.halves
    have hle : ChainEnd r₀ σ j ≤ Setoid.ker ρ := by
      classical
      refine circleSetoid_le (fun u => (hρ₀ u).symm) fun u => ?_
      by_cases hu : u ∈ Set.range j
      · rw [(h.chainStep_eq_self_iff u).2 hu]
      · show ρ u = ρ (chainStep σ j u)
        simpa [chainStep, hu] using (hρ₁ u hu).symm
    have h1 : ρ (j x) = ρ (j (s₀ x)) := hle (h.chain x)
    rw [e, h.map₂, hρ₂] at h1
    cases hx : ρ (j x) <;> simp [hx] at h1

/-- The ends of the chain of a kept flag are of its class. -/
theorem endClasses_apply {L : Setoid Ψ} (hL : ∀ x, L x (s₀ x)) (x : Ψ) :
    endClasses r₀ σ j L (j x) = {Quotient.mk L x} := by
  ext q
  refine ⟨?_, fun e => ⟨x, e.symm, Setoid.refl' _ _⟩⟩
  rintro ⟨y, rfl, e⟩
  rcases h.eq_or_eq_of_chain e with rfl | rfl
  · rfl
  · exact Quotient.sound (L.symm' (hL x))

/-- An equivalence above the chains that has the kept steps has no more. -/
theorem rel_iff {L : Setoid Ψ} {S : Setoid Φ} (hL : ∀ x, L x (s₀ x))
    (hup : ∀ x y, L x y → S (j x) (j y))
    (hdown : S ≤ Setoid.ker (endClasses r₀ σ j L)) (x y : Ψ) : L x y ↔ S (j x) (j y) := by
  refine ⟨hup x y, fun e => Quotient.exact ?_⟩
  have h' : endClasses r₀ σ j L (j x) = endClasses r₀ σ j L (j y) := hdown e
  rw [h.endClasses_apply hL, h.endClasses_apply hL] at h'
  exact Set.singleton_eq_singleton_iff.1 h'

/-- The circles of the kept flags are those of the surface. -/
theorem circle_iff (x y : Ψ) :
    circleSetoid s₀ s₁ x y ↔ circleSetoid r₀ σ (j x) (j y) := by
  classical
  refine h.rel_iff (fun z => circleSetoid_left _ _ z) (fun a b e => ?_) ?_ x y
  · have hle : circleSetoid s₀ s₁ ≤ Setoid.comap j (circleSetoid r₀ σ) :=
      circleSetoid_le (fun z => h.chainEnd_le (h.chain z)) fun z => by
        show circleSetoid r₀ σ (j z) (j (s₁ z))
        rw [h.map₁]
        exact circleSetoid_right _ _ _
    exact hle e
  · refine circleSetoid_le (fun u => endClasses_eq_of_chain _ (circleSetoid_left _ _ _))
      fun u => ?_
    by_cases hu : u ∈ Set.range j
    · obtain ⟨z, rfl⟩ := hu
      show endClasses r₀ σ j _ (j z) = endClasses r₀ σ j _ (σ (j z))
      rw [← h.map₁, h.endClasses_apply (fun w => circleSetoid_left _ _ w),
        h.endClasses_apply (fun w => circleSetoid_left _ _ w)]
      exact Set.singleton_eq_singleton_iff.2 (Quotient.sound (circleSetoid_right _ _ z))
    · refine endClasses_eq_of_chain _ ?_
      have e := circleSetoid_right r₀ (chainStep σ j) u
      simp only [chainStep, hu, if_false] at e
      exact e

/-- The components of the kept flags are those of the surface. -/
theorem flag_iff (x y : Ψ) :
    flagSetoid s₀ s₁ s₂ x y ↔ flagSetoid r₀ σ r₂ (j x) (j y) := by
  classical
  set L := flagSetoid s₀ s₁ s₂ with hL
  refine h.rel_iff (fun z => flagSetoid_apply₀ _ _ _ z) (fun a b e => ?_) ?_ x y
  · have hle : L ≤ Setoid.comap j (flagSetoid r₀ σ r₂) :=
      flagSetoid_le (fun z => h.chainEnd_le_flagSetoid (h.chain z))
        (fun z => by
          show flagSetoid r₀ σ r₂ (j z) (j (s₁ z))
          rw [h.map₁]
          exact flagSetoid_apply₁ _ _ _ _) fun z => by
          show flagSetoid r₀ σ r₂ (j z) (j (s₂ z))
          rw [h.map₂]
          exact flagSetoid_apply₂ _ _ _ _
    exact hle e
  · refine flagSetoid_le (fun u => endClasses_eq_of_chain _ (circleSetoid_left _ _ _))
      (fun u => ?_) fun u => ?_
    · by_cases hu : u ∈ Set.range j
      · obtain ⟨z, rfl⟩ := hu
        show endClasses r₀ σ j _ (j z) = endClasses r₀ σ j _ (σ (j z))
        rw [← h.map₁, h.endClasses_apply (fun w => flagSetoid_apply₀ _ _ _ w),
          h.endClasses_apply (fun w => flagSetoid_apply₀ _ _ _ w)]
        exact Set.singleton_eq_singleton_iff.2 (Quotient.sound (flagSetoid_apply₁ _ _ _ z))
      · refine endClasses_eq_of_chain _ ?_
        have e := circleSetoid_right r₀ (chainStep σ j) u
        simp only [chainStep, hu, if_false] at e
        exact e
    · have key : ∀ v, endClasses r₀ σ j L v ⊆ endClasses r₀ σ j L (r₂ v) := by
        rintro v _ ⟨z, rfl, hc⟩
        exact ⟨s₂ z, Quotient.sound (L.symm' (flagSetoid_apply₂ _ _ _ z)),
          h.map₂ z ▸ h.chainEnd_map hc⟩
      refine Set.Subset.antisymm (key u) ?_
      have := key (r₂ u)
      rwa [h.surface.invol₂] at this

omit [Finite Φ] in
/-- Components without kept flags consist of two polygons. -/
theorem two_mul_card_pure :
    Nat.card (Quotient ((circleSetoid r₀ σ).comap
        (Subtype.val : {u // ∀ x, ¬ circleSetoid r₀ σ u (j x)} → Φ))) =
      2 * Nat.card (Quotient ((flagSetoid r₀ σ r₂).comap
        (Subtype.val : {u // ∀ x, ¬ flagSetoid r₀ σ r₂ u (j x)} → Φ))) := by
  classical
  obtain ⟨ρ, hρ₀, hρ₂, hρ₁⟩ := h.halves
  have hturn : ∀ {u}, (∀ x, ¬ circleSetoid r₀ σ u (j x)) →
      ∀ x, ¬ circleSetoid r₀ σ (r₂ u) (j x) := by
    intro u hu x e
    have hK : (circleSetoid r₀ σ).IsSaturated {w | ∃ v, circleSetoid r₀ σ u v ∧ w = r₂ v} := by
      have hle : circleSetoid r₀ σ ≤
          Setoid.ker (fun w => ∃ v, circleSetoid r₀ σ u v ∧ w = r₂ v) := by
        refine circleSetoid_le (fun w => propext ⟨?_, ?_⟩) fun w => propext ⟨?_, ?_⟩
        · rintro ⟨v, hv, rfl⟩
          exact ⟨r₀ v, Setoid.trans' _ hv (circleSetoid_left _ _ _), h.surface.comm v⟩
        · rintro ⟨v, hv, hw⟩
          refine ⟨r₀ v, Setoid.trans' _ hv (circleSetoid_left _ _ _), ?_⟩
          rw [← h.surface.comm v, ← hw, h.surface.invol₀]
        · rintro ⟨v, hv, rfl⟩
          have hv' : v ∉ Set.range j := fun ⟨y, hy⟩ => hu y (hy ▸ hv)
          exact ⟨σ v, Setoid.trans' _ hv (circleSetoid_right _ _ _), (h.comm v hv').1⟩
        · rintro ⟨v, hv, hw⟩
          have hv' : v ∉ Set.range j := fun ⟨y, hy⟩ => hu y (hy ▸ hv)
          refine ⟨σ v, Setoid.trans' _ hv (circleSetoid_right _ _ _), ?_⟩
          rw [← (h.comm v hv').1, ← hw, h.surface.invol₁]
      exact fun a b e' ha => (iff_of_eq (hle e')).1 ha
    obtain ⟨v, hv, hjx⟩ := hK _ _ e ⟨u, Setoid.refl' _ _, rfl⟩
    exact hu (s₂ x) (by rw [h.map₂, hjx, h.surface.invol₂]; exact hv)
  have hρc : ∀ {u v}, (∀ x, ¬ circleSetoid r₀ σ u (j x)) → circleSetoid r₀ σ u v → ρ u = ρ v := by
    intro u v hu e
    have hle : ChainEnd r₀ σ j ≤ Setoid.ker ρ := by
      refine circleSetoid_le (fun w => (hρ₀ w).symm) fun w => ?_
      by_cases hw : w ∈ Set.range j
      · rw [(h.chainStep_eq_self_iff w).2 hw]
      · show ρ w = ρ (chainStep σ j w)
        simpa [chainStep, hw] using (hρ₁ w hw).symm
    exact hle (chainEnd_of_circle hu e)
  have hflag : ∀ {u v}, (∀ x, ¬ circleSetoid r₀ σ u (j x)) →
      (flagSetoid r₀ σ r₂ u v ↔ circleSetoid r₀ σ u v ∨ circleSetoid r₀ σ (r₂ u) v) := by
    intro u v hu
    constructor
    · intro e
      let T : Set Φ := {w | circleSetoid r₀ σ u w ∨ circleSetoid r₀ σ (r₂ u) w}
      have hT : ∀ w, w ∈ T → r₂ w ∈ T := by
        rintro w (hw | hw)
        · exact Or.inr (h.chainEnd_le (h.chainEnd_map (chainEnd_of_circle hu hw)))
        · have := h.chainEnd_le (h.chainEnd_map (chainEnd_of_circle (hturn hu) hw))
          rw [h.surface.invol₂] at this
          exact Or.inl this
      have hle : flagSetoid r₀ σ r₂ ≤ Setoid.ker (fun w => w ∈ T) := by
        refine flagSetoid_le (fun w => propext ?_) (fun w => propext ?_) fun w =>
          propext ⟨hT w, fun hw => h.surface.invol₂ w ▸ hT _ hw⟩
        · have hs := circleSetoid_left r₀ σ w
          exact ⟨fun hw => hw.imp (Setoid.trans' _ · hs) (Setoid.trans' _ · hs),
            fun hw => hw.imp (Setoid.trans' _ · (Setoid.symm' _ hs))
              (Setoid.trans' _ · (Setoid.symm' _ hs))⟩
        · have hs := circleSetoid_right r₀ σ w
          exact ⟨fun hw => hw.imp (Setoid.trans' _ · hs) (Setoid.trans' _ · hs),
            fun hw => hw.imp (Setoid.trans' _ · (Setoid.symm' _ hs))
              (Setoid.trans' _ · (Setoid.symm' _ hs))⟩
      exact (iff_of_eq (hle e)).1 (Or.inl (Setoid.refl' _ u))
    · rintro (e | e)
      · exact (le_sup_left : circleSetoid r₀ σ ≤ flagSetoid r₀ σ r₂) e
      · exact Setoid.trans' _ (flagSetoid_apply₂ _ _ _ u)
          ((le_sup_left : circleSetoid r₀ σ ≤ flagSetoid r₀ σ r₂) e)
  have hpure : ∀ u, (∀ x, ¬ flagSetoid r₀ σ r₂ u (j x)) ↔ ∀ x, ¬ circleSetoid r₀ σ u (j x) :=
    fun u => ⟨fun hu x e => hu x ((le_sup_left : circleSetoid r₀ σ ≤ flagSetoid r₀ σ r₂) e),
      fun hu x e => ((hflag hu).1 e).elim (hu x) (hturn hu x)⟩
  rw [mul_comm, ← Fintype.card_bool, ← Nat.card_eq_fintype_card, ← Nat.card_prod]
  let f : Quotient ((circleSetoid r₀ σ).comap
        (Subtype.val : {u // ∀ x, ¬ circleSetoid r₀ σ u (j x)} → Φ)) →
      Quotient ((flagSetoid r₀ σ r₂).comap
        (Subtype.val : {u // ∀ x, ¬ flagSetoid r₀ σ r₂ u (j x)} → Φ)) × Bool :=
    Quotient.lift (fun u => (Quotient.mk _ ⟨u.1, (hpure u.1).2 u.2⟩, ρ u.1)) fun u v e => by
      have e' : circleSetoid r₀ σ u.1 v.1 := e
      exact Prod.ext (Quotient.sound ((hflag u.2).2 (Or.inl e') :)) (hρc u.2 e')
  refine Nat.card_eq_of_bijective f ⟨fun p q e => ?_, fun p => ?_⟩
  · induction p using Quotient.inductionOn with
    | _ u =>
      induction q using Quotient.inductionOn with
      | _ v =>
        have e₁ : flagSetoid r₀ σ r₂ u.1 v.1 :=
          Quotient.exact (s := (flagSetoid r₀ σ r₂).comap
            (Subtype.val : {u // ∀ x, ¬ flagSetoid r₀ σ r₂ u (j x)} → Φ))
            (a := ⟨u.1, (hpure u.1).2 u.2⟩) (b := ⟨v.1, (hpure v.1).2 v.2⟩) (congrArg Prod.fst e)
        have e₂ : ρ u.1 = ρ v.1 := congrArg Prod.snd e
        rcases (hflag u.2).1 e₁ with hc | hc
        · exact Quotient.sound (hc :)
        · have := hρc (hturn u.2) hc
          rw [hρ₂, ← e₂] at this
          cases hu : ρ u.1 <;> simp [hu] at this
  · obtain ⟨q, b⟩ := p
    induction q using Quotient.inductionOn with
    | _ u =>
      have hu := (hpure u.1).1 u.2
      by_cases hb : ρ u.1 = b
      · exact ⟨Quotient.mk _ ⟨u.1, hu⟩, Prod.ext rfl hb⟩
      · refine ⟨Quotient.mk _ ⟨r₂ u.1, hturn hu⟩, Prod.ext (Quotient.sound ?_) ?_⟩
        · exact Setoid.symm' (flagSetoid r₀ σ r₂) (flagSetoid_apply₂ _ _ _ u.1)
        · show ρ (r₂ u.1) = b
          rw [hρ₂]
          cases hu' : ρ u.1 <;> cases b <;> simp_all

/-- **Leaving out points with two sides keeps the defect.** -/
theorem defect_eq : defect s₀ s₁ s₂ = defect r₀ σ r₂ := by
  classical
  have : Finite Ψ := Finite.of_injective j h.injective
  have hk : Nat.card (Quotient (flagSetoid r₀ σ r₂)) =
      Nat.card (Quotient (flagSetoid s₀ s₁ s₂)) + Nat.card (Quotient ((flagSetoid r₀ σ r₂).comap
        (Subtype.val : {u // ∀ x, ¬ flagSetoid r₀ σ r₂ u (j x)} → Φ))) := by
    rw [Setoid.card_quotient_eq_add_card_not_range _ (flagSetoid s₀ s₁ s₂) j h.flag_iff,
      Setoid.card_not_range_eq_card_quotient_comap]
  have hF : numCircles r₀ σ = numCircles s₀ s₁ + 2 * Nat.card (Quotient
      ((flagSetoid r₀ σ r₂).comap
        (Subtype.val : {u // ∀ x, ¬ flagSetoid r₀ σ r₂ u (j x)} → Φ))) := by
    rw [← h.two_mul_card_pure, numCircles, numCircles,
      Setoid.card_quotient_eq_add_card_not_range _ (circleSetoid s₀ s₁) j h.circle_iff,
      Setoid.card_not_range_eq_card_quotient_comap]
  have hsat : (circleSetoid σ r₂).IsSaturated (Set.range j)ᶜ := by
    have hle : circleSetoid σ r₂ ≤ Setoid.ker (fun u => u ∈ Set.range j) :=
      circleSetoid_le (fun u => propext (h.mem_range_iff u).1.symm)
        fun u => propext (h.mem_range_iff u).2.symm
    exact fun a b e ha hb => ha ((iff_of_eq (hle e)).2 hb)
  have hVkeep : ∀ x y, circleSetoid s₁ s₂ x y ↔ circleSetoid σ r₂ (j x) (j y) := by
    intro x y
    refine ⟨fun e => ?_, fun e => ?_⟩
    · have hle : circleSetoid s₁ s₂ ≤ Setoid.comap j (circleSetoid σ r₂) := by
        refine circleSetoid_le (fun z => ?_) fun z => ?_
        · show circleSetoid σ r₂ (j z) (j (s₁ z))
          rw [h.map₁]; exact circleSetoid_left _ _ _
        · show circleSetoid σ r₂ (j z) (j (s₂ z))
          rw [h.map₂]; exact circleSetoid_right _ _ _
      exact hle e
    · obtain ⟨z, hz, e'⟩ := (exists_lift (A := s₁) (B := s₂) j h.map₁ h.map₂ e).1 x rfl
      rwa [h.injective hz] at e'
  have hV : 4 * numCircles σ r₂ = 4 * numCircles s₁ s₂ + ((Set.range j)ᶜ).ncard := by
    have h4 : Nat.card ((Set.range j)ᶜ : Set Φ) = 4 * Nat.card (Quotient ((circleSetoid σ r₂).comap
        (Subtype.val : ((Set.range j)ᶜ : Set Φ) → Φ))) := by
      refine NormalSurfaces.card_eq_four_mul_card_quotient _ fun u => ?_
      obtain ⟨hc, hne⟩ := h.comm u u.2
      let T : Finset Φ := {(u : Φ), r₂ u, σ u, r₂ (σ u)}
      have key₂ : ∀ z, z ∈ T → r₂ z ∈ T ∧ σ z ∈ T := by
        intro z hz
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        rcases hz with rfl | rfl | rfl | rfl
        · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl))⟩
        · exact ⟨Or.inl (h.surface.invol₂ _), Or.inr (Or.inr (Or.inr hc))⟩
        · exact ⟨Or.inr (Or.inr (Or.inr rfl)), Or.inl (h.surface.invol₁ _)⟩
        · exact ⟨Or.inr (Or.inr (Or.inl (h.surface.invol₂ _))),
            Or.inr (Or.inl ((congrArg σ hc).symm.trans (h.surface.invol₁ _)))⟩
      have key : ∀ y : Φ, circleSetoid σ r₂ u y ↔ y ∈ T := by
        intro y
        constructor
        · intro e
          have hle : circleSetoid σ r₂ ≤ Setoid.ker (fun z => z ∈ T) := by
            refine circleSetoid_le (fun z => propext ⟨fun hz => (key₂ z hz).2, fun hz => ?_⟩)
              fun z => propext ⟨fun hz => (key₂ z hz).1, fun hz => ?_⟩
            · rw [← h.surface.invol₁ z]; exact (key₂ _ hz).2
            · rw [← h.surface.invol₂ z]; exact (key₂ _ hz).1
          exact (iff_of_eq (hle e)).1 (by simp [T])
        · intro hy
          simp only [T, Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl | rfl
          · exact Setoid.refl' _ _
          · exact circleSetoid_right _ _ _
          · exact circleSetoid_left _ _ _
          · exact Setoid.trans' _ (circleSetoid_left _ _ _) (circleSetoid_right _ _ _)
      have hcard : T.card = 4 := by
        have n1 : (u : Φ) ≠ r₂ u := (h.surface.ne₂ _).symm
        have n2 : (u : Φ) ≠ σ u := (h.surface.ne₁ _).symm
        have n3 : r₂ (u : Φ) ≠ σ u := hne.symm
        have n4 : (u : Φ) ≠ r₂ (σ u) := fun e => hne
          (r₂.injective (by rw [← e, h.surface.invol₂]))
        have n5 : r₂ (u : Φ) ≠ r₂ (σ u) := fun e => n2 (r₂.injective e)
        have n6 : σ (u : Φ) ≠ r₂ (σ u) := (h.surface.ne₂ _).symm
        simp [T, n1, n2, n3, n4, n5, n6]
      rw [← hcard, ← Nat.card_eq_finsetCard]
      refine Nat.card_congr ⟨fun y => ⟨y.1.1, (key _).1 y.2⟩, fun y =>
        ⟨⟨y.1, hsat _ _ ((key _).2 y.2) u.2⟩, (key _).2 y.2⟩, fun y => rfl, fun y => rfl⟩
    have hsplit := Setoid.card_quotient_eq_add_card_not_range _ (circleSetoid s₁ s₂) j hVkeep
    rw [Setoid.card_not_range_eq_card_quotient_comap] at hsplit
    have hU : ∀ u, (∀ x, ¬ circleSetoid σ r₂ u (j x)) ↔ u ∈ (Set.range j)ᶜ := fun u =>
      ⟨fun hu ⟨x, hx⟩ => hu x (hx ▸ Setoid.refl' _ _),
        fun hu x e => hsat _ _ e hu ⟨x, rfl⟩⟩
    have hcongr : Nat.card (Quotient ((circleSetoid σ r₂).comap
          (Subtype.val : {u // ∀ x, ¬ circleSetoid σ r₂ u (j x)} → Φ))) =
        Nat.card (Quotient ((circleSetoid σ r₂).comap
          (Subtype.val : ((Set.range j)ᶜ : Set Φ) → Φ))) :=
      Nat.card_congr (Quotient.congr (Equiv.subtypeEquivRight hU) fun _ _ => Iff.rfl)
    rw [← Nat.card_coe_set_eq, h4]
    unfold numCircles
    omega
  have hE : 4 * numCircles r₀ r₂ = 4 * numCircles s₀ s₂ + ((Set.range j)ᶜ).ncard := by
    rw [← h.surface.card_eq_four_mul, ← h.isFlagSurface.card_eq_four_mul,
      ← Set.ncard_range_of_injective h.injective]
    exact (Set.ncard_add_ncard_compl _).symm
  unfold defect eulerChar
  omega

/-- **Spheres stay spheres.** -/
theorem isSpherical (hs : IsSpherical r₀ σ r₂) : IsSpherical s₀ s₁ s₂ :=
  h.defect_eq.trans hs

end IsContraction

end NormalSurfaces.FlagMove
