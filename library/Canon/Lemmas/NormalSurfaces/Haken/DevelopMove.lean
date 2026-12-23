/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Haken.Develop
import Canon.Lemmas.NormalSurfaces.Pattern.FlagContract

/-!
# Moves on developing flag surfaces

The sides round two points are sewn anew and points with two sides are left out.  Both keep a
surface developing, and they do not lower the defect of a developing surface, so a developing
surface that is not a union of spheres stays one.

* `NormalSurfaces.FlagMove.Develops.replace`: sewing the sides round two points anew.
* `NormalSurfaces.FlagMove.IsContraction.develops`: leaving out points with two sides.
-/

open Equiv StateCircles FlagSurface

namespace NormalSurfaces.FlagMove

variable {Φ G : Type*} [Finite Φ] [Group G] {r₀ r₂ τ σ : Perm Φ} {a b : Φ} {shift U : Φ → G}

/-- **An exchange that adds a point does not lower the defect of a developing surface.** -/
theorem Develops.defect_le_repair [DecidableEq Φ] (hD : Develops r₀ τ r₂ shift)
    (h : IsFlagSurface r₀ τ r₂) (hab : a ≠ b) (hab' : τ a ≠ b)
    (hU : ∀ φ, shift φ = U φ * (U (r₂ φ))⁻¹) (hUτ : ∀ φ, U (τ φ) = U φ) (hUab : U a = U b)
    (hpoints : numCircles r₂ (repair τ a b) = numCircles r₂ τ + 1) :
    defect r₀ τ r₂ ≤ defect r₀ (repair τ a b) r₂ := by
  obtain ⟨v1, v2, v3, v4⟩ := repair_apply h.invol₁ h.ne₁ hab
  obtain ⟨hold, hsep⟩ : circleSetoid r₂ τ a b ∧ ¬ circleSetoid r₂ (repair τ a b) a (τ a) := by
    rcases numCircles_repair h.invol₂ h.ne₂ h.invol₁ h.ne₁ hab hab' with
      ⟨e, -⟩ | ⟨-, e, e'⟩ | ⟨e, -⟩
    · omega
    · exact ⟨e, e'⟩
    · omega
  have hab₀ : flagSetoid r₀ τ r₂ a b := flagSetoid_of_circle (Or.inr hold)
  have hle : flagSetoid r₀ (repair τ a b) r₂ ≤ flagSetoid r₀ τ r₂ :=
    flagSetoid_le (fun x => flagSetoid_apply₀ _ _ _ x)
      (fun x => Quotient.exact (map_repair_eq h.invol₁ h.ne₁ hab
        (P := Quotient.mk (flagSetoid r₀ τ r₂))
        (fun y => (Quotient.sound (flagSetoid_apply₁ r₀ τ r₂ y)).symm) (Quotient.sound hab₀)
        x).symm) fun x => flagSetoid_apply₂ _ _ _ x
  have hC := Setoid.card_quotient_le_of_le hle
  have hc := Contraction.numCircles_comm (H := Φ)
  rcases numCircles_repair h.invol₀ h.ne₀ h.invol₁ h.ne₁ hab hab' with
    ⟨hF, -⟩ | ⟨hF, e, -⟩ | ⟨-, e, e', -⟩
  · unfold defect eulerChar
    rw [hc (repair τ a b) r₂, hc τ r₂]
    omega
  · have hn := hD.not_flagSetoid_repair h hab hab' hU hUτ hUab hsep e
    have hsup : flagSetoid r₀ (repair τ a b) r₂ ⊔ Setoid.ofPair a (τ a) ≤
        flagSetoid r₀ τ r₂ := sup_le hle (Setoid.eqvGen_le (by
          rintro x y ⟨rfl, rfl⟩
          exact flagSetoid_apply₁ r₀ τ r₂ x))
    have h1 := Setoid.card_quotient_sup_ofPair_of_not_rel _ hn
    have h2 := Setoid.card_quotient_le_of_le hsup
    unfold defect eulerChar
    rw [hc (repair τ a b) r₂, hc τ r₂]
    omega
  · exact absurd (flagSetoid_of_circle (Or.inl e'))
      (hD.not_flagSetoid_repair h hab hab' hU hUτ hUab hsep e)

/-- **Exchanges that each add a point keep a developing surface developing and do not lower its
defect.** -/
theorem Develops.of_commute (hσ : ∀ x, σ (σ x) = x) (hσ' : ∀ x, σ x ≠ x)
    (hU : ∀ φ, shift φ = U φ * (U (r₂ φ))⁻¹) (hshift : ∀ φ, shift (r₀ φ) = shift φ)
    (hUσ : ∀ φ, U (σ φ) = U φ) :
    ∀ (n : ℕ) (τ : Perm Φ), {x | τ x ≠ σ x}.ncard = n → IsFlagSurface r₀ τ r₂ →
      (∀ x, τ x ≠ σ x → σ (τ x) = τ (σ x)) → (∀ φ, U (τ φ) = U φ) → Develops r₀ τ r₂ shift →
        4 * numCircles r₂ σ = 4 * numCircles r₂ τ + n →
          Develops r₀ σ r₂ shift ∧ defect r₀ τ r₂ ≤ defect r₀ σ r₂ := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro τ hn h hcomm hUτ hD hsum
    rcases eq_or_ne n 0 with rfl | hn0
    · have hτσ : τ = σ := Equiv.ext fun x => by
        by_contra hx
        exact Set.eq_empty_iff_forall_notMem.1 ((Set.ncard_eq_zero).1 hn) x hx
      subst hτσ
      exact ⟨hD, le_rfl⟩
    obtain ⟨a, ha⟩ : {x | τ x ≠ σ x}.Nonempty := Set.nonempty_of_ncard_ne_zero (hn ▸ hn0)
    have hab : a ≠ σ a := (hσ' a).symm
    obtain ⟨hcomm', hn4⟩ := repair_towards h.invol₁ h.ne₁ hσ hσ' ha hcomm
    rw [hn] at hn4
    have hstep : numCircles r₂ (repair τ a (σ a)) ≤ numCircles r₂ τ + 1 :=
      numCircles_repair_le h.invol₂ h.ne₂ h.invol₁ h.ne₁ hab ha
    have hrest := (numCircles_le_and_defect_le_of_commute (r₀ := r₀) hσ hσ' _ _ rfl
      (isFlagSurface_repair h a (σ a)) hcomm').1
    have hp : numCircles r₂ (repair τ a (σ a)) = numCircles r₂ τ + 1 := by omega
    have hsep : ¬ circleSetoid r₂ (repair τ a (σ a)) a (τ a) := by
      rcases numCircles_repair h.invol₂ h.ne₂ h.invol₁ h.ne₁ hab ha with
        ⟨e, -⟩ | ⟨-, -, e'⟩ | ⟨e, -⟩
      · omega
      · exact e'
      · omega
    have hUab : U a = U (σ a) := (hUσ a).symm
    obtain ⟨hD', hle⟩ := ih _ (by omega) _ rfl (isFlagSurface_repair h a (σ a)) hcomm'
      (map_repair_eq h.invol₁ h.ne₁ hab hUτ hUab)
      (hD.repair_of_point_split h hab ha hU hshift hUτ hUab hsep) (by omega)
    exact ⟨hD', (hD.defect_le_repair h hab ha hU hUτ hUab hp).trans hle⟩

/-- **Sewing the sides round two points anew keeps a developing surface developing and does not
lower its defect**, when the first exchange cuts a polygon in two. -/
theorem Develops.replace (hD : Develops r₀ τ r₂ shift) (h : IsFlagSurface r₀ τ r₂)
    (hU : ∀ φ, shift φ = U φ * (U (r₂ φ))⁻¹) (hshift : ∀ φ, shift (r₀ φ) = shift φ)
    (hUτ : ∀ φ, U (τ φ) = U φ) (hUσ : ∀ φ, U (σ φ) = U φ)
    (hσ : ∀ x, σ (σ x) = x) (hσ' : ∀ x, σ x ≠ x)
    (hdiff : ∀ x, τ x ≠ σ x ↔ circleSetoid r₂ τ a x ∨ circleSetoid r₂ τ (σ a) x)
    (hPQ : ¬ circleSetoid r₂ τ a (σ a))
    (hcomm : ∀ x, τ x ≠ σ x → σ (τ x) = τ (σ x))
    (hr₂ : ∀ x, τ x ≠ σ x → σ (r₂ x) = r₂ (σ x) ∧ σ x ≠ r₂ x)
    (hsame : circleSetoid r₀ τ a (σ a)) {ε : Φ → Bool} (hε₀ : ∀ x, ε (r₀ x) = !ε x)
    (hε₁ : ∀ x, ε (τ x) = !ε x) (hne : ε a ≠ ε (σ a)) :
    Develops r₀ σ r₂ shift ∧ defect r₀ τ r₂ ≤ defect r₀ σ r₂ := by
  classical
  have ha : τ a ≠ σ a := (hdiff a).2 (Or.inl (Setoid.refl' _ a))
  have hab : a ≠ σ a := (hσ' a).symm
  have hpts := numCircles_replace h hPQ hdiff hσ hσ'
    (fun x hx e => hx (by
      conv_lhs => rw [← e]
      rw [h.invol₁])) hr₂
  obtain ⟨hF, hsep⟩ : numCircles r₀ (repair τ a (σ a)) = numCircles r₀ τ + 1 ∧
      ¬ circleSetoid r₀ (repair τ a (σ a)) a (τ a) := by
    rcases numCircles_repair h.invol₀ h.ne₀ h.invol₁ h.ne₁ hab ha with
      ⟨-, e, -⟩ | ⟨e, -, e'⟩ | ⟨-, -, -, hno⟩
    · exact absurd hsame e
    · exact ⟨e, e'⟩
    · exact absurd ⟨ε, hε₀, hε₁, hne⟩ hno
  have hV : numCircles r₂ (repair τ a (σ a)) + 1 = numCircles r₂ τ := by
    rcases numCircles_repair h.invol₂ h.ne₂ h.invol₁ h.ne₁ hab ha with
      ⟨e, -⟩ | ⟨-, e, -⟩ | ⟨-, e, -⟩
    exacts [e, absurd e hPQ, absurd e hPQ]
  have hfirst : defect r₀ τ r₂ ≤ defect r₀ (repair τ a (σ a)) r₂ := by
    have hle : flagSetoid r₀ (repair τ a (σ a)) r₂ ≤ flagSetoid r₀ τ r₂ :=
      flagSetoid_le (fun x => flagSetoid_apply₀ _ _ _ x)
        (fun x => Quotient.exact (map_repair_eq h.invol₁ h.ne₁ hab
          (P := Quotient.mk (flagSetoid r₀ τ r₂))
          (fun y => (Quotient.sound (flagSetoid_apply₁ r₀ τ r₂ y)).symm)
          (Quotient.sound (flagSetoid_of_circle (r₂ := r₂) (Or.inl hsame))) x).symm)
        fun x => flagSetoid_apply₂ _ _ _ x
    have := Setoid.card_quotient_le_of_le hle
    have hc := Contraction.numCircles_comm (H := Φ)
    unfold defect eulerChar
    rw [hc (repair τ a (σ a)) r₂, hc τ r₂]
    omega
  obtain ⟨hcomm', hn⟩ := repair_towards h.invol₁ h.ne₁ hσ hσ' ha hcomm
  obtain ⟨hD', hle⟩ := Develops.of_commute hσ hσ' hU hshift hUσ _ _ rfl
    (isFlagSurface_repair h a (σ a)) hcomm'
    (map_repair_eq h.invol₁ h.ne₁ hab hUτ (hUσ a).symm)
    (hD.repair_of_polygon_split h hab ha hsep) (by omega)
  exact ⟨hD', hfirst.trans hle⟩

variable {Ψ : Type*} {j : Ψ → Φ} {s₀ s₁ s₂ : Perm Ψ}

/-- Of the two ends of every chain one is chosen, the same from both of its polygons. -/
private theorem IsContraction.exists_firstEnd (h : IsContraction r₀ σ r₂ j s₀ s₁ s₂) :
    ∃ first : Ψ → Prop, (∀ x, first (s₂ x) ↔ first x) ∧ ∀ x, first (s₀ x) ↔ ¬ first x := by
  classical
  have : Finite Ψ := Finite.of_injective j h.injective
  have hs := h.isFlagSurface
  obtain ⟨ρ, hρ₀, hρ₂, hρ₁⟩ := h.halves
  have hρchain : ChainEnd r₀ σ j ≤ Setoid.ker ρ := by
    refine circleSetoid_le (fun u => (hρ₀ u).symm) fun u => ?_
    by_cases hu : u ∈ Set.range j
    · rw [(h.chainStep_eq_self_iff u).2 hu]
    · show ρ u = ρ (chainStep σ j u)
      simpa [chainStep, hu] using (hρ₁ u hu).symm
  let n : Ψ → Fin (Nat.card Ψ) := fun x => Finite.equivFin Ψ (if ρ (j x) then s₂ x else x)
  let first : Ψ → Prop := fun x => n x < n (s₀ x)
  have hn₂ : ∀ x, n (s₂ x) = n x := fun x => by
    simp only [n, h.map₂, hρ₂, hs.invol₂]
    cases ρ (j x) <;> simp
  have hn₀ : ∀ x, n (s₀ x) ≠ n x := fun x e => by
    have hρ : ρ (j x) = ρ (j (s₀ x)) := hρchain (h.chain x)
    simp only [n, ← hρ, EmbeddingLike.apply_eq_iff_eq] at e
    cases hx : ρ (j x) <;> simp [hx, hs.ne₀] at e
  have hfirst₂ : ∀ x, first (s₂ x) ↔ first x := fun x => by
    simp only [first, hs.comm, hn₂]
  have hfirst₀ : ∀ x, first (s₀ x) ↔ ¬ first x := fun x => by
    simp only [first, hs.invol₀, not_lt]
    exact ⟨le_of_lt, fun e => lt_of_le_of_ne e (hn₀ x)⟩
  exact ⟨first, hfirst₂, hfirst₀⟩

/-- Every flag has the chosen end of its chain as value, when the chain has an end. -/
private theorem IsContraction.exists_chainValue (h : IsContraction r₀ σ r₂ j s₀ s₁ s₂) :
    ∃ val : Φ → Option Ψ, (∀ x, val (j x) = some x) ∧ (∀ u, val (r₂ u) = (val u).map s₂) ∧
      (∀ u, u ∉ Set.range j → val (σ u) = val u) ∧
      (∀ u x, val u = some x → ChainEnd r₀ σ j u (j x)) ∧
      ∀ u, val u = none → ∀ x, ¬ ChainEnd r₀ σ j u (j x) := by
  classical
  obtain ⟨first, hfirst₂, hfirst₀⟩ := h.exists_firstEnd
  let Val : Φ → Option Ψ → Prop := fun u o => match o with
    | some x => (u = j x) ∨ (u ∉ Set.range j ∧ ChainEnd r₀ σ j u (j x) ∧ first x)
    | none => u ∉ Set.range j ∧ ∀ x, ¬ ChainEnd r₀ σ j u (j x)
  have hVal : ∀ u, ∃ o, Val u o := by
    intro u
    by_cases hu : u ∈ Set.range j
    · obtain ⟨x, rfl⟩ := hu
      exact ⟨some x, Or.inl rfl⟩
    by_cases hx : ∃ x, ChainEnd r₀ σ j u (j x)
    · obtain ⟨x, hx⟩ := hx
      by_cases hf : first x
      · exact ⟨some x, Or.inr ⟨hu, hx, hf⟩⟩
      · exact ⟨some (s₀ x), Or.inr ⟨hu, Setoid.trans' _ hx (h.chain x), (hfirst₀ x).2 hf⟩⟩
    · exact ⟨none, hu, fun x e => hx ⟨x, e⟩⟩
  have hVal_unique : ∀ u o o', Val u o → Val u o' → o = o' := by
    rintro u (_ | x) (_ | y) e e'
    · rfl
    · rcases e' with e' | ⟨-, e', -⟩
      exacts [absurd ⟨y, e'.symm⟩ e.1, absurd e' (e.2 y)]
    · rcases e with e | ⟨-, e, -⟩
      exacts [absurd ⟨x, e.symm⟩ e'.1, absurd e (e'.2 x)]
    · rcases e with e | ⟨hu, e, hfx⟩ <;> rcases e' with e' | ⟨hu', e', hfy⟩
      · rw [h.injective (e.symm.trans e')]
      · exact absurd ⟨x, e.symm⟩ hu'
      · exact absurd ⟨y, e'.symm⟩ hu
      · rcases h.eq_or_eq_of_chain (Setoid.trans' _ (Setoid.symm' _ e) e') with rfl | rfl
        · rfl
        · exact absurd hfy (by rw [hfirst₀]; exact not_not.2 hfx)
  choose val hval using hVal
  have hval_eq : ∀ u o, Val u o → val u = o := fun u o e => hVal_unique u _ _ (hval u) e
  have hval_j : ∀ x, val (j x) = some x := fun x => hval_eq _ _ (Or.inl rfl)
  have hval₂ : ∀ u, val (r₂ u) = (val u).map s₂ := fun u => by
    refine hval_eq _ _ ?_
    have := hval u
    rcases hv : val u with _ | x <;> rw [hv] at this
    · exact ⟨fun e => this.1 ((h.mem_range_iff u).2.1 e), fun y e => this.2 (s₂ y) (by
        have := h.chainEnd_map e
        rwa [h.surface.invol₂, ← h.map₂] at this)⟩
    · rcases this with e | ⟨hu, e, hf⟩
      · exact Or.inl (by rw [h.map₂, e])
      · exact Or.inr ⟨fun e' => hu ((h.mem_range_iff u).2.1 e'),
          h.map₂ x ▸ h.chainEnd_map e, (hfirst₂ x).2 hf⟩
  have hvalσ : ∀ u, u ∉ Set.range j → val (σ u) = val u := fun u hu => by
    have hstep : ChainEnd r₀ σ j (σ u) u := by
      have e := circleSetoid_right r₀ (chainStep σ j) u
      simp only [chainStep, hu, if_false] at e
      exact Setoid.symm' _ e
    have hu' : σ u ∉ Set.range j := fun e => hu ((h.mem_range_iff u).1.1 e)
    refine hval_eq _ _ ?_
    have := hval u
    rcases hv : val u with _ | x <;> rw [hv] at this
    · exact ⟨hu', fun y e => this.2 y (Setoid.trans' _ (Setoid.symm' _ hstep) e)⟩
    · rcases this with e | ⟨-, e, hf⟩
      · exact absurd ⟨x, e.symm⟩ hu
      · exact Or.inr ⟨hu', Setoid.trans' _ hstep e, hf⟩
  have hchain : ∀ u x, val u = some x → ChainEnd r₀ σ j u (j x) := fun u x hv => by
    have := hval u
    rw [hv] at this
    rcases this with e | ⟨-, e, -⟩
    exacts [e ▸ Setoid.refl' _ _, e]
  refine ⟨val, hval_j, hval₂, hvalσ, hchain, fun u hv => ?_⟩
  have := hval u
  rw [hv] at this
  exact this.2

/-- **Leaving out points with two sides keeps a developing surface developing.** -/
theorem IsContraction.develops (h : IsContraction r₀ σ r₂ j s₀ s₁ s₂)
    (hU : ∀ φ, shift φ = U φ * (U (r₂ φ))⁻¹) (hshift : ∀ φ, shift (r₀ φ) = shift φ)
    (hUσ : ∀ φ, U (σ φ) = U φ) (hD : Develops r₀ σ r₂ shift) :
    Develops s₀ s₁ s₂ (shift ∘ j) := by
  classical
  have hs := h.isFlagSurface
  have hshift_chain : ChainEnd r₀ σ j ≤ Setoid.ker shift := by
    refine circleSetoid_le (fun u => (hshift u).symm) fun u => ?_
    by_cases hu : u ∈ Set.range j
    · rw [(h.chainStep_eq_self_iff u).2 hu]
    · show shift u = shift (chainStep σ j u)
      simp [chainStep, hu, hU, hUσ, ← (h.comm u hu).1]
  obtain ⟨val, hval_j, hval₂, hvalσ, hchain, hnone'⟩ := h.exists_chainValue
  intro H _ F' hF₁ hF₂
  let F : Φ → G → H := fun u t => (val u).elim 1 fun x => F' x t
  have hFj : ∀ x t, F (j x) t = F' x t := fun x t => by simp [F, hval_j]
  have hF : ∀ u t, F (σ u) t = F u t := fun u t => by
    by_cases hu : u ∈ Set.range j
    · obtain ⟨x, rfl⟩ := hu
      rw [← h.map₁, hFj, hFj, hF₁]
    · simp only [F, hvalσ u hu]
  have hdiff : ∀ u t, (F (r₂ u) (t * shift u))⁻¹ * F (r₀ (r₂ u)) (t * shift u) =
      (F u t)⁻¹ * F (r₀ u) t := fun u t => by
    simp only [F, h.surface.comm, hval₂]
    have hu₀ : ChainEnd r₀ σ j (r₀ u) u := Setoid.symm' _ (circleSetoid_left _ _ u)
    rcases hv : val u with _ | x
    · have hnone : val (r₀ u) = none := by
        rcases hw : val (r₀ u) with _ | y
        · rfl
        · exact absurd (Setoid.trans' _ (Setoid.symm' _ hu₀) (hchain _ y hw)) (hnone' u hv y)
      simp [hnone]
    · have hx := hchain u x hv
      obtain ⟨y, hw⟩ : ∃ y, val (r₀ u) = some y := by
        rcases hw : val (r₀ u) with _ | y
        · exact absurd (Setoid.trans' _ hu₀ hx) (hnone' (r₀ u) hw x)
        · exact ⟨y, rfl⟩
      have hxu : shift u = shift (j x) := hshift_chain hx
      simp only [hw, Option.map_some, Option.elim_some, hxu]
      rcases h.eq_or_eq_of_chain (Setoid.trans' _ (Setoid.symm' _ hx)
          (Setoid.trans' _ (Setoid.symm' _ hu₀) (hchain _ y hw))) with rfl | rfl
      · simp
      · simpa [hs.comm] using hF₂ x t
  obtain ⟨P, hP₁, hP₂, hP⟩ := hD H F hF hdiff
  refine ⟨fun x t => P (j x) t, fun x t => ?_, fun x t => ?_, fun x t => ?_⟩
  · simp only [h.map₁, hP₁]
  · simp only [Function.comp_apply, h.map₂, hP₂]
  · have he := div_eq_of_circle hP₁ hF hP (h.chainEnd_le (h.chain x)) t
    rw [hFj, hFj] at he
    calc (P (j x) t)⁻¹ * P (j (s₀ x)) t
        = (P (j x) t)⁻¹ * (P (j (s₀ x)) t * (F' (s₀ x) t)⁻¹) * F' (s₀ x) t := by group
      _ = _ := by rw [← he]; group

end NormalSurfaces.FlagMove
