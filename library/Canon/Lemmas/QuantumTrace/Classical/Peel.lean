/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Classical.PeelHeights
import Canon.Lemmas.QuantumTrace.Classical.SeparatedExchange
import Canon.Lemmas.QuantumTrace.Classical.SeparatedTop

/-!
# Peeling an arc off a separated family of vertical arcs at `r² = 1`

Let a family of vertical bands over regular arcs of a smooth triangle be a stated tangle which
is separated (`Skein.IsSeparatedArcs`): the arcs are simple and may cross each other, two arcs
which meet being wholly separated in height, the lower one being given by a relation `below`.
If `r² = 1` and the ends are transversal to the boundary, an arc `j₀` with no arc above it
along `below` is a left factor: the class of the family in the stated skein algebra is the
class of the arc `j₀` alone, with its own heights, times the class of the other arcs.

The ends of `j₀` need not be the highest ends of their boundary components.  The proof counts
the pairs of an end of `j₀` and a higher end of another arc on the same boundary component
(`Skein.endsAbove`).  If there is none, the arc `j₀` can be moved wholly above the others
without changing the orders of the ends
(`Skein.StatedSkein.mk_verticalBand_eq_mul_of_isSeparatedArcs_of_forall_end_lt`).  Otherwise the
highest end of `j₀` which has an end above it is raised just above the next end of its
component (`Skein.StatedSkein.exists_update_of_endsAbove_nonempty`): the family stays separated
along `below`, since `j₀` only rises; its class does not change, by the exchange of two
consecutive ends at `r² = 1`
(`Skein.StatedSkein.mk_verticalBand_exchange_of_isSeparatedArcs`); the number of pairs drops;
and neither factor sees the move (`Skein.StatedSkein.mk_single_eq_and_mk_succAbove_eq`).

## Main statements

* `Skein.StatedSkein.exists_update_of_endsAbove_nonempty`: one exchange of the peeling.
* `Skein.StatedSkein.mk_verticalBand_eq_mul_of_isSeparatedArcs`: an arc with no arc above it is
  a left factor at `r² = 1`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

section Peel

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- The pairs `(e, c)` for which the end `c`, of another arc than `j₀`, lies above the end `e`
of the arc `j₀` on the same connected component of the boundary. -/
def endsAbove {m : ℕ} (γ : Fin m → ℝ → S) (η : Fin m → ℝ → ℝ) (j₀ : Fin m) :
    Set (Bool × (Fin m × Bool)) :=
  {x | x.2.1 ≠ j₀ ∧
    connectedComponentIn ((𝓡∂ 2).boundary S) (γ x.2.1 (endParam x.2.2)) =
      connectedComponentIn ((𝓡∂ 2).boundary S) (γ j₀ (endParam x.1)) ∧
    η j₀ (endParam x.1) < η x.2.1 (endParam x.2.2)}

variable {m : ℕ} {γ : Fin (m + 1) → ℝ → S}

/-- **One exchange of the peeling.**  Let the arc `j₀` of a separated family of vertical arcs in
a triangle have no arc above it along `below`, and let some end of another arc lie above an end
of `j₀` on its boundary component.  Then the heights of `j₀` can be raised, the other arcs
keeping theirs, so that the family stays a separated stated tangle, of a quarter of the width,
with the same class at `r² = 1`, the two ends of `j₀` in the same order, and fewer ends of
other arcs above the ends of `j₀`. -/
theorem StatedSkein.exists_update_of_endsAbove_nonempty [T2Space S]
    {F E : Type*} [Subsingleton F]
    {o : Manifold.Orientation (𝓡∂ 2) S} {lam : Surface.IdealTriangulation S F E}
    (hlam : lam.IsSmooth (𝓡∂ 2) o) (f : F) (hf : Function.Injective (lam.side f))
    (R : Type*) [CommRing R] (r : Rˣ) (hr : r ^ 2 = 1)
    {η : Fin (m + 1) → ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hγ : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (γ j) (Icc 0 1))
    (hγ' : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ j) (Icc 0 1) t ≠ 0)
    (hη : ∀ j, ContDiffOn ℝ ∞ (η j) (Icc 0 1))
    {below : Fin (m + 1) → Fin (m + 1) → Prop} (hsep : IsSeparatedArcs γ η ρ below)
    (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i : Fin 0 => i.elim0)
      fun j => verticalBand (γ j) (η j) ρ)
    (htr : ∀ p : Fin (m + 1) × Bool, IsTransverseEnd (γ p.1) (endParam p.2))
    (σ : Fin (m + 1) → Bool → ℤˣ) (j₀ : Fin (m + 1)) (htop : ∀ j, ¬below j₀ j)
    (hne : (endsAbove γ η j₀).Nonempty) :
    ∃ (η' : Fin (m + 1) → ℝ → ℝ)
      (h' : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i : Fin 0 => i.elim0)
        fun j => verticalBand (γ j) (η' j) (ρ / 4)),
      (∀ j, ContDiffOn ℝ ∞ (η' j) (Icc 0 1)) ∧ IsSeparatedArcs γ η' (ρ / 4) below ∧
      (∀ j, j ≠ j₀ → η' j = η j) ∧
      (∀ e e' : Bool,
        connectedComponentIn ((𝓡∂ 2).boundary S) (γ j₀ (endParam e)) =
          connectedComponentIn ((𝓡∂ 2).boundary S) (γ j₀ (endParam e')) →
        (η j₀ (endParam e) < η j₀ (endParam e') ↔
          η' j₀ (endParam e) < η' j₀ (endParam e'))) ∧
      (endsAbove γ η' j₀).ncard < (endsAbove γ η j₀).ncard ∧
      StatedSkein.mk o R r (StatedTangle.ofParam h σ) =
        StatedSkein.mk o R r (StatedTangle.ofParam h' σ) := by
  classical
  have hIcc : ∀ b : Bool, endParam b ∈ Icc (0 : ℝ) 1 := fun b => by cases b <;> simp [endParam]
  -- the components and the heights of the ends
  set κ : Fin (m + 1) × Bool → Set S := fun p =>
    connectedComponentIn ((𝓡∂ 2).boundary S) (γ p.1 (endParam p.2)) with hκ
  set H : Fin (m + 1) × Bool → ℝ := fun p => η p.1 (endParam p.2) with hH
  have hgap : ∀ p q, p ≠ q → κ p = κ q → 2 * ρ < |H p - H q| := fun p q hpq e =>
    h.two_mul_lt_abs_sub_of_verticalBand hρ hpq e
  -- the highest end of `j₀` with an end above it, and the lowest end above it
  obtain ⟨⟨e, c₁⟩, hx₁, hmax⟩ := Set.exists_max_image (endsAbove γ η j₀)
    (fun x => η j₀ (endParam x.1)) (Set.toFinite _) hne
  obtain ⟨⟨e', c⟩, ⟨hx₀, hx₀e⟩, hmin⟩ := Set.exists_min_image {x ∈ endsAbove γ η j₀ | x.1 = e}
    (fun x => H x.2) (Set.toFinite _) ⟨(e, c₁), hx₁, rfl⟩
  simp only at hx₀e
  subst hx₀e
  obtain ⟨hcj, hca, hlt⟩ := hx₀
  simp only at hcj hca hlt hmax hmin
  set a : Fin (m + 1) × Bool := (j₀, e') with ha
  have hac : κ c = κ a := hca
  have hlt' : H a < H c := hlt
  have hcons : ∀ d, κ d = κ a → ¬(H a < H d ∧ H d < H c) := by
    rintro d hd ⟨h1, h2⟩
    by_cases hdj : d.1 = j₀
    · by_cases hde : d.2 = e'
      · have : d = a := Prod.ext hdj hde
        rw [this] at h1
        exact lt_irrefl _ h1
      · -- the other end of `j₀`: it has `c` above it, and is higher than the chosen end
        have hd' : d = (j₀, d.2) := Prod.ext hdj rfl
        have hmem : ((d.2, c) : Bool × (Fin (m + 1) × Bool)) ∈ endsAbove γ η j₀ := by
          refine ⟨hcj, ?_, ?_⟩
          · have : κ c = κ d := hac.trans hd.symm
            rw [hd'] at this
            exact this
          · have := h2
            rw [hd'] at this
            exact this
        have := hmax _ hmem
        rw [hd'] at h1
        exact absurd h1 (not_lt.2 this)
    · have hmem : ((e', d) : Bool × (Fin (m + 1) × Bool)) ∈
          {x ∈ endsAbove γ η j₀ | x.1 = e'} := ⟨⟨hdj, hd, h1⟩, rfl⟩
      exact absurd h2 (not_lt.2 (hmin _ hmem))
  -- the new heights: the end `a` goes just above `c`
  set δ : ℝ := H c + ρ - H a with hδ
  have hδ0 : 0 ≤ δ := by
    rw [hδ]
    linarith
  set η' : Fin (m + 1) → ℝ → ℝ :=
    Function.update η j₀ fun t => η j₀ t + δ * endBump e' t with hη'def
  set H' : Fin (m + 1) × Bool → ℝ := fun p => η' p.1 (endParam p.2) with hH'
  have hH'ne : ∀ p, p ≠ a → H' p = H p := by
    intro p hp
    by_cases hpj : p.1 = j₀
    · have hp2 : p.2 = !e' := by
        have : p.2 ≠ e' := fun e => hp (Prod.ext hpj e)
        revert this
        cases p.2 <;> cases e' <;> simp
      simp only [hH', hH, hη'def]
      rw [hpj, Function.update_self, hp2, endBump_endParam_not, mul_zero, add_zero]
    · simp only [hH', hH, hη'def]
      rw [Function.update_of_ne hpj]
  have hH'a : H' a = H c + ρ := by
    simp only [hH', hη'def, ha]
    rw [Function.update_self, endBump_endParam, mul_one, hδ]
    simp only [hH, ha]
    ring
  obtain ⟨hord, hgap', hkeep⟩ := order_of_raise κ hρ hac hlt' hgap hcons hH'ne hH'a
  have hρ4 : 0 < ρ / 4 := by positivity
  have hsep' : IsSeparatedArcs γ η' (ρ / 4) below :=
    hsep.update_add htop (fun t ht => mul_nonneg hδ0 (endBump_nonneg _ ht)) (by linarith)
  have hη'' : ∀ j, ContDiffOn ℝ ∞ (η' j) (Icc 0 1) :=
    contDiffOn_update_add hη j₀ (contDiff_const.mul (contDiff_endBump _))
  have h' : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i : Fin 0 => i.elim0)
      fun j => verticalBand (γ j) (η' j) (ρ / 4) :=
    hsep'.isTangleParam hρ4 hγ hγ' hη'' (fun j t ht => h.verticalBand_mem_boundary_iff j ht)
      h.verticalBand_end_mem hgap'
  refine ⟨η', h', hη'', hsep', fun j hj => Function.update_of_ne hj _ _, ?_, ?_, ?_⟩
  · -- the two ends of `j₀` keep their order
    intro e₁ e₂ he
    by_cases h12 : e₁ = e₂
    · subst h12
      exact ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩
    · by_cases h1 : e₁ = e'
      · subst h1
        have hp : ((j₀, e₂) : Fin (m + 1) × Bool) ≠ a := fun e => h12 (congrArg Prod.snd e).symm
        exact (hkeep (j₀, e₂) he.symm hp fun e => hcj (congrArg Prod.fst e).symm).1
      · have h2 : e₂ = e' := by
          revert h12 h1
          cases e₁ <;> cases e₂ <;> cases e' <;> simp
        subst h2
        have hp : ((j₀, e₁) : Fin (m + 1) × Bool) ≠ a := fun e => h1 (congrArg Prod.snd e)
        exact (hkeep (j₀, e₁) he hp fun e => hcj (congrArg Prod.fst e).symm).2
  · -- fewer ends above the ends of `j₀`
    refine Set.ncard_lt_ncard ⟨?_, fun hsub => ?_⟩ (Set.toFinite _)
    · rintro ⟨e₁, d⟩ ⟨hdj, hd, hdlt⟩
      simp only at hdj hd hdlt
      refine ⟨hdj, hd, ?_⟩
      have hda : d ≠ a := fun e => hdj (congrArg Prod.fst e)
      have hdlt' : H' (j₀, e₁) < H' d := hdlt
      rw [hH'ne d hda] at hdlt'
      change H (j₀, e₁) < H d
      by_cases he1 : e₁ = e'
      · subst he1
        rw [hH'a] at hdlt'
        linarith
      · rw [hH'ne (j₀, e₁) fun e => he1 (congrArg Prod.snd e)] at hdlt'
        exact hdlt'
    · have hmem : ((e', c) : Bool × (Fin (m + 1) × Bool)) ∈ endsAbove γ η' j₀ :=
        hsub ⟨hcj, hca, hlt⟩
      have h3 : H' a < H' c := hmem.2.2
      rw [hH'a, hH'ne c fun e => hcj (congrArg Prod.fst e)] at h3
      linarith
  · -- the exchange of `a` and `c`
    have hne' : γ a.1 (endParam a.2) ≠ γ c.1 (endParam c.2) := by
      intro e
      rcases hsep.below_or_below j₀ c.1 (Ne.symm hcj) _ (hIcc e') _ (hIcc c.2) e with hb | hb
      · exact htop _ hb
      · have h4 : H c + 2 * ρ < H a := hsep.add_lt c.1 j₀ hb _ (hIcc c.2) _ (hIcc e')
        linarith
    exact StatedSkein.mk_verticalBand_exchange_of_isSeparatedArcs hlam f hf R r hr hρ hρ4 hγ hγ'
      hη hη'' hsep hsep' h h' σ (a := a) (b := c) hne' hac.symm (htr a) (htr c) hlt' hcons hord

/-- **An arc with no arc above it is a left factor at `r² = 1`.**  Let a family of vertical
bands over regular arcs of a smooth triangle, with ends transversal to the boundary, be a stated
tangle which is separated along the relation `below`, and let no arc be above the arc `j₀`
along `below`.  If `r² = 1`, the class of the family in the stated skein algebra is the class of
the arc `j₀` alone times the class of the other arcs, each with its own heights and states. -/
theorem StatedSkein.mk_verticalBand_eq_mul_of_isSeparatedArcs [T2Space S]
    {F E : Type*} [Subsingleton F]
    {o : Manifold.Orientation (𝓡∂ 2) S} {lam : Surface.IdealTriangulation S F E}
    (hlam : lam.IsSmooth (𝓡∂ 2) o) (f : F) (hf : Function.Injective (lam.side f))
    (R : Type*) [CommRing R] (r : Rˣ) (hr : r ^ 2 = 1)
    {η : Fin (m + 1) → ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hγ : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (γ j) (Icc 0 1))
    (hγ' : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ j) (Icc 0 1) t ≠ 0)
    (hη : ∀ j, ContDiffOn ℝ ∞ (η j) (Icc 0 1))
    {below : Fin (m + 1) → Fin (m + 1) → Prop} (hsep : IsSeparatedArcs γ η ρ below)
    (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i : Fin 0 => i.elim0)
      fun j => verticalBand (γ j) (η j) ρ)
    (htr : ∀ p : Fin (m + 1) × Bool, IsTransverseEnd (γ p.1) (endParam p.2))
    (σ : Fin (m + 1) → Bool → ℤˣ) (j₀ : Fin (m + 1)) (htop : ∀ j, ¬below j₀ j) :
    StatedSkein.mk o R r (StatedTangle.ofParam h σ) =
      StatedSkein.mk o R r (StatedTangle.ofParam (h.verticalBand_single j₀) fun _ => σ j₀) *
        StatedSkein.mk o R r (StatedTangle.ofParam (h.verticalBand_succAbove j₀)
          fun j => σ (j₀.succAbove j)) := by
  obtain ⟨n, hn⟩ : ∃ n, (endsAbove γ η j₀).ncard ≤ n := ⟨_, le_rfl⟩
  induction n using Nat.strong_induction_on generalizing η ρ with
  | _ n ih =>
    by_cases hne : (endsAbove γ η j₀).Nonempty
    · -- one exchange, then the family with fewer ends above those of `j₀`
      obtain ⟨η', h', hη', hsep', hrest, hown, hcard, hmk⟩ :=
        StatedSkein.exists_update_of_endsAbove_nonempty hlam f hf R r hr hρ hγ hγ' hη hsep h htr
          σ j₀ htop hne
      have hρ4 : 0 < ρ / 4 := by positivity
      obtain ⟨e1, e2⟩ := StatedSkein.mk_single_eq_and_mk_succAbove_eq o R r hρ hρ4 hγ hγ' hη hη'
        hsep hsep' h h' σ j₀ hrest hown
      rw [hmk, ih _ (lt_of_lt_of_le hcard hn) hρ4 hη' hsep' h' le_rfl, e1, e2]
    · -- no end above the ends of `j₀`
      refine StatedSkein.mk_verticalBand_eq_mul_of_isSeparatedArcs_of_forall_end_lt o R r hρ hγ hγ'
        hη hsep h σ j₀ htop fun e c hc hcomp => ?_
      have h1 : ¬η j₀ (endParam e) < η c.1 (endParam c.2) := fun hlt =>
        hne ⟨(e, c), hc, hcomp.symm, hlt⟩
      have h2 := h.two_mul_lt_abs_sub_of_verticalBand hρ (p := c) (q := (j₀, e))
        (fun e' => hc (congrArg Prod.fst e')) hcomp.symm
      rcases lt_abs.1 h2 with h3 | h3
      · linarith [not_lt.1 h1]
      · linarith

end Peel

end Skein
