/-
The limit forms with colours on a face for graphs with an edge at one vertex.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Faces.ColourShape

/-!
# Coloured forms on a face, self-loops included

In a graph with an edge from a vertex to itself this edge carries the tensor of the place, like
an edge with two colours inside a block.  So an edge is seen when it joins two vertices of one
block and has one colour, and a self-loop is never seen.  Nothing is asked of the contraction of
the tensor with the bracket.

## Main definitions

* `StatementNotions.AxelrodSinger.HasLoopShape`: the shape of the forms.
* `StatementNotions.AxelrodSinger.IsSeenEdge`: an edge between two vertices of a block with one
  colour.

## Main results

* `StatementNotions.AxelrodSinger.HasLoopShape.hasSlotShape`
* `StatementNotions.AxelrodSinger.HasLoopShape.integral_eq_zero`: the colourings without a face.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set Filter Jacobi Jacobi.PointClusters Jacobi.Diagram
open Manifold3.KKT Gauge.AxelrodSinger

noncomputable section

namespace StatementNotions.AxelrodSinger

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {m : ℕ} {ι : Type*} [DecidableEq ι]
  {cl : Option (Fin m) → ι}

/-- The forms of the coloured pairs have the shape of a face, a self-loop carries the tensor, and
the tensor is alternating; its contraction with the bracket is free. -/
structure HasLoopShape (f : BlockMap cl)
    (γ : κ → κ → Fin m → Fin m → ℝ × (Fin m → R3) →
      (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ)
    (ω : Fin m → Fin m → ℝ × (Fin m → R3) →
      (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ)
    (ρ : κ → κ → Fin m → ℝ × (Fin m → R3) →
      (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ)
    (I : Set ℝ) (U : Set (Fin m → R3)) : Prop where
  /-- The shape of a face, without condition on the contraction. -/
  colour : HasColourShape f (fun _ _ _ => 0) γ ω ρ I U
  /-- A self-loop carries the tensor. -/
  loop : ∀ t ∈ I, ∀ q ∈ f.genericSet U, ∀ ξ ζ a, γ ξ ζ a a (t, q) = ρ ξ ζ a (t, q)
  /-- The tensor is alternating. -/
  alternating : ∀ t ∈ I, ∀ q ∈ f.genericSet U, ∀ ξ ζ a x y,
    ρ ξ ζ a (t, q) y x = -ρ ξ ζ a (t, q) x y

/-- The edge of the slot `h` joins two vertices of one block and has one colour at both ends. -/
def IsSeenEdge (f : BlockMap cl) (p : Fin m × Fin 3 → Fin m × Fin 3) (c : Fin m × Fin 3 → κ)
    (h : Fin m × Fin 3) : Prop :=
  (p h).1 ≠ h.1 ∧ IsSeen f p c h

namespace HasLoopShape

variable {f : BlockMap cl}
  {γ : κ → κ → Fin m → Fin m → ℝ × (Fin m → R3) →
    (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ}
  {ω : Fin m → Fin m → ℝ × (Fin m → R3) →
    (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ}
  {ρ : κ → κ → Fin m → ℝ × (Fin m → R3) →
    (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ}
  {I : Set ℝ} {U : Set (Fin m → R3)} (hγ : HasLoopShape f γ ω ρ I U) {t : ℝ} (ht : t ∈ I)
  {p : Fin m × Fin 3 → Fin m × Fin 3} (c : Fin m × Fin 3 → κ)
include hγ ht

/-- The form of a seen edge is the scalar form. -/
theorem colouringForms_of_seen {q : Fin m → R3} (hq : q ∈ f.genericSet U) {h : Fin m × Fin 3}
    (hs : IsSeenEdge f p c h) : colouringForms p γ c h (t, q) = ω h.1 (p h).1 (t, q) := by
  rw [colouringForms, ← hs.2.2, hγ.colour.block t ht q hq _ _ _ _ hs.1.symm hs.2.1, if_pos rfl,
    hγ.colour.rho_self ht hq]
  exact ContinuousLinearMap.ext fun x => ContinuousLinearMap.ext fun y => by simp

/-- The form of an unseen edge inside a block is the tensor. -/
theorem colouringForms_of_unseen {q : Fin m → R3} (hq : q ∈ f.genericSet U) {h : Fin m × Fin 3}
    (hb : f.first (some (p h).1) = f.first (some h.1)) (hs : ¬IsSeenEdge f p c h) :
    colouringForms p γ c h (t, q) = ρ (c h) (c (p h)) h.1 (t, q) := by
  by_cases hl : (p h).1 = h.1
  · rw [colouringForms, hl, hγ.loop t ht q hq]
  · rw [colouringForms, hγ.colour.block t ht q hq _ _ _ _ (Ne.symm hl) hb,
      if_neg fun e => hs ⟨hl, hb, e⟩]
    exact ContinuousLinearMap.ext fun x => ContinuousLinearMap.ext fun y => by simp

/-- The tensor read from the other end. -/
theorem rho_swap {q : Fin m → R3} (hq : q ∈ f.genericSet U) (ξ ζ : κ) (a : Fin m)
    (x y : ℝ × (Fin m → R3)) : ρ ζ ξ a (t, q) x y = ρ ξ ζ a (t, q) y x := by
  rw [hγ.colour.rho_antisymm t ht q hq, hγ.alternating t ht q hq ξ ζ a x y]
  rfl

/-- **The forms of a colouring have the shape of a face**, seen where one colour joins two
vertices of a block. -/
theorem hasSlotShape (hp : Function.Involutive p) :
    f.HasSlotShape p (IsSeenEdge f p c) (colouringForms p γ c) t U where
  finite := hγ.colour.finite
  seen_pair h hs := ⟨by rw [hp h]; exact hs.1.symm, by rw [hp h]; exact hs.2.1.symm,
    by rw [hp h]; exact hs.2.2.symm⟩
  seen_block _ hs := hs.2.1
  symm q hq h x y := by
    by_cases hl : (p h).1 = h.1
    · simp only [colouringForms, hp h, hl, hγ.loop t ht q hq]
      exact hγ.rho_swap ht hq _ _ _ _ _
    · simp only [colouringForms, hp h]
      exact hγ.colour.symm t ht q hq _ _ h.1 (p h).1 (Ne.symm hl) x y
  killed q hq h u hu hs := by
    by_cases hb : f.first (some (p h).1) = f.first (some h.1)
    · by_cases hc : IsSeenEdge f p c h
      · rw [hγ.colouringForms_of_seen ht c hq hc]
        refine hγ.colour.scalar.killed t ht q hq _ _ hc.1.symm _ ?_
        unfold BlockMap.Invisible
        rw [if_neg (not_or.2 ⟨hγ.colour.finite _, hγ.colour.finite _⟩)]
        exact ⟨rfl, hu _, hu _, fun _ => hs hc⟩
      · rw [hγ.colouringForms_of_unseen ht c hq hb hc]
        exact hγ.colour.rho_killed t ht q hq _ _ _ u hu
    · exact hγ.colour.killed t ht q hq _ _ _ _ hb u hu
  ray h h' hs hs' hb g s hs0 hg q hq hgq x y := by
    rw [hγ.colouringForms_of_seen ht c hgq hs', hγ.colouringForms_of_seen ht c hq hs]
    exact hγ.colour.scalar.inner t ht h.1 (p h).1 h'.1 (p h').1 hs.1.symm hs'.1.symm hs.2.1 hb
      (hs'.2.1.trans hb) (hγ.colour.finite _) g s hs0 hg q hq hgq x y
  place h hs g hg q hq hgq x y := by
    by_cases hb : f.first (some (p h).1) = f.first (some h.1)
    · rw [hγ.colouringForms_of_unseen ht c hgq hb hs, hγ.colouringForms_of_unseen ht c hq hb hs]
      exact hγ.colour.rho_map t ht _ _ _ g (fun w => (hg w).1) q hq hgq x y
    · exact hγ.colour.cross t ht _ _ h.1 (p h).1 h.1 (p h).1 hb rfl rfl g hg q hq hgq x y

omit hγ ht p c in
/-- **The colourings without a face.**  For a connected graph, self-loops allowed, the integral of
a face vanishes unless the face is a pair of vertices with exactly one seen edge between them, or
the block of all vertices with every edge seen. -/
theorem integral_eq_zero {D : Diagram (Fin m) Empty} (hconn : D.Connected)
    {T : Finset (Fin m × Fin 3)} (hp : Function.Involutive D.slotPair)
    (hT : ∀ h, h ∈ T ↔ D.slotPair h ∉ T) (hγ : HasLoopShape f γ ω ρ I U) (ht : t ∈ I)
    {W : (Fin m → R3) → ℝ} (hWU : tsupport W ⊆ U) (hf : f.Nontrivial)
    {c : Fin m × Fin 3 → κ}
    (hpair : ∀ v w, f.IsPairFace v w → ¬∃! i, IsSeenEdge f D.slotPair c (v, i))
    (hfull : ¬(f.IsFullFace ∧ ∀ h, IsSeenEdge f D.slotPair c h))
    (hi : Integrable (f.faceDensity hp hT W (colouringForms D.slotPair γ c) t)) :
    ∫ q, f.faceDensity hp hT W (colouringForms D.slotPair γ c) t q = 0 := by
  classical
  have hfin := hγ.colour.finite
  have hδ := hγ.hasSlotShape ht c hp
  have hzero : (∀ q ∈ f.genericSet U, ∀ ℓ,
      fluxDensity hp hT (colouringForms D.slotPair γ c) (t, q) ℓ = 0) →
      ∫ q, f.faceDensity hp hT W (colouringForms D.slotPair γ c) t q = 0 := fun h =>
    integral_eq_zero_of_ae (f.faceDensity_ae_eq_zero hp hT hWU h)
  by_cases htwo : ∃ a b, f.first a ≠ a ∧ f.first b ≠ b ∧ f.first a ≠ f.first b
  · obtain ⟨a, b, ha, hb, hab⟩ := htwo
    exact hzero fun q hq ℓ => f.slotFlux_eq_zero_of_two_blocks hp hT hδ hq ha hb hab ℓ
  push Not at htwo
  obtain ⟨a₀, ha₀⟩ := hf
  obtain ⟨v, hv⟩ : ∃ v, f.first a₀ = some v := Option.ne_none_iff_exists'.1 fun e => by
    rcases a₀ with _ | u
    · exact ha₀ e
    · exact hfin u e
  have hvfix : f.first (some v) = some v := by rw [← hv, f.idem]
  have hmoved : ∀ u, f.first (some u) ≠ some u → f.first (some u) = some v := fun u hu =>
    (htwo _ _ hu ha₀).trans hv
  obtain ⟨w, hwv, hw⟩ : ∃ w, w ≠ v ∧ f.first (some w) = some v := by
    rcases a₀ with _ | u
    · exact absurd (f.first_none) ha₀
    · exact ⟨u, fun e => ha₀ (e ▸ hvfix), hv⟩
  -- a vertex with exactly one unseen slot
  by_cases hone : ∃ u i₀, f.first (some u) = some v ∧ ¬IsSeenEdge f D.slotPair c (u, i₀) ∧
      ∀ k, k ≠ i₀ → IsSeenEdge f D.slotPair c (u, k)
  · obtain ⟨u, i₀, -, h0, hk⟩ := hone
    refine f.integral_eq_zero_of_one_unseen hp hT hδ h0 hk (fun k hl => ?_) hWU hi
    by_cases e : k = i₀
    · subst e
      have hne : (D.slotPair (u, k)).2 ≠ k := fun e' =>
        Vacuum.slotPair_ne D (u, k) (Prod.ext hl e')
      have h1 := hδ.seen_pair _ (hk _ hne)
      rw [show ((u, (D.slotPair (u, k)).2) : Fin m × Fin 3) = D.slotPair (u, k) from
        Prod.ext hl.symm rfl, hp] at h1
      exact h0 h1
    · exact (hk k e).1 hl
  push Not at hone
  by_cases hall : ∀ u, f.first (some u) = some v → ∀ i, IsSeenEdge f D.slotPair c (u, i)
  · -- everything is seen: the block is the whole graph
    have hS : ∀ u, f.first (some u) = some v := first_eq_of_closed_block hconn hvfix fun s hs =>
      ((hall s.1 hs s.2).2.1).trans hs
    exact absurd ⟨⟨v, hS⟩, fun h => hall h.1 (hS _) h.2⟩ hfull
  push Not at hall
  obtain ⟨u, hu, i, hui⟩ := hall
  obtain ⟨j, hji, huj⟩ := hone u i hu hui
  obtain ⟨k, hk3⟩ := (by decide : ∀ i j : Fin 3, i ≠ j → ∃ k, ∀ l, l = i ∨ l = j ∨ l = k) i j
    (Ne.symm hji)
  have hkind : ∀ l, IsSeenEdge f D.slotPair c (u, l) → l = k := fun l hl => by
    rcases hk3 l with rfl | rfl | rfl
    · exact absurd hl hui
    · exact absurd hl huj
    · rfl
  -- a vertex without seen edge
  by_cases hk : IsSeenEdge f D.slotPair c (u, k)
  swap
  · obtain ⟨u', hu'v, hu'⟩ : ∃ u', u' ≠ u ∧ f.first (some u') = some v := by
      rcases eq_or_ne v u with e | e
      · exact ⟨w, e ▸ hwv, hw⟩
      · exact ⟨v, e, hvfix⟩
    exact hzero fun q hq ℓ => f.slotFlux_eq_zero_of_unseen hp hT hδ hq hu'v (hu'.trans hu.symm)
      (fun l hl => hk (hkind l hl ▸ hl)) ℓ
  set n := (D.slotPair (u, k)).1 with hn
  have hnS : f.first (some n) = some v := hk.2.1.trans hu
  have hnu : n ≠ u := hk.1
  -- a third member
  by_cases hz : ∃ z, z ≠ u ∧ z ≠ n ∧ f.first (some z) = some v
  · obtain ⟨z, hzu, hzn, hzS⟩ := hz
    exact hzero fun q hq ℓ => f.slotFlux_eq_zero_of_neighbour hp hT hδ hq (hnS.trans hu.symm)
      (hzS.trans hu.symm) hnu hzu hzn (fun l hl => by rw [hkind l hl]) ℓ
  -- a pair with one seen edge
  push Not at hz
  have hvw : (u = v ∧ n = w) ∨ (u = w ∧ n = v) := by
    rcases eq_or_ne u v with e | e
    · refine Or.inl ⟨e, ?_⟩
      by_contra hne
      exact hz w (fun e' => hwv (e'.trans e)) (Ne.symm hne) hw
    · have hnv : n = v := by
        by_contra hne
        exact hz v (Ne.symm e) (Ne.symm hne) hvfix
      refine Or.inr ⟨?_, hnv⟩
      by_contra hne
      exact hz w (Ne.symm hne) (fun e' => hwv (e'.trans hnv)) hw
  have hpf : f.IsPairFace v w := by
    refine ⟨hwv.symm, hw, fun a ha => ?_⟩
    rcases a with _ | z
    · exact absurd f.first_none ha
    · have hzv : z ≠ v := fun e => ha (e ▸ hvfix)
      refine congrArg some (by_contra fun hne => ?_)
      rcases hvw with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact hz z (e1 ▸ hzv) (e2 ▸ hne) (hmoved z ha)
      · exact hz z (e1 ▸ hne) (e2 ▸ hzv) (hmoved z ha)
  refine absurd ?_ (hpair v w hpf)
  rcases hvw with ⟨e1, -⟩ | ⟨e1, e2⟩
  · subst e1
    exact ⟨k, hk, hkind⟩
  · subst e1
    refine ⟨(D.slotPair (u, k)).2, ?_, fun l hl => ?_⟩
    · have := hδ.seen_pair _ hk
      rwa [show D.slotPair (u, k) = (v, (D.slotPair (u, k)).2) from Prod.ext e2 rfl] at this
    · have h1 := hδ.seen_pair _ hl
      have h2 : (D.slotPair (v, l)).1 = u := by
        by_contra hne
        exact hz _ hne (fun e' => hl.1 (e'.trans e2)) (hl.2.1.trans hvfix)
      have h3 : D.slotPair (v, l) = (u, k) := Prod.ext h2 (by
        rw [show D.slotPair (v, l) = (u, (D.slotPair (v, l)).2) from Prod.ext h2 rfl] at h1
        exact hkind _ h1)
      rw [← h3, hp]

end HasLoopShape

end StatementNotions.AxelrodSinger

end
