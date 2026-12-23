/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.MullerBasisProof.Corners.CutChain
import Canon.Lemmas.Skein.MullerBasisProof.Corners.FanPath
import Canon.Lemmas.Skein.MullerBasisProof.Corners.Tracking

/-!
# The arcs around a fan are the ones of smallest rank

Let a normal system of the closure of a glued space `S` have the corner numbers `x`, and let one
of its arcs in `S` start on the boundary side which leaves a cusp, at the point of rank `r` from
the cusp.  The arc goes around the fan of the cusp if and only if `r` is less than the corner
numbers of all the corners of the fan.

## Main statements

* `Surface.ClosurePattern.isFanPath_of_rank_lt`,
  `Surface.ClosurePattern.rank_lt_of_isFanPath`.
-/

universe u t

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Surface.ClosurePattern

open IdealRealization

variable {F : Type u} {E : Type t} {side₀ : F → Fin 3 → E} {P : ClosurePattern side₀}
  [Finite F] [hs₀ : Fact (SideLeTwo side₀)] {hsurj : ∀ e, ∃ f k, side₀ f k = e}
  {δ : ℝ → IdealRealization P.side} {C : Set (IdealRealization P.side)} {m : ℕ} {τ : ℤ → ℝ}
  {f : ℤ → P.Face} {a b : ℤ → Fin 3} {y : ℤ → ℝ → Fin 3 → ℝ} {x : P.Face → Fin 3 → ℕ}
  {g : ℝ → IdealRealization side₀} {t₂ : ℝ} {r n : ℕ} {c₀ : (F ⊕ F) × Fin 3} {a' : ℕ → F}
  {k' : ℕ → Fin 3}

/-- An arc of rank `r` less than the corner numbers of a fan goes around the fan, and it arrives
with the rank `r` from the other end of the last side. -/
theorem isFanPath_of_rank_lt
    (h : (P.triangulation hsurj).IsCutStructure δ m τ f a b y) (hC : range δ ⊆ C)
    (hfin : ∀ f k, ((P.triangulation hsurj).sideParams C f k).Finite)
    (hF : ∀ j, IsForcedPair (fun k => ((P.triangulation hsurj).sideParams C (f j) k).ncard) (a j)
      ((P.triangulation hsurj).sideRank C (f j) (a j) (y j (τ j) (a j + 1))) (b j)
      ((P.triangulation hsurj).sideRank C (f j) (b j) (y j (τ (j + 1)) (b j + 1))))
    (hN : ∀ f k, ((P.triangulation hsurj).sideParams C f k).ncard = x f k + x f (k + 1))
    (ht : τ 0 < t₂) (hg : ∀ s ∈ Icc (0 : ℝ) 1, P.incl (g s) = δ (τ 0 + s * (t₂ - τ 0)))
    (h1 : g 1 ∈ (𝓡∂ 2).boundary (IdealRealization side₀))
    (hint : ∀ s ∈ Ioo (0 : ℝ) 1, g s ∉ (𝓡∂ 2).boundary (IdealRealization side₀))
    (hfan : IsBoundaryFan hs₀.out c₀ n a' k') (h0 : (f 0, a 0) = (Sum.inl (a' 0), k' 0))
    (hr : (P.triangulation hsurj).sideRank C (f 0) (a 0) (y 0 (τ 0) (a 0 + 1)) = r)
    (hx : ∀ i < n, r < x (Sum.inl (a' i)) (k' i)) :
    IsFanPath side₀ n a' k' g ∧ τ n = t₂ ∧ ∃ X : idealTriangle,
      (X : Fin 3 → ℝ) (k' (n - 1) + 2 + 2) = 0 ∧
      g 1 = IdealRealization.mk side₀ (a' (n - 1)) X ∧
      (P.triangulation hsurj).sideRank C (Sum.inl (a' (n - 1))) (k' (n - 1) + 2)
          ((X : Fin 3 → ℝ) (k' (n - 1) + 2 + 1)) + r + 1 =
        ((P.triangulation hsurj).sideParams C (Sum.inl (a' (n - 1))) (k' (n - 1) + 2)).ncard := by
  obtain ⟨N, f₀, X, hend, hf₀, hch, hlt, -, hfst, hlst⟩ :=
    exists_isCrossingChain_of_isCutStructure h ht hg h1 hint
  have hrun := fun i => h.corner_run hC hfin hF hN (g := fun i => Sum.inl (a' i)) (l := k')
    (fun i hi => by
      obtain ⟨hne, hse⟩ := partner_spec (hfan.not_isBoundarySide i hi)
      rw [hfan.partner_eq i hi] at hne hse
      exact ⟨congrArg Label.old hse.symm, fun e => hne (by
        simp only [Prod.mk.injEq, Sum.inl.injEq] at e
        rw [e.1, e.2])⟩) h0 hr hx i
  have hi0 := hfan.pos
  have hface : ∀ i, i < n → i ≤ N → f₀ i = a' i ∧ b i = k' i + 2 := by
    intro i hi hiN
    obtain ⟨e1, -, e3, -⟩ := hrun i hi
    obtain ⟨ef, ea⟩ := Prod.mk.inj e1
    rw [hf₀ i hiN] at ef
    exact ⟨Sum.inl_injective ef, by rw [e3, ea]⟩
  -- the chain has as many pieces as the fan
  have hNn : N = n - 1 := by
    rcases lt_trichotomy N (n - 1) with hlt' | heq | hgt
    · obtain ⟨e1, e2⟩ := hface N (by omega) le_rfl
      have hz := hch.eq_mk N le_rfl 1 ⟨(hch.time_mem (i := N) (by omega)).2, hch.finish.ge⟩
      rw [hz, mk_mem_boundary_iff] at h1
      obtain ⟨l, hl, hb⟩ := h1
      obtain rfl : (b N : Fin 3) = l := side_unique (X N 1).2 hlst hl
      rw [e1, e2] at hb
      exact absurd hb (hfan.not_isBoundarySide N (by omega))
    · exact heq
    · obtain ⟨e1, e2⟩ := hface (n - 1) (by omega) hgt.le
      have := hch.not_isBoundarySide (n - 1) hgt
      rw [e1, e2] at this
      exact absurd hfan.last this
  subst hNn
  have hchain : IsCrossingChain side₀ g (n - 1) (fun j => (τ j - τ 0) / (t₂ - τ 0)) a'
      (fun j => k' j + 2) X :=
    ⟨hch.start, hch.finish, hch.le, hch.continuousOn,
      fun i hi s hs => by rw [hch.eq_mk i hi s hs, (hface i (by omega) hi).1],
      fun i hi => hfan.not_isBoundarySide i (by omega),
      fun i hi => by rw [hfan.partner_eq i (by omega)],
      fun i hi => by rw [← (hface i (by omega) hi.le).2]; exact hch.exit_eq i hi,
      fun i hi => by
        rw [← (hface i (by omega) hi.le).1, ← (hface i (by omega) hi.le).2]
        exact hch.enter_eq i hi⟩
  obtain ⟨ef, eb⟩ := hface (n - 1) (by omega) le_rfl
  refine ⟨⟨_, X, hchain, fun i hi => by simpa using hlt i hi, ?_, ?_⟩, ?_, X (n - 1) 1, ?_, ?_, ?_⟩
  · rw [← (Prod.mk.inj h0).2]
    exact hfst
  · rw [eb, add_two_add_two] at hlst
    exact hlst
  · rw [← hend]
    congr 1
    omega
  · rw [← eb]
    exact hlst
  · exact hchain.eq_mk (n - 1) le_rfl 1
      ⟨(hchain.time_mem (i := n - 1) (by omega)).2, hchain.finish.ge⟩
  · obtain ⟨-, -, -, e4⟩ := hrun (n - 1) (by omega)
    have e5 : (X (n - 1) 1 : Fin 3 → ℝ) = y ((n - 1 : ℕ) : ℤ) (τ (((n - 1 : ℕ) : ℤ) + 1)) := by
      obtain ⟨hm, hz⟩ := h.lift ((n - 1 : ℕ) : ℤ) (τ (((n - 1 : ℕ) : ℤ) + 1))
        ⟨(h.strictMono (by omega)).le, le_rfl⟩
      have hg1 := hg 1 (right_mem_Icc.2 zero_le_one)
      rw [hch.eq_mk (n - 1) le_rfl 1 ⟨(hch.time_mem (i := n - 1) (by omega)).2, hch.finish.ge⟩,
        incl_mk, one_mul, add_sub_cancel, ← hend, ← hz, hf₀ (n - 1) le_rfl] at hg1
      obtain ⟨-, e⟩ := eq_of_mk_eq_mk_of_isBoundarySide (side := side₀) hs₀.out
        (f := a' (n - 1)) (k := k' (n - 1) + 2) (x := X (n - 1) 1) (y := ⟨_, hm⟩)
        (by rw [← eb]; exact hlst) hfan.last (P.incl_injective (by
          rw [incl_mk, incl_mk, ← ef]
          exact hg1))
      exact (congrArg Subtype.val e).symm
    rw [hf₀ (n - 1) le_rfl, ef, eb] at e4
    rw [e5]
    exact e4

/-- An arc which goes around a fan has a rank less than all the corner numbers of the fan. -/
theorem rank_lt_of_isFanPath
    (h : (P.triangulation hsurj).IsCutStructure δ m τ f a b y) (hab : ∀ j, b j ≠ a j)
    (hC : range δ ⊆ C) (hfin : ∀ f k, ((P.triangulation hsurj).sideParams C f k).Finite)
    (hF : ∀ j, IsForcedPair (fun k => ((P.triangulation hsurj).sideParams C (f j) k).ncard) (a j)
      ((P.triangulation hsurj).sideRank C (f j) (a j) (y j (τ j) (a j + 1))) (b j)
      ((P.triangulation hsurj).sideRank C (f j) (b j) (y j (τ (j + 1)) (b j + 1))))
    (hN : ∀ f k, ((P.triangulation hsurj).sideParams C f k).ncard = x f k + x f (k + 1))
    (ht : τ 0 < t₂) (hg : ∀ s ∈ Icc (0 : ℝ) 1, P.incl (g s) = δ (τ 0 + s * (t₂ - τ 0)))
    (h1 : g 1 ∈ (𝓡∂ 2).boundary (IdealRealization side₀))
    (hint : ∀ s ∈ Ioo (0 : ℝ) 1, g s ∉ (𝓡∂ 2).boundary (IdealRealization side₀))
    (hfan : IsBoundaryFan hs₀.out c₀ n a' k') (h0 : (f 0, a 0) = (Sum.inl (a' 0), k' 0))
    (hr : (P.triangulation hsurj).sideRank C (f 0) (a 0) (y 0 (τ 0) (a 0 + 1)) = r)
    {γ : ℝ → IdealRealization side₀} (hγ : IsFanPath side₀ n a' k' γ)
    {c c' : C(unitInterval, IdealRealization side₀)}
    (hc : ∀ s : unitInterval, c s = γ s) (hc' : ∀ s : unitInterval, c' s = g s)
    (hh : c.HomotopicRel c' {0, 1}) (i : ℕ) (hi : i < n) :
    r < x (Sum.inl (a' i)) (k' i) := by
  obtain ⟨N, f₀, X, -, hf₀, hch, -, hnext, -, hlst⟩ :=
    exists_isCrossingChain_of_isCutStructure h ht hg h1 hint
  have hE : γ 0 = g 0 ∧ γ 1 = g 1 := by
    obtain ⟨H⟩ := hh
    constructor
    · rw [← Icc.coe_zero, ← hc 0, ← hc' 0, ← H.eq_fst 1 (by simp : (0 : unitInterval) ∈ _),
        H.apply_one]
    · rw [← Icc.coe_one, ← hc 1, ← hc' 1, ← H.eq_fst 1 (by simp : (1 : unitInterval) ∈ _),
        H.apply_one]
  obtain ⟨hNn, hall⟩ := hγ.itinerary_eq hs₀.out hfan.first hfan.last hfan.partner_eq hch
    (fun i hi e => by
      rw [← hnext i (by omega)] at e
      exact hab ((i : ℤ) + 1) (by exact_mod_cast e)) hE.1 hE.2 hc hc' hh
  have hn0 := hfan.pos
  subst hNn
  -- every piece cuts off the corner of the fan
  have hcorner : ∀ i ≤ n - 1, f i = Sum.inl (a' i) ∧ a i = k' i := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · exact_mod_cast Prod.mk.inj h0
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      obtain ⟨e1, e2⟩ := Prod.mk.inj (hall j (by omega))
      have hp := hfan.partner_eq j (by omega)
      have h2 := hnext j (by omega)
      have h3 := hch.face_eq j (by omega)
      rw [e1, e2, hp] at h2 h3
      exact ⟨by rw [hf₀ (j + 1) hi, ← h3], by exact_mod_cast h2⟩
  have hb : ∀ i < n, b (i : ℤ) = a i + 2 := by
    intro i hi
    rcases (Nat.le_sub_one_of_lt hi).lt_or_eq with hlt | rfl
    · rw [(Prod.mk.inj (hall i hlt)).2, (hcorner i hlt.le).2]
    · have hz := hch.eq_mk (n - 1) le_rfl 1 ⟨(hch.time_mem (i := n - 1) (by omega)).2,
        hch.finish.ge⟩
      obtain ⟨t, Y, hY, -, -, hYlast⟩ := hγ
      have hz' := hY.eq_mk (n - 1) le_rfl 1 ⟨(hY.time_mem (i := n - 1) (by omega)).2,
        hY.finish.ge⟩
      obtain ⟨-, eX⟩ := eq_of_mk_eq_mk_of_isBoundarySide hs₀.out (k := k' (n - 1) + 2)
        (x := Y (n - 1) 1) (y := X (n - 1) 1) (by rw [add_two_add_two]; exact hYlast) hfan.last
        (by rw [← hz', ← hz, hE.2])
      rw [(hcorner (n - 1) le_rfl).2]
      refine side_unique (X (n - 1) 1).2 hlst ?_
      rw [eX, add_two_add_two]
      exact hYlast
  obtain ⟨-, hlt⟩ := h.rank_lt_of_corner_run hC hfin hF hN hb hr i hi
  rwa [(hcorner i (by omega)).1, (hcorner i (by omega)).2] at hlt

end Surface.ClosurePattern
