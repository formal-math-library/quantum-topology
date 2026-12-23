/-
The lines of the levels of an arrow.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Geometry.ArrowChain
import Canon.Lemmas.QuantumGroup.Positivity.Geometry.ChainLines

/-!
# The levels of an arrow

If the spaces of the two chains of an arrow increase with the level, two successive levels give
an orthogonal line over the atlas of the flags.  A vector of a higher level is a vector of a lower
one plus a combination of the lines between them, and the equations of a level of the source are
combinations of the lines above it.

* `HodgeRiemann.Configuration.IsLevelChain`: the chains that give such lines.
* `HodgeRiemann.Configuration.IsValid.levelStep`: the step between two successive levels.
* `HodgeRiemann.Configuration.IsValid.level_le_sup_line`: the higher level from the lower one.
* `HodgeRiemann.Configuration.IsValid.conj_apply_single_mem_span`: the equations of a level are
  combinations of the conjugates of the lines above it.
-/

open Finset
open scoped InnerProductSpace ContDiff ComplexConjugate

noncomputable section

namespace HodgeRiemann.Configuration

variable {X V : Type} [Fintype X] [DecidableEq X] [DecidableEq V] {c : Configuration X V}

/-- A chain of optional nodes of the block `v` is a flag: at all choices the kernel sets grow by
one with the level and at all parameters the spaces increase. -/
structure IsLevelChain {n : ℕ} (v : V) (o : Fin (n + 1) → Option (Fin c.numNodes)) : Prop where
  card_succ : ∀ pick, c.IsPick pick → ∀ r : Fin n,
    c.upSet pick v (o r.castSucc) ⊆ c.upSet pick v (o r.succ) ∧
      (c.upSet pick v (o r.castSucc)).card + 1 = (c.upSet pick v (o r.succ)).card
  space_mono : ∀ pick, c.IsPick pick → ∀ z, Monotone fun r => c.space pick z v (o r)

theorem Arrow.IsNested.isLevelChain_src {a : c.Arrow} (hv : a.IsValid) (ha : a.IsNested) :
    IsLevelChain a.srcBlock a.src :=
  ⟨hv.src_step, fun pick hp z => Fin.monotone_iff_le_succ.2 (ha.src pick hp z)⟩

theorem Arrow.IsNested.isLevelChain_tgt {a : c.Arrow} (hv : a.IsValid) (ha : a.IsNested) :
    IsLevelChain a.tgtBlock a.tgt :=
  ⟨hv.tgt_step, fun pick hp z => Fin.monotone_iff_le_succ.2 (ha.tgt pick hp z)⟩

section Levels

variable [Nonempty c.PickIndex] {n : ℕ} {v : V} {o : Fin (n + 1) → Option (Fin c.numNodes)}
  (h : c.IsValid) (hn : c.IsNested) (ho : IsLevelChain v o)

omit [Nonempty c.PickIndex] in
theorem IsValid.card_upSet_optBundle (w : V) (p : Option (Fin c.numNodes)) (σ : c.PickIndex) :
    (h.optBundle hn w p).rank = (c.upSet σ.1 w p).card := by
  rw [← h.coords_optBundle hn, ← Fintype.card_coe,
    ← Fintype.card_congr ((h.optBundle hn w p).numbering σ), Fintype.card_fin]

/-- The step between two successive levels. -/
def IsValid.levelStep (r : Fin n) : EchelonBundle.Step h hn where
  inner := h.optBundle hn v (o r.castSucc)
  outer := h.optBundle hn v (o r.succ)
  coords_subset σ := by
    simpa only [h.coords_optBundle] using (ho.card_succ σ.1 σ.2 r).1
  space_le σ u := by
    simpa only [h.space_optBundle] using ho.space_mono σ.1 σ.2 _ Fin.castSucc_lt_succ.le
  rank_eq := by
    obtain ⟨σ⟩ := ‹Nonempty c.PickIndex›
    rw [h.card_upSet_optBundle hn _ _ σ, h.card_upSet_optBundle hn _ _ σ,
      (ho.card_succ σ.1 σ.2 r).2]

omit [Nonempty c.PickIndex] in
include ho in
theorem IsValid.level_space_le {i j : Fin (n + 1)} (hij : i ≤ j) (σ : c.PickIndex)
    (u : Fin c.nodeDim → ℂ) :
    (h.optBundle hn v (o i)).space σ u ≤ (h.optBundle hn v (o j)).space σ u := by
  simpa only [h.space_optBundle] using ho.space_mono _ σ.2 _ hij

/-- A higher level is spanned by a lower one and the lines between them. -/
theorem IsValid.level_le_sup_line (σ : c.PickIndex) (u : Fin c.nodeDim → ℂ) (i : Fin (n + 1)) :
    ∀ j : Fin (n + 1), i ≤ j → (h.optBundle hn v (o j)).space σ u ≤
      (h.optBundle hn v (o i)).space σ u ⊔ Submodule.span ℂ
        ((fun r => (h.levelStep hn ho r).lineVec σ u) ''
          {r | i ≤ r.castSucc ∧ r.castSucc < j}) := by
  intro j
  induction j using Fin.induction with
  | zero =>
    intro hij
    obtain rfl : i = 0 := le_antisymm hij (Fin.zero_le i)
    exact le_sup_left
  | succ j ih =>
    intro hij
    rcases hij.eq_or_lt with rfl | hlt
    · exact le_sup_left
    have hi : i ≤ j.castSucc := Fin.le_castSucc_iff.2 hlt
    refine ((h.levelStep hn ho j).space_le_sup_line σ u).trans (sup_le ((ih hi).trans ?_) ?_)
    · refine sup_le_sup le_rfl (Submodule.span_mono (Set.image_mono ?_))
      exact fun r hr => ⟨hr.1, hr.2.trans Fin.castSucc_lt_succ⟩
    · refine le_trans ((Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.subset_span
        (Set.mem_image_of_mem (fun r => (h.levelStep hn ho r).lineVec σ u) (x := j) ?_)))
        le_sup_right
      exact ⟨hi, Fin.castSucc_lt_succ⟩

/-- The lines of different levels are orthogonal. -/
theorem IsValid.inner_levelLine_eq_zero {r s : Fin n} (hrs : r ≠ s) (σ : c.PickIndex)
    (u : Fin c.nodeDim → ℂ) :
    ⟪(h.levelStep hn ho r).line.vec σ u, (h.levelStep hn ho s).line.vec σ u⟫_ℂ = 0 := by
  rcases lt_or_gt_of_ne hrs with hlt | hlt
  · exact EchelonBundle.Step.inner_line_eq_zero _ _ σ u
      (h.level_space_le hn ho (Fin.succ_le_castSucc_iff.2 hlt) σ u)
  · exact inner_eq_zero_symm.1 (EchelonBundle.Step.inner_line_eq_zero _ _ σ u
      (h.level_space_le hn ho (Fin.succ_le_castSucc_iff.2 hlt) σ u))

/-- A line of a higher level is orthogonal to a level. -/
theorem IsValid.hermitianPair_levelLine {i : Fin (n + 1)} {r : Fin n} (hir : i ≤ r.castSucc)
    (σ : c.PickIndex) (u : Fin c.nodeDim → ℂ) {y : X → ℂ}
    (hy : y ∈ (h.optBundle hn v (o i)).space σ u) :
    hermitianPair y ((h.levelStep hn ho r).lineVec σ u) = 0 :=
  (h.levelStep hn ho r).hermitianPair_lineVec σ u (h.level_space_le hn ho hir σ u hy)

/-- A vector of a higher level orthogonal to a lower one is a combination of the lines between
them. -/
theorem IsValid.mem_span_levelLine_of_orthogonal {i j : Fin (n + 1)} (hij : i ≤ j)
    (σ : c.PickIndex) (u : Fin c.nodeDim → ℂ) {ξ : X → ℂ}
    (hξ : ξ ∈ (h.optBundle hn v (o j)).space σ u)
    (horth : ∀ y ∈ (h.optBundle hn v (o i)).space σ u, hermitianPair y ξ = 0) :
    ξ ∈ Submodule.span ℂ ((fun r => (h.levelStep hn ho r).lineVec σ u) ''
      {r | i ≤ r.castSucc ∧ r.castSucc < j}) := by
  obtain ⟨s, hs, l, hl, hsum⟩ :=
    Submodule.mem_sup.1 (h.level_le_sup_line hn ho σ u i j hij hξ)
  subst hsum
  clear hξ
  have hsl : hermitianPair s l = 0 := by
    clear horth
    induction hl using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨r, hr, rfl⟩ := hx
      exact h.hermitianPair_levelLine hn ho hr.1 σ u hs
    | zero => simp [hermitianPair]
    | add x y _ _ hx hy =>
      simp only [hermitianPair, Pi.add_apply, mul_add, Finset.sum_add_distrib] at hx hy ⊢
      rw [hx, hy, add_zero]
    | smul a x _ hx =>
      simp only [hermitianPair, Pi.smul_apply, smul_eq_mul, mul_left_comm _ a] at hx ⊢
      rw [← Finset.mul_sum, hx, mul_zero]
  have h0 : hermitianPair s s = 0 := by
    have := horth s hs
    simp only [hermitianPair, Pi.add_apply, mul_add, Finset.sum_add_distrib] at this hsl ⊢
    rwa [hsl, add_zero] at this
  rw [hermitianPair_self, Complex.ofReal_eq_zero] at h0
  have hs0 : s = 0 := by_contra fun hne => (sumNormSq_pos hne).ne' h0
  rwa [hs0, zero_add]

end Levels

/-- A functional that vanishes on a level and on the vectors that vanish on the block is a
combination of the conjugates of the lines above the level. -/
theorem IsValid.conj_apply_single_mem_span [Nonempty c.PickIndex] {n : ℕ} {v : V}
    {o : Fin (n + 1) → Option (Fin c.numNodes)} (h : c.IsValid) (hn : c.IsNested)
    (ho : IsLevelChain v o) (hlast : o (Fin.last n) = none) (i : Fin (n + 1)) (σ : c.PickIndex)
    (u : Fin c.nodeDim → ℂ) {ψ : (X → ℂ) →ₗ[ℂ] ℂ}
    (hψ : ∀ y ∈ (h.optBundle hn v (o i)).space σ u, ψ y = 0)
    (hout : ∀ y : X → ℂ, (∀ a ∈ c.blockSet v, y a = 0) → ψ y = 0) :
    (fun x => conj (ψ (Pi.single x 1))) ∈
      Submodule.span ℂ ((fun r => (h.levelStep hn ho r).lineVec σ u) '' {r | i ≤ r.castSucc}) := by
  refine Submodule.span_mono (Set.image_mono fun r hr => hr.1)
    (h.mem_span_levelLine_of_orthogonal hn ho (j := Fin.last n) (Fin.le_last i) σ u ?_
      fun y hy => ?_)
  · rw [h.space_optBundle, hlast, space]
    refine mem_echelonSpace.2 (funext fun x => ?_)
    change _ = (∑ a ∈ c.blockSet v, _ • (Pi.single a 1 : X → ℂ)) x
    rw [Finset.sum_apply]
    by_cases hx : x ∈ c.blockSet v
    · rw [Finset.sum_eq_single x (fun a _ ha => by simp [Pi.single_eq_of_ne (Ne.symm ha)])
        (fun h => absurd hx h)]
      simp
    · rw [Finset.sum_eq_zero fun a ha => by
          simp [Pi.single_eq_of_ne fun he : x = a => hx (he ▸ ha)],
        hout _ fun a ha => Pi.single_eq_of_ne (fun he : a = x => hx (he ▸ ha)) _, map_zero]
  · have h0 : ∑ x, y x * ψ (Pi.single x 1) = 0 := by
      rw [← hψ y hy]
      conv_rhs => rw [pi_eq_sum_univ' y]
      simp [map_sum]
    have h1 := congrArg conj h0
    simpa [hermitianPair, map_sum] using h1

end HodgeRiemann.Configuration
