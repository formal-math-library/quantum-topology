/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Surface.NormalRealisation.Defs
import Canon.Lemmas.Skein.RibbonSurgery.PieceSystem
import Canon.Lemmas.Skein.VerticalBand

/-!
# The closed curves through arcs with mated ends

Let finitely many smooth regular curves `α p : ℝ → S` of a surface without boundary be given,
the *arcs* between their parameters `0` and `1`, with a mating of their ends, so that every arc
continues beyond an end as the mated arc and two points of the arcs coincide only at mated ends.
The arcs are joined to finitely many closed curves, which form a curve system with the same
points.

The gluing is not done here: the vertical strips over the arcs in the thickened surface form a
system of pieces, and the pieces of a system are joined to bands by
`Skein.RibbonSurgery.exists_isBandSystem_of_isPieceSystem`.  The cores of these bands, projected
to the surface, are the closed curves; near each of its parameters a closed curve is an arc, run
through at constant speed.

## Main definition

* `Surface.IsMatedArcs α mate ρ`: arcs with mated ends, with the margin `ρ`.

## Main statement

* `Surface.IsMatedArcs.exists_isCurveSystem`: the closed curves of the arcs.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Surface

open IdealTriangulation (arcEnd)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {P : Type*}
  {α : P → ℝ → S} {mate : P × Bool → P × Bool} {ρ : ℝ}

omit [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] in
/-- An arc read from one of its ends is the arc run through at the speed `1` or `-1`. -/
theorem IdealTriangulation.arcEnd_eq (α : P → ℝ → S) (q : P × Bool) (x : ℝ) :
    arcEnd α q x = α q.1 ((if q.2 then 1 else 0) + (if q.2 then -1 else 1) * x) := by
  obtain ⟨p, β⟩ := q
  cases β
  · simp [arcEnd]
  · simp [arcEnd, sub_eq_add_neg]

/-- The curves `α p : ℝ → S`, with the mating `mate` of their ends and the margin `ρ`, are
*arcs with mated ends*: they are smooth and regular, the ends are mated in pairs, read from two
mated ends the arcs are, within the margin, reverse to each other, and two points of the arcs
with parameters in `[0, 1]` coincide only at mated ends. -/
structure IsMatedArcs (α : P → ℝ → S) (mate : P × Bool → P × Bool) (ρ : ℝ) : Prop where
  /-- The margin is positive. -/
  rho_pos : 0 < ρ
  /-- The margin is shorter than the arcs. -/
  rho_lt : ρ < 1
  /-- The arcs are smooth. -/
  contMDiff : ∀ p, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (α p)
  /-- The velocity of an arc vanishes nowhere. -/
  mfderiv_ne_zero : ∀ p s, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (α p) s ≠ 0
  /-- No end is its own mate. -/
  mate_ne : ∀ q, mate q ≠ q
  /-- Mating is an involution. -/
  mate_mate : ∀ q, mate (mate q) = q
  /-- Read from two mated ends, the arcs are reverse to each other within the margin. -/
  join : ∀ q x, |x| < ρ → arcEnd α (mate q) x = arcEnd α q (-x)
  /-- Two points of the arcs coincide only at mated ends. -/
  inj : ∀ p p', ∀ x ∈ Icc (0 : ℝ) 1, ∀ x' ∈ Icc (0 : ℝ) 1, α p x = α p' x' →
    (p = p' ∧ x = x') ∨ ∃ β β', mate (p, β) = (p', β') ∧ x = (if β then 1 else 0) ∧
      x' = (if β' then 1 else 0)

namespace IsMatedArcs

variable [IsManifold (𝓡∂ 2) ∞ S] [BoundarylessManifold (𝓡∂ 2) S]

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The vertical strips over arcs with mated ends, in the thickened surface, form a system of
pieces. -/
theorem isPieceSystem (hα : IsMatedArcs α mate ρ) :
    Skein.RibbonSurgery.IsPieceSystem ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (fun p => Skein.verticalBand (α p) (fun _ => 0) 1) (fun _ => 1) (fun q => some (mate q))
      ρ := by
  have hend : ∀ e : P × Bool, Skein.RibbonSurgery.endChart
      (fun p => Skein.verticalBand (α p) (fun _ => 0) 1) (fun _ => 1) e =
        Skein.verticalBand (arcEnd α e) (fun _ => 0) 1 := by
    intro e
    funext z
    obtain ⟨p, β⟩ := e
    cases β <;> simp [Skein.RibbonSurgery.endChart, arcEnd, Skein.verticalBand]
  have harc : ∀ e : P × Bool, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (arcEnd α e) := by
    intro e
    have h1 : arcEnd α e =
        α e.1 ∘ fun x : ℝ => (if e.2 then 1 else 0) + (if e.2 then -1 else 1) * x :=
      funext fun x => IdealTriangulation.arcEnd_eq α e x
    rw [h1]
    exact (hα.contMDiff e.1).comp (contMDiff_iff_contDiff.2 (by fun_prop))
  refine
    { rho_pos := hα.rho_pos
      rho_lt := fun _ => hα.rho_lt
      mate_ne := ?_
      mate_symm := ?_
      contMDiffOn := fun p =>
        (Skein.contMDiff_verticalBand (hα.contMDiff p) contDiff_const 1).contMDiffOn
      contMDiffOn_endChart := ?_
      join := ?_
      injective_mfderivWithin := ?_
      inj := ?_
      mem_boundary_iff := ?_
      exists_extension := ?_ }
  · intro e e' h
    obtain rfl := Option.some.inj h
    exact hα.mate_ne e
  · intro e e' h
    obtain rfl := Option.some.inj h
    simp [hα.mate_mate]
  · intro e e' _
    rw [hend]
    exact (Skein.contMDiff_verticalBand (harc e) contDiff_const 1).contMDiffOn
  · intro e e' h x t hx _
    obtain rfl := Option.some.inj h
    rw [hend, hend]
    simp [Skein.verticalBand, hα.join e x hx]
  · intro p z hz
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        (Skein.verticalBand (α p) (fun _ => 0) 1) z :=
      (Skein.contMDiff_verticalBand (hα.contMDiff p) contDiff_const 1).mdifferentiableAt
        (by simp)
    have hup : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) z :=
      uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
        (((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))) z hz)
    rw [mfderivWithin_eq_mfderiv hup hd]
    exact Skein.mfderiv_verticalBand_injective one_ne_zero
      ((hα.contMDiff p).mdifferentiableAt (by simp)) (differentiableAt_const _)
      (hα.mfderiv_ne_zero p z.1)
  · intro p q x x' t t' hx hx' _ _ h
    rw [Skein.verticalBand_const_eq_iff one_ne_zero] at h
    refine ⟨h.2, ?_⟩
    rcases hα.inj p q x hx x' hx' h.1 with h1 | ⟨β, β', hm, hx1, hx2⟩
    · exact Or.inl h1
    · refine Or.inr ⟨β, β', by rw [hm], ?_, ?_⟩
      · simpa [Skein.RibbonSurgery.endPos] using hx1
      · simpa [Skein.RibbonSurgery.endPos] using hx2
  · intro p x _ t _
    constructor
    · intro h
      rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at h
      exact absurd h (notMem_empty _)
    · rintro ⟨β, h, -⟩
      exact absurd h (Option.some_ne_none _)
  · intro p x _ t _ _
    exact ⟨univ, Filter.univ_mem, _,
      (Skein.contMDiff_verticalBand (hα.contMDiff p) contDiff_const 1).contMDiffOn,
      fun _ _ _ => rfl⟩

/-- **The closed curves through arcs with mated ends.**  Finitely many arcs with mated ends of a
surface without boundary are joined to a curve system with the same points; near each of its
parameters a closed curve is one of the arcs run through at constant speed. -/
theorem exists_isCurveSystem [Finite P] (hα : IsMatedArcs α mate ρ) :
    ∃ (n : ℕ) (γ : Fin n → ℝ → S), IsCurveSystem γ ∧
      ⋃ i, range (γ i) = ⋃ p, α p '' Icc 0 1 ∧
      ∀ i s, ∃ p x w, x ∈ Icc (0 : ℝ) 1 ∧ w ≠ 0 ∧
        (∀ x' ∈ Ioo (-ρ) (1 + ρ), γ i (s + w * (x' - x)) = α p x') ∧
        ∀ᶠ s' in 𝓝 s, γ i s' = α p (x + w⁻¹ * (s' - s)) := by
  have hρ := hα.rho_pos
  obtain ⟨n, m, c, a', hsys, hset, hw, hends, -⟩ :=
    Skein.RibbonSurgery.exists_isBandSystem_of_isPieceSystem hα.isPieceSystem
  obtain ⟨hsm, hper, -, hinj, -⟩ := hsys.1
  -- every end has a mate, so there is no band with ends
  have hm : ∀ j : Fin m, False := fun j => by
    obtain ⟨e, he, -⟩ := hends j false
    exact Option.some_ne_none _ he
  have hperz : ∀ i s (z : ℤ), c i (s + z, 0) = c i (s, 0) := by
    intro i s z
    have hf : Function.Periodic (fun s => c i (s, 0)) 1 := fun s => hper i s 0
    have := (hf.int_mul z) s
    simpa using this
  -- near each of its parameters the core of a band is the strip over an arc
  have LF : ∀ i s, ∃ p x w, x ∈ Icc (0 : ℝ) 1 ∧ w ≠ 0 ∧
      ∀ x' ∈ Ioo (-ρ) (1 + ρ), c i (s + w * (x' - x), 0) = (α p x', 0) := by
    intro i s
    have hmem : c i (s, 0) ∈ Skein.bandSystemSet c a' := Or.inl ⟨i, s, 0, by simp, rfl⟩
    rw [hset] at hmem
    obtain ⟨p, ⟨x, t⟩, ⟨hx, ht⟩, hpx⟩ := mem_iUnion.1 hmem
    obtain ⟨k, s₀, w, hw0, hk⟩ := hw p
    rcases k with i' | j
    swap
    · exact (hm j).elim
    obtain ⟨-, hk1⟩ := hk x (Or.inl hx.1) (Or.inl hx.2)
    have heq : c i' (s₀ + w * x, t) = c i (s, 0) := (hk1 t ht).trans hpx
    obtain ⟨rfl, -, z, hz⟩ := hinj i' i _ _ _ _ (abs_le.2 ht) (by simp) heq
    refine ⟨p, x, w, hx, hw0, fun x' hx' => ?_⟩
    obtain ⟨-, hk2⟩ := hk x' (Or.inr ⟨by simp, hx'.1⟩) (Or.inr ⟨by simp, hx'.2⟩)
    have h0 := hk2 0 (by simp)
    have hs : s + w * (x' - x) = s₀ + w * x' + z := by
      rw [hz]
      ring
    rw [hs, hperz]
    simpa [Skein.verticalBand] using h0
  -- the closed curves
  set γ : Fin n → ℝ → S := fun i s => (c i (s, 0)).1 with hγdef
  have hc0 : ∀ i s, c i (s, 0) = (γ i s, 0) := by
    intro i s
    obtain ⟨p, x, w, hx, -, h1⟩ := LF i s
    have h2 := h1 x ⟨by linarith [hx.1], by linarith [hx.2]⟩
    simp only [sub_self, mul_zero, add_zero] at h2
    exact Prod.ext rfl (by rw [h2])
  have LF' : ∀ i s, ∃ p x w, x ∈ Icc (0 : ℝ) 1 ∧ w ≠ 0 ∧
      (∀ x' ∈ Ioo (-ρ) (1 + ρ), γ i (s + w * (x' - x)) = α p x') ∧
        ∀ᶠ s' in 𝓝 s, γ i s' = α p (x + w⁻¹ * (s' - s)) := by
    intro i s
    obtain ⟨p, x, w, hx, hw0, h1⟩ := LF i s
    have h2 : ∀ x' ∈ Ioo (-ρ) (1 + ρ), γ i (s + w * (x' - x)) = α p x' := fun x' hx' =>
      congrArg Prod.fst (h1 x' hx')
    refine ⟨p, x, w, hx, hw0, h2, ?_⟩
    have hcont : ContinuousAt (fun s' : ℝ => x + w⁻¹ * (s' - s)) s := by fun_prop
    have hnhds : Ioo (-ρ) (1 + ρ) ∈ 𝓝 (x + w⁻¹ * (s - s)) :=
      Ioo_mem_nhds (by simp; linarith [hx.1]) (by simp; linarith [hx.2])
    filter_upwards [hcont.preimage_mem_nhds hnhds] with s' hs'
    have h3 := h2 _ hs'
    rw [add_sub_cancel_left, mul_inv_cancel_left₀ hw0] at h3
    rw [← h3]
    congr 1
    ring
  have hγsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (γ i) := fun i =>
    ((hsm i).comp (contMDiff_iff_contDiff.2 (contDiff_id.prodMk contDiff_const))).fst
  refine ⟨n, γ, ⟨hγsm, fun i s => ?_, fun i s hzero => ?_, fun i j t t' h => ?_,
    fun i t => BoundarylessManifold.isInteriorPoint⟩, ?_, LF'⟩
  · show (c i (s + 1, 0)).1 = (c i (s, 0)).1
    rw [hper]
  · obtain ⟨p, x, w, hx, hw0, h1, -⟩ := LF' i s
    have hev : α p =ᶠ[𝓝 x] γ i ∘ fun x' : ℝ => s + w * (x' - x) := by
      filter_upwards [Ioo_mem_nhds (a := -ρ) (b := 1 + ρ) (by linarith [hx.1])
        (by linarith [hx.2])] with x' hx'
      exact (h1 x' hx').symm
    have hh : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x' : ℝ => s + w * (x' - x)) x :=
      (contMDiff_iff_contDiff.2 (by fun_prop : ContDiff ℝ ∞ fun x' : ℝ => s + w * (x' - x))
        ).mdifferentiableAt (by simp)
    have hsx : (fun x' : ℝ => s + w * (x' - x)) x = s := by simp
    have hg : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ i) ((fun x' : ℝ => s + w * (x' - x)) x) :=
      (hγsm i).mdifferentiableAt (by simp)
    have hzero' : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ i) ((fun x' : ℝ => s + w * (x' - x)) x) = 0 := by
      rw [hsx]
      exact hzero
    have hcomp := mfderiv_comp x hg hh
    refine hα.mfderiv_ne_zero p x ?_
    rw [hev.mfderiv_eq, hcomp, hzero', ContinuousLinearMap.zero_comp]
    rfl
  · have h1 := hinj i j t 0 t' 0 (by simp) (by simp) (by rw [hc0, hc0, h])
    exact ⟨h1.1, h1.2.2⟩
  · apply Subset.antisymm
    · rintro _ ⟨_, ⟨i, rfl⟩, s, rfl⟩
      obtain ⟨p, x, w, hx, -, h1, -⟩ := LF' i s
      have h2 := h1 x ⟨by linarith [hx.1], by linarith [hx.2]⟩
      simp only [sub_self, mul_zero, add_zero] at h2
      exact mem_iUnion.2 ⟨p, x, hx, h2.symm⟩
    · rintro _ ⟨_, ⟨p, rfl⟩, x, hx, rfl⟩
      obtain ⟨k, s₀, w, -, hk⟩ := hw p
      rcases k with i | j
      swap
      · exact (hm j).elim
      obtain ⟨-, hk1⟩ := hk x (Or.inl hx.1) (Or.inl hx.2)
      have h0 := hk1 0 (by simp)
      refine mem_iUnion.2 ⟨i, s₀ + w * x, ?_⟩
      have h1 := congrArg Prod.fst h0
      simpa [Skein.verticalBand] using h1

end IsMatedArcs

end Surface
