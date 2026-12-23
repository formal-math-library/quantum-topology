/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Topology.PathsThroughLevel
import Canon.FieldTheoryResults.SurgeryHQFT.Filling

/-!
# Curves in the boxes of a ribbon graph

A curve in a box off a set gives a path of the target, and a square swept in a box gives a
homotopy of such paths.

## Main results

* `ShortProofs.SurgeryHQFT.exists_liesAlong`: the path along a curve.
* `ShortProofs.SurgeryHQFT.homotopic_of_sweep`: the homotopy along a square.
* `ShortProofs.SurgeryHQFT.concatMk_null`: a loop that shrinks gives the unit.
-/

open Set Function DefectTQFT FieldTheoryResults.SurgeryHQFT
open scoped Manifold ContDiff unitInterval

universe v'

noncomputable section

namespace ShortProofs.SurgeryHQFT

section Sweep

variable {X : Type v'} [TopologicalSpace X] {W : Type} [TopologicalSpace W] {Ω : Set W}
  (g : C(↥Ωᶜ, X)) {F : ℝ × ℝ × ℝ → W}

/-- A curve in a box off a set gives a path of the target. -/
theorem exists_liesAlong (hF : ContinuousOn F box) {γ : ℝ → ℝ × ℝ × ℝ} (hγ : Continuous γ)
    (hmem : ∀ v ∈ Icc (0 : ℝ) 1, γ v ∈ box ∧ F (γ v) ∈ Ωᶜ) {a b : X}
    (ha : ∀ h, a = g ⟨F (γ 0), h⟩) (hb : ∀ h, b = g ⟨F (γ 1), h⟩) :
    ∃ p : Path a b, LiesAlong g (fun v => F (γ v)) p :=
  ⟨{ toFun := fun v : I => g ⟨F (γ v), (hmem v v.2).2⟩
     continuous_toFun := g.continuous.comp ((hF.comp_continuous (hγ.comp continuous_subtype_val)
      fun v : I => (hmem v v.2).1).subtype_mk _)
     source' := (ha _).symm
     target' := (hb _).symm }, fun v => ⟨(hmem v v.2).2, rfl⟩⟩

/-- The sides of a square in a box off a set give homotopic paths. -/
theorem homotopic_of_sweep (hF : ContinuousOn F box) {γ : ℝ × ℝ → ℝ × ℝ × ℝ} (hγ : Continuous γ)
    (hmem : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, γ (u, v) ∈ box ∧ F (γ (u, v)) ∈ Ωᶜ)
    {a b a' b' : X} {p : Path a b} {c : Path a a'} {m : Path a' b'} {d : Path b b'}
    (hp : LiesAlong g (fun t => F (γ (0, t))) p) (hc : LiesAlong g (fun t => F (γ (t, 0))) c)
    (hm : LiesAlong g (fun t => F (γ (1, t))) m) (hd : LiesAlong g (fun t => F (γ (t, 1))) d) :
    p.Homotopic ((c.trans m).trans d.symm) := by
  have h0 : (0 : ℝ) ≤ 1 := zero_le_one
  let q : ℝ × ℝ → ℝ × ℝ := fun z => (projIcc 0 1 h0 z.1, projIcc 0 1 h0 z.2)
  have hq : Continuous q := by fun_prop
  have hq' : ∀ z, γ (q z) ∈ box ∧ F (γ (q z)) ∈ Ωᶜ := fun z =>
    hmem _ (projIcc 0 1 h0 z.1).2 _ (projIcc 0 1 h0 z.2).2
  let G : C(ℝ × ℝ, X) := ⟨fun z => g ⟨F (γ (q z)), (hq' z).2⟩,
    g.continuous.comp ((hF.comp_continuous (hγ.comp hq) fun z => (hq' z).1).subtype_mk _)⟩
  refine Path.homotopic_of_square G p c m d (fun t => ?_) (fun t => ?_) (fun t => ?_) fun t => ?_
  · obtain ⟨_, e⟩ := hp t; rw [e]; simp [G, q]
  · obtain ⟨_, e⟩ := hc t; rw [e]; simp [G, q]
  · obtain ⟨_, e⟩ := hm t; rw [e]; simp [G, q]
  · obtain ⟨_, e⟩ := hd t; rw [e]; simp [G, q]

end Sweep

variable {X : Type v'} [TopologicalSpace X] {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W}

/-- An arc of a graph is continuous on its box. -/
theorem continuousOn_arc (a : Γ.Arc) : ContinuousOn (Γ.arc a) box := by
  obtain ⟨U, -, hU, hs, -⟩ := Γ.isBoxEmbedding_arc a
  exact hs.continuousOn.mono hU

/-- A coupon of a graph is continuous on its box. -/
theorem continuousOn_coupon (c : Fin Γ.coupons) : ContinuousOn (Γ.coupon c) box := by
  obtain ⟨U, -, hU, hs, -⟩ := Γ.isBoxEmbedding_coupon c
  exact hs.continuousOn.mono hU

variable {x : X}

open Path.Homotopic.Quotient in
/-- A loop that shrinks to its base point gives the unit. -/
theorem concatMk_null {a y : X} {T : Path x a} {p : Path a y} {l : Path y y}
    (hl : l.Homotopic (((Path.refl y).trans (Path.refl y)).trans (Path.refl y).symm)) :
    FundamentalGroup.Concat.mk ((T.trans ((p.trans l).trans p.symm)).trans T.symm) = 1 := by
  rw [FundamentalGroup.Concat.one_eq_mk_refl]
  refine congrArg (fun q => MulOpposite.op (FundamentalGroup.fromPath q)) ?_
  have e := Path.Homotopic.Quotient.eq.2 hl
  simp only [mk_trans, mk_symm] at e ⊢
  rw [e]
  simp

end ShortProofs.SurgeryHQFT

end
