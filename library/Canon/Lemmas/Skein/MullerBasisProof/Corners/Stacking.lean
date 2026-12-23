/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Classical.SeparatedStack
import Canon.Lemmas.QuantumTrace.Lead.ArcHeights
import Canon.Lemmas.QuantumTrace.Lead.TransverseChart
import Canon.Lemmas.Skein.ArcTangle
import Canon.Lemmas.Skein.TangleUnstack
import Canon.Lemmas.Skein.MullerBasisProof.Straighten.Transverse

/-!
# Products read off from the levels of vertical bands

Bands which lie in two layers of heights give the product of the two layers.  So vertical bands
over arcs whose levels decrease along a list of the arcs give the product of the single bands in
the order of the list.

## Main statements

* `Skein.StatedSkein.mk_ofParam_eq_mul`: two layers.
* `Skein.StatedSkein.mk_verticalBand_eq_prod`: one layer for every arc.
* `Skein.MullerSmoothing.IsTransverseEnd.toLead`: transversality in the sense of a function
  defining the boundary.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

/-! ### The points and ends of a system split in two -/

section Split

variable {M L : Type*} {n m n₁ n₂ m₁ m₂ : ℕ}

/-- The points of a system of bands split in two are those of the two parts. -/
theorem bandSystemSet_eq_union {c : Fin n → ℝ × ℝ → M} {a : Fin m → ℝ × ℝ → M}
    {e₁ : Fin n₁ → Fin n} {e₂ : Fin n₂ → Fin n} {f₁ : Fin m₁ → Fin m} {f₂ : Fin m₂ → Fin m}
    (he : ∀ i, i ∈ range e₁ ∨ i ∈ range e₂) (hf : ∀ j, j ∈ range f₁ ∨ j ∈ range f₂) :
    bandSystemSet c a = bandSystemSet (fun l => c (e₁ l)) (fun l => a (f₁ l)) ∪
      bandSystemSet (fun l => c (e₂ l)) fun l => a (f₂ l) := by
  ext p
  constructor
  · rintro (⟨i, s, t, ht, rfl⟩ | hp)
    · rcases he i with ⟨l, rfl⟩ | ⟨l, rfl⟩
      · exact Or.inl (Or.inl ⟨l, s, t, ht, rfl⟩)
      · exact Or.inr (Or.inl ⟨l, s, t, ht, rfl⟩)
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hp
      rcases hf j with ⟨l, rfl⟩ | ⟨l, rfl⟩
      · exact Or.inl (Or.inr (mem_iUnion.2 ⟨l, hj⟩))
      · exact Or.inr (Or.inr (mem_iUnion.2 ⟨l, hj⟩))
  · rintro ((⟨l, s, t, ht, rfl⟩ | hp) | (⟨l, s, t, ht, rfl⟩ | hp))
    · exact Or.inl ⟨e₁ l, s, t, ht, rfl⟩
    · obtain ⟨l, hl⟩ := mem_iUnion.1 hp
      exact Or.inr (mem_iUnion.2 ⟨f₁ l, hl⟩)
    · exact Or.inl ⟨e₂ l, s, t, ht, rfl⟩
    · obtain ⟨l, hl⟩ := mem_iUnion.1 hp
      exact Or.inr (mem_iUnion.2 ⟨f₂ l, hl⟩)

/-- The ends of a family of rectangles split in two are those of the two parts. -/
theorem bandEnds_eq_union {a : Fin m → ℝ × ℝ → M} {f₁ : Fin m₁ → Fin m} {f₂ : Fin m₂ → Fin m}
    (hf : ∀ j, j ∈ range f₁ ∨ j ∈ range f₂) (σ : Fin m → Bool → L) (l : L) :
    bandEnds a σ l = bandEnds (fun i => a (f₁ i)) (fun i => σ (f₁ i)) l ∪
      bandEnds (fun i => a (f₂ i)) (fun i => σ (f₂ i)) l := by
  ext p
  constructor
  · rintro ⟨j, hj⟩
    rcases hf j with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact Or.inl ⟨i, hj⟩
    · exact Or.inr ⟨i, hj⟩
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    · exact ⟨f₁ i, hi⟩
    · exact ⟨f₂ i, hi⟩

end Split

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

omit [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] in
/-- The bounds of the heights of vertical bands over arcs. -/
theorem snd_mem_Icc_of_mem_arcBandSet {m : ℕ} {γ : Fin m → ℝ → S} {η : Fin m → ℝ → ℝ} {ρ : ℝ}
    (hρ : 0 < ρ) {p : S × ℝ} (hp : p ∈ arcBandSet fun j => verticalBand (γ j) (η j) ρ) :
    ∃ j, ∃ t ∈ Icc (0 : ℝ) 1, p.2 ∈ Icc (η j t - ρ) (η j t + ρ) := by
  obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 hp
  refine ⟨j, q.1, hq.1, ?_, ?_⟩
  · show η j q.1 - ρ ≤ η j q.1 + ρ * q.2
    nlinarith [hq.2.1]
  · show η j q.1 + ρ * q.2 ≤ η j q.1 + ρ
    nlinarith [hq.2.2]

variable [IsManifold (𝓡∂ 2) ∞ S]

namespace StatedSkein

variable (o : Manifold.Orientation (𝓡∂ 2) S) (R : Type*) [CommRing R] (r : Rˣ)

/-- **Two layers.**  If the bands of a tangle split into a part of heights at least `y` and a
part of heights at most `x`, with `x < y`, its class is the product of those of the parts. -/
theorem mk_ofParam_eq_mul {n m n₁ n₂ m₁ m₂ : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ} {c₁ : Fin n₁ → ℝ × ℝ → S × ℝ} {c₂ : Fin n₂ → ℝ × ℝ → S × ℝ}
    {a₁ : Fin m₁ → ℝ × ℝ → S × ℝ} {a₂ : Fin m₂ → ℝ × ℝ → S × ℝ}
    (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c a)
    (h₁ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c₁ a₁)
    (h₂ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c₂ a₂)
    {σ : Fin m → Bool → ℤˣ} {σ₁ : Fin m₁ → Bool → ℤˣ} {σ₂ : Fin m₂ → Bool → ℤˣ}
    (hbands : bandSystemSet c a = bandSystemSet c₁ a₁ ∪ bandSystemSet c₂ a₂)
    (hends : ∀ l, bandEnds a σ l = bandEnds a₁ σ₁ l ∪ bandEnds a₂ σ₂ l) {x y : ℝ} (hxy : x < y)
    (hy : ∀ p ∈ bandSystemSet c₁ a₁, y ≤ p.2) (hx : ∀ p ∈ bandSystemSet c₂ a₂, p.2 ≤ x) :
    mk o R r (StatedTangle.ofParam h σ) =
      mk o R r (StatedTangle.ofParam h₁ σ₁) * mk o R r (StatedTangle.ofParam h₂ σ₂) := by
  rw [mk_mul_mk]
  exact mk_eq_of_isotopic (StatedTangle.isotopicB_stack_of_forall_le hxy
    (Prod.ext hbands (funext hends)) hy hx)

/-- **One layer for every arc.**  Let the heights over the arc `k` be at most `B` away from the
level `lev k`, and let the levels decrease by at least `D > 2 * (B + ρ)` along the list `L`.
The class of the bands over the arcs of `L` is the product of the single bands. -/
theorem mk_verticalBand_eq_prod {m : ℕ} {γ : Fin m → ℝ → S} {η : Fin m → ℝ → ℝ} {ρ B D : ℝ}
    (hρ : 0 < ρ) (hD : 2 * (B + ρ) < D) {lev : Fin m → ℝ}
    (hlev : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, |η k t - lev k| ≤ B) (σ : Fin m → Bool → ℤˣ)
    (hs : ∀ k, IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i : Fin 0 => i.elim0)
      fun _ : Fin 1 => verticalBand (γ k) (η k) ρ) :
    ∀ (L : List (Fin m)), L.Pairwise (fun k k' => lev k' + D ≤ lev k) →
      ∀ hL : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i : Fin 0 => i.elim0)
        (fun j : Fin L.length => verticalBand (γ (L.get j)) (η (L.get j)) ρ),
      mk o R r (StatedTangle.ofParam hL fun j => σ (L.get j)) =
        (L.map fun k => mk o R r (StatedTangle.ofParam (hs k) fun _ => σ k)).prod := by
  intro L
  induction L with
  | nil =>
    intro _ hL
    rw [List.map_nil, List.prod_nil, one_def]
    refine congrArg _ (Subtype.ext (Prod.ext ?_ (funext fun l => ?_)))
    · refine eq_empty_of_forall_notMem ?_
      rintro p (⟨i, -⟩ | hp)
      · exact i.elim0
      · exact Fin.elim0 (mem_iUnion.1 hp).choose
    · exact eq_empty_of_forall_notMem fun p ⟨j, _⟩ => Fin.elim0 j
  | cons k L ih =>
    intro hpw hL
    obtain ⟨hk, hpw⟩ := List.pairwise_cons.1 hpw
    have hL' : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i : Fin 0 => i.elim0)
        (fun j : Fin L.length => verticalBand (γ (L.get j)) (η (L.get j)) ρ) :=
      hL.reindex (e := id) Function.injective_id (e' := Fin.succ) (Fin.succ_injective _)
    rw [List.map_cons, List.prod_cons, ← ih hpw hL']
    have hcov : ∀ j : Fin (k :: L).length,
        j ∈ range (fun _ : Fin 1 => (0 : Fin (k :: L).length)) ∨ j ∈ range Fin.succ := fun j => by
      obtain rfl | ⟨i, rfl⟩ := Fin.eq_zero_or_eq_succ j
      exacts [Or.inl ⟨0, rfl⟩, Or.inr ⟨i, rfl⟩]
    refine mk_ofParam_eq_mul o R r hL (hs k) hL'
      (bandSystemSet_eq_union (n₁ := 0) (n₂ := 0) (e₁ := fun i => i) (e₂ := fun i => i)
        (f₁ := fun _ : Fin 1 => (0 : Fin (k :: L).length)) (f₂ := Fin.succ) (fun i => i.elim0) hcov)
      (bandEnds_eq_union hcov _)
      (x := lev k - D + B + ρ) (y := lev k - B - ρ) (by linarith) (fun p hp => ?_)
      fun p hp => ?_
    · rcases hp with ⟨i, -⟩ | hp
      · exact i.elim0
      obtain ⟨-, t, ht, h1, -⟩ := snd_mem_Icc_of_mem_arcBandSet hρ hp
      linarith [(abs_le.1 (hlev k t ht)).1]
    · rcases hp with ⟨i, -⟩ | hp
      · exact i.elim0
      obtain ⟨j, t, ht, -, h1⟩ := snd_mem_Icc_of_mem_arcBandSet hρ hp
      linarith [(abs_le.1 (hlev (L.get j) t ht)).2, hk (L.get j) (L.get_mem j)]

end StatedSkein

/-! ### Transversality -/

namespace MullerSmoothing

variable {o : Manifold.Orientation (𝓡∂ 2) S} {m : ℕ} {γ : Fin m → ℝ → S} {q : Fin m × Bool}

/-- An end which is transverse in a chart at the boundary is transverse for a function which
defines the boundary. -/
theorem IsTransverseEnd.toLead (h : IsTransverseEnd o γ q) :
    Skein.IsTransverseEnd (γ q.1) (endParam q.2) := by
  obtain ⟨ψ, w, X, Y, hψ, hw, hX, hY, hX0, hX', hwin⟩ := h
  obtain ⟨k, b⟩ := q
  have hd : DifferentiableAt ℝ X 0 := (hX.differentiable (by simp)).differentiableAt
  cases b
  · refine hψ.isTransverseEnd_of_coords (X := X) (Y := Y) (d := deriv X 0) ⟨le_rfl, zero_le_one⟩
      hd.hasDerivAt.hasDerivWithinAt hY.continuous.continuousWithinAt hX0 hX' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hw), self_mem_nhdsWithin]
      with τ hτ hI
    simpa [endParam] using hwin τ ⟨hI.1, le_of_lt hτ⟩
  · have h1 : HasDerivAt (fun t : ℝ => X (1 - t)) (deriv X 0 * -1) 1 :=
      HasDerivAt.comp 1 (h₂ := X) (by simpa using hd.hasDerivAt)
        ((hasDerivAt_id (1 : ℝ)).const_sub 1)
    refine hψ.isTransverseEnd_of_coords (X := fun t => X (1 - t)) (Y := fun t => Y (1 - t))
      (d := deriv X 0 * -1) ⟨zero_le_one, le_rfl⟩ h1.hasDerivWithinAt
      (hY.continuous.comp (continuous_const.sub continuous_id)).continuousWithinAt
      (by simpa [endParam] using hX0) (by simpa using hX') ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (Ioi_mem_nhds (show 1 - w < 1 by linarith)), self_mem_nhdsWithin] with τ hτ hI
    simpa [endParam] using hwin (1 - τ) ⟨by linarith [hI.2], by linarith [Set.mem_Ioi.1 hτ]⟩

end MullerSmoothing

end Skein
