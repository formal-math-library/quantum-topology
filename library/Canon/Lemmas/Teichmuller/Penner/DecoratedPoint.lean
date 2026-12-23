/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Teichmuller.Penner.HorocyclePoint
import Canon.Lemmas.Teichmuller.Penner.IsotopySurface
import Canon.Teichmuller.Decorated

/-!
# The decorated surface of a family of horocycle vectors

Vectors of the cusps with lambda lengths invariant under the deck group and bounded on both
sides give a point of the decorated Teichmüller space: the developed metric, with the horocycle
of the vector at each cusp.

## Main statements

* `Teichmuller.IsVectorModel`: vectors, developing map and decorated point fit together.
* `Teichmuller.exists_isVectorModel`: every family of vectors gives such a point.
-/

open UpperHalfPlane Topology Filter MeasureTheory FareySet FareySet.IdealTriangulation
open scoped MatrixGroups

noncomputable section

namespace Teichmuller

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {G : Type*} {C : Type*} [Group G]
  [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}
  {Sbar : Type*} [TopologicalSpace Sbar] {j : S → Sbar}

/-- The homeomorphism `Φ` and the vectors `u` of the cusps are a model of the decorated point
`x`: `Φ` carries the cusps to the small horoballs of their vectors and the deck transformations
to the matrices moving these, the metric of `x` is the one it gives, and at every cusp the
horocycle of the vector is the one of `x`. -/
structure IsVectorModel (T : IdealTriangulation G p cusp ι) (j : S → Sbar) (u : C → ℝ × ℝ)
    (Φ : E ≃ₜ ℍ) (x : DecoratedSpace j) : Prop where
  /-- A cusp goes to the small horoballs of its vector. -/
  map_cusp : ∀ c, map Φ (cusp c) = comap (fun z => horoHeight z (u c)) (𝓝 0)
  /-- Deck transformations go to matrices. -/
  map_smul : ∀ (g : G) (N : SL(2, ℝ)),
    (∀ c, mobVec N (u c) = u (g • c) ∨ mobVec N (u c) = -u (g • c)) → ∀ e, Φ (g • e) = N • Φ e
  /-- Every deck transformation has a matrix. -/
  exists_matrix : ∀ g : G, ∃ N : SL(2, ℝ),
    ∀ c, mobVec N (u c) = u (g • c) ∨ mobVec N (u c) = -u (g • c)
  /-- The metric. -/
  forget_eq : ∃ hp : IsFiniteAreaUniformization (p ∘ Φ.symm),
    x.forget = FiniteAreaSpace.mk _ hp
  /-- The horocycles. -/
  exists_coordinate : ∀ c, ∃ (q : Puncture j) (g : SL(2, ℝ)) (t : ℝ),
    Tendsto (fun e => j (p e)) (cusp c) (𝓝 q.1) ∧ 0 < t ∧
      (mobVec g (t, 0) = u c ∨ mobVec g (t, 0) = -u c) ∧
      IsCuspCoordinate j (p ∘ Φ.symm) q g ∧ (x.horocycleLength q : ℝ) = 1 / t ^ 2

variable {u : C → ℝ × ℝ}

/-- The height does not change when the vector changes its sign. -/
theorem horoHeight_neg (z : ℍ) (w : ℝ × ℝ) : horoHeight z (-w) = horoHeight z w := by
  simp only [horoHeight, Prod.fst_neg, Prod.snd_neg]
  ring

/-- **A decorated point over a developing homeomorphism** of vectors. -/
theorem exists_isVectorModel_of_developed {g k : ℕ} (hS : Surface.IsPuncturedSurface j g k)
    (T : IdealTriangulation G p cusp ι) (B : Developing.BaseFace T)
    (hu : ∀ a b c, T.IsEdge s(a, b) → sbtw a c b → 0 < vecDet3 (u a) (u c) (u b))
    (hd : ∀ a b i, T.label s(a, b) = some i → ∀ a' b', T.label s(a', b') = some i →
      |vecDet (u a) (u b)| = |vecDet (u a') (u b')|)
    {m M : ℝ} (hm : 0 < m) (hlo : ∀ a b, T.IsEdge s(a, b) → m ≤ |vecDet (u a) (u b)|)
    (hhi : ∀ a b, T.IsEdge s(a, b) → |vecDet (u a) (u b)| ≤ M)
    {Φ : E ≃ₜ ℍ} (hcusp : ∀ c, map Φ (cusp c) = comap (fun z => horoHeight z (u c)) (𝓝 0))
    (heq : ∀ (g : G) (N : SL(2, ℝ)),
      (∀ c, mobVec N (u c) = u (g • c) ∨ mobVec N (u c) = -u (g • c)) → ∀ e, Φ (g • e) = N • Φ e) :
    ∃ x : DecoratedSpace j, IsVectorModel T j u Φ x := by
  classical
  have := T.isFareyAction
  have hin : ∀ a b, T.IsEdge s(a, b) → ∃ c, sbtw a c b := by
    intro a b h
    obtain ⟨i, hi⟩ := T.isEdge_iff_exists.1 h
    exact T.isInnerEdge_of_isOfType hS.isOfType i a b hi
  have hex : ∀ a : G, ∃ N : SL(2, ℝ),
      ∀ c, mobVec N (u c) = u (a • c) ∨ mobVec N (u c) = -u (a • c) :=
    exists_mobVec_smul B hu hd
  obtain ⟨Δ, hΔ, hΔmem⟩ := exists_isUniformization_developed T Φ heq hex
  have hp : IsFiniteAreaUniformization (p ∘ Φ.symm) :=
    ⟨⟨Δ, hΔ⟩, exists_finite_area_developed T Φ hin hu hm hlo hhi heq hex⟩
  obtain ⟨pt, hpt, hrange, horb⟩ := T.exists_punctureMap hS
  have hmem : ∀ c, pt c ∉ Set.range j := fun c => by
    rw [← Set.mem_compl_iff, ← hrange]
    exact Set.mem_range_self c
  -- the coordinate of every cusp
  have hcoord : ∀ c, ∃ (g : SL(2, ℝ)) (t : ℝ), 0 < t ∧ mobVec g (t, 0) = u c ∧
      IsCuspCoordinate j (p ∘ Φ.symm) ⟨pt c, hmem c⟩ g := by
    intro c
    obtain ⟨n, T₀, π, hpat⟩ := T.exists_isPatternUnder hS.isOfType
    obtain ⟨a, ha, ha'⟩ := hpat.exists_stabilizer_eq_zpowers c
    obtain ⟨v, x, y, hvxy, hc⟩ := exists_isCorner_of_cusp T.not_crosses T.finite_crosses
      T.exists_crosses T.exists_three c
    obtain ⟨d, hd'⟩ : ∃ d, vecDet (u c) (u d) ≠ 0 := by
      have h := hu v y x (T.isEdge_comm.mp hvxy.2.2.2) hvxy.1
      obtain ⟨h1, h2, h3⟩ := vecDet3_ne_zero h
      rcases hc with rfl | rfl | rfl
      exacts [⟨x, h1⟩, ⟨y, h2⟩, ⟨v, h3⟩]
    obtain ⟨g, t, ht, hgt, h1, h2, h3, -⟩ := exists_coordinate_developed T Φ hcusp heq hex hd'
      (a := a) (fun h1 => one_ne_zero (ha' 1 (by rw [zpow_one, h1]))) ha (hpt c)
    exact ⟨g, t, ht, hgt, h1, h2, h3⟩
  choose gc tc htc hgc hcc using hcoord
  have hrep : ∀ q : Puncture j, ∃ c, pt c = q.1 := fun q => by
    have : q.1 ∈ Set.range pt := by rw [hrange]; exact q.2
    exact this
  choose rep hrep using hrep
  refine ⟨⟨FiniteAreaSpace.mk _ hp,
    fun q => ⟨1 / tc (rep q) ^ 2, one_div_pos.2 (pow_pos (htc _) 2)⟩⟩, hcusp, heq, hex, ⟨hp, rfl⟩,
    fun c => ?_⟩
  set q : Puncture j := ⟨pt c, hmem c⟩
  obtain ⟨a, ha⟩ := (horb (rep q) c).1 (hrep q)
  obtain ⟨N, hN⟩ := hex a
  refine ⟨q, N * gc (rep q), tc (rep q), hpt c, htc _, ?_, ?_, rfl⟩
  · rw [mobVec_mul, hgc]
    rcases hN (rep q) with h | h <;> rw [h, ha] <;> simp
  · have hq : (⟨pt (rep q), hmem _⟩ : Puncture j) = q := Subtype.ext (hrep q)
    have hinv : ∀ z, (p ∘ Φ.symm) (N • z) = (p ∘ Φ.symm) z := fun z =>
      ((hΔ.2.2.2 z _).2 ⟨N, (hΔmem N).2 ⟨a, hN⟩, rfl⟩).symm
    obtain ⟨h1, h2, h3⟩ := hq ▸ hcc (rep q)
    simp only [IsCuspCoordinate, mul_smul, hinv]
    exact ⟨h1, h2, h3⟩

/-- **A decorated point from vectors.**  Vectors in the cyclic order of the cusps, with lambda
lengths invariant under the deck group and between two positive bounds, have a developing
homeomorphism and a decorated point that they model. -/
theorem exists_isVectorModel {g k : ℕ} (hS : Surface.IsPuncturedSurface j g k)
    (T : IdealTriangulation G p cusp ι) (B : Developing.BaseFace T)
    (hu : ∀ a b c, T.IsEdge s(a, b) → sbtw a c b → 0 < vecDet3 (u a) (u c) (u b))
    (hd : ∀ a b i, T.label s(a, b) = some i → ∀ a' b', T.label s(a', b') = some i →
      |vecDet (u a) (u b)| = |vecDet (u a') (u b')|)
    {m M : ℝ} (hm : 0 < m) (hlo : ∀ a b, T.IsEdge s(a, b) → m ≤ |vecDet (u a) (u b)|)
    (hhi : ∀ a b, T.IsEdge s(a, b) → |vecDet (u a) (u b)| ≤ M) :
    ∃ (Φ : E ≃ₜ ℍ) (x : DecoratedSpace j), IsVectorModel T j u Φ x := by
  have := T.isFareyAction
  have hin : ∀ a b, T.IsEdge s(a, b) → ∃ c, sbtw a c b := by
    intro a b h
    obtain ⟨i, hi⟩ := T.isEdge_iff_exists.1 h
    exact T.isInnerEdge_of_isOfType hS.isOfType i a b hi
  obtain ⟨Φ, hcusp, heq⟩ := exists_homeomorph_developed T hin hu hm hlo hhi
  exact ⟨Φ, exists_isVectorModel_of_developed hS T B hu hd hm hlo hhi hcusp heq⟩

end Teichmuller
