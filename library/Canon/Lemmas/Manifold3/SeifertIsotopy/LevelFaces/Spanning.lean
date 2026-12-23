/-
A level of Euler characteristic at least minus two cut by a band in spanning arcs.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.LevelFaces.BandArcs
import Canon.Lemmas.Manifold3.SeifertIsotopy.LevelFaces.Cases
import Canon.Lemmas.Manifold3.SeifertIsotopy.LevelFaces.CircleMap

/-!
# A level on which all arcs of a band span

A knot meets a regular level of a height, and a band that winds `α ≥ 3` times round it at each edge
meets the level in arcs that all join the two edges. Then the arcs and the two solid tori beside
the band satisfy the hypotheses of the count of faces: a level of Euler characteristic at least
`-2` has characteristic `-2`, one side has a meridian disc at each cycle of arcs in one of three
configurations and the faces beside the other side have characteristic zero.

## Main definitions

* `Manifold3.SeifertIsotopy.IsDiscGraph`

## Main results

* `Manifold3.SeifertIsotopy.IsBandGraph.isDiscGraph_or`
-/

open Set Function Topology Filter AlgebraicTopology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

open Thin Surface Port

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
  {γ : ℝ → M} {α : ℕ} {a : ℝ × ℝ → M} {h : M → ℝ} {t : ℝ} {U U' : Set M}
  {Φ Φ' : C(SolidTorus, M)} {ψ ψ' : C(ℝ × ℝ, Cover)} {δ δ' : ℝ} {q q' : ℕ} {t₀ t₀' : ℤ}

/-- A level of Euler characteristic `-2` cut by a band in spanning arcs, with a disc at each cycle
of arcs on the side of `Φ`, whose shift is `τ + 2 m e`, and faces of characteristic zero beside
the side of `Φ'`. -/
structure IsDiscGraph {m : ℕ} (γ : ℝ → M) (α : ℕ) (a : ℝ × ℝ → M) (h : M → ℝ) (t : ℝ)
    (Φ Φ' : C(SolidTorus, M)) (ψ ψ' : C(ℝ × ℝ, Cover)) (δ δ' : ℝ) (q : ℕ) (t₀ τ e e' : ℤ)
    (θ θ' : ℤ → ℝ) (w : ℤ → ℝ → ℝ × ℝ) (P : Finset {y : M // h y = t})
    (c : ZMod (α * (2 * m)) → C(I, {y : M // h y = t})) : Prop where
  band : IsBandGraph γ a h t τ θ θ' w P c
  arcGraph : IsArcGraph P c
  mono : StrictMono θ
  mono' : StrictMono θ'
  pos : 0 < m
  even : Even τ
  card : P.card = 2 * m
  surface : Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 2)) {y : M // h y = t})
  seam : ∀ i, θ' i + δ = θ (i + (2 * m : ℕ) * e)
  seam' : ∀ i, θ' i + δ' = θ (i + (2 * m : ℕ) * e')
  shift_diff : (α : ℝ) * (δ - δ') = e - e'
  euler : eulerCharacteristic {y : M // h y = t} = -2
  configuration : (α = 4 ∧ q = 2 ∧ m = 1) ∨ (α = 3 ∧ q = 2 ∧ m = 2) ∨ (α = 3 ∧ q = 3 ∧ m = 1)
  meridional : (q : ℤ) * (τ + (2 * m : ℕ) * e) = -((α * (2 * m) : ℕ) * t₀)
  discs : IsMeridianDiscSide ⟨Subtype.val, continuous_subtype_val⟩ (graph P c) Φ
    (IsStripSide.liftArc ψ band.family.arc) (τ + (2 * m : ℕ) * e) (α * (2 * m))
  annuli : ∀ (l : ℤ) (y : {y : M // h y = t}),
    IsAdjacentFace ⟨Subtype.val, continuous_subtype_val⟩ Φ'
      (IsStripSide.liftArc ψ' band.family.arc) l (connectedComponentIn (graph P c)ᶜ y) →
    eulerCharacteristic ↥(connectedComponentIn (graph P c)ᶜ y) = 0

namespace IsDiscGraph

variable {m : ℕ} {τ e e' : ℤ} {θ θ' : ℤ → ℝ} {w : ℤ → ℝ → ℝ × ℝ}
  {P : Finset {y : M // h y = t}} {c : ZMod (α * (2 * m)) → C(I, {y : M // h y = t})}
  (D : IsDiscGraph γ α a h t Φ Φ' ψ ψ' δ δ' q t₀ τ e e' θ θ' w P c)
include D

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  [CompactSpace M] in
/-- The shift on the side of the discs has order `q`. -/
theorem dvd_iff (hqt : IsCoprime (q : ℤ) t₀) (i : ℤ) :
    ((α * (2 * m) : ℕ) : ℤ) ∣ i * (τ + (2 * m : ℕ) * e) ↔ (q : ℤ) ∣ i := by
  have hn : ((α * (2 * m) : ℕ) : ℤ) ≠ 0 := by
    have := D.pos
    rcases D.configuration with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> subst h <;> push_cast <;> omega
  constructor
  · rintro ⟨r, hr⟩
    refine hqt.dvd_of_dvd_mul_right ⟨-r, mul_left_cancel₀ hn ?_⟩
    linear_combination i * D.meridional - (q : ℤ) * hr
  · rintro ⟨r, rfl⟩
    exact ⟨-(t₀ * r), by linear_combination r * D.meridional⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  [CompactSpace M] in
/-- No run of arcs along the other side winds zero times round it. -/
theorem winding_ne (heuler : (δ - δ') * q * q' + ((t₀ : ℝ) * q' - t₀' * q) ≠ 0) {k j : ℤ}
    (hk : k ≠ 0) (hj : k * (τ + (2 * m : ℕ) * e') = (α * (2 * m) : ℕ) * j) :
    (q' : ℤ) * j + t₀' * k ≠ 0 := fun hw => by
  refine heuler ((mul_eq_zero.1 (?_ : ((2 * m : ℕ) : ℝ) * α * k * ((δ - δ') * q * q' +
    ((t₀ : ℝ) * q' - t₀' * q)) = 0)).resolve_left ?_)
  · have h1 := congrArg (Int.cast : ℤ → ℝ) D.meridional
    have h2 := congrArg (Int.cast : ℤ → ℝ) hj
    have h3 := congrArg (Int.cast : ℤ → ℝ) hw
    push_cast at h1 h2 h3 ⊢
    linear_combination (2 * (m : ℝ) * q * q' * k) * D.shift_diff + (k : ℝ) * q' * h1 -
      (q : ℝ) * q' * h2 - (α : ℝ) * (2 * m) * q * h3
  · have := D.pos
    rcases D.configuration with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> subst h <;> simp [hk, D.pos.ne']

end IsDiscGraph

/-- **The graph of a level of Euler characteristic at least `-2` has discs on one side.** -/
theorem IsBandGraph.isDiscGraph_or {m : ℕ} {τ e e' : ℤ} {θ θ' : ℤ → ℝ} {w : ℤ → ℝ → ℝ × ℝ}
    {P : Finset {y : M // h y = t}} {c : ZMod (α * (2 * m)) → C(I, {y : M // h y = t})}
    (G : IsBandGraph γ a h t τ θ θ' w P c) (B : IsBandMap γ α a) (hα : 3 ≤ α)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ y, h y = t → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h y ≠ 0)
    (hmeet : ∀ x : {y : M // h y = t}, ∃ y ∈ connectedComponent x, (y : M) ∈ range γ)
    (hS : IsStripSide a U Φ ψ δ q t₀) (hS' : IsStripSide a U' Φ' ψ' δ' q' t₀')
    (hUU : Disjoint U U') (hcompl : U ∪ U' = (a '' strip)ᶜ) (hq : 2 ≤ q) (hq' : 2 ≤ q')
    (hqt : IsCoprime (q : ℤ) t₀) (hqt' : IsCoprime (q' : ℤ) t₀')
    (heuler : (δ - δ') * q * q' + ((t₀ : ℝ) * q' - t₀' * q) ≠ 0) (hθ : StrictMono θ)
    (hθ' : StrictMono θ') (hm : 0 < m) (hτ : Even τ) (hcard : P.card = 2 * m)
    (hde : ∀ i, θ' i + δ = θ (i + (2 * m : ℕ) * e))
    (hde' : ∀ i, θ' i + δ' = θ (i + (2 * m : ℕ) * e')) (hd : (α : ℝ) * (δ - δ') = e - e')
    {N : ℕ} (hN : IsHomologyFinite {y : M // h y = t} N)
    (hχ : -2 ≤ eulerCharacteristic {y : M // h y = t}) :
    IsDiscGraph γ α a h t Φ Φ' ψ ψ' δ δ' q t₀ τ e e' θ θ' w P c ∨
      IsDiscGraph γ α a h t Φ' Φ ψ' ψ δ' δ q' t₀' τ e' e θ θ' w P c := by
  have : NeZero (α * (2 * m)) := ⟨(Nat.mul_pos (by omega) (by omega)).ne'⟩
  have hP := G.isArcGraph B hh hreg
  have hne : (e - e') * q * q' + α * (t₀ * q' - t₀' * q) ≠ 0 := fun h0 => by
    have h1 : ((e : ℝ) - e') * q * q' + α * ((t₀ : ℝ) * q' - t₀' * q) = 0 := by exact_mod_cast h0
    rw [show (e : ℝ) - e' = α * (δ - δ') from hd.symm] at h1
    have h2 : (α : ℝ) * ((δ - δ') * q * q' + ((t₀ : ℝ) * q' - t₀' * q)) = 0 := by linear_combination h1
    exact heuler ((mul_eq_zero.1 h2).resolve_left (Nat.cast_ne_zero.2 (by omega)))
  have := (isClosed_eq hh.continuous continuous_const : IsClosed {y | h y = t}).isCompact
  have : CompactSpace {y : M // h y = t} := isCompact_iff_compactSpace.1 this
  have hsurf := exists_chartedSpace_level hh hreg
  obtain ⟨_⟩ := id hsurf
  have hcov : ∀ y ∈ graph P c, ∀ᶠ z : {y : M // h y = t} in 𝓝 y,
      (z : M) ∈ U ∪ U' ∨ z ∈ graph P c := fun y hy => by
    filter_upwards [G.eventually_mem_graph B hy] with z hz
    by_cases hband : (z : M) ∈ a '' strip
    · exact Or.inr (hz hband)
    · exact Or.inl (hcompl.superset hband)
  obtain ⟨hE, hcases⟩ := spanning_faces
    (hS.isGraphSide hS' G B hh.continuous hUU hcompl hde)
    (hS'.isGraphSide hS G B hh.continuous hUU.symm ((union_comm _ _).trans hcompl) hde')
    hP IsEmbedding.subtypeVal
    (fun v hv => (G.exists_start B hv).elim fun l hl => ⟨_, hl⟩) hUU hcov
    (fun x => (hmeet x).elim fun y hy => ⟨y, hy.1, Or.inl ((G.vertices y).2 hy.2)⟩)
    (hS.hasCircleMap B hS' hUU hcompl G (by omega))
    (hS'.hasCircleMap B hS hUU.symm ((union_comm _ _).trans hcompl) G (by omega))
    hcard hN hα hm hτ hq hq' hqt hqt' hne hχ
  rcases hcases with ⟨hc, hmer, hdisc, hann⟩ | ⟨hc, hmer, hdisc, hann⟩
  · exact Or.inl ⟨G, hP, hθ, hθ', hm, hτ, hcard, hsurf, hde, hde', hd, hE, hc, hmer, hdisc, hann⟩
  · exact Or.inr ⟨G, hP, hθ, hθ', hm, hτ, hcard, hsurf, hde', hde, by linarith, hE, hc, hmer,
      hdisc, hann⟩

end Manifold3.SeifertIsotopy

end
