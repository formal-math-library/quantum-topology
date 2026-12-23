/-
The part of a level that a knot meets, cut by a band in spanning arcs.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.LevelFaces.Part
import Canon.Lemmas.Manifold3.SeifertIsotopy.LevelFaces.Spanning

/-!
# The part of a level cut in spanning arcs

A level may have components that the knot misses. If all arcs of the band span, then the part
whose components meet the knot has Euler characteristic below `-2`, or equal to it and then the
multiplicities are in one of the three configurations.

## Main results

* `Manifold3.SeifertIsotopy.exists_spanning_configuration`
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

/-- **The configurations on the part of a level that the knot meets.** -/
theorem exists_spanning_configuration (B : IsBandMap γ α a) (hα : 3 ≤ α)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ y, h y = t → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h y ≠ 0) (hg : IsRegularLevel (h ∘ a) t)
    (hspan : ∀ v, IsBandArc (h ∘ a) t v → (v (-1)).1 ≠ (v 1).1) (hex : ∃ s, h (γ s) = t)
    (hS : IsStripSide a U Φ ψ δ q t₀) (hS' : IsStripSide a U' Φ' ψ' δ' q' t₀')
    (hUU : Disjoint U U') (hcompl : U ∪ U' = (a '' strip)ᶜ) (hq : 2 ≤ q) (hq' : 2 ≤ q')
    (hqt : IsCoprime (q : ℤ) t₀) (hqt' : IsCoprime (q' : ℤ) t₀')
    (heuler : (δ - δ') * q * q' + ((t₀ : ℝ) * q' - t₀' * q) ≠ 0)
    {K : Set {y : M // h y = t}} (hK : IsClopen K)
    (hKγ : ∀ y : {y : M // h y = t}, (y : M) ∈ range γ → y ∈ K)
    (hmeet : ∀ x ∈ K, ∃ y ∈ connectedComponent x, (y : M) ∈ range γ)
    {N : ℕ} (hN : IsHomologyFinite ↥K N) (hχ : -2 ≤ eulerCharacteristic ↥K) :
    eulerCharacteristic ↥K = -2 ∧ ((α = 4 ∧ q = 2) ∨ (α = 3 ∧ (q = 2 ∨ q = 3)) ∨
      (α = 4 ∧ q' = 2) ∨ (α = 3 ∧ (q' = 2 ∨ q' = 3))) := by
  classical
  obtain ⟨m, τ, θ, θ', w, P, c, hm, G, hτ, hcard, -, -, k, hd⟩ := exists_isBandGraph B hh hg hspan hex
  have : NeZero (α * (2 * m)) := ⟨(Nat.mul_pos (by omega) (by omega)).ne'⟩
  obtain ⟨e, hek, hde⟩ := hd δ hS.band_seam
  obtain ⟨e', hek', hde'⟩ := hd δ' hS'.band_seam
  have hP := G.isArcGraph B hh hreg
  have hne : (e - e') * q * q' + α * (t₀ * q' - t₀' * q) ≠ 0 := fun h0 => by
    have h1 : ((e : ℝ) - e') * q * q' + α * ((t₀ : ℝ) * q' - t₀' * q) = 0 := by exact_mod_cast h0
    rw [show (e : ℝ) - e' = α * (δ - δ') by linarith] at h1
    have h2 : (α : ℝ) * ((δ - δ') * q * q' + ((t₀ : ℝ) * q' - t₀' * q)) = 0 := by linear_combination h1
    exact heuler ((mul_eq_zero.1 h2).resolve_left (Nat.cast_ne_zero.2 (by omega)))
  have := (isClosed_eq hh.continuous continuous_const : IsClosed {y | h y = t}).isCompact
  have : CompactSpace {y : M // h y = t} := isCompact_iff_compactSpace.1 this
  obtain ⟨_⟩ := exists_chartedSpace_level hh hreg
  have hcov : ∀ y ∈ graph P c, ∀ᶠ z : {y : M // h y = t} in 𝓝 y,
      (z : M) ∈ U ∪ U' ∨ z ∈ graph P c := fun y hy => by
    filter_upwards [G.eventually_mem_graph B hy] with z hz
    by_cases hband : (z : M) ∈ a '' strip
    · exact Or.inr (hz hband)
    · exact Or.inl (hcompl.superset hband)
  -- the graph is in the part
  have hPK : ∀ v ∈ P, v ∈ K := fun v hv => hKγ v ((G.vertices v).1 hv)
  have hcK : ∀ l s, c l s ∈ K := fun l s =>
    (isPreconnected_range (c l).continuous).subset_isClopen hK
      ⟨_, mem_range_self 0, hPK _ (hP.ends l).1⟩ (mem_range_self s)
  set P₀ : Finset ↥K := P.subtype fun y => y ∈ K
  set c₀ : ZMod (α * (2 * m)) → C(I, ↥K) := fun l =>
    ⟨fun s => ⟨c l s, hcK l s⟩, (c l).continuous.subtype_mk _⟩
  have hPiff : ∀ y : ↥K, y ∈ P₀ ↔ (y : {y : M // h y = t}) ∈ P := fun y => Finset.mem_subtype
  have hc₀ : ∀ l s, (c₀ l s : {y : M // h y = t}) = c l s := fun _ _ => rfl
  have : CompactSpace ↥K := isCompact_iff_compactSpace.1 hK.1.isCompact
  let O : TopologicalSpace.Opens {y : M // h y = t} := ⟨K, hK.2⟩
  have : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ↥K :=
    inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin 2)) ↥O)
  have hmeet₀ : ∀ x : ↥K, (connectedComponent x ∩ graph P₀ c₀).Nonempty := fun x => by
    obtain ⟨y, hy, hyγ⟩ := hmeet x x.2
    have hsub : connectedComponent (x : {y : M // h y = t}) ⊆ range (Subtype.val : ↥K → _) := by
      rw [Subtype.range_coe]
      exact hK.connectedComponent_subset x.2
    have hpre : IsPreconnected (Subtype.val ⁻¹' connectedComponent (x : {y : M // h y = t}) :
        Set ↥K) := by
      refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
      rw [image_preimage_eq_of_subset hsub]
      exact isPreconnected_connectedComponent
    refine ⟨⟨y, hKγ y hyγ⟩, hpre.subset_connectedComponent mem_connectedComponent hy,
      Or.inl ((hPiff _).2 ((G.vertices y).2 hyγ))⟩
  have hcard₀ : P₀.card = 2 * m := by
    rw [Finset.card_subtype, Finset.filter_true_of_mem hPK, hcard]
  obtain ⟨hE, hcases⟩ := spanning_faces
    ((hS.isGraphSide hS' G B hh.continuous hUU hcompl hde).restrict_clopen hK.2 hPiff hc₀)
    ((hS'.isGraphSide hS G B hh.continuous hUU.symm
      ((union_comm _ _).trans hcompl) hde').restrict_clopen hK.2 hPiff hc₀)
    (hP.restrict_clopen hK.2 hPiff hc₀)
    (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)
    (fun v hv => (G.exists_start B ((hPiff v).1 hv)).elim fun l hl =>
      ⟨_, Subtype.ext hl⟩) hUU
    (fun y hy => (continuous_subtype_val.continuousAt.eventually
      (hcov y ((mem_graph_restrict_iff hPiff hc₀).1 hy))).mono fun z hz =>
        hz.imp_right (mem_graph_restrict_iff hPiff hc₀).2)
    hmeet₀
    ((hS.hasCircleMap B hS' hUU hcompl G (by omega)).restrict fun y =>
      mem_graph_restrict_iff hPiff hc₀)
    ((hS'.hasCircleMap B hS hUU.symm ((union_comm _ _).trans hcompl) G (by omega)).restrict fun y =>
      mem_graph_restrict_iff hPiff hc₀)
    hcard₀ hN hα hm hτ hq hq' hqt hqt' hne hχ
  refine ⟨hE, ?_⟩
  rcases hcases with ⟨hc', -⟩ | ⟨hc', -⟩ <;>
    rcases hc' with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
  exacts [Or.inl ⟨h1, h2⟩, Or.inr (Or.inl ⟨h1, Or.inl h2⟩), Or.inr (Or.inl ⟨h1, Or.inr h2⟩),
    Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)), Or.inr (Or.inr (Or.inr ⟨h1, Or.inl h2⟩)),
    Or.inr (Or.inr (Or.inr ⟨h1, Or.inr h2⟩))]

end Manifold3.SeifertIsotopy

end
