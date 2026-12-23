/-
A triangulated cylinder over a surface has no cycles of dimension three.
-/
import Canon.Bridge.Proofs.Stellar.LinkedCycles
import Canon.Lemmas.FiniteGauge.CylinderDimension
import Canon.Lemmas.TuraevViro.CylinderCells.Proofs.Prism

/-!
# The cycles of a triangulated cylinder

The prism over a triangulation of dimension `d` has no cycles of dimension `d + 1`, and neither has
a triangulation that is piecewise linearly homeomorphic to it.

## Main results

* `TuraevViro.IsCylinderTriangulation.eq_zero_of_isCycle`: a triangulation of the cylinder over a
  surface has no cycles of dimension three.
-/

open Set Function Canon.Stellar

namespace TriangulationB

variable {X : Type*} [TopologicalSpace X] {Q : TriangulationB X} {m : ℕ}

/-- The prism over a triangulation has no cycles of its dimension. -/
theorem eq_zero_of_isCycle_prismComplex (hQ : ∀ s ∈ Q.faces, s.card ≤ m)
    {z : (Fin (m + 1) → Fin (Q.numVertices + Q.numVertices)) →₀ ℤ}
    (hz : IsCycle (baseFaces Q.prismComplex) z) : z = 0 := by
  classical
  have hface : ∀ {r}, z r ≠ 0 → Injective r ∧ Finset.univ.image r ∈ Q.prismFaces := fun {r} hr =>
    ⟨hz.injective_of_mem_support (Finsupp.mem_support_iff.2 hr),
      (hz.image_mem r (Finsupp.mem_support_iff.2 hr)).resolve_left
        (Finset.univ_nonempty.image r).ne_empty⟩
  have hcases : ∀ x : Fin (Q.numVertices + Q.numVertices),
      x = Fin.castAdd _ (prismProj _ x) ∨ x = Fin.natAdd _ (prismProj _ x) := fun x => by
    refine Fin.addCases (fun a => .inl ?_) (fun a => .inr ?_) x
    · rw [prismProj_castAdd]
    · rw [prismProj_natAdd]
  -- two vertices of a simplex lie over one
  have hdouble : ∀ {r}, z r ≠ 0 → ∃ k l a, r k = Fin.castAdd _ a ∧ r l = Fin.natAdd _ a := by
    intro r hr
    by_contra! h
    have := hQ _ (hface hr).2.1
    rw [Finset.image_image, Finset.card_image_of_injective _ fun k l hkl => (hface hr).1 ?_] at this
    · simp at this
    have hkl : prismProj _ (r k) = prismProj _ (r l) := hkl
    rcases hcases (r k) with hk | hk <;> rcases hcases (r l) with hl | hl
    · rw [hk, hl, hkl]
    · exact absurd hl (hkl ▸ h k l _ hk)
    · exact absurd hk (hkl ▸ h l k _ hl)
    · rw [hk, hl, hkl]
  -- by induction on the number of vertices at the bottom
  ext s
  rw [Finsupp.zero_apply]
  induction hN : (Finset.univ.filter fun j => ∃ a, s j = Fin.castAdd Q.numVertices a).card using
    Nat.strong_induction_on generalizing s with
  | _ N ih =>
  by_contra h0
  obtain ⟨hs, -, hord⟩ := hface h0
  obtain ⟨k, l, a, hk, hl⟩ := hdouble h0
  have hlk : l ≠ k := fun h => castAdd_ne_natAdd a a (hk.symm.trans (h ▸ hl))
  have key := hz.finsum_update s k
  rw [finsum_eq_single _ (s k) fun x hx => ?_, update_eq_self] at key
  · exact h0 key
  by_contra hx0
  obtain ⟨-, -, hord'⟩ := hface hx0
  obtain ⟨k', l', c, hk', hl'⟩ := hdouble hx0
  rcases hcases x with hb | hb
  · have hl'k : l' ≠ k := fun h => castAdd_ne_natAdd _ c (hb.symm.trans
      ((update_self k x s).symm.trans (h ▸ hl')))
    rw [update_of_ne hl'k] at hl'
    have hmem : ∀ (r : Fin (m + 1) → Fin (Q.numVertices + Q.numVertices)) j,
        r j ∈ Finset.univ.image r := fun r j => Finset.mem_image_of_mem r (Finset.mem_univ j)
    have hac : a ≤ c := hord c a (hl' ▸ hmem s l') (hk ▸ hmem s k)
    by_cases hkk : k' = k
    · have hca := hord' a c (by rw [← hl, ← update_of_ne hlk x s]; exact hmem _ _) (hk' ▸ hmem _ _)
      rw [hkk, update_self] at hk'
      exact hx (by rw [hk', hk, hac.antisymm hca])
    · rw [update_of_ne hkk] at hk'
      have hca := hord a c (hl ▸ hmem s l) (hk' ▸ hmem s k')
      exact hkk (hs (by rw [hk', hk, hac.antisymm hca]))
  · refine hx0 (ih _ (hN ▸ Finset.card_lt_card ⟨fun j hj => ?_, fun h => ?_⟩) _ rfl)
    · obtain ⟨d, hd⟩ := (Finset.mem_filter.1 hj).2
      have hjk : j ≠ k := fun h => castAdd_ne_natAdd d _ ((hd.symm.trans (by
        rw [h, update_self])).trans hb)
      exact Finset.mem_filter.2 ⟨Finset.mem_univ j, d, by rw [← hd, update_of_ne hjk]⟩
    · obtain ⟨d, hd⟩ := (Finset.mem_filter.1 (h (Finset.mem_filter.2 ⟨Finset.mem_univ k, a, hk⟩))).2
      rw [update_self] at hd
      exact castAdd_ne_natAdd d _ (hd.symm.trans hb)

end TriangulationB

namespace Canon.Stellar

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
  {L : AbstractSimplicialComplex W} {K : AbstractSimplicialComplex V} {m : ℕ}

/-- The top cycles of homeomorphic complexes vanish together. -/
theorem eq_zero_of_isCycle_of_plHomeomorph (g : PLHomeomorph L K)
    (hL : ∀ s ∈ L.faces, s.card ≤ m + 1)
    (h : ∀ z : (Fin (m + 1) → W) →₀ ℤ, IsCycle (baseFaces L) z → z = 0)
    {z : (Fin (m + 1) → V) →₀ ℤ} (hz : IsCycle (baseFaces K) z) : z = 0 := by
  obtain ⟨A, e, p, hA, he, hA', -⟩ := exists_common_subdivision g
  have hL' : ∀ M ∈ baseFaces L, M.card ≤ m + 1 := fun M hM => hM.elim (fun h => by simp [h]) (hL M)
  have hK : ∀ M ∈ baseFaces K, M.card ≤ m + 1 := fun M hM => by
    rw [← Finset.card_image_of_injective M baseLabel_injective]
    refine (hA'.card_le_iff (m + 1)).2 ?_ _ (mem_image_of_mem _ hM)
    rintro _ ⟨s, hs, rfl⟩
    refine Finset.card_image_le.trans ((hA.card_le_iff (m + 1)).1 ?_ s hs)
    rintro _ ⟨s, hs, rfl⟩
    exact Finset.card_image_le.trans (hL' s hs)
  obtain ⟨c', hc', rfl⟩ :=
    (hA'.bijOn_push hK fun x => (carrier_nonempty x).choose_spec).surjOn hz
  obtain ⟨c, hc, rfl⟩ := (bijOn_push_image he).surjOn hc'
  have hb := hA.bijOn_push hL' fun x => (carrier_nonempty x).choose_spec
  obtain rfl : c = 0 := hb.injOn hc ⟨fun _ _ _ => by simp, by simp, by simp⟩
    ((h _ (hb.mapsTo hc)).trans (push_zero _).symm)
  rw [push_zero, push_zero]

end Canon.Stellar

namespace TuraevViro.IsCylinderTriangulation

open BordismPresentation.StringNet
open scoped Manifold

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  {D V E F D' V' E' F' : Type} [Finite D] [Finite D'] {M : CombinatorialMapB D V E F}
  {M' : CombinatorialMapB D' V' E' F'} {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}} {Δ : CellDecomposition σ M base}
  {Δ' : CellDecomposition σ M' base'} {W : CombinatorialCobordism M M'}
  {T : TriangulationB (S × Icc (0 : ℝ) 1)}
  {v : (Σ p, W.manifold.Dart p) → Fin 4 → Fin T.numVertices}

/-- **A triangulated cylinder over a surface has no cycles of dimension three.** -/
theorem eq_zero_of_isCycle (h : IsCylinderTriangulation Δ Δ' W T v)
    {z : (Fin 4 → Fin T.numVertices) →₀ ℤ} (hz : IsCycle (baseFaces T.complex) z) : z = 0 := by
  obtain ⟨Q, -, g, -⟩ := h.exists_prism
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ℂ :=
    Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph.singletonChartedSpace
      rfl
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) S := ChartedSpace.comp _ ℂ S
  have hQ : ∀ s ∈ Q.faces, s.card ≤ 3 := fun s hs => Q.card_le_of_chartedSpace hs
  exact eq_zero_of_isCycle_of_plHomeomorph g (Q.prism_card_le hQ)
    (fun _ => TriangulationB.eq_zero_of_isCycle_prismComplex hQ) hz

end TuraevViro.IsCylinderTriangulation
