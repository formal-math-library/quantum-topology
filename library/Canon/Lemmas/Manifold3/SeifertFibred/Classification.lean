import Canon.Lemmas.Manifold3.SeifertFibred.InvariantsUnique
import Canon.Lemmas.Manifold3.SeifertFibred.FibreHomeomorph
import Canon.Lemmas.Manifold3.SeifertFibred.MatchedTubes

/-!
# Seifert fibrations with the same invariants

Two fibrations with one symbol have homeomorphic spaces of fibres, hence by homogeneity a
homeomorphism of these carrying the centres of the tubes to those of equal pairs; over it the
sections and the tubes give a fibre-preserving homeomorphism.

* `Multiset.exists_equiv_of_map_univ_eq`: equal multisets of values come from a bijection.
* `Manifold3.SeifertFibration.exists_homeomorph_over`: over a given map of the bases.
* `Manifold3.SeifertFibration.HasInvariants.exists_homeomorph`: the homeomorphism.
-/

open Set Filter Topology
open scoped Manifold

/-- Two families with one multiset of values differ by a bijection of the indices. -/
theorem Multiset.exists_equiv_of_map_univ_eq {ι ι' α : Type*} [Fintype ι] [Fintype ι'] {f : ι → α}
    {g : ι' → α} (h : Finset.univ.val.map f = Finset.univ.val.map g) :
    ∃ π : ι ≃ ι', ∀ i, g (π i) = f i := by
  classical
  have hc : ∀ a, Fintype.card {i // f i = a} = Fintype.card {i // g i = a} := fun a => by
    have := congrArg (Multiset.count a) h
    rw [Multiset.count_map, Multiset.count_map] at this
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simpa [Finset.card_def, Finset.filter_val, eq_comm] using this
  exact ⟨Equiv.ofFiberEquiv fun a => Fintype.equivOfCardEq (hc a),
    fun i => Equiv.ofFiberEquiv_map _ i⟩

namespace Manifold3.SeifertFibration

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {S : SeifertFibration M}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
  [IsManifold (𝓡 3) 1 M'] {o' : Manifold.Orientation (𝓡 3) M'} {S' : SeifertFibration M'}

/-- **Fibrations over one map of the bases.** A homeomorphism of the spaces of fibres carrying
the centres of a tube system to centres of equal pairs is covered by a positive fibre-preserving
homeomorphism. -/
theorem exists_homeomorph_over [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [T2Space M'] [CompactSpace M'] [ConnectedSpace M'] {r r' : ℕ}
    {V : Fin (r + 1) → S.FibredTube} {σ : Set M} {β : Fin (r + 1) → ℤ}
    {V' : Fin (r' + 1) → S'.FibredTube} {σ' : Set M'} {β' : Fin (r' + 1) → ℤ}
    (hV : S.IsTubeSystem V) (hpos : ∀ i, (V i).IsPositive o) (hσ : S.IsSectionOff V σ)
    (hβ : ∀ i, (V i).HasBoundaryPair σ (β i))
    (hV' : S'.IsTubeSystem V') (hpos' : ∀ i, (V' i).IsPositive o')
    (hσ' : S'.IsSectionOff V' σ') (hβ' : ∀ i, (V' i).HasBoundaryPair σ' (β' i))
    (f : Quotient S.fibres ≃ₜ Quotient S'.fibres) {e : Fin (r + 1) → Fin (r' + 1)}
    (he : Function.Bijective e) (hα : ∀ i, (V i).α = (V' (e i)).α ∧ β i = β' (e i))
    (hf : ∀ i, f (S.fibreMk (V i).centre) = S'.fibreMk (V' (e i)).centre) :
    ∃ k : M ≃ₜ M', o.HomeomorphPreserves o' k ∧
      (∀ x y, S.fibres x y ↔ S'.fibres (k x) (k y)) ∧
        ∀ x, S'.fibreMk (k x) = f (S.fibreMk x) := by
  obtain ⟨s, hs, hidx⟩ := exists_isSectionOn_of_isSectionOff hV.1 hpos hσ hβ
  obtain ⟨s', hs', hidx'⟩ := exists_isSectionOn_of_isSectionOff hV'.1 hpos' hσ' hβ'
  have := S.t2Space_fibreSpace
  have := S'.t2Space_fibreSpace
  set E := range fun i => S.fibreMk (V i).centre
  have hE : f '' E = range fun i => S'.fibreMk (V' i).centre := by
    rw [← range_comp]
    exact (congrArg range (funext hf)).trans (he.2.range_comp fun i => S'.fibreMk (V' i).centre)
  refine S.exists_fibrewise_homeomorph f hs (hE ▸ hs') (fun b hb => ⟨?_, ?_⟩) ?_
  · exact hV.mem_regularPart_iff.2 fun i h => hb ⟨i.succ, h.symm⟩
  · refine hV'.mem_regularPart_iff.2 fun i h => hb ?_
    obtain ⟨i', hi'⟩ := he.2 i.succ
    exact ⟨i', f.injective ((hf i').trans (by rw [hi']; exact h.symm))⟩
  rintro _ ⟨i, rfl⟩
  obtain ⟨j, hj, hj0⟩ := (V i).exists_isTubeChart
  obtain ⟨j', hj', hj0'⟩ := (V' (e i)).exists_isTubeChart
  rw [← (hα i).1] at hj'
  have hd' : S'.HasIndex o' s' (j' 0) (-β i) := by
    rw [hj0', (hα i).2]
    exact hidx' (e i)
  obtain ⟨p, φ, φ', k, hk, hkpos, hk0, hk', hkpos'⟩ := exists_matched_tubes (o := o) (o' := o') f
    hj hj' (by rw [hj0, hj0', hf]) hs hs' (hj0.symm ▸ hidx i) hd'
  refine ⟨p, _, φ, φ', k, -β i, hk, hkpos, hk0.trans hj0, hk', hkpos', hidx i, ?_⟩
  rw [hf, ← hj0']
  exact hd'

/-- **Fibrations with one symbol are equivalent.** -/
theorem HasInvariants.exists_homeomorph [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [T2Space M'] [CompactSpace M'] [ConnectedSpace M'] {I : SeifertSymbol}
    (h : S.HasInvariants o I) (h' : S'.HasInvariants o' I) :
    ∃ k : M ≃ₜ M', o.HomeomorphPreserves o' k ∧
      ∀ x y, S.fibres x y ↔ S'.fibres (k x) (k y) := by
  obtain ⟨hB, r, V, σ, β, hV, hpos, hσ, hβ, hb, hpairs⟩ := h
  obtain ⟨hB', r', V', σ', β', hV', hpos', hσ', hβ', hb', hpairs'⟩ := h'
  obtain ⟨π, hπ⟩ := Multiset.exists_equiv_of_map_univ_eq (hpairs.symm.trans hpairs')
  let e : Fin (r + 1) → Fin (r' + 1) := Fin.cons 0 fun i => (π i).succ
  have he : Function.Bijective e := by
    refine ⟨Fin.cons_injective_iff.2 ⟨fun ⟨i, hi⟩ => Fin.succ_ne_zero _ hi,
      fun i i' h => π.injective (Fin.succ_injective _ h)⟩, fun i => ?_⟩
    cases i using Fin.cases with
    | zero => exact ⟨0, rfl⟩
    | succ i => exact ⟨(π.symm i).succ, by simp [e]⟩
  have hα : ∀ i, (V i).α = (V' (e i)).α ∧ β i = β' (e i) := fun i => by
    cases i using Fin.cases with
    | zero => exact ⟨hV.2.1.trans hV'.2.1.symm, by simp [e, ← hb, ← hb']⟩
    | succ i =>
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hπ i)
      exact ⟨by simpa [e] using h1.symm, by simpa [e] using h2.symm⟩
  have := S.t2Space_fibreSpace
  have := S'.t2Space_fibreSpace
  obtain ⟨_⟩ := S'.nonempty_chartedSpace_fibreSpace
    (TopManifold.boundary_eq_empty_of_chartedSpace (n := 3))
  have : ConnectedSpace (Quotient S'.fibres) :=
    S'.fibreMk_surjective.connectedSpace S'.continuous_fibreMk
  obtain ⟨f₀⟩ := Surface.nonempty_homeomorph_of_closedType hB hB'
  obtain ⟨g, -, hg⟩ := SurfaceHomogeneous.exists_homeo_comp_eq
    (a := fun i => f₀ (S.fibreMk (V i).centre)) (b := fun i => S'.fibreMk (V' (e i)).centre)
    (f₀.injective.comp hV.injective_centre) (hV'.injective_centre.comp he.1)
  let f : Quotient S.fibres ≃ₜ Quotient S'.fibres := f₀.trans g
  have hf : ∀ i, f (S.fibreMk (V i).centre) = S'.fibreMk (V' (e i)).centre := hg
  obtain ⟨k, hk, hfib, -⟩ :=
    exists_homeomorph_over hV hpos hσ hβ hV' hpos' hσ' hβ' f he hα hf
  exact ⟨k, hk, hfib⟩

end Manifold3.SeifertFibration
