import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.QuarterSupported
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.BandFixed
import Canon.Other.Proofs.Manifold.Surface.MappingClassGroup

/-!
# A diffeomorphism fixing the graph of a necklace is isotopic to the identity

Along one circle after another the diffeomorphism is made the identity near the circle by maps
isotopic to the identity which keep the graph fixed. Then it moves only points of the quarters.

## Main results

* `Canon.Necklace.isSmoothlyIsotopicToId_of_eq_id_on_graph`: it is isotopic to the identity.
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold Topology ContDiff

namespace Canon

/-- A map isotopic to the identity inside a set off the marked points is isotopic to the identity
fixing them. -/
theorem IsIsotopicToIdIn.isSmoothlyIsotopicToId {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] {U P : Set M} {h : M → M}
    (hh : IsIsotopicToIdIn I U h) (hUP : Disjoint U P) : IsSmoothlyIsotopicToId I P h := by
  obtain ⟨Φ, h₁, h₂, h₃, h₄, K, -, hKU, h₅⟩ := hh
  exact ⟨fun p => Φ p.1 p.2, fun p => (Φ p.1).symm p.2, h₁, h₂,
    fun t x => (Φ t).symm_apply_apply x, fun t x => (Φ t).apply_symm_apply x,
    fun t p hp => h₅ t p fun h => disjoint_left.1 hUP (hKU h) hp, h₃, fun x => congrFun h₄ x⟩

namespace Necklace

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [T2Space F]
  [IsManifold (𝓡 2) ∞ F] {n : ℕ} (N : Necklace F n)

/-- A diffeomorphism fixing the graph is made the identity near one circle more by a map isotopic
to the identity, which keeps the graph fixed. -/
theorem exists_isIsotopicToIdIn_insert (i : ZMod n) (f : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F)
    (hf : ∀ x ∈ N.graph, f x = x) (s : Set (ZMod n))
    (hs : ∀ j ∈ s, ∀ x ∈ N.core j, ∀ᶠ y in 𝓝 x, f y = y) :
    ∃ g, IsIsotopicToIdIn (𝓡 2) univ g ∧ (∀ x ∈ N.graph, g (f x) = x) ∧
      ∀ j, j ∈ s ∨ j = i → ∀ x ∈ N.core j, ∀ᶠ y in 𝓝 x, g (f y) = y := by
  have hb := N.isAnnularBand i
  have hmem : ∀ {j x}, x ∈ N.core j → x ∈ N.graph := fun hx => mem_iUnion.2 ⟨_, hx⟩
  have hv : ∀ t, N.band i (0, t) ∈ N.core (i - 1) := fun t =>
    N.mem_band_iff.2 (.inr (.inl ⟨⟨0, Int.cast_zero.symm⟩, rfl⟩))
  obtain ⟨g, hg, hcore, hfib⟩ := hb.exists_isIsotopicToIdIn_fixing f
    (fun u => hf _ (hmem (show N.band i (u, 0) ∈ N.core i from ⟨u, rfl⟩))) one_pos
    fun t _ => hf _ (hmem (hv t))
  refine ⟨g, hg.mono (subset_univ _), fun x hx => ?_, fun j hj x hx => ?_⟩
  · rw [hf x hx]
    by_cases hxK : x ∈ N.band i '' {q | |q.2| ≤ 1}
    · obtain ⟨⟨u, t⟩, -, rfl⟩ := hxK
      obtain ⟨j, hj⟩ := mem_iUnion.1 hx
      rcases N.mem_band_iff.1 hj with ⟨rfl, -⟩ | h
      · simpa [hf _ hx] using (hcore u).self_of_nhds
      · exact hfib u (fun t' _ => hf _ (hmem (N.mem_band_iff.2 (.inr h)))) t
    · exact hg.apply_of_notMem hxK
  · by_cases hxK : x ∈ N.band i '' {q | |q.2| ≤ 1}
    · obtain ⟨⟨u, t⟩, -, rfl⟩ := hxK
      rcases N.mem_band_iff.1 hx with ⟨rfl, -⟩ | h
      · exact hcore u
      · have hne : j ≠ i := by
          have hp : ∀ k, N.plane k = !N.plane i → k ≠ i := fun k hk e => by
            rw [e] at hk
            cases N.plane i <;> simp at hk
          rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩
          exacts [hp _ (N.plane_sub_one i), hp _ (N.plane_add_one i)]
        have hjs : j ∈ s := hj.resolve_right hne
        -- the fibres near this one are fixed
        set W := N.band i ⁻¹' interior {y | f y = y}
        have hW : ({u} : Set ℝ) ×ˢ Icc (-1 : ℝ) 1 ⊆ W := by
          rintro ⟨u', t'⟩ ⟨rfl, -⟩
          exact mem_interior_iff_mem_nhds.2 (hs j hjs _ (N.mem_band_iff.2 (.inr h)))
        obtain ⟨U, V, hU, -, huU, hV, hUV⟩ := generalized_tube_lemma
          (isCompact_singleton (x := u)) (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
          (isOpen_interior.preimage hb.contMDiff.continuous) hW
        have hfix : ∀ u' ∈ U, ∀ t', |t'| ≤ 1 → f (N.band i (u', t')) = N.band i (u', t') :=
          fun u' hu' t' ht' =>
            interior_subset (s := {y | f y = y}) (hUV ⟨hu', hV (abs_le.1 ht')⟩)
        have hgfix : ∀ᶠ y in 𝓝 (N.band i (u, t)), g y = y := by
          refine mem_of_superset (((Band.isOpenMap_band hb) _ (hU.prod isOpen_univ)).mem_nhds
            ⟨(u, t), ⟨huU rfl, trivial⟩, rfl⟩) ?_
          rintro _ ⟨⟨u', t'⟩, ⟨hu', -⟩, rfl⟩
          exact hfib u' (hfix u' hu') t'
        filter_upwards [hgfix, hs j hjs _ hx] with y h1 h2
        rw [h2, h1]
    · rcases hj with hjs | rfl
      · filter_upwards [hg.eventually_eq_self hxK, hs j hjs x hx] with y h1 h2
        rw [h2, h1]
      · obtain ⟨u, rfl⟩ := hx
        exact absurd ⟨(u, 0), by simp, rfl⟩ hxK

/-- A diffeomorphism which is the identity on the graph of a necklace is smoothly isotopic to the
identity. -/
theorem isSmoothlyIsotopicToId_of_eq_id_on_graph (f : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F)
    (hf : ∀ x ∈ N.graph, f x = x) : IsSmoothlyIsotopicToId (𝓡 2) ∅ f := by
  classical
  have : NeZero n := ⟨by have := N.four_le; omega⟩
  obtain ⟨g, hg, -, hgerm⟩ : ∃ g, IsIsotopicToIdIn (𝓡 2) univ g ∧ (∀ x ∈ N.graph, g (f x) = x) ∧
      ∀ j ∈ (Finset.univ : Finset (ZMod n)), ∀ x ∈ N.core j, ∀ᶠ y in 𝓝 x, g (f y) = y := by
    induction (Finset.univ : Finset (ZMod n)) using Finset.induction_on with
    | empty => exact ⟨id, .id, hf, fun j hj => absurd hj (Finset.notMem_empty j)⟩
    | @insert i s _ ih =>
      obtain ⟨g, hg, hgf, hgs⟩ := ih
      obtain ⟨ψ, rfl⟩ := hg.exists_diffeomorph
      obtain ⟨g', hg', hg'f, hg's⟩ :=
        N.exists_isIsotopicToIdIn_insert i (f.trans ψ) hgf s fun j hj => hgs j hj
      exact ⟨g' ∘ ψ, hg'.comp hg, hg'f,
        fun j hj => hg's j (Finset.mem_insert.1 hj).symm⟩
  obtain ⟨ψ, rfl⟩ := hg.exists_diffeomorph
  have hrest := N.isIsotopicToIdIn_of_eq_id_near_graph (f.trans ψ) fun p hp => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hp
    exact hgerm j (Finset.mem_univ j) p hj
  obtain ⟨g', hg', hl, -⟩ := hg.exists_inverse
  have : ⇑f = g' ∘ f.trans ψ := funext fun x => (hl (f x)).symm
  exact this ▸ (hg'.comp hrest).isSmoothlyIsotopicToId (disjoint_empty univ)

end Necklace

end Canon

end
