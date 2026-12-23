/-
A cobordism into the surface before a merge.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.Converse
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.Proofs.Existence
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.RelativeFields.Circles
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.Proofs.MergeErasure

/-!
# Cobordisms and merges of the target

A cobordism into the smaller surface of a merge gives one into the larger surface: the two
surfaces agree on the circles and the larger one has no more chords.

## Main results

* `IsBistellar.exists_merge_source`: a cobordism into the surface before a merge.
-/

open Set BordismB TuraevViro TuraevViro.SurfaceTriangulation
open scoped Manifold

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {N : ClosedOrientedManifold 1} {reversed : Bool} {ι : Type} {p : ι → N.carrier}
  {S₀ S : BordismB (ClosedOrientedManifold.empty 1) N} {W : BordismB.TwoBordism S₀ S}
  {T₀ : SurfaceTriangulation reversed S₀ p} {T T' : SurfaceTriangulation reversed S p}
  {φ : Fin T'.triangulation.numVertices → Fin T.triangulation.numVertices}

open Classical in
/-- **A cobordism into the smaller surface of a merge gives one into the larger surface.** -/
theorem IsBistellar.exists_merge_source {a b c x : Fin T.triangulation.numVertices}
    (h : IsBistellar T.triangulation.complex.toPreAbstractSimplicialComplex
      T'.triangulation.complex.toPreAbstractSimplicialComplex {a, b, c} {x} φ)
    (hpoint : ∀ (y : stdSimplex ℝ (Fin T'.triangulation.numVertices))
      (hy : (y : Fin T'.triangulation.numVertices → ℝ) ∈ T'.triangulation.complex.stdRealization)
      (hy' : (stdSimplex.map φ y : Fin T.triangulation.numVertices → ℝ) ∈
        T.triangulation.complex.stdRealization),
      ¬{a, b, c} ⊆ (carrier y).image φ →
        T'.triangulation.toHomeomorph ⟨_, hy⟩ = T.triangulation.toHomeomorph ⟨_, hy'⟩)
    (K' : CobordismTriangulation W T₀ T') : Nonempty (CobordismTriangulation W T₀ T) := by
  have hcirc : IsCircleMap T' T φ := by
    refine ⟨h.strictMono.strictMonoOn _, fun y z ⟨hy, hyz⟩ => ?_⟩
    have hon : T'.OnCircles (carrier y) := ⟨y, z, ⟨hy, hyz⟩, fun v hv =>
      lt_of_le_of_ne (y.2.1 v) (mem_carrier.1 hv).symm⟩
    have hnA : ¬({a, b, c} : Finset _) ⊆ (carrier y).image φ := fun hsub => by
      have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
      have h2 := card_le_two_of_onCircles hon
      have h3 := h.card_union.ge.trans (Finset.card_union_le _ _)
      simp only [Finset.card_singleton] at h3
      omega
    have hyK := (mem_stdRealization_iff T'.triangulation.complex y).1 hy
    have hmem : (carrier y).image φ ∈ T.triangulation.faces :=
      (h.mem_or_subset hyK).elim (·.1) fun hA => absurd hA.1 hnA
    have hy' : (stdSimplex.map φ y : Fin T.triangulation.numVertices → ℝ) ∈
        T.triangulation.complex.stdRealization :=
      (mem_stdRealization_iff T.triangulation.complex _).2
        ((carrier_map h.strictMono.injective y).symm ▸ hmem)
    exact ⟨hy', (hpoint y hy hy' hnA).symm.trans hyz⟩
  refine nonempty_cobordismTriangulation W
    (K'.agreeOnCircles.trans fun _ => ⟨φ, hcirc⟩) fun ψ hψ t ht hv himg => ?_
  obtain ⟨w, hw⟩ := T₀.triangulation.nonempty_of_mem t ht
  obtain ⟨-, z, -⟩ := hv w hw
  obtain ⟨ψ', hψ'⟩ := K'.agreeOnCircles ⟨z⟩
  have heq : t.image ψ = (t.image ψ').image φ := by
    rw [Finset.image_image]
    exact Finset.image_congr fun v hv' => hψ.eqOn (hψ'.comp hcirc) (hv v hv')
  refine K'.haveNoCommonChord ψ' hψ' t ht hv
    ((h.faces_iff _).2 (Or.inl ⟨heq ▸ himg, fun hx => ?_⟩))
  obtain ⟨v, -, hvx⟩ := Finset.mem_image.1 (hx (Finset.mem_singleton_self x))
  exact h.merge_notMem_range (S' := T'.closure) ⟨v, hvx⟩

end ShortProofs.TuraevViroExtended
