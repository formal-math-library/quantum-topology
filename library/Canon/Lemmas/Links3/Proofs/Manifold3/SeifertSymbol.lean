import Canon.Lemmas.LowDimensionalTopology.ClosedFibred.Classification
import Canon.Lemmas.Manifold3.SeifertFibred.Classification
import Canon.Manifold3.SeifertInvariants.Proofs.MarkedPresentation.Exists

/-!
# Invariants of closed Seifert groups and Seifert symbols

`LowDimensionalTopology.ClosedFibred.Invariants` lists the invariants of a closed Seifert space with the
pairs in some order. Without the order of the pairs this is the official `Manifold3.SeifertSymbol`,
and the group of the invariants is the fundamental group of the space.

## Main results

* `Published3.Links.SeifertSymbol.toSymbol_surjective`, `toSymbol_eq_iff`: official symbols are
  invariants up to the order of the pairs.
* `Published3.Links.SeifertSymbol.exists_toSymbol_eq`: the group of the invariants.
-/

open LowDimensionalTopology.ClosedFibred Manifold3
open scoped Manifold

namespace Published3.Links.SeifertSymbol

/-- The official symbol of invariants, which forgets the order of the pairs. -/
def toSymbol (I : Invariants) : SeifertSymbol where
  b := I.obstruction
  orientableBase := I.orientable
  genus := I.genus
  pairs := Finset.univ.val.map fun i => (I.mult i, I.twist i)

/-- Every official symbol is that of some invariants. -/
theorem toSymbol_surjective : Function.Surjective toSymbol := by
  rintro ⟨b, ε, g, ⟨l⟩⟩
  refine ⟨⟨ε, g, l.length, fun i => (l.get i).1, fun i => (l.get i).2, b⟩, ?_⟩
  exact SeifertSymbol.ext rfl rfl rfl ((Fin.univ_val_map _).trans (congrArg _ (List.ofFn_get l)))

/-- **The order of the pairs** is all that the official symbol forgets. -/
theorem toSymbol_eq_iff (I J : Invariants) : toSymbol I = toSymbol J ↔
    I.orientable = J.orientable ∧ I.genus = J.genus ∧ I.obstruction = J.obstruction ∧
      ∃ σ : Fin I.card ≃ Fin J.card,
        ∀ i, J.mult (σ i) = I.mult i ∧ J.twist (σ i) = I.twist i := by
  rw [SeifertSymbol.ext_iff]
  refine ⟨fun ⟨hb, hε, hg, hp⟩ => ?_, fun ⟨hε, hg, hb, σ, hσ⟩ => ⟨hb, hε, hg, ?_⟩⟩
  · obtain ⟨σ, hσ⟩ := Multiset.exists_equiv_of_map_univ_eq (f := fun i => (I.mult i, I.twist i))
      (g := fun i => (J.mult i, J.twist i)) hp
    exact ⟨hε, hg, hb, σ, fun i => Prod.ext_iff.1 (hσ i)⟩
  · show Finset.univ.val.map (fun i => (I.mult i, I.twist i)) =
      Finset.univ.val.map fun i => (J.mult i, J.twist i)
    rw [← Multiset.map_univ_val_equiv σ, Multiset.map_map]
    exact Multiset.map_congr rfl fun i _ => (Prod.ext (hσ i).1 (hσ i).2).symm

/-- **The group of the invariants.** A Seifert fibration of a closed oriented manifold with an
official symbol has, for some order of the pairs, the group of the invariants as its fundamental
group. -/
theorem exists_toSymbol_eq {M : Type*} [TopologicalSpace M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
    {o : Manifold.Orientation (𝓡 3) M} {S : SeifertFibration M} {K : SeifertSymbol}
    (h : S.HasInvariants o K) :
    ∃ I : Invariants, toSymbol I = K ∧ ∃ x : M, Nonempty (I.group ≃* FundamentalGroup M x) := by
  obtain ⟨r, α, β, hp, ⟨P⟩⟩ := NormalSurfaces.SeifertClass.exists_markedPresentation h
  exact ⟨⟨K.orientableBase, K.genus, r, α, β, K.b⟩, Manifold3.SeifertSymbol.ext rfl rfl rfl hp.symm,
    P.basePoint, ⟨P.presentation⟩⟩

end Published3.Links.SeifertSymbol
