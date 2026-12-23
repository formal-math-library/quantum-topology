import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.MorseTangles
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Values.SmallValues
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Planarity
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Generators.Crossingless
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Events.ColumnMaps

/-!
# Maps of the columns of Morse events

Over a small column about a critical point the tangles have no crossings and one circle in all,
or join four ends in two ways. Such pairs have a generator of the characteristic of the column.

## Main results

* `LinkCobordism.exists_morseColumn_generator`;
* `LinkCobordism.IsFine.hasColumnMaps_of_critical`.
-/

noncomputable section

namespace Canon

namespace LinkHomology.KhovanovRozansky

open UnorientedVirtualTangleDiagram

/-- Without crossings the arc at an end leads to the end joined to it by an edge. -/
theorem stateOtherEnd_eq_boundaryPartner {b : ℕ} (D : VirtualTangleDiagram b)
    [IsEmpty (Fin D.numCrossings)] (i : Fin b) :
    D.stateOtherEnd ∅ i = boundaryPartner D i :=
  (stateOtherEnd_eq_iff _ _).2 ((stateJoins_iff _ _).2
    ⟨(boundaryPartner_ne D i).symm, .rel _ _ (.inl (edge_inr D i))⟩)

end LinkHomology.KhovanovRozansky

namespace LinkCobordism

open LinkHomology LinkHomology.KhovanovRozansky

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {p : SpaceTime} {n : ℕ}

/-- Over the disc of a small column about a non-degenerate critical point alone over its place,
without vertical tangent vector, the tangles have a generator of the characteristic of the
column. -/
theorem exists_morseColumn_generator (hn : 1 ≤ n) (hp : T.IsNondegenerateCriticalPoint p)
    (hv : T.HasNoVerticalTangent p)
    (halone : ∀ q ∈ T.carrier, q.2 = p.2 → shadowPoint q = shadowPoint p → q = p) :
    ∃ δ > 0, ∀ {r a b : ℝ} {d : ℤ}, T.IsElementaryColumn (shadowPoint p) r a b d → r < δ →
      b - a < δ → p.2 ∈ Set.Ioo a b → ∀ {X Y : DrawnDiagram}, T.IsSliceAt a X.link →
        T.IsSliceAt b Y.link → ∀ K : T.ColumnCut (shadowPoint p) r a b X.drawing Y.drawing,
          HasGenerator n (K.tangle K.discHole) (K.tangle' K.discHole) d := by
  obtain ⟨δ, hδ, htangles⟩ := exists_morseColumn_tangles hp hv halone
  refine ⟨δ, hδ, fun {r a b d} hel hr hab hpt {X Y} hX hY K => ?_⟩
  obtain ⟨hA, hA', hin, hkind⟩ := htangles hel hr hab hpt hX hY K
  rcases hkind with ⟨rfl, hk, hc⟩ | ⟨rfl, hc, hc', i, hne, hcover⟩
  · have hG := hasGenerator_of_partner_eq (n := n) hn hin.symm
      (funext fun z => isEmptyElim z)
    rcases hc with ⟨h, h'⟩ | ⟨h, h'⟩ <;> simpa [h, h'] using hG
  · simp only [stateOtherEnd_eq_boundaryPartner] at hne hcover
    have hG := hasGenerator_of_saddle (n := n) hn hin.symm (i₀ := i)
      (boundaryPartner_ne _ i) hne rfl fun x a b c d =>
        ((hcover x).elim a fun h => h.elim b fun h => h.elim c d).elim
    simpa [hc, hc'] using hG

/-- About a non-degenerate critical point of a fine surface alone over its place small columns
have maps. -/
theorem IsFine.hasColumnMaps_of_critical (hn : 1 ≤ n) (hT : T.IsFine)
    (hp : T.IsNondegenerateCriticalPoint p) (hv : T.HasNoVerticalTangent p)
    (halone : ∀ q ∈ T.carrier, q.2 = p.2 → shadowPoint q = shadowPoint p → q = p)
    (hgen : T.IsGenericOver p.2 {shadowPoint p}ᶜ) :
    (ColumnRule.theory (columnRule n)).HasColumnMaps T p.2 := fun δ hδ => by
  obtain ⟨δ₀, hδ₀, hgens⟩ := exists_morseColumn_generator hn hp hv halone
  obtain ⟨r, a, b, d, hr, h₁, h₂, h₃, h₄, hel⟩ :=
    hT.exists_morseTangleColumn hp hgen (lt_min hδ (half_pos hδ₀))
  have hle₁ := min_le_left δ (δ₀ / 2)
  have hle₂ := min_le_right δ (δ₀ / 2)
  have hnot : ¬ T.IsGenericOver p.2 {shadowPoint p} := fun h =>
    ((Set.union_compl_self {shadowPoint p} ▸ h.union hgen).1 p ⟨hp.1.1, rfl, trivial⟩).1 hp.1
  refine ⟨_, r, a, b, d, by linarith, by linarith, h₂, h₃, by linarith, hnot, hel,
    fun {X Y} hX hY K => ?_⟩
  exact (K.exists_columnRule hT hel hX hY
    (hgens hel (by linarith) (by linarith) ⟨h₂, h₃⟩ hX hY K)).imp' (fun φ => φ.upToFactor)
      fun φ hφ => ⟨φ, hφ, rfl⟩

end LinkCobordism

end Canon

end
