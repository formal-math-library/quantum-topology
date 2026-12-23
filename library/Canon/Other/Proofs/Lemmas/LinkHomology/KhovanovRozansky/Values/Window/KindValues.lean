import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.SmallColumns
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Absorb.KindStep
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Window.InsideWindow
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Window.Value

/-!
# Values over columns inside kind windows

Small elementary columns inside the disc of a column in an isotopy or layered Morse window step by
maps of the kind of their time, so the values over the column are pure maps of the kind of what
happens there.

## Main results

* `LinkCobordism.IsElementaryColumn.degree_eq_of_hasCriticalDegree`;
* `LinkHomology.KhovanovRozansky.hasPureKindValues`.
-/

noncomputable section

open Set

namespace Canon

open LinkHomology LinkHomology.KhovanovRozansky

namespace LinkCobordism

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {c c' : ℝ × ℝ} {r r' a b u v : ℝ} {d d' : ℤ}

/-- An elementary column with a critical point over a disc has the degree of that point there. -/
theorem IsElementaryColumn.degree_eq_of_hasCriticalDegree (h : T.IsElementaryColumn c' r' u v d')
    (hdeg : HasCriticalDegree T d c r a b) {p : SpaceTime} (hp : T.IsCriticalPoint p)
    (hpt : p.2 ∈ Icc u v) (hp' : p ∈ T.columnPiece c r a b) : d' = d := by
  rcases h.kind with ⟨-, hI⟩ | ⟨-, hkind⟩
  · exact absurd hp (hI.regular p (h.toIsColumn.mem_columnPiece hp hpt))
  rcases hkind p (h.toIsColumn.mem_columnPiece hp hpt) hp with ⟨rfl, h₁⟩ | ⟨rfl, h₁, h₁'⟩ <;>
    rcases hdeg p hp' hp with ⟨rfl, h₂⟩ | ⟨rfl, h₂, h₂'⟩
  exacts [rfl, (h₁.elim h₂ h₂').elim, (h₂.elim h₁ h₁').elim, rfl]

end LinkCobordism

namespace LinkHomology.KhovanovRozansky

open LinkCobordism

variable {L₀ L₁ : Link} {n : ℕ} {T : LinkCobordism L₀ L₁}

/-- **Values over columns in kind windows are pure kind maps.** -/
theorem hasPureKindValues (hn : 0 < n) (hT : T.IsFine)
    (hE : (ColumnRule.theory (columnRule n)).HasSmallValues T)
    (hL : (ColumnRule.theory (columnRule n)).ColumnsAbsorb T) : HasPureKindValues n T :=
  hasPureKindValues_of_steps hn hT hE hL fun c r s t d X Y K hcol hwin _ hdeg hX _ => by
    obtain ⟨δ, hδ, hsmall⟩ := hT.exists_small_morseTangles
    refine ⟨δ, hδ, fun {u v c' r' d' W W'} S S' hsm hel hins K' φ hφ => ?_⟩
    refine S.isInducedByKindMap_step hn hT hcol hX S' hel hins ((hsmall hsm).imp id fun h => h hel)
      (fun ⟨p, hp, hpt, hpc⟩ => ?_) K' hφ
    have hp' : p ∈ T.columnPiece c r s t :=
      hcol.mem_columnPiece hpc (Icc_subset_Icc S.time_mem.1 S'.time_mem.2 hpt)
    exact ⟨hel.degree_eq_of_hasCriticalDegree hdeg hpc hpt hp',
      S.hasGenerator_of_isInKindWindow hn hT hX hwin hdeg S' ⟨hp, hp'.2.1, hpt⟩ hpc,
      fun hd => S.rim_and_hasNonNullScalars_of_isInKindWindow hn hT hwin hdeg hd
        ⟨hp, hp'.2.1, hpt.1, hp'.2.2.2⟩ hpc⟩

end LinkHomology.KhovanovRozansky

end Canon

end
