import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.DiscMap
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.InnerColumns
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.SectionKinds

/-!
# Columns absorb small columns

Small simple columns over the time of an elementary column compose to a map over its disc that is
invertible if no critical point takes place there and primitive if one does, so to its generator.
Small enough columns of a fine surface are simple, so columns absorb small columns
(Bar-Natan, Theorem 4).

## Main results

* `LinkCobordism.IsFine.columnsAbsorb`.
-/

noncomputable section

open Set

namespace Canon

open CategoryTheory BarNatan LinkHomology

namespace LinkCobordism

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ} {d : ℤ}
  {X Y : DrawnDiagram}

namespace ColumnCut

variable (K : T.ColumnCut c r a b X.drawing Y.drawing)

/-- **Small simple columns are absorbed.** -/
theorem exists_absorb_simple (hT : T.IsFine) (hel : T.IsElementaryColumn c r a b d)
    (hX : T.IsSliceAt a X.link) (hY : T.IsSliceAt b Y.link)
    {g : K.discBracket ⟶ K.discBracket'} (hg : IsDegreeGenerator (d + K.signShift) g) :
    ∃ δ > 0, ∀ R φ, T.HasValueWithin
      (fun c' r' s t => T.IsSmallColumn δ R c' r' s t ∧ T.IsSimpleColumn c' r' s t) a X b Y φ →
        φ = K.map g := by
  obtain ⟨δ, hδ, hinner⟩ := hel.toIsColumn.exists_small_inner hT
  refine ⟨δ, hδ, fun R φ hφ => ?_⟩
  refine (K.exists_disc_map hel.toIsColumn hX hY
    (fun S S' f => Section.IsKindMap d S S' f)
    (fun _ _ _ _ _ hst htu hf hg =>
      hf.comp (fun p q hp hq hpt hqt => hel.critical_unique hp hpt hq hqt) hst htu hg)
    (fun _ _ _ _ hgen hf => Section.isKindMap_renumber hgen hf) ?_
    (fun hP hr has htb => hinner hP.1 hr has htb) hφ).elim ?_
  · intro _ _ _ _ _ _ _ S S' hP hel' _ K' _ _ hρ _ cE cE' hsame hdir _ hf
    exact Section.isKindMap_step hT (fun h hp hpt hpt' => h.degree_eq hel hp hpt hpt') hP.2 hel' K'
      hρ cE cE' hsame hdir hf
  rintro f ⟨⟨hinv, hprim⟩, rfl⟩
  refine K.map_eq_of_isDegreeGenerator (d := d + K.signShift) ?_ hg
  by_cases hcrit : ∃ p, T.IsCriticalPoint p ∧ p.2 ∈ Icc a b
  · exact (hprim hcrit).isDegreeGenerator hg
  · have hreg : ∀ p ∈ T.carrier, p.2 ∈ Icc a b → ¬ T.IsCriticalPoint p :=
      fun p _ hp h => hcrit ⟨p, h, hp⟩
    rw [hel.degree_eq_zero hreg, zero_add] at hg ⊢
    exact (hinv hreg).isDegreeGenerator hg

end ColumnCut

/-- **Columns of a fine surface absorb small columns.** -/
theorem IsFine.columnsAbsorb (hT : T.IsFine) : T.ColumnsAbsorb := by
  rintro c r a b d hel X Y hX hY K _ ⟨g, hg, rfl⟩
  obtain ⟨δ, hδ, habs⟩ := K.exists_absorb_simple hT hel hX hY hg
  obtain ⟨δ₀, hδ₀, hsimp⟩ := hT.exists_small_simple
  exact ⟨min δ δ₀, lt_min hδ hδ₀, 0, fun φ hφ => habs 0 φ (hφ.mono fun _ _ _ _ h =>
    ⟨h.mono (min_le_left _ _) le_rfl, hsimp (h.mono (min_le_right _ _) le_rfl)⟩)⟩

end LinkCobordism

end Canon

end
