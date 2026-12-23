import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Nice.Chain
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.TheoremFour

/-!
# One shift for the values of finitely many cobordisms

Finitely many cobordisms between drawn links, each isotopic relative to its ends to the surface
of a movie, are made fine by one small shift, and the fine surfaces have as values by small
columns the formal maps of the movies up to homotopy and sign.

## Main results

* `Canon.LinkCobordism.exists_shift_forall_hasValue`.
-/

noncomputable section

open Set Filter Topology

namespace Canon

open CategoryTheory BarNatan LinkHomology

/-- Finitely many cobordisms isotopic to surfaces of movies are made fine by one small shift, with
the formal maps of the movies as values. -/
theorem LinkCobordism.exists_shift_forall_hasValue {κ : Type*} [Finite κ]
    {X Y : κ → DrawnDiagram} (S S' : ∀ j, LinkCobordism (X j).link (Y j).link)
    (h : ∀ j, (S j).IsIsotopicRelBoundary (S' j))
    (J : ∀ j, (X j).MovieBetween (Y j) (S' j))
    (φ : ∀ j, (VirtualTangleDiagram.ofLinkDiagram (X j).diagram).bracket ℤ
        (X j).drawing.isPlanar_ofLinkDiagram ⟶
      (VirtualTangleDiagram.ofLinkDiagram (Y j).diagram).bracket ℤ
        (Y j).drawing.isPlanar_ofLinkDiagram)
    (hφ : ∀ j, (J j).IsFormalMovieMap ℤ (X j).drawing.isPlanar_ofLinkDiagram
      (Y j).drawing.isPlanar_ofLinkDiagram (φ j)) {ε : ℝ} (hε : 0 < ε) :
    ∃ v, IsSmallShift ε v ∧ ∀ j, ∃ G : LinkCobordism (X j).link (Y j).link,
      (S j).IsShifted v G ∧ G.IsFine ∧
      formalKhTheory.HasValue G 0 (X j) 1 (Y j) ((toKobUpToSign ℤ).map (φ j)) := by
  have hnear : ∀ j, ∃ δ > 0, ∀ w G, IsSmallShift δ w → (S' j).IsShifted w G → G.IsFine →
      formalKhTheory.HasValue G 0 (X j) 1 (Y j) ((toKobUpToSign ℤ).map (φ j)) := fun j => by
    obtain ⟨δ, hδ, hval⟩ := ColumnTheory.IsMovieValue.exists_forall_hasValue
      isLawful_formalKhTheory (fun _ _ G hG => IsFine.hasSmallValues hG)
      (fun _ _ G hG => IsFine.columnsAbsorb hG)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ hab hsub hL hL' hswept ⟨_, hχ, e⟩ =>
        e ▸ hswept.isStableValue hab hsub hL hL' hχ)
      (hφ j).isMovieValue (ColumnTheory.HasValueWithin.refl (X := X j) (S' j).slice_zero)
      (ColumnTheory.HasValueWithin.refl (X := Y j) (S' j).slice_one)
    refine ⟨δ, hδ, fun w G hw hG hfine => ?_⟩
    have hv := hval w G hw hG hfine
    refine Eq.mp (congrArg (formalKhTheory.HasValue G 0 (X j) 1 (Y j)) ?_) hv
    exact (Category.id_comp _).trans (Category.comp_id _)
  choose δ hδ hval using hnear
  have hpos : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η := self_mem_nhdsWithin
  have hle : ∀ {t : ℝ}, 0 < t → ∀ᶠ η in 𝓝[>] (0 : ℝ), η ≤ t :=
    fun ht => (eventually_le_nhds ht).filter_mono nhdsWithin_le_nhds
  obtain ⟨η, hη, hηε, hηδ⟩ :=
    (hpos.and ((hle hε).and (eventually_all.2 fun j => hle (hδ j)))).exists
  obtain ⟨v, hv, hchain⟩ := exists_fine_chain (fun j => (h j).symm)
    (fun j => IsSliceAt.isGenericOver_of_drawing (S' j).slice_zero (X j).drawing)
    (fun j => IsSliceAt.isGenericOver_of_drawing (S' j).slice_one (Y j).drawing) hη
  refine ⟨v, hv.mono hηε, fun j => ?_⟩
  obtain ⟨G', G, hG', hG, hfine', hfine, hsteps⟩ := hchain j
  exact ⟨G, hG, ColumnTheory.hasValue_of_reflTransGen (Step := WindowStep)
    (fun G hG => IsFine.hasSmallValues hG)
    (fun A B hA hB hs _ _ hψ hψ' => hs.value_eq hA hB (IsFine.hasSmallValues hA)
      (IsFine.columnsAbsorb hA) (IsFine.hasSmallValues hB) (IsFine.columnsAbsorb hB)
      (IsFine.sharesApart hA hB) (hasMorseGenerators _) hψ hψ')
    hfine' (Relation.ReflTransGen.mono (fun _ _ hAB => hAB.2) _ _ hsteps)
    (hval j v G' (hv.mono (hηδ j)) hG' hfine')⟩

end Canon

end
