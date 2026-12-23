import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Engine.Equivalence
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.InnerEquivalence
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Absorb.DiscMap

/-!
# The maps of regular columns are equivalences

Where nothing critical happens over the disc of a column the pieces at its two ends are joined by
moves, so its replacement carries an equivalence relative to the outside. With a generator over
the disc every map of degree zero that is not null is a multiple of it up to null maps, so the maps
of an isotopy window are equivalences.

## Main results

* `LinkCobordism.ColumnCut.isHomotopyEquivalence_of_isotopyWindow`;
* `LinkCobordism.ColumnCut.exists_isHomotopyEquivalence_of_columnRule`.
-/

noncomputable section

open Set

namespace Canon.LinkCobordism.ColumnCut

open LinkHomology LinkHomology.KhovanovRozansky

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ} {n : ℕ}
  {X Y : DrawnDiagram} (K : T.ColumnCut c r a b X.drawing Y.drawing)

/-- Where the pieces over the disc are joined by moves the replacement of a column carries an
equivalence of the parity of their crossings. -/
theorem exists_isHomotopyEquivalence_of_moveEquiv (hn : 0 < n)
    (h : (K.tangle K.discHole).MoveEquiv (K.tangle' K.discHole)) :
    ∃ f, K.replacement.IsHomotopyEquivalence n
      ((K.tangle K.discHole).numCrossings + (K.tangle' K.discHole).numCrossings : ZMod 2) f := by
  obtain ⟨hε, H⟩ := IsShiftedComplex.of_moveEquiv hn h _ rfl
  exact K.innerTangle.exists_isHomotopyEquivalence_of_iso rfl hε (H _ _).some

/-- Over an isotopy window of a fine surface every chain map of degree zero that is not null is an
equivalence relative to the outside. -/
theorem isHomotopyEquivalence_of_isotopyWindow (hn : 0 < n) (hT : T.IsFine)
    (hcol : T.IsColumn c r a b) (hw : T.IsIsotopyWindow c r a b) (hX : T.IsSliceAt a X.link)
    (hY : T.IsSliceAt b Y.link) {f : K.replacement.marking.Chain →ₗ[ℚ] K.replacement.marking'.Chain}
    (hf : K.replacement.IsChainMap n (resolutionParity Y.diagram - resolutionParity X.diagram) 0 f)
    (hnull : ¬ K.replacement.IsNullHomotopic n
      (resolutionParity Y.diagram - resolutionParity X.diagram) 0 f) :
    K.replacement.IsHomotopyEquivalence n
      (resolutionParity Y.diagram - resolutionParity X.diagram) f := by
  have hG := K.hasGenerator_of_isotopyWindow hn hT hcol hw hX hY
  have hpar := K.resolutionParity_sub_of_isElementaryColumn hT
    (d := 0) ⟨hcol, .inl ⟨rfl, hw⟩⟩ hX hY
  obtain ⟨f₀, hf₀⟩ := K.exists_isHomotopyEquivalence_of_moveEquiv hn
    (K.moveEquiv_of_regular hT hcol hX hY fun p hp hpt hpc =>
      hw.regular p (hcol.mem_columnPiece hpc hpt) hpc)
  rw [Int.cast_zero, zero_add] at hpar
  rw [hpar] at hf hnull ⊢
  obtain ⟨s, hs⟩ := K.exists_smul_sub_isNullHomotopic hG (d := 0)
    (p := ((K.tangle K.discHole).numCrossings + (K.tangle' K.discHole).numCrossings : ZMod 2))
    (by simp) (by simpa using hf₀.1)
    (by simpa using K.innerTangle.not_isNullHomotopic_of_isHomotopyEquivalence hG hf₀)
    (by simpa using hf)
  have hs' : K.replacement.IsNullHomotopic n
      ((K.tangle K.discHole).numCrossings + (K.tangle' K.discHole).numCrossings : ZMod 2) 0
      (f - s • f₀) := by simpa using hs
  exact (hf₀.smul fun h => hnull (by
    rwa [show f - s • f₀ = f from LinearMap.ext fun v => by simp [h]]
      at hs')).of_sub_isNullHomotopic hf hs'

/-- A map of an isotopy window of a fine surface is induced by an equivalence relative to the
outside. -/
theorem exists_isHomotopyEquivalence_of_columnRule (hn : 0 < n) (hT : T.IsFine)
    (hcol : T.IsColumn c r a b) (hw : T.IsIsotopyWindow c r a b) (hX : T.IsSliceAt a X.link)
    (hY : T.IsSliceAt b Y.link) {φ : GradedMap n X.diagram Y.diagram}
    (hφ : columnRule n K 0 φ) :
    ∃ f, K.replacement.IsHomotopyEquivalence n
        (resolutionParity Y.diagram - resolutionParity X.diagram) f ∧
      K.replacement.Induces n 0 f φ := by
  unfold columnRule at hφ
  rw [mul_zero] at hφ
  obtain ⟨-, f, hf, hnull, hind⟩ := hφ
  exact ⟨f, K.isHomotopyEquivalence_of_isotopyWindow hn hT hcol hw hX hY hf hnull, hind⟩

end Canon.LinkCobordism.ColumnCut

end
