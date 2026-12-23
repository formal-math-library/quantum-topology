import Canon.Lemmas.SymmetryType.LowerSpectra
import Canon.Lemmas.SymmetryType.ReflectionLiftExistence

/-!
# The inclusions of the spectra `Σ^{n+k-1} MTH_{n+k-1}` into `MTH`

The maps to `MTH` that are built from the subgroups fixing an auxiliary direction are the inclusions
of the stages of the sequence that defines `MTH`.

## Main results

* `SymmetryType.Stabilization.exists_iso_lowerToStable`
-/

open CategoryTheory SequentialSpectrum

namespace SymmetryType.Stabilization

variable {m : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}

/-- In the stable homotopy category the maps `T.lowerToStable` are the inclusions of the stages of
`MTH`: the two sequences of spectra are isomorphic over `MTH`. -/
theorem exists_iso_lowerToStable (T : S.Stabilization) :
    ∃ θ : ∀ k, toHomotopyCategory.obj (T.lowerSpectrum (k + 1)) ≅
        toHomotopyCategory.obj (T.madsenTillmannSuspension k),
      ∀ k, toHomotopyCategory.map (T.lowerToStable (k + 1)) =
          (θ k).hom ≫ toHomotopyCategory.map (T.stabilization k) ∧
        toHomotopyCategory.map (T.lowerMap (k + 1)) ≫ (θ (k + 1)).hom =
          (θ k).hom ≫ toHomotopyCategory.map (T.suspensionMap k) := by
  obtain ⟨h, hh, hj, hc⟩ := T.reflectionLift.exists_conjugators
  have inv (k) : IsIso (toHomotopyCategory.map (hh k).spectrumHom) :=
    MorphismProperty.Q_inverts _ _ (hh k).weakEquivalences_spectrumHom
  refine ⟨fun k => (asIso (toHomotopyCategory.map (hh k).spectrumHom)).symm, fun k => ⟨?_, ?_⟩⟩
  · refine (IsIso.eq_inv_comp _).2 ?_
    rw [← Functor.map_comp]
    exact (hh k).map_spectrumHom_lowerToStable (hj k)
  · refine (IsIso.comp_inv_eq _).2 (((IsIso.eq_inv_comp _).2 ?_).trans (Category.assoc _ _ _).symm)
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg _ ((hh k).spectrumHom_comp_lowerMap (hh (k + 1)) (hc k))

end SymmetryType.Stabilization
