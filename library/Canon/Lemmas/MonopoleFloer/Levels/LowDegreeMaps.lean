/-
Continuation maps in low degrees at near times.
-/
import Canon.Lemmas.MonopoleFloer.Levels.FreeContinuation
import Canon.Lemmas.MonopoleFloer.Levels.LowContinuation
import Canon.Lemmas.MonopoleFloer.Lines.NearHillMaps

/-!
# Continuation maps in low degrees

Along a path of data there are maps between the complexes at near times which are inverse to each
other in low degrees and hardly raise the values. If the first Chern class is torsion, these maps
come from data with hills.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.exists_continuation_upTo`
-/

open Manifold MonopoleFloer
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- Maps which are inverse to each other on all chains. -/
private theorem CountedDatum.IsInvertibleOn.of_top {N N' : CountedDatum}
    {R : ∀ D D' : SliceDatum, ℤ → ℝ → D.CriticalClass → D'.CriticalClass → Prop} {η : ℝ} {F G H}
    (h : N.IsInvertibleOn N' R η ⊤ F G H) (X : Submodule ℤ (N.CriticalClass →₀ ℤ)) :
    N.IsInvertibleOn N' R η X F G H where
  map_differential _ := h.map_differential trivial
  comp_sub _ := h.comp_sub trivial
  map_action σ σ' _ _ h0 := h.map_action σ σ' trivial h0
  relation := h.relation
  relation_homotopy := h.relation_homotopy

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] (P : DataPath Y)

/-- **Continuation maps at near times** are inverse to each other in low degrees. -/
theorem exists_continuation_upTo (t : ℝ) {η : ℝ} (hη : 0 < η) : ∃ ρ > 0, ∀ {s s'}, |s - t| < ρ →
    |s' - t| < ρ → ∀ {q q'} {hq : IsTame (P.datum s).isLocalFrameOn (P.datum s).field q}
      {hq' : IsTame (P.datum s').isLocalFrameOn (P.datum s').field q'},
      (P.datum s).IsSmallChange ρ q → (P.datum s').IsSmallChange ρ q' →
      IsAdmissiblePerturbation (P.datum s).isLocalFrameOn (P.datum s).field q →
      IsAdmissiblePerturbation (P.datum s').isLocalFrameOn (P.datum s').field q' →
      ∀ {m m' k : ℤ}, k < m → k < m' → ∀ (hr : (((P.datum s).perturb hq).upTo m).IsRegular) d
        (hr' : (((P.datum s').perturb hq').upTo m').IsRegular) d',
        let N := hr.counted d
        let N' := hr'.counted d'
        ∃ F G H H', N.IsInvertibleOn N' SliceDatum.IsNext η (N.chainsUpTo k) F G H ∧
          N'.IsInvertibleOn N SliceDatum.IsNext η (N'.chainsUpTo k) G F H' := by
  by_cases hf : HasFlatConnection (P.datum t).isLocalFrameOn (P.datum t).field
  · obtain ⟨ρ, hρ, h⟩ := P.exists_hasHillMaps hf (η := η / 7) (by positivity)
    refine ⟨ρ, hρ, fun {s s'} hs hs' {q q' hq hq'} h1 h2 ha ha' {m m' k} hk hk' hr d hr' d' => ?_⟩
    have h0 (s : ℝ) : HasFlatConnection (P.datum s).isLocalFrameOn (P.datum s).field :=
      hasFlatConnection_of_eq rfl hf
    have h3 := (h hs hs' h1 h2 ha ha').exists_isInvertibleOn (by positivity) (h0 s) (h0 s') ha ha'
      hr d hr' d' (h hs' hs h2 h1 ha' ha) hk hk'
    rwa [mul_div_cancel₀ η (by norm_num)] at h3
  · obtain ⟨ρ, hρ, h⟩ := P.exists_continuation_of_not_hasFlatConnection hf hη
    refine ⟨ρ, hρ, fun {s s'} hs hs' {q q' hq hq'} h1 h2 _ _ {m m' k} _ _ hr d hr' d' => ?_⟩
    obtain ⟨F, G, H, H', h3, h4⟩ := h hs hs' h1 h2 hr d hr' d'
    exact ⟨F, G, H, H', h3.of_top _, h4.of_top _⟩

end DataPath

end FurtherProofs.MonopoleKnot
