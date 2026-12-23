/-
The “to” complexes of one torsion class are equivalent in low degrees.
-/
import Canon.Lemmas.MonopoleFloer.Push.CheckComplex
import Canon.Lemmas.MonopoleFloer.Push.Lines

/-!
# The “to” complexes of one torsion class are equivalent in low degrees

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_isEquivalenceBelow_checkComplex`: the equivalence,
  over every ring; the shift of the degrees does not depend on the perturbations.
-/

open scoped ContDiff
open Manifold MonopoleFloer

namespace FurtherProofs.MonopoleKnot.SliceDatum

open LevelComplex (mapEntries)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {D D' : SliceDatum} {f : D.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} {f' : D'.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y}
  (h : D.IsOver o s f) (h' : D'.IsOver o s f') (hf : HasFlatConnection D.isLocalFrameOn D.field)
  (hf' : HasFlatConnection D'.isLocalFrameOn D'.field)

include h h' hf hf'

/-- **The “to” complexes** of data of one torsion class are equivalent in low degrees, over every
ring.  The shift of the degrees does not depend on the perturbations. -/
theorem exists_isEquivalenceBelow_checkComplex {R : Type*} [CommRing R] (φ : ℤ →+* R) : ∃ c : ℤ,
    ∀ {q} (hq : IsTame D.isLocalFrameOn D.field q),
      IsAdmissiblePerturbation D.isLocalFrameOn D.field q →
      ∀ (d : (D.perturb hq).OrientationData) {p : D.Slice}
        (σ : {σ // IsGenericSection D.isLocalFrameOn D.field q p σ}),
      ∃ deg, MonopoleFloer.IsDegree D.isLocalFrameOn D.field q deg ∧
        (∀ a, (a ∈ irreducibleClasses _ _ _ → deg a = (D.perturb hq).degree a) ∧
          (a ∈ stableClasses _ _ _ → (D.perturb hq).degree a ≤ deg a)) ∧
    ∀ {q'} (hq' : IsTame D'.isLocalFrameOn D'.field q'),
      IsAdmissiblePerturbation D'.isLocalFrameOn D'.field q' →
      ∀ (d' : (D'.perturb hq').OrientationData) {p' : D'.Slice}
        (σ' : {σ // IsGenericSection D'.isLocalFrameOn D'.field q' p' σ}),
      ∃ deg', MonopoleFloer.IsDegree D'.isLocalFrameOn D'.field q' deg' ∧
        (∀ a, (a ∈ irreducibleClasses _ _ _ → deg' a = (D'.perturb hq').degree a) ∧
          (a ∈ stableClasses _ _ _ → (D'.perturb hq').degree a ≤ deg' a)) ∧
    ∃ N₀, ∀ N ≥ N₀, ∃ f, IsEquivalenceBelow N (fun x : (D.perturb hq).CheckClass => deg x)
      (mapEntries φ ((D.perturb hq).checkDifferential d))
      (mapEntries φ ((D.perturb hq).checkAction d σ))
      (fun x : (D'.perturb hq').CheckClass => deg' x + c)
      (mapEntries φ ((D'.perturb hq').checkDifferential d'))
      (mapEntries φ ((D'.perturb hq').checkAction d' σ')) f := by
  obtain ⟨c, hL⟩ := exists_isEquivalenceBelow h h' hf hf'
  refine ⟨c, fun {q} hq ha d p σ => ?_⟩
  obtain ⟨deg, hdeg, h1, N₀, hN⟩ := exists_isEquivalenceBelow_check (D := D.perturb hq) hf ha d σ φ
  refine ⟨deg, hdeg, h1, fun {q'} hq' ha' d' p' σ' => ?_⟩
  obtain ⟨deg', hdeg', h2, N₀', hN'⟩ :=
    exists_isEquivalenceBelow_check (D := D'.perturb hq') hf' ha' d' σ' φ
  refine ⟨deg', hdeg', h2, max N₀ (N₀' + c), fun N hNN => ?_⟩
  have hC := isGradedComplex_of_hasFlatConnection (D := D.perturb hq) hf ha d σ hdeg
  obtain ⟨R₁, h₁⟩ := hN N (by omega)
  obtain ⟨R₂, h₂⟩ := hN' (N - c) (by omega)
  obtain ⟨R₃, h₃⟩ := hL hq hq' ha ha' (N + 1) (max R₁ R₂)
  obtain ⟨k, hk, hk'⟩ := exists_isHillFor (D := D.perturb hq) (D' := D'.perturb hq') ha ha'
    (max R₃ (max R₁ R₂))
  obtain ⟨P⟩ := nonempty_push (D := D.perturb hq) hf ha σ.2 hk
  obtain ⟨P'⟩ := nonempty_push (D := D'.perturb hq') hf' ha' σ'.2 hk'
  obtain ⟨dK, h₁⟩ := h₁ k (hk.mono ((le_max_left _ _).trans (le_max_right _ _))) P
  obtain ⟨dK', h₂⟩ := h₂ k (hk'.mono ((le_max_right _ _).trans (le_max_right _ _))) P'
  obtain ⟨n, h₁, h₂, L₁, L₂, A, A', hA, hA', f₂, hf₂, H, hH⟩ := (h₁.and (h₂.and (h₃ k
    (hk.mono (le_max_left _ _)) (hk'.mono (le_max_left _ _)) P P' dK dK'))).exists
  obtain ⟨⟨f₁, hf₁⟩, -⟩ := h₁ (hA.mono (le_max_left _ _))
  obtain ⟨-, ⟨f₃, hf₃⟩, -⟩ := h₂ (hA'.mono (le_max_right _ _))
  have hK := hA.isGradedComplex hf (dK n)
  have hK' := (hA'.isGradedComplex hf' (dK' n)).add_const c
  have hf₂' := hf₂.map φ hK hK' hH
  have hf₃' := hf₃.add_const c
  rw [add_sub_cancel_right] at hf₂'
  rw [sub_add_cancel] at hf₃'
  exact ⟨_, (hf₃'.comp (hK.map φ) (hK'.map φ) hf₂').comp (hC.map φ) (hK.map φ) hf₁⟩

end FurtherProofs.MonopoleKnot.SliceDatum
