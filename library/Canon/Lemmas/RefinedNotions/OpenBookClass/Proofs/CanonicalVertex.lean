/-
Every structure has a vertex with a canonical system of orientations.
-/
import Canon.Lemmas.FloerTheory.GenericPaths.Proofs.Nonempty
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.EvenLower
import Canon.Lemmas.FloerTheory.TwistedInfinity.Proofs.IntegralLines
import Canon.Lemmas.FloerTheory.TwistedInfinity.Proofs.WoundOverlay
import Canon.Lemmas.FloerAnalysis.Naturality.Proofs.VertexExists
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.WoundSystems

/-!
# Vertices with canonical systems

Some diagram of the manifold is wound until the twisted discs have one line for each class of fields
with torsion, which makes some system of orientations canonical.  The basepoint is moved to that of
the manifold by an isotopy (Ozsváth and Szabó, *Holomorphic disks and three-manifold invariants:
properties and applications*, Section 10).

## Main result

* `RefinedNotions.exists_isCanonicalOrientation`
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer FloerAnalysis Manifold3
open FloerTheory.TorsionNonvanishing FloerTheory.TwistedInfinity

noncomputable section

namespace RefinedNotions

/-- **Every structure has a vertex with a canonical system of orientations**, in each flavour. -/
theorem exists_isCanonicalOrientation (X : BasedThreeManifold) (f : Flavour) (s : X.SpinClass) :
    ∃ (n : FloerVertex X f s) (or : n.diagram.Orientations),
      n.diagram.IsCanonicalOrientation or s := by
  obtain ⟨D, hD, hDi, hDe⟩ := exists_diagram_even_lower X.orientation
  have hd : 0 < D.genus + 1 - 1 := by omega
  obtain ⟨k, F, hFl, -, h₁⟩ := exists_woundOverlay D hD hDi hDe hd s
  let e₀ : Fin k ↪ Fin k := .refl _
  have he₀ : Finset.univ.map e₀ = Finset.univ := Finset.map_refl
  obtain ⟨N₁, h₁⟩ := ((hasIntegralLines F hd e₀).and (h₁ _ he₀)).mono
    fun N h hw hN H => And.intro hN H
  obtain ⟨δ₀, hδ₀, hwind⟩ := F.exists_isWinding (-(N₁ : ℤ))
  obtain ⟨δ₁, hδ₁, h₁⟩ := h₁ N₁ le_rfl
  have hflat {r : ℝ} (hr : 0 < r) : IsFlatTranslate r (0 : Fin (D.genus + 1 - 1) → ℝ → ℝ) :=
    fun j => ⟨contDiff_const, fun _ => rfl, fun t => ⟨by simpa using hr.le, by simp [hr.le]⟩⟩
  have hw := hwind 0 (hflat hδ₀)
  obtain ⟨hN, hlines, w, ⟨E, e, hE⟩, H⟩ := h₁ 0 (hflat hδ₁) hw
  obtain ⟨hadm, hinf, x, hx, r, hxr, y, hy, hyr⟩ := H E e hE
  -- the basepoint is moved to that of the manifold
  obtain ⟨φ, hφw, -, hφo, hφi⟩ := Manifold.exists_diffeomorph_apply_eq_of_isPreconnected
    (I := 𝓡 3) (M := X.carrier) isOpen_univ isPreconnected_univ
    (fun x _ => BoundarylessManifold.isInteriorPoint) (mem_univ (E.inclusion E.basepoint))
    (mem_univ X.basepoint)
  have hφs := isCarriedBy_self_of_isSmoothlyIsotopicRefl hφi s
  let E' := pushforwardDiagram E φ (hφo X.orientation)
  have hinf' : E'.IsAdmissibleFor .infinity s := isAdmissibleFor_pushforwardDiagram hinf φ _ hφs
  obtain ⟨J, hJ⟩ := FloerTheory.GenericPaths.nonempty_genericPaths E'
  obtain ⟨Δ⟩ := Diag.nonempty_analyticData (windDiagram hd (Finset.univ.map e₀) hw)
  have hel : range (fun i => range (e ∘ F.lower i)) = range (range ∘ E.lower) :=
    hFl ▸ hE.range_lower
  have hnot (i) := hw.turn_notMem (show (-(N₁ : ℤ)) ≠ 0 by omega) (Finset.univ.map e₀) i
  obtain ⟨or, hor⟩ := OpenBookClass.exists_isCanonicalOrientation_of_lines (D := E')
    (P := windDiagram hd (Finset.univ.map e₀) hw) rfl (hw.isAdmissible hd (by omega) _)
    (hE.genus_eq ▸ hd) e hE.isOrientationPreservingOn hel hE.range_upper hx hxr
    hyr ((spinGenerators_pushforwardDiagram E φ _ hφs).symm ▸ hy) hinf' (fun i => (hnot i).1)
    (fun i => (hnot i).2) (arePeriodicCoordinates_turn F hw e₀) (hlines Δ)
  exact ⟨{
    diagram := E'
    path := J
    inclusion_basepoint := hφw
    isAdmissible := isAdmissibleFor_pushforwardDiagram ⟨fun _ => hinf.1 trivial,
      fun _ => AnalyticAdmissible.isWeaklyAdmissible_of_isAdmissible hadm s⟩ φ _ hφs
    mem_generic := hJ }, or, hor⟩

end RefinedNotions
