import Canon.Bridge.Proofs.Surface.CutSystem.Transport
import Canon.Bridge.Proofs.Surface.CutSystem.Transport.Basic
import Canon.Bridge.Proofs.Surface.CutSystem.Vertices
import Canon.Lemmas.Manifold.Orientation.SurfaceInjection
import Canon.Lemmas.Surface.SmoothClassification
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph.Pairs
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.VertexMap

/-!
# Cut systems of smooth curves

The proofs call finitely many disjoint smooth curves with connected complement a cut system.  The
official cut systems of a closed surface of genus `g` are sets of `g` isotopy classes with such
representatives.  So the families of the proofs are the subfamilies of the official cut systems,
and those of `g` curves are the official ones.

## Main results

All in the namespace `Published3.Links.CutSystem`.

* `isCutSystem_iff_exists_subset`: any number of curves.
* `isCutSystem_iff_exists_eq`: as many curves as the genus.
-/

open Set Function
open scoped Manifold ContDiff

namespace Published3.Links.CutSystem

open Canon

variable {F : Type} [TopologicalSpace F] [T2Space F] [CompactSpace F]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] {n g : ℕ}

omit [T2Space F] [CompactSpace F] in
/-- A smooth closed surface of genus `g` is orientable. -/
theorem nonempty_orientation (hF : Surface.IsOfType F g 0 0) :
    Nonempty (ManifoldOrientation (𝓡 2) F) := by
  obtain ⟨D, P, -, -, -, -, ⟨e⟩⟩ := hF
  have : IsManifold (𝓡 2) 1 (Surface.standard g) := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold (𝓡 2) 1 F := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨o⟩ := Manifold.IsOrientableB.of_continuous_injective (I := 𝓡 2) (I' := 𝓡 2)
    (f := fun x => (e x : Surface.standard g)) (continuous_subtype_val.comp e.continuous)
    (fun x y hxy => e.injective (Subtype.ext hxy)) ⟨Surface.standardOrientation g⟩
  exact ⟨o.toOther⟩

omit [T2Space F] [CompactSpace F] in
/-- A closed oriented surface of genus `g` has a maximal system of `g` smooth curves. -/
theorem nonempty_cutVertex (o : ManifoldOrientation (𝓡 2) F) (hF : Surface.IsOfType F g 0 0) :
    Nonempty (CutVertex g F) := by
  obtain ⟨x⟩ := StandardSurface.nonempty_cutVertex g
  obtain ⟨d⟩ := hF.nonempty_homeomorph_standardCollar
  obtain ⟨e, -⟩ := Surface.exists_diffeomorph_of_isOfType (Manifold.Orientation.ofOther o)
    (Manifold.Orientation.ofOther (StandardCollar.surface g).orientation) hF
    (Surface.IsOfType.of_homeomorph hF d.symm)
  exact ⟨x.map e.symm⟩

/-- Disjoint smooth curves of a closed surface of genus `g` are a cut system in the sense of the
proofs exactly when their classes are distinct and belong to one official cut system. -/
theorem isCutSystem_iff_exists_subset (hF : Surface.IsOfType F g 0 0)
    {x : Fin n → SimpleClosedCurve (𝓡 2) F}
    (hx : Pairwise fun i j => Disjoint (x i).range (x j).range) :
    IsCutSystem x ↔ Injective (fun i => (x i).curveClass) ∧
      ∃ s : Surface.CutSystem F g, range (fun i => (x i).curveClass) ⊆ s.curves := by
  have : ConnectedSpace F := hF.connectedSpace
  obtain ⟨o⟩ := nonempty_orientation hF
  constructor
  · intro h
    obtain ⟨v⟩ := nonempty_cutVertex o hF
    have hn := v.le_of_isCutSystem o h
    obtain ⟨z, hz⟩ := v.exists_curve_castLE_eq o h hn
    have hz' (i : Fin n) : (z.curve (Fin.castLE hn i)).curveClass = (x i).curveClass := by rw [hz]
    refine ⟨fun i j hij => Fin.castLE_injective hn (z.injective_curveClass o ?_), z.toCutSystem o,
      range_subset_iff.2 fun i => ⟨_, hz' i⟩⟩
    exact (hz' i).trans (hij.trans (hz' j).symm)
  · rintro ⟨hinj, s, hs⟩
    obtain ⟨y, hy, hyc, hys⟩ := s.exists_smooth
    choose σ hσ using fun i => (hs.trans hys.subset) (mem_range_self i)
    have hσi : Injective σ := fun i j hij => hinj ((hσ i).symm.trans (hij ▸ hσ j))
    have hyσ := hyc.comp_injective hσi
    obtain ⟨f, hf, hfi⟩ := exists_isCompactlyIsotopicToId_forall_image_eq o (x := y ∘ σ) (y := x)
      hyσ.1 (fun i => by simpa using hyσ.isPreconnected_compl {i}) hx hinj hσ
    obtain ⟨Φ, -, -, -, rfl, -⟩ := hf
    refine ⟨hx, ?_⟩
    rw [← iUnion_congr hfi, ← image_iUnion, ← image_compl_eq (f := ⇑(Φ 1)) (Φ 1).bijective]
    exact hyσ.2.image _ (Φ 1).contMDiff.continuous.continuousOn

/-- As many disjoint smooth curves as the genus are a cut system in the sense of the proofs exactly
when their classes form an official cut system. -/
theorem isCutSystem_iff_exists_eq (hF : Surface.IsOfType F g 0 0)
    {x : Fin g → SimpleClosedCurve (𝓡 2) F}
    (hx : Pairwise fun i j => Disjoint (x i).range (x j).range) :
    IsCutSystem x ↔
      ∃ s : Surface.CutSystem F g, s.curves = range fun i => (x i).curveClass := by
  rw [isCutSystem_iff_exists_subset hF hx]
  constructor
  · rintro ⟨hinj, s, hs⟩
    refine ⟨s, (eq_of_subset_of_ncard_le hs ?_ s.finite_curves).symm⟩
    rw [s.ncard_curves, ← image_univ, ncard_image_of_injective _ hinj, ncard_univ, Nat.card_fin]
  · rintro ⟨s, hs⟩
    refine ⟨injOn_univ.1 ((ncard_image_iff finite_univ).1 ?_), s, hs.superset⟩
    rw [image_univ, ← hs, s.ncard_curves, ncard_univ, Nat.card_fin]

end Published3.Links.CutSystem
