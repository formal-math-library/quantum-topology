import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Bound.Levels
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Bound.SheetEuler

/-!
# Surfaces bounded by their curves on the edge

A surface in a piece without sphere components, each component of which has Euler characteristic
at most one, and not positive off the edge unless it is a sphere, has an Euler characteristic at
most the number of components of its part on the edge. Slices and sheets are such surfaces.

## Main results

* `Canon.Sutured.Piece.exists_hasEulerChar_levelSlice_le`
* `Canon.Sutured.Piece.IsSheet.exists_hasEulerChar_le`
-/

noncomputable section

open Set Function Topology Metric
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {P : Piece N}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- A component of a set that is no sphere in the set is no sphere. -/
theorem _root_.Canon.Sutured.SphereFree.isEmpty_connectedComponent {A : Set N}
    (h : SphereFree A) (x : A) :
    IsEmpty (connectedComponent x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  ⟨fun E => (h x.1 x.2).false (((Homeomorph.setCongr (connectedComponentIn_eq_image x.2)).trans
    (IsEmbedding.subtypeVal.homeomorphImage _).symm).trans E)⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- A set homeomorphic to one without sphere components has none. -/
theorem _root_.Canon.Sutured.SphereFree.of_homeomorph {A B : Set N} (h : SphereFree A)
    (e : A ≃ₜ B) : SphereFree B := by
  refine fun y hy => ⟨fun E => (h.isEmpty_connectedComponent (e.symm ⟨y, hy⟩)).false ?_⟩
  have himg : e '' connectedComponent (e.symm ⟨y, hy⟩) = connectedComponent ⟨y, hy⟩ := by
    rw [← connectedComponentIn_univ, e.image_connectedComponentIn (mem_univ _), image_univ,
      e.surjective.range_eq, connectedComponentIn_univ, e.apply_symm_apply]
  exact (((e.image _).trans (Homeomorph.setCongr himg)).trans
    ((IsEmbedding.subtypeVal.homeomorphImage _).trans
      (Homeomorph.setCongr (connectedComponentIn_eq_image hy).symm))).trans E

/-- Components meeting the edge are no more than those of the part on the edge. -/
private theorem exists_hasEulerChar_le_card {L E : Set N} (hE : ∀ x, x ∈ E ↔ x ∈ P.edge ∧ x ∈ L)
    (hLfin : (range (connectedComponent : L → Set L)).Finite)
    (hcomp : ∀ x : L, ∃ χ, HasEulerChar (connectedComponent x) χ ∧ χ ≤ 2 ∧
      ((∃ y ∈ connectedComponent x, P.height y.1 = 0) → χ ≤ 1) ∧
      ((∀ y ∈ connectedComponent x, P.height y.1 ≠ 0) →
        IsEmpty (connectedComponent x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → χ ≤ 0))
    (hsf : SphereFree L) (hfin : (range (connectedComponent : E → Set E)).Finite) :
    ∃ χ, HasEulerChar L χ ∧ χ ≤ hfin.toFinset.card := by
  classical
  let w : Set L → ℤ := fun C => if ∃ y ∈ C, P.height y.1 = 0 then 1 else 0
  obtain ⟨χ, hχ, hle⟩ := exists_hasEulerChar_of_components hLfin w fun x => by
    obtain ⟨a, ha, -, h1, h0⟩ := hcomp x
    refine ⟨a, ha, ?_⟩
    simp only [w]
    split_ifs with h
    · exact h1 h
    · exact h0 (fun y hy hy0 => h ⟨y, hy, hy0⟩) (hsf.isEmpty_connectedComponent x)
  refine ⟨χ, hχ, hle.trans ?_⟩
  simp only [w, Finset.sum_boole, Nat.cast_le]
  let F : E → L := fun z => ⟨z.1, ((hE z.1).1 z.2).2⟩
  have hF : Continuous F := continuous_subtype_val.subtype_mk _
  let G : Set E → Set L := fun T =>
    if hT : T.Nonempty then connectedComponent (F hT.choose) else ∅
  refine le_trans (Finset.card_le_card (t := hfin.toFinset.image G) fun C hC => ?_)
    Finset.card_image_le
  obtain ⟨hC, y, hy, hy0⟩ := Finset.mem_filter.1 hC
  obtain ⟨x, rfl⟩ := hLfin.mem_toFinset.1 hC
  let z : E := ⟨y.1, (hE y.1).2 ⟨hy0, y.2⟩⟩
  refine Finset.mem_image.2 ⟨connectedComponent z, hfin.mem_toFinset.2 (mem_range_self z), ?_⟩
  have hne : (connectedComponent z).Nonempty := ⟨z, mem_connectedComponent⟩
  simp only [G, dif_pos hne]
  have hin : F hne.choose ∈ connectedComponent y := (isPreconnected_connectedComponent.image F
    hF.continuousOn).subset_connectedComponent ⟨z, mem_connectedComponent, rfl⟩
    ⟨hne.choose, hne.choose_spec, rfl⟩
  exact (connectedComponent_eq hin).symm.trans (connectedComponent_eq hy).symm

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]

/-- A slice without sphere components has an Euler characteristic at most the number of
components of its part on the edge. -/
theorem exists_hasEulerChar_levelSlice_le (hN : IsOrientableManifold 3 N) {U : N → ℝ}
    (hU : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ U) (ht : P.AreLevelsTransversal U) (i : ℤ)
    (hsf : SphereFree (P.levelSlice U i))
    (hfin : (range (connectedComponent : {x | x ∈ P.edge ∧ U x = i + 1 / 2} →
      Set {x | x ∈ P.edge ∧ U x = i + 1 / 2})).Finite) :
    ∃ χ, HasEulerChar ↥(P.levelSlice U i) χ ∧ χ ≤ hfin.toFinset.card :=
  exists_hasEulerChar_le_card (L := P.levelSlice U i) (E := {x | x ∈ P.edge ∧ U x = i + 1 / 2})
    (fun _ => ⟨fun h => ⟨h.1, edge_subset_side h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩)
    (exists_hasEulerChar_levelSlice hN hU ht i).1
    (exists_hasEulerChar_component_levelSlice hN hU ht i) hsf hfin

/-- A sheet without sphere components has an Euler characteristic at most the number of
components of its rim. -/
theorem IsSheet.exists_hasEulerChar_le (hN : IsOrientableManifold 3 N) {φ : N → ℂ}
    (hφ : P.IsSheet φ) (hsf : SphereFree (P.sheet φ))
    (hfin : (range (connectedComponent : P.rim φ → Set (P.rim φ))).Finite) :
    ∃ χ, HasEulerChar ↥(P.sheet φ) χ ∧ χ ≤ hfin.toFinset.card :=
  exists_hasEulerChar_le_card (L := P.sheet φ) (E := P.rim φ)
    (fun _ => ⟨fun h => ⟨h.1, edge_subset_side h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩)
    (exists_hasEulerChar_levelPart hN P.isCompactSide hφ.contMDiff_im
      (isOpen_lt continuous_const (Complex.continuous_re.comp hφ.contMDiff.continuous))
      hφ.sheet_eq hφ.isCompact_sheet (fun x hx => hφ.regular x hx.1 hx.2)
      fun x hx h0 => surjective_mfderiv_swap_pair (hφ.contMDiff_im.mdifferentiableAt (by simp))
        (P.isCompactSide.contMDiff.mdifferentiableAt (by simp)) (hφ.transverse x h0 hx.2)).1
    (hφ.exists_hasEulerChar_component hN) hsf hfin

end Canon.Sutured.Piece

end
