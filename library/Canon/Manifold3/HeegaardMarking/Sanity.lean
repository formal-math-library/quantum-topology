/-
Tests for markings of Heegaard splittings.
-/
import Canon.Manifold3.HeegaardMarking
import Canon.Manifold3.Heegaard
import Canon.Manifold.Orientation.Euclidean
import Canon.Manifold.Orientation.Sphere
import Canon.Lemmas.BordismPresentation.Generation.Handle.LocalSign
import Canon.Lemmas.Manifold.Orientation.LinearSign
import Canon.Lemmas.Casson.HandlebodyIdentification
import Canon.Lemmas.Manifold3.Heegaard
import Canon.Surface.Basic.Witnesses.Genus

/-!
# Tests for `Manifold3.HeegaardMarking`

The standard handlebody in space is marked by the identity for the standard orientation and is
not marked by it for the opposite one.  The splitting of the oriented three-sphere into two
hemispheres has a marking of genus zero.  A marking identifies the common surface with the
standard surface of its genus, so a pair has markings of one genus only, and there is none when
either piece is empty.
-/

namespace Manifold3.HeegaardMarkingSanity

open scoped Manifold RealInnerProductSpace
open Set Metric

/-- The standard handlebody of genus `g`, as a subset of space. -/
def spaceHandlebody (g : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | ((⟨p 0, p 1⟩ : ℂ), p 2) ∈ handlebody g}

/-- The closure of the outside of the standard handlebody in space. -/
def spaceOutside (g : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | ((⟨p 0, p 1⟩ : ℂ), p 2) ∉ interior (handlebody g)}

/-- The identity is a marking of the standard handlebody in oriented space. -/
theorem identity_isMarking (g : ℕ) :
    ∃ m : HeegaardMarking (Manifold.Orientation.euclidean 3) g (spaceHandlebody g)
        (spaceOutside g),
      ∀ p : spaceHandlebody g,
        (m.toModel p : ℂ × ℝ) = ((⟨(p : EuclideanSpace ℝ (Fin 3)) 0, p.1 1⟩ : ℂ), p.1 2) := by
  refine ⟨⟨Casson.planeSplit.toHomeomorph.subtype fun _ => Iff.rfl, fun x => ?_,
    fun f hf p hp => ?_⟩, fun p => rfl⟩
  · show Casson.planeSplit x.1 ∉ interior (handlebody g) ↔
      Casson.planeSplit x.1 ∈ frontier (handlebody g)
    have hx : Casson.planeSplit x.1 ∈ handlebody g := x.2
    rw [(isClosed_handlebody g).frontier_eq, mem_sdiff]
    exact ⟨fun h => ⟨hx, h⟩, fun h => h.2⟩
  · have hV : IsOpen (Casson.planeSplit ⁻¹' interior (handlebody g)) :=
      isOpen_interior.preimage Casson.planeSplit.continuous
    refine ((Manifold.Orientation.hasLocalSign_of_det_pos (LinearEquiv.refl ℝ _) p (by simp))).congr ?_
    filter_upwards [hV.mem_nhds (show p ∈ _ from hp)] with q hq
    exact ((hf q (interior_subset hq)).trans (Casson.planeSplit.symm_apply_apply q)).symm

/-- The identity is no marking of the standard handlebody for the opposite orientation. -/
theorem identity_not_isMarking_reversed (g : ℕ) :
    ¬ ∃ m : HeegaardMarking (-(Manifold.Orientation.euclidean 3)) g (spaceHandlebody g)
        (spaceOutside g),
      ∀ p : spaceHandlebody g,
        (m.toModel p : ℂ × ℝ) = ((⟨(p : EuclideanSpace ℝ (Fin 3)) 0, p.1 1⟩ : ℂ), p.1 2) := by
  rintro ⟨m, hm⟩
  obtain ⟨q, hq⟩ := interior_handlebody_nonempty g
  set p := Casson.planeSplit.symm q with hp
  have hpq : Casson.planeSplit p = q := Casson.planeSplit.apply_symm_apply q
  have h := m.hasLocalSign id (fun y hy => ?_) p (show Casson.planeSplit p ∈ _ from hpq ▸ hq)
  · have h' := h.unique isOpen_univ continuousOn_id (injOn_id _) (mem_univ p)
      (Manifold.Orientation.hasLocalSign_of_det_pos (LinearEquiv.refl ℝ _) p (by simp)).neg
    norm_num at h'
  · have hy' : m.toModel ⟨y, hy⟩ = ⟨modelPoint y, hy⟩ := Subtype.ext (hm ⟨y, hy⟩)
    rw [← hy', Homeomorph.symm_apply_apply]
    rfl

/-- The splitting of the oriented three-sphere into two hemispheres has a marking of genus
zero. -/
theorem nonempty_hemispheres (v : EuclideanSpace ℝ (Fin 4)) (hv : ‖v‖ = 1) :
    Nonempty (HeegaardMarking (Manifold.sphereOrientation 3) 0
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | 0 ≤ ⟪(x : EuclideanSpace ℝ (Fin 4)), v⟫}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        ⟪(x : EuclideanSpace ℝ (Fin 4)), v⟫ ≤ 0}) := by
  have h := isHeegaardSplitting_hemispheres (E := EuclideanSpace ℝ (Fin 4)) (by simp) v hv
  obtain ⟨e, f, he, hf, hs⟩ := h.exists_positive_identification (Manifold.sphereOrientation 3)
  refine ⟨⟨e, he, fun f' hf' p hp => (hs p hp).congr ?_⟩⟩
  have hV : IsOpen (Casson.planeSplit ⁻¹' interior (handlebody 0)) :=
    isOpen_interior.preimage Casson.planeSplit.continuous
  filter_upwards [hV.mem_nhds (show p ∈ _ from hp)] with q hq
  exact (hf q (interior_subset hq)).trans (hf' q (interior_subset hq)).symm

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {g : ℕ} {U V : Set M}

/-- A marking identifies the common surface with the standard closed surface of genus `g`. -/
theorem nonempty_homeomorph_inter_standard (m : HeegaardMarking o g U V) :
    Nonempty ((U ∩ V : Set M) ≃ₜ Surface.standard g) := by
  obtain ⟨e'⟩ := nonempty_homeomorph_frontier_handlebody_standard g
  have hfr : frontier (handlebody g) ⊆ handlebody g := (isClosed_handlebody g).frontier_subset
  let e₁ : (U ∩ V : Set M) ≃ₜ frontier (handlebody g) :=
    { toFun := fun x => ⟨m.toModel ⟨x, x.2.1⟩, (m.mem_iff _).1 x.2.2⟩
      invFun := fun q => ⟨m.toModel.symm ⟨q, hfr q.2⟩, (m.toModel.symm ⟨q, hfr q.2⟩).2,
        (m.mem_iff _).2 (by rw [Homeomorph.apply_symm_apply]; exact q.2)⟩
      left_inv := fun x =>
        Subtype.ext (congrArg Subtype.val (m.toModel.symm_apply_apply ⟨x, x.2.1⟩) :)
      right_inv := fun q =>
        Subtype.ext (congrArg Subtype.val (m.toModel.apply_symm_apply ⟨q, hfr q.2⟩) :)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨e₁.trans e'⟩

/-- A pair has markings of one genus only. -/
theorem genus_unique {g' : ℕ} (m : HeegaardMarking o g U V) (m' : HeegaardMarking o g' U V) :
    g = g' := by
  obtain ⟨e⟩ := nonempty_homeomorph_inter_standard m
  obtain ⟨e'⟩ := nonempty_homeomorph_inter_standard m'
  exact Surface.eq_of_homeomorph_standard (e.symm.trans e')

/-- An empty first piece has no marking. -/
theorem isEmpty_empty : IsEmpty (HeegaardMarking o g (∅ : Set M) V) :=
  ⟨fun m => by
    obtain ⟨q, hq⟩ := interior_handlebody_nonempty g
    exact (m.toModel.symm ⟨q, interior_subset hq⟩).2⟩

/-- With an empty second piece there is no boundary surface and so no marking. -/
theorem isEmpty_of_snd_empty : IsEmpty (HeegaardMarking o g U (∅ : Set M)) :=
  ⟨fun m => by
    obtain ⟨q, hq⟩ := frontier_handlebody_nonempty g
    have h := (m.mem_iff (m.toModel.symm ⟨q, (isClosed_handlebody g).frontier_subset hq⟩)).2
      (by rw [Homeomorph.apply_symm_apply]; exact hq)
    exact h⟩

end Manifold3.HeegaardMarkingSanity
