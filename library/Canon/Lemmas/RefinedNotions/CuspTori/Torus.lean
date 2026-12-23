/-
Torus cusps are the cusps whose boundary surface is a torus.
-/
import Canon.Lemmas.FurtherTheory.KnotResurgence.MeridianPeripheral
import Canon.Lemmas.FurtherTheory.KnotResurgence.Peripheral.TorusHomeomorph
import Canon.Lemmas.Surface.EulerType

/-!
# Torus cusps are tori

The truncation triangles at a cusp of an oriented ideal triangulation make up a closed connected
surface in the boundary of the triangulated space.  Its Euler characteristic is the number of
vertices less half the number of triangles, so by the classification of surfaces the cusp has
half as many vertices as triangles exactly when this surface is a torus.

## Main results

* `RefinedNotions.CuspTori.two_mul_eulerCharacteristic_cuspTorus`: the Euler characteristic of the
  surface at a cusp.
* `RefinedNotions.CuspTori.isTorusCusped_iff`: all cusps are tori.
* `RefinedNotions.CuspTori.isOneCusped_iff`: there is one cusp, and it is a torus.
-/

noncomputable section

open Finset TuraevViro TuraevViro.GluedTetrahedra AlgebraicTopology Surface
open SpineCalculus SpineCalculus.CuspPattern Published2 Published2.CuspTriangulation

namespace RefinedNotions.CuspTori

universe u

variable {M : Type u} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- The surface at a cusp has a genus, which is found from the numbers of vertices and triangles. -/
theorem exists_isOfType_cuspTorus (hT : T.IsOrientedIdeal) (h : T.Cusp) :
    ∃ g : ℕ, IsOfType (T.cuspTorus h) g 0 0 ∧
      2 * Nat.card {v : T.CuspVertex // CuspVertex.cusp T v = h} + 4 * g =
        Nat.card {x : T.Tet × Fin 4 // T.cuspAt x.1 x.2 = h} + 4 := by
  classical
  have : ConnectedSpace (IdealRealization (cuspTriangulation T h)) :=
    connectedSpace_idealRealization hT
  have : Fact (SideLeTwo (cuspTriangulation T h)) := ⟨sideLeTwo⟩
  obtain ⟨⟨t, a⟩, hrep⟩ := Quot.exists_rep h
  have : Nonempty (Triangle T h) := ⟨⟨(t, a), hrep⟩⟩
  obtain ⟨g, htype, hcount⟩ := IdealRealization.exists_isOfType (side := cuspTriangulation T h)
    sideLeTwo exists_side_eq_edge exists_ne_side_eq
  obtain ⟨K, _, _, _, -, V, P, -, -, -, -, -, hK, -, hP, -⟩ :=
    IdealRealization.exists_closedTriangulation (side := cuspTriangulation T h) exists_side_eq_edge
      not_isBoundarySide htype
  obtain ⟨e⟩ := Peripheral.nonempty_closedRealization_homeomorph hT h
  refine ⟨g, hK.of_homeomorph ((hP ▸ P.toHomeomorph).symm.trans e), ?_⟩
  have hE := two_mul_card_edge (T := T) (h := h)
  rw [card_quot_cornerGlued hT, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at hcount
  simp only [CuspPattern.Edge, Triangle] at hE hcount
  omega

/-- **The Euler characteristic of the surface at a cusp** is the number of its vertices less half
the number of its triangles. -/
theorem two_mul_eulerCharacteristic_cuspTorus (hT : T.IsOrientedIdeal) (h : T.Cusp) :
    2 * eulerCharacteristic (T.cuspTorus h) =
      2 * Nat.card {v : T.CuspVertex // CuspVertex.cusp T v = h} -
        Nat.card {x : T.Tet × Fin 4 // T.cuspAt x.1 x.2 = h} := by
  obtain ⟨g, hg, hcount⟩ := exists_isOfType_cuspTorus hT h
  rw [hg.eulerCharacteristic_eq_of_punctured]
  omega

/-- **Torus cusps are tori**: an oriented ideal triangulation has torus cusps exactly when the
surface at every cusp is a torus. -/
theorem isTorusCusped_iff : T.IsTorusCusped ↔
    T.IsOrientedIdeal ∧ ∀ h, Nonempty (T.cuspTorus h ≃ₜ Circle × Circle) := by
  classical
  refine ⟨fun hT => ⟨hT.1, Peripheral.nonempty_homeomorph_cuspTorus hT⟩, fun ⟨hT, H⟩ =>
    ⟨hT, fun h => ?_⟩⟩
  obtain ⟨e⟩ := H h
  have h0 := two_mul_eulerCharacteristic_cuspTorus hT h
  rw [(isOfType_torus.of_homeomorph e.symm).eulerCharacteristic_eq_of_punctured] at h0
  have h1 : 2 * Nat.card {v : T.CuspVertex // CuspVertex.cusp T v = h} =
      Nat.card {x : T.Tet × Fin 4 // T.cuspAt x.1 x.2 = h} := by
    omega
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Fintype.card_subtype] at h1
  convert h1 using 3

/-- **One-cusped triangulations**: an oriented ideal triangulation is one-cusped exactly when it has
one cusp and the surface there is a torus. -/
theorem isOneCusped_iff : T.IsOneCusped ↔
    T.IsOrientedIdeal ∧
      ∃ h : T.Cusp, (∀ k, k = h) ∧ Nonempty (T.cuspTorus h ≃ₜ Circle × Circle) := by
  constructor
  · intro hT
    obtain ⟨⟨t, a⟩, hx⟩ := exists_eqvGen_of_isOneCusped hT
    refine ⟨hT.1, T.cuspAt t a, fun k => ?_, (isTorusCusped_iff.1
      (FurtherTheory.KnotResurgence.isTorusCusped_of_isOneCusped hT)).2 _⟩
    obtain ⟨y, rfl⟩ := Quot.exists_rep k
    exact (Quot.eqvGen_sound (hx y)).symm
  · rintro ⟨hT, h, hh, e⟩
    have hC : T.IsTorusCusped := isTorusCusped_iff.2 ⟨hT, fun k => (hh k).symm ▸ e⟩
    obtain ⟨x, rfl⟩ := Quot.exists_rep h
    exact isOneCusped_of_eqvGen hT (fun y => Quot.eqvGen_exact (hh (Quot.mk _ y)).symm)
      hC.card_edge_eq_card_tet

end RefinedNotions.CuspTori

end
