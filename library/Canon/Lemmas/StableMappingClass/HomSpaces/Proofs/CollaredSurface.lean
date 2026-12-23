/-
Connected surfaces of every genus bounded by a given closed oriented one-manifold.
-/
import Canon.Lemmas.Bordism.CircleMorphisms
import Canon.Lemmas.Surface.BordismModel

/-!
# Connected surfaces with given boundary

A nonempty closed oriented one-manifold is diffeomorphic to a disjoint union of circles, so the
handled spiders give connected bordisms of every genus from the empty manifold to it.

## Main results

* `StableMappingClass.HomSpaces.exists_connected_bordism_genus`
-/

open BordismB ClosedOrientedManifold CategoryTheory MonoidalCategory

noncomputable section

namespace StableMappingClass.HomSpaces

/-- A nonempty closed oriented one-manifold bounds connected surfaces of every genus. -/
theorem exists_connected_bordism_genus (N : ClosedOrientedManifold 1) [hN : Nonempty N.carrier]
    (g : ℕ) : ∃ W : BordismB (ClosedOrientedManifold.empty 1) N,
      ConnectedSpace W.carrier ∧ ∃ n, Surface.IsOfType W.carrier g n 0 := by
  obtain ⟨k, φ, hφ⟩ := exists_isGeometric_labeling N
  obtain _ | k := k
  · obtain ⟨d, -, -⟩ := hφ
    obtain ⟨x⟩ := hN
    exact (IsEmpty.false (α := (ClosedOrientedManifold.empty 1).carrier) (d.symm x)).elim
  obtain ⟨W, hW⟩ := Hom.exists_rep (hspider g k ≫ φ.hom)
  have hc : Hom.compCount (hspider g k ≫ φ.hom) = 1 :=
    (hφ.compCount_comp_hom (hspider g k)).trans (compCount_hspider g k)
  have hg : Hom.genusSum (hspider g k ≫ φ.hom) = g :=
    (hφ.genusSum_comp_hom (hspider g k)).trans (genusSum_hspider g k)
  rw [← hW, Hom.compCount_mk] at hc
  rw [← hW, Hom.genusSum_mk] at hg
  have hconn : ConnectedSpace W.carrier := connectedSpace_of_card_connectedComponents_eq_one W hc
  obtain ⟨x⟩ : Nonempty W.carrier := inferInstance
  have h := isOfType_carrier_of_connectedSpace W (ConnectedComponents.mk x)
  have e : genus W (ConnectedComponents.mk x) = g := by
    rw [← hg]
    exact (Fintype.sum_eq_single _ fun c hne => (hne (Subsingleton.elim _ _)).elim).symm
  exact ⟨W, hconn, _, e ▸ h⟩

end StableMappingClass.HomSpaces
