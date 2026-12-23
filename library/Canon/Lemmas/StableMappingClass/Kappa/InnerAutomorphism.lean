/-
Inner automorphisms act trivially on group cohomology.
-/
import Canon.Lemmas.StableMappingClass.Kappa.Comparison
import Canon.Lemmas.StableMappingClass.Kappa.FibreNaturality
import Canon.Lemmas.StableMappingClass.Kappa.Kunneth

/-!
# Inner automorphisms act trivially on cohomology

Conjugating the entries of a basis element of the bar resolution by `g` and translating back by
`g⁻¹` is a chain map over the identity, so a cocycle and its conjugate have one class.

## Main results

* `StableMappingClass.map_conj`.
-/

universe u

open Finsupp groupCohomology CategoryTheory

noncomputable section

namespace StableMappingClass

variable {k G : Type u} [CommRing k] [Group G]

namespace ListBar

/-- Conjugation followed by the translation back, as a chain map. -/
def conjChain (g : G) (w : List G) : Chain k G :=
  single (g⁻¹, w.map (MulAut.conj g)) 1

/-- It commutes with the boundary. -/
theorem boundary_conjChain (g : G) (w : List G) :
    boundary (conjChain (k := k) g w) = extendEquivariant (conjChain g) (faces w) := by
  rw [conjChain, boundary_single, one_smul]
  refine (congrArg (translate g⁻¹) (faces_map (MulAut.conj g).toMonoidHom w)).trans ?_
  induction faces (k := k) w using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, hc, hd]
  | single b r =>
    obtain ⟨γ, v⟩ := b
    simp [mapChain, conjChain, mul_assoc]

end ListBar

/-- **An inner automorphism acts trivially** on the cohomology with trivial coefficients. -/
theorem map_conj (g : G) {n : ℕ} (a : groupCohomology (Rep.trivial k G k) n) :
    groupCohomology.map (MulAut.conj g).toMonoidHom (𝟙 (Rep.trivial k G k)) n a = a := by
  induction a using groupCohomology_induction_on with
  | h z =>
    obtain ⟨w, hw, hwx⟩ := map_π (MulAut.conj g).toMonoidHom z
    refine hw.trans (ListBar.π_eq_of_chainMap
      (D := fun v => ListBar.conjChain g v - single (1, v) 1) (fun v => ?_) (fun v => ?_)
      (TrivialCup.d_iCocycles z) fun x => ?_)
    · have e (c : ListBar.Chain k G) : ListBar.extendEquivariant
          (fun v => ListBar.conjChain g v - single (1, v) 1) c =
          ListBar.extendEquivariant (ListBar.conjChain g) c - c := by
        induction c using Finsupp.induction_linear with
        | zero => simp
        | add c d hc hd => simp only [map_add, hc, hd]; abel
        | single b r => obtain ⟨γ, v⟩ := b; simp [smul_sub]
      rw [e, map_sub, ListBar.boundary_conjChain]
      simp
    · simp [ListBar.conjChain]
    · simp [ListBar.conjChain, hwx]

end StableMappingClass
