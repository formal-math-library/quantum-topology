import Canon.Other.Proofs.Lemmas.Manifold.BasePointPath
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Change
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.MarkingGroup

/-!
# Words of markings related by a change of generators

If the surface generators of a second marking are, along a path, the images of those of the first
under an automorphism of the free group that fixes the relator, the two markings have words
related by that automorphism and by free automorphisms of the handlebody groups, so the same
intersection number.

## Main results

* `Canon.CassonHeegaard.intersectionNumber_eq_of_generators`
-/

noncomputable section

open Set Topology
open scoped Manifold
open FundamentalGroup (fundamentalGroupMulEquivOfPath)

namespace Canon.CassonHeegaard

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : ManifoldOrientation (𝓡 3) M} {g : ℕ} {U V : Set M}

/-- Markings whose surface generators differ by an automorphism fixing the relator have the same
intersection number. -/
theorem intersectionNumber_eq_of_generators (m m' : HeegaardMarking o g U V)
    (s : FreeGroup (Fin g × Fin 2) ≃* FreeGroup (Fin g × Fin 2))
    (hs : s (SurfaceWord.orientableWord g) = SurfaceWord.orientableWord g)
    (p : Path m.base m'.base)
    (h : ∀ j : Fin g × Fin 2, ![m'.a j.1, m'.b j.1] j.2 = fundamentalGroupMulEquivOfPath p
      (FreeGroup.lift (fun i : Fin g × Fin 2 => ![m.a i.1, m.b i.1] i.2) (s (FreeGroup.of j)))) :
    intersectionNumber m'.leftWord m'.rightWord = intersectionNumber m.leftWord m.rightWord := by
  let iU : C(↥(U ∩ V), U) := ⟨Set.inclusion inter_subset_left, continuous_inclusion _⟩
  let iV : C(↥(U ∩ V), V) := ⟨Set.inclusion inter_subset_right, continuous_inclusion _⟩
  let α := (m.freeLeft.trans (fundamentalGroupMulEquivOfPath (p.map iU.continuous))).trans
    m'.freeLeft.symm
  let β := (m.freeRight.trans (fundamentalGroupMulEquivOfPath (p.map iV.continuous))).trans
    m'.freeRight.symm
  have hl : ∀ j, m'.leftWord j = α (FreeGroup.lift m.leftWord (s (FreeGroup.of j))) := by
    intro j
    rw [m.lift_leftWord, HeegaardMarking.leftWord, h]
    simp only [α, MulEquiv.trans_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.apply_symm_apply]
    exact congrArg m'.freeLeft.symm (map_equivOfPath iU p _)
  have hr : ∀ j, m'.rightWord j = β (FreeGroup.lift m.rightWord (s (FreeGroup.of j))) := by
    intro j
    rw [m.lift_rightWord, HeegaardMarking.rightWord, h]
    simp only [β, MulEquiv.trans_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.apply_symm_apply]
    exact congrArg m'.freeRight.symm (map_equivOfPath iV p _)
  have hrel : FreeGroup.lift (fun j => FreeGroup.lift m.leftWord (s (FreeGroup.of j)))
      (SurfaceWord.orientableWord g) = 1 := by
    rw [show FreeGroup.lift (fun j => FreeGroup.lift m.leftWord (s (FreeGroup.of j))) =
      (FreeGroup.lift m.leftWord).comp s.toMonoidHom from FreeGroup.ext_hom _ _ fun j => by simp]
    simp [hs, m.lift_leftWord_orientableWord]
  rw [show m'.leftWord = fun j => α (FreeGroup.lift m.leftWord (s (FreeGroup.of j))) from funext hl,
    show m'.rightWord = fun j => β (FreeGroup.lift m.rightWord (s (FreeGroup.of j))) from funext hr,
    intersectionNumber_changeGenerators hrel α β]
  exact intersectionNumber_changeMarking m.lift_leftWord_orientableWord s (c := 1) (by simp [hs])

end Canon.CassonHeegaard

end
