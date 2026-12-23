import Canon.Other.Proofs.Lemmas.LinkHomology.DifferentialDegree
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovChains
import Canon.Other.Proofs.Lemmas.LinkHomology.MorseMoves
import Canon.Other.Proofs.Lemmas.LinkHomology.SupportedChains
import Canon.Other.Proofs.LinkHomology.Khovanov.Homology
import Mathlib.Algebra.DirectSum.Module

/-!
# The Khovanov homology of the empty diagram

The empty diagram has one generator, in bidegree `(0, 0)`: its homology is infinite cyclic, and a
relabelling of it acts as the identity.
-/

noncomputable section

open scoped DirectSum

namespace Canon.LinkHomology

open KhovanovGenerator

/-- The one generator of the empty diagram has bidegree `(0, 0)`. -/
lemma degrees_empty (g : KhovanovGenerator (LinkDiagram.circles 0).toUnorientedDiagram) :
    g.homologicalDegree = 0 ∧ g.quantumDegree = 0 := by
  revert g
  decide +kernel

lemma subsingleton_khovanovHomology_empty {p : ℤ × ℤ} (hp : p ≠ (0, 0)) :
    Subsingleton (khovanovHomology ℤ (LinkDiagram.circles 0) p.1 p.2) := by
  have : Subsingleton (khovanovCycles ℤ (LinkDiagram.circles 0) p.1 p.2) :=
    ⟨fun u v => Subtype.ext (funext fun g => by
      have h : ¬(g.homologicalDegree = p.1 ∧ g.quantumDegree = p.2) := fun h =>
        hp (Prod.ext (h.1.symm.trans (degrees_empty g).1) (h.2.symm.trans (degrees_empty g).2))
      rw [u.2.1 g h, v.2.1 g h])⟩
  exact Function.Surjective.subsingleton (Submodule.Quotient.mk_surjective _)

/-- The Khovanov homology of the empty diagram in bidegree `(0, 0)` is the integers. -/
lemma khovanovHomology_empty_zero :
    Nonempty (khovanovHomology ℤ (LinkDiagram.circles 0) 0 0 ≃+ ℤ) := by
  have hP : (LinkDiagram.circles 0).IsPlanar := by
    unfold UnorientedDiagram.IsPlanar
    decide +kernel
  have hcyc : khovanovCycles ℤ (LinkDiagram.circles 0) 0 0 =
      khovanovChains ℤ (LinkDiagram.circles 0) 0 0 := by
    refine le_antisymm inf_le_left (le_inf le_rfl fun v hv => LinearMap.mem_ker.2 ?_)
    exact funext fun g => map_khovanovChains_le ℤ hP 0 0 (Submodule.mem_map_of_mem hv) g fun h =>
      by simpa using h.1.symm.trans (degrees_empty g).1
  have hbd : (khovanovBoundaries ℤ (LinkDiagram.circles 0) 0 0).comap
      (khovanovCycles ℤ (LinkDiagram.circles 0) 0 0).subtype = ⊥ := by
    rw [khovanovBoundaries, khovanovChains, supportedChains_eq_bot ℤ _ _ fun g hg => by
        simpa using hg.1.symm.trans (degrees_empty g).1,
      Submodule.map_bot, Submodule.comap_bot, Submodule.ker_subtype]
  obtain ⟨u⟩ := Fintype.card_eq_one_iff_nonempty_unique.1
    (show Fintype.card {g : KhovanovGenerator (LinkDiagram.circles 0).toUnorientedDiagram //
      g.homologicalDegree = 0 ∧ g.quantumDegree = 0} = 1 by decide +kernel)
  exact ⟨((Submodule.quotEquivOfEqBot _ hbd).trans ((LinearEquiv.ofEq _ _ hcyc).trans
    ((supportedChainsEquiv ℤ _ _).trans (LinearEquiv.funUnique _ ℤ ℤ)))).toAddEquiv⟩

/-- The Khovanov homology of the empty diagram, over all bidegrees, is the integers. -/
lemma totalKhovanovHomology_empty :
    Nonempty ((⨁ p : ℤ × ℤ, khovanovHomology ℤ (LinkDiagram.circles 0) p.1 p.2) ≃+ ℤ) := by
  obtain ⟨e⟩ := khovanovHomology_empty_zero
  refine ⟨(AddEquiv.ofBijective (DirectSum.of (fun p : ℤ × ℤ =>
    khovanovHomology ℤ (LinkDiagram.circles 0) p.1 p.2) (0, 0))
      ⟨DirectSum.of_injective _, fun x => ⟨x (0, 0), DFinsupp.ext fun p => ?_⟩⟩).symm.trans e⟩
  by_cases hp : p = (0, 0)
  · subst hp; exact DirectSum.of_eq_same _ _
  · exact (subsingleton_khovanovHomology_empty hp).elim _ _

/-- The empty diagram has one generator. -/
lemma subsingleton_generator_empty :
    Subsingleton (KhovanovGenerator (LinkDiagram.circles 0).toUnorientedDiagram) :=
  Fintype.card_le_one_iff_subsingleton.1 (by decide +kernel)

/-- A relabelling of the empty diagram acts as the identity on its chains. -/
lemma relabelChains_empty {R : Type*} [CommRing R]
    (M : (LinkDiagram.circles 0).Relabelling (LinkDiagram.circles 0)) :
    relabelChains R M = LinearMap.id := by
  have := subsingleton_generator_empty
  refine LinearMap.ext fun v => funext fun g => ?_
  rw [relabelChains_eq, LinearEquiv.coe_coe]
  obtain ⟨k, rfl⟩ := (M.slotMatch.generatorEquiv (Equiv.refl _)).surjective g
  rw [signedReindex_apply]
  have hk : k.state = ∅ := Finset.eq_empty_of_forall_notMem fun c => Fin.elim0 c
  simp [inversionsOn, hk, Subsingleton.elim (M.slotMatch.generatorEquiv (Equiv.refl _) k) k]

/-- Some cocycle of the empty diagram in bidegree `(0, 0)` is no coboundary. -/
lemma exists_class_ne_zero_empty :
    ∃ v : khovanovCycles ℤ (LinkDiagram.circles 0) 0 0,
      (Submodule.Quotient.mk v : khovanovHomology ℤ (LinkDiagram.circles 0) 0 0) ≠ 0 := by
  obtain ⟨e⟩ := khovanovHomology_empty_zero
  obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective _ (e.symm 1)
  exact ⟨v, fun h => one_ne_zero (e.symm.injective ((hv.symm.trans h).trans e.symm.map_zero.symm))⟩

end Canon.LinkHomology

end
