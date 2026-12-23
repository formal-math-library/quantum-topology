import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.MirrorBlocks
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.CarriedLinks
import Canon.Other.Proofs.Lemmas.LinkHomology.CurlPoints

/-!
# Twins and links of mirror images

The mirror images of twins are twins, a state standing for the complementary one, and links
between their states that are carried are carried when read between the diagrams.

## Main definitions

* `LinkHomology.Twin.mirror`, `LinkHomology.mirrorLinks`.

## Main results

* `LinkHomology.Twin.CarriedLink.mirrorLinks`.
-/

noncomputable section

namespace Canon.LinkHomology

open BarNatan UnorientedVirtualTangleDiagram CategoryTheory
open VirtualTangleDiagram (ofLinkDiagram)
open ReidemeisterOneData (markedCircle_mirrorPoint_iff)

/-- The points of the mirror image are those of the diagram. -/
def mirrorPointEquiv (D : LinkDiagram) :
    MarkedPoint D.mirror.toUnorientedDiagram ≃ MarkedPoint D.toUnorientedDiagram :=
  Equiv.sumCongr (D.rotateSlots (mirrorShift D)) (Equiv.refl _)

variable {D D' E E' : LinkDiagram}

/-- Links between mirror images, read between the diagrams. -/
def mirrorLinks
    (l : Option
      (MarkedPoint D.mirror.toUnorientedDiagram → MarkedPoint D'.mirror.toUnorientedDiagram →
        Prop)) :
    Option (MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram → Prop) :=
  l.map fun R p q => ∃ p' q', R p' q' ∧ mirrorPoint D p' = p ∧ mirrorPoint D' q' = q

variable (k : Type*) [CommRing k] {hD : (ofLinkDiagram D).IsPlanar}
  {hD' : (ofLinkDiagram D').IsPlanar}

/-- An entry between mirror images turned upside down is that of the links read between the
diagrams and turned round, with its sign. -/
theorem mirrorEntry_eq_smul (B : Finset (Fin D'.numCrossings)) (J : Finset (Fin D.numCrossings))
    (l : Option
      (MarkedPoint D.mirror.toUnorientedDiagram → MarkedPoint D'.mirror.toUnorientedDiagram →
        Prop)) :
    mirrorEntry k hD' hD B J l =
      ((-1) ^ ((∑ c ∈ Bᶜ, (c : ℕ)) + ∑ c ∈ Jᶜ, (c : ℕ)) : k) •
        linkEntry k hD' hD B J ((mirrorLinks l).map flip) := by
  cases l <;> rfl

namespace Twin

/-- The mirror images of twins, as twins. -/
def mirror (τ : Twin D E) : Twin D.mirror E.mirror where
  crossing := τ.crossing
  arc := τ.arc
  odd := τ.odd
  point := (mirrorPointEquiv D).trans (τ.point.trans (mirrorPointEquiv E).symm)
  isPositive_crossing := fun (c : Fin D.numCrossings) => by
    show (!E.isPositive (τ.crossing c)) = if c ∈ τ.arc then !!D.isPositive c else !D.isPositive c
    rw [τ.isPositive_crossing]
    split_ifs <;> rfl
  markedCircle_point := fun (X : Finset (Fin D.numCrossings)) p q => by
    have hX : (τ.state (Xᶜ : Finset (Fin D.numCrossings)))ᶜ =
        (symmDiff X τ.arc).map τ.crossing.toEmbedding := by
      ext y
      obtain ⟨x, rfl⟩ := τ.crossing.surjective y
      simp [state_apply, Finset.mem_symmDiff]
      tauto
    have hpt : ∀ u, mirrorPoint E ((mirrorPointEquiv E).symm (τ.point (mirrorPointEquiv D u))) =
        τ.point (mirrorPoint D u) := fun u =>
      (mirrorPointEquiv E).apply_symm_apply _
    refine Iff.trans ?_ ((τ.markedCircle_point (Xᶜ : Finset (Fin D.numCrossings)) (mirrorPoint D p)
      (mirrorPoint D q)).trans ((markedCircle_mirrorPoint_iff D _ p q).trans ?_))
    · rw [← hpt, ← hpt]
      refine Iff.trans ?_ (markedCircle_mirrorPoint_iff E (τ.state (Xᶜ : Finset _)) _ _).symm
      rw [hX]
      rfl
    · rw [compl_compl]

variable {τ : Twin D E} {τ' : Twin D' E'}

theorem mirrorPoint_mirror_point (u : MarkedPoint D.mirror.toUnorientedDiagram) :
    mirrorPoint E (τ.mirror.point u) = τ.point (mirrorPoint D u) :=
  (mirrorPointEquiv E).apply_symm_apply _

/-- A state of a mirror twin stands for the complement of the state of the twin. -/
theorem mirror_state_compl (B : Finset (Fin D.numCrossings)) :
    τ.mirror.state (Bᶜ : Finset (Fin D.numCrossings)) =
      ((τ.state B)ᶜ : Finset (Fin E.numCrossings)) := by
  show (symmDiff (Bᶜ : Finset (Fin D.numCrossings)) τ.arc).map τ.crossing.toEmbedding = _
  ext y
  obtain ⟨x, rfl⟩ := τ.crossing.surjective y
  simp [state_apply, Finset.mem_symmDiff]
  tauto

/-- Carried links between mirror images are carried between the diagrams. -/
theorem CarriedLink.mirrorLinks {B : Finset (Fin D.numCrossings)}
    {C : Finset (Fin D'.numCrossings)} {X : Finset (Fin D.mirror.numCrossings)}
    {Y : Finset (Fin D'.mirror.numCrossings)} {l l'}
    (h : CarriedLink τ.mirror τ'.mirror X Y l l') (hX : (Bᶜ : Finset (Fin D.numCrossings)) = X)
    (hY : (Cᶜ : Finset (Fin D'.numCrossings)) = Y) :
    CarriedLink τ τ' B C (LinkHomology.mirrorLinks l) (LinkHomology.mirrorLinks l') := by
  subst hX hY
  rcases l with _ | R <;> rcases l' with _ | R'
  · trivial
  · exact h
  · exact h
  have hE : ∀ u v, markedCircle (mirrorPoint E u) (τ.state B) =
      markedCircle (mirrorPoint E v) (τ.state B) ↔
      markedCircle u (τ.mirror.state (Bᶜ : Finset (Fin D.numCrossings))) =
        markedCircle v (τ.mirror.state (Bᶜ : Finset (Fin D.numCrossings))) := fun u v => by
    rw [markedCircle_mirrorPoint_iff, mirror_state_compl]
  have hE' : ∀ u v, markedCircle (mirrorPoint E' u) (τ'.state C) =
      markedCircle (mirrorPoint E' v) (τ'.state C) ↔
      markedCircle u (τ'.mirror.state (Cᶜ : Finset (Fin D'.numCrossings))) =
        markedCircle v (τ'.mirror.state (Cᶜ : Finset (Fin D'.numCrossings))) := fun u v => by
    rw [markedCircle_mirrorPoint_iff, mirror_state_compl]
  refine ⟨fun p q ⟨p₀, q₀, hR, hp, hq⟩ => ?_, fun p' q' ⟨p₀, q₀, hR, hp, hq⟩ => ?_⟩
  · subst hp hq
    obtain ⟨p', q', h', hp, hq⟩ := h.1 p₀ q₀ hR
    refine ⟨_, _, ⟨p', q', h', rfl, rfl⟩, ?_, ?_⟩
    · rw [← mirrorPoint_mirror_point]
      exact (hE _ _).2 hp
    · rw [← mirrorPoint_mirror_point]
      exact (hE' _ _).2 hq
  · subst hp hq
    obtain ⟨p, q, h', hp, hq⟩ := h.2 p₀ q₀ hR
    refine ⟨_, _, ⟨p, q, h', rfl, rfl⟩, ?_, ?_⟩
    · rw [← mirrorPoint_mirror_point]
      exact (hE _ _).2 hp
    · rw [← mirrorPoint_mirror_point]
      exact (hE' _ _).2 hq

end Twin

end Canon.LinkHomology
