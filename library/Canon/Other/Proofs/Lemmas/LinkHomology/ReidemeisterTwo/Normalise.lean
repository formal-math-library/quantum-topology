import Canon.Other.Proofs.Lemmas.Knot.DiagramIso
import Canon.Other.Proofs.Lemmas.LinkHomology.ReidemeisterTwo.Bigon
import Canon.Other.Proofs.LinkHomology.Khovanov.ReidemeisterII

/-!
# Normal form of a second Reidemeister move

Renumbering the crossings puts a second Reidemeister move into the normal form in which the two
new crossings come last and the side from the first of them starts on the lower strand there.
-/

namespace Canon.LinkDiagram

variable (D : LinkDiagram)

/-- A diagram with its crossings renumbered. -/
def renumber {m : ℕ} (σ : Fin D.numCrossings ≃ Fin m) : LinkDiagram where
  numCrossings := m
  numFreeCircles := D.numFreeCircles
  edge := (σ.prodCongr (Equiv.refl _)).symm.trans (D.edge.trans (σ.prodCongr (Equiv.refl _)))
  edge_edge x := by simp [D.edge_edge, Equiv.prodCongr, Prod.map]
  edge_ne x h := D.edge_ne ((σ.prodCongr (Equiv.refl _)).symm x)
    ((σ.prodCongr (Equiv.refl _)).injective (h.trans (Equiv.apply_symm_apply _ x).symm))
  isPositive c := D.isPositive (σ.symm c)
  edge_outgoing x := by simpa [Equiv.prodCongr, Prod.map] using D.edge_outgoing (σ.symm x.1, x.2)

variable {D} {m : ℕ} (σ : Fin D.numCrossings ≃ Fin m)

theorem renumber_edge (x : Fin D.numCrossings × Fin 4) :
    (D.renumber σ).edge (Prod.map σ id x) = Prod.map σ id (D.edge x) := by
  show σ.prodCongr (Equiv.refl _)
    (D.edge ((σ.prodCongr (Equiv.refl _)).symm (σ.prodCongr (Equiv.refl _) x))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem isIso_renumber : D.IsIso (D.renumber σ) :=
  ⟨rfl, σ, fun c => congrArg D.isPositive (σ.symm_apply_apply c), fun x => (renumber_edge σ x).symm⟩

theorem numComponents_renumber : (D.renumber σ).numComponents = D.numComponents :=
  (UnorientedDiagram.IsIso.numComponents_eq (D := D.toUnorientedDiagram)
    (D' := (D.renumber σ).toUnorientedDiagram)
    ⟨rfl, σ, fun _ => false, fun x => by
      simp only [Bool.false_eq_true, if_false, add_zero]
      exact (renumber_edge σ x).symm⟩).symm

theorem isErasure_renumber {S : Finset (Fin D.numCrossings)} {D₀ : UnorientedDiagram}
    {e : Fin D₀.numCrossings → Fin D.numCrossings} (h : D.IsErasure S D₀ e) :
    (D.renumber σ).IsErasure (S.map σ.toEmbedding) D₀ (σ ∘ e) := by
  refine ⟨σ.injective.comp h.injective, fun c => ?_, fun x => ?_,
    h.numComponents_eq.trans (numComponents_renumber σ).symm⟩
  · obtain ⟨c, rfl⟩ := σ.surjective c
    refine Iff.trans ⟨?_, ?_⟩
      ((h.mem_range c).trans (not_congr (Finset.mem_map' σ.toEmbedding).symm))
    · exact fun ⟨y, hy⟩ => ⟨y, σ.injective hy⟩
    · exact fun ⟨y, hy⟩ => ⟨y, congrArg σ hy⟩
  · have hpass : ∀ y, (σ.prodCongr (Equiv.refl (Fin 4))) (D.passThrough S y) =
        (D.renumber σ).passThrough (S.map σ.toEmbedding) (σ.prodCongr (Equiv.refl _) y) := by
      intro y
      have : σ y.1 ∈ S.map σ.toEmbedding ↔ y.1 ∈ S := Finset.mem_map' σ.toEmbedding
      show Prod.map σ id (if y.1 ∈ S then D.opposite y else y) =
        if σ y.1 ∈ S.map σ.toEmbedding then (σ y.1, y.2 + 2) else (σ y.1, y.2)
      by_cases hy : y.1 ∈ S
      · rw [if_pos hy, if_pos (this.2 hy)]; rfl
      · rw [if_neg hy, if_neg (this.not.2 hy)]; rfl
    have hmem := Finset.mem_image_of_mem (σ.prodCongr (Equiv.refl (Fin 4))) (h.2.2.1 x)
    have heq := closureUnder_map (σ.prodCongr (Equiv.refl (Fin 4))) (f := D.edge)
      (f' := (D.renumber σ).edge) (fun y => (renumber_edge σ y).symm) hpass (Prod.map e id x)
    exact (Finset.ext_iff.1 heq _).1 hmem

end Canon.LinkDiagram

namespace Canon.LinkHomology

open UnorientedDiagram

/-- Data with the side from the first new crossing starting on the lower strand. -/
theorem exists_reidemeisterTwoData_of_even {E D : LinkDiagram}
    {c d : Fin E.numCrossings} {s t : Fin 4} {e : Fin D.numCrossings → Fin E.numCrossings}
    (hb : E.IsBigon c d s t) (he : E.IsErasure {c, d} D.toUnorientedDiagram e)
    (hsign : ∀ x, D.isPositive x = E.isPositive (e x)) (hs : (s : ℕ) % 2 = 0) :
    ∃ D', E.IsIso D' ∧ Nonempty (ReidemeisterTwoData D D') := by
  classical
  have hcard : D.numCrossings + 2 = E.numCrossings := by
    simpa [Finset.card_pair hb.1] using he.numCrossings_add
  have hsurj : Function.Surjective (Fin.append e ![c, d]) := by
    intro x
    by_cases hx : x ∈ ({c, d} : Finset _)
    · rcases Finset.mem_insert.1 hx with rfl | hx
      · exact ⟨Fin.natAdd _ 0, by simp⟩
      · exact ⟨Fin.natAdd _ 1, by simp [Finset.mem_singleton.1 hx]⟩
    · obtain ⟨y, rfl⟩ := (he.mem_range x).2 hx
      exact ⟨y.castAdd 2, by simp⟩
  let σ : Fin E.numCrossings ≃ Fin (D.numCrossings + 2) := (Equiv.ofBijective _
    ((Fintype.bijective_iff_surjective_and_card _).2 ⟨hsurj, by simp [hcard]⟩)).symm
  have hold : ∀ y, σ (e y) = oldCrossing rfl y := fun y =>
    σ.symm.injective (by simp [σ, oldCrossing])
  have hnew : σ c = newCrossing rfl 0 ∧ σ d = newCrossing rfl 1 :=
    ⟨σ.symm.injective (by simp [σ, newCrossing]), σ.symm.injective (by simp [σ, newCrossing])⟩
  let D' := E.renumber σ
  have key : ∀ (a b : Fin D'.numCrossings) (f : Fin D.numCrossings → Fin D'.numCrossings),
      σ c = a → σ d = b → σ ∘ e = f →
      D'.IsBigon a b s t ∧ D'.IsErasure {a, b} D.toUnorientedDiagram f := by
    rintro _ _ _ rfl rfl rfl
    obtain ⟨hcd, h₁, h₂, hpar⟩ := hb
    refine ⟨⟨σ.injective.ne hcd, (LinkDiagram.renumber_edge σ (c, s)).trans (by rw [h₁]; rfl),
      (LinkDiagram.renumber_edge σ (c, s + 3)).trans (by rw [h₂]; rfl), hpar⟩, ?_⟩
    have := LinkDiagram.isErasure_renumber σ he
    have hm : ({c, d} : Finset _).map σ.toEmbedding = {σ c, σ d} := by
      rw [Finset.map_insert, Finset.map_singleton]
      rfl
    exact hm ▸ this
  obtain ⟨hb', he'⟩ := key (newCrossing rfl 0) (newCrossing rfl 1) (oldCrossing rfl) hnew.1 hnew.2
    (funext hold)
  have hcount := IsBigon.card_circle_avoiding hb' hs he'
  let φ := (Finite.equivFinOfCardEq hcount).symm
  choose p hp using fun k => markedCircle_surjective (D := D'.toUnorientedDiagram) _ (φ k).1
  refine ⟨D', LinkDiagram.isIso_renumber σ, ⟨{
    numCrossings_eq := rfl
    s := s
    t := t
    s_even := hs
    isBigon := hb'
    isErasure := he'
    isPositive_eq := fun y => by
      show D.isPositive y = E.isPositive (σ.symm (oldCrossing rfl y))
      rw [← hold, σ.symm_apply_apply]
      exact hsign y
    freeCircle := p
    freeCircle_injective := fun k k' h => by
      simp only [hp] at h
      exact φ.injective (Subtype.ext h)
    freeCircle_range := fun C => ⟨?_, fun hC => ⟨φ.symm ⟨C, hC⟩, by rw [hp, φ.apply_symm_apply]⟩⟩
  }⟩⟩
  rintro ⟨k, rfl⟩
  rw [hp]
  exact (φ k).2

/-- Every second Reidemeister move has a normal form. -/
theorem exists_reidemeisterTwoData {E D : LinkDiagram} (h : E.IsReidemeisterTwo D) :
    ∃ D', E.IsIso D' ∧ Nonempty (ReidemeisterTwoData D D') := by
  obtain ⟨c, d, s, t, e, hb, he, hsign⟩ := h
  by_cases hs : (s : ℕ) % 2 = 0
  · exact exists_reidemeisterTwoData_of_even hb he hsign hs
  obtain ⟨hcd, h₁, h₂, hpar⟩ := hb
  have hcancel : ∀ u : Fin 4, u + 1 + 3 = u ∧ u + 3 + 1 = u := by decide
  have hodd : ((t + 1 : Fin 4) : ℕ) % 2 = 0 ∧ ((s + 3 : Fin 4) : ℕ) % 2 = 0 := by
    clear h₁ h₂
    revert s t
    decide
  refine exists_reidemeisterTwoData_of_even (c := d) (d := c) (s := t + 1) (t := s + 3)
    ⟨hcd.symm, ?_, ?_, hodd.1.trans hodd.2.symm⟩ (by rwa [Finset.pair_comm]) hsign hodd.1
  · rw [← h₂, E.edge_edge]
  · rw [(hcancel t).1, (hcancel s).2, ← h₁, E.edge_edge]

namespace ReidemeisterTwoData

/-- The data of a second Reidemeister move give such a move. -/
theorem isReidemeisterTwo {D D' : LinkDiagram} (M : ReidemeisterTwoData D D') :
    D'.IsReidemeisterTwo D :=
  ⟨_, _, _, _, _, M.isBigon, M.isErasure, M.isPositive_eq⟩

end ReidemeisterTwoData

end Canon.LinkHomology
