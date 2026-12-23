import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Gauge.Closure
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Related
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.WordReverse

/-!
# Regauging is independent of the chosen word and move

Suppose that parallel moves name one 2-cell and that every move of words on pairs doubles to one
respecting gauges. Then a regauging depends on its word only up to moves and not on the move, and
relatedness of normal forms is symmetric.

## Main results

* `gaugeIso_eq`: independence of the word and the move.
* `PairNormal.Related.symm`: relatedness is symmetric.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalComputad SymmetricMonoidalBicategory

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {O : Type o} (obj : O → M) {a b : O} (c : unit ⟶ tensorObj (obj a) (obj b))

/-- Parallel moves of words name one 2-cell, and moves of words on pairs double to moves that
respect gauges. -/
structure GaugeCoherent : Prop where
  /-- Parallel moves name one 2-cell. -/
  thin {L L' : List O} {p q : SwapWord L L'} (m m' : SwapMove p q) : m.eval obj = m'.eval obj
  /-- A move of words on pairs doubles to a move respecting gauges. -/
  exists_respectsGauge {P P' : List Unit} {g g' : SwapWord P P'} (k : SwapMove g g') :
    ∃ n : SwapMove (g.double a b) (g'.double a b), RespectsGauge c (n.eval obj)

variable {obj c} {L : List O}

/-- Regaugings by words that differ by a move are equal, whatever their moves. -/
theorem gaugeIso_eq (H : GaugeCoherent obj c) {P P' : List Unit} {g g' : SwapWord P P'}
    {w : SwapWord (pairList a b P) L} {w' : SwapWord (pairList a b P') L}
    (m : SwapMove (.comp (g.double a b) w') w) (m' : SwapMove (.comp (g'.double a b) w') w)
    (k : SwapMove g g') : gaugeIso obj c g m = gaugeIso obj c g' m' := by
  obtain ⟨n, hn⟩ := H.exists_respectsGauge k
  have hm : (m.eval obj).inv = (m'.eval obj).inv ≫ (n.eval obj).inv ▷ w'.eval obj := by
    rw [H.thin m ((SwapMove.whiskerRight n w').trans m')]
    simp [SwapMove.eval]
  simp only [RespectsGauge] at hn
  ext
  simp only [gaugeIso, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, whiskerRightIso_hom]
  rw [hm, Bicategory.whiskerLeft_comp, Category.assoc, associator_inv_naturality_middle_assoc,
    ← comp_whiskerRight, ← hn, whiskerLeft_inv_hom_assoc]

namespace PairNormal

variable {e : tensorObj (obj a) (obj b) ⟶ unit}

/-- Relatedness is symmetric. -/
theorem Related.symm (H : GaugeCoherent obj c) {N N' : PairNormal a b L}
    {θ : N.eval obj e c ≅ N'.eval obj e c} (h : Related obj e c N N' θ) :
    Related obj e c N' N θ.symm := by
  obtain @⟨n, P, P', w, w', σ, hσ, g, m⟩ := h
  obtain ⟨k, -⟩ := H.exists_respectsGauge (SwapMove.reverseComp g)
  let m' : SwapMove (.comp (g.reverse.double a b) w) w' :=
    .trans (.whiskerLeft _ m.symm) (.trans (.symm (.assoc _ _ _))
      (.trans (.whiskerRight k _) (.leftUnit _)))
  have hg : (gaugeIso obj c g m).symm = gaugeIso obj c g.reverse m' := by
    have h₁ := (gaugeIso_comp obj c m' m).trans
      ((gaugeIso_eq (g' := .id P') H _ (.leftUnit w') (SwapMove.reverseComp g)).trans
          (gaugeIso_id obj c w'))
    ext
    rw [Iso.symm_hom, ← cancel_mono (gaugeIso obj c g m).hom, Iso.inv_hom_id]
    exact (congrArg Iso.hom h₁).symm
  have h₀ : (whiskerRightIso σ _ ≪≫ whiskerLeftIso _ (gaugeIso obj c g m)).symm =
      whiskerRightIso σ.symm _ ≪≫ whiskerLeftIso _ (gaugeIso obj c g.reverse m') := by
    rw [← hg]
    ext
    dsimp [whiskerLeftIso, whiskerRightIso]
    rw [whisker_exchange]
  rw [h₀]
  exact .mk hσ.symm _ _

end PairNormal

end Canon.SymmetricMonoidalBicategoryData
