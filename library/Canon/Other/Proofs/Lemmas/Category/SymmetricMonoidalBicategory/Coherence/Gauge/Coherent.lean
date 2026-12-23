import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Gauge.Braid
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Gauge.Slide
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Regauge
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Thin

/-!
# Coherence of the gauges

Moves of words of exchanges are thin, and a move of words on pairs doubles to one respecting
gauges: this holds for the elementary moves and is closed under the operations of moves.

## Main results

* `exists_respectsGauge_of_involution`: every move doubles to one respecting the gauges, if the
  cancellation of two exchanges does.
* `gaugeCoherent_of_involution`: the gauges are then coherent.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {O : Type o} {obj : O → M} {a b : O} {c : unit ⟶ tensorObj (obj a) (obj b)}

/-- Every move of words on pairs doubles to a move respecting gauges, if the cancellation of two
exchanges does. -/
theorem exists_respectsGauge_of_involution
    (hi : ∀ L : List Unit, ∃ n : SwapMove
        ((SwapWord.comp (.swap () () L) (.swap () () L)).double a b)
        ((SwapWord.id (() :: () :: L)).double a b),
      RespectsGauge c (p := .comp (.swap () () L) (.swap () () L)) (q := .id (() :: () :: L))
        (n.eval obj)) :
    ∀ {P P' : List Unit} {g g' : SwapWord P P'}, SwapMove g g' →
      ∃ n : SwapMove (g.double a b) (g'.double a b), RespectsGauge c (n.eval obj)
  | _, _, _, _, .involution () () L => hi L
  | _, _, _, _, .slide () () e => exists_respectsGauge_slide obj c e
  | _, _, _, _, .braid () () () L => exists_respectsGauge_braid obj c L
  | _, _, _, _, .assoc e e' e'' => ⟨.assoc _ _ _, RespectsGauge.assoc e e' e''⟩
  | _, _, _, _, .leftUnit e => ⟨.leftUnit _, RespectsGauge.leftUnit e⟩
  | _, _, _, _, .rightUnit e => ⟨.rightUnit _, RespectsGauge.rightUnit e⟩
  | _, _, _, _, .liftComp () e e' =>
      ⟨.trans (.liftComp a _ _) (.lift a (.liftComp b _ _)), RespectsGauge.liftComp e e'⟩
  | _, _, _, _, .liftId () L =>
      ⟨.trans (.lift a (.liftId b _)) (.liftId a _), RespectsGauge.liftId (L := L)⟩
  | _, _, _, _, .refl e => ⟨.refl _, RespectsGauge.refl e⟩
  | _, _, _, _, .symm m =>
      let ⟨n, hn⟩ := exists_respectsGauge_of_involution hi m
      ⟨.symm n, hn.symm⟩
  | _, _, _, _, .trans m m' =>
      let ⟨n, hn⟩ := exists_respectsGauge_of_involution hi m
      let ⟨n', hn'⟩ := exists_respectsGauge_of_involution hi m'
      ⟨.trans n n', hn.trans hn'⟩
  | _, _, _, _, .whiskerLeft e m =>
      let ⟨n, hn⟩ := exists_respectsGauge_of_involution hi m
      ⟨.whiskerLeft _ n, hn.whiskerLeft e⟩
  | _, _, _, _, .whiskerRight m e =>
      let ⟨n, hn⟩ := exists_respectsGauge_of_involution hi m
      ⟨.whiskerRight n _, hn.whiskerRight e⟩
  | _, _, _, _, .lift () m =>
      let ⟨n, hn⟩ := exists_respectsGauge_of_involution hi m
      ⟨.lift a (.lift b n), hn.lift⟩

/-- The gauges are coherent, if the cancellation of two exchanges respects them. -/
theorem gaugeCoherent_of_involution
    (hi : ∀ L : List Unit, ∃ n : SwapMove
        ((SwapWord.comp (.swap () () L) (.swap () () L)).double a b)
        ((SwapWord.id (() :: () :: L)).double a b),
      RespectsGauge c (p := .comp (.swap () () L) (.swap () () L)) (q := .id (() :: () :: L))
        (n.eval obj)) :
    GaugeCoherent obj c :=
  ⟨fun m m' => SwapMove.eval_eq obj m m', fun k => exists_respectsGauge_of_involution hi k⟩

end Canon.SymmetricMonoidalBicategoryData
