import Canon.Lemmas.DerivedGeometry.IndCoherent.CoherentRetract
import Canon.Lemmas.LanglandsTheory.Kashiwara.Proofs.Closed
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.EquivalenceOnto

/-!
# Crystals supported on a cut-out set of points

Restriction is an equivalence from the crystals that vanish off a cut-out set of points to the
crystals on these points.

## Main results

* `SatakeTheory.OneLabel.isEquivalenceOnto_restrictPointsι`.
-/

universe u

open CategoryTheory DerivedGeometry LanglandsTheory
open DerivedGeometry.ClassicalPrestack (restrictPoints restrictPointsι)

namespace SatakeTheory.OneLabel

variable {k : Type u} [Field k] [CharZero k] {W : ClassicalPrestack k} {P : ObjectProperty W.obj}
  {O : Set W.obj}

/-- **Kashiwara's theorem for a cut-out set of points.** -/
theorem isEquivalenceOnto_restrictPointsι (h : Kashiwara.CutOut W {b | P b} O)
    (hP : ∀ {a b : W.obj}, (a ⟶ b) → P a → P b) :
    IsEquivalenceOnto
      (Prestack.sheafPullback (ClassicalPrestack.deRhamMap (restrictPointsι W P hP)))
      (fun M => M.as.as ∈ Kashiwara.zeroCrystals W O) ⊤ := by
  obtain ⟨L, hL, hff, himg⟩ := h.exists_isLeftAdjoint_dmodPullback (restrictPointsι W P hP)
    (fun z _ => z.property) (fun _ _ _ => ⟨fun _ _ e => P.hom_ext e, fun f => ⟨P.homMk f, rfl⟩⟩)
    fun b hb _ => ⟨⟨b, hb⟩, ⟨𝟙 b⟩⟩
  have := Prestack.quasicategory_qcoh (ClassicalPrestack.deRham W)
  have := Prestack.quasicategory_qcoh (ClassicalPrestack.deRham (restrictPoints W P hP))
  exact isEquivalenceOnto_of_isLeftAdjoint hL hff himg

end SatakeTheory.OneLabel
