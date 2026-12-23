import Canon.Other.Proofs.Knot.Tangle.DrawnTangle
import Canon.Other.Proofs.LinkHomology.BarNatan.KobAction

/-!
# Cappings of a tangle diagram and its mirror

In the outside that mirrors a tangle diagram in its rim, the crossing that mirrors a crossing is
smoothed to `1` when that crossing is smoothed to `0`. Every circle of the closed diagram in such
states is a circle of the tangle or an arc of it, doubled, and capping these off is a map from
nothing. Cappings are such maps along which morphisms of smoothings bend bijectively and which
carry a saddle in the tangle to the saddle at the mirror crossing.

## Main definitions

* `Canon.DrawnTangle.mirrorStates`: the states of the tangle and of the crossings that mirror it;
* `Canon.DrawnTangle.MirrorCapping`: cappings.
-/

noncomputable section

namespace Canon.DrawnTangle

open BarNatan CategoryTheory UnorientedVirtualTangleDiagram

variable {b N : ℕ} (W : DrawnTangle b) (positive : Fin N → Bool)
  (e : Fin W.code.numCrossings ≃ Fin N)

/-- The state of a crossing outside: smoothed to `1` if the crossing it mirrors is smoothed to
`0`. -/
def twinState (B : Finset (Fin W.code.numCrossings)) (x : Fin N) :
    Finset (Fin (crossingTangle (positive x)).numCrossings) :=
  if e.symm x ∈ B then ∅ else Finset.univ

/-- The states of the tangle and of the crossings outside. -/
def mirrorStates (B : Finset (Fin W.code.numCrossings)) :
    ∀ i, Finset (Fin (W.pieces positive i).numCrossings) :=
  Fin.cases B (W.twinState positive e B)

/-- The objects of the mirrored states. -/
abbrev mirrorObjects (B : Finset (Fin W.code.numCrossings)) :
    ∀ i, UndottedCob ℤ ((Fin.cons b fun _ => 4 : Fin (N + 1) → ℕ) i) :=
  fun i => ⟨stateSmoothing (W.isPlanar_pieces positive i) (W.mirrorStates positive e B i)⟩

/-- The objects of a smoothing beside the crossings outside in the mirrored states. -/
abbrev besideObjects (X : UndottedCob ℤ b) (B : Finset (Fin W.code.numCrossings)) :
    ∀ i, UndottedCob ℤ ((Fin.cons b fun _ => 4 : Fin (N + 1) → ℕ) i) :=
  Fin.cases X fun x =>
    ⟨stateSmoothing (isPlanar_crossingTangle (positive x)) (W.twinState positive e B x)⟩

/-- A morphism from a state of the tangle beside the identities of the crossings outside. -/
def besideMap {X : UndottedCob ℤ b} {B : Finset (Fin W.code.numCrossings)}
    (u : (⟨stateSmoothing W.isPlanar B⟩ : UndottedCob ℤ b) ⟶ X) :
    W.mirrorObjects positive e B ⟶ W.besideObjects positive e X B :=
  Fin.cases u fun x => 𝟙 (⟨stateSmoothing (isPlanar_crossingTangle (positive x))
    (W.twinState positive e B x)⟩ : UndottedCob ℤ 4)

/-- Cappings of the mirrored states along an arc diagram: bending along them is bijective, and a
saddle at a crossing becomes the saddle at its mirror image. -/
structure MirrorCapping (A : ArcCode (Fin.cons b fun _ => 4 : Fin (N + 1) → ℕ) 0) where
  /-- The cappings. -/
  cap : ∀ B, (⟨Smoothing.empty⟩ : UndottedCob ℤ 0) ⟶
    (A.cobFunctor ℤ).obj (W.mirrorObjects positive e B)
  bijective_bend : ∀ B (X : UndottedCob ℤ b), Function.Bijective
    fun u : (⟨stateSmoothing W.isPlanar B⟩ : UndottedCob ℤ b) ⟶ X =>
      cap B ≫ (A.cobFunctor ℤ).map (W.besideMap positive e u)
  dinatural : ∀ B c (hc : c ∉ B)
    (g : W.mirrorObjects positive e (insert c B) ⟶
      W.besideObjects positive e ⟨stateSmoothing W.isPlanar (insert c B)⟩ B),
    g 0 = 𝟙 (⟨stateSmoothing W.isPlanar (insert c B)⟩ : UndottedCob ℤ b) →
    g (e c).succ = edgeEntry ℤ (isPlanar_crossingTangle (positive (e c)))
      (W.twinState positive e (insert c B) (e c)) (W.twinState positive e B (e c)) →
    (∀ x, x ≠ e c → ∀ h : W.twinState positive e (insert c B) x = W.twinState positive e B x,
      g x.succ = eqToHom (congrArg (fun S => (⟨stateSmoothing
        (isPlanar_crossingTangle (positive x)) S⟩ : UndottedCob ℤ 4)) h)) →
    cap B ≫ (A.cobFunctor ℤ).map (W.besideMap positive e
        (UndottedCob.ofCobordism (stateSaddle W.isPlanar (Finset.covBy_insert hc))
          (isUndotted_stateSaddle W.isPlanar (Finset.covBy_insert hc)))) =
      cap (insert c B) ≫ (A.cobFunctor ℤ).map g

end Canon.DrawnTangle

end
