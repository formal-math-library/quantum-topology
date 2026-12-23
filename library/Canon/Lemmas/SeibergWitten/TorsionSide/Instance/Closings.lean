/-
Closed braids with meridional closings in the geometric system.
-/
import Canon.Lemmas.Kirby.BraidExterior.BraidPiece
import Canon.Lemmas.SeibergWitten.TorsionSide.ClosingSigns
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.EndMatching
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.LinkDrilling
import Canon.Lemmas.SeibergWitten.TorsionSide.UnknotGeometry

/-!
# Exteriors of closed braids with their closings

The exteriors of closures with tubes are decorated and closed.  Closures of
Markov equivalent braids are matched along their ends with the classes one on every meridian, so
the signed centred values are Markov invariant as soon as they are natural along such matchings.

## Main definitions

* `SeibergWitten.TorsionSide.BraidClosure`: the closures of a braid, with tubes.
* `SeibergWitten.TorsionSide.BraidClosure.meridianClass`: the class one on every meridian.
* `SeibergWitten.TorsionSide.BraidClosure.IsSphereMatching`: the matchings of exteriors.
* `SeibergWitten.TorsionSide.BraidClosure.Decoration`: decorated exteriors with closings.
* `SeibergWitten.TorsionSide.BraidClosure.Decoration.toBraidClosings`: the closings of braids.

## Main results

* `SeibergWitten.TorsionSide.BraidClosure.Decoration.markov_of_natural`: Markov invariance.
-/

open scoped Manifold ContDiff
open Knot GroupRing Braid Braid.BraidGroup

noncomputable section

namespace SeibergWitten.TorsionSide

attribute [local instance] TorusSystem.addCommGroupH

/-- The closures of a braid with tubes, the braid on no strand read as that on one. -/
abbrev BraidClosure (x : Σ n, BraidGroup n) : Type :=
  ClosureTube (padStrand x).2

namespace BraidClosure

/-- A closure has a component. -/
theorem numComponents_pos {x : Σ n, BraidGroup n} (C : BraidClosure x) : 0 < C.numComponents := by
  obtain ⟨w, L, -, hL, -⟩ := C.isClosure
  rw [← hL.card_eq]
  have : Nonempty (Quotient (Equiv.Perm.SameCycle.setoid (strandPerm w))) :=
    ⟨Quotient.mk _ ⟨0, padStrand_pos x⟩⟩
  exact Nat.card_pos

/-- The exterior of a closure, as a piece with torus ends. -/
abbrev exterior (d : Σ x, BraidClosure x) : TorusManifold :=
  linkPiece d.2.tube (Manifold.sphereOrientation 3)

/-- The class which is one on every meridian of a closure. -/
def meridianClass (d : Σ x, BraidClosure x) : (exterior d).H →+ ℤ :=
  (d.2.tube.existsUnique_hom_pieceMeridian fun _ => 1).choose

theorem meridianClass_pieceMeridian (d : Σ x, BraidClosure x) (i : Fin d.2.numComponents) :
    meridianClass d (d.2.tube.pieceMeridian i) = 1 :=
  (d.2.tube.existsUnique_hom_pieceMeridian fun _ => 1).choose_spec.1 i

/-- It is admissible. -/
theorem isAdmissible_meridianClass (d : Σ x, BraidClosure x) :
    (exterior d).IsAdmissible (meridianClass d) :=
  have : NeZero d.2.numComponents := ⟨(numComponents_pos d.2).ne'⟩
  d.2.tube.isAdmissible_of_pieceMeridian _ fun i h =>
    one_ne_zero ((meridianClass_pieceMeridian d i).symm.trans h)

/-- A matching of exteriors by shears of the tori which carries the class one on every meridian
and is the restriction of an oriented diffeomorphism of the sphere carrying components to
components. -/
structure IsSphereMatching {d d' : Σ x, BraidClosure x}
    (F : EndMatching (exterior d) (exterior d')) : Prop where
  /-- The tori are sheared. -/
  exists_torusMap_eq : ∀ i, ∃ k : ℤ, F.torusMap i = slopeDiffeomorph 1 0 k 1 (by simp)
  /-- The classes correspond. -/
  comp_meridianClass : (meridianClass d').comp (TorusManifold.mapH F.map) = meridianClass d
  /-- It comes from the sphere. -/
  exists_sphere : ∃ Φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Φ ∧
      (∀ x, (F.diffeo x).1 = Φ x.1) ∧
      ∀ i t, Φ (d.2.link.toSphere (F.ends i) t) = d'.2.link.toSphere i t

/-- **Closures with the same exterior are matched along their ends** from the sphere. -/
theorem exists_endMatching_of_sameExterior {d d' : Σ x, BraidClosure x}
    (h : d.2.tube.SameExterior d'.2.tube) :
    ∃ F : EndMatching (exterior d) (exterior d'), IsSphereMatching F := by
  obtain ⟨e, k, F, ho, hend, -, hΦ, -, hcls⟩ := h.exists_piece_diffeomorph
  exact ⟨
    { diffeo := F
      preserves := ho
      ends := e
      torusMap := fun i => slopeDiffeomorph 1 0 (k (e i)) 1 (by simp)
      diffeo_torusEnd := fun i q s hs => by
        have hq : slopeDiffeomorph 1 0 (k (e i)) 1 (by simp) q =
            (q.1, q.1 ^ k (e i) * q.2) := by
          show ((q.1 ^ (1 : ℤ) * q.2 ^ (0 : ℤ), q.1 ^ k (e i) * q.2 ^ (1 : ℤ)) : Torus) = _
          simp
        rw [hq]
        exact hend i q.1 q.2 s hs },
    ⟨fun i => ⟨k (e i), rfl⟩,
      hcls (fun _ => 1) _ _ (meridianClass_pieceMeridian d) (meridianClass_pieceMeridian d'), hΦ⟩⟩

/-- **Closures of Markov equivalent braids are matched along their ends** from the sphere. -/
theorem exists_endMatching {d d' : Σ x, BraidClosure x} (h : MarkovEquiv d.1 d'.1) :
    ∃ F : EndMatching (exterior d) (exterior d'), IsSphereMatching F :=
  exists_endMatching_of_sameExterior (h.padStrand.sameExterior d.2 d'.2)

/-- The exteriors of closures decorated, each with a closing. -/
structure Decoration {K : Comparison} (Γ : ClosingSigns (geometricSystem K)) where
  /-- The decorations. -/
  base : ∀ d : Σ x, BraidClosure x, K.Base (exterior d)
  /-- The closings. -/
  closing : ∀ d, Γ.Closing ⟨exterior d, base d⟩

namespace Decoration

variable {K : Comparison} {Γ : ClosingSigns (geometricSystem K)} (P : Decoration Γ)
  {Θ : Centring (geometricSystem K)} {J : Valuation (geometricSystem K)}

/-- The decorated exterior. -/
abbrev piece (d : Σ x, BraidClosure x) : K.Piece :=
  ⟨exterior d, P.base d⟩

/-- **Markov invariance from naturality**: when the signed centred values agree along matchings
from the sphere, they are Markov invariant. -/
theorem markov_of_natural
    (hnatural : ∀ (d d' : Σ x, BraidClosure x) (F : EndMatching (exterior d) (exterior d')),
      IsSphereMatching F →
        HahnSeries.single 0 (Γ.sign (P.closing d) : ℤ) *
            Θ.value J (P.piece d) (meridianClass d) =
          HahnSeries.single 0 (Γ.sign (P.closing d') : ℤ) *
            Θ.value J (P.piece d') (meridianClass d'))
    (d d' : Σ x, BraidClosure x) (h : MarkovEquiv d.1 d'.1) :
    HahnSeries.single 0 (Γ.sign (P.closing d) : ℤ) * Θ.value J (P.piece d) (meridianClass d) =
      HahnSeries.single 0 (Γ.sign (P.closing d') : ℤ) *
        Θ.value J (P.piece d') (meridianClass d') := by
  obtain ⟨F, hF⟩ := exists_endMatching h
  exact hnatural d d' F hF

/-- **Closed braids with meridional closings**, from the invariance under Markov moves, the data
of the crossings and their grids of twists. -/
def toBraidClosings
    (hmarkov : ∀ d d' : Σ x, BraidClosure x, MarkovEquiv d.1 d'.1 →
      HahnSeries.single 0 (Γ.sign (P.closing d) : ℤ) * Θ.value J (P.piece d) (meridianClass d) =
        HahnSeries.single 0 (Γ.sign (P.closing d') : ℤ) *
          Θ.value J (P.piece d') (meridianClass d'))
    (closures : ∀ (n : ℕ) (α γ : BraidGroup n) (i : Fin (n - 1)),
      BraidClosure ⟨n, α * σ i * γ⟩ × BraidClosure ⟨n, α * (σ i)⁻¹ * γ⟩ ×
        BraidClosure ⟨n, α * γ⟩)
    (crossing : ∀ (n : ℕ) (α γ : BraidGroup n) (i : Fin (n - 1)),
      ClosedCrossing Γ Θ J (piece := P.piece) meridianClass P.closing
        ⟨_, (closures n α γ i).1⟩ ⟨_, (closures n α γ i).2.1⟩ ⟨_, (closures n α γ i).2.2⟩)
    (hgrid : ∀ (n : ℕ) (i : Fin (n - 1)),
      HasTwistGrid (HahnSeries.single 1 1 - HahnSeries.single (-1) 1)
        (fun β : BraidGroup n =>
          HahnSeries.single 0 (Γ.sign (P.closing ⟨⟨n, β⟩, Unknot.closure ⟨n, β⟩⟩) : ℤ) *
            Θ.value J (P.piece ⟨⟨n, β⟩, Unknot.closure ⟨n, β⟩⟩)
              (meridianClass ⟨⟨n, β⟩, Unknot.closure ⟨n, β⟩⟩)) i) :
    BraidClosings Γ Θ J where
  Closure := BraidClosure
  closure := Unknot.closure
  exterior := P.piece
  exteriorCls := meridianClass
  isAdmissible_exterior := isAdmissible_meridianClass
  closing := P.closing
  markov := hmarkov
  crossingClosures := closures
  crossing := crossing
  twistGrid := hgrid

end Decoration

end BraidClosure

end SeibergWitten.TorsionSide

end
