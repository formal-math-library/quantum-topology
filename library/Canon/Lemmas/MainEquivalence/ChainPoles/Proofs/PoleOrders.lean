import Canon.LanglandsStatement.SatakeFunctor.GrassmannianValue
import Canon.Lemmas.LanglandsTheory.ChainMoves.Loops
import Canon.Lemmas.MainEquivalence.ChainPoles.Proofs.MovesNear

/-!
# Orders of poles of the moves of a chain

Near each point of a chain of modifications on a curve the last bundle is moved to the first by
points of the group over the punctured disc.  A function on the group has a pole at such a move,
whose order may be bounded by a sum over the labels at the point.

## Main definitions

* `MainEquivalence.HasPoleLE`: a bound for the order of the pole at one point of the group.
* `MainEquivalence.HasMovesLE`: bounds for the moves of a chain.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement SSet LanglandsSpectral
  PositiveGradedBialgebra SatakeTheory.LocalHecke
open LanglandsTheory.ChainMoves (pointMap)
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open SatakeTheory.MainEquivalence (pointDisc)
open SatakeTheory.PointFibre (puncture allPunctured)

namespace MainEquivalence

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- A point `t` of the group over the punctured disc at a point **has in the function `c` a pole of
order at most `m`**: the power `m` of an equation of the point makes `c` regular. -/
def HasPoleLE {R : CommAlgCat.{u} k} {x : testScheme R ⟶ X} (m : ℤ) (c : H)
    (t : testScheme (functionsFunctor.obj (allPunctured (pointDisc x))) ⟶ hopfGroup k H) : Prop :=
  ∀ {f : (functionsFunctor.obj (pointDisc x) : Type u)}
    {u : (functionsFunctor.obj (allPunctured (pointDisc x)) : Type u)ˣ},
    graphsFunctionsIdeal (pointDisc x) = Ideal.span {f} →
    (functionsFunctor.map (puncture (pointDisc x))).hom f = u →
    ∃ a, (u ^ m : (functionsFunctor.obj (allPunctured (pointDisc x)) : Type u)ˣ) *
        pointHom (pointMap (AlgHom.id k _) t) c =
      (functionsFunctor.map (puncture (pointDisc x))).hom a

/-- Bounds for the order of a pole may be raised. -/
theorem HasPoleLE.mono {R : CommAlgCat.{u} k} {x : testScheme R ⟶ X} {m n : ℤ} {c : H}
    {t : testScheme (functionsFunctor.obj (allPunctured (pointDisc x))) ⟶ hopfGroup k H}
    (h : HasPoleLE m c t) (hmn : m ≤ n) : HasPoleLE n c t := fun {f u} hf hu => by
  obtain ⟨a, ha⟩ := h hf hu
  obtain ⟨d, rfl⟩ := Int.le.dest hmn
  refine ⟨f ^ d * a, ?_⟩
  rw [map_mul, map_pow, hu, ← ha, ← mul_assoc, add_comm, zpow_add, zpow_natCast, Units.val_mul,
    Units.val_pow_eq_pow_val]

variable [Algebra.FiniteType k H] (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {n : ℕ}

/-- **The moves of a chain have poles in `c` of order at most `ν`**: near each point their order is
at most the sum of `ν` over the labels at this point. -/
def HasMovesLE (ν : Fin (n + 1) → ℤ) (c : H) (a : (localFibre hL (colourIdentity
    (FactorisationOperad.single.{u + 1} (heckeColour n)) (0 : Fin 1))).obj) : Prop :=
  ∀ {R : CommAlgCat.{u} k} {x : testScheme R ⟶ X} {i : Fin (n + 1)}
    {t : testScheme (functionsFunctor.obj (allPunctured (pointDisc x))) ⟶ hopfGroup k H},
    IsMoveNear hL x i a t →
      HasPoleLE (∑ᶠ j ∈ {j | labelPoint hL j a = labelPoint hL i a}, ν j) c t

end MainEquivalence

end
