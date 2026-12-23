/-
The class of a cable that passes a block of vertical strands, for framings that can be turned
to the blackboard framing.
-/
import Canon.Lemmas.Tangle.Ribbon.CablePass
import Canon.Lemmas.Tangle.FramedExamples

/-!
# A cable passing a block, with a framing near the blackboard framing

`TangleB.FramedHom.Stacking.isClassOf_braidSlabs` gives the class of a framed tangle with the
blackboard framing in which a cable passes in front of a block of vertical strands. Here the
framing may be any framing whose vectors are joined to the vector `(0, -1, 0)` of the blackboard
framing by segments of vectors that are not tangent to the tangle: such a framed tangle is
fixed-end isotopic to the same tangle with the blackboard framing.

* `TangleB.FramedHom.Stacking.isClassOf_braidSlabs_of_segment`: the class of the framed tangle.
-/

open Set Autonomous.WordCat
open scoped ContDiff

namespace TangleB

namespace FramedHom.Stacking

open RibbonCat

variable (G : Stacking)

/-- **The class of a cable passing a block, for a framing that can be turned to the blackboard
framing.** As `isClassOf_braidSlabs`, for a framed tangle whose directions are nowhere parallel
to the `y`-axis and whose framing vectors can be joined to `(0, -1, 0)` by segments of vectors
that are not tangent. -/
theorem isClassOf_braidSlabs_of_segment {a k : ℕ} {X : FramedTangleB a k}
    (hdir : ∀ q ∈ X.toTangleB.orientedCarrier, q.2.1 ≠ 0 ∨ q.2.2.2 ≠ 0)
    (hseg : ∀ p ν v : ℝ × ℝ × ℝ, (p, ν) ∈ X.framing → (p, v) ∈ X.toTangleB.orientedCarrier →
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ r : ℝ, ν + s • ((0, -1, 0) - ν) ≠ r • v)
    {L B R K : List (ℝ × Bool)} {q : ℝ → ℝ × ℝ}
    (hq : IsCablePass X.width X.height (L ++ B ++ R) K q)
    (hcar : ∀ P : ℝ × ℝ × ℝ, P ∈ X.carrier ↔ P.2.2 ∈ Icc (0 : ℝ) X.height ∧
      ((∃ a ∈ L ++ B ++ R, P.1 = a.1 ∧ P.2.1 = 0) ∨
        ∃ o ∈ K, P.1 = (q P.2.2).1 + o.1 ∧ P.2.1 = (q P.2.2).2))
    (hpe : (q 0).1 < (q X.height).1)
    (hL : ∀ a ∈ L, ∀ o ∈ K, a.1 < (q 0).1 + o.1)
    (hB : ∀ a ∈ B, ∀ o ∈ K, (q 0).1 + o.1 < a.1 ∧ a.1 < (q X.height).1 + o.1)
    (hR : ∀ a ∈ R, ∀ o ∈ K, (q X.height).1 + o.1 < a.1)
    (hbot : X.botWord =
      L.map Prod.snd ++ (K.map Prod.snd ++ (B.map Prod.snd ++ R.map Prod.snd)))
    (htop : X.topWord =
      L.map Prod.snd ++ (B.map Prod.snd ++ (K.map Prod.snd ++ R.map Prod.snd))) :
    (G.wordClass (braidSlabs (L.map Prod.snd) (K.map Prod.snd) (B.map Prod.snd) (R.map Prod.snd))
      (isPath_braidSlabs _ _ _ _)).IsClassOf X := by
  have hvA : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      (X.arc i t, deriv (X.arc i) t) ∈ X.toTangleB.orientedCarrier := fun i t ht => by
    have h := X.toTangleB.mem_orientedCarrier_arc i ht one_pos
    rwa [one_smul] at h
  have hvC : ∀ j t, (X.circle j t, deriv (X.circle j) t) ∈ X.toTangleB.orientedCarrier :=
    fun j t => by
      have h := X.toTangleB.mem_orientedCarrier_circle j t one_pos
      rwa [one_smul] at h
  have harc : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      (deriv (X.arc i) t).1 ≠ 0 ∨ (deriv (X.arc i) t).2.2 ≠ 0 := fun i t ht =>
    hdir _ (hvA i t ht)
  have hcircle : ∀ j t, (deriv (X.circle j) t).1 ≠ 0 ∨ (deriv (X.circle j) t).2.2 ≠ 0 :=
    fun j t => hdir _ (hvC j t)
  -- the same tangle with the blackboard framing
  have hiso : X.FixedEndIsotopic (FramedTangleB.blackboard X.toTangleB harc hcircle) :=
    FramedTangleB.fixedEndIsotopic_of_segment rfl
      (fun i t ht s hs r => hseg _ _ _ (Or.inl ⟨i, t, ht, rfl⟩) (hvA i t ht) s hs r)
      (fun j t s hs r => hseg _ _ _ (Or.inr ⟨j, t, rfl⟩) (hvC j t) s hs r)
  have hX' : (FramedTangleB.blackboard X.toTangleB harc hcircle).IsBlackboard :=
    ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩
  exact (G.isClassOf_braidSlabs hX' hq hcar hpe hL hB hR hbot htop).of_freeEndIsotopic
    hiso.symm.isotopic.freeEndIsotopic

end FramedHom.Stacking

end TangleB
