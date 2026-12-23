/-
The alternating sum of an algebraically split unit-framed link in the 3-sphere exists.
-/
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold3.FiniteType
import Canon.Lemmas.DehnSurgery.PairPresentation
import Canon.Lemmas.Knot.TubeFraming
import Canon.Lemmas.Manifold3.OrientedSurgeryClosed
import Canon.Lemmas.Manifold3.OrientedSurgeryTwist
import Canon.Lemmas.Manifold3.SurgerySplitHomology

/-!
# The alternating sum of an algebraically split unit-framed link

Surgery along a framing `ε = ± 1` is surgery with coefficient `ε` along the zero-framed tube
obtained by twisting the given one `-ε` times.  On an algebraically split link of the 3-sphere
this gives an integral homology sphere, and so does every sublink; so the link has an alternating
sum.

## Main results

* `Manifold3.IsOrientedDehnSurgery.twist`: twisting the tube shifts the coefficients.
* `Manifold3.IsOrientedDehnSurgery.isIntegralHomologySphere_of_framing`: surgery along framings
  `± 1` on pairwise unlinked components gives an integral homology sphere.
* `Manifold3.exists_isLinkBracket_sphere`: such a link has an alternating sum.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Manifold3

/-- Surgery with coefficients `(p + k q) / q` along a tube is surgery with coefficients `p / q`
along the tube twisted `k` times. -/
theorem IsOrientedDehnSurgery.twist {n : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {oY : Manifold.Orientation (𝓡 3) Y} {L : Knot.Link (𝓡 3) Y n} {T : Knot.Tube L}
    {k p q : Fin n → ℤ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {oM : Manifold.Orientation (𝓡 3) M}
    (h : IsOrientedDehnSurgery oY T (fun i => p i + k i * q i) q oM) :
    IsOrientedDehnSurgery oY (T.twist k) p q oM := by
  obtain ⟨hM, hT, e, g, r, s, he, hes, hor, hgs, hgo, hcov, hdet, hglue⟩ := h
  refine ⟨hM, fun i => Knot.Tube.twist_preserves k (hT i), e, g, fun i => r i - k i * s i, s,
    he, hes, hor, hgs, hgo, hcov, fun i => ?_,
    (SurgeryData.glue_twist_iff T k p q (fun i => r i - k i * s i) s).2 ?_⟩
  · have := hdet i
    simp only at this ⊢
    linarith
  · simpa using hglue

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {T : Knot.Tube L}

/-- Surgery along an algebraically split link of the 3-sphere with framings `± 1` gives an
integral homology sphere. -/
theorem IsOrientedDehnSurgery.isIntegralHomologySphere_of_framing
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
    (hs : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => 0) (fun _ => 1) oM)
    {ε : Fin n → ℤˣ} (hε : ∀ i, T.HasFraming i (ε i))
    (hL : ∀ (i j : Fin n) (h : i ≠ j), linkingHomology L h = 1) :
    IsIntegralHomologySphere (𝓡 3) M := by
  have hT : T.PreservesOrientation (Manifold.sphereOrientation 3) := hs.2.1
  have h1 : IsOrientedDehnSurgery (Manifold.sphereOrientation 3)
      (T.twist fun i => -(ε i : ℤ)) (fun i => (ε i : ℤ)) (fun _ => 1) oM :=
    IsOrientedDehnSurgery.twist (by simpa using hs)
  refine h1.isIntegralHomologySphere_of_isAlgebraicallySplit
    (fun i => (Int.units_eq_one_or (ε i)).imp (fun h => by simp [h]) (fun h => by simp [h])) ?_ hL
  refine (Knot.Tube.isZeroFramed_iff_corePair _).2 fun i => ?_
  rw [Knot.Tube.sphereLinkingNumber_corePair_twist_of_preservesOrientation hT,
    (T.hasFraming_iff_corePair hT i (ε i)).1 (hε i), add_neg_cancel]

/-- **The alternating sum of a unit-framed algebraically split link of the 3-sphere exists.** -/
theorem exists_isLinkBracket_sphere (R : Type*) [CommRing R]
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) (hu : T.HasUnitFraming)
    (hL : ∀ (i j : Fin n) (h : i ≠ j), linkingHomology L h = 1) :
    ∃ x, IsLinkBracket R (M := { carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
                                 orientation := Manifold.sphereOrientation 3 }) T x := by
  classical
  obtain ⟨ε, hε⟩ := hu
  -- surgery along each sublink
  have key : ∀ s : Finset (Fin n), ∃ W : BordismB.ClosedOrientedManifold 3,
      IsIntegralHomologySphere (𝓡 3) W.carrier ∧
        Clasper.IsTubeSurgery (Manifold.sphereOrientation 3) (fun i : s => T i) W.orientation := by
    intro s
    let e : Fin s.card ≃ s := s.equivFin.symm
    let f : Fin s.card ↪ Fin n := e.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
    let T' : Knot.Tube (L.sublink f) :=
      { toFun := fun a => T (f a)
        contMDiff' := fun a => T.contMDiff (f a)
        periodic' := fun a => T.periodic (f a)
        mfderiv_injective' := fun a => T.mfderiv_injective (f a)
        injective' := fun _ _ _ _ _ _ h => ⟨f.injective (T.injective h).1, (T.injective h).2⟩
        core' := fun a => T.core (f a) }
    obtain ⟨W, hW⟩ := exists_closed_isOrientedDehnSurgery
      ({ carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
         orientation := Manifold.sphereOrientation 3 } : BordismB.ClosedOrientedManifold 3)
      T' (fun a => hT (f a)) (p := fun _ => 0) (q := fun _ => 1)
      fun _ => isCoprime_zero_left.2 isUnit_one
    exact ⟨W, hW.isIntegralHomologySphere_of_framing (ε := fun a => ε (f a))
      (fun a => hε (f a)) (fun a b h => hL (f a) (f b) (f.injective.ne h)),
      s.card, e, L.sublink f, T', fun _ => rfl, hW⟩
  choose W hW hS using key
  exact ⟨_, W, hW, hS, rfl⟩

end Manifold3

end
