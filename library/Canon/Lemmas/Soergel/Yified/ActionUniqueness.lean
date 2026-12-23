import Canon.Lemmas.Soergel.Invariance
import Canon.Lemmas.Soergel.Yified.TautologicalEquiv

/-!
# Uniqueness of twisted actions on models of one braid

A map of modules over the twisted dot-sliding algebra is here a map `∑ y ^ α f α` with bimodule
maps `f α` that commutes with the differentials `d + ∑ i, y i ξ i`: its constant term `f 0` is the
chain map of the underlying complexes, and its higher terms are the homotopies that intertwine
the `ξ i`. On complexes homotopy equivalent to the Rouquier complex of one braid every homotopy
equivalence is the constant term of such a map, which is invertible up to homotopy and
intertwines the higher homotopies `u l`, corrected by the terms in `∂/∂y`, up to homotopy, and
which is unique up to homotopy. In particular the actions on the Rouquier complexes of two words
of one braid are equivalent.

## Main results

* `Soergel.TwistedAction.exists_lift_of_htpyData`: the lift of a homotopy equivalence.
* `Soergel.TwistedAction.exists_homotopy_of_lifts`: its uniqueness.
* `Soergel.exists_rouquierAction_equiv_of_mk_eq`: the invariance under braid relations.
-/

open TensorProduct

noncomputable section

namespace Soergel

attribute [local instance] polyTensorAddCommGroup

namespace TwistedAction

open BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} {M N : BimoduleComplex k n} {σ : Equiv.Perm (Fin n)}

/-- A homotopy equivalence between models of one braid is the constant term of a map of the
twisted actions on them that has an inverse up to homotopy and intertwines the tautological
operators up to homotopy. -/
theorem exists_lift_of_htpyData (T : TwistedAction M σ) (T' : TwistedAction N σ)
    {β : Braid.BraidGroup n} (hM : IsHomBounded M) (hN : IsHomBounded N)
    (hβM : HtpyEquiv (rouquierBraid k n β) M) (hβN : HtpyEquiv (rouquierBraid k n β) N)
    (e : HtpyData M N) :
    ∃ F ∈ yMaps ∅ (Fin n) M N 0 0 0, ∃ G ∈ yMaps ∅ (Fin n) N M 0 0 0,
      ∃ H ∈ yMaps ∅ (Fin n) M M 0 (-1) 0, ∃ H' ∈ yMaps ∅ (Fin n) N N 0 (-1) 0,
        yCoeff 0 F.1 = e.f ∧
        yComp ∅ (T'.strictLift ∅ id) F = yComp ∅ F (T.strictLift ∅ id) ∧
        yComp ∅ (T.strictLift ∅ id) G = yComp ∅ G (T'.strictLift ∅ id) ∧
        yComp ∅ G F - yId ∅ (Fin n) M =
          yComp ∅ (T.strictLift ∅ id) H + yComp ∅ H (T.strictLift ∅ id) ∧
        yComp ∅ F G - yId ∅ (Fin n) N =
          yComp ∅ (T'.strictLift ∅ id) H' + yComp ∅ H' (T'.strictLift ∅ id) ∧
        ∀ l : ℕ, ∃ Q : MvPolynomial (Fin n) k ⊗[k] M.carrier →ₗ[k]
            MvPolynomial (Fin n) k ⊗[k] N.carrier,
          T'.tautological l ∘ₗ F.1 - F.1 ∘ₗ T.tautological l =
            (T'.strictLift ∅ id).1 ∘ₗ Q + Q ∘ₗ (T.strictLift ∅ id).1 := by
  have hMN := negHomTrivial_of_htpyEquiv β hβM hβN
  obtain ⟨F, hF, G, hG, H, hH, H', hH', hF0, hFD, hGE, hGF, hFG⟩ := exists_yHtpyEquiv hM hN hMN
    (negHomTrivial_of_htpyEquiv β hβN hβM) (negHomTrivial_of_htpyEquiv β hβM hβM)
    (negHomTrivial_of_htpyEquiv β hβN hβN) e (T.isYLift_strictLift ∅ id)
    (T'.isYLift_strictLift ∅ id)
  refine ⟨F, hF, G, hG, H, hH, H', hH', hF0, hFD, hGE, hGF, hFG, fun l => ?_⟩
  obtain ⟨K, hK, hKeq⟩ := exists_tautological_homotopy hM hN hMN T T' hF hFD l
  exact ⟨K.1, by rw [← tautological_defect T T' hF l, hKeq]; rfl⟩

/-- Two maps of twisted actions on models of one braid are homotopic if their constant terms
are. -/
theorem exists_homotopy_of_lifts (T : TwistedAction M σ) (T' : TwistedAction N σ)
    {β : Braid.BraidGroup n} (hM : IsHomBounded M) (hN : IsHomBounded N)
    (hβM : HtpyEquiv (rouquierBraid k n β) M) (hβN : HtpyEquiv (rouquierBraid k n β) N)
    {F F' : YPair ∅ (Fin n) M N} (hF : F ∈ yMaps ∅ (Fin n) M N 0 0 0)
    (hF' : F' ∈ yMaps ∅ (Fin n) M N 0 0 0)
    (hFD : yComp ∅ (T'.strictLift ∅ id) F = yComp ∅ F (T.strictLift ∅ id))
    (hF'D : yComp ∅ (T'.strictLift ∅ id) F' = yComp ∅ F' (T.strictLift ∅ id))
    {h : M.carrier →ₗ[k] N.carrier} (hh : IsBimodHom M N 0 (-1) h)
    (heq : ∀ m, yCoeff 0 F.1 m - yCoeff 0 F'.1 m = N.d (h m) + h (M.d m)) :
    ∃ H ∈ yMaps ∅ (Fin n) M N 0 (-1) 0,
      F - F' = yComp ∅ (T'.strictLift ∅ id) H + yComp ∅ H (T.strictLift ∅ id) :=
  exists_yHomotopy hM hN (negHomTrivial_of_htpyEquiv β hβM hβN) (T.isYLift_strictLift ∅ id)
    (T'.isYLift_strictLift ∅ id) hF hF' hFD hF'D hh heq

end TwistedAction

open BimoduleComplex

/-- Words of one braid have equivalent actions on their Rouquier complexes: a homotopy
equivalence of the complexes is the constant term of a map of the actions with an inverse up to
homotopy, which intertwines the tautological operators up to homotopy. -/
theorem exists_rouquierAction_equiv_of_mk_eq {k : Type} [CommRing k] {n : ℕ}
    {w w' : List (Fin (n - 1) × Bool)}
    (h : Braid.BraidGroup.mk n (FreeGroup.mk w) = Braid.BraidGroup.mk n (FreeGroup.mk w')) :
    let T := rouquierAction k n w
    let T' := rouquierAction k n w'
    ∃ e : HtpyData (rouquierEH k n w) (rouquierEH k n w'),
    ∃ F ∈ yMaps ∅ (Fin n) (rouquierEH k n w) (rouquierEH k n w') 0 0 0,
      ∃ G ∈ yMaps ∅ (Fin n) (rouquierEH k n w') (rouquierEH k n w) 0 0 0,
        ∃ H ∈ yMaps ∅ (Fin n) (rouquierEH k n w) (rouquierEH k n w) 0 (-1) 0,
          ∃ H' ∈ yMaps ∅ (Fin n) (rouquierEH k n w') (rouquierEH k n w') 0 (-1) 0,
            yCoeff 0 F.1 = e.f ∧
            yComp ∅ (T'.strictLift ∅ id) F = yComp ∅ F (T.strictLift ∅ id) ∧
            yComp ∅ (T.strictLift ∅ id) G = yComp ∅ G (T'.strictLift ∅ id) ∧
            yComp ∅ G F - yId ∅ (Fin n) (rouquierEH k n w) =
              yComp ∅ (T.strictLift ∅ id) H + yComp ∅ H (T.strictLift ∅ id) ∧
            yComp ∅ F G - yId ∅ (Fin n) (rouquierEH k n w') =
              yComp ∅ (T'.strictLift ∅ id) H' + yComp ∅ H' (T'.strictLift ∅ id) ∧
            ∀ l : ℕ, ∃ Q : MvPolynomial (Fin n) k ⊗[k] (rouquierEH k n w).carrier →ₗ[k]
                MvPolynomial (Fin n) k ⊗[k] (rouquierEH k n w').carrier,
              T'.tautological l ∘ₗ F.1 - F.1 ∘ₗ T.tautological l =
                (T'.strictLift ∅ id).1 ∘ₗ Q + Q ∘ₗ (T.strictLift ∅ id).1 := by
  intro T T'
  obtain ⟨e⟩ := rouquierEH_htpyEquiv_of_mk_eq k n w w' h
  refine ⟨e, ?_⟩
  clear_value T T'
  revert T T'
  rw [h]
  intro T T'
  exact T.exists_lift_of_htpyData T' (isHomBounded_rouquierEH w) (isHomBounded_rouquierEH w')
    (htpyEquiv_rouquierBraid_of_mk_eq h) (htpyEquiv_rouquierBraid_mk k n w') e

end Soergel
