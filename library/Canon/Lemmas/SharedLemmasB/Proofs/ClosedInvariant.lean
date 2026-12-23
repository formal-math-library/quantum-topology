/-
The vectors of closed 3-manifolds in the theories of an admissible sequence.
-/
import Canon.Bridge.Proofs.BHMV.ExtendedValue
import Canon.Lemmas.Checks.PointStateSpace.EmptySurface
import Canon.WRT.AdmissibleTQFT

/-!
# The vector of a closed 3-manifold and its invariant

The theory of an admissible sequence at the index `n` gives a vector `Z_n(M, L)` to every extended
3-manifold `M` with a framed link `L` (`WRT.AdmissibleSequence.wrtInvariant`).  For a closed
3-manifold this vector lies in the space of the empty surface, which is the ground field, and it is
the value of the invariant `θ_p` (`WRT.IsExtendedValue`) at the index `p_n` and the root `A_n`.

## Main results

* `SharedLemmasB.ClosedInvariant.exists_equiv_wrtInvariant`: the vector is the value.
-/

open scoped Manifold ContDiff
open BordismB WRT WRT.PointStateSpace

noncomputable section

namespace SharedLemmasB.ClosedInvariant

variable (θ : AdmissibleSequence) (n : ℕ)

/-- The root `A_n` has order `2 p_n`. -/
theorem isPrimitiveRoot_root : IsPrimitiveRoot ((θ.root n : ℂˣ) : ℂ) (2 * θ.p n) := by
  have hd : (θ.theta n).den = θ.p n := θ.den_eq n
  have hc := (θ.theta n).reduced
  rw [hd] at hc
  have h2 : Nat.Coprime (θ.theta n).num.natAbs 2 := Nat.Coprime.coprime_dvd_right
    (θ.even n).two_dvd hc
  have hp : 0 < θ.p n := hd ▸ Rat.den_pos _
  have e : (θ.theta n / 2).den = 2 * θ.p n := by
    rw [show θ.theta n / 2 = ((θ.theta n).num : ℚ) / (((2 * θ.p n : ℕ) : ℤ) : ℚ) by
      conv_lhs => rw [← Rat.num_div_den (θ.theta n), hd]
      push_cast
      field_simp]
    exact Nat.cast_injective (R := ℤ) (Rat.den_div_eq_of_coprime
      (Nat.cast_pos.2 (Nat.mul_pos two_pos hp)) (h2.mul_right hc))
  have h := Complex.isPrimitiveRoot_exp_rat (θ.theta n / 2)
  rw [e] at h
  convert h using 1
  rw [AdmissibleSequence.root, Kauffman.expPiIUnit, Units.val_mk0]
  congr 1
  push_cast
  ring

variable {n}

/-- The space of the empty surface is the ground field, and the vector of a closed 3-manifold with
a framed link is its only value of the invariant `θ_p`. -/
theorem exists_equiv_wrtInvariant (hn : 3 ≤ θ.p n) :
    ∃ φ : θ.stateSpace n BordismB.ExtendedSurface.empty ≃ₗ[ℂ] ℂ,
      ∀ (E : BordismB.ExtendedSurface) (_ : IsEmpty E.surface.carrier)
        (M : ExtendedBordismB E BordismB.ExtendedSurface.empty)
        (L : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier) (z : ℂ),
        φ (θ.wrtInvariant n M L) = z ↔ IsExtendedValue (θ.p n) (θ.root n) M L z := by
  have hA := isPrimitiveRoot_root θ n
  have hu : HasUniqueValues (θ.p n) (θ.root n) := fun E E' X L z z' hz hz' => by
    have := hz.1
    have := hz.2.1
    exact (existsUnique_isExtendedValue hn hA X L).unique hz hz'
  have hκ : kappa (θ.p n) (θ.root n) ≠ 0 := by
    rw [kappa_eq_bhmvKappa]
    exact Canon.LinkDiagram.bhmvKappa_ne_zero hA hn
  obtain ⟨e, he⟩ := exists_linearEquiv_stateSpace BordismB.ExtendedSurface.empty
    (p := θ.p n) (A := θ.root n)
  obtain ⟨φ, hφ⟩ := exists_linearMap_mk_emptyFilling (θ.p n) (θ.root n)
  have h1 : φ (mk _ _ (PointFilling.emptyFilling 0)) = 1 := (hφ 0).trans (zpow_zero _)
  have hb : Function.Bijective φ := by
    refine ⟨(injective_iff_map_eq_zero φ).2 fun x hx => ?_, fun z =>
      ⟨z • mk _ _ (PointFilling.emptyFilling 0), by rw [map_smul, h1, smul_eq_mul, mul_one]⟩⟩
    obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' _ (mk_emptyFilling_ne_zero _ _)).1
      (Checks.PointVectors.finrank_empty hu hκ) x
    rw [map_smul, h1, smul_eq_mul, mul_one] at hx
    rw [hx, zero_smul]
  refine ⟨e.trans (LinearEquiv.ofBijective φ hb), fun E hE M L z => ?_⟩
  obtain ⟨v, hv, huv⟩ := existsUnique_isExtendedValue hn hA M L
  have h : e.trans (LinearEquiv.ofBijective φ hb) (θ.wrtInvariant n M L) = v := by
    have hm := Checks.PointVectors.mk_eq_smul_mk_emptyFilling hu hκ
      (⟨⟨E, hE⟩, M, ⟨L, (isTangle_empty_outCollar_iff M L).2 ⟨L, rfl⟩⟩⟩ : PointFilling _)
      (L := L) rfl (Or.inl hv)
    refine (congrArg φ ((he E hE M L).trans hm)).trans ?_
    rw [map_smul, h1, smul_eq_mul, mul_one]
  rw [h]
  exact ⟨fun h => h ▸ hv, fun h => (huv z h).symm⟩

end SharedLemmasB.ClosedInvariant

end
