/-
Cablings of the solid torus and operators on symmetric functions with the same bracket.
-/
import Canon.Homfly.IteratedCable
import Canon.Lemmas.SkeinStructure.EllipticHall.CableComparison
import Canon.Lemmas.SkeinStructure.Interface.IteratedCable
import Canon.Lemmas.SkeinStructure.SolidTorus.CollarAction
import Canon.Lemmas.SkeinStructure.TorusSkein.Collinear
import Canon.Lemmas.Homfly.FramedSkein.BoundaryAction

/-!
# Iterated cablings in the skein of the solid torus

If the elements `P_x` of the torus satisfy the bracket, and the symmetric functions, placed in the
skein of the solid torus by `ι` with `p_k ↦ P_k`, carry operators `W_z` with the same bracket on the
half plane which agree with the gluing of `P_(1,0)` and, up to constants, of the `P_(0,k)`, then the
iterated cabling maps are the iterated cablings by the `W` up to a monomial.

## Main results

* `SkeinStructure.foldr_cableMap_eq`: the comparison.
-/

noncomputable section

namespace SkeinStructure

open MvPolynomial SymmetricFunction EllipticHall Homfly Homfly.FramedAnnulus

variable {K : Type*} [Field K] [CharZero K] {v s l m : Kˣ}

/-- The iterated cabling maps are the iterated cablings by operators with the same bracket which
agree on `(1, 0)` and, up to constants, on the vertical line. -/
theorem foldr_cableMap_eq (hs : ∀ n : ℤ, n ≠ 0 → (s ^ n : Kˣ) ≠ 1)
    (P : ℤ × ℤ → TorusAlgebra v s) (hP : ∀ x Q, TorusAlgebra.IsSlopePowerSum v s x Q → Q = P x)
    (hbracket : ∀ x y, SatisfiesBracket s P x y)
    (ι : MvPolynomial ℕ K →ₐ[K] AnnulusAlgebra v s)
    (hι : ∀ k, 0 < k → ι (SymmetricFunction.powerSum K k) = FramedAnnulus.powerSum v s k)
    {W : ℤ × ℤ → Module.End K (MvPolynomial ℕ K)}
    (hW : ∀ x y, deg x = 1 → IsEmptyTriangle x y → 0 ≤ x.1 → 0 ≤ y.1 → SatisfiesBracket s W x y)
    (h10 : ∀ a, boundaryAction v s (P (1, 0)) (ι a) = (l : K) • ι (W (1, 0) a))
    (h0 : ∀ k : ℤ, k ≠ 0 → ∃ e : K, ∀ a, boundaryAction v s (P (0, k)) (ι a) =
      ((m ^ k : Kˣ) : K) • ι (W (0, k) a) + e • ι a)
    (hd10 : RaisesDegree (W (1, 0)) 1) (hd0 : ∀ k : ℤ, k ≠ 0 → RaisesDegree (W (0, k)) 0)
    (φ : ℤ × ℤ → (MvPolynomial ℕ K →ₐ[K] Module.End K (MvPolynomial ℕ K)))
    (hφ : ∀ x : ℤ × ℤ, 0 < x.1 → ∀ k : ℕ, 0 < k →
      φ x (SymmetricFunction.powerSum K k) = W ((k : ℤ) * x.1, (k : ℤ) * x.2))
    (γs : List (Matrix.SpecialLinearGroup (Fin 2) ℤ)) (hγs : ∀ γ ∈ γs, 0 < γ 0 0)
    {f : MvPolynomial ℕ K} {d : ℕ} (hf : IsWeightedHomogeneous partWeight f d) :
    γs.foldr (fun γ F => cableMap v s γ F) (ι f) =
      ((l ^ (cableExponent d (γs.map fun γ => (γ 0 0, γ 1 0))).1 *
          m ^ (cableExponent d (γs.map fun γ => (γ 0 0, γ 1 0))).2 : Kˣ) : K) •
        ι ((γs.map fun γ => (γ 0 0, γ 1 0)).foldr (fun x h => φ x h 1) f) := by
  obtain ⟨ρ, hρ⟩ := exists_algHom_collarAction (↑v⁻¹ : K) ((s : K) - ↑s⁻¹)
    (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹)) Skein.Lens.isCollarOfEnd_shell
  have hρ' : ∀ x, ρ x = boundaryAction v s x := fun x => by
    rw [boundaryAction_eq_collarAction]
    exact LinearMap.congr_fun hρ x
  have hpos : ∀ (k : ℕ) (x : ℤ × ℤ), 0 < k → 0 < x.1 → 0 < (k : ℤ) * x.1 := fun k x hk hx =>
    mul_pos (Int.natCast_pos.2 hk) hx
  have hB : ∀ x y, SatisfiesBracket s (fun z => boundaryAction v s (P z)) x y := by
    intro x y
    have h := congrArg ρ (hbracket x y)
    rw [map_sub, map_mul, map_mul, map_smul] at h
    simp only [hρ'] at h
    exact h
  refine foldr_cable_eq (φ := φ) (fun x hx k hk => ?_) ι
    (fun γ : Matrix.SpecialLinearGroup (Fin 2) ℤ => (γ 0 0, γ 1 0))
    (fun γ F => cableMap v s γ F) (fun γ => ρ.comp (decorateAlgHom _ _ _ γ))
    (fun γ c => (cableMap_apply γ c).trans (LinearMap.congr_fun (hρ' _) _).symm)
    l m (fun γ hγ k hk a => ?_) γs hγs hf
  · rw [hφ x hx k hk]
    exact raisesDegree_of_bracket_mul hs hW hd10 hd0 hx hk
  · rw [AlgHom.comp_apply, hρ', hι k hk]
    show boundaryAction v s (TorusAlgebra.decorate _ _ _ γ (FramedAnnulus.powerSum v s k)) (ι a) =
      _
    rw [hP ((k : ℤ) * γ 0 0, (k : ℤ) * γ 1 0) _ (isSlopePowerSum_decorate v s γ hk rfl
      fun j hj _ => pow_two_mul_ne_one hs j hj),
      hφ _ hγ k hk]
    exact intertwines_of_bracket (B := fun z => boundaryAction v s (P z)) hs ι.toLinearMap hB hW
      h10 h0 (hpos k (γ 0 0, γ 1 0) hk hγ) a

end SkeinStructure

end
