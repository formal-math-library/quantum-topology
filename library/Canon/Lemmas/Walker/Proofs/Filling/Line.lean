/-
Walker's invariant of regluings by the powers of a twist.
-/
import Canon.Casson.Morita.Proofs.Regluing.Unique
import Canon.Lemmas.Manifold3.SurgeryMap
import Canon.Lemmas.Manifold3.SurgeryMapDiffeomorph
import Canon.Lemmas.Walker.Filling.InverseTwist
import Canon.Lemmas.Walker.LineSurgery

/-!
# Regluings by the powers of a twist

Let a 3-manifold be glued from the two pieces of a Heegaard splitting by a homeomorphism `f` of the
surface.  Following the gluing by a twist along a band, or by the inverse twist, is a surgery with
coefficient `1` or `-1` on one tube of the middle circle of the band, pushed into the first piece.
So the Walker invariants of three such manifolds satisfy a linear relation.

## Main results

* `ComparisonTheorems.Walker.exists_isRegluingData_comp`: gluings followed by a twist exist;
* `ComparisonTheorems.Walker.walker_regluing`: the relation.
-/

open Set Topology Function
open scoped Manifold ContDiff
open FiniteTypeFoundations.Regluing Manifold3

noncomputable section

namespace ComparisonTheorems.Walker

variable {M : BordismB.ClosedOrientedManifold 3} {g : ℕ} {H₁ H₂ : Set M.carrier}
  {f τ τ' : ↥(H₁ ∩ H₂) ≃ₜ ↥(H₁ ∩ H₂)}

/-- A gluing followed by a map with a twist model is a surgery on the knot of the model. -/
theorem exists_isRegluingData_comp (hH : IsHeegaardSplitting g H₁ H₂)
    (D : TwistModel M.orientation H₁ H₂ τ) {N : BordismB.ClosedOrientedManifold 3}
    {j₁ j₂ : M.carrier → N.carrier}
    (hN : IsRegluingData M.orientation H₁ H₂ f N.orientation j₁ j₂) :
    ∃ (A : BordismB.ClosedOrientedManifold 3) (i₁ i₂ : M.carrier → A.carrier),
      IsRegluingData M.orientation H₁ H₂ (f ∘ τ) A.orientation i₁ i₂ ∧
        IsOrientedDehnSurgery N.orientation (hN.tube D) (fun _ => 1) (fun _ => D.q)
          A.orientation := by
  have hs := isTwoSidedSplitting hH
  have : SecondCountableTopology N.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N.carrier
  obtain ⟨A, i₁, i₂, hA, hd⟩ := hN.exists_surgery hs τ.surjective D
  have : CompactSpace A.carrier := IsRegluingData.compactSpace (ψ := τ.trans f) hs hd
  exact ⟨{ carrier := A.carrier, orientation := A.orientation }, i₁, i₂, hd, hA⟩

/-- **Walker's invariant of gluings by `f`, `f ∘ τ` and `f ∘ τ⁻¹`**, for a twist `τ` with a model
of coefficient `q`.  Let the manifolds `N`, `A` and `B` glued by these maps be rational homology
spheres and let `u` and `v ≠ 0` be integers with `|H₁(N)| = |u|`, `|H₁(A)| = |u + v|` and
`|H₁(B)| = |u - v|`.  Then
`(u + v) λ(A) + (u - v) λ(B) = 2 u λ(N) + q (sgn u (|u + v| - |u - v|) / 4 - v / 3)`. -/
theorem walker_regluing {lam : ∀ M : BordismB.ClosedOrientedManifold 3,
      IsRationalHomologySphere (𝓡 3) M.carrier → ℚ} (h : Casson.IsWalkerInvariant lam)
    (hH : IsHeegaardSplitting g H₁ H₂) (D : TwistModel M.orientation H₁ H₂ τ)
    {N A B : BordismB.ClosedOrientedManifold 3} {j₁ j₂ : M.carrier → N.carrier}
    {a₁ a₂ : M.carrier → A.carrier} {b₁ b₂ : M.carrier → B.carrier}
    (rN : IsRegluingData M.orientation H₁ H₂ f N.orientation j₁ j₂)
    (rA : IsRegluingData M.orientation H₁ H₂ (f ∘ τ) A.orientation a₁ a₂)
    (rB : IsRegluingData M.orientation H₁ H₂ (f ∘ τ.symm) B.orientation b₁ b₂)
    (hN : IsRationalHomologySphere (𝓡 3) N.carrier)
    (hA : IsRationalHomologySphere (𝓡 3) A.carrier)
    (hB : IsRationalHomologySphere (𝓡 3) B.carrier)
    {u v : ℤ} (hv : v ≠ 0) (huN : u.natAbs = firstHomologyOrder N.carrier)
    (huA : (u + v).natAbs = firstHomologyOrder A.carrier)
    (huB : (u - v).natAbs = firstHomologyOrder B.carrier) :
    ((u : ℚ) + v) * lam A hA + (u - v) * lam B hB = 2 * u * lam N hN +
      D.q * ((Int.sign u * (|u + v| - |u - v|) : ℤ) / 4 - v / 3) := by
  have hs := isTwoSidedSplitting hH
  obtain ⟨A', a₁', a₂', rA', sA⟩ := exists_isRegluingData_comp hH D rN
  obtain ⟨B', b₁', b₂', rB', sB⟩ := exists_isRegluingData_comp hH
    (D.symm hs (τ' := τ.symm) τ.apply_symm_apply) rN
  have key : ∀ {σ : ↥(H₁ ∩ H₂) ≃ₜ ↥(H₁ ∩ H₂)} {q : ℤ} {C C' : BordismB.ClosedOrientedManifold 3}
      {c₁ c₂ : M.carrier → C.carrier} {c₁' c₂' : M.carrier → C'.carrier},
      IsRegluingData M.orientation H₁ H₂ σ C.orientation c₁ c₂ →
      IsRegluingData M.orientation H₁ H₂ σ C'.orientation c₁' c₂' →
      IsOrientedDehnSurgery N.orientation (rN.tube D) (fun _ => 1) (fun _ => q) C'.orientation →
      IsOrientedDehnSurgery N.orientation (rN.tube D) (fun _ => 1) (fun _ => q)
        C.orientation := fun {σ} _ _ _ _ _ _ _ r r' s => by
    obtain ⟨F, hF⟩ := r'.diffeomorphic_of_isotopy hH r (fun _ => σ) (by fun_prop) rfl rfl
    obtain ⟨g, hg⟩ := (isOrientedDehnSurgery_iff_exists_isSurgeryMap _ _ _ _ _).1 s
    exact (hg.comp_diffeomorph F hF).isOrientedDehnSurgery
  exact walker_line h hN hA hB D.q_eq (key (σ := τ.trans f) rA rA' sA)
    (key (σ := τ.symm.trans f) rB rB' sB) hv huN huA huB

end ComparisonTheorems.Walker
