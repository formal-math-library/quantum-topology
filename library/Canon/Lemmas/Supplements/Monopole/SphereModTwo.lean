/-
The “to” homology modulo two does not depend on the data where the integral homology is free.
-/
import Canon.Lemmas.Supplements.Monopole.TowerModTwo
import Canon.Lemmas.MonopoleFloer.ModTwo.Complex
import Canon.Lemmas.MonopoleFloer.Tower.SphereGroups
import Canon.Lemmas.MonopoleFloer.Unique

/-!
# Free “to” homology modulo two

The integral “to” homology of a spin-c structure does not depend on the data.  Where it is a free
group, the “to” homology modulo two is its reduction, with the action of `U`, for all data.  So the
“to” homology of the three-sphere modulo two is the tower and nothing else.

## Main results

* `Supplements.Monopole.isCheckHomologyModTwo_iff_of_free`: free integral homology.
* `Supplements.Monopole.isCheckHomologyModTwo_sphere_iff`: **the three-sphere**.
-/

open scoped Manifold ContDiff Polynomial
open Set Metric Manifold MonopoleFloer

noncomputable section

namespace Supplements.Monopole

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}

/-- **The “to” homology modulo two** of all data is the reduction of the integral one where this is
free. -/
theorem isCheckHomologyModTwo_iff_of_free {A : Type} {W : Module.End ℤ (A →₀ ℤ)}
    {W₂ : Module.End (ZMod 2) (A →₀ ZMod 2)}
    (hW : ∀ v, Finsupp.mapRange.addMonoidHom (Int.castAddHom (ZMod 2)) (W v) =
      W₂ (Finsupp.mapRange.addMonoidHom (Int.castAddHom (ZMod 2)) v))
    (h : IsCheckHomology o s (.of ℤ[X] (Module.AEval' W))) (V : ModuleCat.{0} (ZMod 2)[X]) :
    IsCheckHomologyModTwo o s V ↔ Nonempty (V ≃ₗ[(ZMod 2)[X]] Module.AEval' W₂) := by
  borelize Y
  have hr (G : Type) : Function.Surjective
      (Finsupp.mapRange.addMonoidHom (ι := G) (Int.castAddHom (ZMod 2))) :=
    Finsupp.mapRange_surjective _ (map_zero _) ZMod.intCast_surjective
  have hk {G : Type} (v : G →₀ ℤ) : Finsupp.mapRange.addMonoidHom (Int.castAddHom (ZMod 2)) v = 0 ↔
      ∃ u, 2 • u = v := by
    refine ⟨fun hv => ⟨v.mapRange (fun a => a / 2) (by simp), Finsupp.ext fun x => ?_⟩, ?_⟩
    · have h : ((v x : ℤ) : ZMod 2) = 0 := DFunLike.congr_fun hv x
      simpa using Int.mul_ediv_cancel' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 h)
    · rintro ⟨u, rfl⟩
      refine Finsupp.ext fun x => ?_
      rw [map_nsmul, two_nsmul]
      exact CharTwo.add_self_eq_zero _
  have ht {G : Type} (v : G →₀ ℤ) (hv : 2 • v = 0) : v = 0 := Finsupp.ext fun x => by
    simpa using DFunLike.congr_fun hv x
  -- the group of any data
  have key {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
      (hd : IsFloerDatum o s he u q) {p : Y} {σ : BlownUp Y → ℂ}
      (hσ : IsGenericSection he u q p σ) : Nonempty (matrixModuleHomology
        (checkMatrix (irreducibleClasses he u q) (stableClasses he u q) (unstableClasses he u q)
          (fun a b => parity (rigidTrajectories he u q a b))
          (fun a b => parity (rigidReducibleTrajectories he u q a b)))
        (checkMapMatrix (irreducibleClasses he u q) (stableClasses he u q) (unstableClasses he u q)
          (fun a b => parity (rigidTrajectories he u q a b))
          (fun a b => parity (rigidReducibleTrajectories he u q a b))
          (fun a b => parity (cutTrajectories he u q σ a b))
          (fun a b => parity (cutReducibleTrajectories he u q σ a b))) ≃ₗ[(ZMod 2)[X]]
            Module.AEval' W₂) := by
    obtain ⟨d⟩ := hd.nonempty_orientationData
    obtain ⟨h1, h2, h3⟩ := isComplex_checkMatrix hd d
    obtain ⟨h4, h5, h6⟩ := commute_checkMapMatrix hd d ⟨σ, hσ⟩
    obtain ⟨φ⟩ := nonempty_linearEquiv_of_isCheckHomology
      (V := matrixModuleHomology _ _) ⟨‹_›, e, he, u, q, hd, d, p, ⟨σ, hσ⟩, ⟨LinearEquiv.refl _ _⟩⟩ h
    rw [checkMatrix_modTwo hd.2.2.2.1 hd.2.2.2.2 d h2,
      checkMapMatrix_modTwo hd.2.2.2.1 hd.2.2.2.2 d ⟨σ, hσ⟩ h5]
    simp only [Int.cast_id] at φ
    exact nonempty_polynomialHomology_modTwo h6 (commute_matrixEndomorphism_modTwo h1 h4 h6) h3
      (hr _) (fun v => (hk v).1) ht (mapRange_matrixEndomorphism h4) (mapRange_matrixEndomorphism h1)
      (hr _) hk ht hW φ
  constructor
  · rintro ⟨-, e, he, u, q, hd, p, σ, hσ, ⟨ψ⟩⟩
    obtain ⟨φ⟩ := key hd hσ
    exact ⟨ψ.symm.trans φ⟩
  · rintro ⟨ψ⟩
    obtain ⟨-, e, he, u, q, hd, -, p, σ, -⟩ := h
    obtain ⟨φ⟩ := key hd σ.2
    exact ⟨‹_›, e, he, u, q, hd, p, σ, σ.2, ⟨φ.trans ψ.symm⟩⟩

/-- **The “to” homology of the three-sphere** modulo two is the tower, and nothing else: all data
give it. -/
theorem isCheckHomologyModTwo_sphere_iff
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (s : Manifold.VectorFieldClass (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (V : ModuleCat.{0} (ZMod 2)[X]) :
    IsCheckHomologyModTwo o s V ↔ Nonempty (V ≃ₗ[(ZMod 2)[X]] Module.AEval' (lower (ZMod 2))) := by
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    Subtype.connectedSpace (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  refine isCheckHomologyModTwo_iff_of_free (fun v => Finsupp.ext fun n => ?_)
    (isCheckHomology_sphere o s ℤ) V
  simp [lower]

end Supplements.Monopole
