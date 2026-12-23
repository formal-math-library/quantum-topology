import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.ChainVolume.FillingHolonomy
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Quotient
import Mathlib.Topology.Homeomorph.Quotient

/-!
# Cusp data moved to infinity

Conjugating by the frame of the only cusp gives a group that uniformizes the same space, with the
cusp data in the standard frame.

## Main results

* `Canon.IsUniformizingGroup.map_conj_congr`
* `Canon.IsCuspData.exists_frame_one`
-/

noncomputable section

open Set Topology
open scoped MatrixGroups

namespace Canon

open UpperHalfSpace3

variable {X : Type*} [TopologicalSpace X] {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}

/-- The conjugate of a group by an isometry uniformizes the space that the group uniformizes. -/
theorem IsUniformizingGroup.map_conj_congr (hΓ : IsUniformizingGroup Γ X)
    (Q : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) :
    IsUniformizingGroup (Γ.map (MulAut.conj Q).toMonoidHom) X := by
  obtain ⟨φ⟩ := hΓ.nonempty_homeomorph
  refine ((hΓ.congr φ).map_conj Q).1.congr ((φ.trans ?_).symm)
  refine Homeomorph.Quotient.congr Q.toHomeomorph fun p q => ?_
  constructor
  · rintro ⟨δ, rfl⟩
    refine ⟨⟨_, δ.1, δ.2, rfl⟩, ?_⟩
    show (Q * δ.1 * Q⁻¹) (Q q) = Q (δ.1 q)
    simp [IsometryEquiv.mul_apply]
  · rintro ⟨⟨_, δ, hδ, rfl⟩, e⟩
    refine ⟨⟨δ, hδ⟩, Q.injective ?_⟩
    have e' : (Q * δ * Q⁻¹) (Q q) = Q p := e
    simp only [IsometryEquiv.mul_apply, IsometryEquiv.inv_apply_self] at e'
    exact e'

/-- A group with cusp data in a frame is conjugate by the frame to one with cusp data in the
standard frame, uniformizing the same space. -/
theorem IsCuspData.exists_frame_one {G : Type*} [Group G] {Φ : G ≃* Γ} {μ l : G} {g : SL(2, ℂ)}
    {h : ℝ} {s : ℂ}
    (hD : IsCuspData Γ (fun _ : Unit => g) (fun _ => h) (fun _ => Φ μ) (fun _ => Φ l) fun _ => s)
    (hΓ : IsUniformizingGroup Γ X) :
    ∃ (Γ' : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)) (Φ' : G ≃* Γ'),
      IsUniformizingGroup Γ' X ∧
        (∀ x, (Φ' x).1 = toIsometryEquiv g⁻¹ * (Φ x).1 * toIsometryEquiv g) ∧
        IsCuspData Γ' (fun _ : Unit => (1 : SL(2, ℂ))) (fun _ => h) (fun _ => Φ' μ)
          (fun _ => Φ' l) fun _ => s := by
  set θ := (MulAut.conj (toIsometryEquiv g⁻¹)).subgroupMap Γ
  have hval : ∀ γ : Γ, (θ γ).1 = toIsometryEquiv g⁻¹ * γ.1 * toIsometryEquiv g := fun γ => by
    show toIsometryEquiv g⁻¹ * γ.1 * (toIsometryEquiv g⁻¹)⁻¹ = _
    rw [← map_inv, inv_inv]
  have hact : ∀ (γ : Γ) (p : UpperHalfSpace3), θ γ • p = g⁻¹ • γ • g • p := fun γ p => by
    show (θ γ).1 p = _
    rw [hval, IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, toIsometryEquiv_apply,
      toIsometryEquiv_apply]
    rfl
  have hΓ' := hΓ.map_conj_congr (toIsometryEquiv g⁻¹)
  refine ⟨_, Φ.trans θ, hΓ', fun x => hval _, ?_⟩
  refine ⟨hΓ'.properlyDiscontinuous, hΓ'.eq_one_of_smul_eq, hD.height_pos, hD.tau_im_ne_zero,
    fun i p => ?_, fun i p => ?_, fun i j γ p hp hγ => ?_, ?_⟩
  · simp only [MulEquiv.trans_apply, one_smul]
    rw [hact, hD.meridian_smul i, inv_smul_smul]
  · simp only [MulEquiv.trans_apply, one_smul]
    rw [hact, hD.longitude_smul i, inv_smul_smul]
  · obtain ⟨γ, rfl⟩ := θ.surjective γ
    simp only [inv_one, one_smul, hact] at hp hγ
    obtain ⟨hij, a, b, hab⟩ := hD.eq_of_height_le i j γ (g • p) (by simpa using hp) hγ
    exact ⟨hij, a, b, by simp [hab]⟩
  · obtain ⟨K, hK, hcov⟩ := hD.exists_isCompact
    refine ⟨(fun p => g⁻¹ • p) '' K, hK.image (continuous_const_smul _), fun p => ?_⟩
    obtain ⟨γ, hγ⟩ := hcov (g • p)
    refine ⟨θ γ, hγ.imp (fun hmem => ⟨_, hmem, (hact γ p).symm⟩) fun ⟨i, hi⟩ => ⟨i, ?_⟩⟩
    simpa [hact] using hi

end Canon

end
