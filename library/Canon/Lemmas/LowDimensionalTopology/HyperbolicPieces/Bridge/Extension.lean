/-
A faithful lattice representation of a normal subgroup extends to the group.
-/
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.ExtendConjugacy

/-!
# Extension of lattice representations

A representation of a normal subgroup onto a torsion-free lattice extends to the group, because
by rigidity the action by conjugation is the action of unique isometries.  The extension is
faithful when only the identity commutes with the subgroup.

## Main results

* `LowDimensionalTopology.exists_extension_of_lattice`: the extension.
* `LowDimensionalTopology.exists_faithful_extension_of_lattice`: the faithful extension.
-/

open Hyperbolic Hyperbolic.HalfSpaceModel

noncomputable section

namespace LowDimensionalTopology

variable {n : ℕ} {G : Type*} [Group G] (K : Subgroup G) [K.Normal]

/-- **Extension.**  A representation of a normal subgroup onto a torsion-free lattice extends to
the group, with kernel commuting with the subgroup. -/
theorem exists_extension_of_lattice (hn : 2 ≤ n)
    (r : K →* (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)) (hr : Function.Injective r)
    (hΓ : IsTorsionFreeLattice r.range) :
    ∃ ρ : G →* (HalfSpaceModel n ≃ᵢ HalfSpaceModel n), (∀ k : K, ρ k = r k) ∧
      ∀ g, ρ g = 1 → ∀ k ∈ K, g * k = k * g := by
  let c : G → K ≃* K := fun g => MulAut.conjNormal g
  have huniq : ∀ T U : HalfSpaceModel n ≃ᵢ HalfSpaceModel n,
      (∀ k, T * r k * T⁻¹ = U * r k * U⁻¹) → T = U := by
    intro T U h
    refine (inv_mul_eq_one.1 (eq_one_of_commute_lattice (by omega) hΓ ?_)).symm
    rintro _ ⟨k, rfl⟩ x
    have e : U⁻¹ * T * r k = r k * (U⁻¹ * T) :=
      calc U⁻¹ * T * r k = U⁻¹ * (T * r k * T⁻¹) * T := by group
        _ = U⁻¹ * (U * r k * U⁻¹) * T := by rw [h]
        _ = r k * (U⁻¹ * T) := by group
    exact DFunLike.congr_fun e x
  have hex : ∀ g, ∃ T : HalfSpaceModel n ≃ᵢ HalfSpaceModel n,
      ∀ k, T * r k * T⁻¹ = r (c g k) := by
    intro g
    have hrange : (r.comp (c g).toMonoidHom).range = r.range := by
      have hs : (c g).toMonoidHom.range = ⊤ := MonoidHom.range_eq_top.2 (c g).surjective
      rw [MonoidHom.range_comp, hs, ← MonoidHom.range_eq_map]
    obtain ⟨Φ, hΦ⟩ := exists_conj_isometry_of_lattice hn r (r.comp (c g).toMonoidHom) hr
      (hr.comp (c g).injective) hΓ (hrange ▸ hΓ)
    refine ⟨Φ, fun k => mul_inv_eq_iff_eq_mul.2 (IsometryEquiv.ext fun x => ?_)⟩
    exact hΦ k x
  choose T hT using hex
  have hmul : ∀ g h, T (g * h) = T g * T h := fun g h => huniq _ _ fun k => by
    rw [hT, show T g * T h * r k * (T g * T h)⁻¹ = T g * (T h * r k * (T h)⁻¹) * (T g)⁻¹ by group,
      hT, hT, show c (g * h) k = c g (c h k) by simp [c]]
  refine ⟨MonoidHom.mk' T hmul, fun k => huniq _ _ fun m => ?_, fun g hg m hm => ?_⟩
  · show T k * r m * (T k)⁻¹ = _
    rw [hT, ← map_inv, ← map_mul, ← map_mul]
    exact congrArg r (Subtype.ext (by simp [c]))
  · have hg' : T g = 1 := hg
    have h := hT g ⟨m, hm⟩
    rw [hg', one_mul, inv_one, mul_one] at h
    have h2 : m = g * m * g⁻¹ := by simpa [c] using congrArg Subtype.val (hr h)
    conv_rhs => rw [h2, inv_mul_cancel_right]

/-- A representation of a normal subgroup onto a torsion-free lattice extends faithfully when
only the identity commutes with the subgroup. -/
theorem exists_faithful_extension_of_lattice (hn : 2 ≤ n)
    (r : K →* (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)) (hr : Function.Injective r)
    (hΓ : IsTorsionFreeLattice r.range) (hcent : ∀ g, (∀ k ∈ K, g * k = k * g) → g = 1) :
    ∃ ρ : G →* (HalfSpaceModel n ≃ᵢ HalfSpaceModel n), Function.Injective ρ ∧
      (∀ k : K, ρ k = r k) ∧ K.map ρ = r.range := by
  obtain ⟨ρ, hρ, hker⟩ := exists_extension_of_lattice K hn r hr hΓ
  refine ⟨ρ, (injective_iff_map_eq_one ρ).2 fun g hg => hcent g (hker g hg), hρ, ?_⟩
  ext x
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨⟨k, hk⟩, (hρ ⟨k, hk⟩).symm⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, k.2, hρ k⟩

end LowDimensionalTopology
