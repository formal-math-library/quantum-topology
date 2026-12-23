import Canon.Lemmas.Links5.Proofs.ConeDeformation.CuspSection
import Canon.Lemmas.Links5.Proofs.ConeDeformation.SurgeryEnd

/-!
# Cusps of a structure on a manifold with one boundary torus

For a structure on the interior of a cusped manifold with one boundary torus, an end developed onto
a horoball, given by a chart of neighbourhoods of the torus, is the same as a cusp of the developing
pair.

## Main results

* `hasCuspEnd_iff`: the two descriptions of a cusp agree.
-/

noncomputable section

open Hyperbolic Set Topology
open scoped MatrixGroups

namespace Links5.ConeDeformation

variable {M : Type*} [TopologicalSpace M] {e : Unit → Canon.Torus → M}
  {S : CompleteStructure (Canon.manifoldInterior 3 M)} {m l : S.Γ}

/-- **The two descriptions of a cusp agree.** -/
theorem hasCuspEnd_iff (hM : Canon.IsCuspedHyperbolicManifold M e)
    (hml : Canon.IsPeripheralPair e S.otherHomeomorph () (otherGroupEquiv S.Γ m)
      (otherGroupEquiv S.Γ l)) (D : Canon.HyperbolicDevelopingPair (otherGroup S.Γ)) :
    Canon.HasCuspEnd e S.otherHomeomorph D () (otherGroupEquiv S.Γ m) (otherGroupEquiv S.Γ l) ↔
      (DevelopingPair.ofOther S D).IsCuspEnd m l := by
  obtain ⟨g₀, a, b, hc, hreg⟩ := exists_isCuspFrame_of_isPeripheralPair hM S hml
  have hγ : ∀ (γ : S.Γ) (q : Canon.UpperHalfSpace3),
      UpperHalfSpace.toOther.symm (otherGroupEquiv S.Γ γ • q) =
        (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (UpperHalfSpace.toOther.symm q) := fun γ q => by
    obtain ⟨p, rfl⟩ := UpperHalfSpace.toOther.surjective q
    rw [otherGroupEquiv_smul, IsometryEquiv.symm_apply_apply, IsometryEquiv.symm_apply_apply]
  constructor
  · rintro ⟨g, d, u, v, ψ', hd, huv, hψc, hψ, hinj, hnhds⟩
    set ψ : UpperHalfSpace → UpperHalfSpace :=
      fun x => UpperHalfSpace.toOther.symm (ψ' (UpperHalfSpace.toOther x)) with hψdef
    have himage : ∀ t, UpperHalfSpace.toOther '' (ψ '' {p | t < p.t}) =
        ψ' '' {p | t < p.height} := fun t => by
      rw [image_image, ← UpperHalfSpace.toOther.surjective.image_preimage {p | t < p.height},
        image_image]
      exact image_congr fun x _ => IsometryEquiv.apply_symm_apply _ _
    have hchart : IsCuspChart (DevelopingPair.ofOther S D) m l g u v d ψ := by
      refine ⟨hd, UpperHalfSpace.toOther.symm.continuous.comp_continuousOn
        (hψc.comp UpperHalfSpace.toOther.continuous.continuousOn fun p hp => hp),
        fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
      · rw [DevelopingPair.ofOther_dev, hψdef]
        beta_reduce
        rw [IsometryEquiv.apply_symm_apply, (hψ _ hp).1, ← UpperHalfSpace.toOther_smul,
          IsometryEquiv.symm_apply_apply]
      · rw [hψdef]
        beta_reduce
        rw [UpperHalfSpace.toOther_shift, (hψ _ hp).2.1, hγ]
      · rw [hψdef]
        beta_reduce
        rw [UpperHalfSpace.toOther_shift, (hψ _ hp).2.2, hγ]
    refine hchart.isCuspEnd hc fun t ht => ?_
    have ht' := hchart.mono ht
    obtain ⟨T, hT⟩ := (hreg (ψ '' {p | t < p.t})).1 (by
      convert hnhds t ht using 4
      exact himage t)
    refine ⟨max T 0, hc.setOf_lt_subset ht'.isOpen_image (image_of_forall_shift ht'.left)
      (image_of_forall_shift ht'.right) ?_ (le_max_right _ _)
      fun p hp => hT p ((le_max_left _ _).trans_lt hp)⟩
    rintro γ _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    obtain ⟨i, j, hij⟩ := hinj (UpperHalfSpace.toOther y) (UpperHalfSpace.toOther x)
      (ht.trans_lt hy) (ht.trans_lt hx) ⟨otherGroupEquiv S.Γ γ, by
        apply UpperHalfSpace.toOther.symm.injective
        exact (hγ γ _).trans hxy.symm⟩
    rw [← UpperHalfSpace.toOther_shift] at hij
    rw [UpperHalfSpace.toOther.injective hij, ht'.zpow_mul_zpow hx] at hxy
    refine ⟨i, j, ?_⟩
    have h1 : ((m ^ i * l ^ j)⁻¹ * γ : S.Γ) = 1 := Subtype.ext (S.free _ (Subtype.coe_prop _) (ψ x)
      (by
        show ((m ^ i * l ^ j : S.Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace)⁻¹
          ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (ψ x)) = ψ x
        rw [← hxy, IsometryEquiv.inv_apply_self]))
    exact (inv_mul_eq_one.1 h1).symm
  · intro h
    obtain ⟨g, u, v, d, ψ, hψ, huv, hlow, hT⟩ := exists_isCuspChart_of_isCuspEnd hc h
    set ψ' : Canon.UpperHalfSpace3 → Canon.UpperHalfSpace3 :=
      fun x => UpperHalfSpace.toOther (ψ (UpperHalfSpace.toOther.symm x)) with hψ'def
    have hψ' : ∀ p, ψ' (UpperHalfSpace.toOther p) = UpperHalfSpace.toOther (ψ p) := fun p => by
      rw [hψ'def]
      beta_reduce
      rw [IsometryEquiv.symm_apply_apply]
    refine ⟨g, d, u, v, ψ', hψ.pos, huv, UpperHalfSpace.toOther.continuous.comp_continuousOn
        (hψ.continuousOn.comp UpperHalfSpace.toOther.symm.continuous.continuousOn fun p hp => hp),
      fun q hq => ?_, fun p q hp hq hpq => ?_, fun t ht => ?_⟩
    · obtain ⟨p, rfl⟩ := UpperHalfSpace.toOther.surjective q
      refine ⟨?_, ?_, ?_⟩
      · have h1 := hψ.dev_apply p hq
        rw [DevelopingPair.ofOther_dev] at h1
        rw [hψ', ← UpperHalfSpace.toOther.symm.injective.eq_iff, h1,
          ← UpperHalfSpace.toOther_smul, IsometryEquiv.symm_apply_apply]
      · rw [← UpperHalfSpace.toOther_shift, hψ', hψ', hψ.left p hq, otherGroupEquiv_smul]
      · rw [← UpperHalfSpace.toOther_shift, hψ', hψ', hψ.right p hq, otherGroupEquiv_smul]
    · obtain ⟨p, rfl⟩ := UpperHalfSpace.toOther.surjective p
      obtain ⟨q, rfl⟩ := UpperHalfSpace.toOther.surjective q
      rw [hψ', hψ'] at hpq
      obtain ⟨γ', hγ'⟩ := hpq
      obtain ⟨γ, rfl⟩ := (otherGroupEquiv S.Γ).surjective γ'
      have h1 : (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (ψ q) = ψ p :=
        UpperHalfSpace.toOther.injective ((otherGroupEquiv_smul γ _).symm.trans hγ')
      obtain ⟨i, j, rfl⟩ := hc.exists_eq_zpow_mul_zpow (hlow (mem_image_of_mem _ hq))
        (h1 ▸ hlow (mem_image_of_mem _ hp))
      rw [← hψ.zpow_mul_zpow hq] at h1
      refine ⟨i, j, ?_⟩
      have h2 := congrArg (DevelopingPair.ofOther S D).dev h1
      rw [hψ.dev_apply p hp, hψ.dev_apply (UpperHalfSpace.shift _ q) hq] at h2
      rw [← UpperHalfSpace.toOther_shift, smul_left_cancel g h2]
    · obtain ⟨T', hT'⟩ := hT t ht
      have := (hreg (ψ '' {p | t < p.t})).2 ⟨T', fun p hp => ⟨1, hT' hp⟩⟩
      convert this using 4
      rw [image_image, ← UpperHalfSpace.toOther.surjective.image_preimage {p | t < p.height},
        image_image]
      exact image_congr fun x _ => hψ' x

end Links5.ConeDeformation

end
