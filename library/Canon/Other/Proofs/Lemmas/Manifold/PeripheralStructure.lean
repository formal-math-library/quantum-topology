import Canon.Other.Proofs.Lemmas.Manifold.BasePointPath
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Canon.Other.Proofs.Manifold.ThreeManifold.Peripheral

/-!
# Peripheral structures and induced homomorphisms

Homomorphisms induced by maps compose and are unique up to inner automorphisms. Homeomorphisms
preserve peripheral structures, and preservation is kept under composition and inversion.

## Main results

* `Canon.InducesOnFundamentalGroup.comp`
* `Canon.InducesOnFundamentalGroup.exists_conj`
* `Canon.PreservesPeripheralStructure.of_homeomorph`
* `Canon.PreservesPeripheralStructure.manifoldBoundary_eq_empty_iff`
-/

noncomputable section

open Set

namespace Canon

open FundamentalGroup

variable {M N P : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
  {y : N} {x : M} {z : P}

namespace InducesOnFundamentalGroup

/-- A map induces its own homomorphism. -/
theorem of_map (h : C(N, M)) (y : N) :
    InducesOnFundamentalGroup h (FundamentalGroup.map h y) :=
  ⟨Path.refl _, fun _ => (equivOfPath_refl _).symm⟩

/-- The identity induces the identity. -/
theorem id (y : N) :
    InducesOnFundamentalGroup (ContinuousMap.id N) (MonoidHom.id (FundamentalGroup N y)) :=
  ⟨Path.refl _, fun γ => ((equivOfPath_refl _).trans (fundamentalGroup_map_id γ)).symm⟩

/-- Composite maps induce the composite homomorphism. -/
theorem comp {f : C(P, N)} {h : C(N, M)} {φ : FundamentalGroup P z →* FundamentalGroup N y}
    {ψ : FundamentalGroup N y →* FundamentalGroup M x} (hψ : InducesOnFundamentalGroup h ψ)
    (hφ : InducesOnFundamentalGroup f φ) : InducesOnFundamentalGroup (h.comp f) (ψ.comp φ) := by
  obtain ⟨p, hp⟩ := hφ
  obtain ⟨q, hq⟩ := hψ
  refine ⟨(p.map h.continuous).trans q, fun γ => ?_⟩
  rw [MonoidHom.comp_apply, hq, hp, map_equivOfPath, equivOfPath_trans, fundamentalGroup_map_comp]

/-- Being induced depends only on the class up to inner automorphisms. -/
theorem conj {h : C(N, M)} {φ : FundamentalGroup N y →* FundamentalGroup M x}
    (hφ : InducesOnFundamentalGroup h φ) (g : FundamentalGroup M x) :
    InducesOnFundamentalGroup h ((MulAut.conj g).toMonoidHom.comp φ) := by
  obtain ⟨p, hp⟩ := hφ
  obtain ⟨l, rfl⟩ := exists_loop g
  refine ⟨p.trans l, fun γ => ?_⟩
  rw [MonoidHom.comp_apply, hp, equivOfPath_trans, equivOfPath_loop]
  rfl

/-- Two homomorphisms induced by one map differ by an inner automorphism. -/
theorem exists_conj {h : C(N, M)} {φ ψ : FundamentalGroup N y →* FundamentalGroup M x}
    (hφ : InducesOnFundamentalGroup h φ) (hψ : InducesOnFundamentalGroup h ψ) :
    ∃ g : FundamentalGroup M x, ψ = (MulAut.conj g).toMonoidHom.comp φ := by
  obtain ⟨p, hp⟩ := hφ
  obtain ⟨q, hq⟩ := hψ
  refine ⟨fromPath ⟦p.symm.trans q⟧, MonoidHom.ext fun γ => ?_⟩
  rw [hq, MonoidHom.comp_apply, hp]
  refine Eq.trans ?_ (equivOfPath_loop (p.symm.trans q) _)
  rw [equivOfPath_trans, equivOfPath_symm]
  simp

/-- Two maps that induce a common homomorphism induce the same homomorphisms. -/
theorem congr {h h' : C(N, M)} {φ ψ : FundamentalGroup N y →* FundamentalGroup M x}
    (hφ : InducesOnFundamentalGroup h φ) (hφ' : InducesOnFundamentalGroup h' φ)
    (hψ : InducesOnFundamentalGroup h' ψ) : InducesOnFundamentalGroup h ψ := by
  obtain ⟨g, rfl⟩ := hφ'.exists_conj hψ
  exact hφ.conj g

end InducesOnFundamentalGroup

namespace PreservesPeripheralStructure

variable {φ : FundamentalGroup N y ≃* FundamentalGroup M x}

/-- Preservation is kept under inversion. -/
theorem symm (h : PreservesPeripheralStructure φ) : PreservesPeripheralStructure φ.symm := by
  rw [PreservesPeripheralStructure] at h ⊢
  rw [← h, image_image]
  simp [image_image, Subgroup.map_map]

/-- Preservation composes. -/
theorem trans {ψ : FundamentalGroup P z ≃* FundamentalGroup N y}
    (hψ : PreservesPeripheralStructure ψ) (hφ : PreservesPeripheralStructure φ) :
    PreservesPeripheralStructure (ψ.trans φ) := by
  rw [PreservesPeripheralStructure] at hφ hψ ⊢
  rw [← hφ, ← hψ, image_image]
  refine image_congr fun C _ => ?_
  rw [image_image]
  refine image_congr fun S _ => ?_
  rw [Subgroup.map_map]
  rfl

/-- A homeomorphism of manifolds preserves the peripheral structure. -/
theorem of_homeomorph (h : N ≃ₜ M)
    (hφ : InducesOnFundamentalGroup (h : C(N, M)) φ.toMonoidHom) :
    PreservesPeripheralStructure φ := by
  obtain ⟨q, hq⟩ := hφ
  have hmem : ∀ b : N, b ∈ manifoldBoundary 3 N ↔ h b ∈ manifoldBoundary 3 M := fun b => by
    rw [← image_manifoldBoundary h, h.injective.mem_set_image]
  let hb : manifoldBoundary 3 N ≃ₜ manifoldBoundary 3 M := h.subtype hmem
  have hcl : ∀ b, Subgroup.map φ.toMonoidHom '' peripheralClass y b =
      peripheralClass x (hb b) := by
    intro b
    have key : ∀ (p : Path (b : N) y) (a : FundamentalGroup (manifoldBoundary 3 N) b),
        φ (fundamentalGroupMulEquivOfPath p
          (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ b a)) =
        fundamentalGroupMulEquivOfPath ((p.map h.continuous).trans q)
          (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ (hb b)
            (FundamentalGroup.map (hb : C(manifoldBoundary 3 N, manifoldBoundary 3 M)) b a)) := by
      intro p a
      rw [← MulEquiv.coe_toMonoidHom φ, hq]
      refine (congrArg (fundamentalGroupMulEquivOfPath q)
        (map_equivOfPath (h : C(N, M)) p _)).trans ?_
      refine (equivOfPath_trans (p.map h.continuous) q _).symm.trans
        (congrArg (fundamentalGroupMulEquivOfPath ((p.map h.continuous).trans q)) ?_)
      induction a using Quotient.inductionOn with | _ l
      rfl
    have hsurj : Function.Surjective
        (FundamentalGroup.map (hb : C(manifoldBoundary 3 N, manifoldBoundary 3 M)) b) := by
      intro a
      induction a using Quotient.inductionOn with | _ l
      refine ⟨fromPath ⟦((l.map hb.symm.continuous).cast (hb.symm_apply_apply b).symm
        (hb.symm_apply_apply b).symm)⟧, ?_⟩
      exact congrArg (Quotient.mk _) (Path.ext (funext fun t => hb.apply_symm_apply (l t)))
    have hS : ∀ p : Path (b : N) y, Subgroup.map φ.toMonoidHom
        ((FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ :
          C(manifoldBoundary 3 N, N)) b).range.map (fundamentalGroupMulEquivOfPath p).toMonoidHom) =
        ((FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ :
          C(manifoldBoundary 3 M, M)) (hb b)).range.map
            (fundamentalGroupMulEquivOfPath ((p.map h.continuous).trans q)).toMonoidHom) := by
      intro p
      ext z
      constructor
      · rintro ⟨_, ⟨_, ⟨a, rfl⟩, rfl⟩, rfl⟩
        exact ⟨_, ⟨_, rfl⟩, (key p a).symm⟩
      · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
        obtain ⟨a, rfl⟩ := hsurj a
        exact ⟨_, ⟨_, ⟨a, rfl⟩, rfl⟩, key p a⟩
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
      exact ⟨_, (hS p).symm⟩
    · rintro _ ⟨r, rfl⟩
      let p : Path (b : N) y := ((r.trans q.symm).map h.symm.continuous).cast
        (h.symm_apply_apply (b : N)).symm (h.symm_apply_apply y).symm
      refine ⟨_, ⟨p, rfl⟩, (hS p).trans ?_⟩
      refine congrArg (fun f => Subgroup.map f _) (MonoidHom.ext fun a => ?_)
      have hp : p.map h.continuous = r.trans q.symm :=
        Path.ext (funext fun t => h.apply_symm_apply _)
      show fundamentalGroupMulEquivOfPath ((p.map h.continuous).trans q) a =
        fundamentalGroupMulEquivOfPath r a
      rw [hp]
      refine (equivOfPath_trans (r.trans q.symm) q a).trans ?_
      refine (congrArg (fundamentalGroupMulEquivOfPath q)
        ((equivOfPath_trans r q.symm a).trans (equivOfPath_symm q _))).trans ?_
      exact MulEquiv.apply_symm_apply _ _
  have hj : ∀ b : manifoldBoundary 3 N, Joined (b : N) y → Joined ((hb b : M)) x := fun b ⟨p⟩ =>
    ⟨(p.map h.continuous).trans q⟩
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨b, hbj, rfl⟩, rfl⟩
    exact ⟨hb b, hj b hbj, hcl b⟩
  · rintro _ ⟨c, ⟨r⟩, rfl⟩
    obtain ⟨b, rfl⟩ := hb.surjective c
    refine ⟨_, ⟨b, ⟨((r.trans q.symm).map h.symm.continuous).cast
      (h.symm_apply_apply (b : N)).symm (h.symm_apply_apply y).symm⟩, rfl⟩, hcl b⟩

/-- Path connected spaces whose structures correspond have boundary together. -/
theorem manifoldBoundary_eq_empty_iff [PathConnectedSpace N] [PathConnectedSpace M]
    (h : PreservesPeripheralStructure φ) :
    manifoldBoundary 3 N = ∅ ↔ manifoldBoundary 3 M = ∅ := by
  simp only [← not_nonempty_iff_eq_empty, not_iff_not]
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨c, -, -⟩ := h.le ⟨_, ⟨⟨b, hb⟩, PathConnectedSpace.joined _ _, rfl⟩, rfl⟩
    exact ⟨c, c.2⟩
  · rintro ⟨b, hb⟩
    obtain ⟨_, ⟨c, -, -⟩, -⟩ := h.ge ⟨⟨b, hb⟩, PathConnectedSpace.joined _ _, rfl⟩
    exact ⟨c, c.2⟩

end PreservesPeripheralStructure

end Canon

end
