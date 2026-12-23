/-
Sides read through a change of the group of the surface.
-/
import Canon.Lemmas.Manifold3.CyclicSurgery.Tower.Sides

/-!
# Sides read through a change of the group of the surface

The data of a band side or of a second side over a group `D'` of a surface give those over a
group `D` that maps to it, with the surface, the circles and the capping read through the map, the
group of the capped surface up to an isomorphism.

## Main results

* `Manifold3.CyclicSurgery.Tower.BandData.nonempty_comap`
* `Manifold3.CyclicSurgery.Tower.SideData.nonempty_comap`

This file contains lemmas and auxiliary definitions only.
-/

namespace Manifold3.CyclicSurgery.Tower

open Monoid

variable {D D' Γ K K' : Type} [Group D] [Group D'] [Group Γ] [Group K] [Group K'] {m : ℕ}
  {f : D →* Γ} {f' : D' →* Γ} {s s' : ℕ → Γ} {e : Fin m → D} {e' : Fin m → D'} {cap : D →* K}
  {cap' : D' →* K'} (φ : D →* D') (χ : K' ≃* K)

/-- **A band side read through a map to the group of its surface.** -/
theorem BandData.nonempty_comap (P : BandData f' s' e' cap') (hf : ∀ d, f' (φ d) = f d)
    (hs : ∀ j < m, s' j = s j) (he : ∀ j, e' j = φ (e j))
    (hcap : ∀ d, χ (cap' (φ d)) = cap d) (hφ : Function.Surjective φ) :
    Nonempty (BandData f s e cap) := by
  have hinj := injective_map_id (φ := χ.toMonoidHom) χ.bijective
  refine ⟨{
    B := P.B
    notComm := P.notComm
    U := P.U
    h := P.h
    injective_h := P.injective_h
    ip := P.ip.comp φ
    h_ip := fun d => (P.h_ip (φ d)).trans (hf d)
    str := P.str
    h_str := fun j hj => (P.h_str j hj).trans (hs j hj)
    proj := (Coprod.map χ.toMonoidHom (MonoidHom.id _)).comp P.proj
    proj_ip := fun d => by simp [P.proj_ip, hcap]
    proj_str := fun j hj => map_id_notMem_range χ.bijective (P.proj_str j hj)
    isFreeGroup_ker := by
      rw [MonoidHom.ker_comp_of_injective _ _ hinj]
      exact P.isFreeGroup_ker
    ker_le := by
      rw [MonoidHom.ker_comp_of_injective _ _ hinj]
      simpa [he] using P.ker_le
    sections := by simpa [he] using P.sections.comp_injective hinj
    surjective_proj := fun z => by
      obtain ⟨y, rfl⟩ := (MulEquiv.coprodCongr χ (MulEquiv.refl _)).surjective z
      obtain ⟨x, rfl⟩ := P.surjective_proj y
      exact ⟨x, rfl⟩
    surjective_cap := fun z => by
      obtain ⟨y, hy⟩ := P.surjective_cap (χ.symm z)
      obtain ⟨x, rfl⟩ := hφ y
      exact ⟨x, by rw [← hcap, hy, χ.apply_symm_apply]⟩
    tube := P.tube
    circle := P.circle
    proj_inl := fun z => congrArg (Coprod.map χ.toMonoidHom (MonoidHom.id _)) (P.proj_inl z)
    lift_tube := by simpa [he] using P.lift_tube
    lift_ne := fun j hj => by simpa [he] using P.lift_ne j hj
    isFreeGroup_ker_inl := by
      rw [MonoidHom.comp_assoc, MonoidHom.ker_comp_of_injective _ _ hinj]
      exact P.isFreeGroup_ker_inl
    ker_inl_le := by
      rw [MonoidHom.comp_assoc, MonoidHom.ker_comp_of_injective _ _ hinj]
      exact P.ker_inl_le }⟩

/-- **A second side read through a map to the group of its surface.** -/
theorem SideData.nonempty_comap (N : SideData f' s' e' cap') (hf : ∀ d, f' (φ d) = f d)
    (hs : ∀ j < m, s' j = s j) (he : ∀ j, e' j = φ (e j))
    (hcap : ∀ d, χ (cap' (φ d)) = cap d) : Nonempty (SideData f s e cap) := by
  refine ⟨{
    A := N.A
    A₀ := N.A₀
    isLocallyIndicable := N.isLocallyIndicable
    emb := N.emb.comp χ.symm.toMonoidHom
    injective_emb := N.injective_emb.comp χ.symm.injective
    pm := N.pm
    pm_f := fun d => by rw [← hf, N.pm_f, ← hcap]; simp
    α := N.α
    pm_str := fun j hj => by rw [← hs j hj, N.pm_str j hj]
    notMem := fun j hj ⟨x, hx⟩ => N.notMem j hj ⟨χ.symm x, hx⟩
    sections := by simpa [← hf, ← he] using N.sections
    ker_le := by simpa [← hf, ← he] using N.ker_le
    range_le := N.range_le }⟩

end Manifold3.CyclicSurgery.Tower
