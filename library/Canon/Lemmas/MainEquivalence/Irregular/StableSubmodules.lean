/-
Submodules of modules of translations that are stable under the group.
-/
import Canon.Lemmas.MainEquivalence.Irregular.TranslationModule

/-!
# Stable submodules of modules of translations

A submodule of a module of translations that is stable under the operators of the root datum is a
module of translations. A stable subspace generates such a submodule, and every module of
translations contains a singular vector.

## Main results

* `HopfAlgebra.TriangularFrame.IsTranslationModule.restrict`: stable submodules.
* `HopfAlgebra.TriangularFrame.IsTranslationModule.isStable_span`: generated submodules.
* `HopfAlgebra.TriangularFrame.IsTranslationModule.exists_isSingular`: singular vectors.
-/

noncomputable section

open scoped TensorProduct
open RootPairing

universe u

namespace HopfAlgebra.TriangularFrame.IsTranslationModule

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X ι Y : Type*} [AddCommGroup X] [Module.Free ℤ X] [AddCommGroup Y] {P : RootDatum ι X Y}
  {φ : H →ₐc[k] AddMonoidAlgebra k X} {b : P.Base} {F : TriangularFrame φ b}
  {D M : Type*} [Ring D] [Algebra k D] [AddCommGroup M] [Module k M] [Module (H ⊗[k] D) M]
  {ρ : Base.WeightRep k b M} (h : F.IsTranslationModule D ρ)

include h

/-- **A module of translations contains a singular vector.** -/
theorem exists_isSingular [Nontrivial M] : ∃ ν v, ρ.IsSingular ν v ∧ v ≠ 0 := by
  obtain ⟨μ, hμ⟩ : ∃ μ, ρ.wt μ ≠ ⊥ := by
    by_contra! hcon
    have h1 := ρ.iSup_wt
    simp only [hcon, iSup_bot] at h1
    exact bot_ne_top h1
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ
  classical
  have hN := h.nilpotent x
  obtain ⟨w, hw, hwx⟩ : ∃ w : List b.support, Nat.find hN ≤ w.length + 1 ∧
      (w.map ρ.e).prod x ≠ 0 := by
    by_contra! hcon
    refine Nat.find_min hN (m := Nat.find hN - 1) ?_ fun w hw => hcon w (by omega)
    refine Nat.sub_lt (Nat.pos_of_ne_zero fun h0 => hx0 ?_) one_pos
    simpa using Nat.find_spec hN [] (h0 ▸ le_rfl)
  obtain ⟨ν, hν⟩ : ∃ ν, (w.map ρ.e).prod x ∈ ρ.wt ν := by
    clear hw hwx
    induction w with
    | nil => exact ⟨μ, hx⟩
    | cons i w ih =>
      obtain ⟨ν, hν⟩ := ih
      exact ⟨_, ρ.e_mem i ν _ hν⟩
  exact ⟨ν, _, ⟨hν, fun i => Nat.find_spec hN (i :: w) hw⟩, hwx⟩

variable [IsScalarTower k (H ⊗[k] D) M]

/-- **Stable submodules** are modules of translations. -/
theorem restrict {N : Submodule (H ⊗[k] D) M} (hN : ρ.IsStable (N.restrictScalars k)) :
    F.IsTranslationModule D (M := N.restrictScalars k) (.restrict hN) where
  e_smul i a d m := Subtype.ext (h.e_smul i a d m)
  f_smul i a d m := Subtype.ext (h.f_smul i a d m)
  smul_mem d m ha hm := h.smul_mem d ha hm
  nilpotent m := by
    obtain ⟨N, hN⟩ := h.nilpotent m
    refine ⟨N, fun w hw => Subtype.ext (Eq.trans ?_ (hN w hw))⟩
    clear hw
    induction w with
    | nil => rfl
    | cons i w ih =>
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, Module.End.mul_apply,
        Module.End.mul_apply, ← ih]
      rfl

/-- **Stable subspaces** generate stable submodules. -/
theorem isStable_span {S : Submodule k M} (hS : ρ.IsStable S) :
    ρ.IsStable ((Submodule.span (H ⊗[k] D) (S : Set M)).restrictScalars k) := by
  set N := Submodule.span (H ⊗[k] D) (S : Set M)
  -- operators that are derivations along operators on functions
  have key {g : M →ₗ[k] M} {d : H → H} (hg : ∀ a (c : D) m, g ((a ⊗ₜ[k] c) • m) =
      (d a ⊗ₜ[k] c) • m + (a ⊗ₜ[k] c) • g m) (hgS : ∀ x ∈ S, g x ∈ S) (x) (hx : x ∈ N) :
      g x ∈ N := by
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span (hgS x hx)
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul t x hx' hx =>
      induction t using TensorProduct.induction_on with
      | zero => rw [zero_smul, map_zero]; exact zero_mem _
      | add s t hs ht => rw [add_smul, map_add]; exact add_mem hs ht
      | tmul a d => rw [hg]; exact add_mem (N.smul_mem _ hx') (N.smul_mem _ hx)
  refine ⟨fun x hx => ?_, fun i x hx => key (h.e_smul i) (hS.e_mem i) x hx,
    fun i x hx => key (h.f_smul i) (hS.f_mem i) x hx⟩
  replace hx : x ∈ N := hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    have h1 : S ≤ N.restrictScalars k := fun y hy => Submodule.subset_span hy
    exact (hS.le_iSup.trans (iSup_mono fun μ => inf_le_inf_right _ h1)) hx
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul t x hx' hx =>
    clear hx'
    induction t using TensorProduct.induction_on with
    | zero => rw [zero_smul]; exact zero_mem _
    | add s t hs ht => rw [add_smul]; exact add_mem hs ht
    | tmul a d =>
      have ha : a ∈ ⨆ χ, F.functionRep.wt χ := F.functionRep.iSup_wt ▸ Submodule.mem_top
      induction ha using Submodule.iSup_induction' with
      | mem χ a ha =>
        induction hx using Submodule.iSup_induction' with
        | mem ψ m hm =>
          exact Submodule.mem_iSup_of_mem (χ + ψ)
            ⟨N.smul_mem (a ⊗ₜ[k] d) hm.1, h.smul_mem d ha hm.2⟩
        | zero => rw [smul_zero]; exact zero_mem _
        | add m m' _ _ hm hm' => rw [smul_add]; exact add_mem hm hm'
      | zero => rw [TensorProduct.zero_tmul, zero_smul]; exact zero_mem _
      | add a a' _ _ ha ha' => rw [TensorProduct.add_tmul, add_smul]; exact add_mem ha ha'

end HopfAlgebra.TriangularFrame.IsTranslationModule
