import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootLegs.Beads
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootLegs.Project

/-!
# Merging legs keeps the tensor powers of the core subalgebra

## Main statements

* `Canon.FormalQuantumGroup.IsStandardData.rootMerge_mem_coreTensorPower`: the stability.
-/

open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup.IsStandardData

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [CommRing k] [Algebra ℚ k]
  {D : CartanDatum I} {d : I → kˣ} {w : List I} (h : IsStandardData D d w) {N : ℕ}

/-- Merging two legs keeps a tensor power of the core subalgebra, if that is closed under
products. -/
theorem rootMerge_mem_coreTensorPower (h1 : (1 : RootPower D.a d 1) ∈ coreTensorPower D d w h 1)
    (hmul : ∀ x ∈ coreTensorPower D d w h 1, ∀ y ∈ coreTensorPower D d w h 1,
      x * y ∈ coreTensorPower D d w h 1)
    {p q : Fin N} (hpq : p ≠ q) {x : RootPower D.a d N} (hx : x ∈ coreTensorPower D d w h N) :
    rootMerge D.a d p q x ∈ coreTensorPower D d w h N := by
  refine h.map_mem_coreTensorPower
    { toFun := rootMerge D.a d p q, map_add' := map_add _, map_smul' := rootMerge_smul hpq }
    (fun J ↦ ?_) hx
  set g : Fin N → RootPower D.a d N := fun i ↦
    rootPlace D.a d (singleLeg i) (coreTensorBasis D d w h fun _ : Fin 1 ↦ J i) with hg
  change rootMerge D.a d p q (coreTensorBasis D d w h J) ∈ _
  rw [h.coreTensorBasis_eq_prod, List.ofFn_eq_map]
  have hgmem : ∀ i, g i ∈ coreTensorPower D d w h N := fun i ↦
    h.singleLeg_mem h1 _ (h.coreTensorBasis_mem_coreTensorPower _)
  have hleg : ∀ (i : Fin N) (z : RootPower D.a d 1),
      rootPlace D.a d (singleLeg i) z ∈ legSupp D.a d {i} := fun i z ↦
    legSupp_mono (fun j hj ↦ by
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hj
      exact Finset.mem_singleton_self i) (rootPlace_mem_legSupp _ z)
  have hfix : ∀ L : List (Fin N), q ∉ L →
      (L.map g).prod ∈ legSupp D.a d (Finset.univ.erase q) ∧
        rootMerge D.a d p q (L.map g).prod = (L.map g).prod := fun L hL ↦ by
    have hm : (L.map g).prod ∈ legSupp D.a d (Finset.univ.erase q) :=
      list_prod_mem fun z hz ↦ by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hz
        exact legSupp_mono (by simp [show i ≠ q from fun e ↦ hL (e ▸ hi)]) (hleg i _)
    exact ⟨hm, by simpa [rootMerge_one] using rootMerge_mul_left 1 hpq hm (by simp)⟩
  have hprod : ∀ L : List (Fin N), (L.map g).prod ∈ coreTensorPower D d w h N := fun L ↦
    h.list_prod_mem_coreTensorPower h1 hmul fun z hz ↦ by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hz
      exact hgmem i
  obtain ⟨A, B, hAB⟩ := List.append_of_mem (List.mem_finRange q)
  have hnd : (A ++ q :: B).Nodup := hAB ▸ List.nodup_finRange N
  rw [List.nodup_middle, List.nodup_cons, List.mem_append, not_or] at hnd
  obtain ⟨⟨hA, hB⟩, -⟩ := hnd
  have hcomm : Commute (g q) (B.map g).prod :=
    commute_of_mem_legSupp (S := {q}) (T := Finset.univ.erase q) (by simp) (hleg q _) (hfix B hB).1
  have hY := hfix (A ++ B) (by simp [hA, hB])
  change rootMerge D.a d p q ((List.finRange N).map g).prod ∈ _
  rw [hAB, List.map_append, List.map_cons, List.prod_append, List.prod_cons, hcomm.eq, ← mul_assoc,
    ← List.prod_append, ← List.map_append,
    rootMerge_mul_right _ hpq (hleg q _) (by simp [hpq]), hY.2,
    rootMerge_rootPlace hpq (singleLeg q) (singleLeg p) (fun _ ↦ hpq.symm)
      (fun _ ↦ (if_pos rfl).symm)]
  exact h.mul_mem_coreTensorPower hmul (hprod _)
    (h.singleLeg_mem h1 p (h.coreTensorBasis_mem_coreTensorPower _))

end Canon.FormalQuantumGroup.IsStandardData

end
