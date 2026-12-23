/-
Subgroups of finite index in the kernel of a character onto the integers.
-/
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Index

/-!
# Subgroups of finite index in the kernel of a character

Let a group have a character onto `ℤ` with finitely generated kernel.  A subgroup of finite index
of the kernel contains, with finite index, the kernel of the character restricted to a subgroup of
finite index of the group: intersect the kernels of the finitely many actions of the kernel on as
many points as the index, and adjoin an element of value one.

## Main results

* `LowDimensionalTopology.finiteIndex_of_relIndex_ker`
* `LowDimensionalTopology.exists_normal_le_of_relIndex_ker`
* `LowDimensionalTopology.exists_ker_le_of_relIndex_ker`
-/

namespace LowDimensionalTopology

variable {K : Type*} [Group K] {χ : K →* Multiplicative ℤ}

/-- A nontrivial subgroup of the infinite cyclic group has finite index. -/
theorem finiteIndex_zpowers_of_ne_one {x : Multiplicative ℤ} (hx : x ≠ 1) :
    (Subgroup.zpowers x).FiniteIndex := by
  refine ⟨?_⟩
  have h : (Subgroup.zpowers x).index = (AddSubgroup.zmultiples x.toAdd).index := rfl
  rw [h, Int.index_zmultiples, Int.natAbs_ne_zero]
  exact fun h0 => hx (Multiplicative.toAdd.injective (by simpa using h0))

/-- A subgroup that meets the kernel with finite index and has nonzero values has finite
index. -/
theorem finiteIndex_of_relIndex_ker {H : Subgroup K} {t : K} (ht : t ∈ H) (hχt : χ t ≠ 1)
    (hidx : H.relIndex χ.ker ≠ 0) : H.FiniteIndex := by
  have := finiteIndex_zpowers_of_ne_one hχt
  have hmap : (H.map χ).FiniteIndex :=
    Subgroup.finiteIndex_of_le (Subgroup.zpowers_le.2 (Subgroup.mem_map_of_mem χ ht))
  have hsup : (H ⊔ χ.ker).index ≠ 0 := by
    rw [← Subgroup.comap_map_eq, Subgroup.index_comap]
    exact (Subgroup.isFiniteRelIndex_of_finiteIndex (H := H.map χ) (K := χ.range)).relIndex_ne_zero
  have : (H.subgroupOf χ.ker).FiniteIndex := ⟨hidx⟩
  have hrel : H.relIndex (H ⊔ χ.ker) ≠ 0 := by
    let f : χ.ker ⧸ H.subgroupOf χ.ker → ↥(H ⊔ χ.ker) ⧸ H.subgroupOf (H ⊔ χ.ker) :=
      Quotient.map' (Subgroup.inclusion le_sup_right) fun a b hab => by
        rw [QuotientGroup.leftRel_apply] at hab ⊢
        exact hab
    have hf : Function.Surjective f := by
      intro q
      obtain ⟨⟨y, hy⟩, rfl⟩ := QuotientGroup.mk_surjective q
      rw [sup_comm] at hy
      obtain ⟨n, hn, h, hh, rfl⟩ := Subgroup.mem_sup_of_normal_left.1 hy
      refine ⟨QuotientGroup.mk ⟨n, hn⟩, QuotientGroup.eq.2 ?_⟩
      simpa [Subgroup.mem_subgroupOf] using hh
    have := Finite.of_surjective f hf
    exact (Subgroup.finiteIndex_of_finite_quotient (H := H.subgroupOf (H ⊔ χ.ker))).index_ne_zero
  refine ⟨?_⟩
  rw [← Subgroup.relIndex_mul_index (le_sup_left : H ≤ H ⊔ χ.ker)]
  exact mul_ne_zero hrel hsup

/-- A subgroup of finite index of a finitely generated kernel contains a normal subgroup of the
group of finite index in that kernel. -/
theorem exists_normal_le_of_relIndex_ker (hfg : χ.ker.FG) {H : Subgroup K}
    (hidx : H.relIndex χ.ker ≠ 0) :
    ∃ N : Subgroup K, N.Normal ∧ N ≤ H ∧ N ≤ χ.ker ∧ N.relIndex χ.ker ≠ 0 := by
  classical
  set L := H.subgroupOf χ.ker
  have : L.FiniteIndex := ⟨hidx⟩
  have : Group.FG χ.ker := (Group.fg_iff_subgroup_fg _).2 hfg
  obtain ⟨F, hF, hFfin⟩ := Group.fg_iff.1 ‹Group.FG χ.ker›
  let n := Nat.card (χ.ker ⧸ L)
  have : Finite F := hFfin.to_subtype
  have : Finite (χ.ker →* Equiv.Perm (Fin n)) :=
    Finite.of_injective (fun ρ (x : F) => ρ x.1) fun ρ σ h =>
      MonoidHom.eq_of_eqOn_dense hF fun x hx => congrFun h ⟨x, hx⟩
  let C : Subgroup χ.ker := ⨅ ρ : χ.ker →* Equiv.Perm (Fin n), ρ.ker
  have hC : C.FiniteIndex := Subgroup.finiteIndex_iInf fun ρ => inferInstance
  have hCL : C ≤ L := by
    let e : Equiv.Perm (χ.ker ⧸ L) ≃* Equiv.Perm (Fin n) := (Finite.equivFin _).permCongrHom
    refine le_trans ?_ (Subgroup.normalCore_le L)
    refine (iInf_le _ (e.toMonoidHom.comp (MulAction.toPermHom χ.ker (χ.ker ⧸ L)))).trans
      (le_of_eq ?_)
    rw [Subgroup.normalCore_eq_ker]
    ext x
    exact e.map_eq_one_iff
  refine ⟨C.map χ.ker.subtype, ⟨?_⟩, ?_, Subgroup.map_subtype_le C, ?_⟩
  · rintro _ ⟨c, hc, rfl⟩ g
    let a : χ.ker →* χ.ker := (MulAut.conjNormal g).toMonoidHom
    refine ⟨a c, Subgroup.mem_iInf.2 fun ρ => Subgroup.mem_iInf.1 hc (ρ.comp a), rfl⟩
  · exact (Subgroup.map_mono hCL).trans (Subgroup.map_comap_le _ H)
  · rw [Subgroup.relIndex, ← Subgroup.comap_subtype,
      Subgroup.comap_map_eq_self_of_injective χ.ker.subtype_injective]
    exact hC.index_ne_zero

/-- A subgroup of finite index of the finitely generated kernel of a character onto `ℤ` contains
with finite index the kernel of a character of a subgroup of finite index of the group. -/
theorem exists_ker_le_of_relIndex_ker (hχ : Function.Surjective χ) (hfg : χ.ker.FG)
    {H : Subgroup K} (hle : H ≤ χ.ker) (hidx : H.relIndex χ.ker ≠ 0) :
    ∃ (J : Subgroup K) (f : J →* Multiplicative ℤ), J.FiniteIndex ∧
      f.ker.map J.subtype ≤ H ∧ (f.ker.map J.subtype).IsFiniteRelIndex H := by
  obtain ⟨N, hN, hNH, hNker, hNidx⟩ := exists_normal_le_of_relIndex_ker hfg hidx
  obtain ⟨t, ht⟩ := hχ (Multiplicative.ofAdd 1)
  have hχt : χ t ≠ 1 := by rw [ht]; decide
  set J := N ⊔ Subgroup.zpowers t
  have hker : (χ.comp J.subtype).ker.map J.subtype = N := by
    refine le_antisymm ?_ fun x hx => ⟨⟨x, le_sup_left (a := N) hx⟩, hNker hx, rfl⟩
    rintro _ ⟨⟨x, hx⟩, hxker, rfl⟩
    obtain ⟨s, hs, _, ⟨m, rfl⟩, rfl⟩ := Subgroup.mem_sup_of_normal_left.1 hx
    have h1 : χ (s * t ^ m) = 1 := hxker
    rw [map_mul, show χ s = 1 from hNker hs, one_mul, map_zpow, ht, ← ofAdd_zsmul] at h1
    have hm : m = 0 := by simpa using h1
    simpa [hm] using hs
  refine ⟨J, χ.comp J.subtype, ?_, ?_, ⟨?_⟩⟩
  · refine finiteIndex_of_relIndex_ker (χ := χ) (Subgroup.mem_sup_right (Subgroup.mem_zpowers t))
      hχt fun h0 => hNidx (Nat.eq_zero_of_zero_dvd ?_)
    rw [← h0]
    exact Subgroup.relIndex_dvd_of_le_left _ le_sup_left
  · rw [hker]
    exact hNH
  · rw [hker]
    exact fun h0 => hNidx (Nat.eq_zero_of_zero_dvd (h0 ▸
      (Dvd.intro _ (Subgroup.relIndex_mul_relIndex N H χ.ker hNH hle) :
        N.relIndex H ∣ N.relIndex χ.ker)))

end LowDimensionalTopology
