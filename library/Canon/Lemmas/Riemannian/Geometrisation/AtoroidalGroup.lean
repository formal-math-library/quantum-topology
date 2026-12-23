/-
Torsion-free groups without free abelian subgroups of rank two.
-/
import Mathlib.GroupTheory.Schreier
import Mathlib.GroupTheory.Transfer
import Mathlib.GroupTheory.Abelianization.Finite
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Torsion-free groups without `ℤ²`

The fundamental group of an atoroidal aspherical manifold is torsion-free and has no subgroup
isomorphic to `ℤ²`. In such a group every finitely generated virtually abelian subgroup is cyclic.
The covering argument for collapsed metrics uses this for the images of small open sets.
Torsion-free means that only the identity has finite order; roots need not be unique.

## Main results

* `Geometrisation.isCyclic_of_finiteIndex_of_isCyclic`: torsion-free virtually cyclic is cyclic.
* `Geometrisation.isCyclic_of_virtuallyAbelian`: without `ℤ²`, virtually abelian is cyclic.
-/

open Function

namespace Geometrisation

variable {G : Type*} [Group G]

/-- In a group without torsion no element other than one has a non-zero power one. -/
theorem eq_one_of_zpow (htf : ∀ g : G, IsOfFinOrder g → g = 1) {g : G} {k : ℤ} (hk : k ≠ 0)
    (h : g ^ k = 1) : g = 1 :=
  htf g (isOfFinOrder_iff_zpow_eq_one.2 ⟨k, hk, h⟩)

/-- Without torsion the powers of an element other than one are distinct. -/
theorem zpow_injective (htf : ∀ g : G, IsOfFinOrder g → g = 1) {g : G} (hg : g ≠ 1) :
    Injective fun n : ℤ => g ^ n :=
  injective_zpow_iff_not_isOfFinOrder.2 fun h => hg (htf g h)

/-- A subgroup of a group without torsion has none. -/
theorem subgroup_htf (htf : ∀ g : G, IsOfFinOrder g → g = 1) (H : Subgroup G) (g : H)
    (hg : IsOfFinOrder g) : g = 1 :=
  Subtype.ext (htf g (H.subtype.isOfFinOrder hg))

/-- A torsion-free group with a cyclic central subgroup of finite index is cyclic. -/
theorem isCyclic_of_le_center (htf : ∀ g : G, IsOfFinOrder g → g = 1) (Z : Subgroup G) [Z.FiniteIndex] [IsCyclic Z]
    (hZ : Z ≤ Subgroup.center G) : IsCyclic G := by
  have : (Subgroup.center G).FiniteIndex := Subgroup.finiteIndex_of_le hZ
  have hinj : Injective (MonoidHom.transferCenterPow G) :=
    (injective_iff_map_eq_one _).2 fun a h => by
      have h' := congrArg Subtype.val h
      simp only [MonoidHom.transferCenterPow_apply, Subgroup.coe_one] at h'
      exact htf a (isOfFinOrder_iff_pow_eq_one.2
        ⟨_, Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero, h'⟩)
  have hcomm : ∀ a b : G, a * b = b * a := fun a b => hinj <| by
    rw [map_mul, map_mul]
    exact Subtype.ext (Subgroup.mem_center_iff.1 (MonoidHom.transferCenterPow G b).2 _)
  have : Z.Normal := ⟨fun n hn g => by rwa [hcomm g n, mul_inv_cancel_right]⟩
  let φ : G →* Z :=
    { toFun := fun g => ⟨g ^ Z.index, Z.pow_index_mem g⟩
      map_one' := Subtype.ext (one_pow _)
      map_mul' := fun a b => Subtype.ext ((Commute.mul_pow (hcomm a b) _)) }
  exact isCyclic_of_injective φ ((injective_iff_map_eq_one φ).2 fun a h =>
    htf a (isOfFinOrder_iff_pow_eq_one.2 ⟨_, Nat.pos_of_ne_zero
      Subgroup.FiniteIndex.index_ne_zero, congrArg Subtype.val h⟩))

/-- A torsion-free group with a normal infinite cyclic subgroup of finite index is cyclic. -/
theorem isCyclic_of_normal (htf : ∀ g : G, IsOfFinOrder g → g = 1) (Z : Subgroup G) [Z.FiniteIndex] [IsCyclic Z]
    [Z.Normal] : IsCyclic G := by
  obtain ⟨z, hz⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq_top Z).1 inferInstance
  by_cases hz1 : z = 1
  · have : Z ≤ Subgroup.center G := by rw [← hz, hz1, Subgroup.zpowers_one_eq_bot]; exact bot_le
    exact isCyclic_of_le_center htf Z this
  have hpow : ∀ g : G, g * z * g⁻¹ = z ∨ g * z * g⁻¹ = z⁻¹ := fun g => by
    have hmem : ∀ g : G, ∃ k : ℤ, z ^ k = g * z * g⁻¹ := fun g => Subgroup.mem_zpowers_iff.1
      (hz ▸ Subgroup.Normal.conj_mem inferInstance _ (hz ▸ Subgroup.mem_zpowers z) g)
    obtain ⟨k, hk⟩ := hmem g
    obtain ⟨l, hl⟩ := hmem g⁻¹
    have : z ^ (k * l) = z ^ (1 : ℤ) := by
      rw [zpow_mul, hk, conj_zpow, hl]
      group
    rcases Int.eq_one_or_neg_one_of_mul_eq_one (zpow_injective htf hz1 this) with rfl | rfl
    · exact Or.inl (by rw [← hk, zpow_one])
    · exact Or.inr (by rw [← hk, zpow_neg_one])
  let C : Subgroup G := Subgroup.centralizer {z}
  have hZC : Z ≤ C := by
    rw [← hz, Subgroup.zpowers_le]
    exact Subgroup.mem_centralizer_singleton_iff.2 rfl
  have : C.FiniteIndex := Subgroup.finiteIndex_of_le hZC
  have : (Z.subgroupOf C).FiniteIndex := inferInstance
  have : IsCyclic (Z.subgroupOf C) :=
    isCyclic_of_injective (Subgroup.subgroupOfEquivOfLe hZC).toMonoidHom
      (Subgroup.subgroupOfEquivOfLe hZC).injective
  have hC : IsCyclic C := isCyclic_of_le_center (subgroup_htf htf C) (Z.subgroupOf C) fun c hc => by
    rw [Subgroup.mem_subgroupOf, ← hz, Subgroup.mem_zpowers_iff] at hc
    obtain ⟨k, hk⟩ := hc
    refine Subgroup.mem_center_iff.2 fun d => Subtype.ext ?_
    rw [Subgroup.coe_mul, Subgroup.coe_mul, ← hk]
    have hd : Commute (d : G) z :=
      (Subgroup.mem_centralizer_singleton_iff.1 d.2 :)
    exact hd.zpow_right k
  suffices hall : ∀ g : G, g ∈ C by
    exact isCyclic_of_injective ((MonoidHom.id G).codRestrict C hall)
      fun a b h => congrArg Subtype.val h
  by_contra! hne
  obtain ⟨t, ht⟩ := hne
  have hconj : t * z * t⁻¹ = z⁻¹ := (hpow t).resolve_left fun h => ht <|
    Subgroup.mem_centralizer_singleton_iff.2 <| by
      rw [← mul_inv_eq_iff_eq_mul]; exact h
  obtain ⟨c, hc⟩ := hC.exists_generator
  have hz0 : z ∈ C := hZC (hz ▸ Subgroup.mem_zpowers z)
  obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.1 (hc ⟨z, hz0⟩)
  have ha' : (c : G) ^ a = z := congrArg Subtype.val ha
  have hcinv : t * (c : G) * t⁻¹ = (c : G)⁻¹ := by
    have ha0 : a ≠ 0 := fun h => hz1 (by rw [← ha', h, zpow_zero])
    have hmem : t * (c : G) * t⁻¹ ∈ C := Subgroup.mem_centralizer_singleton_iff.2 <| by
      have h1 : t * z⁻¹ * t⁻¹ = z := by
        rw [← conj_inv, hconj, inv_inv]
      have hcz : Commute (c : G) z⁻¹ :=
        (show Commute (c : G) z from (Subgroup.mem_centralizer_singleton_iff.1 c.2 :)).inv_right
      calc t * (c : G) * t⁻¹ * z = t * (c * z⁻¹) * t⁻¹ := by
            nth_rewrite 1 [← h1]; group
        _ = t * (z⁻¹ * c) * t⁻¹ := by rw [hcz.eq]
        _ = z * (t * (c : G) * t⁻¹) := by
            nth_rewrite 2 [← h1]; group
    obtain ⟨e, he⟩ := Subgroup.mem_zpowers_iff.1 (hc ⟨_, hmem⟩)
    have he' : (c : G) ^ e = t * (c : G) * t⁻¹ := congrArg Subtype.val he
    refine eq_of_mul_inv_eq_one (eq_one_of_zpow htf ha0 ?_)
    rw [inv_inv, Commute.mul_zpow (by rw [← he']; exact (Commute.refl _).zpow_left e), conj_zpow,
      ha', hconj, inv_mul_cancel]
  have ht2 : t * t ∈ C := Subgroup.mem_centralizer_singleton_iff.2 <| by
    have h1 : t * z = z⁻¹ * t := mul_inv_eq_iff_eq_mul.1 hconj
    have h2 : t * z⁻¹ = z * t := by
      calc t * z⁻¹ = z * (z⁻¹ * t) * z⁻¹ := by group
        _ = z * t := by rw [← h1]; group
    rw [mul_assoc, h1, ← mul_assoc, h2, mul_assoc]
  obtain ⟨b, hb⟩ := Subgroup.mem_zpowers_iff.1 (hc ⟨t * t, ht2⟩)
  have hb' : (c : G) ^ b = t * t := congrArg Subtype.val hb
  have h4 : t * t = (t * t)⁻¹ := by
    have := congrArg (fun x => x ^ b) hcinv
    simp only [conj_zpow, inv_zpow, hb'] at this
    rw [← this]
    group
  have : t ^ 4 = (1 : G) ^ 4 := by
    rw [one_pow, show t ^ 4 = t * t * (t * t) by simp only [pow_succ, pow_zero, one_mul, mul_assoc]]
    nth_rewrite 2 [h4]
    exact mul_inv_cancel _
  exact ht (by rw [htf t (isOfFinOrder_iff_pow_eq_one.2 ⟨4, by norm_num, this.trans (one_pow 4)⟩)]; exact one_mem C)

/-- A torsion-free group with a cyclic subgroup of finite index is cyclic. -/
theorem isCyclic_of_finiteIndex_of_isCyclic (htf : ∀ g : G, IsOfFinOrder g → g = 1) (Z : Subgroup G) [Z.FiniteIndex]
    [IsCyclic Z] : IsCyclic G := by
  have : IsCyclic Z.normalCore := isCyclic_of_injective (Subgroup.inclusion Z.normalCore_le)
    (Subgroup.inclusion_injective _)
  exact isCyclic_of_normal htf Z.normalCore

/-- A finitely generated torsion-free abelian group without `ℤ²` is cyclic. -/
theorem isCyclic_of_commGroup {A : Type*} [CommGroup A] [IsMulTorsionFree A] [Group.FG A]
    (h : ∀ f : Multiplicative (ℤ × ℤ) →* A, ¬ Injective f) : IsCyclic A := by
  have : Module.Finite ℤ (Additive A) :=
    Module.Finite.iff_addGroup_fg.2 inferInstance
  have : Module.Free ℤ (Additive A) := Module.free_of_finite_type_torsion_free'
  let b := Module.Free.chooseBasis ℤ (Additive A)
  have hsub : Subsingleton (Module.Free.ChooseBasisIndex ℤ (Additive A)) := by
    refine ⟨fun i j => by_contra fun hij => ?_⟩
    let L : ℤ × ℤ →+ Additive A :=
      { toFun := fun p => p.1 • b i + p.2 • b j
        map_zero' := by simp
        map_add' := fun p q => by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel }
    refine h (AddMonoidHom.toMultiplicativeLeft L) ?_
    have hL : Injective L := (injective_iff_map_eq_zero L).2 fun p hp => by
      have hp' : p.1 • b i + p.2 • b j = 0 := hp
      have h1 := congrArg (fun v => b.repr v i) hp'
      have h2 := congrArg (fun v => b.repr v j) hp'
      simp [hij, Ne.symm hij] at h1 h2
      exact Prod.ext h1 h2
    exact fun x y hxy => Multiplicative.toAdd.injective (hL (Additive.toMul.injective hxy))
  rcases isEmpty_or_nonempty (Module.Free.ChooseBasisIndex ℤ (Additive A)) with he | ⟨⟨i⟩⟩
  · have : Subsingleton (Additive A) := b.repr.toEquiv.subsingleton
    have : Subsingleton A := Additive.ofMul.subsingleton
    infer_instance
  · refine ⟨(b i).toMul, fun a => Subgroup.mem_zpowers_iff.2 ⟨b.repr (Additive.ofMul a) i, ?_⟩⟩
    have hu : Unique (Module.Free.ChooseBasisIndex ℤ (Additive A)) :=
      { default := i, uniq := fun j => Subsingleton.elim j i }
    have := b.sum_repr (Additive.ofMul a)
    rw [Fintype.sum_unique] at this
    rw [show (default : Module.Free.ChooseBasisIndex ℤ (Additive A)) = i from hu.uniq _ ▸ rfl] at this
    exact congrArg Additive.toMul this

/-- A finitely generated torsion-free group that is virtually abelian and has no `ℤ²` is
cyclic. -/
theorem isCyclic_of_virtuallyAbelian [Group.FG G] (htf : ∀ g : G, IsOfFinOrder g → g = 1)
    (h : ∀ f : Multiplicative (ℤ × ℤ) →* G, ¬ Injective f) (A : Subgroup G) [A.FiniteIndex]
    [IsMulCommutative A] : IsCyclic G := by
  have : Group.FG A := Subgroup.fg_of_index_ne_zero A
  have : IsCyclic A := by
    let : CommGroup A := { mul_comm := fun a b => mul_comm' a b }
    have : IsMulTorsionFree A := isMulTorsionFree_iff_not_isOfFinOrder.2 fun a ha h =>
      ha (subgroup_htf htf A a h)
    exact isCyclic_of_commGroup fun f hf => h (A.subtype.comp f) (A.subtype_injective.comp hf)
  exact isCyclic_of_finiteIndex_of_isCyclic htf A

end Geometrisation
