/-
The groups of Seifert fibrations over spherical triangles.
-/
import Canon.Lemmas.NormalSurfaces.SeifertClass.OrbifoldFacts
import Canon.Lemmas.NormalSurfaces.SeifertClass.RelatorsData
import Canon.Lemmas.NormalSurfaces.SeifertClass.SphericalTriangles
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Transfer
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Seifert groups over the spherical triples

Over the sphere with cones of orders `2, 3, n`, `n = 3, 4, 5`, the orbifold group has no subgroup of
order nine, so in the finite group of the fibration all elements of order three are conjugate into
one cyclic subgroup. The number `b α₀ α₁ α₂ + Σ β_i α_j α_k` kills the abelianised group, so the
fibre, being central, has finite order.

## Main results

* `NormalSurfaces.SeifertClass.finite_orbifoldGroup_spherical`: the orbifold group.
* `NormalSurfaces.SeifertClass.map_zpow_sphereNumber`: the number kills abelian values.
* `NormalSurfaces.SeifertClass.finite_and_exists_conjugate_of_spherical`: finiteness and conjugacy.

This file contains lemmas and auxiliary definitions only.
-/

open Subgroup
open scoped Pointwise

namespace NormalSurfaces.SeifertClass

variable {α : Fin 3 → ℕ} {β : Fin 3 → ℤ} {b : ℤ}

variable (σ : Equiv.Perm (Fin 3)) {n : ℕ}

/-- The orders at a permuted spherical triple are at least two. -/
theorem two_le_of_triple (h0 : α (σ 0) = 2) (h1 : α (σ 1) = 3) (h2 : α (σ 2) = n)
    (hn : n = 3 ∨ n = 4 ∨ n = 5) (i : Fin 3) : 2 ≤ α i := by
  obtain ⟨k, rfl⟩ := σ.surjective i
  fin_cases k <;> dsimp only
  all_goals first
    | exact h0.ge
    | exact h1.ge.trans' (by omega)
    | exact h2.ge.trans' (by omega)

/-- **The spherical orbifold groups**: finite, of order not divisible by nine. -/
theorem finite_orbifoldGroup_spherical (h0 : α (σ 0) = 2) (h1 : α (σ 1) = 3) (h2 : α (σ 2) = n)
    (hn : n = 3 ∨ n = 4 ∨ n = 5) :
    Finite (OrbifoldGroup true 0 α) ∧ ¬ 9 ∣ Nat.card (OrbifoldGroup true 0 α) := by
  obtain ⟨hfin, hcard, -⟩ := sphericalTriangle_facts (α := α) hn (by
    rw [← Multiset.map_univ_val_equiv σ, Multiset.map_map]
    simp [Fin.univ_val_map, List.ofFn_succ, h0, h1, h2]
    rfl)
  refine ⟨hfin, ?_⟩
  rcases hn with rfl | rfl | rfl <;> omega

/-- The number that kills the abelianised group over three cones. -/
def sphereNumber (α : Fin 3 → ℕ) (β : Fin 3 → ℤ) (b : ℤ) : ℤ :=
  b * (α 0 * α 1 * α 2) + β 0 * (α 1 * α 2) + β 1 * (α 0 * α 2) + β 2 * (α 0 * α 1)

/-- The relation of a cone in the group. -/
theorem seifert_cone_rel (i : Fin 3) :
    (PresentedGroup.of (some (cone i)) : SeifertGroup true 0 α β b) ^ α i *
      PresentedGroup.of none ^ β i = 1 := by
  have e := PresentedGroup.one_of_mem (rels := seifertRels true 0 α β b)
    (Or.inr (Set.mem_insert_of_mem _ ⟨i, rfl⟩) :
      liftWord (coneWord true 0 α i) * fibreGen ^ β i ∈ seifertRels true 0 α β b)
  simpa [coneWord, liftWord, fibreGen, PresentedGroup.of] using e

/-- The relation of the base in the group. -/
theorem seifert_base_rel :
    (PresentedGroup.of (some (cone 0)) * PresentedGroup.of (some (cone 1)) *
      PresentedGroup.of (some (cone 2)) * PresentedGroup.of none ^ (-b) :
      SeifertGroup true 0 α β b) = 1 := by
  have e := PresentedGroup.one_of_mem (rels := seifertRels true 0 α β b)
    (Or.inr (Set.mem_insert _ _) :
      liftWord (baseWord true 0 3) * fibreGen ^ (-b) ∈ seifertRels true 0 α β b)
  simpa [baseWord, surfaceWord, List.finRange_succ, liftWord, fibreGen, PresentedGroup.of,
    mul_assoc] using e

/-- **The number kills every value in a commutative group.** -/
theorem map_zpow_sphereNumber {A : Type*} [CommGroup A] (f : SeifertGroup true 0 α β b →* A)
    (x : SeifertGroup true 0 α β b) : f x ^ sphereNumber α β b = 1 := by
  obtain ⟨k, hk'⟩ : ∃ k : Additive A, Additive.ofMul (f (PresentedGroup.of none)) = k := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : Fin 3 → Additive A,
      ∀ i, Additive.ofMul (f (PresentedGroup.of (some (cone i)))) = y i := ⟨_, fun _ => rfl⟩
  have he : ∀ i, (α i : ℤ) • y i + β i • k = 0 := fun i => by
    have := congrArg (Additive.ofMul ∘ f) (seifert_cone_rel (α := α) (β := β) (b := b) i)
    simpa [← hy, ← hk', ofMul_mul, ofMul_zpow, ofMul_pow] using this
  have hs : y 0 + y 1 + y 2 + (-b) • k = 0 := by
    have := congrArg (Additive.ofMul ∘ f) (seifert_base_rel (α := α) (β := β) (b := b))
    simpa [← hy, ← hk', ofMul_mul, ofMul_zpow] using this
  have e0 := he 0
  have e1 := he 1
  have e2 := he 2
  have hk : sphereNumber α β b • k = 0 := by
    simp only [sphereNumber]
    linear_combination (norm := module) ((α 1 : ℤ) * α 2) • e0 + ((α 0 : ℤ) * α 2) • e1 +
      ((α 0 : ℤ) * α 1) • e2 - ((α 0 : ℤ) * α 1 * α 2) • hs
  have hyi : ∀ i, sphereNumber α β b • y i = 0 := by
    intro i
    fin_cases i <;> simp only [sphereNumber, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · linear_combination (norm := module)
        (b * (α 1 * α 2) + β 1 * α 2 + β 2 * α 1) • e0 + (β 0 * (α 1 * α 2)) • hs -
        (β 0 * (α 2 : ℤ)) • e1 - (β 0 * (α 1 : ℤ)) • e2
    · linear_combination (norm := module)
        (b * (α 0 * α 2) + β 0 * α 2 + β 2 * α 0) • e1 + (β 1 * (α 0 * α 2)) • hs -
        (β 1 * (α 2 : ℤ)) • e0 - (β 1 * (α 0 : ℤ)) • e2
    · linear_combination (norm := module)
        (b * (α 0 * α 1) + β 0 * α 1 + β 1 * α 0) • e2 + (β 2 * (α 0 * α 1)) • hs -
        (β 2 * (α 1 : ℤ)) • e0 - (β 2 * (α 0 : ℤ)) • e1
  have hx : x ∈ closure (Set.range (PresentedGroup.of (rels := seifertRels true 0 α β b))) := by
    rw [PresentedGroup.closure_range_of]
    trivial
  induction hx using Subgroup.closure_induction with
  | mem z hz =>
    obtain ⟨_ | i | p, rfl⟩ := hz
    · exact Additive.ofMul.injective (by rw [ofMul_zpow, hk', hk, ofMul_one])
    · exact Additive.ofMul.injective (by rw [ofMul_zpow, hy, hyi, ofMul_one])
    · exact p.1.elim0
  | one => simp
  | mul u v _ _ hu hv => rw [map_mul, mul_zpow, hu, hv, mul_one]
  | inv u _ hu => rw [map_inv, inv_zpow, hu, inv_one]

/-- The fibre is central over a sphere. -/
theorem fibre_mem_center :
    (PresentedGroup.of none : SeifertGroup true 0 α β b) ∈ center (SeifertGroup true 0 α β b) := by
  refine mem_center_iff.2 fun x => ?_
  have hsign : orbifoldSign true 0 α = 1 := PresentedGroup.ext fun a => by
    obtain i | p := a
    · simp [orbifoldSign, baseSign]
    · exact p.1.elim0
  have e := conj_fibre (ε := true) (g := 0) (α := α) (β := β) (b := b) x
  rw [hsign, MonoidHom.one_apply, Units.val_one, zpow_one] at e
  exact mul_inv_eq_iff_eq_mul.1 e

/-- Over a finite orbifold group with nonzero number the group is finite. -/
theorem finite_seifertGroup [Finite (OrbifoldGroup true 0 α)] (hN : sphereNumber α β b ≠ 0) :
    Finite (SeifertGroup true 0 α β b) := by
  set P := SeifertGroup true 0 α β b
  set h : P := PresentedGroup.of none
  have hker : (toOrbifold true 0 α β b).ker.FiniteIndex := by
    have : Finite (toOrbifold true 0 α β b).range := inferInstance
    exact ⟨by rw [index_ker]; exact Nat.card_pos.ne'⟩
  have hle : (toOrbifold true 0 α β b).ker ≤ center P := by
    rw [ker_toOrbifold, zpowers_le]
    exact fibre_mem_center
  have : (center P).FiniteIndex := finiteIndex_of_le hle
  have hfin : IsOfFinOrder h := by
    let _ : CommGroup (center P) :=
      { (center P).toGroup with
        mul_comm := fun u v => Subtype.ext (mem_center_iff.1 v.2 u) }
    have e : MonoidHom.transferCenterPow P h ^ sphereNumber α β b = 1 :=
      map_zpow_sphereNumber (A := center P) (MonoidHom.transferCenterPow P) h
    have e' := congrArg Subtype.val e
    rw [SubgroupClass.coe_zpow, OneMemClass.coe_one,
      show (MonoidHom.transferCenterPow P h : P) = h ^ (center P).index from rfl] at e'
    rw [← zpow_natCast, ← zpow_mul] at e'
    exact isOfFinOrder_iff_zpow_eq_one.2 ⟨_, mul_ne_zero (Nat.cast_ne_zero.2
      FiniteIndex.index_ne_zero) hN, e'⟩
  have hfk : Finite (toOrbifold true 0 α β b).ker := by
    rw [ker_toOrbifold]
    exact hfin.finite_zpowers
  have : (toOrbifold true 0 α β b).ker.FiniteIndex := hker
  exact Finite.of_equiv _
    (groupEquivQuotientProdSubgroup (s := (toOrbifold true 0 α β b).ker)).symm


/-- **Finiteness and the elements of order three.** -/
theorem finite_and_exists_conjugate_of_spherical (h0 : α (σ 0) = 2) (h1 : α (σ 1) = 3)
    (h2 : α (σ 2) = n) (hn : n = 3 ∨ n = 4 ∨ n = 5) (hβ : IsCoprime (3 : ℤ) (β (σ 1)))
    (hN : sphereNumber α β b ≠ 0) :
    Finite (SeifertGroup true 0 α β b) ∧ ∃ g : SeifertGroup true 0 α β b, orderOf g = 3 ∧
      ∀ g', orderOf g' = 3 → ∃ c, c * g' * c⁻¹ ∈ zpowers g := by
  obtain ⟨hQ, hnine⟩ := finite_orbifoldGroup_spherical σ h0 h1 h2 hn
  have hP := finite_seifertGroup (β := β) (b := b) hN
  refine ⟨hP, ?_⟩
  set P := SeifertGroup true 0 α β b
  set π := toOrbifold true 0 α β b
  set h : P := PresentedGroup.of none
  set c : P := PresentedGroup.of (some (cone (σ 1)))
  have hcomm : Commute c h := mem_center_iff.1 fibre_mem_center c
  have hc3 : c ^ (3 : ℤ) * h ^ β (σ 1) = 1 := by
    have e := seifert_cone_rel (α := α) (β := β) (b := b) (σ 1)
    rwa [h1, ← zpow_natCast, Nat.cast_ofNat] at e
  have hc3' : c ^ (3 : ℤ) = h ^ (-β (σ 1)) := by
    rw [zpow_neg]; exact eq_inv_of_mul_eq_one_left hc3
  obtain ⟨s, t, hst⟩ := hβ
  set u : P := h ^ s * c ^ (-t)
  have hu3 : u ^ (3 : ℤ) = h := by
    calc u ^ (3 : ℤ) = (h ^ s) ^ (3 : ℤ) * (c ^ (-t)) ^ (3 : ℤ) :=
          (hcomm.symm.zpow_zpow s (-t)).mul_zpow 3
      _ = h ^ (s * 3) * (c ^ (3 : ℤ)) ^ (-t) := by rw [← zpow_mul, ← zpow_mul, ← zpow_mul,
          mul_comm (-t)]
      _ = h ^ (1 : ℤ) := by
          rw [hc3', ← zpow_mul, ← zpow_add]; congr 1; linear_combination hst
      _ = h := zpow_one h
  have hcu : u ^ (-β (σ 1)) = c := by
    calc u ^ (-β (σ 1)) = (h ^ s) ^ (-β (σ 1)) * (c ^ (-t)) ^ (-β (σ 1)) :=
          (hcomm.symm.zpow_zpow s (-t)).mul_zpow _
      _ = (h ^ (-β (σ 1))) ^ s * c ^ (t * β (σ 1)) := by
          rw [← zpow_mul, ← zpow_mul, ← zpow_mul, mul_comm s, neg_mul_neg]
      _ = c ^ (1 : ℤ) := by
          rw [← hc3', ← zpow_mul, ← zpow_add]; congr 1; linear_combination hst
      _ = c := zpow_one c
  have hhU : h ∈ zpowers u := ⟨3, hu3⟩
  have hcU : c ∈ zpowers u := ⟨_, hcu⟩
  have hπc : π c = PresentedGroup.of (cone (σ 1)) := PresentedGroup.toGroup.of _
  have hπo : orderOf (π c) = 3 := by
    rw [hπc, orderOf_orbifold_cone (ε := true) (g := 0) (two_le_of_triple σ h0 h1 h2 hn)
      (by simp) (fun _ _ => le_rfl), h1]
  obtain ⟨m, hm⟩ : 3 ∣ orderOf u := by
    refine hπo.symm.dvd.trans ?_
    rw [← hcu, map_zpow]
    exact (orderOf_dvd_of_mem_zpowers (zpow_mem (mem_zpowers _) _)).trans (orderOf_map_dvd π u)
  have hu0 : orderOf u ≠ 0 := (orderOf_pos u).ne'
  have hg : orderOf (u ^ m) = 3 := by
    rw [orderOf_pow_of_dvd (by rintro rfl; exact hu0 hm) ⟨3, by rw [hm, mul_comm]⟩,
      hm, Nat.mul_div_left _ (Nat.pos_of_ne_zero fun h => hu0 (by rw [hm, h, mul_zero]))]
  refine ⟨u ^ m, hg, fun g' hg' => ?_⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨q, hq⟩ : ∃ q, q * π g' * q⁻¹ ∈ zpowers (π c) := by
    rcases eq_or_ne (π g') 1 with e | e
    · exact ⟨1, by rw [e]; simp⟩
    have ho : orderOf (π g') = 3 :=
      ((Nat.dvd_prime Nat.prime_three).1 ((orderOf_map_dvd π g').trans hg'.dvd)).resolve_left
        fun h => e (orderOf_eq_one_iff.1 h)
    have hfac : (Nat.card (OrbifoldGroup true 0 α)).factorization 3 = 1 := by
      have hd : 3 ∣ Nat.card (OrbifoldGroup true 0 α) :=
        hπo.symm.dvd.trans (orderOf_dvd_natCard _)
      refine le_antisymm ?_ (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_three
        Nat.card_pos.ne' |>.1 hd)
      by_contra hlt
      exact hnine ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three Nat.card_pos.ne'
        (k := 2)).2 (by omega))
    let Sc : Sylow 3 (OrbifoldGroup true 0 α) :=
      Sylow.ofCard (zpowers (π c)) (by rw [Nat.card_zpowers, hπo, hfac, pow_one])
    let Sg : Sylow 3 (OrbifoldGroup true 0 α) :=
      Sylow.ofCard (zpowers (π g')) (by rw [Nat.card_zpowers, ho, hfac, pow_one])
    obtain ⟨q, hq⟩ := MulAction.exists_smul_eq (OrbifoldGroup true 0 α) Sg Sc
    refine ⟨q, ?_⟩
    have : MulAut.conj q • π g' ∈ (MulAut.conj q • zpowers (π g')) :=
      smul_mem_pointwise_smul _ _ _ (mem_zpowers _)
    rw [show MulAut.conj q • zpowers (π g') = zpowers (π c) from
      congrArg Sylow.toSubgroup hq] at this
    exact this
  obtain ⟨d, rfl⟩ := toOrbifold_surjective (β := β) (b := b) q
  obtain ⟨i, hi⟩ := mem_zpowers_iff.1 hq
  have hmem : d * g' * d⁻¹ ∈ zpowers u := by
    have hk : d * g' * d⁻¹ * (c ^ i)⁻¹ ∈ π.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv, map_zpow, hi,
        mul_inv_cancel]
    rw [ker_toOrbifold] at hk
    have := (zpowers u).mul_mem (zpowers_le.2 hhU hk) ((zpowers u).zpow_mem hcU i)
    simpa using this
  refine ⟨d, ?_⟩
  obtain ⟨k, hk⟩ := mem_zpowers_iff.1 hmem
  have h3 : u ^ (k * 3) = 1 := by
    rw [zpow_mul, hk, zpow_ofNat, conj_pow, orderOf_dvd_iff_pow_eq_one.1 hg'.dvd]
    group
  obtain ⟨j, hj⟩ : (m : ℤ) ∣ k := by
    have := (orderOf_dvd_iff_zpow_eq_one (x := u)).2 h3
    rw [hm, Nat.cast_mul, Nat.cast_ofNat, mul_comm k] at this
    exact Int.dvd_of_mul_dvd_mul_left (by norm_num) this
  exact ⟨j, by rw [← hk, hj, zpow_mul, zpow_natCast]⟩

end NormalSurfaces.SeifertClass
