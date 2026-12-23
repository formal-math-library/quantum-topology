import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.Borromean.ClaspExpansion
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RibbonSum

/-!
# The commutator of two clasps from the commutators of their factors

A clasp is `A D² B`, and conjugations by these factors preserve the units of the completed core.
So the units of the completed core contain the commutator of two neighbouring clasps as soon as
they contain the commutators of the factors of one with those of the other; the two squares of
Cartan parts commute.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Section 7.11.

## Main definitions

* `Canon.FormalQuantumGroup.mixedUnits`: the units of the completed core.
* `Canon.FormalQuantumGroup.placedFactors`: the three factors of a placed clasp.

## Main results

* `Canon.FormalQuantumGroup.IsStandardData.borromeanBead_mem_of_commutators`: the reduction.
-/

noncomputable section

open scoped commutatorElement

namespace Canon

open Subgroup in
/-- In the normaliser of a subgroup, commutators of products lie in it when those of the factors
do. -/
theorem commutator_prod_mem_of_normalizer {G : Type*} [Group G] {H : Subgroup G} {l m : List G}
    (hl : ∀ a ∈ l, a ∈ normalizer (H : Set G)) (hm : ∀ b ∈ m, b ∈ normalizer (H : Set G))
    (h : ∀ a ∈ l, ∀ b ∈ m, ⁅a, b⁆ ∈ H) : ⁅l.prod, m.prod⁆ ∈ H ∧
      ⁅m.prod⁻¹, l.prod⁻¹⁆ ∈ H := by
  have e₁ : ∀ a b c : G, ⁅a * b, c⁆ = a * ⁅b, c⁆ * a⁻¹ * ⁅a, c⁆ := fun a b c ↦ by
    simp only [commutatorElement_def]; group
  have e₂ : ∀ a b c : G, ⁅a, b * c⁆ = ⁅a, b⁆ * (b * ⁅a, c⁆ * b⁻¹) := fun a b c ↦ by
    simp only [commutatorElement_def]; group
  have hstep : ∀ a ∈ l, ⁅a, m.prod⁆ ∈ H := fun a ha ↦ by
    induction m with
    | nil => simp
    | cons b m ih =>
      rw [List.prod_cons, e₂]
      exact mul_mem (h a ha b (List.mem_cons_self ..))
        ((mem_normalizer_iff.1 (hm b (List.mem_cons_self ..)) _).1
          (ih (fun c hc ↦ hm c (List.mem_cons_of_mem _ hc))
            fun a ha c hc ↦ h a ha c (List.mem_cons_of_mem _ hc)))
  have hprod : ⁅l.prod, m.prod⁆ ∈ H := by
    clear h
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.prod_cons, e₁]
      exact mul_mem ((mem_normalizer_iff.1 (hl a (List.mem_cons_self ..)) _).1
        (ih (fun c hc ↦ hl c (List.mem_cons_of_mem _ hc))
          fun c hc ↦ hstep c (List.mem_cons_of_mem _ hc))) (hstep a (List.mem_cons_self ..))
  refine ⟨hprod, ?_⟩
  have hab : (l.prod * m.prod)⁻¹ ∈ normalizer (H : Set G) :=
    inv_mem (mul_mem (list_prod_mem hl) (list_prod_mem hm))
  have := (mem_normalizer_iff.1 hab _).1 (inv_mem hprod)
  convert this using 1
  simp only [commutatorElement_def]; group

namespace FormalQuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {D : CartanDatum I} {d : I → ℂˣ} {w : List I}
  {n : ℕ} (h : IsStandardData D d w)

/-- The units of the completion of the braided core that keeps track of the mixed form. -/
def mixedUnits (n : ℕ) : Subgroup (RootPower D.a d n)ˣ :=
  (mixedCompletionSubring (evenBraidedSubring h n) (mixedPowerSubring h n)
    fun _ _ hy ↦ rootPochhammer_smul_mem_braidedCore _ hy).toSubmonoid.units

/-- Membership in the units of the completed core. -/
theorem mem_mixedUnits {u : (RootPower D.a d n)ˣ} :
    u ∈ mixedUnits h n ↔ (u : RootPower D.a d n) ∈ evenMixedCompletion D d w n ∧
      (↑u⁻¹ : RootPower D.a d n) ∈ evenMixedCompletion D d w n :=
  Submonoid.mem_units_iff _ _

/-- The factors of the clasp placed in two legs. -/
def placedFactors {p q : Fin n} (hpq : p ≠ q) : List (RootPower D.a d n)ˣ :=
  [upperClaspFactor h, cartanUnit D d ^ 2, lowerClaspFactor h].map
    (Units.map (rootPlace D.a d (pairLeg hpq)).toMonoidHom)

/-- A clasp is the product of its factors. -/
theorem prod_placedFactors {p q : Fin n} (hpq : p ≠ q) :
    (placedFactors h hpq).prod = claspBead h p q := by
  rw [placedFactors, ← map_list_prod, claspBead_eq h hpq]
  simp [mul_assoc]

/-- The factors of neighbouring legs normalise the units of the completed core. -/
theorem IsStandardData.placedFactors_mem_normalizer {p q : Fin n} (hq : (q : ℕ) = p + 1)
    (hpq : p ≠ q) : ∀ a ∈ placedFactors h hpq,
      a ∈ Subgroup.normalizer (mixedUnits h n : Set (RootPower D.a d n)ˣ) := by
  have key : ∀ a : (RootPower D.a d n)ˣ, (∀ x ∈ evenMixedCompletion D d w n,
      (a : RootPower D.a d n) * x * ↑a⁻¹ ∈ evenMixedCompletion D d w n ∧
        (↑a⁻¹ : RootPower D.a d n) * x * a ∈ evenMixedCompletion D d w n) →
      a ∈ Subgroup.normalizer (mixedUnits h n : Set (RootPower D.a d n)ˣ) := fun a ha ↦
    Subgroup.mem_normalizer_iff.2 fun u ↦ by
      simp only [mem_mixedUnits, Units.val_mul, mul_inv_rev, inv_inv, ← mul_assoc]
      refine ⟨fun hu ↦ ⟨(ha _ hu.1).1, (ha _ hu.2).1⟩, fun hu ↦ ?_⟩
      have h1 := (ha _ hu.1).2
      have h2 := (ha _ hu.2).2
      simp only [mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one] at h1 h2
      exact ⟨h1, h2⟩
  simp only [placedFactors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq]
  exact ⟨key _ fun x hx ↦ h.upperFactor_conj_mem hq hpq hx,
    key _ fun x hx ↦ h.cartanUnit_sq_conj_mem hq hpq hx,
    key _ fun x hx ↦ h.lowerFactor_conj_mem hq hpq hx⟩

/-- The placed Cartan parts commute. -/
theorem commute_placed_cartanUnit {p q p' q' : Fin n} (hpq : p ≠ q) (hpq' : p' ≠ q') :
    Commute (Units.map (rootPlace D.a d (pairLeg hpq)).toMonoidHom (cartanUnit D d))
      (Units.map (rootPlace D.a d (pairLeg hpq')).toMonoidHom (cartanUnit D d)) := by
  set C := algebraMap ℚ ℂ (1 / 2) • ∑ i, ∑ j, (gramMatrix D.a d)⁻¹ i j • cartanPair (k := ℂ) i j
  have hH : ∀ (l l' : Fin n) (i j : I),
      Commute (rootLeg D.a d l (H D.a d i)) (rootLeg D.a d l' (H D.a d j)) := fun l l' i j ↦ by
    rcases eq_or_ne l l' with rfl | hne
    · exact (commute_H (a := D.a) (d := d) i j).map _
    · exact commute_rootLeg hne _ _
  have hconst : ∀ (σ σ' : Fin 2 ↪ Fin n), Commute (rootPlace D.a d σ (rootConst D.a d 2 C))
      (rootPlace D.a d σ' (rootConst D.a d 2 C)) := fun σ σ' ↦ by
    have e : rootConst D.a d 2 C = ∑ i, ∑ j,
        (algebraMap ℚ ℂ (1 / 2) * (gramMatrix D.a d)⁻¹ i j) •
          (rootPlace D.a d (singleLeg 0) (rootLeg D.a d 0 (H D.a d i)) *
            rootPlace D.a d (singleLeg 1) (rootLeg D.a d 0 (H D.a d j))) :=
      (rootConst_apply C).trans (rootMk_C_cartanExponent _)
    simp only [e, map_sum, AlgHom.map_smul_of_tower, map_mul, rootPlace_rootLeg]
    refine Commute.sum_left _ _ _ fun i _ ↦ Commute.sum_left _ _ _ fun j _ ↦ ?_
    refine Commute.sum_right _ _ _ fun i' _ ↦ Commute.sum_right _ _ _ fun j' _ ↦ ?_
    exact (((hH _ _ _ _).mul_right (hH _ _ _ _)).mul_left
      ((hH _ _ _ _).mul_right (hH _ _ _ _))).smul_left _ |>.smul_right _
  have hexp : ∀ (σ : Fin 2 ↪ Fin n) (u : RootPower D.a d n),
      Commute u (rootPlace D.a d σ (rootConst D.a d 2 C)) →
        Commute u (rootPlace D.a d σ (cartanUnit D d : RootPower D.a d 2)) := fun σ u hu ↦ by
    have hs := (hasAdicSum_expSeries (a := D.a) (d := d) C).map (rootPlace D.a d σ).toLinearMap
    refine hasAdicSum_rootPower_unique (hs.map (LinearMap.mulLeft (PowerSeries ℂ) u)) ?_
    convert hs.map (LinearMap.mulRight (PowerSeries ℂ) u) using 2 with m
    · simp only [LinearMap.mulLeft_apply, LinearMap.mulRight_apply, AlgHom.toLinearMap_apply]
      rw [AlgHom.map_smul_of_tower, AlgHom.map_smul_of_tower, map_pow, mul_smul_comm,
        mul_smul_comm, smul_mul_assoc, smul_mul_assoc, (hu.pow_right _).eq]
    · rfl
  exact Units.ext (hexp _ _ (hexp _ _ (hconst _ _)).symm).eq

/-- The value on three legs of the commutator of the squared generators and its inverse lie in the
completed core when the commutators of the factors of the two clasps do. -/
theorem IsStandardData.borromeanBead_mem_of_commutators
    (hcomm : ∀ x ∈ [upperClaspFactor h, cartanUnit D d ^ 2, lowerClaspFactor h],
      ∀ y ∈ [upperClaspFactor h, cartanUnit D d ^ 2, lowerClaspFactor h],
        x ≠ cartanUnit D d ^ 2 ∨ y ≠ cartanUnit D d ^ 2 →
        ⁅Units.map (rootPlace D.a d firstPair).toMonoidHom x,
          Units.map (rootPlace D.a d lastPair).toMonoidHom y⁆ ∈ mixedUnits h 3) :
    (borromeanBead h : RootPower D.a d 3) ∈ evenMixedCompletion D d w 3 ∧
      ((borromeanBead h)⁻¹ : (RootPower D.a d 3)ˣ).val ∈ evenMixedCompletion D d w 3 := by
  refine (mem_mixedUnits h).1 ?_
  have := (commutator_prod_mem_of_normalizer (H := mixedUnits h 3)
    (l := placedFactors h (show (0 : Fin 3) ≠ 1 by decide))
    (m := placedFactors h (show (1 : Fin 3) ≠ 2 by decide))
    (h.placedFactors_mem_normalizer rfl _) (h.placedFactors_mem_normalizer rfl _)
    fun a ha b hb ↦ ?_).2
  · rw [prod_placedFactors, prod_placedFactors, commutatorElement_def, inv_inv, inv_inv] at this
    exact this
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hb
    by_cases hxy : x ≠ cartanUnit D d ^ 2 ∨ y ≠ cartanUnit D d ^ 2
    · exact hcomm x hx y hy hxy
    · simp only [not_or, not_not] at hxy
      rw [hxy.1, hxy.2, map_pow, map_pow, commutatorElement_eq_one_iff_commute.2
        ((commute_placed_cartanUnit _ _).pow_pow 2 2)]
      exact one_mem _

end FormalQuantumGroup

end Canon

end
