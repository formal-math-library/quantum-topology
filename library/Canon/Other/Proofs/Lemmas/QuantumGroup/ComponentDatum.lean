import Canon.Other.Proofs.Lemmas.QuantumGroup.HighestRoot
import Mathlib.Logic.Relation

/-!
# The components of the Dynkin diagram of a Cartan datum

The restriction of a finite-type datum to a component of its Dynkin diagram is a simple datum. Its
positive roots are the positive roots of the datum supported in the component, and every positive
root is supported in one.

## Main definitions

* `Canon.CartanDatum.Component`: the components of the Dynkin diagram.
* `Canon.CartanDatum.componentDatum`: the restriction to a component.

## Main results

* `Canon.CartanDatum.IsFiniteType.isSimple_componentDatum`
* `Canon.CartanDatum.mapDomain_mem_positiveRoots`, `exists_mapDomain_eq_of_mem_positiveRoots`
* `Canon.CartanDatum.IsFiniteType.coxeterNumber_componentDatum_le`
-/

noncomputable section

open Finsupp

namespace Canon.CartanDatum

variable {I : Type*} (D : CartanDatum I)

/-- Indices are equivalent when a path in the Dynkin diagram joins them. -/
def componentSetoid : Setoid I := Relation.EqvGen.setoid fun i j ↦ D.a i j ≠ 0

/-- The components of the Dynkin diagram. -/
abbrev Component := Quotient D.componentSetoid

/-- The component of an index. -/
def component (i : I) : D.Component := Quotient.mk _ i

theorem component_eq {i j : I} (h : D.a i j ≠ 0) : D.component i = D.component j :=
  Quotient.sound (Relation.EqvGen.rel _ _ h)

/-- Indices of different components have Cartan entry zero. -/
lemma a_eq_zero_of_component_ne {i j : I} (h : D.component i ≠ D.component j) : D.a i j = 0 :=
  by_contra fun ha => h (D.component_eq ha)

/-- The indices of a component. -/
abbrev ComponentIndex (c : D.Component) := {i : I // D.component i = c}

/-- The restriction of a datum to a component of its Dynkin diagram. -/
def componentDatum (c : D.Component) : CartanDatum (D.ComponentIndex c) where
  a i j := D.a i j
  d i := D.d i
  d_pos i := D.d_pos i
  a_self i := D.a_self i
  a_nonpos _ _ h := D.a_nonpos fun e => h (Subtype.ext e)
  symmetrizable i j := D.symmetrizable i j

variable {D} {c : D.Component}

@[simp] lemma componentDatum_a (i j : D.ComponentIndex c) :
    (D.componentDatum c).a i j = D.a i j := rfl

@[simp] lemma componentDatum_d (i : D.ComponentIndex c) : (D.componentDatum c).d i = D.d i := rfl

/-- The coroot of an index of a component on the root lattice of that component. -/
lemma rootLattice_coroot_mapDomain (i : D.ComponentIndex c) (x : D.ComponentIndex c →₀ ℤ) :
    D.rootLattice.coroot i (x.mapDomain Subtype.val) =
      (D.componentDatum c).rootLattice.coroot i x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add y z hy hz => rw [mapDomain_add, map_add, map_add, hy, hz]
  | single j n =>
    rw [mapDomain_single, rootLattice_coroot_single, rootLattice_coroot_single]
    rfl

/-- The form of a component is that of the datum. -/
lemma form_mapDomain (x y : D.ComponentIndex c →₀ ℤ) :
    D.form (x.mapDomain Subtype.val) (y.mapDomain Subtype.val) =
      (D.componentDatum c).form x y := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [mapDomain_add, map_add, map_add, LinearMap.add_apply,
      LinearMap.add_apply, ha, hb]
  | single i m =>
    rw [mapDomain_single, ← smul_single_one (i : I), ← smul_single_one i, map_smul, map_smul,
      LinearMap.smul_apply, LinearMap.smul_apply, form_single_one_left, form_single_one_left,
      rootLattice_coroot_mapDomain, componentDatum_d]

/-- The pairing of a component is that of the datum. -/
lemma weightPairing_mapDomain (μ : I → ℤ) (x : D.ComponentIndex c →₀ ℤ) :
    D.weightPairing μ (x.mapDomain Subtype.val) =
      (D.componentDatum c).weightPairing (fun i => μ i) x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [mapDomain_add, map_add, map_add, ha, hb]
  | single i m => rw [mapDomain_single, weightPairing_single, weightPairing_single]; rfl

/-- A simple reflection of a component is that of the datum. -/
lemma simpleReflection_mapDomain (i : D.ComponentIndex c) (x : D.ComponentIndex c →₀ ℤ) :
    D.simpleReflection i (x.mapDomain Subtype.val) =
      ((D.componentDatum c).simpleReflection i x).mapDomain Subtype.val := by
  rw [simpleReflection_eq_sub_single, simpleReflection_eq_sub_single, sub_eq_add_neg,
    sub_eq_add_neg, mapDomain_add, ← single_neg, ← single_neg, mapDomain_single,
    rootLattice_coroot_mapDomain]

/-- The positive roots of a component are positive roots of the datum. -/
lemma mapDomain_mem_positiveRoots {x : D.ComponentIndex c →₀ ℤ}
    (hx : x ∈ (D.componentDatum c).positiveRoots) :
    x.mapDomain Subtype.val ∈ D.positiveRoots := by
  obtain ⟨⟨g, hg, j, rfl⟩, hpos⟩ := hx
  obtain ⟨w, rfl⟩ := (D.componentDatum c).exists_wordProd_eq hg
  refine ⟨⟨D.wordProd (w.map Subtype.val), D.wordProd_mem_weylGroup _, j, ?_⟩, fun i => ?_⟩
  · clear hg hpos
    induction w with
    | nil => simp [wordProd_nil, mapDomain_single]
    | cons a w ih =>
      rw [List.map_cons, wordProd_cons, wordProd_cons, LinearEquiv.mul_apply,
        LinearEquiv.mul_apply, ih, simpleReflection_mapDomain]
  · set y : D.ComponentIndex c →₀ ℤ := (D.componentDatum c).wordProd w (single j 1)
    by_cases hi : i ∈ Set.range (Subtype.val : D.ComponentIndex c → I)
    · obtain ⟨a, rfl⟩ := hi
      rw [mapDomain_apply Subtype.val_injective]
      exact hpos a
    · rw [mapDomain_of_notMem_range _ i hi]
      rfl

/-- Every positive root is a positive root of a component. -/
lemma exists_mapDomain_eq_of_mem_positiveRoots {β : I →₀ ℤ} (hβ : β ∈ D.positiveRoots) :
    ∃ (c : D.Component) (x : D.ComponentIndex c →₀ ℤ),
      x ∈ (D.componentDatum c).positiveRoots ∧ x.mapDomain Subtype.val = β := by
  obtain ⟨⟨g, hg, j, rfl⟩, hpos⟩ := hβ
  obtain ⟨w, rfl⟩ := D.exists_wordProd_eq hg
  set c := D.component j
  suffices key : ∀ w : List I, ∃ g ∈ (D.componentDatum c).weylGroup,
      D.wordProd w (single j 1) =
        (g (single (⟨j, rfl⟩ : D.ComponentIndex c) 1)).mapDomain Subtype.val by
    obtain ⟨g, hg', e⟩ := key w
    refine ⟨c, _, ⟨⟨g, hg', _, rfl⟩, fun i => ?_⟩, e.symm⟩
    rw [← mapDomain_apply Subtype.val_injective (g _) i, ← e]
    exact hpos i
  intro w
  induction w with
  | nil => exact ⟨1, one_mem _, by simp [wordProd_nil, mapDomain_single]⟩
  | cons a w ih =>
    obtain ⟨g, hg', e⟩ := ih
    rw [wordProd_cons, LinearEquiv.mul_apply, e]
    by_cases ha : D.component a = c
    · exact ⟨(D.componentDatum c).simpleReflection ⟨a, ha⟩ * g,
        mul_mem ((D.componentDatum c).simpleReflection_mem_weylGroup _) hg',
        simpleReflection_mapDomain ⟨a, ha⟩ _⟩
    · refine ⟨g, hg', ?_⟩
      rw [simpleReflection_eq_sub_single]
      suffices h0 : D.rootLattice.coroot a
          ((g (single (⟨j, rfl⟩ : D.ComponentIndex c) 1)).mapDomain Subtype.val) = 0 by simp [h0]
      generalize g (single (⟨j, rfl⟩ : D.ComponentIndex c) 1) = y
      induction y using Finsupp.induction_linear with
      | zero => simp
      | add u v hu hv => rw [mapDomain_add, map_add, hu, hv, add_zero]
      | single k n =>
        rw [mapDomain_single, rootLattice_coroot_single,
          D.a_eq_zero_of_component_ne (fun e => ha (e.trans k.2)), mul_zero]

/-- The restriction of a finite-type datum to a component is simple. -/
theorem IsFiniteType.isSimple_componentDatum (h : D.IsFiniteType) (c : D.Component) :
    (D.componentDatum c).IsSimple := by
  have := h.1
  refine ⟨⟨inferInstance, fun x hx => ?_⟩, ?_, fun s hs hne => ?_⟩
  · rw [← form_mapDomain]
    exact h.2 _ fun e => hx (mapDomain_injective Subtype.val_injective
      (e.trans mapDomain_zero.symm))
  · obtain ⟨i, hi⟩ := Quotient.exists_rep c
    exact ⟨⟨i, hi⟩⟩
  · by_contra hcl
    push Not at hcl
    have hiff : ∀ {i j : I}, Relation.EqvGen (fun i j => D.a i j ≠ 0) i j →
        ((∃ hi : D.component i = c, (⟨i, hi⟩ : D.ComponentIndex c) ∈ s) ↔
          ∃ hj : D.component j = c, (⟨j, hj⟩ : D.ComponentIndex c) ∈ s) := fun hij => by
      induction hij with
      | rel a b hab =>
        refine ⟨fun ⟨ha, hs'⟩ => ⟨(D.component_eq hab).symm.trans ha, by_contra fun hb => hab ?_⟩,
          fun ⟨hb, hs'⟩ => ⟨(D.component_eq hab).trans hb, by_contra fun ha => hab ?_⟩⟩
        · exact hcl _ hs' ⟨b, (D.component_eq hab).symm.trans ha⟩ hb
        · exact D.a_eq_zero_symm (hcl _ hs' ⟨a, (D.component_eq hab).trans hb⟩ ha)
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    obtain ⟨i, hi⟩ := hs
    refine hne (Set.eq_univ_iff_forall.2 fun j => ?_)
    obtain ⟨_, hj⟩ := (hiff (Quotient.exact (i.2.trans j.2.symm))).1 ⟨i.2, hi⟩
    exact hj

/-- The Coxeter number of a component is at most that of the datum. -/
theorem IsFiniteType.coxeterNumber_componentDatum_le (h : D.IsFiniteType) (c : D.Component) :
    (D.componentDatum c).coxeterNumber ≤ D.coxeterNumber := by
  refine Nat.add_le_add_right (csSup_le' ?_) 1
  rintro _ ⟨x, hx, rfl⟩
  refine le_csSup (h.finite_positiveRoots.image _).bddAbove
    ⟨_, mapDomain_mem_positiveRoots hx, ?_⟩
  show ((x.mapDomain Subtype.val).sum fun _ c => c).toNat = _
  rw [sum_mapDomain_index (h := fun _ c => c) (fun _ => rfl) (fun _ _ _ => rfl)]

end Canon.CartanDatum

end
