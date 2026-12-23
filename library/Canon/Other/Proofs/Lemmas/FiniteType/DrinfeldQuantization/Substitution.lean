import Canon.Other.Proofs.Lemmas.FiniteType.Associator.Substitution
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldQuantization.Monomial
import Canon.Other.Proofs.Lemmas.FiniteType.StrandSystem.Basic
import Canon.Other.Proofs.Lemmas.FiniteType.TopologicallyFreeBraiding
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Tactic.NoncommRing

/-!
# Substituting legs in tensor powers of an enveloping algebra

A substitution `σ : Fin b → List (Fin a)` of strands acts on `U(g)^{⊗a}` by the coproducts that
make one leg for every listed copy, followed by the multiplication of the copies that make up each
new leg, with the last listed copy leftmost. On monomials it is the substitution of chord ends.
Hence substitutions compose, respect the degree and the invariants, and make a strand system out
of the invariants of bounded degree.

## Main definitions

* `Canon.FiniteType.EnvelopingPower.substLegs`: the linear map of a substitution.
* `Canon.FiniteType.EnvelopingPower.strandSystem`: the invariants of degree at most `d`.

## Main statements

* `Canon.FiniteType.EnvelopingPower.substLegs_monomial`: the value on monomials.
* `Canon.FiniteType.EnvelopingPower.substLegs_filter`: the agreement with maps of legs.
-/

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace Canon.FiniteType

variable {ι ι' κ α : Type*} [DecidableEq ι] [DecidableEq ι'] [DecidableEq κ] [Fintype ι']

/-- Renaming the old tags along an injection does not change the lifts. -/
theorem liftEnds_map_tag {e : ι → κ} (he : Function.Injective e) (f : ι' → ι) (L : List (ι × α)) :
    liftEnds (fun j => e (f j)) (L.map fun p => (e p.1, p.2)) = liftEnds f L := by
  induction L with
  | nil => rfl
  | cons p L ih => simp [liftEnds, ih, he.eq_iff]

namespace EnvelopingPower

variable {k : Type*} [CommRing k] {g : Type*} [LieRing g] [LieAlgebra k g] {a b n : ℕ}

theorem wordValue_nil : wordValue (k := k) (g := g) (fun _ : Fin n => []) = 1 :=
  rfl

/-- A letter multiplied on the right becomes the first one of its word. -/
theorem wordValue_mul_leg (w : Fin n → List g) (i : Fin n) (x : g) :
    wordValue (k := k) w * leg i x = wordValue (Function.update w i (x :: w i)) := by
  rw [wordValue, wordValue, leg_apply, PiTensorProduct.tprod_mul_tprod]
  refine congrArg _ (funext fun j => ?_)
  rcases eq_or_ne j i with rfl | h <;> simp [*]

/-- A monomial is the value of its words on the strands. -/
theorem monomial_eq_wordValue (L : List (Fin n × g)) :
    monomial (k := k) L = wordValue fun s => (L.filter fun p => p.1 = s).map Prod.snd := by
  induction L with
  | nil => exact wordValue_nil.symm
  | cons p L ih =>
    rw [monomial_cons, ih, wordValue_mul_leg]
    refine congrArg _ (funext fun s => ?_)
    rcases eq_or_ne s p.1 with rfl | h
    · simp
    · simp [h, h.symm]

/-- A leg goes to the sum of the legs over it. -/
theorem legMap_leg (f : Fin n → Option (Fin a)) (i : Fin a) (x : g) :
    legMap f (leg (k := k) i x) = ∑ j with f j = some i, leg j x := by
  rw [legMap, lift_leg, legFibre_apply]

/-- A map of legs lifts every letter of a monomial in all ways over its leg. -/
theorem legMap_monomial (f : Fin n → Option (Fin a)) (L : List (Fin a × g)) :
    legMap f (monomial (k := k) L) =
      ((liftEnds f (L.map fun p => (some p.1, p.2))).map wordValue).sum := by
  induction L with
  | nil => simp [monomial, liftEnds, wordValue_nil]
  | cons p L ih =>
    rw [monomial_cons, map_mul, ih, legMap_leg]
    simp only [List.map_cons, liftEnds, Multiset.map_bind,
      Multiset.sum_bind, ← Multiset.sum_map_mul_right, Finset.mul_sum, wordValue_mul_leg,
      Multiset.map_map, Function.comp_def]
    exact Multiset.sum_map_sum_map _ _

variable (k g) in
/-- The multiplication of the copies that make up each new leg, with the last listed leftmost. -/
def slotProduct (σ : Fin b → List (Fin a)) :
    EnvelopingPower k g (∑ j, (σ j).length) →ₗ[k] EnvelopingPower k g b :=
  PiTensorProduct.lift
    (((PiTensorProduct.tprod k).compMultilinearMap fun j =>
      (MultilinearMap.mkPiAlgebraFin k (σ j).length (UniversalEnvelopingAlgebra k g)).domDomCongr
        Fin.revPerm).domDomCongr finSigmaFinEquiv)

/-- The words on the copies of a new leg are joined in the order of the list. -/
theorem slotProduct_wordValue (σ : Fin b → List (Fin a)) (v : Slot σ → List g) :
    slotProduct k g σ (wordValue fun i => v (finSigmaFinEquiv.symm i)) =
      wordValue fun j => (slotsOn σ j).flatMap v := by
  have hrev : ∀ L : List (Slot σ),
      ((L.flatMap v).map (UniversalEnvelopingAlgebra.ι k)).reverse.prod =
        (L.map fun p => ((v p).map (UniversalEnvelopingAlgebra.ι k)).reverse.prod).reverse.prod :=
    fun L => by
      induction L with
      | nil => rfl
      | cons p L ih => simp [List.prod_append, ih]
  rw [slotProduct, wordValue, wordValue, PiTensorProduct.lift.tprod]
  simp only [MultilinearMap.domDomCongr_apply, MultilinearMap.compMultilinearMap_apply,
    MultilinearMap.mkPiAlgebraFin_apply, Equiv.symm_apply_apply]
  refine congrArg _ (funext fun j => ?_)
  rw [hrev, slotsOn, List.map_map]
  simp [Fin.revPerm, List.ofFn_eq_map, ← List.map_reverse, List.finRange_reverse, List.map_map,
    Function.comp_def, Sigma.curry]

/-- The linear map of a substitution: the leg `j` of the result is the product of copies of the
legs listed by `σ j`, the last listed leftmost, summed over the coproducts of every leg. -/
def substLegs (σ : Fin b → List (Fin a)) : EnvelopingPower k g a →ₗ[k] EnvelopingPower k g b :=
  slotProduct k g σ ∘ₗ
    (legMap fun i => some (slotStrand σ (finSigmaFinEquiv.symm i))).toLinearMap

/-- A substitution of legs substitutes the letters of a monomial. -/
theorem substLegs_monomial (σ : Fin b → List (Fin a)) (L : List (Fin a × g)) :
    substLegs σ (monomial (k := k) L) = ((substEnds σ L).map wordValue).sum := by
  rw [substLegs, LinearMap.comp_apply, AlgHom.toLinearMap_apply, legMap_monomial,
    liftEnds_map_tag (Option.some_injective _), liftEnds_comp_equiv, map_multiset_sum,
    Multiset.map_map, Multiset.map_map, substEnds, Multiset.map_map]
  exact congrArg _ (Multiset.map_congr rfl fun v _ => slotProduct_wordValue σ v)

variable (k g n) in
/-- The monomials span the tensor power. -/
theorem span_range_monomial :
    Submodule.span k (Set.range (monomial (k := k) (g := g) (n := n))) = ⊤ := by
  rw [← top_le_iff, ← Algebra.top_toSubmodule, ← BraidedPair.adjoin_leg, Algebra.adjoin_eq_span,
    Submodule.span_le]
  intro u hu
  obtain ⟨l, hl, rfl⟩ := Submonoid.exists_list_of_mem_closure hu
  refine Submodule.subset_span ?_
  clear hu
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons v l ih =>
    obtain ⟨q, rfl⟩ := hl v List.mem_cons_self
    obtain ⟨L, hL⟩ := ih fun w hw => hl w (List.mem_cons_of_mem _ hw)
    exact ⟨L ++ [q], by simp [monomial_append, monomial_cons, hL]⟩

/-- Substitutions compose. -/
theorem substLegs_substLegs {c : ℕ} (σ : Fin b → List (Fin a)) (τ : Fin c → List (Fin b))
    (u : EnvelopingPower k g a) :
    substLegs τ (substLegs σ u) = substLegs (fun j => (τ j).flatMap σ) u := by
  refine LinearMap.congr_fun
    (LinearMap.ext_on_range (f := substLegs τ ∘ₗ substLegs σ) (span_range_monomial k g a)
      fun L => ?_) u
  simp only [LinearMap.comp_apply, substLegs_monomial, map_multiset_sum, Multiset.map_map,
    Function.comp_def, ← monomial_flatMap (k := k)]
  rw [← Multiset.sum_bind, ← Multiset.map_bind, substEnds_comp]

/-- A substitution by at most one copy on each new leg is a map of legs. -/
theorem substLegs_filter (f : Fin b → Option (Fin a)) :
    substLegs (fun j => (List.finRange a).filter fun s => f j = some s) =
      (legMap (k := k) (g := g) f).toLinearMap := by
  refine LinearMap.ext_on_range (span_range_monomial k g a) fun L => ?_
  obtain ⟨w, hw⟩ : ∃ w, monomial (k := k) L = wordValue w := ⟨_, monomial_eq_wordValue L⟩
  rw [hw, ← monomial_flatMap]
  let π : {x : Fin b × Fin a // f x.1 = some x.2} → Fin a := fun z => z.1.2
  rw [AlgHom.toLinearMap_apply, legMap_monomial, substLegs_monomial,
    substEnds_eq _ π (fun j => (List.finRange a).flatMap (fibrePairs f some j)) ?_ ?_ ?_ ?_,
    List.map_flatMap]
  · simp only [List.map_map, Function.comp_def]
    rw [liftEnds_blocks f some w (List.nodup_finRange a)]
  · intro j
    rw [List.map_flatMap]
    induction List.finRange a with
    | nil => rfl
    | cons s S ih =>
      rw [List.flatMap_cons, ih, List.filter_cons]
      by_cases h : f j = some s <;> simp [fibrePairs, h, π]
  · refine fun j => List.nodup_flatMap.2 ⟨fun s _ => ?_,
      (List.nodup_finRange a).imp fun hst z hs ht => hst ?_⟩
    · unfold fibrePairs
      split_ifs <;> simp
    · exact congrArg Prod.snd ((mem_fibrePairs.1 hs).symm.trans (mem_fibrePairs.1 ht))
  · intro i j z hi hj
    obtain ⟨s, -, hs⟩ := List.mem_flatMap.1 hi
    obtain ⟨t, -, ht⟩ := List.mem_flatMap.1 hj
    exact congrArg Prod.fst ((mem_fibrePairs.1 hs).symm.trans (mem_fibrePairs.1 ht))
  · exact fun z => ⟨z.1.1, List.mem_flatMap.2
      ⟨z.1.2, List.mem_finRange _, mem_fibrePairs.2 rfl⟩⟩

/-- Pulling back along a map of strands is a map of legs. -/
theorem substLegs_singleton (f : Fin b → Fin a) :
    substLegs (fun j => [f j]) = (legMap (k := k) (g := g) fun j => some (f j)).toLinearMap := by
  rw [← substLegs_filter]
  exact congrArg _ (funext fun j =>
    (filter_finRange_eq_singleton fun s => by rw [Option.some_inj, eq_comm]).symm)

/-- Emptying some legs keeps the monomials without letters there and kills the others. -/
theorem substLegs_empty (U : Finset (Fin n)) (L : List (Fin n × g)) :
    substLegs (fun j => if j ∈ U then [] else [j]) (monomial (k := k) L) =
      if ∀ p ∈ L, p.1 ∉ U then monomial L else 0 := by
  have hσ : (fun j => if j ∈ U then [] else [j]) = fun j => (List.finRange n).filter fun s =>
      (if j ∈ U then none else some j) = some s := by
    funext j
    by_cases hj : j ∈ U
    · simp [hj]
    · simp only [hj, if_false, Option.some_inj]
      exact (filter_finRange_eq_singleton fun s => eq_comm).symm
  rw [hσ, substLegs_filter, AlgHom.toLinearMap_apply]
  induction L with
  | nil => simp
  | cons p L ih =>
    rw [monomial_cons, map_mul, ih, legMap_leg]
    by_cases hp : p.1 ∈ U
    · rw [Finset.filter_false_of_mem fun j _ h => ?_, Finset.sum_empty, mul_zero,
        if_neg fun h => h p List.mem_cons_self hp]
      split_ifs at h with hj
      exact hj (Option.some_inj.1 h ▸ hp)
    · rw [show (Finset.univ.filter fun j => (if j ∈ U then none else some j) = some p.1) = {p.1} by
          ext j; by_cases hj : j ∈ U <;> simp [hj]
          rintro rfl; exact hp hj, Finset.sum_singleton]
      by_cases hL : ∀ q ∈ L, q.1 ∉ U
      · rw [if_pos hL, if_pos fun q hq => (List.mem_cons.1 hq).elim (fun e => e ▸ hp) (hL q)]
      · rw [if_neg hL, if_neg fun h => hL fun q hq => h q (List.mem_cons_of_mem _ hq), zero_mul]

/-- Replacing every leg by itself changes nothing. -/
theorem substLegs_id (u : EnvelopingPower k g n) : substLegs (fun j => [j]) u = u := by
  refine LinearMap.congr_fun
    (LinearMap.ext_on_range (g := LinearMap.id) (span_range_monomial k g n) fun L => ?_) u
  simpa using substLegs_empty (k := k) ∅ L

/-- With more legs than letters the alternating sum over the ways of emptying them vanishes. -/
theorem alternatingSum_substLegs_empty {d : ℕ} (T : Finset (Fin n)) (hT : d < T.card)
    {u : EnvelopingPower k g n} (hu : u ∈ degreeLE k g n d) :
    ∑ U ∈ T.powerset, (-1 : k) ^ U.card •
      substLegs (fun j => if j ∈ U then [] else [j]) u = 0 := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨L, hL, rfl⟩ := hx
    simp only [substLegs_empty, smul_ite, smul_zero]
    rw [← Finset.sum_filter, ← Finset.sum_smul,
      show T.powerset.filter (fun U => ∀ p ∈ L, p.1 ∉ U) =
          (T \ (L.map Prod.fst).toFinset).powerset by
        ext U
        simp [Finset.subset_sdiff, Finset.disjoint_right]]
    have hne : (T \ (L.map Prod.fst).toFinset).Nonempty := by
      rw [Finset.sdiff_nonempty]
      intro h
      have := (Finset.card_le_card h).trans (List.toFinset_card_le _)
      rw [List.length_map] at this
      omega
    have := congrArg (Int.castRingHom k) (Finset.sum_powerset_neg_one_pow_card_of_nonempty hne)
    simp only [map_sum, map_pow, map_neg, map_one, map_zero] at this
    rw [this, zero_smul]
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, smul_add, Finset.sum_add_distrib, hx, hy, add_zero]
  | smul r x _ hx =>
    simp only [map_smul, smul_comm _ r]
    rw [← Finset.smul_sum, hx, smul_zero]

/-- Substitutions do not raise the degree. -/
theorem substLegs_mem_degreeLE (σ : Fin b → List (Fin a)) {d : ℕ} {u : EnvelopingPower k g a}
    (hu : u ∈ degreeLE k g a d) : substLegs σ u ∈ degreeLE k g b d := by
  suffices degreeLE k g a d ≤ (degreeLE k g b d).comap (substLegs σ) from this hu
  refine Submodule.span_le.2 ?_
  rintro _ ⟨L, hL, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, substLegs_monomial]
  refine multiset_sum_mem _ fun x hx => ?_
  obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.1 hx
  rw [← monomial_flatMap]
  refine Submodule.subset_span ⟨_, le_of_eq_of_le ?_ hL, rfl⟩
  have hv' : (fun j => (v j).map fun _ => ()) ∈ substEnds σ (L.map fun p => (p.1, ())) := by
    rw [substEnds_map (fun _ => ())]
    exact Multiset.mem_map_of_mem _ hv
  simpa [List.length_flatMap, Fin.sum_univ_def, List.map_const', Function.comp_def] using
    count_substEnds hv' ()

/-- The filtration by the degree increases. -/
theorem degreeLE_mono : Monotone (degreeLE k g n) := fun _ _ h =>
  Submodule.span_mono fun _ ⟨L, hL, hu⟩ => ⟨L, hL.trans h, hu⟩

/-- Every element has a bounded degree. -/
theorem exists_mem_degreeLE (u : EnvelopingPower k g n) : ∃ d, u ∈ degreeLE k g n d := by
  have h : u ∈ Submodule.span k (Set.range (monomial (k := k) (g := g) (n := n))) := by
    simp [span_range_monomial]
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨L, rfl⟩ := hx
    exact ⟨L.length, Submodule.subset_span ⟨L, le_rfl, rfl⟩⟩
  | zero => exact ⟨0, zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, hc⟩ := hx
    obtain ⟨d, hd⟩ := hy
    exact ⟨max c d, add_mem (degreeLE_mono (le_max_left c d) hc)
      (degreeLE_mono (le_max_right c d) hd)⟩
  | smul r x _ hx => exact hx.imp fun d => Submodule.smul_mem _ r

/-- Multiplying a product by `c` on the left and on the right differs by the sum of the commutators
of its factors with `c`. -/
theorem sum_prod_update_sub {A : Type*} [Ring A] (c : A) : ∀ {l : ℕ} (z : Fin l → A),
    ∑ i, ((List.ofFn (Function.update z i (c * z i))).prod -
      (List.ofFn (Function.update z i (z i * c))).prod) =
      c * (List.ofFn z).prod - (List.ofFn z).prod * c
  | 0, _ => by simp
  | l + 1, z => by
    have h := sum_prod_update_sub c fun i => z i.succ
    have hsucc : ∀ i v, (fun j => Function.update z i v j.succ : Fin l → A) =
        Function.update z i v ∘ Fin.succ := fun _ _ => rfl
    rw [Fin.sum_univ_succ]
    simp only [List.ofFn_succ, List.prod_cons, Function.update_self, Function.update_of_ne
      (Fin.succ_ne_zero _).symm, Function.update_of_ne (Fin.succ_ne_zero _), hsucc,
      Function.update_comp_eq_of_injective _ (Fin.succ_injective l), ← mul_sub]
    rw [← Finset.mul_sum]
    rw [show z ∘ Fin.succ = fun i => z i.succ from rfl, h]
    noncomm_ring

/-- The multiplication of copies commutes with the diagonal adjoint action. -/
theorem slotProduct_commutator (σ : Fin b → List (Fin a)) (x : g)
    (u : EnvelopingPower k g (∑ j, (σ j).length)) :
    slotProduct k g σ ((∑ i, leg i x) * u - u * ∑ i, leg i x) =
      (∑ j, leg j x) * slotProduct k g σ u - slotProduct k g σ u * ∑ j, leg j x := by
  induction u using PiTensorProduct.induction_on with
  | smul_tprod r y =>
    have hmul : ∀ {m : ℕ} (i : Fin m) (z : Fin m → UniversalEnvelopingAlgebra k g)
        (c : UniversalEnvelopingAlgebra k g),
        Pi.mulSingle i c * z = Function.update z i (c * z i) ∧
          z * Pi.mulSingle i c = Function.update z i (z i * c) := fun i z c =>
      ⟨funext fun j => by rcases eq_or_ne j i with rfl | h <;> simp [*],
        funext fun j => by rcases eq_or_ne j i with rfl | h <;> simp [*]⟩
    let ιx := UniversalEnvelopingAlgebra.ι k x
    let P : (Fin (∑ j, (σ j).length) → UniversalEnvelopingAlgebra k g) →
        Fin b → UniversalEnvelopingAlgebra k g := fun y j =>
      (List.ofFn fun i => y (finSigmaFinEquiv ⟨j, i.rev⟩)).prod
    have hP : ∀ y, slotProduct k g σ (PiTensorProduct.tprod k y) =
        PiTensorProduct.tprod k (P y) := fun y => by
      simp [slotProduct, P, Sigma.curry]
    simp only [mul_smul_comm, smul_mul_assoc, ← smul_sub, map_smul]
    refine congrArg (r • ·) ?_
    simp only [Finset.sum_mul, Finset.mul_sum, leg_apply, hP, PiTensorProduct.tprod_mul_tprod, hmul,
      ← Finset.sum_sub_distrib, map_sum, map_sub]
    rw [← finSigmaFinEquiv.sum_comp, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hupd : ∀ (i : Fin (σ j).length) (v : UniversalEnvelopingAlgebra k g),
        P (Function.update y (finSigmaFinEquiv ⟨j, i⟩) v) = Function.update (P y) j
          (List.ofFn
            (Function.update (fun t => y (finSigmaFinEquiv ⟨j, t.rev⟩)) i.rev v)).prod := by
      intro i v
      funext t
      rcases eq_or_ne t j with rfl | ht
      · rw [Function.update_self]
        exact congrArg (fun z => (List.ofFn z).prod) (funext fun s => by
          simp [Function.update_apply, Fin.rev_eq_iff])
      · simp [P, ht]
    simp only [hupd, ← MultilinearMap.map_update_sub, ← MultilinearMap.map_update_sum]
    refine congrArg (fun v => PiTensorProduct.tprod k (Function.update (P y) j v)) ?_
    rw [← Equiv.sum_comp Fin.revPerm]
    simpa [P, ιx, Fin.revPerm] using sum_prod_update_sub ιx fun t => y (finSigmaFinEquiv ⟨j, t.rev⟩)
  | add u v hu hv =>
    simp only [mul_add, add_mul, map_add, map_sub] at hu hv ⊢
    rw [add_sub_add_comm, hu, hv, add_sub_add_comm]

/-- Substitutions keep invariants. -/
theorem substLegs_mem_invariants (σ : Fin b → List (Fin a)) {u : EnvelopingPower k g a}
    (hu : u ∈ invariants k g a) : substLegs σ u ∈ invariants k g b := fun x => by
  let f : Fin (∑ j, (σ j).length) → Option (Fin a) :=
    fun i => some (slotStrand σ (finSigmaFinEquiv.symm i))
  have hD : legMap f (∑ i, leg (k := k) i x) = ∑ i, leg i x := by
    simp only [map_sum, legMap_leg, f, Option.some_inj]
    exact Finset.sum_fiberwise _ _ _
  refine sub_eq_zero.1 ?_
  rw [substLegs, LinearMap.comp_apply, AlgHom.toLinearMap_apply, ← slotProduct_commutator]
  rw [← hD, ← map_mul, ← map_mul, (hu x).eq, sub_self, map_zero]

variable (k g) in
/-- The invariants of degree at most `d` in the tensor powers, as a strand system. -/
def strandSystem (d : ℕ) :
    StrandSystem k fun m => ↥(degreeLE k g m d ⊓ invariants k g m) where
  degree := d
  subst σ := (substLegs σ).restrict fun _ h =>
    ⟨substLegs_mem_degreeLE σ h.1, substLegs_mem_invariants σ h.2⟩
  subst_id u := Subtype.ext (substLegs_id u.1)
  subst_subst σ τ u := Subtype.ext (substLegs_substLegs σ τ u.1)
  alternatingSum T hT u := Subtype.ext (by
    rw [Submodule.coe_sum, Submodule.coe_zero]
    exact alternatingSum_substLegs_empty T hT u.2.1)

@[simp]
theorem coe_strandSystem_subst {d : ℕ} (σ : Fin b → List (Fin a))
    (u : ↥(degreeLE k g a d ⊓ invariants k g a)) :
    ((strandSystem k g d).subst σ u : EnvelopingPower k g b) = substLegs σ u :=
  rfl

@[simp]
theorem strandSystem_degree (d : ℕ) : (strandSystem k g d).degree = d :=
  rfl

end EnvelopingPower

end Canon.FiniteType
