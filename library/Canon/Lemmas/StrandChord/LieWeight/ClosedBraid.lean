/-
The weight system of closed braids.
-/
import Canon.Lemmas.Lie.TraceRigidity
import Canon.Lemmas.StrandChord.ClosureFramedChord
import Canon.Lemmas.StrandChord.CoilClosure
import Canon.Lemmas.StrandChord.LieWeight.Closure
import Canon.Lemmas.StrandChord.LieWeight.ColourTrace
import Canon.Lemmas.StrandChord.LieWeight.Invariant
import Canon.Lemmas.StrandChord.LieWeight.QuantumTrace
import Canon.Lemmas.StrandChord.Lines
import Canon.Lemmas.StrandChord.MarkovValue
import Canon.Lemmas.StrandChord.PlatHump

/-!
# The weight system of closed braids

The weight system of the closure along a permutation is the trace of the weight followed by the
move of the permutation (`StrandChord.lieWeightSystem_closures_eq_trace`).  For a closed braid
with the inverse zigzag `ν` cabled on all strands it is the trace of `Δ (W ν)` times the operator
of the braid (`StrandChord.coeff_trace_closedBraid`).  For the coil and an irreducible module this
trace is `η ^ m` times the trace of `W ν` (`StrandChord.exists_coil_trace`).
-/

open scoped TensorProduct
open UniversalEnvelopingAlgebra Braid Braid.BraidGroup

noncomputable section

namespace StrandChord

universe u v

attribute [local instance 100] LieRing.ofAssociativeRing

section OneLeg

variable (k : Type u) [CommRing k] (g : Type v) [LieRing g] [LieAlgebra k g]

/-- The tensor power with one factor, read as the algebra. -/
def oneLeg : (⨂[k] (_ : Fin 1), UniversalEnvelopingAlgebra k g) →ₐ[k]
    UniversalEnvelopingAlgebra k g :=
  PiTensorProduct.liftCommute (fun _ => AlgHom.id k _)
    fun i j hij => absurd (Subsingleton.elim i j) hij

/-- The one factor of the tensor power with one factor. -/
theorem oneLeg_single (a : UniversalEnvelopingAlgebra k g) :
    oneLeg k g (PiTensorProduct.singleAlgHom (R := k)
      (A := fun _ : Fin 1 => UniversalEnvelopingAlgebra k g) 0 a) = a :=
  PiTensorProduct.liftCommute_single (ι := Fin 1)
    (A := fun _ => UniversalEnvelopingAlgebra k g) _ _ 0 a

/-- The value on a pure tensor with one factor. -/
theorem oneLeg_tprod (m : Fin 1 → UniversalEnvelopingAlgebra k g) :
    oneLeg k g (PiTensorProduct.tprod k m) = m 0 := by
  have e : PiTensorProduct.singleAlgHom (R := k)
      (A := fun _ : Fin 1 => UniversalEnvelopingAlgebra k g) 0 (m 0) =
      PiTensorProduct.tprod k m := by
    rw [PiTensorProduct.singleAlgHom_apply, MonoidHom.mulSingle_apply]
    exact congrArg _ (funext fun i => by rw [Fin.fin_one_eq_zero i, Pi.mulSingle_eq_same])
  rw [← e, oneLeg_single]

/-- Cabling the one strand onto all strands is the iterated coproduct. -/
theorem pull_const_eq_lift_oneLeg {κ : Type*} [Fintype κ] [DecidableEq κ]
    (x : ⨂[k] (_ : Fin 1), UniversalEnvelopingAlgebra k g) :
    UniversalEnvelopingAlgebra.pull k g (fun _ : κ => some (0 : Fin 1)) x =
      lift k (legSumOn k g κ Finset.univ) (oneLeg k g x) := by
  refine AlgHom.congr_fun (PiTensorProduct.algHom_ext
    (f := UniversalEnvelopingAlgebra.pull k g fun _ : κ => some (0 : Fin 1))
    (g := (lift k (legSumOn k g κ Finset.univ)).comp (oneLeg k g))
    fun j => AlgHom.ext fun a => ?_) x
  rw [Fin.fin_one_eq_zero j]
  simp only [AlgHom.comp_apply]
  rw [oneLeg_single k g a, pull_single k g (fun _ : κ => some (0 : Fin 1)) 0 a]
  congr 4
  exact Finset.filter_true_of_mem fun _ _ => rfl

end OneLeg

section Trace

variable {k : Type u} [Field k] {A : Type*} [Ring A] [Algebra k A] {g : Type v} [LieRing g]
  [LieAlgebra k g] {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V] {N : ℕ}

/-- The weight system of the closure along a permutation is the trace of the weight followed by
the move of the permutation. -/
theorem lieWeightSystem_closures_eq_trace (B : LinearMap.BilinForm k g) (hB : B.lieInvariant g)
    (b : Module.Basis (Fin N) k g) (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0)
    (ρ : g →ₗ⁅k⁆ Module.End k V) (η : A →ₐ[k] Module.End k V) {x : Fin N → A}
    (hx : Raw.IsInvariantFamily k x) (hρ : ∀ a, η (x a) = ρ (b a)) {ι : Type*} [Fintype ι]
    [DecidableEq ι] {m : ℕ} (σ : Equiv.Perm ι) {comp : ι → Fin m} {o : Fin m → List ι}
    (ho : ∀ s i, s ∈ o i ↔ comp s = i) (hnd : ∀ i, (o i).Nodup) (hne : ∀ i, o i ≠ [])
    (hcyc : ∀ i, (o i).map σ.symm = (o i).rotate 1) (X : ChordAlgebra k ι) :
    ChordDiagram.lieWeightSystem B hB b hb ρ m (ChordAlgebra.closures k comp o X) =
      LinearMap.trace k _ (tensorEnd η (ChordAlgebra.lieWeight k hx X) * permEnd σ) := by
  rw [apply_closures_eq_trace b ρ η hx hρ (p := fun _ => 1) (fun _ => IsIdempotentElem.one)
    (fun _ _ => Commute.one_right _)
    (fun _ hw => by simp only [one_mul]; exact ChordAlgebra.lieWeightSystem_of_code B hB b hb ρ hw)
    σ ho hnd hne hcyc, colourEnd_one, one_mul]

variable [CharZero k] {b : Module.Basis (Fin N) k g}
  (hx : Raw.IsInvariantFamily k fun a => UniversalEnvelopingAlgebra.ι k (b a))
  {Φ : CompletedChordAlgebra k (Fin 3)}

/-- The series of `ν`, the inverse of the zigzag of an associator, in the enveloping algebra. -/
def zigzagSeries (Φ : CompletedChordAlgebra k (Fin 3)) :
    PowerSeries (UniversalEnvelopingAlgebra k g) :=
  PowerSeries.map (oneLeg k g).toRingHom
    (CompletedChordAlgebra.lieWeightSeries k hx (Ring.inverse (zigzag k Φ)))

omit [CharZero k] in
/-- The cabled weight of `ν` is its iterated coproduct. -/
theorem lieWeightSeries_pull_inverse_zigzag {κ : Type} [Fintype κ] [DecidableEq κ] :
    CompletedChordAlgebra.lieWeightSeries k hx
        (CompletedChordAlgebra.pull k (fun _ : κ => some 0) (Ring.inverse (zigzag k Φ))) =
      PowerSeries.map (lift k (legSumOn k g κ Finset.univ)).toRingHom
        (zigzagSeries hx Φ) := by
  rw [CompletedChordAlgebra.lieWeightSeries_pull hx, zigzagSeries]
  ext d
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_map]
  exact pull_const_eq_lift_oneLeg k g _

/-- The constant term of the series of `ν` is `1`. -/
theorem coeff_zero_zigzagSeries (h : IsAssociator k Φ) :
    PowerSeries.coeff 0 (zigzagSeries hx Φ) = 1 := by
  rw [zigzagSeries, PowerSeries.coeff_map, CompletedChordAlgebra.coeff_lieWeightSeries,
    component_zero_inverse_zigzag h, map_one, map_one]

omit [CharZero k] in
/-- The counit of the series of `ν` is `1`. -/
theorem counit_coeff_succ_zigzagSeries (i : ℕ) :
    lift k (0 : g →ₗ⁅k⁆ k) (PowerSeries.coeff (i + 1) (zigzagSeries hx Φ)) = 0 := by
  set e := PiTensorProduct.isEmptyEquiv (R := k) (Fin 0)
    (s := fun _ => UniversalEnvelopingAlgebra k g)
  have key : ∀ a, e (lift k (legSumOn k g (Fin 0) Finset.univ) a) = lift k (0 : g →ₗ⁅k⁆ k) a := by
    intro a
    have h0 : lift k (legSumOn k g (Fin 0) Finset.univ) =
        (Algebra.ofId k _).comp (lift k (0 : g →ₗ⁅k⁆ k)) :=
      hom_ext k (LieHom.ext fun z => by simp [legSumOn_apply])
    rw [h0, AlgHom.comp_apply, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one, map_smul,
      PiTensorProduct.one_def, PiTensorProduct.isEmptyEquiv_apply_tprod, smul_eq_mul, mul_one]
  have hd := congrArg (PowerSeries.coeff (i + 1))
    (lieWeightSeries_pull_inverse_zigzag hx (Φ := Φ) (κ := Fin 0))
  rw [CompletedChordAlgebra.coeff_lieWeightSeries, PowerSeries.coeff_map] at hd
  have hzero : ∀ y ∈ ChordAlgebra.degreePart k (Fin 0) (i + 1), y = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨D, hD, rfl⟩ := hy
      rw [Diagram.eq_one_of_isEmpty D, Set.mem_ofPred_eq, Diagram.degree_one] at hD
      omega
    | zero => rfl
    | add y z _ _ hy hz => rw [hy, hz, add_zero]
    | smul r y _ hy => rw [hy, smul_zero]
  rw [hzero _ (GradedCompletion.component_mem _ _), map_zero] at hd
  rw [← key, ← map_zero e, hd]
  rfl

variable (η : UniversalEnvelopingAlgebra k g →ₐ[k] Module.End k V)

/-- The trace of the colours times `Δ (W ν)` times the operator of a braid, term by term: a
functional with the coloured state sums on the closed braid. -/
theorem coeff_trace_colour_closedBraid (ρ : g →ₗ⁅k⁆ Module.End k V)
    (hρ : ∀ z, η (UniversalEnvelopingAlgebra.ι k z) = ρ z) (h : IsAssociator k Φ) {n m : ℕ}
    {p : Fin m → Module.End k V} (hp : ∀ c, IsIdempotentElem (p c))
    (hηp : ∀ c a, Commute (η a) (p c)) {W : ChordDiagram.Space k m →ₗ[k] k}
    (hW : ∀ (w : Fin m → List ℕ) (hw : ChordDiagram.IsCode w),
      W (ChordDiagram.Space.of k (ChordDiagram.OnCircles.mk w hw)) =
        ∑ s : ↥(ChordDiagram.flat w).toFinset → Fin N,
          ∏ c, LinearMap.trace k V (p c * (ChordDiagram.stateOps b ρ w s c).prod))
    (β : BraidGroup n) {comp : Fin n → Fin m} {o : Fin m → List (Fin n)}
    (ho : ∀ s i, s ∈ o i ↔ comp s = i) (hnd : ∀ i, (o i).Nodup) (hne : ∀ i, o i ≠ [])
    (hcyc : ∀ i, (o i).map (toPerm n β).symm = (o i).rotate 1) (d : ℕ) :
    W (ChordAlgebra.closures k comp o
        (GradedCompletion.component (ChordAlgebra.degreePart k (Fin n)) d
          ((braidRep h n β).left.val *
            CompletedChordAlgebra.pull k (fun _ => some 0) (Ring.inverse (zigzag k Φ))))) =
      PowerSeries.coeff d (PowerSeries.mapCoeffs (LinearMap.trace k (⨂[k] (_ : Fin n), V))
        (PowerSeries.C (colourEnd fun s => p (comp s)) * (PowerSeries.map (tensorEnd η).toRingHom
            (PowerSeries.map (lift k (legSumOn k g (Fin n) Finset.univ)).toRingHom
              (zigzagSeries hx Φ)) *
          CompletedChordAlgebra.weightOperator hx η (braidRep h n β)))) := by
  rw [apply_closures_eq_trace b ρ η hx (fun a => hρ (b a)) hp hηp hW (toPerm n β) ho hnd hne
      hcyc, ← CompletedChordAlgebra.coeff_lieWeightSeries,
    ← (CompletedChordAlgebra.commute_pull_const k 0 _ _).eq,
    map_mul (CompletedChordAlgebra.lieWeightSeries k hx),
    lieWeightSeries_pull_inverse_zigzag hx, CompletedChordAlgebra.weightOperator_apply,
    show (braidRep h n β).right = toPerm n β from right_braidRepOfPair _ n β,
    ← mul_assoc (PowerSeries.map (tensorEnd η).toRingHom _), ← map_mul (PowerSeries.map _)]
  simp only [PowerSeries.mapCoeffs, AddMonoidHom.coe_mk, ZeroHom.coe_mk, PowerSeries.coeff_mk,
    PowerSeries.coeff_mul_C, PowerSeries.coeff_map, PowerSeries.coeff_C_mul]
  rfl

/-- The trace of `Δ (W ν)` times the operator of a braid, term by term: the weight system of the
closed braid. -/
theorem coeff_trace_closedBraid (B : LinearMap.BilinForm k g) (hB : B.lieInvariant g)
    (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0) (ρ : g →ₗ⁅k⁆ Module.End k V)
    (hρ : ∀ z, η (UniversalEnvelopingAlgebra.ι k z) = ρ z) (h : IsAssociator k Φ) {n m : ℕ}
    (β : BraidGroup n) {comp : Fin n → Fin m} {o : Fin m → List (Fin n)}
    (ho : ∀ s i, s ∈ o i ↔ comp s = i) (hnd : ∀ i, (o i).Nodup) (hne : ∀ i, o i ≠ [])
    (hcyc : ∀ i, (o i).map (toPerm n β).symm = (o i).rotate 1) (d : ℕ) :
    ChordDiagram.lieWeightSystem B hB b hb ρ m (ChordAlgebra.closures k comp o
        (GradedCompletion.component (ChordAlgebra.degreePart k (Fin n)) d
          ((braidRep h n β).left.val *
            CompletedChordAlgebra.pull k (fun _ => some 0) (Ring.inverse (zigzag k Φ))))) =
      PowerSeries.coeff d (PowerSeries.mapCoeffs (LinearMap.trace k (⨂[k] (_ : Fin n), V))
        (PowerSeries.map (tensorEnd η).toRingHom
            (PowerSeries.map (lift k (legSumOn k g (Fin n) Finset.univ)).toRingHom
              (zigzagSeries hx Φ)) *
          CompletedChordAlgebra.weightOperator hx η (braidRep h n β))) := by
  rw [coeff_trace_colour_closedBraid hx η ρ hρ h (p := fun _ => 1) (fun _ => IsIdempotentElem.one)
    (fun _ _ => Commute.one_right _)
    (fun _ hw => by simp only [one_mul]; exact ChordAlgebra.lieWeightSystem_of_code B hB b hb ρ hw)
    β ho hnd hne hcyc d, colourEnd_one, map_one, one_mul]

/-- The Casimir element of an invariant tensor commutes with the enveloping algebra. -/
theorem commute_sum_mul_self (ht : ∀ z : g, ⁅z, ∑ a, b a ⊗ₜ[k] b a⁆ = 0)
    (a : UniversalEnvelopingAlgebra k g) :
    Commute a (∑ i, UniversalEnvelopingAlgebra.ι k (b i) * UniversalEnvelopingAlgebra.ι k (b i)) :=
  commute_algHom_of_forall (AlgHom.id k _) (fun z => by
    set j := UniversalEnvelopingAlgebra.ι k (L := g)
    set μ := LinearMap.mul' k (UniversalEnvelopingAlgebra k g) ∘ₗ
      TensorProduct.map j.toLinearMap j.toLinearMap
    have key : ∀ t : g ⊗[k] g, μ ⁅z, t⁆ = j z * μ t - μ t * j z := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul p q =>
        simp only [μ, TensorProduct.LieModule.lie_tmul_right, map_add, LinearMap.comp_apply,
          TensorProduct.map_tmul, LinearMap.mul'_apply, LieHom.coe_toLinearMap, LieHom.map_lie,
          Ring.lie_def]
        noncomm_ring
      | add p q hp hq => rw [lie_add, map_add, map_add, hp, hq, mul_add, add_mul]; abel
    have h := key (∑ a, b a ⊗ₜ[k] b a)
    rw [ht, map_zero] at h
    simp only [μ, map_sum, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply,
      LieHom.coe_toLinearMap] at h
    exact (sub_eq_zero.mp h.symm)) a

/-- **The coil.**  On an irreducible module the trace of `Δ (W ν)` times the operator of the coil
on `m + 1` strands is the `m`-th power of a scalar series times the trace of `W ν`. -/
theorem exists_coil_trace [IsAlgClosed k] (B : LinearMap.BilinForm k g) (hB : B.lieInvariant g)
    (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0)
    (ht : ∀ z : g, ⁅z, ∑ a, b a ⊗ₜ[k] b a⁆ = 0) (h : IsAssociator k Φ)
    (hirr : ∀ S : Submodule k V, (∀ a, ∀ w ∈ S, η a w ∈ S) → S = ⊥ ∨ S = ⊤) :
    ∃ a : PowerSeries k, ∀ m i, LinearMap.trace k _ (tensorEnd η (PowerSeries.coeff i
        (PowerSeries.map (lift k (legSumOn k g (Fin (m + 1)) Finset.univ)).toRingHom
            (zigzagSeries hx Φ) *
          CompletedChordAlgebra.lieWeightSeries k hx
            (braidRep h (m + 1) (BraidRep.coil m)).left.val)) *
          permEnd (finRotate (m + 1))) =
      PowerSeries.coeff i (a ^ m * PowerSeries.mk fun j =>
        LinearMap.trace k V (η (PowerSeries.coeff j (zigzagSeries hx Φ)))) := by
  set C := ∑ i, UniversalEnvelopingAlgebra.ι k (b i) * UniversalEnvelopingAlgebra.ι k (b i)
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : k, η C = algebraMap k _ c₀ := by
    rcases subsingleton_or_nontrivial V with hV | hV
    · exact ⟨0, Subsingleton.elim _ _⟩
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (η C)
    refine ⟨c, LinearMap.ext fun w => ?_⟩
    rcases hirr ((η C).eigenspace c) (fun a v hv => by
      rw [Module.End.mem_eigenspace_iff] at hv ⊢
      rw [← Module.End.mul_apply, ← map_mul, ← (commute_sum_mul_self ht a).eq, map_mul,
        Module.End.mul_apply, hv, map_smul]) with h0 | h0
    · exact absurd h0 hc
    · rw [Module.algebraMap_end_apply]
      exact Module.End.mem_eigenspace_iff.mp (h0 ▸ Submodule.mem_top)
  refine ⟨PowerSeries.halfExp k c₀, fun m i => ?_⟩
  let ρ : g →ₗ⁅k⁆ Module.End k V :=
    (AlgHom.toLieHom η).comp (UniversalEnvelopingAlgebra.ι k)
  have hcyc : ∀ _ : Fin 1, (List.finRange (m + 1)).reverse.map
      (toPerm (m + 1) (BraidRep.coil m)).symm = (List.finRange (m + 1)).reverse.rotate 1 := by
    intro _
    rw [BraidRep.toPerm_coil]
    exact map_symm_finRotate_reverse_finRange m
  have hit : ∀ j, j ≤ m →
      ((⇑(finRotate (m + 1))⁻¹)^[j] (Fin.last m)).val = m - j := by
    intro j
    induction j with
    | zero => simp
    | succ j ihj =>
      intro hj
      set z := (⇑(finRotate (m + 1))⁻¹)^[j] (Fin.last m) with hz
      have hz' := ihj (by omega)
      have hw : (finRotate (m + 1))⁻¹ z = ⟨m - (j + 1), by omega⟩ := by
        rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]
        ext
        rw [coe_finRotate_of_ne_last (fun e => by
          have := congrArg Fin.val e
          simp at this; omega), hz']
        simp
        omega
      rw [Function.iterate_succ_apply', ← hz, hw]
  have hiter : List.iterate (⇑(toPerm (m + 1) (BraidRep.coil m))⁻¹) (Fin.last m)
      (Fintype.card (Fin (m + 1))) = (List.finRange (m + 1)).reverse := by
    refine List.ext_getElem (by simp) fun j h₁ h₂ => Fin.ext ?_
    simp only [List.length_iterate, Fintype.card_fin] at h₁
    simp only [List.getElem_iterate, BraidRep.toPerm_coil, List.getElem_reverse,
      List.getElem_finRange, Fin.val_cast, List.length_finRange]
    rw [hit j (by omega)]
    omega
  have hL := coeff_trace_closedBraid hx η B hB hb ρ (fun z => rfl) h (BraidRep.coil m)
    (comp := fun _ => 0) (o := fun _ => (List.finRange (m + 1)).reverse)
    (fun a j => by simp [Subsingleton.elim j 0]) (fun _ => List.nodup_reverse.mpr
      (List.nodup_finRange _)) (fun _ => by simp) hcyc i
  rw [ChordAlgebra.closures_eq_closure k (fun s => by simp), ← hiter] at hL
  have hcoil := BraidRep.closurePerm_component_braidRep_coil h m i (Fin.last m)
  rw [ChordAlgebra.closurePerm] at hcoil
  rw [hcoil, ← ChordAlgebra.closures_eq_closure k (comp := fun _ : Fin 1 => (0 : Fin 1))
      (o := fun _ => [(0 : Fin 1)]) (fun s => by simp [Fin.fin_one_eq_zero s]),
    lieWeightSystem_closures_eq_trace B hB b hb ρ η hx (fun a => rfl) (1 : Equiv.Perm (Fin 1))
      (comp := fun _ => 0) (o := fun _ => [0])
      (fun s j => by simp [Fin.fin_one_eq_zero s, Subsingleton.elim j 0])
      (fun _ => List.nodup_singleton _) (fun _ => List.cons_ne_nil _ _) (fun _ => rfl),
    map_one, mul_one, CompletedChordAlgebra.weightOperator_apply,
    show (braidRep h (m + 1) (BraidRep.coil m)).right = finRotate (m + 1) from
      (right_braidRepOfPair _ _ _).trans (BraidRep.toPerm_coil m), ← mul_assoc, ← map_mul] at hL
  refine Eq.trans ?_ hL.symm |>.trans ?_
  · simp only [PowerSeries.mapCoeffs, AddMonoidHom.coe_mk, ZeroHom.coe_mk, PowerSeries.coeff_mk,
      PowerSeries.coeff_mul_C, PowerSeries.coeff_map]
    rfl
  -- the one-strand side
  have hone : ∀ y, LinearMap.trace k _ (tensorEnd η y) =
      LinearMap.trace k V (η (oneLeg k g y)) := by
    intro y
    induction y using PiTensorProduct.induction_on with
    | smul_tprod r a =>
      have := trace_tensorEnd_tprod_mul_permEnd η (1 : Equiv.Perm (Fin 1)) a
        (comp := fun _ => (0 : Fin 1)) (o := fun _ => [0])
        (fun s j => by simp [Fin.fin_one_eq_zero s, Subsingleton.elim j 0])
        (fun _ => List.nodup_singleton _) (fun _ => List.cons_ne_nil _ _) (fun _ => rfl)
      rw [map_one, mul_one] at this
      rw [map_smul, map_smul, this, map_smul, map_smul, map_smul, oneLeg_tprod]
      simp
    | add y z hy hz => simp only [map_add, hy, hz]
  set a₁ : k := algebraMap ℚ k ((m : ℚ) / 2)
  have hchord : oneLeg k g (ChordAlgebra.lieWeight k hx
      (ChordAlgebra.of k (Fin 1) (Diagram.chord 0 0))) = C := by
    rw [ChordAlgebra.lieWeight_of, Diagram.chord]
    set e : Unit × Bool → Fin 1 × ℕ := fun p => if p.2 then (0, 1) else (0, 0) with he_def
    have he : Function.Injective e := by
      rintro ⟨⟨⟩, c⟩ ⟨⟨⟩, d⟩ h
      cases c <;> cases d <;> simp [he_def] at h ⊢
    rw [Diagram.lieValue_ofRaw _ he (H := 2) (by
      ext c
      simp only [he_def, Finset.coe_singleton, Set.mem_singleton_iff, Set.range_const, if_false,
        if_true, Bool.false_eq_true]) (by rintro ⟨_, c⟩; cases c <;> simp [he_def]),
      Raw.stateSum, map_sum]
    refine (Equiv.sum_comp (Equiv.funUnique Unit (Fin N)).symm _).symm.trans
      (Finset.sum_congr rfl fun j _ => ?_)
    rw [Raw.tensorVal, oneLeg_tprod, Raw.strandProd_succ, Raw.strandProd_succ, Raw.strandProd_zero,
      mul_one]
    exact congrArg₂ (· * ·) (Raw.stateLabel_apply he _ _ ((), true))
      (Raw.stateLabel_apply he _ _ ((), false))
  have hexp : ∀ j, η (oneLeg k g (PowerSeries.coeff j (CompletedChordAlgebra.lieWeightSeries k hx
      (GradedCompletion.exp (a₁ • CompletedChordAlgebra.ofDiagram k
        (Diagram.chord (0 : Fin 1) 0)))))) =
      algebraMap k _ (PowerSeries.coeff j (PowerSeries.halfExp k c₀ ^ m)) := by
    intro j
    have hdeg : (Diagram.chord (0 : Fin 1) 0).degree = 1 := by
      rw [Diagram.degree, Diagram.chords_chord_diag, Finset.card_singleton]
    have hmem : a₁ • ChordAlgebra.of k (Fin 1) (Diagram.chord (0 : Fin 1) 0) ∈
        ChordAlgebra.degreePart k (Fin 1) 1 :=
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hdeg, rfl⟩)
    have he : a₁ • CompletedChordAlgebra.ofDiagram k (Diagram.chord (0 : Fin 1) 0) =
        GradedCompletion.ofHomogeneous (ChordAlgebra.degreePart k (Fin 1)) 1 ⟨_, hmem⟩ := by
      refine GradedCompletion.ext fun d => ?_
      rw [map_smul, CompletedChordAlgebra.component_ofDiagram, hdeg,
        GradedCompletion.component_ofHomogeneous]
      split_ifs with hd
      · rfl
      · exact smul_zero _
    have hpow : PowerSeries.halfExp k c₀ ^ m = PowerSeries.halfExp k ((m : k) * c₀) := by
      clear he hmem hL hcoil hiter hcyc hit a₁
      induction m with
      | zero => rw [pow_zero, Nat.cast_zero, zero_mul, PowerSeries.halfExp_zero]
      | succ m ihm =>
        rw [pow_succ, ihm, ← PowerSeries.halfExp_add k (Commute.all _ _), Nat.cast_succ, add_mul,
          one_mul]
    rw [CompletedChordAlgebra.coeff_lieWeightSeries, he,
      GradedCompletion.component_exp_ofHomogeneous_one, hpow, PowerSeries.coeff_halfExp]
    simp only [map_smul, map_pow, hchord, hc₀]
    simp only [smul_eq_mul, Algebra.smul_def (A := Module.End k V), ← map_mul, ← map_pow]
    congr 1
    simp only [a₁, mul_pow, div_eq_mul_inv, mul_inv, inv_pow, eq_ratCast, Rat.cast_mul,
      Rat.cast_inv, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat]
    ring
  rw [← CompletedChordAlgebra.coeff_lieWeightSeries, hone, map_mul, PowerSeries.coeff_mul,
    PowerSeries.coeff_mul, ← Finset.Nat.sum_antidiagonal_swap, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_mul, map_mul, hexp, ← Algebra.commutes, ← Algebra.smul_def, map_smul, smul_eq_mul,
    PowerSeries.coeff_mk, zigzagSeries, PowerSeries.coeff_map]
  rfl

end Trace

end StrandChord

end
