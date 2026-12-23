import Canon.Lemmas.FormalHom.Basic
import Canon.Lemmas.GroupTheory.IterateCycle
import Canon.Lemmas.Lie.EndTraceForm
import Canon.Lemmas.StrandChord.LieWeight.ColourTrace
import Canon.Lemmas.StrandChord.LieWeight.QuantumTrace
import Canon.Lemmas.StrandChord.MarkovValue
import Canon.Lemmas.StrandChord.PlatHump
import Canon.MelvinMorton.AlexanderConway

/-!
# The skein relation for the Lie algebra of all endomorphisms

For the Lie algebra of all endomorphisms of `V`, with the trace form, a chord between two strands
exchanges two factors of the tensor power of `V`.  So the operators of a crossing and of its inverse
in the braid representation of an associator differ by the scalar series `e^{h/2} - e^{-h/2}`.  The
traces of the operators of a braid, times a formal sum cabled onto all strands, are a class function
with this skein relation.

## Main definitions

* `StrandChord.closedTrace`: the series of these traces.

## Main statements

* `StrandChord.tensorEnd_lieWeight_chord`: a chord exchanges two factors.
* `StrandChord.closedTrace_mul_comm`, `StrandChord.closedTrace_skein`: the class function and its
  skein relation.
* `StrandChord.coeff_closedTrace`: for a knot the traces are the weights of the closure.
-/

open scoped TensorProduct
open LieModule SemidirectProduct Braid

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace StrandChord

open CompletedChordAlgebra

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V] {N : ℕ}
  {b : Module.Basis (Fin N) k (Module.End k V)}
  (hx : Raw.IsInvariantFamily k fun a => UniversalEnvelopingAlgebra.ι k (b a))
  {η : UniversalEnvelopingAlgebra k (Module.End k V) →ₐ[k] Module.End k V}

section Chord

variable [FiniteDimensional k V]
  (hb : ∀ i j, traceForm k (Module.End k V) V (b i) (b j) = if i = j then 1 else 0)
  (hη : ∀ f, η (UniversalEnvelopingAlgebra.ι k f) = f)

include hb hη

/-- **A chord between two strands exchanges the two factors.** -/
theorem tensorEnd_lieWeight_chord {ι : Type*} [DecidableEq ι] {i j : ι} (hij : i ≠ j) :
    tensorEnd η (ChordAlgebra.lieWeight k hx (ChordAlgebra.of k ι (Diagram.chord i j))) =
      permEnd (Equiv.swap i j) := by
  rw [ChordAlgebra.lieWeight_chord hx hij, map_sum]
  refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
  let F : V →ₗ[k] V →ₗ[k] ⨂[k] _ : ι, V := LinearMap.mk₂ k
    (fun u u' => PiTensorProduct.tprod k (Function.update (Function.update v i u) j u'))
    (fun u₁ u₂ u' => by simp only [Function.update_comm hij, MultilinearMap.map_update_add])
    (fun c u u' => by simp only [Function.update_comm hij, MultilinearMap.map_update_smul])
    (fun u u₁ u₂ => by simp only [MultilinearMap.map_update_add])
    (fun c u u' => by simp only [MultilinearMap.map_update_smul])
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.sum_apply, tensorEnd_tprod]
  refine (Finset.sum_congr rfl fun a _ => congrArg (PiTensorProduct.tprod k)
    (funext fun s => ?_)).trans ((sum_apply_apply_of_orthonormal hb F (v i) (v j)).trans ?_)
  · by_cases hj : s = j
    · subst hj
      simp only [Function.update_self, hη]
    · by_cases hi : s = i
      · subst hi
        simp only [Function.update_of_ne hj, Function.update_self, hη]
      · simp only [Function.update_of_ne hj, Function.update_of_ne hi, map_one,
          Module.End.one_apply]
  · refine Eq.trans (congrArg (PiTensorProduct.tprod k) (funext fun s => ?_))
      (PiTensorProduct.reindex_tprod (R := k) (s := fun _ => V) (Equiv.swap i j) v).symm
    rw [Equiv.symm_swap, Equiv.swap_apply_def]
    by_cases hj : s = j
    · subst hj
      rw [Function.update_self, if_neg (Ne.symm hij), if_pos rfl]
    · by_cases hi : s = i
      · subst hi
        rw [Function.update_of_ne hj, Function.update_self, if_pos rfl]
      · rw [Function.update_of_ne hj, Function.update_of_ne hi, if_neg hi, if_neg hj]

variable [CharZero k]

/-- The operators of the exponential of a multiple of a chord between two strands. -/
theorem tensorEnd_coeff_exp_chord {ι : Type*} [DecidableEq ι] {i j : ι} (hij : i ≠ j) (c : ℚ)
    (d : ℕ) : tensorEnd η (PowerSeries.coeff d (lieWeightSeries k hx
      (GradedCompletion.exp (algebraMap ℚ k c • ofDiagram k (Diagram.chord i j))))) =
      algebraMap ℚ k (c ^ d * (d.factorial : ℚ)⁻¹) • permEnd (Equiv.swap i j) ^ d := by
  have hmem : algebraMap ℚ k c • ChordAlgebra.of k ι (Diagram.chord i j) ∈
      ChordAlgebra.degreePart k ι 1 :=
    Submodule.smul_mem _ _ (ChordAlgebra.of_chord_mem_degreePart k _ _)
  have e : algebraMap ℚ k c • ofDiagram k (Diagram.chord i j) =
      GradedCompletion.ofHomogeneous (ChordAlgebra.degreePart k ι) 1 ⟨_, hmem⟩ := by
    refine GradedCompletion.ext fun d => ?_
    rw [map_smul, component_ofDiagram, Diagram.degree_chord,
      GradedCompletion.component_ofHomogeneous]
    split_ifs
    · rfl
    · exact smul_zero _
  rw [coeff_lieWeightSeries, e, GradedCompletion.component_exp_ofHomogeneous_one]
  simp only [map_smul, map_pow, smul_pow, smul_smul, tensorEnd_lieWeight_chord hx hb hη hij]
  rw [map_mul, map_pow, mul_comm]

variable {n : ℕ}

/-- The operator of a crossing minus that of the inverse crossing is `e^{h/2} - e^{-h/2}`. -/
theorem weightOperator_crossing_sub {i j : Fin n} (hij : i ≠ j) :
    weightOperator hx η (inl (rMatrix k i j) * inr (Equiv.swap i j)) -
      weightOperator hx η (inl (rMatrix k i j) * inr (Equiv.swap i j))⁻¹ =
    PowerSeries.map (algebraMap k (Module.End k (⨂[k] _ : Fin n, V)))
      (PowerSeries.map (algebraMap ℚ k) MelvinMorton.expHalfSub) := by
  set P : Module.End k (⨂[k] _ : Fin n, V) := permEnd (Equiv.swap i j) with hP
  have hPP : P * P = 1 := by rw [hP, ← map_mul, Equiv.swap_mul_self, map_one]
  have h1 : (rMatrix k i j).val =
      GradedCompletion.exp (algebraMap ℚ k 2⁻¹ • ofDiagram k (Diagram.chord i j)) := rfl
  have h2 : ((rMatrix k i j)⁻¹).val =
      GradedCompletion.exp (algebraMap ℚ k (-2⁻¹) • ofDiagram k (Diagram.chord i j)) := by
    rw [map_neg, neg_smul]
    rfl
  rw [mul_inv_rev, ← map_inv, ← map_inv, Equiv.swap_inv, map_mul, map_mul]
  simp only [weightOperator_apply, left_inl, right_inl, left_inr, right_inr, Units.val_one, map_one,
    mul_one, one_mul, h1, h2]
  ext d : 1
  have hz : PowerSeries.coeff d MelvinMorton.expHalfSub =
      2⁻¹ ^ d * (d.factorial : ℚ)⁻¹ - (-2⁻¹) ^ d * (d.factorial : ℚ)⁻¹ := by
    rw [MelvinMorton.expHalfSub, map_sub, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale,
      PowerSeries.coeff_exp, neg_div, one_div, Algebra.algebraMap_self, RingHom.id_apply, one_div]
  have hE : ∀ c : ℚ, PowerSeries.coeff d (PowerSeries.map (tensorEnd η).toRingHom
      (lieWeightSeries k hx (GradedCompletion.exp
        (algebraMap ℚ k c • ofDiagram k (Diagram.chord i j))))) =
      algebraMap ℚ k (c ^ d * (d.factorial : ℚ)⁻¹) • P ^ d :=
    fun c => tensorEnd_coeff_exp_chord hx hb hη hij c d
  rw [map_sub, PowerSeries.coeff_mul_C, PowerSeries.coeff_C_mul, hE, hE, ← hP, smul_mul_assoc,
    mul_smul_comm, ← pow_succ, ← pow_succ', PowerSeries.coeff_map, PowerSeries.coeff_map, hz,
    map_sub, map_sub]
  rcases Nat.even_or_odd d with hd | hd
  · rw [hd.neg_pow, sub_self, sub_self]
  · obtain ⟨m, hm⟩ := hd.add_one
    rw [hm, ← two_mul, pow_mul, pow_two, hPP, one_pow, ← Algebra.algebraMap_eq_smul_one,
      ← Algebra.algebraMap_eq_smul_one]

/-- **The skein relation of the braid representation.** -/
theorem weightOperator_braidRep_σ_sub {Φ : CompletedChordAlgebra k (Fin 3)} (h : IsAssociator k Φ)
    (i : Fin (n - 1)) :
    weightOperator hx η (braidRep h n (BraidGroup.σ i)) -
      weightOperator hx η (braidRep h n (BraidGroup.σ i))⁻¹ =
    PowerSeries.map (algebraMap k (Module.End k (⨂[k] _ : Fin n, V)))
      (PowerSeries.map (algebraMap ℚ k) MelvinMorton.expHalfSub) := by
  have hi := i.isLt
  set a : Fin n := ⟨i.val, by omega⟩ with ha
  set c : Fin n := ⟨i.val + 1, by omega⟩ with hc
  have hac : a ≠ c := fun e => by simp [ha, hc] at e
  have hr : pullU k (BraidRep.pair n i.val) (rMatrix k (0 : Fin 2) 1) = rMatrix k a c := by
    refine pullU_rMatrix_of_filter k _ (by decide) ?_ ?_
    · ext s
      rw [Finset.mem_filter, Finset.mem_singleton, Fin.ext_iff, BraidRep.pair, ha]
      split_ifs <;> simp_all
    · ext s
      rw [Finset.mem_filter, Finset.mem_singleton, Fin.ext_iff, BraidRep.pair, hc]
      split_ifs <;> simp_all
  have hz := weightOperator_crossing_sub hx hb hη hac
  rw [braidRep, braidRepOfPair_σ, BraidRep.gen, hr,
    show BraidGroup.adjSwap n i = Equiv.swap a c from rfl]
  set W := weightOperator hx η (n := n)
  set p := (inl (pullU k (BraidRep.cab n i.val) h.unit) :
    (CompletedChordAlgebra k (Fin n))ˣ ⋊[permAut k (Fin n)] Equiv.Perm (Fin n))
  set q := inl (rMatrix k a c) * inr (Equiv.swap a c)
  have e : (p⁻¹ * q * p)⁻¹ = p⁻¹ * q⁻¹ * p := by group
  have e' : ∀ r, W (p⁻¹ * r * p) = W p⁻¹ * W r * W p := fun r => by rw [W.map_mul, W.map_mul]
  rw [e, e', e', ← sub_mul, ← mul_sub, hz, ← (FormalHom.commute_map_algebraMap _ _).eq, mul_assoc,
    ← W.map_mul, inv_mul_cancel, W.map_one, mul_one]

end Chord

section Trace

variable {n : ℕ}

/-- A formal sum on one strand, cabled onto all strands, commutes with the pairs of a formal sum and
a permutation. -/
theorem commute_inl_pullU_const (u : (CompletedChordAlgebra k (Fin 1))ˣ)
    (p : (CompletedChordAlgebra k (Fin n))ˣ ⋊[permAut k (Fin n)] Equiv.Perm (Fin n)) :
    Commute (inl (pullU k (fun _ => some 0) u)) p := by
  rw [← inl_left_mul_inr_right p]
  exact commute_inl_mul_inr (Units.ext (commute_pull_const k 0 u.val p.left.val))
    (Units.ext (permute_pull_const k 0 p.right u.val))

variable [CharZero k]

/-- The traces, term by term, of the operators of a braid times a formal sum `u` that is cabled
onto all strands. -/
def closedTrace (η : UniversalEnvelopingAlgebra k (Module.End k V) →ₐ[k] Module.End k V)
    {Φ : CompletedChordAlgebra k (Fin 3)} (h : IsAssociator k Φ)
    (u : (CompletedChordAlgebra k (Fin 1))ˣ) (β : BraidGroup n) : PowerSeries k :=
  PowerSeries.mapCoeffs (LinearMap.trace k (⨂[k] (_ : Fin n), V))
    (weightOperator hx η (inl (pullU k (fun _ => some 0) u) * braidRep h n β))

variable {Φ : CompletedChordAlgebra k (Fin 3)} (h : IsAssociator k Φ)
  (u : (CompletedChordAlgebra k (Fin 1))ˣ)

/-- The traces are a class function. -/
theorem closedTrace_mul_comm (β γ : BraidGroup n) :
    closedTrace hx η h u (β * γ) = closedTrace hx η h u (γ * β) := by
  unfold closedTrace
  set c := (inl (pullU k (fun _ => some 0) u) :
    (CompletedChordAlgebra k (Fin n))ˣ ⋊[permAut k (Fin n)] Equiv.Perm (Fin n))
  have e1 : c * braidRep h n (β * γ) = c * braidRep h n β * braidRep h n γ := by
    rw [(braidRep h n).map_mul, mul_assoc]
  have e2 : c * braidRep h n (γ * β) = braidRep h n γ * (c * braidRep h n β) := by
    rw [(braidRep h n).map_mul, ← mul_assoc, ← mul_assoc,
      (commute_inl_pullU_const u (braidRep h n γ)).eq]
  rw [e1, e2, (weightOperator hx η).map_mul _ (braidRep h n γ),
    (weightOperator hx η).map_mul (braidRep h n γ), trace_series_mul_comm]

variable [FiniteDimensional k V]
  (hb : ∀ i j, traceForm k (Module.End k V) V (b i) (b j) = if i = j then 1 else 0)
  (hη : ∀ f, η (UniversalEnvelopingAlgebra.ι k f) = f)

include hb hη in
/-- **The skein relation of the traces.** -/
theorem closedTrace_skein (β γ : BraidGroup n) (i : Fin (n - 1)) :
    closedTrace hx η h u (β * BraidGroup.σ i * γ) -
        closedTrace hx η h u (β * (BraidGroup.σ i)⁻¹ * γ) =
      PowerSeries.map (algebraMap ℚ k) MelvinMorton.expHalfSub *
        closedTrace hx η h u (β * γ) := by
  unfold closedTrace
  set c := (inl (pullU k (fun _ => some 0) u) :
    (CompletedChordAlgebra k (Fin n))ˣ ⋊[permAut k (Fin n)] Equiv.Perm (Fin n))
  set W := weightOperator hx η (n := n)
  have e : ∀ s : BraidGroup n, W (c * braidRep h n (β * s * γ)) =
      W (c * braidRep h n β) * W (braidRep h n s) * W (braidRep h n γ) := fun s => by
    rw [(braidRep h n).map_mul, (braidRep h n).map_mul, ← mul_assoc, ← mul_assoc, W.map_mul,
      W.map_mul]
  have e' : W (c * braidRep h n (β * γ)) = W (c * braidRep h n β) * W (braidRep h n γ) := by
    rw [(braidRep h n).map_mul, ← mul_assoc, W.map_mul]
  rw [← map_sub, e, e, e', ← sub_mul, ← mul_sub, (braidRep h n).map_inv,
    weightOperator_braidRep_σ_sub hx hb hη h i, ← (FormalHom.commute_map_algebraMap _ _).eq,
    mul_assoc]
  ext d
  simp only [PowerSeries.mapCoeffs, AddMonoidHom.coe_mk, ZeroHom.coe_mk, PowerSeries.coeff_mk]
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, ← Algebra.smul_def, map_smul, smul_eq_mul]

include hη in
/-- **The traces of a braid that closes to a knot** are the weights of the closure. -/
theorem coeff_closedTrace {β : BraidGroup n} {x₀ : Fin n}
    (hβ : ∀ y, (BraidGroup.toPerm n β)⁻¹.SameCycle x₀ y) (d : ℕ) :
    PowerSeries.coeff d (closedTrace hx η h u β) =
      ChordDiagram.lieWeightSystem _ (traceForm_lieInvariant k _ V) b hb LieHom.id 1
        (ChordAlgebra.closurePerm k (BraidGroup.toPerm n β) x₀
          (GradedCompletion.component (ChordAlgebra.degreePart k (Fin n)) d
            ((braidRep h n β).left.val * pull k (fun _ => some 0) u.val))) := by
  obtain ⟨o, ho⟩ : ∃ o, o = List.iterate (⇑(BraidGroup.toPerm n β)⁻¹) x₀ (Fintype.card (Fin n)) :=
    ⟨_, rfl⟩
  have hmem : ∀ k, k ∈ o := ho ▸ Equiv.Perm.mem_iterate_of_sameCycle hβ
  have hrot : o.map (BraidGroup.toPerm n β).symm = o.rotate 1 := by
    have hper := Equiv.Perm.iterate_card_apply_of_mem (ho ▸ hmem)
    rw [ho]
    refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
    rw [List.getElem_map, List.getElem_rotate, List.getElem_iterate, List.getElem_iterate,
      List.length_iterate, Function.IsPeriodicPt.iterate_mod_apply hper,
      Function.iterate_succ_apply']
    rfl
  rw [ChordAlgebra.closurePerm, ← ho, ← ChordAlgebra.closures_eq_closure k
    (comp := fun _ : Fin n => (0 : Fin 1)) (o := fun _ => o) hmem,
    apply_closures_eq_trace b LieHom.id η hx (fun a => hη (b a)) (p := fun _ => 1)
      (fun _ => IsIdempotentElem.one) (fun _ _ => Commute.one_right _)
      (fun _ hw => by
        simp only [one_mul]
        exact ChordAlgebra.lieWeightSystem_of_code _ _ b hb LieHom.id hw)
      (BraidGroup.toPerm n β) (fun s i => by simp [hmem s, Subsingleton.elim i 0])
      (fun _ => ho ▸ Equiv.Perm.nodup_iterate_of_mem (ho ▸ hmem))
      (fun _ => List.ne_nil_of_mem (hmem x₀)) (fun _ => hrot), colourEnd_one, one_mul]
  unfold closedTrace
  rw [weightOperator_apply]
  simp only [PowerSeries.mapCoeffs, AddMonoidHom.coe_mk, ZeroHom.coe_mk, PowerSeries.coeff_mk,
    PowerSeries.coeff_mul_C, PowerSeries.coeff_map]
  rw [mul_right, right_inl, one_mul, mul_left, left_inl, right_inl, map_one, MulAut.one_apply,
    show (braidRep h n β).right = BraidGroup.toPerm n β from right_braidRepOfPair _ n β,
    coeff_lieWeightSeries, Units.val_mul,
    ← (commute_pull_const k 0 u.val (braidRep h n β).left.val).eq]
  rfl

end Trace

end StrandChord

end
