import Canon.Lemmas.QuantumGroup.Positivity.Configuration.DiagonalWeights
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# The diagonal class is polynomial in the generators at the two points

The weights of a configuration are differences of picked coordinates, and each picked coordinate
is a difference of two generators at its point.  Symmetric expressions in the varying sets of
weights are handled by monic families of polynomials.  So the diagonal class is a finite sum of
products of a polynomial at the first point and a polynomial at the second.

* `HodgeRiemann.Configuration.exists_sum_mul_eq_diagonalWeight`: that decomposition.
-/

open MvPolynomial

namespace HodgeRiemann

namespace Configuration

variable {X V : Type} [Fintype X] [DecidableEq X] [DecidableEq V] (c : Configuration X V)
  {k : ℕ} (arr : Fin k → c.Arrow)

/-- The value of a generator at a fixed point. -/
noncomputable def genValue (p : c.Point arr) (g : c.Gen) : MvPolynomial (c.Param k) ℝ :=
  c.value arr p (MvPolynomial.X g)

/-- The functions of two fixed points that are polynomial in the generators at both. -/
noncomputable def pairFunctions :
    Subalgebra (MvPolynomial (c.Param k) ℝ)
      (c.Point arr × c.Point arr → MvPolynomial (c.Param k) ℝ) :=
  (MvPolynomial.aeval (R := MvPolynomial (c.Param k) ℝ)
    (Sum.elim (fun g pq => c.genValue arr pq.1 g) fun g pq => c.genValue arr pq.2 g)).range

theorem genValue_fst_mem (g : c.Gen) :
    (fun pq : c.Point arr × c.Point arr => c.genValue arr pq.1 g) ∈ c.pairFunctions arr :=
  ⟨MvPolynomial.X (Sum.inl g), MvPolynomial.aeval_X _ _⟩

theorem genValue_snd_mem (g : c.Gen) :
    (fun pq : c.Point arr × c.Point arr => c.genValue arr pq.2 g) ∈ c.pairFunctions arr :=
  ⟨MvPolynomial.X (Sum.inr g), MvPolynomial.aeval_X _ _⟩

theorem const_mem (a : MvPolynomial (c.Param k) ℝ) :
    (fun _ : c.Point arr × c.Point arr => a) ∈ c.pairFunctions arr :=
  (c.pairFunctions arr).algebraMap_mem a

section Side

variable {arr} (sel : c.Point arr × c.Point arr → c.Point arr)
  (hsel : ∀ g, (fun pq => c.genValue arr (sel pq) g) ∈ c.pairFunctions arr)

include hsel

theorem chern_mem {v : V} (o : Option (Fin c.numNodes))
    (ho : ∀ s, o = some s → c.nodeBlock s = v) :
    (fun pq => c.chern (k := k) (sel pq).1.1.2 v o) ∈ c.pairFunctions arr := by
  cases o with
  | none => simpa [chern, upSet] using c.const_mem arr 0
  | some s => simpa [genValue, value, ho s rfl] using hsel (Sum.inl s)

theorem coord_group_mem (g : Fin c.numGroups) :
    (fun pq => (MvPolynomial.X (Sum.inl ((sel pq).1.1.1 g)) : MvPolynomial (c.Param k) ℝ)) ∈
      c.pairFunctions arr := by
  have h := hsel (Sum.inr (Sum.inl g))
  cases hd : c.isDual g with
  | true => simpa [genValue, value, hd] using h
  | false =>
    have h' := (c.pairFunctions arr).neg_mem h
    simpa [genValue, value, hd, Pi.neg_def] using h'

theorem coord_pick_mem (hc : c.IsValid) (r : Fin c.numNodes) :
    (fun pq => (MvPolynomial.X (Sum.inl ((sel pq).1.1.2 r)) : MvPolynomial (c.Param k) ℝ)) ∈
      c.pairFunctions arr := by
  convert (c.pairFunctions arr).sub_mem
    (c.chern_mem sel hsel (v := c.nodeBlock r) (some r) (fun s hs => by rw [Option.some.inj hs]))
    (c.chern_mem sel hsel (c.up r) (hc.up_block r)) using 1
  funext pq
  have hp := c.pick_mem_upSet (sel pq).1 r
  have hU := upSet_subset_blockSet hc (sel pq).1.1.2 (hc.up_block r)
  have hk : c.upSet (sel pq).1.1.2 (c.nodeBlock r) (some r) =
      (c.upSet (sel pq).1.1.2 (c.nodeBlock r) (c.up r)).erase ((sel pq).1.1.2 r) :=
    c.kernel_eq _ r
  rw [Pi.sub_apply, chern_sub_chern c _ _ (hk ▸ Finset.erase_subset _ _) hU, hk,
    Finset.sdiff_erase_self hp, Finset.sum_singleton]

theorem root_mem (harr : ∀ a, (arr a).IsValid) (e : Option (c.Entry arr)) :
    (fun pq => c.root arr (sel pq).1 e) ∈ c.pairFunctions arr := by
  rcases e with _ | ⟨a, ⟨r, s⟩, h⟩
  · exact c.const_mem arr 0
  · exact (c.pairFunctions arr).sub_mem ((c.pairFunctions arr).sub_mem
      ((c.pairFunctions arr).sub_mem (c.chern_mem sel hsel _ ((harr a).src_block _))
        (c.chern_mem sel hsel _ ((harr a).src_block _)))
      ((c.pairFunctions arr).sub_mem (c.chern_mem sel hsel _ ((harr a).tgt_block _))
        (c.chern_mem sel hsel _ ((harr a).tgt_block _)))) (c.const_mem arr _)

/-- The signed coordinates of a kernel form a monic family. -/
theorem isMonicFamily_kernel (hc : c.IsValid) (σ : MvPolynomial (c.Param k) ℝ)
    (r : Fin c.numNodes) : IsMonicFamily (c.pairFunctions arr) fun pq =>
      ∏ x ∈ c.kernel (sel pq).1.1.2 r,
        (Polynomial.X + Polynomial.C (σ * MvPolynomial.X (Sum.inl x))) := by
  induction r using WellFoundedLT.induction with
  | _ r ih =>
    have hup : IsMonicFamily (c.pairFunctions arr) fun pq =>
        ∏ x ∈ c.upSet (sel pq).1.1.2 (c.nodeBlock r) (c.up r),
          (Polynomial.X + Polynomial.C (σ * MvPolynomial.X (Sum.inl x))) := by
      cases hu : c.up r with
      | none =>
        exact IsMonicFamily.prod fun x _ => IsMonicFamily.X_add_C (c.const_mem arr _)
      | some s => exact ih s (c.up_lt r s hu)
    refine (IsMonicFamily.X_add_C ((c.pairFunctions arr).mul_mem (c.const_mem arr σ)
      (c.coord_pick_mem sel hsel hc r))).of_mul_eq hup fun pq => ?_
    rw [kernel_eq]
    exact Finset.mul_prod_erase _
      (fun x => Polynomial.X + Polynomial.C (σ * MvPolynomial.X (Sum.inl x)))
      (c.pick_mem_upSet (sel pq).1 r)

/-- The signed coordinates between `low` and a node form a monic family. -/
theorem isMonicFamily_kernel_sdiff_lowSet (hc : c.IsValid) (σ : MvPolynomial (c.Param k) ℝ)
    (r : Fin c.numNodes) : IsMonicFamily (c.pairFunctions arr) fun pq =>
      ∏ x ∈ c.kernel (sel pq).1.1.2 r \ c.lowSet (sel pq).1.1.2 (c.low r),
        (Polynomial.X + Polynomial.C (σ * MvPolynomial.X (Sum.inl x))) := by
  have hlow : IsMonicFamily (c.pairFunctions arr) fun pq =>
      ∏ x ∈ c.lowSet (sel pq).1.1.2 (c.low r),
        (Polynomial.X + Polynomial.C (σ * MvPolynomial.X (Sum.inl x))) := by
    cases hl : c.low r with
    | none => exact IsMonicFamily.one.congr fun _ => by simp [lowSet]
    | some s => exact c.isMonicFamily_kernel sel hsel hc σ s
  exact hlow.of_mul_eq (c.isMonicFamily_kernel sel hsel hc σ r) fun pq => by
    rw [mul_comm, Finset.prod_sdiff (lowSet_subset_kernel hc (sel pq).1.2.2.1 r)]

/-- The weights from a varying coordinate to the coordinates outside a kernel form a monic
family. -/
theorem isMonicFamily_sdiff_kernel (hc : c.IsValid) (r : Fin c.numNodes)
    {f : c.Point arr × c.Point arr → MvPolynomial (c.Param k) ℝ} (hf : f ∈ c.pairFunctions arr) :
    IsMonicFamily (c.pairFunctions arr) fun pq =>
      ∏ x ∈ c.blockSet (c.nodeBlock r) \ c.kernel (sel pq).1.1.2 r,
        (Polynomial.X + Polynomial.C (MvPolynomial.X (Sum.inl x) - f pq)) := by
  have h := ((c.isMonicFamily_kernel sel hsel hc 1 r).of_mul_eq
    (H := fun pq => ∏ x ∈ c.blockSet (c.nodeBlock r) \ c.kernel (sel pq).1.1.2 r,
        (Polynomial.X + Polynomial.C (1 * MvPolynomial.X (Sum.inl x))))
    (IsMonicFamily.prod fun x _ => IsMonicFamily.X_add_C (c.const_mem arr _)) fun pq => by
      rw [mul_comm, Finset.prod_sdiff (kernel_subset_blockSet hc _ r)]).comp_X_add_C
    ((c.pairFunctions arr).neg_mem hf)
  refine h.congr fun pq => ?_
  simp only [Polynomial.prod_comp, Pi.neg_apply]
  exact Finset.prod_congr rfl fun x _ => by simp [sub_eq_add_neg]; ring

end Side

/-- The node weights form a monic family. -/
theorem isMonicFamily_nodePairs (hc : c.IsValid) :
    IsMonicFamily (c.pairFunctions arr) fun pq => ((c.nodePairs pq.1.1 pq.2.1).map
      fun w => Polynomial.X + Polynomial.C (c.pairWeight k w)).prod := by
  refine (IsMonicFamily.prod (s := Finset.univ) fun r _ =>
    ((c.isMonicFamily_kernel_sdiff_lowSet Prod.fst (c.genValue_fst_mem arr) hc (-1) r).comp_X_add_C
      (c.coord_pick_mem Prod.snd (c.genValue_snd_mem arr) hc r))).congr fun pq => ?_
  rw [prod_nodePairs]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [Polynomial.prod_comp]
  exact Finset.prod_congr rfl fun a _ => by simp [pairWeight, sub_eq_add_neg]; ring

/-- The pin weights form a monic family. -/
theorem isMonicFamily_pinPairs (hc : c.IsValid) :
    IsMonicFamily (c.pairFunctions arr) fun pq => ∏ w ∈ c.pinPairs pq.1.1 pq.2.1,
      (Polynomial.X + Polynomial.C (c.pairWeight k w)) := by
  simp only [c.prod_pinPairs hc, pairWeight]
  refine IsMonicFamily.prod fun g _ => IsMonicFamily.mul ?_ ?_
  · cases c.pin g with
    | none => exact IsMonicFamily.one
    | some r =>
      exact c.isMonicFamily_sdiff_kernel Prod.snd (c.genValue_snd_mem arr) hc r
        (c.coord_group_mem Prod.fst (c.genValue_fst_mem arr) g)
  · cases c.pinRest g with
    | none => exact IsMonicFamily.one
    | some r =>
      refine (c.isMonicFamily_sdiff_kernel Prod.snd (c.genValue_snd_mem arr) hc r
        (c.coord_group_mem Prod.fst (c.genValue_fst_mem arr) g)).of_mul_eq
        (IsMonicFamily.prod (s := c.span g) fun s _ =>
          c.isMonicFamily_sdiff_kernel Prod.snd (c.genValue_snd_mem arr) hc r
            (c.const_mem arr (MvPolynomial.X (Sum.inl s)))) fun pq => ?_
      simp only [Option.elim_some]
      rw [Finset.prod_comm, Finset.mul_prod_erase _ (fun s => ∏ x ∈ _,
        (Polynomial.X + Polynomial.C (MvPolynomial.X (Sum.inl x) - MvPolynomial.X (Sum.inl s))))
        (pq.1.1.2.1 g)]

theorem freeWeights_mem (hc : c.IsValid) :
    (fun pq : c.Point arr × c.Point arr => c.freeWeights k pq.1.1 pq.2.1) ∈
      c.pairFunctions arr := by
  have h := ((c.isMonicFamily_pinPairs arr hc).of_mul_eq (c.isMonicFamily_nodePairs arr hc)
    fun pq => c.prod_pinPairs_mul_prod_sub hc _ pq.1.1 pq.2.1).eval_mem (c.const_mem arr 0)
  convert h using 1
  funext pq
  simp [freeWeights, Polynomial.eval_multiset_prod, Multiset.map_map]

theorem groupWeights_mem :
    (fun pq : c.Point arr × c.Point arr => c.groupWeights k pq.1.1 pq.2.1) ∈
      c.pairFunctions arr := by
  have hf := fun g => c.coord_group_mem (Prod.fst : c.Point arr × c.Point arr → c.Point arr)
    (c.genValue_fst_mem arr) g
  have hs := fun g => c.coord_group_mem (Prod.snd : c.Point arr × c.Point arr → c.Point arr)
    (c.genValue_snd_mem arr) g
  have key := (c.pairFunctions arr).prod_mem (t := (Finset.univ : Finset (Fin c.numGroups)))
    (f := fun g (pq : c.Point arr × c.Point arr) => if c.isDual g then
        ∏ s ∈ (c.span g).erase (pq.1.1.1.1 g),
          (MvPolynomial.X (Sum.inl (pq.2.1.1.1 g)) + -MvPolynomial.X (Sum.inl s))
      else ∏ s ∈ (c.span g).erase (pq.2.1.1.1 g),
        (-MvPolynomial.X (Sum.inl (pq.1.1.1.1 g)) + MvPolynomial.X (Sum.inl s))) fun g _ => by
    cases c.isDual g with
    | true =>
      exact prod_erase_mem (c.span g) (fun s _ => c.const_mem arr (-MvPolynomial.X (Sum.inl s)))
        (fun pq => pq.1.1.2.1 g) ((c.pairFunctions arr).neg_mem (hf g)) (hs g)
    | false =>
      exact prod_erase_mem (c.span g) (fun s _ => c.const_mem arr (MvPolynomial.X (Sum.inl s)))
        (fun pq => pq.2.1.2.1 g) (hs g) ((c.pairFunctions arr).neg_mem (hf g))
  convert key using 1
  funext pq
  rw [Finset.prod_apply, groupWeights]
  refine Finset.prod_congr rfl fun g _ => ?_
  split_ifs <;> simp [sub_eq_add_neg, add_comm]

theorem rootWeights_mem (harr : ∀ a, (arr a).IsValid) :
    (fun pq : c.Point arr × c.Point arr => ∏ e ∈ Finset.univ.erase pq.2.2,
      (c.root arr pq.1.1 pq.1.2 - c.root arr pq.2.1 e)) ∈ c.pairFunctions arr := by
  have h1 : (fun pq : c.Point arr × c.Point arr => c.root arr pq.1.1 pq.1.2) ∈
      c.pairFunctions arr := by
    simpa [genValue, value] using c.genValue_fst_mem arr (Sum.inr (Sum.inr ()))
  have h2 : (fun pq : c.Point arr × c.Point arr => c.root arr pq.2.1 pq.2.2) ∈
      c.pairFunctions arr := by
    simpa [genValue, value] using c.genValue_snd_mem arr (Sum.inr (Sum.inr ()))
  have key := prod_erase_mem (Finset.univ : Finset (Option (c.Entry arr)))
    (fun e _ => (c.pairFunctions arr).neg_mem
      (c.root_mem Prod.snd (c.genValue_snd_mem arr) harr e))
    (t := fun pq => pq.2.2) (fun _ => Finset.mem_univ _) ((c.pairFunctions arr).neg_mem h2) h1
  simpa [sub_eq_add_neg] using key

/-- A polynomial function of two points is a finite sum of products of polynomial functions of
each. -/
theorem exists_sum_mul_eq {f : c.Point arr × c.Point arr → MvPolynomial (c.Param k) ℝ}
    (hf : f ∈ c.pairFunctions arr) :
    ∃ (n : ℕ) (a b : Fin n → MvPolynomial c.Gen (MvPolynomial (c.Param k) ℝ)), ∀ p q,
      f (p, q) = ∑ j, MvPolynomial.aeval (c.genValue arr p) (a j) *
        MvPolynomial.aeval (c.genValue arr q) (b j) := by
  obtain ⟨T, rfl⟩ := hf
  induction T using MvPolynomial.induction_on with
  | C r => exact ⟨1, fun _ => MvPolynomial.C r, fun _ => 1, fun p q => by simp⟩
  | add T T' hT hT' =>
    obtain ⟨n, a, b, h⟩ := hT
    obtain ⟨n', a', b', h'⟩ := hT'
    refine ⟨n + n', Fin.append a a', Fin.append b b', fun p q => ?_⟩
    rw [Fin.sum_univ_add, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add, Pi.add_apply]
    simp only [Fin.append_left, Fin.append_right]
    exact congrArg₂ (· + ·) (h p q) (h' p q)
  | mul_X T g hT =>
    obtain ⟨n, a, b, h⟩ := hT
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h ⊢
    rcases g with g | g
    · exact ⟨n, fun j => a j * MvPolynomial.X g, b, fun p q => by
        simp [h p q, Finset.sum_mul, mul_right_comm]⟩
    · exact ⟨n, a, fun j => b j * MvPolynomial.X g, fun p q => by
        simp [h p q, Finset.sum_mul, mul_assoc]⟩

/-- **The diagonal class.** It is a finite sum of products of polynomials in the generators at
the two points; it is the Euler weight on the diagonal and vanishes off it. -/
theorem exists_sum_mul_eq_diagonalWeight [DecidableEq (c.Point arr)] (hc : c.IsValid)
    (harr : ∀ a, (arr a).IsValid) :
    ∃ (n : ℕ) (a b : Fin n → MvPolynomial c.Gen (MvPolynomial (c.Param k) ℝ)), ∀ p q,
      ∑ j, MvPolynomial.aeval (c.genValue arr p) (a j) *
          MvPolynomial.aeval (c.genValue arr q) (b j) =
        if p = q then c.diagonalWeight arr p p else 0 := by
  obtain ⟨n, a, b, h⟩ := c.exists_sum_mul_eq arr
    ((c.pairFunctions arr).mul_mem ((c.pairFunctions arr).mul_mem (c.groupWeights_mem arr)
      (c.freeWeights_mem arr hc)) (c.rootWeights_mem arr harr))
  refine ⟨n, a, b, fun p q => (h p q).symm.trans ?_⟩
  change c.diagonalWeight arr p q = _
  split_ifs with e
  · rw [e]
  · exact c.diagonalWeight_eq_zero arr e

end Configuration

end HodgeRiemann
