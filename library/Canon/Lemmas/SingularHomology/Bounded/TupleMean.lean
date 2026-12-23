/-
Averaging cochains on tuples by a family of means.
-/
import Canon.Lemmas.SingularHomology.Bounded.TupleCochain
import Canon.Lemmas.SingularHomology.Bounded.GroupMean
import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Averaging cochains on tuples

Let a group act on points and on labels, and let every label have a mean of the bounded functions
on points, equivariantly. Taking the means one entry after the other turns cochains on tuples of
points into cochains on tuples of labels, commutes with the coboundary and keeps bounds and
invariance.

## Main definitions

* `TupleCochain.IsMeanFamily`: an equivariant family of means.
* `TupleCochain.average`: the averaged cochain.

## Main results

* `TupleCochain.coboundary_average`: averaging is a map of complexes.
* `TupleCochain.average_of_eval`: on labels whose means are evaluations nothing changes.
* `TupleCochain.exists_isMeanFamily`: means of the stabilisers give a family of means.
* `TupleCochain.exists_label_cochain`: an alternating cocycle on labels that differs from a given
  one by the coboundary of a bounded invariant cochain.
-/

noncomputable section

namespace TupleCochain

/-- An equivariant family of means of bounded functions on `V`, indexed by `S`. -/
structure IsMeanFamily (G : Type*) {V S : Type*} [SMul G V] [SMul G S]
    (m : S → (V → ℝ) → ℝ) : Prop where
  /-- A mean is bounded by the bound of the function. -/
  bound : ∀ s (x : V → ℝ) (C : ℝ), (∀ v, |x v| ≤ C) → |m s x| ≤ C
  /-- A mean fixes constants. -/
  const : ∀ s (c : ℝ), m s (fun _ => c) = c
  /-- A mean is additive on bounded functions. -/
  add : ∀ s (x y : V → ℝ), (∃ C, ∀ v, |x v| ≤ C) → (∃ C, ∀ v, |y v| ≤ C) →
    m s (fun v => x v + y v) = m s x + m s y
  /-- The means are equivariant. -/
  equivariant : ∀ (g : G) s (x : V → ℝ), (∃ C, ∀ v, |x v| ≤ C) →
    m (g • s) x = m s fun v => x (g • v)

variable {G V S : Type*}

/-- Invariant means of the stabilisers of the labels give an equivariant family of means. -/
theorem exists_isMeanFamily [Group G] [MulAction G V] [MulAction G S] [Nonempty V]
    (hstab : ∀ s : S, SingularSubdivision.HasInvariantMean ↥(MulAction.stabilizer G s)) :
    ∃ m : S → (V → ℝ) → ℝ, IsMeanFamily G m := by
  obtain ⟨x₀⟩ := ‹Nonempty V›
  choose L hb hc hadd hinv using hstab
  let r : S → S := fun s => (Quotient.mk (MulAction.orbitRel G S) s).out
  have hr : ∀ (g : G) s, r (g • s) = r s := fun g s =>
    congrArg Quotient.out (Quotient.sound ⟨g, rfl⟩)
  have hex : ∀ s : S, ∃ g : G, g • r s = s := fun s => by
    obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1
      (Quotient.mk_out (s := MulAction.orbitRel G S) s)
    refine ⟨g⁻¹, ?_⟩
    rw [show r s = g • s from hg.symm, inv_smul_smul]
  choose γ hγ using hex
  let M : S → G → (V → ℝ) → ℝ := fun t a x => L t fun h => x (a • (h : G) • x₀)
  -- the mean sees only the image of the representative
  have hM : ∀ t a b x, (∃ C, ∀ v, |x v| ≤ C) → a • t = b • t → M t a x = M t b x := by
    rintro t a b x ⟨C, hC⟩ hab
    have hk : a⁻¹ * b ∈ MulAction.stabilizer G t := by
      rw [MulAction.mem_stabilizer_iff, mul_smul, ← hab, inv_smul_smul]
    refine ((hinv t ⟨_, hk⟩ _ ⟨C, fun h => hC _⟩).symm.trans (congrArg (L t) (funext fun h => ?_)))
    simp only [Subgroup.coe_mul, smul_smul, ← mul_assoc, mul_inv_cancel, one_mul]
  refine ⟨fun s => M (r s) (γ s), fun s x C hC => hb _ _ C fun h => hC _, fun s c => hc _ c,
    fun s x y hx hy => hadd _ _ _ ⟨hx.choose, fun h => hx.choose_spec _⟩
      ⟨hy.choose, fun h => hy.choose_spec _⟩, fun g s x hx => ?_⟩
  show M (r (g • s)) (γ (g • s)) x = M (r s) (γ s) fun v => x (g • v)
  have hγ' := hγ (g • s)
  rw [hr] at hγ' ⊢
  rw [hM (r s) (γ (g • s)) (g * γ s) x hx (by rw [hγ', mul_smul, hγ s])]
  exact congrArg (L (r s)) (funext fun h => congrArg x (mul_smul g (γ s) _))

variable {m : S → (V → ℝ) → ℝ} {k : ℕ}

/-- The averaged function: the means are taken one entry after the other. -/
def average (m : S → (V → ℝ) → ℝ) : ∀ k, ((Fin k → V) → ℝ) → (Fin k → S) → ℝ
  | 0, F, _ => F Fin.elim0
  | k + 1, F, s =>
      m (s 0) fun x => average m k (fun v => F (Fin.cons x v)) (Fin.tail s)

/-- The average depends only on the function. -/
theorem average_congr {F F' : (Fin k → V) → ℝ} (h : ∀ v, F v = F' v) (s : Fin k → S) :
    average m k F s = average m k F' s := by
  rw [funext h]

variable [SMul G V] [SMul G S]

/-- The average is bounded by the bound of the function. -/
theorem IsMeanFamily.abs_average_le (hm : IsMeanFamily G m) :
    ∀ {k} {F : (Fin k → V) → ℝ} {C : ℝ}, (∀ v, |F v| ≤ C) → ∀ s, |average m k F s| ≤ C
  | 0, _, _, hF, _ => hF _
  | _ + 1, _, C, hF, _ => hm.bound _ _ C fun _ => hm.abs_average_le (fun _ => hF _) _

/-- The average is additive on bounded functions. -/
theorem IsMeanFamily.average_add (hm : IsMeanFamily G m) :
    ∀ {k} {F F' : (Fin k → V) → ℝ}, (∃ C, ∀ v, |F v| ≤ C) → (∃ C, ∀ v, |F' v| ≤ C) → ∀ s,
      average m k (fun v => F v + F' v) s = average m k F s + average m k F' s
  | 0, _, _, _, _, _ => rfl
  | k + 1, F, F', ⟨C, hC⟩, ⟨D, hD⟩, s => by
    refine Eq.trans (congrArg (m (s 0)) (funext fun x => ?_))
      (hm.add (s 0) _ _ ⟨C, fun x => hm.abs_average_le (fun v => hC _) _⟩
        ⟨D, fun x => hm.abs_average_le (fun v => hD _) _⟩)
    exact hm.average_add ⟨C, fun v => hC _⟩ ⟨D, fun v => hD _⟩ _

/-- The average of a constant is the constant. -/
theorem IsMeanFamily.average_const (hm : IsMeanFamily G m) (c : ℝ) :
    ∀ {k} (s : Fin k → S), average m k (fun _ => c) s = c
  | 0, _ => rfl
  | _ + 1, s => (congrArg (m (s 0)) (funext fun _ => hm.average_const c _)).trans (hm.const _ c)

/-- The average of the negative is the negative of the average. -/
theorem IsMeanFamily.average_neg (hm : IsMeanFamily G m) {k} {F : (Fin k → V) → ℝ}
    (hF : ∃ C, ∀ v, |F v| ≤ C) (s : Fin k → S) :
    average m k (fun v => -F v) s = -average m k F s := by
  have h := hm.average_add hF (hF.imp fun C hC v => (abs_neg (F v)).le.trans (hC v)) s
  simp only [add_neg_cancel, hm.average_const] at h
  linarith

/-- A function that ignores an entry averages to the average of the other entries. -/
theorem IsMeanFamily.average_comp_succAbove (hm : IsMeanFamily G m) :
    ∀ {k} (F : (Fin k → V) → ℝ) (i : Fin (k + 1)) (s : Fin (k + 1) → S),
      average m (k + 1) (fun v => F (v ∘ i.succAbove)) s = average m k F (s ∘ i.succAbove) := by
  intro k
  induction k with
  | zero =>
    intro F i s
    rw [show (fun v : Fin 1 → V => F (v ∘ i.succAbove)) = fun _ => F Fin.elim0 from
      funext fun v => congrArg F (Subsingleton.elim _ _), hm.average_const]
    rfl
  | succ k ih =>
    intro F i s
    cases i using Fin.cases with
    | zero =>
      refine Eq.trans (congrArg (m (s 0)) (funext fun x => ?_)) (hm.const (s 0) _)
      exact congrArg₂ (average m (k + 1))
        (funext fun v => congrArg F (funext fun j => by simp))
        (funext fun j => by simp [Fin.tail])
    | succ i =>
      show m (s 0) _ = m ((s ∘ i.succ.succAbove) 0) _
      rw [show (s ∘ i.succ.succAbove) 0 = s 0 by simp]
      refine congrArg (m (s 0)) (funext fun x => ?_)
      rw [show (fun v : Fin (k + 1) → V => F ((Fin.cons x v : Fin (k + 2) → V) ∘ i.succ.succAbove))
          = fun v => (fun w => F (Fin.cons x w)) (v ∘ i.succAbove) from funext fun v =>
        congrArg F (groupCohomology.cons_comp_succ_succAbove x v i)]
      exact (ih (fun w => F (Fin.cons x w)) i (Fin.tail s)).trans
        (congrArg (average m k _) (funext fun j => by simp [Fin.tail]))

/-- A finite sum of bounded functions averages to the sum of the averages. -/
theorem IsMeanFamily.average_sum (hm : IsMeanFamily G m) {ι : Type*} (t : Finset ι)
    (F : ι → (Fin k → V) → ℝ) {C : ℝ} (hC : ∀ i v, |F i v| ≤ C) (s : Fin k → S) :
    average m k (fun v => ∑ i ∈ t, F i v) s = ∑ i ∈ t, average m k (F i) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [hm.average_const]
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha, ← ih]
    refine hm.average_add ⟨C, hC a⟩ ⟨t.card * C, fun v => ?_⟩ s
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hC i v).trans_eq ?_)
    simp

/-- **Averaging is a map of complexes.** -/
theorem IsMeanFamily.coboundary_average (hm : IsMeanFamily G m) {F : (Fin (k + 1) → V) → ℝ}
    {C : ℝ} (hC : ∀ v, |F v| ≤ C) :
    coboundary S k (average m (k + 1) F) = average m (k + 2) (coboundary V k F) := by
  funext s
  rw [coboundary_apply, show coboundary V k F =
    fun v => ∑ i : Fin (k + 2), (-1 : ℝ) ^ (i : ℕ) * F (v ∘ i.succAbove) from
      funext (coboundary_apply F),
    hm.average_sum _ _ (C := C) fun i v => by rw [abs_mul, abs_neg_one_pow, one_mul]; exact hC _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases neg_one_pow_eq_or ℝ (i : ℕ) with h | h <;> rw [h]
  · simp only [one_mul, hm.average_comp_succAbove]
  · simp only [neg_one_mul]
    rw [hm.average_neg ⟨C, fun v => hC _⟩, hm.average_comp_succAbove]

/-- The average of an invariant function is invariant. -/
theorem IsMeanFamily.average_comp_smul (hm : IsMeanFamily G m) (g : G) :
    ∀ {k} {F : (Fin k → V) → ℝ} {C : ℝ}, (∀ v, |F v| ≤ C) → ∀ s,
      average m k F (fun i => g • s i) = average m k (fun v => F fun i => g • v i) s
  | 0, F, _, _, _ => congrArg F (Subsingleton.elim _ _)
  | k + 1, F, C, hC, s => by
    refine (hm.equivariant g (s 0) _ ⟨C, fun x => hm.abs_average_le (fun v => hC _) _⟩).trans
      (congrArg (m (s 0)) (funext fun x => ?_))
    rw [show Fin.tail (fun i => g • s i) = fun i => g • Fin.tail s i from rfl,
      hm.average_comp_smul g (fun v => hC _)]
    refine average_congr (fun v => congrArg F (funext fun i => ?_)) _
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

omit [SMul G V] [SMul G S] in
/-- Where the means are evaluations the average is the function. -/
theorem average_of_eval {ι : V → S} (hι : ∀ x (F : V → ℝ), m (ι x) F = F x) :
    ∀ {k} (F : (Fin k → V) → ℝ) (v : Fin k → V), average m k F (ι ∘ v) = F v
  | 0, F, v => congrArg F (Subsingleton.elim _ _)
  | k + 1, F, v => by
    refine (hι (v 0) _).trans ((average_of_eval hι _ (Fin.tail v)).trans ?_)
    rw [Fin.cons_self_tail]

/-- **An alternating cocycle on labels.** For an equivariant family of means indexed by labels, a
bounded invariant cocycle on tuples of points differs, along an equivariant labelling, from an
invariant alternating cocycle on tuples of labels of no larger bound by the coboundary of a
bounded invariant cochain. -/
theorem exists_label_cochain (hm : IsMeanFamily G m) (lab : V → S)
    (hlab : ∀ (g : G) x, lab (g • x) = g • lab x) {f : (Fin 4 → V) → ℝ}
    (hf : coboundary V 3 f = 0) {C : ℝ} (hC : ∀ v, |f v| ≤ C)
    (hinv : ∀ (g : G) v, f (fun i => g • v i) = f v) :
    ∃ Φ : (Fin 4 → S) → ℝ, (∀ s, |Φ s| ≤ C) ∧ coboundary S 3 Φ = 0 ∧
      (∀ (g : G) s, Φ (fun i => g • s i) = Φ s) ∧
      (∀ s i j, i ≠ j → s i = s j → Φ s = 0) ∧
      ∃ b : (Fin 3 → V) → ℝ, (∃ B, ∀ t, |b t| ≤ B) ∧ (∀ (g : G) t, b (fun i => g • t i) = b t) ∧
        ∀ v, f v - Φ (lab ∘ v) = coboundary V 2 b v := by
  let m' : V ⊕ S → (V → ℝ) → ℝ := Sum.elim (fun x F => F x) m
  let _ : SMul G (V ⊕ S) := ⟨fun g => Sum.map (g • ·) (g • ·)⟩
  have hm' : IsMeanFamily G m' := by
    refine ⟨fun s x D h => ?_, fun s c => ?_, fun s x y hx hy => ?_,
      fun g s x hx => ?_⟩ <;> rcases s with v | s
    exacts [h v, hm.bound s x D h, rfl, hm.const s c, rfl, hm.add s x y hx hy, rfl,
      hm.equivariant g s x hx]
  set A := average m' 4 f with hA
  have hAC : ∀ s, |A s| ≤ C := fun s => hm'.abs_average_le hC s
  have hAcyc : coboundary (V ⊕ S) 3 A = 0 := by
    rw [hA, hm'.coboundary_average hC, hf]
    exact funext fun s => hm'.average_const 0 s
  have hAinv : ∀ (g : G) (s : Fin 4 → V ⊕ S), A (fun i => g • s i) = A s := fun g s => by
    rw [hA, hm'.average_comp_smul g hC, funext (hinv g)]
  obtain ⟨b, hb, hbeq, hbinv⟩ := exists_bounded_primitive (Sum.inl : V → V ⊕ S)
    (Sum.inr ∘ lab) A hAcyc hAC
  refine ⟨fun s => alternation (V ⊕ S) 3 A (Sum.inr ∘ s), fun s => abs_alternation_le hAC _,
    funext fun s => ?_, fun g s => ?_, fun s i j hij hs => alternation_eq_zero A hij
      (congrArg Sum.inr hs), b, hb, fun g t => hbinv (g • ·) (g • ·) (fun x => rfl)
        (fun x => congrArg Sum.inr (hlab g x)) (hAinv g) t, fun v => ?_⟩
  · have h := coboundary_comp (Sum.inr : S → V ⊕ S) (alternation (V ⊕ S) 3 A) s
    rw [← h, coboundary_alternation, hAcyc, map_zero]
    rfl
  · show alternation (V ⊕ S) 3 A ((g • ·) ∘ (Sum.inr ∘ s)) = _
    rw [alternation_comp]
    exact congrArg (fun F => alternation (V ⊕ S) 3 F _) (funext (hAinv g))
  · have h := hbeq v
    rw [hA, average_of_eval (ι := Sum.inl) (fun x F => rfl) f v] at h
    exact h

end TupleCochain
