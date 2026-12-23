/-
State sums of labelled chord ends on strands, with values in a tensor product of algebras.
-/
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.RingTheory.PiTensorProduct
import Canon.Lemmas.StrandChord.Raw

/-!
# State sums of labelled chord ends

The ends of chords on the strands `ι` are given by an injective map `e : α × Bool → ι × ℕ`, the
chord `a` joining `e (a, false)` and `e (a, true)`.  A state gives each chord one of the elements
`x 0, …, x (n - 1)` of an algebra `A`; on each strand the elements are multiplied from the highest
end to the lowest, and `Raw.stateSum` is the sum over all states of the tensor product of these
products.  It depends only on the order of the ends along each strand (`Raw.stateSum_rank`) and on
the chords as unordered pairs (`Raw.stateSum_eq_of_range_eq`).

For a family `x` that is invariant (`Raw.IsInvariantFamily`), as an orthonormal basis of a Lie
algebra with an invariant form is, these state sums satisfy the four-term relation
(`Raw.stateSum_fourTerm`).
-/

open scoped TensorProduct

noncomputable section

namespace StrandChord

namespace Raw

variable {ι : Type*}

section Strand

variable {A : Type*} [Monoid A]

/-- The product of the labels below the height `H` on the strand `i`, from the highest to the
lowest. -/
def strandProd (H : ℕ) (m : ι × ℕ → A) (i : ι) : A :=
  ((List.range H).reverse.map fun h => m (i, h)).prod

/-- The product below the height `0` is `1`. -/
@[simp] theorem strandProd_zero (m : ι × ℕ → A) (i : ι) : strandProd 0 m i = 1 := rfl

/-- The product below the height `H + 1` is the label at `H` times the product below `H`. -/
theorem strandProd_succ (H : ℕ) (m : ι × ℕ → A) (i : ι) :
    strandProd (H + 1) m i = m (i, H) * strandProd H m i := by
  simp [strandProd, List.range_succ]

/-- The product depends only on the labels below the height. -/
theorem strandProd_congr {H : ℕ} {m m' : ι × ℕ → A} {i : ι}
    (h : ∀ k < H, m (i, k) = m' (i, k)) : strandProd H m i = strandProd H m' i := by
  induction H with
  | zero => rfl
  | succ H ih =>
    rw [strandProd_succ, strandProd_succ, h H H.lt_succ_self,
      ih fun k hk => h k (Nat.lt_succ_of_lt hk)]

/-- The product below `N + M` is the product of the upper `M` labels times the product below
`N`. -/
theorem strandProd_add (N M : ℕ) (m : ι × ℕ → A) (i : ι) :
    strandProd (N + M) m i =
      strandProd M (fun z => m (z.1, z.2 + N)) i * strandProd N m i := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [← add_assoc, strandProd_succ, ih, strandProd_succ, mul_assoc]
    congr 1
    show m (i, N + M) = m (i, M + N)
    rw [add_comm]

/-- Labels `1` above a height do not change the product. -/
theorem strandProd_eq_of_le {H K : ℕ} (hHK : H ≤ K) {m : ι × ℕ → A} {i : ι}
    (h : ∀ k, H ≤ k → m (i, k) = 1) : strandProd K m i = strandProd H m i := by
  induction K, hHK using Nat.le_induction with
  | base => rfl
  | succ K hK ih => rw [strandProd_succ, h K hK, one_mul, ih]

/-- Two labellings that agree on a strand except at two neighbouring heights, where their
products agree, have the same product. -/
theorem strandProd_eq_of_pair {m m' : ι × ℕ → A} {i : ι} {y : ℕ}
    (hoff : ∀ k, k ≠ y → k ≠ y + 1 → m (i, k) = m' (i, k))
    (hpair : m (i, y + 1) * m (i, y) = m' (i, y + 1) * m' (i, y))
    {H : ℕ} (hH : y + 1 < H) : strandProd H m i = strandProd H m' i := by
  induction H with
  | zero => omega
  | succ H ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hH with h | h
    · rw [strandProd_succ, strandProd_succ, ih h, hoff H (by omega) (by omega)]
    · subst h
      rw [strandProd_succ, strandProd_succ, strandProd_succ, strandProd_succ, ← mul_assoc, hpair,
        mul_assoc, strandProd_congr fun k hk => hoff k (by omega) (by omega)]

variable [DecidableEq ι]

/-- The product as a function of the label at one place. -/
theorem exists_strandProd_update {H : ℕ} (m : ι × ℕ → A) {i : ι} {y : ℕ} (hy : y < H) :
    ∃ u v : A, ∀ a, strandProd H (Function.update m (i, y) a) i = u * a * v := by
  induction H with
  | zero => omega
  | succ H ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hy with h | h
    · obtain ⟨u, v, huv⟩ := ih h
      refine ⟨m (i, H) * u, v, fun a => ?_⟩
      rw [strandProd_succ, huv, Function.update_of_ne (by simp; omega), mul_assoc, mul_assoc,
        mul_assoc]
    · subst h
      refine ⟨1, strandProd y m i, fun a => ?_⟩
      rw [strandProd_succ, Function.update_self, one_mul, strandProd_congr fun k hk =>
        Function.update_of_ne (by simp; omega) a m]

/-- When the points without label are left out, the product does not change. -/
theorem strandProd_rank (P : Finset (ι × ℕ)) {m m' : ι × ℕ → A}
    (h1 : ∀ z ∈ P, m' (rank P z) = m z) (h2 : ∀ z, z ∉ P → m z = 1) (i : ι) (h : ℕ) :
    strandProd h m i = strandProd (rank P (i, h)).2 m' i := by
  induction h with
  | zero => simp [rank]
  | succ h ih =>
    have hstep : (rank P (i, h + 1)).2 =
        (rank P (i, h)).2 + if (i, h) ∈ P then 1 else 0 := by
      simp only [rank]
      have hset : P.filter (fun y => y.1 = i ∧ y.2 < h + 1) =
          P.filter (fun y => y.1 = i ∧ y.2 < h) ∪ P.filter (fun y => y = (i, h)) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_union, Prod.ext_iff]
        grind
      rw [hset, Finset.card_union_of_disjoint, Finset.filter_eq']
      · split_ifs <;> simp
      · rw [Finset.disjoint_left]
        intro y hy hy'
        simp only [Finset.mem_filter] at hy hy'
        simp [hy'.2] at hy
    rw [strandProd_succ, hstep, ih]
    by_cases hz : (i, h) ∈ P
    · rw [if_pos hz, strandProd_succ, ← h1 _ hz]
      rfl
    · rw [if_neg hz, h2 _ hz, one_mul, Nat.add_zero]

end Strand

variable (R : Type*) [CommRing R] {A : Type*} [Ring A] [Algebra R A] {n : ℕ}

/-- The tensor product over the strands of the products of the labels below the height `H`. -/
def tensorVal (H : ℕ) (m : ι × ℕ → A) : ⨂[R] _ : ι, A :=
  PiTensorProduct.tprod R fun i => strandProd H m i

/-- The tensor product of the products is linear in the label at one place. -/
theorem exists_linearMap_tensorVal [DecidableEq ι] {H : ℕ} (m : ι × ℕ → A) {z : ι × ℕ}
    (hz : z.2 < H) :
    ∃ L : A →ₗ[R] ⨂[R] _ : ι, A, ∀ a, tensorVal R H (Function.update m z a) = L a := by
  obtain ⟨i, y⟩ := z
  obtain ⟨u, v, huv⟩ := exists_strandProd_update m (i := i) hz
  refine ⟨(PiTensorProduct.tprod R).toLinearMap (fun j => strandProd H m j) i ∘ₗ
    LinearMap.mulLeft R u ∘ₗ LinearMap.mulRight R v, fun a => ?_⟩
  simp only [tensorVal, LinearMap.comp_apply, MultilinearMap.toLinearMap_apply,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
  refine congrArg _ (funext fun j => ?_)
  by_cases hj : j = i
  · subst hj
    rw [Function.update_self, huv, mul_assoc]
  · rw [Function.update_of_ne hj]
    exact strandProd_congr fun k _ => Function.update_of_ne (by simp [hj]) a m

/-- The tensor product of the products is bilinear in the labels at two places. -/
theorem exists_bilin_tensorVal [DecidableEq ι] {H : ℕ} (m : ι × ℕ → A) {z w : ι × ℕ}
    (hzw : z ≠ w) (hz : z.2 < H) (hw : w.2 < H) :
    ∃ F : A →ₗ[R] A →ₗ[R] ⨂[R] _ : ι, A,
      ∀ u v, tensorVal R H (Function.update (Function.update m w v) z u) = F u v := by
  refine ⟨LinearMap.mk₂ R
    (fun u v => tensorVal R H (Function.update (Function.update m w v) z u))
    (fun u u' v => ?_) (fun c u v => ?_) (fun u v v' => ?_) (fun c u v => ?_), fun u v => rfl⟩
  · obtain ⟨L, hL⟩ := exists_linearMap_tensorVal R (Function.update m w v) hz
    simp only [hL, map_add]
  · obtain ⟨L, hL⟩ := exists_linearMap_tensorVal R (Function.update m w v) hz
    simp only [hL, map_smul]
  · obtain ⟨L, hL⟩ := exists_linearMap_tensorVal R (Function.update m z u) hw
    simp only [Function.update_comm hzw.symm, hL, map_add]
  · obtain ⟨L, hL⟩ := exists_linearMap_tensorVal R (Function.update m z u) hw
    simp only [Function.update_comm hzw.symm, hL, map_smul]

/-- Two labels next to each other on a strand may be multiplied together. -/
theorem tensorVal_merge [DecidableEq ι] {H : ℕ} (m : ι × ℕ → A) {i : ι} {y : ℕ}
    (hy : y + 1 < H) (hm : m (i, y) = 1) (hm' : m (i, y + 1) = 1) (a b : A) :
    tensorVal R H (Function.update (Function.update m (i, y + 1) a) (i, y) b) =
        tensorVal R H (Function.update m (i, y + 1) (a * b)) ∧
      tensorVal R H (Function.update (Function.update m (i, y + 1) a) (i, y) b) =
        tensorVal R H (Function.update m (i, y) (a * b)) := by
  constructor <;>
    (refine congrArg (PiTensorProduct.tprod R) (funext fun j => ?_)
     by_cases hj : j = i
     · subst hj
       refine strandProd_eq_of_pair (fun k h1 h2 => by simp [h1, h2])
         (by simp [hm, hm']) hy
     · exact strandProd_congr fun k _ => by simp [hj])

section StateSum

variable {α : Type*}

/-- The labels of a state: the chord `a` puts the element `x (σ a)` at both its ends, all other
places get `1`. -/
def stateLabel (e : α × Bool → ι × ℕ) (x : Fin n → A) (σ : α → Fin n) : ι × ℕ → A :=
  Function.extend e (fun p => x (σ p.1)) 1

/-- The label at an end of a chord. -/
theorem stateLabel_apply {e : α × Bool → ι × ℕ} (he : Function.Injective e) (x : Fin n → A)
    (σ : α → Fin n) (p : α × Bool) : stateLabel e x σ (e p) = x (σ p.1) :=
  he.extend_apply _ _ p

/-- The label at a place that is no end. -/
theorem stateLabel_of_notMem (e : α × Bool → ι × ℕ) (x : Fin n → A) (σ : α → Fin n)
    {z : ι × ℕ} (hz : z ∉ Set.range e) : stateLabel e x σ z = 1 := by
  rw [stateLabel, Function.extend_apply' _ _ _ fun ⟨p, hp⟩ => hz ⟨p, hp⟩]
  rfl

/-- The state sum of the chords `e`, for the labels `x` and a bound `H` for the heights. -/
def stateSum [Fintype α] [DecidableEq α] (H : ℕ) (e : α × Bool → ι × ℕ) (x : Fin n → A) :
    ⨂[R] _ : ι, A :=
  ∑ σ : α → Fin n, tensorVal R H (stateLabel e x σ)

variable {R}

/-- The state sum without chords is `1`. -/
theorem stateSum_of_isEmpty [Fintype α] [DecidableEq α] [IsEmpty α] (H : ℕ) (e : α × Bool → ι × ℕ)
    (x : Fin n → A) : stateSum R H e x = 1 := by
  unfold stateSum
  refine (Finset.sum_eq_single (isEmptyElim : α → Fin n)
    (fun σ _ hσ => absurd (Subsingleton.elim σ _) hσ)
    (fun h => absurd (@Finset.mem_univ _ (_) _) h)).trans ?_
  rw [PiTensorProduct.one_def, tensorVal]
  refine congrArg _ (funext fun i => ?_)
  exact strandProd_eq_of_le (Nat.zero_le H) fun k _ =>
    stateLabel_of_notMem e x _ fun ⟨p, _⟩ => isEmptyElim p.1

/-- The state sum depends only on the set of chords, as unordered pairs. -/
theorem stateSum_eq_of_range_eq {β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (H : ℕ)
    {e : α × Bool → ι × ℕ} {e' : β × Bool → ι × ℕ} (he : Function.Injective e)
    (he' : Function.Injective e') (x : Fin n → A)
    (h : (Set.range fun a => s(e (a, false), e (a, true))) =
      Set.range fun b => s(e' (b, false), e' (b, true))) :
    stateSum R H e x = stateSum R H e' x := by
  classical
  have hinj : Function.Injective fun a => s(e (a, false), e (a, true)) := fun a a' haa => by
    rcases Sym2.eq_iff.mp haa with ⟨h1, -⟩ | ⟨h1, -⟩ <;> exact (Prod.mk.inj (he h1)).1
  have hinj' : Function.Injective fun a => s(e' (a, false), e' (a, true)) := fun a a' haa => by
    rcases Sym2.eq_iff.mp haa with ⟨h1, -⟩ | ⟨h1, -⟩ <;> exact (Prod.mk.inj (he' h1)).1
  set π : β ≃ α := (Equiv.ofInjective _ hinj').trans
    ((Equiv.setCongr h.symm).trans (Equiv.ofInjective _ hinj).symm) with hπ
  have hπ' : ∀ b, s(e (π b, false), e (π b, true)) = s(e' (b, false), e' (b, true)) := by
    intro b
    exact congrArg Subtype.val
      ((Equiv.ofInjective _ hinj).apply_symm_apply
        (Equiv.setCongr h.symm (Equiv.ofInjective _ hinj' b)))
  have hends : ∀ (b : β) (c : Bool), ∃ c', e' (b, c) = e (π b, c') := by
    intro b c
    have hm : e' (b, c) ∈ s(e (π b, false), e (π b, true)) := by
      rw [hπ' b]
      cases c
      · exact Sym2.mem_mk_left _ _
      · exact Sym2.mem_mk_right _ _
    rcases Sym2.mem_iff.mp hm with h1 | h1
    · exact ⟨false, h1⟩
    · exact ⟨true, h1⟩
  have hrange : ∀ (a : α) (c : Bool), e (a, c) ∈ Set.range e' := by
    intro a c
    have hm : e (a, c) ∈ s(e' (π.symm a, false), e' (π.symm a, true)) := by
      rw [← hπ', Equiv.apply_symm_apply]
      cases c
      · exact Sym2.mem_mk_left _ _
      · exact Sym2.mem_mk_right _ _
    rcases Sym2.mem_iff.mp hm with h1 | h1 <;> exact ⟨_, h1.symm⟩
  rw [stateSum, stateSum]
  refine (Equiv.sum_comp (π.arrowCongr (Equiv.refl (Fin n))) fun σ =>
    tensorVal R H (stateLabel e x σ)).symm.trans (Finset.sum_congr rfl fun σ _ => ?_)
  refine congrArg (tensorVal R H) (funext fun z => ?_)
  by_cases hz : z ∈ Set.range e'
  · obtain ⟨⟨b, c⟩, rfl⟩ := hz
    obtain ⟨c', hc'⟩ := hends b c
    rw [stateLabel_apply he', hc', stateLabel_apply he]
    simp
  · rw [stateLabel_of_notMem _ _ _ hz, stateLabel_of_notMem]
    rintro ⟨⟨a, c⟩, rfl⟩
    exact hz (hrange a c)

/-- The state sum depends only on the order of the ends along each strand. -/
theorem stateSum_rank [DecidableEq ι] [Fintype α] [DecidableEq α] {H H' : ℕ} {e : α × Bool → ι × ℕ}
    (he : Function.Injective e) (x : Fin n → A) (hH : ∀ p, (e p).2 < H)
    (hH' : ∀ p, (rank (Finset.univ.image e) (e p)).2 < H') :
    stateSum R H e x = stateSum R H' (rank (Finset.univ.image e) ∘ e) x := by
  classical
  set P := Finset.univ.image e with hP
  have hmem : ∀ p, e p ∈ P := fun p => Finset.mem_image_of_mem _ (Finset.mem_univ p)
  have hinj : Function.Injective (rank P ∘ e) := fun p q hpq =>
    he (rank_injOn P (hmem p) (hmem q) hpq)
  refine Finset.sum_congr rfl fun σ _ => congrArg (PiTensorProduct.tprod R) (funext fun i => ?_)
  set m' := stateLabel (rank P ∘ e) x σ with hm'
  have key : ∀ K, (∀ p, (e p).2 < K) → strandProd K (stateLabel e x σ) i =
      strandProd (rank P (i, K)).2 m' i := fun K _ =>
    strandProd_rank P (fun z hz => by
        obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hz
        exact (stateLabel_apply hinj x σ p).trans (stateLabel_apply he x σ p).symm)
      (fun z hz => stateLabel_of_notMem _ _ _ fun ⟨p, hp⟩ => hz (hp ▸ hmem p)) i K
  rw [key H hH]
  set c := (rank P (i, H)).2 with hc
  have hone : ∀ k, (c ≤ k ∨ H' ≤ k) → m' (i, k) = 1 := by
    intro k hk
    refine stateLabel_of_notMem _ _ _ ?_
    rintro ⟨p, hp⟩
    have h1 : (e p).1 = i := congrArg Prod.fst hp
    have h2 : (rank P (e p)).2 = k := congrArg Prod.snd hp
    rcases hk with hk | hk
    · have := rank_lt_rank (hmem p) (y := (i, H)) h1 (hH p)
      omega
    · have := hH' p
      omega
  rcases le_total c H' with hle | hle
  · exact (strandProd_eq_of_le hle fun k hk => hone k (Or.inl hk)).symm
  · exact strandProd_eq_of_le hle fun k hk => hone k (Or.inr hk)

end StateSum

/-- A family of elements of an algebra is invariant when the commutators of two of its members
are combinations of its members with coefficients that are skew in the first and last index. -/
def IsInvariantFamily (x : Fin n → A) : Prop :=
  ∃ f : Fin n → Fin n → Fin n → R, (∀ a b c, f c b a = -f a b c) ∧
    ∀ a b, x a * x b - x b * x a = ∑ c, f a b c • x c

variable {R}

/-- The core of the four-term relation: for an invariant family, moving an end across the two
ends of a chord in the same sense gives contributions with sum `0`. -/
theorem sum_commutator_eq_zero {x : Fin n → A} (hx : IsInvariantFamily R x) {M : Type*}
    [AddCommGroup M] [Module R M] (F G : Fin n → A →ₗ[R] A →ₗ[R] M)
    (hFG : ∀ b u v, F b u v = G b v u) :
    (∑ b, ∑ a, F b (x a * x b - x b * x a) (x a)) +
      ∑ b, ∑ a, G b (x a * x b - x b * x a) (x a) = 0 := by
  obtain ⟨f, hf, hcomm⟩ := hx
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun b _ => ?_
  simp only [hcomm, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  conv_lhs => arg 2; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [← hFG, hf a b c, neg_smul, add_neg_cancel]

end Raw

end StrandChord

end
