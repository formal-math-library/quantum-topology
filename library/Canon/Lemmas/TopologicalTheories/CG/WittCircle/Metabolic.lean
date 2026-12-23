/-
The Witt group of diagonal hermitian forms over complex Laurent polynomials.
-/
import Canon.Lemmas.TopologicalTheories.CG.WittCircle.Chord
import Mathlib.GroupTheory.Congruence.Basic

/-!
# Metabolic diagonal forms

A finite family of nonzero self-conjugate Laurent polynomials gives a nonsingular diagonal
hermitian form; it is metabolic when it has an independent isotropic family of half the rank.
Two multisets of such entries are equivalent when the one minus the other is metabolic.  A pair
`⟨f, -f⟩` can be cancelled, so this is an equivalence and the classes form a group, the Witt
group of `ℂ(t)`, in which a rank one form only depends on its entry up to square norms and
`⟨p⟩ + ⟨q⟩ = ⟨r⟩ + ⟨p q r⟩` whenever `r` is a value of `⟨p, q⟩`.

## Main results

* `FarTopology.CG.WittCircle.IsLagrangian.of_addPair`: cancellation of a pair.
* `FarTopology.CG.WittCircle.cls`: the class of an entry, with `cls_sqNorm`, `cls_binary`.
* `FarTopology.CG.WittCircle.isLagrangian_of_sum_cls_eq_zero`: class zero means metabolic.
-/

open scoped LaurentPolynomial
open LaurentPolynomial
open Knot.IsTwistedIntersectionMatrix (conjugate conjugate_mul conjugate_add conjugate_sub
  conjugate_zero conjugate_C conjugateHom_apply)

noncomputable section

namespace FarTopology.CG.WittCircle

section Family

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The value of the diagonal form with entries `a`. -/
def diagValue (a : ι → ℂ[T;T⁻¹]) (x y : ι → ℂ[T;T⁻¹]) : ℂ[T;T⁻¹] :=
  ∑ k, x k * a k * conjugate (y k)

/-- The diagonal form with entries `a` vanishes on an independent family of half the rank. -/
def IsLagrangian (a : ι → ℂ[T;T⁻¹]) : Prop :=
  ∃ (d : ℕ) (v : Fin d → ι → ℂ[T;T⁻¹]), 2 * d = Fintype.card ι ∧
    LinearIndependent ℂ[T;T⁻¹] v ∧ ∀ i j, diagValue a (v i) (v j) = 0

/-- Renumbering keeps a lagrangian. -/
theorem IsLagrangian.reindex {a : ι → ℂ[T;T⁻¹]} (h : IsLagrangian a) (e : κ ≃ ι) :
    IsLagrangian fun k => a (e k) := by
  obtain ⟨d, v, hd, hv, hvv⟩ := h
  refine ⟨d, fun i => v i ∘ e, by rw [Fintype.card_congr e, hd],
    hv.map' (LinearMap.funLeft ℂ[T;T⁻¹] ℂ[T;T⁻¹] e) (LinearMap.ker_eq_bot.2
      (LinearMap.funLeft_injective_of_surjective _ _ _ e.surjective)), fun i j => ?_⟩
  rw [← hvv i j]
  exact Fintype.sum_equiv e _ _ fun _ => rfl

/-- Families with the same entries differ by a renumbering. -/
theorem exists_equiv_of_map_eq {β : Type*} {a : ι → β} {b : κ → β}
    (h : Finset.univ.val.map a = Finset.univ.val.map b) : ∃ e : κ ≃ ι, ∀ k, a (e k) = b k := by
  classical
  have hc : ∀ y, Fintype.card {k // b k = y} = Fintype.card {i // a i = y} := fun y => by
    have := congrArg (Multiset.count y) h
    simp only [Multiset.count_map, ← Finset.filter_val, Finset.card_val] at this
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simpa [eq_comm] using this.symm
  exact ⟨Equiv.ofFiberEquiv fun y => Fintype.equivOfCardEq (hc y),
    fun k => Equiv.ofFiberEquiv_map _ k⟩

/-- A lagrangian only depends on the multiset of the entries. -/
theorem IsLagrangian.of_map_eq {a : ι → ℂ[T;T⁻¹]} {b : κ → ℂ[T;T⁻¹]} (h : IsLagrangian a)
    (hab : Finset.univ.val.map a = Finset.univ.val.map b) : IsLagrangian b := by
  obtain ⟨e, he⟩ := exists_equiv_of_map_eq hab
  simpa only [he] using h.reindex e

/-- The lagrangian of a sum of two families. -/
theorem IsLagrangian.sum {a : ι → ℂ[T;T⁻¹]} {b : κ → ℂ[T;T⁻¹]} (ha : IsLagrangian a)
    (hb : IsLagrangian b) : IsLagrangian (Sum.elim a b) := by
  obtain ⟨d, v, hd, hv, hvv⟩ := ha
  obtain ⟨d', w, hd', hw, hww⟩ := hb
  let u : Fin d ⊕ Fin d' → (ι ⊕ κ) → ℂ[T;T⁻¹] :=
    Sum.elim (fun i => Sum.elim (v i) 0) fun i => Sum.elim 0 (w i)
  have hu : LinearIndependent ℂ[T;T⁻¹] u := by
    refine Fintype.linearIndependent_iff.2 fun c hc => ?_
    have h1 : ∑ i, c (.inl i) • v i = 0 := funext fun k => by
      simpa [u, Finset.sum_apply] using congrFun hc (.inl k)
    have h2 : ∑ i, c (.inr i) • w i = 0 := funext fun k => by
      simpa [u, Finset.sum_apply] using congrFun hc (.inr k)
    rintro (i | i)
    exacts [Fintype.linearIndependent_iff.1 hv _ h1 i, Fintype.linearIndependent_iff.1 hw _ h2 i]
  refine ⟨d + d', u ∘ finSumFinEquiv.symm, by rw [Fintype.card_sum]; omega,
    hu.comp _ finSumFinEquiv.symm.injective, fun i j => ?_⟩
  have key : ∀ x y, diagValue (Sum.elim a b) (u x) (u y) = 0 := by
    rintro (i | i) (j | j) <;>
      simp only [diagValue, Fintype.sum_sum_type, u, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
        conjugate_zero, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
    exacts [hvv i j, hww i j]
  exact key _ _

/-- **Cancellation of a pair.**  If the form `a ⊕ ⟨f, -f⟩` has a lagrangian, so has `a`. -/
theorem IsLagrangian.of_addPair {a : ι → ℂ[T;T⁻¹]} {f : ℂ[T;T⁻¹]} (hf : f ≠ 0)
    (h : IsLagrangian (Sum.elim a ![f, -f])) : IsLagrangian a := by
  obtain ⟨d, v, hd, hv, hvv⟩ := h
  rw [Fintype.card_sum, Fintype.card_fin] at hd
  obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  set p : Fin (d + 1) → ι → ℂ[T;T⁻¹] := fun i k => v i (.inl k) with hp
  set s : Fin (d + 1) → ℂ[T;T⁻¹] := fun i => v i (.inr 0) - v i (.inr 1) with hs
  have hval : ∀ i j, diagValue a (p i) (p j) +
      f * (v i (.inr 0) * conjugate (v j (.inr 0)) - v i (.inr 1) * conjugate (v j (.inr 1))) =
      0 := fun i j => by
    rw [← hvv i j]
    simp only [diagValue, Fintype.sum_sum_type, Fin.sum_univ_two, Sum.elim_inl, Sum.elim_inr,
      Matrix.cons_val_zero, Matrix.cons_val_one, hp]
    ring
  -- a combination of the family that is carried by the pair
  have hker : ∀ c : Fin (d + 1) → ℂ[T;T⁻¹], ∑ i, c i • p i = 0 → ∑ i, c i * s i = 0 →
      ∑ i, c i • v i =
        Sum.elim (0 : ι → ℂ[T;T⁻¹]) fun _ : Fin 2 => ∑ i, c i * v i (.inr 0) := by
    intro c hc hcs
    funext k
    rcases k with k | k
    · simpa [hp, Finset.sum_apply] using congrFun hc k
    · rw [Finset.sum_apply]
      fin_cases k
      · rfl
      · simp only [hs, mul_sub, Finset.sum_sub_distrib, sub_eq_zero] at hcs
        exact hcs.symm
  by_cases hsame : ∀ i, s i = 0
  · have hiso : ∀ i j, diagValue a (p i) (p j) = 0 := fun i j => by
      have := hval i j
      rwa [show v i (.inr 1) = v i (.inr 0) from (sub_eq_zero.1 (hsame i)).symm,
        show v j (.inr 1) = v j (.inr 0) from (sub_eq_zero.1 (hsame j)).symm, sub_self, mul_zero,
        add_zero] at this
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, LinearIndependent ℂ[T;T⁻¹] (p ∘ Fin.succAbove i₀) := by
      by_cases hli : LinearIndependent ℂ[T;T⁻¹] p
      · exact ⟨0, hli.comp _ (Fin.succAbove_right_injective)⟩
      obtain ⟨c, hc, i₀, hc₀⟩ := Fintype.not_linearIndependent_iff.1 hli
      refine ⟨i₀, Fintype.linearIndependent_iff.2 fun g hg => ?_⟩
      have hg' : ∑ i, (i₀.insertNth 0 g : Fin (d + 1) → ℂ[T;T⁻¹]) i • p i = 0 := by
        rw [Fin.sum_univ_succAbove _ i₀]
        simpa using hg
      set g' : Fin (d + 1) → ℂ[T;T⁻¹] := i₀.insertNth 0 g with hg'def
      have hz : ∀ c : Fin (d + 1) → ℂ[T;T⁻¹], ∑ i, c i * s i = 0 := fun c => by simp [hsame]
      set x := ∑ i, c i * v i (.inr 0) with hx
      set y := ∑ i, g' i * v i (.inr 0) with hy
      have h0 : ∑ i, (y * c i - x * g' i) • v i = 0 := by
        simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum,
          hker c hc (hz c), hker g' hg' (hz g'), ← hx, ← hy]
        funext k
        rcases k with k | k <;> simp [mul_comm]
      have hi := Fintype.linearIndependent_iff.1 hv _ h0
      have hy0 : y = 0 := by
        have := hi i₀
        rw [hg'def, Fin.insertNth_apply_same, mul_zero, sub_zero, mul_eq_zero] at this
        exact this.resolve_right hc₀
      intro j
      have h1 := Fintype.linearIndependent_iff.1 hv g' (by
        rw [hker g' hg' (hz g'), ← hy, hy0]
        funext k
        rcases k with k | k <;> rfl) (i₀.succAbove j)
      rwa [hg'def, Fin.insertNth_apply_succAbove] at h1
    exact ⟨d, _, by omega, hi₀, fun i j => hiso _ _⟩
  · push Not at hsame
    obtain ⟨i₀, hi₀⟩ := hsame
    set w : Fin d → ι ⊕ Fin 2 → ℂ[T;T⁻¹] := fun j =>
      s i₀ • v (i₀.succAbove j) - s (i₀.succAbove j) • v i₀ with hw
    have hweq : ∀ j, w j (.inr 1) = w j (.inr 0) := fun j => by
      simp only [hw, hs, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hbil : ∀ (c c' : ℂ[T;T⁻¹]) (x y z : ι ⊕ Fin 2 → ℂ[T;T⁻¹]),
        diagValue (Sum.elim a ![f, -f]) (c • x - c' • y) z =
          c * diagValue (Sum.elim a ![f, -f]) x z - c' * diagValue (Sum.elim a ![f, -f]) y z := by
      intro c c' x y z
      simp only [diagValue, Finset.mul_sum, ← Finset.sum_sub_distrib, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    have hbil' : ∀ (c c' : ℂ[T;T⁻¹]) (x y z : ι ⊕ Fin 2 → ℂ[T;T⁻¹]),
        diagValue (Sum.elim a ![f, -f]) z (c • x - c' • y) =
          conjugate c * diagValue (Sum.elim a ![f, -f]) z x -
            conjugate c' * diagValue (Sum.elim a ![f, -f]) z y := by
      intro c c' x y z
      simp only [diagValue, Finset.mul_sum, ← Finset.sum_sub_distrib, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, conjugate_sub, conjugate_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    refine ⟨d, fun j k => w j (.inl k), by omega, Fintype.linearIndependent_iff.2 fun g hg => ?_,
      fun j l => ?_⟩
    · set x := ∑ j, g j * w j (.inr 0) with hx
      have hgw : ∑ j, g j • w j = Sum.elim (0 : ι → ℂ[T;T⁻¹]) fun _ : Fin 2 => x := by
        funext k
        rcases k with k | k
        · simpa [Finset.sum_apply] using congrFun hg k
        · rw [Finset.sum_apply]
          fin_cases k
          · rfl
          · exact Finset.sum_congr rfl fun j _ => congrArg (g j * ·) (hweq j)
      have hx0 : x = 0 := by
        have h1 : diagValue (Sum.elim a ![f, -f]) (∑ j, g j • w j) (v i₀) = 0 := by
          simp only [diagValue, Finset.sum_apply, Finset.sum_mul, Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun j _ => ?_
          have h2 := hbil (s i₀) (s (i₀.succAbove j)) (v (i₀.succAbove j)) (v i₀) (v i₀)
          rw [hvv, hvv, mul_zero, mul_zero, sub_zero] at h2
          change diagValue _ (w j) (v i₀) = 0 at h2
          simp only [diagValue] at h2
          calc _ = g j * ∑ k, w j k * Sum.elim a ![f, -f] k * conjugate (v i₀ k) := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun k _ => by ring
            _ = 0 := by rw [h2, mul_zero]
        rw [hgw] at h1
        simp only [diagValue, Fintype.sum_sum_type, Fin.sum_univ_two, Sum.elim_inl, Sum.elim_inr,
          Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, Matrix.cons_val_zero,
          Matrix.cons_val_one] at h1
        have h2 : x * f * conjugate (s i₀) = 0 := by
          rw [hs, conjugate_sub]
          linear_combination h1
        refine ((mul_eq_zero.1 h2).resolve_right fun h => hi₀ ?_) |> fun h =>
          (mul_eq_zero.1 h).resolve_right hf
        rw [← Knot.IsTwistedIntersectionMatrix.conjugate_conjugate (s i₀), h, conjugate_zero]
      have h0 : ∑ i, (i₀.insertNth (-∑ j, g j * s (i₀.succAbove j)) fun j => g j * s i₀ :
          Fin (d + 1) → ℂ[T;T⁻¹]) i • v i = 0 := by
        rw [Fin.sum_univ_succAbove _ i₀]
        simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
        have h1 : ∑ j, g j • w j = 0 := by
          rw [hgw, hx0]
          funext k
          rcases k with k | k <;> rfl
        rw [← h1]
        simp only [hw, smul_sub, smul_smul, Finset.sum_sub_distrib, neg_smul, Finset.sum_smul]
        abel
      intro j
      have h2 := Fintype.linearIndependent_iff.1 hv _ h0 (i₀.succAbove j)
      rw [Fin.insertNth_apply_succAbove] at h2
      exact (mul_eq_zero.1 h2).resolve_right hi₀
    · have h0 : diagValue (Sum.elim a ![f, -f]) (w j) (w l) = 0 := by
        rw [hw, hbil, hbil', hbil', hvv, hvv, hvv, hvv]
        ring
      simp only [diagValue, Fintype.sum_sum_type, Fin.sum_univ_two, Sum.elim_inl, Sum.elim_inr,
        Matrix.cons_val_zero, Matrix.cons_val_one, hweq] at h0
      rw [diagValue]
      linear_combination h0

end Family

/-- The entries of nonsingular diagonal hermitian forms. -/
abbrev Entry : Type := {f : ℂ[T;T⁻¹] // IsSelfConj f ∧ f ≠ 0}

/-- The opposite entry. -/
def Entry.neg (f : Entry) : Entry := ⟨-f.1, f.2.1.neg, neg_ne_zero.2 f.2.2⟩

/-- The multiset `m` is the one of the entries of a metabolic diagonal form. -/
def IsMetabolicEntries (m : Multiset Entry) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (a : ι → Entry),
    Finset.univ.val.map a = m ∧ IsLagrangian fun i => (a i).1

/-- Sums of metabolic multisets are metabolic. -/
theorem IsMetabolicEntries.add {m m' : Multiset Entry} (h : IsMetabolicEntries m)
    (h' : IsMetabolicEntries m') : IsMetabolicEntries (m + m') := by
  obtain ⟨ι, _, a, rfl, ha⟩ := h
  obtain ⟨κ, _, b, rfl, hb⟩ := h'
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim a b, ?_, ?_⟩
  · simp [Finset.univ_disjSum_univ.symm, Finset.disjSum, Multiset.disjSum]
  · convert ha.sum hb using 1
    funext i
    rcases i with i | i <;> rfl

/-- The multiset without entries is metabolic. -/
theorem isMetabolicEntries_zero : IsMetabolicEntries 0 :=
  ⟨Fin 0, inferInstance, Fin.elim0, rfl, 0, Fin.elim0, by simp,
    linearIndependent_empty_type, fun i => i.elim0⟩

/-- The pair `⟨f, -f⟩` is metabolic. -/
theorem isMetabolicEntries_pair (f : Entry) : IsMetabolicEntries {f, f.neg} := by
  refine ⟨Fin 2, inferInstance, ![f, f.neg], by simp [Fin.univ_succ],
    1, fun _ _ => 1, by simp, ?_, fun i j => ?_⟩
  · exact linearIndependent_unique_iff.2 fun h => one_ne_zero (congrFun h 0)
  · simp [diagValue, Entry.neg, show conjugate (1 : ℂ[T;T⁻¹]) = 1 from isSelfConj_one]

/-- **Cancellation.**  A metabolic sum with a pair leaves a metabolic multiset. -/
theorem IsMetabolicEntries.of_add_pair {m : Multiset Entry} {f : Entry}
    (h : IsMetabolicEntries (m + {f, f.neg})) : IsMetabolicEntries m := by
  obtain ⟨κ, _, b, hb, hl⟩ := h
  obtain ⟨ι, _, a, rfl⟩ : ∃ (ι : Type) (_ : Fintype ι) (a : ι → Entry),
      Finset.univ.val.map a = m := by
    refine Quotient.inductionOn m fun l => ⟨Fin l.length, inferInstance, l.get, ?_⟩
    simp [Fin.univ_val_map]
  refine ⟨ι, inferInstance, a, rfl, IsLagrangian.of_addPair f.2.2 (hl.of_map_eq ?_)⟩
  have e : (Sum.elim (fun i => (a i).1) ![f.1, -f.1] : ι ⊕ Fin 2 → ℂ[T;T⁻¹]) =
      Subtype.val ∘ Sum.elim a ![f, f.neg] := by
    funext i
    rcases i with i | i
    · rfl
    · fin_cases i <;> rfl
  rw [e, ← Multiset.map_map, show (fun i => (b i).1) = Subtype.val ∘ b from rfl,
    ← Multiset.map_map, hb]
  simp [Finset.univ_disjSum_univ.symm, Finset.disjSum, Multiset.disjSum, Fin.univ_succ]

/-- A metabolic sum with pairs leaves a metabolic multiset. -/
theorem IsMetabolicEntries.of_add_pairs {m n : Multiset Entry}
    (h : IsMetabolicEntries (m + (n + n.map Entry.neg))) : IsMetabolicEntries m := by
  induction n using Multiset.induction_on generalizing m with
  | empty => simpa using h
  | cons f n ih =>
    refine (ih (m := m + {f, f.neg}) ?_).of_add_pair
    convert h using 1
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add, Multiset.map_add,
      Multiset.map_singleton]
    abel

/-- Opposite entries are opposite twice. -/
theorem Entry.neg_neg (f : Entry) : f.neg.neg = f := Subtype.ext (_root_.neg_neg f.1)

/-- A metabolic multiset stays metabolic with all signs changed. -/
theorem IsMetabolicEntries.map_neg {m : Multiset Entry} (h : IsMetabolicEntries m) :
    IsMetabolicEntries (m.map Entry.neg) := by
  obtain ⟨ι, _, a, rfl, d, v, hd, hv, hvv⟩ := h
  refine ⟨ι, inferInstance, Entry.neg ∘ a, (Multiset.map_map _ _ _).symm, d, v, hd, hv,
    fun i j => ?_⟩
  have := hvv i j
  simp only [diagValue] at this ⊢
  simp [Entry.neg, this]

/-- A multiset minus itself is metabolic. -/
theorem isMetabolicEntries_self (m : Multiset Entry) :
    IsMetabolicEntries (m + m.map Entry.neg) := by
  induction m using Multiset.induction_on with
  | empty => simpa using isMetabolicEntries_zero
  | cons f m ih =>
    convert (isMetabolicEntries_pair f).add ih using 1
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add, Multiset.map_add,
      Multiset.map_singleton]
    abel

/-- Witt equivalence of multisets of entries. -/
def wittCon : AddCon (Multiset Entry) where
  r m m' := IsMetabolicEntries (m + m'.map Entry.neg)
  iseqv :=
    { refl := isMetabolicEntries_self
      symm := fun {m m'} h => by
        simpa [Multiset.map_map, Function.comp_def, Entry.neg_neg, add_comm] using h.map_neg
      trans := fun {m m' m''} h h' => by
        refine (IsMetabolicEntries.of_add_pairs (n := m') ?_)
        convert h.add h' using 1
        abel }
  add' {a b c d} h h' := by
    convert h.add h' using 1
    rw [Multiset.map_add]
    abel

/-- The Witt group of the diagonal forms, as the units of the monoid of classes. -/
abbrev WittClass : Type := @AddUnits wittCon.Quotient wittCon.addCommMonoid.toAddMonoid

/-- The class of an entry. -/
def cls (f : Entry) : WittClass where
  val := wittCon.mk' {f}
  neg := wittCon.mk' {f.neg}
  val_neg := by
    rw [← map_add, ← map_zero wittCon.mk']
    exact (AddCon.eq _).2 (by
      simpa [wittCon, ← Multiset.insert_eq_cons] using isMetabolicEntries_pair f)
  neg_val := by
    rw [← map_add, ← map_zero wittCon.mk']
    exact (AddCon.eq _).2 (by
      simpa [wittCon, ← Multiset.insert_eq_cons, add_comm] using isMetabolicEntries_pair f)

/-- The class of the opposite entry is the opposite class. -/
theorem cls_neg (f : Entry) : cls f.neg = -cls f := AddUnits.ext rfl

/-- The class of a sum of entries. -/
theorem val_sum_cls (m : Multiset Entry) : ((m.map cls).sum : WittClass).val = wittCon.mk' m := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons f m ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, AddUnits.val_add, ih, ← Multiset.singleton_add,
      map_add]
    rfl

/-- **Class zero means metabolic.** -/
theorem isLagrangian_of_sum_cls_eq_zero {ι : Type} [Fintype ι] (a : ι → Entry)
    (h : ∑ i, cls (a i) = 0) : IsLagrangian fun i => (a i).1 := by
  have h' : wittCon.mk' (Finset.univ.val.map a) = wittCon.mk' 0 := by
    rw [← val_sum_cls, Multiset.map_map, map_zero]
    exact congrArg AddUnits.val h
  obtain ⟨κ, _, b, hb, hl⟩ : IsMetabolicEntries
      (Finset.univ.val.map a + Multiset.map Entry.neg 0) :=
    (AddCon.eq _).1 h'
  rw [Multiset.map_zero, add_zero] at hb
  refine hl.of_map_eq ?_
  rw [show (fun i => (b i).1) = Subtype.val ∘ b from rfl,
    show (fun i => (a i).1) = Subtype.val ∘ a from rfl, ← Multiset.map_map, hb, Multiset.map_map]

/-- Equal classes from metabolic differences. -/
theorem sum_cls_eq_of_isMetabolicEntries {m m' : Multiset Entry}
    (h : IsMetabolicEntries (m + m'.map Entry.neg)) : (m.map cls).sum = (m'.map cls).sum :=
  AddUnits.ext (by rw [val_sum_cls, val_sum_cls]; exact (AddCon.eq _).2 h)

/-- Square norms do not change a class. -/
theorem cls_sqNorm {f g : Entry} {u : ℂ[T;T⁻¹]} (h : g.1 = f.1 * sqNorm u) : cls g = cls f := by
  have hm : IsMetabolicEntries ({g} + Multiset.map Entry.neg {f}) := by
    refine ⟨Fin 2, inferInstance, ![g, f.neg], by simp [Fin.univ_succ], 1, fun _ => ![1, u],
      by simp, ?_, fun i j => ?_⟩
    · exact linearIndependent_unique_iff.2 fun h => one_ne_zero (congrFun h 0)
    · simp only [diagValue, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Entry.neg, h, sqNorm, show conjugate (1 : ℂ[T;T⁻¹]) = 1 from isSelfConj_one]
      ring
  simpa using sum_cls_eq_of_isMetabolicEntries hm

/-- The values of a binary form give its other diagonalisations. -/
theorem cls_binary {p q r s : Entry} {u v : ℂ[T;T⁻¹]}
    (hr : r.1 = p.1 * sqNorm u + q.1 * sqNorm v) (hs : s.1 = p.1 * q.1 * r.1) :
    cls p + cls q = cls r + cls s := by
  have hp : conjugate p.1 = p.1 := p.2.1
  have hq : conjugate q.1 = q.1 := q.2.1
  have h1 : conjugate (1 : ℂ[T;T⁻¹]) = 1 := isSelfConj_one
  have hm : IsMetabolicEntries (({p, q} : Multiset Entry) + Multiset.map Entry.neg {r, s}) := by
    refine ⟨Fin 4, inferInstance, ![p, q, r.neg, s.neg],
      by simp [Fin.univ_succ, ← Multiset.singleton_add]; abel, 2,
      ![![u, v, 1, 0], ![q.1 * conjugate v, -(p.1 * conjugate u), 0, 1]], by simp, ?_,
      fun i j => ?_⟩
    · refine Fintype.linearIndependent_iff.2 fun c hc => ?_
      have h2 := congrFun hc 2
      have h3 := congrFun hc 3
      simp [Fin.sum_univ_two, smul_eq_mul] at h2 h3
      intro i
      fin_cases i
      exacts [h2, h3]
    · fin_cases i <;> fin_cases j <;>
        simp [diagValue, Fin.sum_univ_four, Entry.neg, hr, hs, sqNorm, conjugate_mul,
          conjugate_zero, Knot.IsTwistedIntersectionMatrix.conjugate_conjugate, hp, hq, h1,
          show ∀ x, conjugate (-x) = -conjugate x from fun x => by
            rw [← zero_sub, conjugate_sub, conjugate_zero, zero_sub]] <;>
        ring
  simpa [← Multiset.singleton_add] using sum_cls_eq_of_isMetabolicEntries hm

end FarTopology.CG.WittCircle
