import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finsupp.SMul
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic.Abel

/-!
# Boundary words in free groups

A family of words in a basis is a boundary system when every signed letter occurs in it exactly
once and the corners that the words turn form a single cycle at the vertex, as for the boundary
circles of a compact surface cut open to a polygon. If conjugates of some of the words lift
through a homomorphism and a combination of the lifts with non-zero coefficients dies in the
abelianisation, then the homomorphism is onto and all the words take part: on the coset graph of
the image an edge met by one lifted word is met by the opposite one, so the lifts fill the graph.

## Main definitions

* `Canon.IsBoundarySystem`: boundary systems of words.

## Main results

* `Canon.IsBoundarySystem.sum_abelianization_eq_zero`: the words sum to zero in the abelianisation.
* `Canon.IsBoundarySystem.mem_of_sum_eq_zero`: the lifted words fill every transitive action.
* `Canon.IsBoundarySystem.range_eq_top_of_sum_eq_zero`: the homomorphism is onto.
-/

noncomputable section

open Function Finset

namespace Canon

variable {α ι : Type*}

/-- Words in which every signed letter occurs exactly once and whose corners form one cycle: a
set of letters leaving the vertex that is closed under turning each corner is full. -/
structure IsBoundarySystem (w : ι → List (α × Bool)) : Prop where
  ne_nil : ∀ i, w i ≠ []
  bijective_letter : Bijective fun p : Σ i, Fin (w i).length => (w p.1)[p.2]
  eq_univ : ∀ S : Set (α × Bool), S.Nonempty → (∀ i (k : ℕ) (hk : k < (w i).length),
    ((w i)[k].1, !(w i)[k].2) ∈ S →
      (w i)[(k + (w i).length - 1) % (w i).length]'(Nat.mod_lt _ (by omega)) ∈ S) → S = Set.univ

namespace BoundaryWords

variable {X : Type*} [MulAction (FreeGroup α) X]

/-- The chain of the edge walked by a letter from a point: the edge of a generator is named by its
source. -/
def stepChain (l : α × Bool) (x : X) : X × α →₀ ℤ :=
  if l.2 then Finsupp.single (x, l.1) 1
  else Finsupp.single ((FreeGroup.mk [l]) • x, l.1) (-1)

/-- A generator acts on the points with a chain, adding the edge that it walks. -/
def chainPerm (a : α) : Equiv.Perm (X × (X × α →₀ ℤ)) where
  toFun p := (FreeGroup.of a • p.1, p.2 + Finsupp.single (p.1, a) 1)
  invFun p := ((FreeGroup.of a)⁻¹ • p.1,
    p.2 - Finsupp.single ((FreeGroup.of a)⁻¹ • p.1, a) 1)
  left_inv p := by simp
  right_inv p := by simp

/-- The action on points with a chain. -/
def chainHom : FreeGroup α →* Equiv.Perm (X × (X × α →₀ ℤ)) :=
  FreeGroup.lift chainPerm

/-- The chain walked by an element from a point. -/
def chain (g : FreeGroup α) (x : X) : X × α →₀ ℤ :=
  (chainHom g (x, 0)).2

theorem chainHom_apply (g : FreeGroup α) (x : X) (v : X × α →₀ ℤ) :
    chainHom g (x, v) = (g • x, v + chain g x) := by
  have key : ∀ (x : X) (v : X × α →₀ ℤ),
      chainHom g (x, v) = (g • x, v + (chainHom g (x, 0)).2) := by
    induction g using FreeGroup.induction_on with
    | C1 => simp
    | of a => intro x v; simp [chainHom, chainPerm]
    | inv_of a _ =>
      intro x v
      simp [chainHom, chainPerm, Equiv.Perm.inv_def, sub_eq_add_neg]
    | mul g h hg hh =>
      intro x v
      simp only [map_mul, Equiv.Perm.mul_apply]
      rw [hh x v, hh x 0, hg, hg (h • x) (0 + _)]
      simp [mul_smul, add_assoc]
  exact key x v

theorem chain_mul (g h : FreeGroup α) (x : X) :
    chain (g * h) x = chain h x + chain g (h • x) := by
  simp only [chain, map_mul, Equiv.Perm.mul_apply]
  rw [chainHom_apply h, chainHom_apply g, zero_add]
  rfl

@[simp] theorem chain_one (x : X) : chain (1 : FreeGroup α) x = 0 := by
  simp [chain]

theorem chain_letter (l : α × Bool) (x : X) :
    chain (FreeGroup.mk [l]) x = stepChain l x := by
  obtain ⟨a, b⟩ := l
  have e : FreeGroup.mk [(a, false)] = (FreeGroup.of a)⁻¹ := rfl
  have e' : FreeGroup.mk [(a, true)] = FreeGroup.of a := rfl
  cases b
  · simp [chain, stepChain, e, chainHom, chainPerm, Equiv.Perm.inv_def, ← Finsupp.single_neg]
  · simp [chain, stepChain, e', chainHom, chainPerm]

/-- The point at which a letter of a word is applied. -/
def stateAt (L : List (α × Bool)) (x : X) (k : ℕ) : X :=
  FreeGroup.mk (L.drop (k + 1)) • x

theorem chain_mk (L : List (α × Bool)) (x : X) :
    chain (FreeGroup.mk L) x = ∑ k : Fin L.length, stepChain L[k] (stateAt L x k) := by
  induction L with
  | nil => exact chain_one x
  | cons l L ih =>
    rw [show FreeGroup.mk (l :: L) = FreeGroup.mk [l] * FreeGroup.mk L by
        rw [FreeGroup.mul_mk]; rfl,
      chain_mul, chain_letter, ih]
    refine Eq.trans ?_ (Fin.sum_univ_succ (n := L.length) _).symm
    rw [add_comm]
    simp [stateAt]

end BoundaryWords

open BoundaryWords

namespace IsBoundarySystem

variable {w : ι → List (α × Bool)} {X : Type*} [MulAction (FreeGroup α) X]

/-- The points at which the lifted words take each letter fill a transitive action, once the
chains of the lifts cancel. -/
theorem mem_of_sum_eq_zero (hw : IsBoundarySystem w) [MulAction.IsPretransitive (FreeGroup α) X]
    {J : Finset (ι × X)} (hJ : J.Nonempty) (ε : ι × X → ℤ) (hε : ∀ j ∈ J, ε j ≠ 0)
    (hfix : ∀ j ∈ J, FreeGroup.mk (w j.1) • j.2 = j.2)
    (hsum : ∑ j ∈ J, ε j • chain (FreeGroup.mk (w j.1)) j.2 = 0) (i : ι) (x : X) :
    (i, x) ∈ J := by
  classical
  -- a letter is used at a point when some lifted word applies it there
  let U : α × Bool → X → Prop := fun l y => ∃ j ∈ J, ∃ k : Fin (w j.1).length,
    (w j.1)[k] = l ∧ stateAt (w j.1) j.2 k = y
  have huniq : ∀ {l y}, ∀ j ∈ J, ∀ (k : Fin (w j.1).length), (w j.1)[k] = l →
      stateAt (w j.1) j.2 k = y → ∀ j' ∈ J, ∀ (k' : Fin (w j'.1).length),
      (w j'.1)[k'] = l → stateAt (w j'.1) j'.2 k' = y →
      (⟨j, k⟩ : Σ j : ι × X, Fin (w j.1).length) = ⟨j', k'⟩ := by
    intro l y j _ k hk hy j' _ k' hk' hy'
    obtain ⟨i, z⟩ := j
    obtain ⟨i', z'⟩ := j'
    cases hw.bijective_letter.1 (a₁ := ⟨i, k⟩) (a₂ := ⟨i', k'⟩) (hk.trans hk'.symm)
    rw [show z = z' from MulAction.injective _ (hy.trans hy'.symm)]
  have hflip : ∀ {l y}, U l y → U (l.1, !l.2) (FreeGroup.mk [l] • y) := by
    rintro l y ⟨j, hj, k, hk, hy⟩
    by_contra hne
    let e : X × α := if l.2 then (y, l.1) else (FreeGroup.mk [l] • y, l.1)
    have hsingle : ∀ j' ∈ J, ∀ k' : Fin (w j'.1).length,
        (⟨j', k'⟩ : Σ j : ι × X, Fin (w j.1).length) ≠ ⟨j, k⟩ →
        stepChain (w j'.1)[k'] (stateAt (w j'.1) j'.2 k') e = 0 := by
      intro j' hj' k' hne'
      obtain ⟨a, b⟩ := l
      set y' := stateAt (w j'.1) j'.2 k' with hy'
      rcases hl : (w j'.1)[k'] with ⟨a', b'⟩
      rw [stepChain]
      by_contra h0
      have hb : a' = a := by
        by_contra ha
        cases b <;> cases b' <;> simp [e, Ne.symm ha] at h0
      subst hb
      by_cases hbb : b' = b
      · subst hbb
        refine hne' (huniq j' hj' k' hl rfl j hj k hk ?_)
        cases b' <;> simp [e, Finsupp.single_apply] at h0
        · exact hy.trans h0.symm
        · exact hy.trans h0.symm
      · refine hne ⟨j', hj', k', by rw [hl]; cases b <;> cases b' <;> simp at hbb ⊢, ?_⟩
        cases b <;> cases b' <;> simp [e, Finsupp.single_apply] at hbb h0
        · simpa using h0
        · rw [← hy', ← h0]
          exact (smul_inv_smul (FreeGroup.of a') y').symm
    have hcoef := congrArg (fun v : X × α →₀ ℤ => v e) hsum
    simp only [chain_mk, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply,
      Finsupp.coe_zero, Pi.zero_apply] at hcoef
    rw [Finset.sum_eq_single_of_mem j hj fun j' hj' hne' => by
      rw [Finset.sum_eq_zero fun k' _ => hsingle j' hj' k' fun h =>
        hne' (congrArg Sigma.fst h), smul_zero]] at hcoef
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k) fun k' _ hne' =>
      hsingle j hj k' fun h => hne' (eq_of_heq (Sigma.mk.injEq .. ▸ h).2)] at hcoef
    refine hε j hj ?_
    obtain ⟨a, b⟩ := l
    cases b <;> simpa [stepChain, hk, hy, e] using hcoef
  -- turning a corner keeps the point
  have hcorner : ∀ (i : ι) (k : ℕ) (hk : k < (w i).length) {y},
      U ((w i)[k].1, !(w i)[k].2) y →
      U ((w i)[(k + (w i).length - 1) % (w i).length]'(Nat.mod_lt _ (by omega))) y := by
    intro i k hk y hU
    have h2 := hflip hU
    simp only [Bool.not_not] at h2
    obtain ⟨⟨i', z⟩, hj, k', hk', hy'⟩ := h2
    cases hw.bijective_letter.1 (a₁ := ⟨i', k'⟩) (a₂ := ⟨i, ⟨k, hk⟩⟩) hk'
    refine ⟨(i, z), hj, ⟨(k + (w i).length - 1) % (w i).length, Nat.mod_lt _ (by omega)⟩, rfl, ?_⟩
    have hmove : FreeGroup.mk ((w i).drop k) • z = y := by
      rw [List.drop_eq_getElem_cons hk, show FreeGroup.mk ((w i)[k] :: (w i).drop (k + 1)) =
        FreeGroup.mk [(w i)[k]] * FreeGroup.mk ((w i).drop (k + 1)) by rw [FreeGroup.mul_mk]; rfl,
        mul_smul]
      change stateAt (w i) z k = _ at hy'
      show FreeGroup.mk [(w i)[k]] • stateAt (w i) z k = y
      rw [hy']
      obtain ⟨a, b⟩ := (w i)[k]
      cases b
      · exact inv_smul_smul (FreeGroup.of a) y
      · exact smul_inv_smul (FreeGroup.of a) y
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp only [Nat.zero_add, Nat.mod_eq_of_lt (show (w i).length - 1 < (w i).length by omega),
        stateAt]
      rw [show (w i).length - 1 + 1 = (w i).length by omega, List.drop_length]
      rw [List.drop_zero] at hmove
      exact (one_smul _ z).trans ((hfix _ hj).symm.trans hmove)
    · simp only [show (k + (w i).length - 1) % (w i).length = k - 1 by
        rw [show k + (w i).length - 1 = k - 1 + (w i).length by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)], stateAt]
      rwa [show k - 1 + 1 = k by omega]
  have hfull : ∀ {l y}, U l y → ∀ m, U m y := fun {l y} h m => by
    have := hw.eq_univ {m | U m y} ⟨l, h⟩ fun i k hk => hcorner i k hk
    exact Set.eq_univ_iff_forall.1 this m
  -- so every point uses every letter
  obtain ⟨⟨i₀, x₀⟩, hj₀⟩ := hJ
  have hpos := List.length_pos_iff.2 (hw.ne_nil i₀)
  have hall : ∀ (g : FreeGroup α) {y}, (∀ m, U m y) → ∀ m, U m (g • y) := by
    intro g
    induction g using FreeGroup.induction_on with
    | C1 => simp
    | of a => exact fun {y} h => hfull (hflip (h (a, true)))
    | inv_of a _ => exact fun {y} h => hfull (hflip (h (a, false)))
    | mul g g' hg hg' => intro y h m; rw [mul_smul]; exact hg (hg' h) m
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (FreeGroup α) x₀ x
  have hx₀ : U ((w i₀)[(w i₀).length - 1]'(by omega)) x₀ :=
    ⟨(i₀, x₀), hj₀, ⟨(w i₀).length - 1, Nat.sub_lt hpos one_pos⟩, rfl, by
      simp only [stateAt]
      rw [show (w i₀).length - 1 + 1 = (w i₀).length by omega, List.drop_length]
      exact one_smul _ x₀⟩
  have hlen := List.length_pos_iff.2 (hw.ne_nil i)
  obtain ⟨⟨i', z⟩, hj, k, hk, hy⟩ :=
    hall g (hfull hx₀) ((w i)[(w i).length - 1]'(by omega))
  cases hw.bijective_letter.1 (a₁ := ⟨i', k⟩) (a₂ := ⟨i, ⟨(w i).length - 1, by omega⟩⟩) hk
  simp only [stateAt] at hy
  rw [show (w i).length - 1 + 1 = (w i).length by omega, List.drop_length] at hy
  rwa [← show z = x from ((one_smul _ z).symm.trans hy).trans hg]

/-- A homomorphism to a free group through which conjugates of some boundary words lift, so that
a combination of the lifts with non-zero coefficients dies in the abelianisation, is onto, and all
words take part. -/
theorem range_eq_top_of_sum_eq_zero (hw : IsBoundarySystem w) {K : Type*} [Group K]
    (f : K →* FreeGroup α) {J : Finset ι} (hJ : J.Nonempty) (u : ι → FreeGroup α) (k : ι → K)
    (ε : ι → ℤ) (hε : ∀ i ∈ J, ε i ≠ 0)
    (hk : ∀ i ∈ J, f (k i) = u i * FreeGroup.mk (w i) * (u i)⁻¹)
    (hsum : ∑ i ∈ J, ε i • Additive.ofMul (Abelianization.of (k i)) = 0) :
    f.range = ⊤ ∧ ∀ i, i ∈ J := by
  classical
  let X := FreeGroup α ⧸ f.range
  let o : X := QuotientGroup.mk 1
  have hfix : ∀ h, f h • o = o := fun h => by
    show (QuotientGroup.mk (f h * 1) : X) = QuotientGroup.mk 1
    rw [mul_one, QuotientGroup.eq, mul_one]
    exact inv_mem ⟨h, rfl⟩
  let x : ι → X := fun i => (u i)⁻¹ • o
  have hxfix : ∀ i ∈ J, FreeGroup.mk (w i) • x i = x i := fun i hi => by
    have h := hfix (k i)
    rw [hk i hi, mul_smul, mul_smul] at h
    exact smul_left_cancel_iff _ |>.1 (h.trans (smul_inv_smul (u i) o).symm)
  -- the chain from the base point is a homomorphism
  let ψ : K →* Multiplicative (X × α →₀ ℤ) :=
    MonoidHom.mk' (fun h => .ofAdd (chain (f h) o)) fun h h' => by
      rw [← ofAdd_add, map_mul, chain_mul, hfix h', add_comm]
  have hψ : ∀ i ∈ J, MonoidHom.toAdditiveLeft (Abelianization.lift ψ)
      (.ofMul (Abelianization.of (k i))) = chain (FreeGroup.mk (w i)) (x i) := by
    intro i hi
    show chain (f (k i)) o = _
    rw [hk i hi, chain_mul, chain_mul, show (u i)⁻¹ • o = x i from rfl, hxfix i hi]
    have h0 := chain_mul (u i) (u i)⁻¹ o
    rw [mul_inv_cancel, chain_one, show (u i)⁻¹ • o = x i from rfl] at h0
    rw [eq_neg_of_add_eq_zero_left h0.symm]
    abel
  let J' : Finset (ι × X) := J.image fun i => (i, x i)
  have hsum' : ∑ j ∈ J', ε j.1 • chain (FreeGroup.mk (w j.1)) j.2 = 0 := by
    rw [Finset.sum_image fun i _ i' _ h => congrArg Prod.fst h]
    have := congrArg (MonoidHom.toAdditiveLeft (Abelianization.lift ψ)) hsum
    rw [map_sum, map_zero] at this
    refine Eq.trans (Finset.sum_congr rfl fun i hi => ?_) this
    rw [map_zsmul, hψ i hi]
  have key := hw.mem_of_sum_eq_zero (J := J') (hJ.image _) (fun j => ε j.1)
    (fun j hj => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
      exact hε i hi)
    (fun j hj => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
      exact hxfix i hi)
    hsum'
  have hfull : ∀ i (y : X), i ∈ J ∧ y = x i := fun i y => by
    obtain ⟨i', hi, h⟩ := Finset.mem_image.1 (key i y)
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    exact ⟨hi, rfl⟩
  obtain ⟨i₀, hi₀⟩ := hJ
  refine ⟨(Subgroup.eq_top_iff' _).2 fun g => ?_, fun i => (hfull i o).1⟩
  have h := ((hfull i₀ (g • o)).2.trans (hfull i₀ o).2.symm)
  have h' : (QuotientGroup.mk (g * 1) : X) = QuotientGroup.mk 1 := h
  rw [mul_one, QuotientGroup.eq, mul_one] at h'
  simpa using inv_mem h'

/-- The boundary words sum to zero in the abelianisation, as each letter meets its inverse. -/
theorem sum_abelianization_eq_zero [Fintype ι] (hw : IsBoundarySystem w) :
    ∑ i, Additive.ofMul (Abelianization.of (FreeGroup.mk (w i))) = 0 := by
  classical
  let v : α × Bool → Additive (Abelianization (FreeGroup α)) := fun l =>
    .ofMul (Abelianization.of (FreeGroup.mk [l]))
  have hv : ∀ L : List (α × Bool),
      Additive.ofMul (Abelianization.of (FreeGroup.mk L)) = ∑ k : Fin L.length, v L[k] := by
    intro L
    induction L with
    | nil => simp [← FreeGroup.one_eq_mk]
    | cons l L ih =>
      rw [show FreeGroup.mk (l :: L) = FreeGroup.mk [l] * FreeGroup.mk L by
        rw [FreeGroup.mul_mk]; rfl, map_mul, ofMul_mul, ih]
      exact (Fin.sum_univ_succ (n := L.length) fun k => v (l :: L)[k]).symm
  let e : (Σ i, Fin (w i).length) ≃ α × Bool := Equiv.ofBijective _ hw.bijective_letter
  let _ : Fintype α := Fintype.ofSurjective (fun p => (e p).1) fun a =>
    ⟨e.symm (a, true), by simp⟩
  simp only [hv]
  rw [← Fintype.sum_sigma' fun i (k : Fin (w i).length) => v (w i)[k]]
  refine (Fintype.sum_equiv e _ v fun _ => rfl).trans ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [Fintype.sum_bool, ← ofMul_mul, ← map_mul, FreeGroup.mul_mk]
  have : FreeGroup.mk ([(a, true)] ++ [(a, false)]) = 1 :=
    (FreeGroup.mul_mk).symm.trans (mul_inv_cancel (FreeGroup.of a))
  rw [this, map_one, ofMul_one]

end IsBoundarySystem

end Canon
