import Canon.Lemmas.RingTheory.RegularQuotientExt.Iterate
import Mathlib.Algebra.Group.UniqueProds.Basic
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Basic

/-!
# Regular families in free extensions of monoid algebras

In the algebra `k[(σ →₀ ℕ) × (τ →₀ ℤ)]` the variables of `σ` and the `z_t - 1`, `t` in `τ`, are
regular in any order.  A family regular in a commutative ring is regular in every algebra that is
free over it.

* `CentralRegular.isRegularFamily_of_basis`: the transfer to a free algebra.
* `CentralRegular.isQuotientBy_univ_of_basis`: a surjection of the right dimension presents the
  quotient by the whole family.
* `MonoidAlgebraRegular.mul_mem_span_imp`: regularity in the monoid algebra.
* `MonoidAlgebraRegular.exists_sub_algebraMap_mem`: the monoid algebra is the scalars modulo the
  whole family.
-/

noncomputable section

universe u

namespace CentralRegular

variable {k : Type u} [Field k] {A : Type u} [Ring A] [Algebra k A] {ι : Type*}
  {R : Type*} [CommRing R] {G : Type*}

/-- **A family regular in a commutative ring is regular in an algebra free over it.** -/
theorem isRegularFamily_of_basis [DecidableEq ι] [Algebra R A] (β : Module.Basis G R A)
    (f : ι → Subalgebra.center k A) (r : ι → R) (hf : ∀ i, algebraMap R A (r i) = f i)
    (hreg : ∀ s : Finset ι, ∀ i, i ∉ s → ∀ a, r i * a ∈ Ideal.span (r '' s) →
      a ∈ Ideal.span (r '' s)) :
    IsRegularFamily f := by
  have hcoord : ∀ (s : Finset ι) (a : A), a ∈ centralSpan f s →
      ∀ g, β.repr a g ∈ Ideal.span (r '' s) := by
    intro s a ha
    suffices h : ∀ c g, β.repr (c * a) g ∈ Ideal.span (r '' s) by simpa using h 1
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, hj, rfl⟩ := hx
      intro c g
      show β.repr (c * (f j : A)) g ∈ _
      rw [← hf, ← Algebra.commutes, ← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨j, hj, rfl⟩)
    | zero => intro c g; simp
    | add x y _ _ hx hy =>
      intro c g
      rw [mul_add, map_add, Finsupp.add_apply]
      exact add_mem (hx c g) (hy c g)
    | smul d x _ hx => intro c g; rw [smul_eq_mul, ← mul_assoc]; exact hx _ g
  intro s i hi a ha
  have h := fun g => hreg s i hi (β.repr a g) (by
    have := hcoord s _ ha g
    rwa [← hf, ← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul] at this)
  rw [← β.linearCombination_repr a, Finsupp.linearCombination_apply]
  refine Submodule.sum_mem _ fun g _ => ?_
  have hle : ∀ x ∈ Ideal.span (r '' s), algebraMap R A x ∈ centralSpan f s := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, hj, rfl⟩ := hy
      rw [hf]
      exact Ideal.subset_span ⟨j, hj, rfl⟩
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul c x _ hx => rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hx
  show β.repr a g • β g ∈ centralSpan f s
  rw [Algebra.smul_def]
  exact Ideal.mul_mem_right _ _ (hle _ (h g))

/-- **A surjection of the right dimension presents the quotient by the whole family**, when the
commutative ring is the scalars modulo the family. -/
theorem isQuotientBy_univ_of_basis [Algebra k R] [Algebra R A] [IsScalarTower k R A] [Fintype G]
    [Fintype ι] (β : Module.Basis G R A) (f : ι → Subalgebra.center k A) (r : ι → R)
    (hf : ∀ i, algebraMap R A (r i) = f i)
    (hscal : ∀ x : R, ∃ c : k, x - algebraMap k R c ∈ Ideal.span (r '' ↑(Finset.univ : Finset ι)))
    {H : Type u} [Ring H] [Algebra k H] (π : A →ₐ[k] H) (hsurj : Function.Surjective π)
    (hkill : ∀ i, π (f i) = 0) (hdim : Module.finrank k H = Fintype.card G) :
    IsQuotientBy f π Finset.univ := by
  classical
  have hker : ∀ a ∈ centralSpan f Finset.univ, π a = 0 := fun a ha => by
    induction ha using Submodule.span_induction with
    | mem x hx => obtain ⟨i, -, rfl⟩ := hx; exact hkill i
    | zero => exact map_zero _
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul c x _ hx => rw [smul_eq_mul, map_mul, hx, mul_zero]
  have hmod : ∀ a, ∃ c : G → k, a - ∑ g, c g • β g ∈ centralSpan f Finset.univ := fun a => by
    choose c hc using fun g => hscal (β.repr a g)
    refine ⟨c, ?_⟩
    have e : a - ∑ g, c g • β g = ∑ g, (β.repr a g - algebraMap k R (c g)) • β g := by
      simp only [sub_smul, algebraMap_smul, Finset.sum_sub_distrib]
      rw [β.sum_repr]
    rw [e]
    refine Submodule.sum_mem _ fun g _ => ?_
    rw [Algebra.smul_def]
    refine Ideal.mul_mem_right _ _ ?_
    have hx := hc g
    generalize β.repr a g - algebraMap k R (c g) = x at hx ⊢
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, hi, rfl⟩ := hy
      rw [hf]
      exact Ideal.subset_span ⟨i, hi, rfl⟩
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul d x _ hx => rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hx
  have hspan : ⊤ ≤ Submodule.span k (Set.range fun g => π (β g)) := fun y _ => by
    obtain ⟨a, rfl⟩ := hsurj y
    obtain ⟨c, hc⟩ := hmod a
    have e := hker _ hc
    rw [map_sub, sub_eq_zero, map_sum] at e
    rw [e]
    exact sum_mem fun g _ => by
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)
  have hli : LinearIndependent k fun g => π (β g) :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hspan hdim.symm
  refine ⟨hsurj, fun a => ⟨fun ha => ?_, hker a⟩⟩
  obtain ⟨c, hc⟩ := hmod a
  have e := hker _ hc
  rw [map_sub, ha, zero_sub, neg_eq_zero, map_sum] at e
  simp only [map_smul] at e
  have h0 := Fintype.linearIndependent_iff.1 hli c e
  simpa [h0] using hc

end CentralRegular

namespace MonoidAlgebraRegular

variable {k : Type*} [Field k] {σ τ : Type*}

/-- The variables of `σ` and the differences `z_t - 1`, `t` in `τ`. -/
def regularElem (i : σ ⊕ τ) : AddMonoidAlgebra k ((σ →₀ ℕ) × (τ →₀ ℤ)) :=
  Sum.elim (fun r => AddMonoidAlgebra.single (Finsupp.single r 1, 0) 1)
    (fun t => AddMonoidAlgebra.single (0, Finsupp.single t 1) 1 - 1) i

variable (s : Finset (σ ⊕ τ))

open scoped Classical in
/-- The exponent survives setting the variables in `s` to zero, and loses the coordinates in
`s`. -/
def killHom : AddMonoidAlgebra k ((σ →₀ ℕ) × (τ →₀ ℤ)) →ₐ[k]
    AddMonoidAlgebra k ((σ →₀ ℕ) × (τ →₀ ℤ)) :=
  AddMonoidAlgebra.lift k (AddMonoidAlgebra k ((σ →₀ ℕ) × (τ →₀ ℤ))) ((σ →₀ ℕ) × (τ →₀ ℤ))
    { toFun := fun m => if ∀ r, Sum.inl r ∈ s → m.toAdd.1 r = 0 then
        AddMonoidAlgebra.single (m.toAdd.1, m.toAdd.2.filter fun t => Sum.inr t ∉ s) 1 else 0
      map_one' := by
          simp only [toAdd_one, Prod.fst_zero, Prod.snd_zero, Finsupp.zero_apply, implies_true,
              if_true,
            AddMonoidAlgebra.one_def]
          congr 1
          exact Prod.ext rfl (Finsupp.ext fun t => by by_cases h : Sum.inr t ∈ s <;> simp [h])
      map_mul' := fun m n => by
        by_cases hm : ∀ r, Sum.inl r ∈ s → m.toAdd.1 r = 0
        · by_cases hn : ∀ r, Sum.inl r ∈ s → n.toAdd.1 r = 0
          · rw [if_pos hm, if_pos hn, if_pos (fun r hr => by simp [hm r hr, hn r hr]),
              AddMonoidAlgebra.single_mul_single, mul_one]
            congr 1
            simp [Finsupp.filter_add]
          · rw [if_neg hn, mul_zero, if_neg]
            exact fun h => hn fun r hr => by have := h r hr; simp at this; omega
        · rw [if_neg hm, zero_mul, if_neg]
          exact fun h => hm fun r hr => by have := h r hr; simp at this; omega }

open scoped Classical in
/-- The homomorphism on a monomial. -/
theorem killHom_single (m : (σ →₀ ℕ) × (τ →₀ ℤ)) :
    killHom (k := k) s (AddMonoidAlgebra.single m 1) =
      if ∀ r, Sum.inl r ∈ s → m.1 r = 0 then
        AddMonoidAlgebra.single (m.1, m.2.filter fun t => Sum.inr t ∉ s) 1 else 0 := by
  rw [killHom, AddMonoidAlgebra.lift_single, one_smul]
  rfl

/-- The torus elements congruent to one modulo the family. -/
def torusStab : AddSubgroup (τ →₀ ℤ) where
  carrier := {μ | AddMonoidAlgebra.single ((0 : σ →₀ ℕ), μ) (1 : k) - 1 ∈
    Ideal.span (regularElem (k := k) '' s)}
  zero_mem' := by simp [AddMonoidAlgebra.one_def, ← Prod.mk_zero_zero]
  add_mem' {μ ν} hμ hν := by
    have e : AddMonoidAlgebra.single ((0 : σ →₀ ℕ), μ + ν) (1 : k) - 1 =
        AddMonoidAlgebra.single ((0 : σ →₀ ℕ), μ) 1 *
          (AddMonoidAlgebra.single ((0 : σ →₀ ℕ), ν) 1 - 1) +
          (AddMonoidAlgebra.single ((0 : σ →₀ ℕ), μ) 1 - 1) := by
      rw [mul_sub, AddMonoidAlgebra.single_mul_single, mul_one, mul_one, Prod.mk_add_mk, zero_add]
      abel
    show _ ∈ Ideal.span _
    rw [e]
    exact add_mem (Ideal.mul_mem_left _ _ hν) hμ
  neg_mem' {μ} hμ := by
    have e : AddMonoidAlgebra.single ((0 : σ →₀ ℕ), -μ) (1 : k) - 1 =
        -AddMonoidAlgebra.single ((0 : σ →₀ ℕ), -μ) 1 *
          (AddMonoidAlgebra.single ((0 : σ →₀ ℕ), μ) 1 - 1) := by
      rw [mul_sub, neg_mul, AddMonoidAlgebra.single_mul_single, mul_one, mul_one, Prod.mk_add_mk,
        zero_add, neg_add_cancel, AddMonoidAlgebra.one_def, ← Prod.mk_zero_zero]
      abel
    show _ ∈ Ideal.span _
    rw [e]
    exact Ideal.mul_mem_left _ _ hμ

/-- An element differs from its image by an element of the ideal. -/
theorem sub_killHom_mem (x : AddMonoidAlgebra k ((σ →₀ ℕ) × (τ →₀ ℤ))) :
    x - killHom s x ∈ Ideal.span (regularElem (k := k) '' s) := by
  classical
  induction x using AddMonoidAlgebra.induction_on with
  | of m =>
    show AddMonoidAlgebra.single m 1 - killHom s (AddMonoidAlgebra.single m 1) ∈ _
    rw [killHom_single]
    by_cases hm : ∀ r, Sum.inl r ∈ s → m.1 r = 0
    · rw [if_pos hm]
      set p := m.2.filter fun t => Sum.inr t ∈ s
      set q := m.2.filter fun t => Sum.inr t ∉ s
      have hp : p ∈ torusStab (k := k) s := by
        rw [← Finsupp.sum_single p]
        refine sum_mem fun t ht => ?_
        have hts : Sum.inr t ∈ s := by
          rw [Finsupp.support_filter, Finset.mem_filter] at ht
          exact ht.2
        rw [← mul_one (p t), ← smul_eq_mul, ← Finsupp.smul_single]
        exact zsmul_mem (show Finsupp.single t (1 : ℤ) ∈ torusStab (k := k) s from
          Ideal.subset_span ⟨Sum.inr t, hts, rfl⟩) _
      have e : AddMonoidAlgebra.single m (1 : k) - AddMonoidAlgebra.single (m.1, q) 1 =
          AddMonoidAlgebra.single (m.1, q) 1 *
            (AddMonoidAlgebra.single ((0 : σ →₀ ℕ), p) 1 - 1) := by
        rw [mul_sub, AddMonoidAlgebra.single_mul_single, mul_one, mul_one, Prod.mk_add_mk,
          add_zero, add_comm q, Finsupp.filter_add_filter_not]
      rw [e]
      exact Ideal.mul_mem_left _ _ hp
    · rw [if_neg hm, sub_zero]
      push Not at hm
      obtain ⟨r, hr, hne⟩ := hm
      have e : AddMonoidAlgebra.single m (1 : k) =
          AddMonoidAlgebra.single (m.1 - Finsupp.single r 1, m.2) 1 *
            regularElem (Sum.inl r) := by
        rw [regularElem, Sum.elim_inl, AddMonoidAlgebra.single_mul_single, mul_one,
          Prod.mk_add_mk, add_zero, tsub_add_cancel_of_le]
        exact Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hne)
      rw [e]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, hr, rfl⟩)
  | add x y hx hy =>
    rw [map_add, add_sub_add_comm]
    exact add_mem hx hy
  | smul c x hx =>
    rw [map_smul, ← smul_sub, Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ hx

/-- The homomorphism kills the family. -/
theorem killHom_eq_zero {x : AddMonoidAlgebra k ((σ →₀ ℕ) × (τ →₀ ℤ))}
    (hx : x ∈ Ideal.span (regularElem (k := k) '' s)) : killHom s x = 0 := by
  classical
  refine (Ideal.span_le (I := RingHom.ker (killHom (k := k) s))).2 ?_ hx
  rintro _ ⟨i | t, hi, rfl⟩
  · show killHom s _ = 0
    rw [regularElem, Sum.elim_inl, killHom_single, if_neg]
    exact fun h => by simpa using h i hi
  · show killHom s _ = 0
    rw [regularElem, Sum.elim_inr, map_sub, map_one, killHom_single, if_pos (fun r _ => by simp)]
    rw [Finsupp.filter_single_of_neg (fun t => Sum.inr t ∉ s) (by simpa using hi),
      AddMonoidAlgebra.one_def, Prod.mk_zero_zero, sub_self]

/-- **The family is regular in any order.** -/
theorem mul_mem_span_imp {i : σ ⊕ τ} (hi : i ∉ s)
    {a : AddMonoidAlgebra k ((σ →₀ ℕ) × (τ →₀ ℤ))}
    (ha : regularElem i * a ∈ Ideal.span (regularElem (k := k) '' s)) :
    a ∈ Ideal.span (regularElem (k := k) '' s) := by
  classical
  have h := killHom_eq_zero s ha
  rw [map_mul] at h
  have hne : killHom (k := k) s (regularElem i) ≠ 0 := by
    rcases i with r | t
    · rw [regularElem, Sum.elim_inl, killHom_single, if_pos]
      · exact AddMonoidAlgebra.single_ne_zero.2 one_ne_zero
      · intro r' hr'
        rw [Finsupp.single_eq_of_ne]
        rintro rfl
        exact hi hr'
    · rw [regularElem, Sum.elim_inr, map_sub, map_one, killHom_single, if_pos (fun r _ => by simp),
        sub_ne_zero]
      intro h1
      rw [Finsupp.filter_single_of_pos (fun t => Sum.inr t ∉ s) hi, AddMonoidAlgebra.one_def] at h1
      have := congrArg (·.2) ((AddMonoidAlgebra.single_left_inj one_ne_zero).1 h1)
      simp at this
  have := (mul_eq_zero.1 h).resolve_left hne
  have hs := sub_killHom_mem (k := k) s a
  rwa [this, sub_zero] at hs

/-- Modulo the whole family the monoid algebra is the scalars. -/
theorem exists_sub_algebraMap_mem [Fintype σ] [Fintype τ]
    (x : AddMonoidAlgebra k ((σ →₀ ℕ) × (τ →₀ ℤ))) :
    ∃ c : k, x - algebraMap k _ c ∈
      Ideal.span (regularElem (k := k) '' ↑(Finset.univ : Finset (σ ⊕ τ))) := by
  classical
  have e : ∀ y : AddMonoidAlgebra k ((σ →₀ ℕ) × (τ →₀ ℤ)), ∃ c : k,
      killHom Finset.univ y = algebraMap k _ c := by
    intro y
    induction y using AddMonoidAlgebra.induction_on with
    | of m =>
      show ∃ c : k, killHom Finset.univ (AddMonoidAlgebra.single m 1) = _
      rw [killHom_single]
      by_cases h : ∀ r, Sum.inl r ∈ (Finset.univ : Finset (σ ⊕ τ)) → m.1 r = 0
      · refine ⟨1, ?_⟩
        rw [if_pos h, map_one, AddMonoidAlgebra.one_def]
        congr 1
        exact Prod.ext (Finsupp.ext fun r => h r (Finset.mem_univ _))
          (Finsupp.ext fun t => by simp)
      · exact ⟨0, by rw [if_neg h, map_zero]⟩
    | add a b ha hb =>
      obtain ⟨c, hc⟩ := ha
      obtain ⟨d, hd⟩ := hb
      exact ⟨c + d, by rw [map_add, map_add, hc, hd]⟩
    | smul r a ha =>
      obtain ⟨c, hc⟩ := ha
      exact ⟨r * c, by rw [map_smul, hc, Algebra.smul_def, map_mul]⟩
  obtain ⟨c, hc⟩ := e x
  exact ⟨c, hc ▸ sub_killHom_mem Finset.univ x⟩

end MonoidAlgebraRegular

end
