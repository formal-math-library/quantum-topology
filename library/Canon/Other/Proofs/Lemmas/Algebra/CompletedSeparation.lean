import Canon.Other.Proofs.Lemmas.Algebra.CompletedExtend
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Data.Matrix.Basic
import Mathlib.RingTheory.TwoSidedIdeal.Kernel

/-!
# Separation by representations in completed tensor powers

A topologically presented algebra is a quotient of `A[[ℏ]]` by the closed span of relators `S`.
Suppose that elements `b σ` of `A` span modulo the constant terms of the relators, and that maps
killing `S` are linearly independent on them in degree zero. Then these maps detect membership in
the closed span: an element killed by all of them vanishes in the quotient. The same holds in
tensor powers, for maps built from one map on each leg.

## Main results

* `Canon.HAdic.mem_closedSpan_of_constantTerms`: lifting of membership from degree zero.
* `Canon.HAdic.mem_closedSpan_of_separates`, `mem_closedSpan_legs_of_separates`: separation in an
  algebra and in its completed tensor powers.
* `Canon.HAdic.mem_closedSpan_of_kronecker`: separation by Kronecker products of matrix
  representations.
-/

open scoped TensorProduct

noncomputable section

/-- The pairwise products of two linearly independent families of functions are linearly
independent. -/
private theorem LinearIndependent.mul_eval {k : Type*} [CommRing k] {σ σ' Ω Ω' : Type*}
    {f : σ → Ω → k} (hf : LinearIndependent k f) {g : σ' → Ω' → k} (hg : LinearIndependent k g) :
    LinearIndependent k fun (s : σ × σ') (ω : Ω × Ω') ↦ f s.1 ω.1 * g s.2 ω.2 := by
  classical
  refine linearIndependent_iff'.2 fun t c h ⟨x, y⟩ hxy ↦ ?_
  have key : ∀ b, ∑ s' ∈ t.image Prod.snd, (if (x, s') ∈ t then c (x, s') else 0) * g s' b = 0 :=
    fun b ↦ by
    refine linearIndependent_iff'.1 hf (t.image Prod.fst)
      (fun s ↦ ∑ s' ∈ t.image Prod.snd, (if (s, s') ∈ t then c (s, s') else 0) * g s' b) ?_ x
      (Finset.mem_image_of_mem _ hxy)
    funext a
    have ha := congrFun h (a, b)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ha ⊢
    simp only [Finset.sum_mul]
    rw [← Finset.sum_product']
    refine Eq.trans ((Finset.sum_subset (fun s hs ↦ Finset.mem_product.2
      ⟨Finset.mem_image_of_mem _ hs, Finset.mem_image_of_mem _ hs⟩) fun s _ hs ↦ ?_).symm.trans
      (Finset.sum_congr rfl fun s hs ↦ ?_)) ha
    · rw [if_neg hs, zero_mul, zero_mul]
    · rw [if_pos hs]
      ring
  have := linearIndependent_iff'.1 hg (t.image Prod.snd)
    (fun s' ↦ if (x, s') ∈ t then c (x, s') else 0)
    (funext fun b ↦ by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      exact key b) y (Finset.mem_image_of_mem _ hxy)
  simpa [hxy] using this

/-- Products, over finitely many points, of the members of a linearly independent family of
functions are linearly independent. -/
theorem LinearIndependent.prod_eval {k : Type*} [CommRing k] {σ Ω : Type*} {f : σ → Ω → k}
    (hf : LinearIndependent k f) (n : ℕ) :
    LinearIndependent k fun (τ : Fin n → σ) (ω : Fin n → Ω) ↦ ∏ i, f (τ i) (ω i) := by
  induction n with
  | zero =>
    refine linearIndependent_iff'.2 fun t c h τ hτ ↦ ?_
    have := congrFun h Fin.elim0
    simpa [Finset.sum_eq_single_of_mem τ hτ fun u _ hu ↦ (hu (Subsingleton.elim u τ)).elim] using
      this
  | succ n ih =>
    let e : (Fin (n + 1) → Ω) ≃ Ω × (Fin n → Ω) := (Fin.consEquiv fun _ ↦ Ω).symm
    let L : (Ω × (Fin n → Ω) → k) →ₗ[k] ((Fin (n + 1) → Ω) → k) := LinearMap.funLeft k k e
    have hL : Function.Injective L := LinearMap.funLeft_injective_of_surjective k k e e.surjective
    have h := ((hf.mul_eval ih).map' L (LinearMap.ker_eq_bot.2 hL)).comp
      (Fin.consEquiv fun _ ↦ σ).symm (Equiv.injective _)
    have he : (fun (τ : Fin (n + 1) → σ) (ω : Fin (n + 1) → Ω) ↦ ∏ i, f (τ i) (ω i)) =
        (L ∘ fun (s : σ × (Fin n → σ)) ω ↦ f s.1 ω.1 * ∏ i, f (s.2 i) (ω.2 i)) ∘
          (Fin.consEquiv fun _ ↦ σ).symm := by
      funext τ ω
      simp only [Function.comp_apply, L, e, LinearMap.funLeft_apply, Fin.prod_univ_succ]
      rfl
    exact he ▸ h


namespace Canon

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k A] {n : ℕ}

namespace HAdic

open PowerSeries

/-- The continuous extension of a map fixes the parameter. -/
private theorem extend_parameter {B : Type*} [Ring B] [Algebra k B] (φ : A →ₐ[k] PowerSeries B) :
    extend φ (X : PowerSeries A) = X := by
  refine PowerSeries.ext fun N ↦ ?_
  rw [coeff_extend]
  rcases N with - | N
  · simp [coeff_X]
  rw [Finset.sum_eq_single (1, N)]
  · simp [coeff_X, coeff_one]
  · intro p hp hne
    have : p.1 ≠ 1 := fun e ↦ hne (Prod.ext e (by
      have := Finset.mem_antidiagonal.1 hp
      omega))
    simp [coeff_X, this]
  · intro h
    exact absurd (Finset.mem_antidiagonal.2 (by omega)) h

/-- The constant term of a continuous extension only depends on the constant term. -/
theorem coeff_zero_extend {B : Type*} [Ring B] [Algebra k B] (φ : A →ₐ[k] PowerSeries B)
    (u : PowerSeries A) : coeff 0 (extend φ u) = coeff 0 (φ (coeff 0 u)) := by
  simp [coeff_extend]

/-- An element of the ideal generated by the constant terms of `S` is the constant term of an
element of the ideal generated by `S`. -/
theorem exists_mem_span_coeff_zero {S : Set (PowerSeries A)} {a : A}
    (ha : a ∈ TwoSidedIdeal.span (coeff 0 '' S)) :
    ∃ y ∈ TwoSidedIdeal.span S, coeff 0 y = a := by
  let J : TwoSidedIdeal A := .mk' {a | ∃ y ∈ TwoSidedIdeal.span S, coeff 0 y = a}
    ⟨0, zero_mem _, map_zero _⟩
    (fun ⟨y, hy, e⟩ ⟨z, hz, e'⟩ ↦ ⟨y + z, add_mem hy hz, by rw [map_add, e, e']⟩)
    (fun ⟨y, hy, e⟩ ↦ ⟨-y, neg_mem hy, by rw [map_neg, e]⟩)
    (fun {c z} ⟨y, hy, e⟩ ↦ ⟨C c * y, TwoSidedIdeal.mul_mem_left _ _ _ hy, by simp [← e]⟩)
    (fun {z c} ⟨y, hy, e⟩ ↦ ⟨y * C c, TwoSidedIdeal.mul_mem_right _ _ _ hy, by simp [← e]⟩)
  have : TwoSidedIdeal.span (coeff 0 '' S) ≤ J := by
    refine TwoSidedIdeal.span_le.2 ?_
    rintro _ ⟨r, hr, rfl⟩
    rw [SetLike.mem_coe, TwoSidedIdeal.mem_mk']
    exact ⟨r, TwoSidedIdeal.subset_span hr, rfl⟩
  simpa [J, TwoSidedIdeal.mem_mk'] using this ha

/-- A property of series, stable under subtracting the ideal of `S` and under division by `ℏ`,
which forces the constant term into the ideal of the constant terms of `S`, forces membership in
the closed span of `S`. -/
theorem mem_closedSpan_of_constantTerms {S : Set (PowerSeries A)} {P : PowerSeries A → Prop}
    (h₀ : ∀ x, P x → coeff 0 x ∈ TwoSidedIdeal.span (coeff 0 '' S))
    (hsub : ∀ x y, P x → y ∈ TwoSidedIdeal.span S → P (x - y))
    (hX : ∀ x, P (X * x) → P x) {x : PowerSeries A} (hx : P x) : x ∈ closedSpan S := by
  refine (TwoSidedIdeal.mem_iInf _).2 fun N ↦ ?_
  induction N generalizing x with
  | zero =>
    rw [← mul_one x]
    exact TwoSidedIdeal.mul_mem_left _ _ _ (TwoSidedIdeal.subset_span (Or.inr (by simp)))
  | succ N ih =>
    obtain ⟨y, hy, e⟩ := exists_mem_span_coeff_zero (h₀ x hx)
    set z : PowerSeries A := PowerSeries.mk fun p ↦ coeff (p + 1) (x - y)
    have hz : x - y = X * z := by
      conv_lhs => rw [eq_X_mul_shift_add_const (x - y)]
      rw [← coeff_zero_eq_constantCoeff_apply, map_sub, e, sub_self, map_zero, add_zero]
    let I := TwoSidedIdeal.span (S ∪ {(X : PowerSeries A) ^ (N + 1)})
    let J : TwoSidedIdeal (PowerSeries A) :=
      .mk' {w | X * w ∈ I}
        (show X * (0 : PowerSeries A) ∈ I by rw [mul_zero]; exact zero_mem _)
        (fun {a b} (ha : X * a ∈ I) (hb : X * b ∈ I) ↦
          show X * (a + b) ∈ I by rw [mul_add]; exact add_mem ha hb)
        (fun {a} (ha : X * a ∈ I) ↦ show X * -a ∈ I by rw [mul_neg]; exact neg_mem ha)
        (fun {c w} hw ↦ by
          simp only [Set.mem_ofPred_eq] at hw ⊢
          rw [← mul_assoc, X_mul, mul_assoc]
          exact TwoSidedIdeal.mul_mem_left _ _ _ hw)
        (fun {w c} hw ↦ by
          simp only [Set.mem_ofPred_eq] at hw ⊢
          rw [← mul_assoc]
          exact TwoSidedIdeal.mul_mem_right _ _ _ hw)
    have hJ : TwoSidedIdeal.span (S ∪ {X ^ N}) ≤ J := by
      refine TwoSidedIdeal.span_le.2 ?_
      rintro w (hw | rfl) <;> rw [SetLike.mem_coe, TwoSidedIdeal.mem_mk'] <;>
        simp only [Set.mem_ofPred_eq]
      · exact TwoSidedIdeal.mul_mem_left _ _ _ (TwoSidedIdeal.subset_span (Or.inl hw))
      · exact TwoSidedIdeal.subset_span (Or.inr (by simp [pow_succ']))
    have hXz : X * z ∈ TwoSidedIdeal.span (S ∪ {X ^ (N + 1)}) := by
      simpa [J, I, TwoSidedIdeal.mem_mk'] using hJ (ih (hX z (hz ▸ hsub x y hx hy)))
    rw [← sub_add_cancel x y, hz]
    exact add_mem hXz (TwoSidedIdeal.span_mono Set.subset_union_left hy)

end HAdic

/-- If every element of `A` is, modulo an ideal `I`, a combination of the `b s`, then every
element of `A^{⊗n}` is a combination of pure tensors of the `b s` modulo the ideal generated by
`I` in each leg. -/
theorem sup_span_tprod_eq_top {σ : Type*} {b : σ → A} {I : TwoSidedIdeal A}
    (hb : Submodule.span k (Set.range b) ⊔ I.asIdeal.restrictScalars k = ⊤)
    {J : TwoSidedIdeal (⨂[k] _ : Fin n, A)}
    (hJ : ∀ i, ∀ a ∈ I,
      PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin n ↦ A) i a ∈ J) :
    Submodule.span k (Set.range fun τ : Fin n → σ ↦ PiTensorProduct.tprod k fun i ↦ b (τ i)) ⊔
      J.asIdeal.restrictScalars k = ⊤ := by
  classical
  refine eq_top_iff.2 fun u _ ↦ ?_
  set W := Submodule.span k (Set.range fun τ : Fin n → σ ↦
    PiTensorProduct.tprod k fun i ↦ b (τ i)) ⊔ J.asIdeal.restrictScalars k
  suffices ∀ (s : Finset (Fin n)) (f : Fin n → A), (∀ i ∉ s, f i ∈ Set.range b) →
      PiTensorProduct.tprod k f ∈ W by
    induction u using PiTensorProduct.induction_on with
    | smul_tprod r f => exact W.smul_mem r (this Finset.univ f (by simp))
    | add x y hx hy => exact W.add_mem (hx trivial) (hy trivial)
  intro s
  induction s using Finset.induction with
  | empty =>
    intro f hf
    choose τ hτ using fun i ↦ hf i (by simp)
    exact Submodule.mem_sup_left (Submodule.subset_span ⟨τ, by simp only [hτ]⟩)
  | @insert i s hi ih =>
    intro f hf
    let L := (PiTensorProduct.tprod k (s := fun _ : Fin n ↦ A)).toLinearMap f i
    have : ⊤ ≤ W.comap L := by
      rw [← hb]
      refine sup_le (Submodule.span_le.2 ?_) fun a ha ↦ ?_
      · rintro _ ⟨t, rfl⟩
        refine ih _ fun j hj ↦ ?_
        rcases eq_or_ne j i with rfl | h
        · simp
        · rw [Function.update_of_ne h]
          exact hf j (by simp [h, hj])
      · refine Submodule.mem_sup_right ?_
        show PiTensorProduct.tprod k (Function.update f i a) ∈ J
        have e : Function.update f i a =
            Function.update f i 1 * (Pi.mulSingle i a : Fin n → A) := by
          funext j
          rcases eq_or_ne j i with rfl | h <;> simp [*]
        rw [e, ← PiTensorProduct.tprod_mul_tprod]
        exact J.mul_mem_left _ _ (by
          simpa [PiTensorProduct.singleAlgHom_apply] using hJ i a ha)
    simpa [L] using this (show f i ∈ ⊤ from trivial)

namespace HAdic

open PowerSeries

variable {Λ : Type*} {C : Λ → Type*} [∀ l, Ring (C l)] [∀ l, Algebra k (C l)]

/-- Separation: if the `b s` span `A` modulo the constant terms of the relators `S`, and maps
`Φ l` which kill `S` are, in degree zero, linearly independent on the `b s`, then what all `Φ l`
kill lies in the closed span of `S`. -/
theorem mem_closedSpan_of_separates {S : Set (PowerSeries A)} {σ : Type*} {b : σ → A}
    (hb : Submodule.span k (Set.range b) ⊔
      (TwoSidedIdeal.span (coeff 0 '' S)).asIdeal.restrictScalars k = ⊤)
    (Φ : ∀ l, A →ₐ[k] PowerSeries (C l)) (hΦ : ∀ l, ∀ r ∈ S, extend (Φ l) r = 0)
    (hind : LinearIndependent k fun s l ↦ coeff 0 (Φ l (b s)))
    {x : PowerSeries A} (hx : ∀ l, extend (Φ l) x = 0) : x ∈ closedSpan S := by
  refine mem_closedSpan_of_constantTerms (P := fun x ↦ ∀ l, extend (Φ l) x = 0) ?_ ?_ ?_ hx
  · intro x hx
    obtain ⟨w, hw, e, he, hwe⟩ := Submodule.mem_sup.1
      (hb.ge (show coeff 0 x ∈ ⊤ from trivial))
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hw
    have hker : ∀ l, coeff 0 (Φ l e) = 0 := fun l ↦ by
      let f : A →+* C l := constantCoeff.comp (Φ l).toRingHom
      have : TwoSidedIdeal.span (coeff 0 '' S) ≤ TwoSidedIdeal.ker f := by
        refine TwoSidedIdeal.span_le.2 ?_
        rintro _ ⟨r, hr, rfl⟩
        rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker]
        show constantCoeff (Φ l (coeff 0 r)) = 0
        rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_extend, hΦ l r hr, map_zero]
      simpa [f, TwoSidedIdeal.mem_ker] using this he
    have hc : c = 0 := by
      refine linearIndependent_iff.1 hind c (funext fun l ↦ ?_)
      have := coeff_zero_extend (Φ l) x
      rw [hx l, ← hwe, map_add, map_add, hker l, add_zero, map_zero] at this
      simpa [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, Finset.sum_apply]
        using this.symm
    rw [← hwe, hc, Finsupp.sum_zero_index, zero_add]
    exact he
  · intro x y hxy hy l
    have : TwoSidedIdeal.span S ≤ TwoSidedIdeal.ker (extend (Φ l)).toRingHom := by
      refine TwoSidedIdeal.span_le.2 fun r hr ↦ ?_
      simpa [TwoSidedIdeal.mem_ker] using hΦ l r hr
    rw [map_sub, hxy l, zero_sub, neg_eq_zero]
    simpa [TwoSidedIdeal.mem_ker] using this hy
  · intro x hxX l
    refine PowerSeries.ext fun N ↦ ?_
    rw [map_zero, ← coeff_succ_X_mul N (extend (Φ l) x)]
    have := hxX l
    rw [map_mul, extend_parameter] at this
    rw [this, map_zero]

/-- Separation in a completed tensor power: if the `b s` span `A` modulo the constant terms of the
relators `S`, and maps `Φ l` which kill the relators in every leg are, in degree zero, linearly
independent on the pure tensors of the `b s`, then what all `Φ l` kill lies in the closed span of
the relators placed in the legs. -/
theorem mem_closedSpan_legs_of_separates {S : Set (PowerSeries A)} {σ : Type*} {b : σ → A}
    (hb : Submodule.span k (Set.range b) ⊔
      (TwoSidedIdeal.span (coeff 0 '' S)).asIdeal.restrictScalars k = ⊤)
    (Φ : ∀ l, (⨂[k] _ : Fin n, A) →ₐ[k] PowerSeries (C l))
    (hΦ : ∀ l (i : Fin n), ∀ r ∈ S, extend (Φ l) (legSeries i r) = 0)
    (hind : LinearIndependent k fun (τ : Fin n → σ) l ↦
      coeff 0 (Φ l (PiTensorProduct.tprod k fun i ↦ b (τ i))))
    {x : PowerSeries (⨂[k] _ : Fin n, A)} (hx : ∀ l, extend (Φ l) x = 0) :
    x ∈ closedSpan {y | ∃ (i : Fin n) (r : _), r ∈ S ∧ legSeries i r = y} := by
  refine mem_closedSpan_of_separates (sup_span_tprod_eq_top hb fun i a ha ↦ ?_) Φ
    (by rintro l _ ⟨i, r, hr, rfl⟩; exact hΦ l i r hr) hind hx
  refine (TwoSidedIdeal.mem_comap _).1 ((?_ : TwoSidedIdeal.span (coeff 0 '' S) ≤
    TwoSidedIdeal.comap (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin n ↦ A) i) _) ha)
  refine TwoSidedIdeal.span_le.2 ?_
  rintro _ ⟨r, hr, rfl⟩
  refine (TwoSidedIdeal.mem_comap _).2 (TwoSidedIdeal.subset_span ⟨_, ⟨i, r, hr, rfl⟩, ?_⟩)
  simp [legSeries, mapAlgHom_apply, -PiTensorProduct.singleAlgHom_apply]

end HAdic

section Kronecker

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → Type*} [∀ i, Fintype (m i)]
  [∀ i, DecidableEq (m i)]

variable (k m) in
/-- The Kronecker product of finitely many square matrices, on their tensor product. -/
def piKronecker : (⨂[k] i, Matrix (m i) (m i) k) →ₐ[k] Matrix (∀ i, m i) (∀ i, m i) k :=
  PiTensorProduct.liftAlgHom
    ((Matrix.ofLinearEquiv k).toLinearMap.compMultilinearMap <| MultilinearMap.pi fun x ↦
      MultilinearMap.pi fun y ↦ (MultilinearMap.mkPiAlgebra k ι k).compLinearMap fun i ↦
        Matrix.entryLinearMap k k (x i) (y i))
    (by
      ext x y
      show ∏ i, (1 : Matrix (m i) (m i) k) (x i) (y i) =
        (1 : Matrix (∀ i, m i) (∀ i, m i) k) x y
      rcases eq_or_ne x y with rfl | h
      · simp
      · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
        rw [Matrix.one_apply_ne h]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi))
    (fun a b ↦ by
      ext x y
      simp [Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib])

/-- An entry of a Kronecker product is the product of the entries. -/
@[simp]
theorem piKronecker_tprod (M : ∀ i, Matrix (m i) (m i) k) (x y : ∀ i, m i) :
    piKronecker k m (PiTensorProduct.tprod k M) x y = ∏ i, M i (x i) (y i) := by
  simp [piKronecker]

end Kronecker

variable {Λ : Type*} {m : Λ → Type*} [∀ l, Fintype (m l)] [∀ l, DecidableEq (m l)]

/-- For one matrix representation on each leg, the representation of the tensor power on the
Kronecker product. -/
def kroneckerRep (φ : ∀ l, A →ₐ[k] PowerSeries (Matrix (m l) (m l) k)) (l : Fin n → Λ) :
    (⨂[k] _ : Fin n, A) →ₐ[k] PowerSeries (Matrix (∀ i, m (l i)) (∀ i, m (l i)) k) :=
  tensorPowerLift
    (fun i ↦ (PowerSeries.mapAlgHom ((piKronecker k fun j ↦ m (l j)).comp
      (PiTensorProduct.singleAlgHom (R := k) (A := fun j ↦ Matrix (m (l j)) (m (l j)) k) i))).comp
        (φ (l i)))
    fun i j hij x y ↦ HAdic.commute_of_coeff fun a b ↦ by
      simp only [AlgHom.comp_apply, PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map,
        RingHom.coe_coe, PiTensorProduct.singleAlgHom_apply]
      exact (Commute.tprod (Pi.mulSingle_commute hij _ _)).map _

namespace HAdic

open PowerSeries

omit [∀ l, Fintype (m l)] in
private theorem coeff_zero_mapAlgHom {B D : Type*} [Ring B] [Algebra k B] [Ring D] [Algebra k D]
    (g : B →ₐ[k] D) (u : PowerSeries B) : coeff 0 (mapAlgHom g u) = g (coeff 0 u) := by
  rw [mapAlgHom_apply, coeff_map]
  rfl

/-- The constant term of `kroneckerRep` on a pure tensor is the Kronecker product of the constant
terms. -/
theorem coeff_zero_kroneckerRep_tprod (φ : ∀ l, A →ₐ[k] PowerSeries (Matrix (m l) (m l) k))
    (l : Fin n → Λ) (a : Fin n → A) :
    coeff 0 (kroneckerRep φ l (PiTensorProduct.tprod k a)) =
      piKronecker k (fun i ↦ m (l i))
        (PiTensorProduct.tprod k fun i ↦ coeff 0 (φ (l i) (a i))) := by
  let g := piKronecker k fun i ↦ m (l i)
  have h1 : kroneckerRep φ l (PiTensorProduct.tprod k a) = (List.ofFn fun i ↦ mapAlgHom (g.comp
      (PiTensorProduct.singleAlgHom (R := k) (A := fun j ↦ Matrix (m (l j)) (m (l j)) k) i))
        (φ (l i) (a i))).prod := by
    simp [kroneckerRep, tensorPowerLift, g]
  rw [h1, coeff_zero_eq_constantCoeff_apply, map_list_prod, List.map_ofFn]
  have h2 : PiTensorProduct.tprod k (fun i ↦ coeff 0 (φ (l i) (a i))) = (List.ofFn fun i ↦
      PiTensorProduct.singleAlgHom (R := k) (A := fun j ↦ Matrix (m (l j)) (m (l j)) k) i
        (coeff 0 (φ (l i) (a i)))).prod := by
    have e : ∀ f : ∀ j, Matrix (m (l j)) (m (l j)) k,
        (List.ofFn fun i ↦ Pi.mulSingle i (f i)).prod = f := fun f ↦ funext fun j ↦ by
      rw [Pi.list_prod_apply, List.map_ofFn]
      convert FiniteType.EnvelopingPower.prod_ofFn_mulSingle j (f j) using 3
      funext i
      rcases eq_or_ne i j with rfl | h <;> simp [*, Ne.symm]
    simp only [PiTensorProduct.singleAlgHom_apply, MonoidHom.mulSingle_apply]
    change PiTensorProduct.tprodMonoidHom k _ = _
    conv_lhs => rw [← e fun i ↦ coeff 0 (φ (l i) (a i))]
    rw [map_list_prod, List.map_ofFn]
    rfl
  rw [h2, map_list_prod, List.map_ofFn]
  congr 2
  funext i
  simp only [Function.comp_apply, ← coeff_zero_eq_constantCoeff_apply]
  rw [coeff_zero_mapAlgHom]
  rfl

/-- A Kronecker product of representations is the representation of one factor on each leg. -/
theorem extend_kroneckerRep_legSeries (φ : ∀ l, A →ₐ[k] PowerSeries (Matrix (m l) (m l) k))
    (l : Fin n → Λ) (i : Fin n) (r : PowerSeries A) :
    extend (kroneckerRep φ l) (legSeries i r) =
      mapAlgHom ((piKronecker k fun j ↦ m (l j)).comp
        (PiTensorProduct.singleAlgHom (R := k) (A := fun j ↦ Matrix (m (l j)) (m (l j)) k) i))
        (extend (φ (l i)) r) := by
  rw [legSeries, extend_map_right, ← extend_map_left]
  congr 2
  exact AlgHom.ext fun x ↦ by
    simp only [AlgHom.comp_apply, kroneckerRep, tensorPowerLift_single]

/-- If the `b s` span `A` modulo the constant terms of the relators `S`, and matrix
representations `φ l` which kill `S` are, in degree zero, linearly independent on the `b s`, then
an element of the `n`-th completed tensor power killed by every Kronecker product of `n` of them
lies in the closed span of the relators placed in the legs. -/
theorem mem_closedSpan_of_kronecker {S : Set (PowerSeries A)} {σ : Type*} {b : σ → A}
    (hb : Submodule.span k (Set.range b) ⊔
      (TwoSidedIdeal.span (coeff 0 '' S)).asIdeal.restrictScalars k = ⊤)
    (φ : ∀ l, A →ₐ[k] PowerSeries (Matrix (m l) (m l) k)) (hφ : ∀ l, ∀ r ∈ S, extend (φ l) r = 0)
    (hind : LinearIndependent k fun s (e : Σ l, m l × m l) ↦ coeff 0 (φ e.1 (b s)) e.2.1 e.2.2)
    {x : PowerSeries (⨂[k] _ : Fin n, A)}
    (hx : ∀ l : Fin n → Λ, extend (kroneckerRep φ l) x = 0) :
    x ∈ closedSpan {y | ∃ (i : Fin n) (r : _), r ∈ S ∧ legSeries i r = y} := by
  refine mem_closedSpan_legs_of_separates hb (kroneckerRep φ)
    (fun l i r hr ↦ by rw [extend_kroneckerRep_legSeries, hφ _ r hr, map_zero]) ?_ hx
  let L : (∀ l : Fin n → Λ, Matrix (∀ i, m (l i)) (∀ i, m (l i)) k) →ₗ[k]
      ((Fin n → Σ l, m l × m l) → k) :=
    LinearMap.pi fun e ↦ (Matrix.entryLinearMap k k (fun i ↦ (e i).2.1) fun i ↦ (e i).2.2).comp
      (LinearMap.proj fun i ↦ (e i).1)
  refine LinearIndependent.of_comp L ?_
  have he : (L ∘ fun (τ : Fin n → σ) (l : Fin n → Λ) ↦
      coeff 0 (kroneckerRep φ l (PiTensorProduct.tprod k fun i ↦ b (τ i)))) =
      fun τ e ↦ ∏ i, coeff 0 (φ (e i).1 (b (τ i))) (e i).2.1 (e i).2.2 := by
    funext τ e
    simp [L, coeff_zero_kroneckerRep_tprod]
  exact he ▸ hind.prod_eval n

end HAdic

end Canon

end
