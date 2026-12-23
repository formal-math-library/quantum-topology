/-
Actions of a torus on an affine scheme, and finiteness of the invariant functions.
-/
import Canon.Lemmas.MainEquivalence.Separated.GradedArcs
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Actions of a torus on the points of an affine scheme

Let the torus with character group `Λ` act on the points of `Spec C`, naturally in the algebra of
their values.  Then `C` is graded by `Λ`, and the invariant functions are the part of degree zero.
They are finite over an algebra `B` of invariant functions as soon as every arc of `Spec C` over
`K⸨X⸩` that lies over an arc of `Spec B` over `K⟦X⟧` can be moved by the torus to an arc over
`K⟦X⟧`.

## Main definitions and results

* `MainEquivalence.TorusAction`: actions on points
* `MainEquivalence.TorusAction.invariants`: the invariant functions
* `MainEquivalence.TorusAction.finite_invariants_of_arcs`: the criterion
-/

noncomputable section

universe u

open AddMonoidAlgebra
open scoped PowerSeries LaurentSeries

namespace MainEquivalence

/-- An action of the torus with character group `Λ` on the points of `Spec C` with values in every
algebra. -/
structure TorusAction (k C Λ : Type u) [CommRing k] [CommRing C] [Algebra k C]
    [AddCommGroup Λ] where
  /-- The action of a point of the torus. -/
  act : ∀ {R : Type u} [CommRing R] [Algebra k R],
    (Multiplicative Λ →* R) → (C →ₐ[k] R) → (C →ₐ[k] R)
  comp_act : ∀ {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (φ : R →ₐ[k] S)
    (t : Multiplicative Λ →* R) (g : C →ₐ[k] R),
    φ.comp (act t g) = act ((φ : R →* S).comp t) (φ.comp g)
  one_act : ∀ {R : Type u} [CommRing R] [Algebra k R] (g : C →ₐ[k] R), act 1 g = g
  mul_act : ∀ {R : Type u} [CommRing R] [Algebra k R] (t t' : Multiplicative Λ →* R)
    (g : C →ₐ[k] R), act (t * t') g = act t (act t' g)

namespace TorusAction

variable {k B C Λ : Type u} [CommRing k] [CommRing B] [CommRing C] [Algebra k C] [Algebra B C]
  [AddCommGroup Λ] (T : TorusAction k C Λ)

/-- The coaction: the universal point moved by the universal character. -/
def coaction : C →ₐ[k] AddMonoidAlgebra C Λ :=
  T.act (of C Λ) singleZeroAlgHom

/-- The action in terms of the coaction. -/
theorem act_eq {R : Type u} [CommRing R] [Algebra k R] (t : Multiplicative Λ →* R)
    (g : C →ₐ[k] R) :
    T.act t g = (liftNCAlgHom g t fun _ _ => Commute.all _ _).comp T.coaction := by
  rw [coaction, T.comp_act]
  congr 1
  · ext x
    simp
  · ext c
    simp [ofAdd_zero]

/-- The action as a sum over the coefficients of the coaction. -/
theorem act_apply {R : Type u} [CommRing R] [Algebra k R] (t : Multiplicative Λ →* R)
    (g : C →ₐ[k] R) (c : C) :
    T.act t g c = (T.coaction c).coeff.sum fun l a => g a * t (Multiplicative.ofAdd l) := by
  rw [T.act_eq]
  rfl

/-- The coefficients of the coaction add up to the element. -/
theorem sum_coaction (c : C) : (T.coaction c).coeff.sum (fun _ a => a) = c := by
  have := T.act_apply 1 (AlgHom.id k C) c
  rw [T.one_act] at this
  simpa using this.symm

/-- The coefficients of the coaction are homogeneous. -/
theorem coaction_coeff (c : C) (l : Λ) :
    T.coaction ((T.coaction c).coeff l) = single l ((T.coaction c).coeff l) := by
  classical
  let i : AddMonoidAlgebra C Λ →ₐ[k] AddMonoidAlgebra (AddMonoidAlgebra C Λ) Λ := singleZeroAlgHom
  let t : Multiplicative Λ →* AddMonoidAlgebra (AddMonoidAlgebra C Λ) Λ :=
    (i : _ →* _).comp (of C Λ)
  let g : C →ₐ[k] AddMonoidAlgebra (AddMonoidAlgebra C Λ) Λ := i.comp singleZeroAlgHom
  have h₁ (a : C) : T.act t g a = single 0 (T.coaction a) := by
    rw [← T.comp_act]
    rfl
  have hl : T.act (of (AddMonoidAlgebra C Λ) Λ * t) g c =
      (T.coaction c).coeff.sum fun y b => single y (single y b) := by
    rw [T.act_apply]
    refine Finsupp.sum_congr fun y _ => ?_
    simp [g, i, t, single_mul_single]
  have hr : T.act (of (AddMonoidAlgebra C Λ) Λ) (T.act t g) c =
      (T.coaction c).coeff.sum fun y b => single y (T.coaction b) := by
    rw [T.act_apply]
    refine Finsupp.sum_congr fun y _ => ?_
    simp [h₁, single_mul_single]
  rw [T.mul_act] at hl
  have key := congr(coeff $(hl.symm.trans hr) l)
  simp only [Finsupp.sum, coeff_sum, Finsupp.finsetSum_apply, coeff_single, Finsupp.single_apply,
    Finset.sum_ite_eq', Finsupp.mem_support_iff] at key
  by_cases h0 : (T.coaction c).coeff l = 0
  · simp [h0]
  · simpa [h0] using key.symm

/-- The invariant functions. -/
def invariants : Subalgebra k C :=
  AlgHom.equalizer T.coaction singleZeroAlgHom

/-- Invariant functions have the same values at all points that the torus moves to each other. -/
theorem mem_invariants {c : C} : c ∈ T.invariants ↔
    ∀ {R : Type u} [CommRing R] [Algebra k R] (t : Multiplicative Λ →* R) (g : C →ₐ[k] R),
      T.act t g c = g c := by
  refine ⟨fun h R _ _ t g => ?_, fun h => h _ _⟩
  rw [T.act_apply, (AlgHom.mem_equalizer _ _ c).1 h]
  simp [ofAdd_zero]

section Grading

variable (hB : ∀ b : B, algebraMap B C b ∈ T.invariants)

/-- The functions of weight `l`, over an algebra `B` of invariant functions. -/
def weightSpace (l : Λ) : Submodule B C where
  carrier := {c | T.coaction c = single l c}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_add] at ha hb ⊢
    rw [ha, hb, single_add]
  zero_mem' := by simp
  smul_mem' b a ha := by
    have h := (AlgHom.mem_equalizer _ _ _).1 (hB b)
    simp only [Set.mem_ofPred_eq, Algebra.smul_def, map_mul, h] at ha ⊢
    rw [ha, singleZeroAlgHom_apply, single_mul_single, zero_add]

theorem mem_weightSpace {l : Λ} {c : C} :
    c ∈ T.weightSpace hB l ↔ T.coaction c = single l c := Iff.rfl

instance gradedMonoid : SetLike.GradedMonoid (T.weightSpace hB) where
  one_mem := by rw [mem_weightSpace, map_one]; rfl
  mul_mem i j a b ha hb := by
    rw [mem_weightSpace] at *
    rw [map_mul, ha, hb, single_mul_single]

/-- The weight spaces are independent and span. -/
theorem isInternal [DecidableEq Λ] : DirectSum.IsInternal (T.weightSpace hB) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun c => ?_⟩
  · have h (l : Λ) :
        (T.coaction (DirectSum.coeAddMonoidHom (T.weightSpace hB) x)).coeff l = x l := by
      clear hx
      induction x using DirectSum.induction_on with
      | zero => simp
      | of i x =>
        rw [DirectSum.coeAddMonoidHom_of, (T.mem_weightSpace hB).1 x.2, coeff_single,
          DirectSum.coe_of_apply, Finsupp.single_apply]
        split_ifs <;> simp
      | add x y hx hy => simp [hx, hy]
    ext l
    rw [← h, hx]
    simp
  · refine ⟨∑ l ∈ (T.coaction c).coeff.support,
      DirectSum.of (fun l => T.weightSpace hB l) l ⟨_, T.coaction_coeff c l⟩, ?_⟩
    simp only [map_sum, DirectSum.coeAddMonoidHom_of]
    exact T.sum_coaction c

/-- The grading by the weights. -/
instance gradedAlgebra [DecidableEq Λ] : GradedAlgebra (T.weightSpace hB) :=
  { T.gradedMonoid hB, (T.isInternal hB).chooseDecomposition with }

end Grading

/-- **The invariant functions of a torus are finite** over an algebra `B` of invariant functions if
arcs over `k⸨X⸩` over arcs of `B` can be moved to arcs over `k⟦X⟧`. -/
theorem finite_invariants_of_arcs {k B C Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing B] [CommRing C] [Algebra k B] [Algebra k C] [Algebra.FiniteType k B]
    [Algebra.FiniteType k C] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    (T : TorusAction k C Λ) (π : B →ₐ[k] C) (hπ : ∀ b, π b ∈ T.invariants)
    (h : ∀ (f : B →ₐ[k] k⟦X⟧) (g : C →ₐ[k] k⸨X⸩), (∀ b, g (π b) = algebraMap k⟦X⟧ k⸨X⸩ (f b)) →
      ∃ t : Multiplicative Λ →* k⸨X⸩, ∀ c, T.act t g c ∈ Set.range (algebraMap k⟦X⟧ k⸨X⸩)) :
    (π.codRestrict T.invariants hπ).Finite := by
  classical
  let _ : Algebra B C := π.toRingHom.toAlgebra
  have : IsScalarTower k B C := .of_algebraMap_eq' π.comp_algebraMap.symm
  have : Algebra.FiniteType B C := .of_restrictScalars_finiteType k _ _
  have := finite_gradeZero_of_arcs k (T.weightSpace hπ) fun f g hfg c hc => by
    obtain ⟨t, ht⟩ := h f g hfg
    exact T.mem_invariants.1 hc t g ▸ ht c
  let _ : Algebra B T.invariants := (π.codRestrict T.invariants hπ).toRingHom.toAlgebra
  let e : SetLike.GradeZero.subalgebra (T.weightSpace hπ) →ₗ[B] T.invariants :=
    { toFun := fun c => ⟨c.1, c.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Finite.of_surjective e fun c => ⟨⟨c.1, c.2⟩, rfl⟩

end TorusAction

end MainEquivalence
