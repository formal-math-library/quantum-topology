/-
Free generation of the cohomology in one degree, and the step of the Gysin sequence.
-/
import Canon.Lemmas.SingularCohomology.GysinPolynomial

/-!
# Free generation in a degree

Classes of even degrees generate the cohomology of a space freely in degree `n` when evaluation at
them is a bijection of the weighted homogeneous polynomials of degree `n` with the cohomology of
degree `n`.  If the pull-backs of classes of `X` to `Y` do so in all degrees up to `K`, and the
Gysin sequence of a class `e` of degree two relates `Y` to `X`, then with `e` they do so for `X`
in the same degrees.

## Main definitions

* `StableMappingClass.IsFreelyGeneratedAt R wt hwt v n`.

## Main results

* `StableMappingClass.isFreelyGeneratedAt_option`: the step.
* `StableMappingClass.isFreelyGeneratedAt_comp_equiv`, `StableMappingClass.isFreelyGeneratedAt_map`,
  `StableMappingClass.IsFreelyGeneratedAt.smul`.
-/

universe u w w'

open DirectSum MvPolynomial

namespace StableMappingClass

open AlgebraicTopology

variable (R : Type w) [CommRing R] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {σ : Type w'} (wt : σ → ℕ) (hwt : ∀ i, Even (wt i))

/-- The classes generate the cohomology freely in degree `n`. -/
def IsFreelyGeneratedAt (v : ∀ i, singularCohomologyB R X R (wt i)) (n : ℕ) : Prop :=
  Function.Bijective fun P : weightedHomogeneousSubmodule R wt n => evenEval R wt hwt v P.1 n

variable {R wt hwt} {v : ∀ i, singularCohomologyB R X R (wt i)}

/-- The value in a degree depends only on the component of that weighted degree. -/
theorem evenEval_weightedHomogeneousComponent_apply (P : MvPolynomial σ R) (n : ℕ) :
    evenEval R wt hwt v (weightedHomogeneousComponent wt n P) n = evenEval R wt hwt v P n := by
  rw [← of_evenEval_apply, DirectSum.of_eq_same]

/-- A polynomial with value zero in degree `n` has no component of that degree. -/
theorem IsFreelyGeneratedAt.component_eq_zero {n : ℕ} (h : IsFreelyGeneratedAt R wt hwt v n)
    {P : MvPolynomial σ R} (hP : evenEval R wt hwt v P n = 0) :
    weightedHomogeneousComponent wt n P = 0 := by
  refine congrArg Subtype.val
    (h.1 (a₁ := ⟨_, weightedHomogeneousComponent_mem wt P n⟩) (a₂ := 0) ?_)
  change evenEval R wt hwt v (weightedHomogeneousComponent wt n P) n = evenEval R wt hwt v 0 n
  rw [evenEval_weightedHomogeneousComponent_apply, hP, map_zero]
  rfl

/-- Free generation from a kernel and an image. -/
theorem isFreelyGeneratedAt_of {n : ℕ}
    (hker : ∀ P, evenEval R wt hwt v P n = 0 → weightedHomogeneousComponent wt n P = 0)
    (hsurj : ∀ y, ∃ P, evenEval R wt hwt v P n = y) : IsFreelyGeneratedAt R wt hwt v n := by
  refine ⟨fun P Q h => Subtype.ext (sub_eq_zero.1 ?_), fun y => ?_⟩
  · classical
    have h0 := hker (P.1 - Q.1) (by rw [map_sub, DirectSum.sub_apply]; exact sub_eq_zero.2 h)
    rwa [weightedHomogeneousComponent_of_mem (n := n) (Submodule.sub_mem _ P.2 Q.2), if_pos rfl]
      at h0
  · obtain ⟨P, rfl⟩ := hsurj y
    exact ⟨⟨_, weightedHomogeneousComponent_mem wt P n⟩,
      evenEval_weightedHomogeneousComponent_apply P n⟩

/-- The value of the pulled back classes is the pull-back of the value. -/
theorem evenEval_map_apply (f : C(Y, X)) (P : MvPolynomial σ R) (n : ℕ) :
    evenEval R wt hwt (fun i => singularCohomologyB.map R R (wt i) f (v i)) P n =
      singularCohomologyB.map R R n f (evenEval R wt hwt v P n) := by
  rw [← map_evenEval, singularCohomologyRingMap_apply]

/-- Free generation passes along a map bijective in the degree. -/
theorem isFreelyGeneratedAt_map {f : C(Y, X)} {n : ℕ}
    (hf : Function.Bijective (singularCohomologyB.map R R n f)) :
    IsFreelyGeneratedAt R wt hwt (fun i => singularCohomologyB.map R R (wt i) f (v i)) n ↔
      IsFreelyGeneratedAt R wt hwt v n := by
  have h : (fun P : weightedHomogeneousSubmodule R wt n =>
      evenEval R wt hwt (fun i => singularCohomologyB.map R R (wt i) f (v i)) P.1 n) =
      singularCohomologyB.map R R n f ∘ fun P : weightedHomogeneousSubmodule R wt n =>
        evenEval R wt hwt v P.1 n := funext fun P => evenEval_map_apply f P.1 n
  rw [IsFreelyGeneratedAt, IsFreelyGeneratedAt, h]
  exact Function.Bijective.of_comp_iff' hf _

/-- If the pull-backs generate, the pull-back is onto. -/
theorem IsFreelyGeneratedAt.surjective_map {f : C(Y, X)} {n : ℕ}
    (h : IsFreelyGeneratedAt R wt hwt (fun i => singularCohomologyB.map R R (wt i) f (v i)) n) :
    Function.Surjective (singularCohomologyB.map R R n f) := fun y => by
  obtain ⟨P, rfl⟩ := h.2 y
  exact ⟨_, (evenEval_map_apply f P.1 n).symm⟩

/-- Renaming the variables commutes with the components. -/
theorem weightedHomogeneousComponent_rename {τ : Type*} (g : τ → σ) (n : ℕ)
    (P : MvPolynomial τ R) :
    weightedHomogeneousComponent wt n (rename g P) =
      rename g (weightedHomogeneousComponent (wt ∘ g) n P) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial d r =>
    have hd : Finsupp.weight wt (Finsupp.mapDomain g d) = Finsupp.weight (wt ∘ g) d :=
      Finsupp.linearCombination_mapDomain ℕ _ _
    rw [rename_monomial, weightedHomogeneousComponent_of_mem
        (isWeightedHomogeneous_monomial wt _ r hd),
      weightedHomogeneousComponent_of_mem (isWeightedHomogeneous_monomial (wt ∘ g) d r rfl)]
    split_ifs with h
    · rw [rename_monomial]
    · rw [map_zero]
  | add P Q hP hQ => simp only [map_add, hP, hQ]

/-- Free generation does not depend on the names of the variables. -/
theorem isFreelyGeneratedAt_comp_equiv {τ : Type*} (g : τ ≃ σ) (n : ℕ) :
    IsFreelyGeneratedAt R (wt ∘ g) (fun i => hwt (g i)) (fun i => v (g i)) n ↔
      IsFreelyGeneratedAt R wt hwt v n := by
  refine ⟨fun h => isFreelyGeneratedAt_of (fun P hP => ?_) fun y => ?_,
    fun h => isFreelyGeneratedAt_of (fun Q hQ => ?_) fun y => ?_⟩
  · obtain ⟨Q, rfl⟩ := (renameEquiv R g).surjective P
    change evenEval R wt hwt v (rename g Q) n = 0 at hP
    rw [evenEval_rename] at hP
    change weightedHomogeneousComponent wt n (rename g Q) = 0
    rw [weightedHomogeneousComponent_rename, h.component_eq_zero hP, map_zero]
  · obtain ⟨Q, rfl⟩ := h.2 y
    exact ⟨rename g Q.1, by rw [evenEval_rename]⟩
  · refine rename_injective g g.injective ?_
    rw [← weightedHomogeneousComponent_rename, map_zero]
    exact h.component_eq_zero (by rw [evenEval_rename]; exact hQ)
  · obtain ⟨P, rfl⟩ := h.2 y
    obtain ⟨Q, hQ⟩ := (renameEquiv R g).surjective P.1
    refine ⟨Q, ?_⟩
    change _ = evenEval R wt hwt v P.1 n
    rw [← hQ, show (renameEquiv R g) Q = rename g Q from rfl, evenEval_rename]

/-- Free generation by a family with other names and equal classes. -/
theorem isFreelyGeneratedAt_of_equiv {τ : Type*} (g : τ ≃ σ) {wt' : τ → ℕ}
    {hwt' : ∀ a, Even (wt' a)} {v' : ∀ a, singularCohomologyB R X R (wt' a)}
    (hw : ∀ a, wt (g a) = wt' a)
    (hv : ∀ a, DirectSum.of (fun k => singularCohomologyB R X R k) (wt (g a)) (v (g a)) =
      DirectSum.of (fun k => singularCohomologyB R X R k) (wt' a) (v' a)) (n : ℕ) :
    IsFreelyGeneratedAt R wt' hwt' v' n ↔ IsFreelyGeneratedAt R wt hwt v n := by
  obtain rfl : wt' = wt ∘ g := funext fun a => (hw a).symm
  obtain rfl : v' = fun a => v (g a) := funext fun a => (DirectSum.of_injective _ (hv a)).symm
  exact isFreelyGeneratedAt_comp_equiv g n

variable (R wt) in
/-- Scaling the variables. -/
noncomputable def scaleVariables (u : σ → Rˣ) : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  MvPolynomial.aeval fun i => MvPolynomial.C (u i : R) * MvPolynomial.X i

/-- Scaling the variables of a monomial. -/
theorem scaleVariables_monomial (u : σ → Rˣ) (d : σ →₀ ℕ) (r : R) :
    scaleVariables R u (monomial d r) = monomial d (r * d.prod fun i k => (u i : R) ^ k) := by
  have h : (d.prod fun i k => (MvPolynomial.C (u i : R) * MvPolynomial.X i) ^ k) =
      MvPolynomial.C (d.prod fun i k => (u i : R) ^ k) *
        d.prod fun i k => MvPolynomial.X i ^ k := by
    simp only [mul_pow, Finsupp.prod_mul, ← map_pow, map_finsuppProd]
  rw [scaleVariables, aeval_monomial, algebraMap_eq, h, ← mul_assoc, ← C_mul, ← monomial_eq]

/-- Scaling back. -/
theorem scaleVariables_scaleVariables_inv (u : σ → Rˣ) (P : MvPolynomial σ R) :
    scaleVariables R u (scaleVariables R (fun i => (u i)⁻¹) P) = P := by
  induction P using MvPolynomial.induction_on' with
  | monomial d r =>
    rw [scaleVariables_monomial, scaleVariables_monomial, mul_assoc, ← Finsupp.prod_mul]
    simp [← mul_pow]
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ]

/-- Scaling commutes with the components. -/
theorem weightedHomogeneousComponent_scaleVariables (u : σ → Rˣ) (n : ℕ) (P : MvPolynomial σ R) :
    weightedHomogeneousComponent wt n (scaleVariables R u P) =
      scaleVariables R u (weightedHomogeneousComponent wt n P) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial d r =>
    rw [scaleVariables_monomial,
      weightedHomogeneousComponent_of_mem (isWeightedHomogeneous_monomial wt d _ rfl),
      weightedHomogeneousComponent_of_mem (isWeightedHomogeneous_monomial wt d r rfl)]
    split_ifs with h
    · rw [scaleVariables_monomial]
    · rw [map_zero]
  | add P Q hP hQ => simp only [map_add, hP, hQ]

/-- Free generation is kept when the classes are multiplied by units. -/
theorem IsFreelyGeneratedAt.smul {n : ℕ} (h : IsFreelyGeneratedAt R wt hwt v n) (u : σ → Rˣ) :
    IsFreelyGeneratedAt R wt hwt (fun i => (u i : R) • v i) n := by
  have key : ∀ P, evenEval R wt hwt (fun i => (u i : R) • v i) P =
      evenEval R wt hwt v (scaleVariables R u P) := fun P =>
    DFunLike.congr_fun (MvPolynomial.algHom_ext
      (f := evenEval R wt hwt fun i => (u i : R) • v i)
      (g := (evenEval R wt hwt v).comp (scaleVariables R u)) fun i => by
      rw [evenEval_X, AlgHom.comp_apply, scaleVariables, aeval_X, map_mul, evenEval_X,
        ← algebraMap_eq, AlgHom.commutes, ← Algebra.smul_def, DirectSum.of_smul]) P
  have hinv : ∀ P, scaleVariables R (fun i => (u i)⁻¹) (scaleVariables R u P) = P := fun P => by
    have := scaleVariables_scaleVariables_inv (fun i => (u i)⁻¹) P
    simpa only [inv_inv] using this
  refine isFreelyGeneratedAt_of (fun P hP => ?_) fun y => ?_
  · have h0 := h.component_eq_zero (P := scaleVariables R u P) (by rwa [← key])
    rw [weightedHomogeneousComponent_scaleVariables] at h0
    rw [← hinv (weightedHomogeneousComponent wt n P), h0, map_zero]
  · obtain ⟨Q, rfl⟩ := h.2 y
    exact ⟨scaleVariables R (fun i => (u i)⁻¹) Q.1, by
      rw [key, scaleVariables_scaleVariables_inv]⟩

/-- A polynomial is one without the variable `none` plus a multiple of it. -/
theorem exists_eq_rename_some_add_mul_X (P : MvPolynomial (Option σ) R) :
    ∃ (A : MvPolynomial σ R) (B : MvPolynomial (Option σ) R),
      P = rename some A + B * MvPolynomial.X none := by
  induction P using MvPolynomial.induction_on with
  | C r => exact ⟨C r, 0, by simp⟩
  | add P Q hP hQ =>
    obtain ⟨A, B, rfl⟩ := hP
    obtain ⟨A', B', rfl⟩ := hQ
    exact ⟨A + A', B + B', by rw [map_add]; ring⟩
  | mul_X P i hP =>
    obtain ⟨A, B, rfl⟩ := hP
    cases i with
    | none => exact ⟨0, rename some A + B * MvPolynomial.X none, by simp⟩
    | some j => exact ⟨A * MvPolynomial.X j, B * MvPolynomial.X (some j), by simp; ring⟩

/-- The components of a multiple of a variable. -/
theorem weightedHomogeneousComponent_mul_X (i : σ) (n : ℕ) (P : MvPolynomial σ R) :
    weightedHomogeneousComponent wt (n + wt i) (P * MvPolynomial.X i) =
      weightedHomogeneousComponent wt n P * MvPolynomial.X i := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial d r =>
    have hd := isWeightedHomogeneous_monomial wt d r rfl
    rw [weightedHomogeneousComponent_of_mem hd,
      weightedHomogeneousComponent_of_mem (hd.mul (isWeightedHomogeneous_X R wt i))]
    split_ifs with h h' h'
    · rfl
    · omega
    · omega
    · rw [zero_mul]
  | add P Q hP hQ => simp only [add_mul, map_add, hP, hQ]

/-- A multiple of a variable has no components below its weight. -/
theorem weightedHomogeneousComponent_mul_X_of_lt (i : σ) {n : ℕ} (hn : n < wt i)
    (P : MvPolynomial σ R) :
    weightedHomogeneousComponent wt n (P * MvPolynomial.X i) = 0 := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial d r =>
    rw [weightedHomogeneousComponent_of_mem
      ((isWeightedHomogeneous_monomial wt d r rfl).mul (isWeightedHomogeneous_X R wt i)),
      if_neg (by omega)]
  | add P Q hP hQ => rw [add_mul, map_add, hP, hQ, add_zero]

variable {f : C(Y, X)} {e : singularCohomologyB R X R 2}

/-- **The step.**  If the pull-backs of `v` generate the cohomology of `Y` freely up to degree `K`
and the Gysin sequence of `e` joins `Y` to `X`, then `v` and `e` generate that of `X` freely up to
degree `K`. -/
theorem isFreelyGeneratedAt_option
    (hlow : ∀ n, n < 2 → Function.Injective (singularCohomologyB.map R R n f))
    (hker : ∀ n (b : singularCohomologyB R X R (n + 2)),
      singularCohomologyB.map R R (n + 2) f b = 0 ↔
        ∃ a, cupProductB (LinearMap.mul R R) a e = b)
    (hinj : ∀ n, Function.Surjective (singularCohomologyB.map R R (n + 1) f) →
      Function.Injective fun a : singularCohomologyB R X R n =>
        cupProductB (LinearMap.mul R R) a e)
    {K : ℕ} (hY : ∀ n ≤ K,
      IsFreelyGeneratedAt R wt hwt (fun i => singularCohomologyB.map R R (wt i) f (v i)) n) :
    ∀ n ≤ K, IsFreelyGeneratedAt R (fun o : Option σ => o.elim 2 wt)
      (fun o => Option.rec even_two hwt o) (fun o => Option.rec e v o) n := by
  set Φ := evenEval R (X := X) (σ := Option σ) (fun o => o.elim 2 wt)
    (fun o => Option.rec even_two hwt o) (fun o => Option.rec e v o)
  have hsome : ∀ A : MvPolynomial σ R, Φ (rename some A) = evenEval R wt hwt v A := fun A =>
    evenEval_rename R _ _ some A
  have hmul : ∀ B : MvPolynomial (Option σ) R, Φ (B * MvPolynomial.X none) =
      Φ B * DirectSum.of (fun n => singularCohomologyB R X R n) 2 e := fun B => by
    rw [map_mul, show Φ (MvPolynomial.X none) = _ from evenEval_X R _ _ none]
    rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    refine isFreelyGeneratedAt_of (fun P hP => ?_) fun y => ?_
    · change Φ P n = 0 at hP
      obtain ⟨A, B, rfl⟩ := exists_eq_rename_some_add_mul_X P
      rw [map_add, DirectSum.add_apply, hsome, hmul] at hP
      have hfB : singularCohomologyB.map R R n f
          ((Φ B * DirectSum.of (fun n => singularCohomologyB R X R n) 2 e) n) = 0 := by
        rcases lt_or_ge n 2 with h2 | h2
        · rw [of_mul_apply_of_lt e _ h2, map_zero]
        · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h2
          rw [mul_of_apply_add, hker]
          exact ⟨_, rfl⟩
      have hA : weightedHomogeneousComponent wt n A = 0 := by
        refine (hY n hn).component_eq_zero ?_
        have h := congrArg (singularCohomologyB.map R R n f) hP
        rwa [map_add, hfB, add_zero, map_zero, ← evenEval_map_apply] at h
      have hA0 : evenEval R wt hwt v A n = 0 := by
        rw [← evenEval_weightedHomogeneousComponent_apply, hA, map_zero]
        rfl
      rw [hA0, zero_add] at hP
      rw [map_add, weightedHomogeneousComponent_rename,
        show ((fun o : Option σ => o.elim 2 wt) ∘ some) = wt from rfl, hA, map_zero, zero_add]
      rcases lt_or_ge n 2 with h2 | h2
      · exact weightedHomogeneousComponent_mul_X_of_lt none h2 B
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h2
        rw [mul_of_apply_add] at hP
        have hB : Φ B j = 0 := hinj j (hY (j + 1) (by omega)).surjective_map
          (hP.trans (LinearMap.map_zero₂ _ e).symm)
        exact (weightedHomogeneousComponent_mul_X none j B).trans (by
          rw [(ih j (by omega) (by omega)).component_eq_zero hB, zero_mul])
    · obtain ⟨A, hA⟩ := (hY n hn).2 (singularCohomologyB.map R R n f y)
      change evenEval R wt hwt _ A.1 n = _ at hA
      have hy : singularCohomologyB.map R R n f (y - evenEval R wt hwt v A.1 n) = 0 := by
        rw [map_sub, ← evenEval_map_apply, hA, sub_self]
      rcases lt_or_ge n 2 with h2 | h2
      · exact ⟨rename some A.1, by
          rw [hsome]
          exact (sub_eq_zero.1 ((injective_iff_map_eq_zero _).1 (hlow n h2) _ hy)).symm⟩
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h2
        obtain ⟨a, ha⟩ := (hker j _).1 hy
        obtain ⟨B, rfl⟩ := (ih j (by omega) (by omega)).2 a
        refine ⟨rename some A.1 + B.1 * MvPolynomial.X none, ?_⟩
        change Φ _ _ = y
        rw [map_add, DirectSum.add_apply, hsome, hmul, mul_of_apply_add, ha, add_sub_cancel]

end StableMappingClass
