/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.GeneratorDegrees
import Canon.Lemmas.OblomkovRozansky.KoszulAugmentation
import Canon.Lemmas.OblomkovRozansky.ConfigurationSection
import Canon.Lemmas.OblomkovRozansky.SectionRetraction

/-!
# Koszul stabilisations on the configuration spaces are unique up to homotopy

A stabilisation whose generators have degree `1` in `t` and trivial weight for `G` is a Koszul
model: the scaling fixes the degree `|A|` under the unipotent radicals and bounds the components
of the differential. Hence two stabilisations of one regular presentation are isomorphic in the
homotopy category.

## Main results

* `OblomkovRozansky.IsKoszulStabilisation.exists_isKoszulModel`.
* `OblomkovRozansky.IsKoszulStabilisation.nonempty_iso`.
-/

noncomputable section

open CategoryTheory MatrixFactorization TensorProduct

namespace OblomkovRozansky

variable {n ℓ : ℕ}

/-- A regular function on the additive group is polynomial. -/
theorem exists_polynomial_of_mem_polyRing {f : ℂ → ℂ} (hf : f ∈ polyRing) :
    ∃ p : Polynomial ℂ, ∀ t, f t = p.eval t := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff] at hx; exact ⟨.X, fun t => by simp [hx]⟩
  | algebraMap c => exact ⟨.C c, fun t => by simp [Pi.algebraMap_apply]⟩
  | add x y _ _ hx hy =>
    obtain ⟨p, hp⟩ := hx
    obtain ⟨q, hq⟩ := hy
    exact ⟨p + q, fun t => by simp [hp, hq]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨p, hp⟩ := hx
    obtain ⟨q, hq⟩ := hy
    exact ⟨p * q, fun t => by simp [hp, hq]⟩

/-- A polynomial character of the additive group is trivial. -/
theorem eq_one_of_additive {c : ℂ → ℂ} (hc : c ∈ polyRing) (h0 : c 0 = 1)
    (hadd : ∀ s t, c (s + t) = c s * c t) (t : ℂ) : c t = 1 := by
  obtain ⟨p, hp⟩ := exists_polynomial_of_mem_polyRing hc
  have h : p * p.comp (-Polynomial.X) = 1 := Polynomial.funext fun s => by
    simp [Polynomial.eval_comp, ← hp, ← hadd, h0]
  have hd := Polynomial.eq_C_of_degree_eq_zero
    (Polynomial.degree_eq_zero_of_isUnit (IsUnit.of_mul_eq_one _ h))
  obtain ⟨a, rfl⟩ : ∃ a, p = Polynomial.C a := ⟨_, hd⟩
  rw [hp, Polynomial.eval_C, ← h0, hp, Polynomial.eval_C]

namespace IsKoszulStabilisation

variable {ι : Type} [Fintype ι] [LinearOrder ι] {F : (configurationSpace n ℓ).Point → ℂ}
  {row : ι → (configurationSpace n ℓ).leftInvariants}
  {χ : ι → StrongGroup (GL (Fin n) ℂ) n ℓ → ℂˣ} {χ₀ : StrongGroup (GL (Fin n) ℂ) n ℓ → ℂˣ}
  {p₀ : ℕ} {X Y : MixedFactorization (configurationSpace n ℓ) F}

omit [Fintype ι] [LinearOrder ι] in
/-- The unipotent radicals preserve the degree, and fix `θ^∅` up to higher degree. -/
theorem coord_rootSubgroup {e : Module.Basis (Finset ι) ℂ X.carrier}
    (he : ∀ s A, X.rep (strongIncl (GL (Fin n) ℂ) n ℓ s) (e A) =
      ((χ₀ s * ∏ a ∈ A, χ a s : ℂˣ) : ℂ) • e A)
    (hχ : ∀ a μ, χ a (scalingElement n ℓ μ) = μ) (b : Root n ℓ) (t : ℂ) {A A' : Finset ι}
    (h : A'.card ≠ A.card) : e.coord A' (X.rep (rootSubgroup b t) (e A)) = 0 := by
  obtain ⟨μ, hμ⟩ : ∃ μ : ℂˣ, (μ : ℂ) = 2 := ⟨Units.mk0 2 two_ne_zero, rfl⟩
  set s := scalingElement n ℓ μ with hs
  have hcomm : Commute (strongIncl (GL (Fin n) ℂ) n ℓ s)
      (rootSubgroup b t : EquivGroup (GL (Fin n) ℂ) n ℓ) := by
    refine Prod.ext ?_ (Prod.ext (funext fun k => ?_) ?_) <;>
      simp [s, scalingElement, strongIncl, rootSubgroup]
  have hprod : ∀ B : Finset ι, ∏ a ∈ B, χ a s = μ ^ B.card := fun B =>
    (Finset.prod_congr rfl fun a _ => hχ a μ).trans (Finset.prod_const μ)
  have hcoord : ∀ v, e.coord A' (X.rep (strongIncl (GL (Fin n) ℂ) n ℓ s) v) =
      ((χ₀ s * μ ^ A'.card : ℂˣ) : ℂ) * e.coord A' v :=
    LinearMap.congr_fun (f := e.coord A' ∘ₗ X.rep (strongIncl (GL (Fin n) ℂ) n ℓ s))
      (g := ((χ₀ s * μ ^ A'.card : ℂˣ) : ℂ) • e.coord A') (e.ext fun B => by
        rcases eq_or_ne A' B with rfl | hB
        · simp [he, hprod]
        · simp [he, hprod, hB])
  have h1 := hcoord (X.rep (rootSubgroup b t) (e A))
  rw [← Module.End.mul_apply, ← map_mul, hcomm.eq, map_mul, Module.End.mul_apply, he, hprod,
    map_smul, map_smul, smul_eq_mul, Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val, hμ, mul_assoc, mul_assoc] at h1
  have h2 := mul_left_cancel₀ (χ₀ s).ne_zero h1
  by_contra hne
  have h3 : ((2 : ℕ) : ℂ) ^ A.card = ((2 : ℕ) : ℂ) ^ A'.card := by
    simpa using mul_right_cancel₀ hne h2
  exact h (Nat.pow_right_injective le_rfl (by exact_mod_cast h3 : 2 ^ A.card = 2 ^ A'.card)).symm

omit [Fintype ι] [LinearOrder ι] in
/-- The unipotent radicals fix the coefficient of `θ^∅`. -/
theorem coord_empty_rootSubgroup {e : Module.Basis (Finset ι) ℂ X.carrier}
    (he : ∀ s A, X.rep (strongIncl (GL (Fin n) ℂ) n ℓ s) (e A) =
      ((χ₀ s * ∏ a ∈ A, χ a s : ℂˣ) : ℂ) • e A)
    (hχ : ∀ a μ, χ a (scalingElement n ℓ μ) = μ) (b : Root n ℓ) (t : ℂ) :
    e.coord ∅ (X.rep (rootSubgroup b t) (e ∅)) = 1 := by
  refine eq_one_of_additive (c := fun t => e.coord ∅ (X.rep (rootSubgroup b t) (e ∅))) ?_ ?_
    (fun s u => ?_) t
  · have h := comp_mem_regularMaps (R' := polyRing) (fun t : ℂ => rootSubgroup b ((1 : ℂ) * t))
      (fun f hf => comp_rootSubgroup_mem_polyRing b 1 hf) (X.rational (e ∅))
    simp only [one_mul] at h
    exact regularMaps_complex.1 (linearMap_comp_mem_regularMaps (e.coord ∅) h)
  · simp [rootSubgroup_zero]
  · have hspan : X.rep (rootSubgroup b u) (e ∅) =
        e.coord ∅ (X.rep (rootSubgroup b u) (e ∅)) • e ∅ := e.ext_elem fun A => by
      rcases eq_or_ne A ∅ with rfl | hA
      · simp
      · have := coord_rootSubgroup he hχ b u (A := ∅) (A' := A)
          (fun h => hA (Finset.card_eq_zero.1 h))
        simpa [hA] using this
    show e.coord ∅ (X.rep (rootSubgroup b (s + u)) (e ∅)) = _
    rw [rootSubgroup_add, map_mul, Module.End.mul_apply]
    conv_lhs => rw [hspan, map_smul, map_smul, smul_eq_mul]
    exact mul_comm _ _

/-- A stabilisation with `G`-trivial generators of degree `1` in `t` is a Koszul model. -/
theorem exists_isKoszulModel (hX : IsKoszulStabilisation
      (fun a => (row a : (configurationSpace n ℓ).Point → ℂ)) χ χ₀ p₀ X)
    (hχ : ∀ a μ, χ a (scalingElement n ℓ μ) = μ) (hχ₀G : ∀ g, χ₀ (g, 1, 1) = 1)
    (hχG : ∀ a g, χ a (g, 1, 1) = 1) :
    ∃ (hT : X.LeftTrivial) (Φ : X.carrier ≃ₗ[ℂ] (Finset ι → ℂ))
      (hM : X.IsKoszulModel hT Φ row), (∀ s u v, KoszulAugmentation.bottomAction hM (s, u) v =
        (χ₀ ((1 : GL (Fin n) ℂ), s) : ℂ) * ((u : ℤ) : ℂ) ^ p₀ * v) ∧
      ∀ v, KoszulAugmentation.block hT Φ ∅ ∅
        ((1 : (configurationSpace n ℓ).InvariantForms) ⊗ₜ v) = 0 := by
  obtain ⟨e, he, hsign, hlow, hbot, hdeg⟩ := hX.exists_basis_degrees hχ
  have hT : X.LeftTrivial := fun g w => by
    refine LinearMap.congr_fun (f := X.rep ((g, 1, 1) : EquivGroup _ n ℓ)) (g := LinearMap.id)
      (e.ext fun A => ?_) w
    rw [← BorelSpace.strongIncl_left, he, hχ₀G, Finset.prod_congr rfl fun a _ => hχG a g]
    simp
  have hgen : ∀ s u A, X.generatorAction (s, u) (e A) =
      ((χ₀ ((1 : GL (Fin n) ℂ), s) * ∏ a ∈ A, χ a (1, s) : ℂˣ) : ℂ) •
        ((u : ℤ) : ℂ) ^ (p₀ + A.card) • e A := fun s u A => by
    rcases Int.units_eq_one_or u with rfl | rfl
    · simp only [EquivariantFactorization.generatorAction, signedAction_one_right, Units.val_one,
        Int.cast_one, one_pow, one_smul]
      exact he (1, s) A
    · simp only [EquivariantFactorization.generatorAction, signedAction_neg_one, Units.val_neg,
        Units.val_one, Int.cast_neg, Int.cast_one]
      rw [Module.End.mul_apply, hsign, map_smul, smul_comm]
      exact congrArg _ (he (1, s) A)
  have hmono : ∀ A (v : ℂ), monomialAt e.equivFun A v = v • e A := fun A v => by
    refine e.equivFun.injective (funext fun B => ?_)
    rcases eq_or_ne B A with rfl | hB
    · simp [monomialAt]
    · simp [monomialAt, hB]
  have hcomp : ∀ A v, componentAt e.equivFun A v = e.coord A v := fun A v => rfl
  have hcol : ∀ A A' v T z, A'.card < A.card ∨ A = ∅ ∧ A' = ∅ →
      tensorToForms (Root n ℓ) (configurationSpace n ℓ).leftInvariants ℂ
        (coeffAt _ e.equivFun A' (EquivariantFactorization.freeTotal hT
          ((1 : (configurationSpace n ℓ).InvariantForms) ⊗ₜ monomialAt e.equivFun A v))) T z =
      v * e.repr (X.diff T z (e A)) A' := fun A A' v T z hAA' => by
    classical
    rw [hmono, tmul_smul, map_smul, tensorToForms_baseChange, map_smul]
    simp only [Pi.smul_apply, map_smul, hcomp, smul_eq_mul]
    refine congrArg _ ?_
    have h1 : e.coord A' (tensorToForms (Root n ℓ) (configurationSpace n ℓ).leftInvariants
        X.carrier (EquivariantFactorization.freeTotal hT
          ((1 : (configurationSpace n ℓ).InvariantForms) ⊗ₜ e A)) T z) =
        e.coord A' (X.total (Forms.single ∅ fun _ => e A) T z) := by
      rw [← X.toForms_one_tmul, ← EquivariantFactorization.toForms_freeTotal hT]
    rw [h1, EquivariantFactorization.total, BorelSpace.totalOp, Pi.add_apply, Pi.add_apply,
      map_add, BorelSpace.act_single_const, BorelSpace.ce, BorelSpace.ceOn_single_empty,
      Finset.sum_apply, Finset.sum_apply, map_sum, Finset.sum_eq_zero, zero_add]
    · rfl
    intro b _
    rw [Forms.ext_apply]
    split_ifs
    · rw [map_smul]
      suffices ∀ U, e.coord A' (Forms.single ∅ ((configurationSpace n ℓ).lie X.rep b
          fun _ => e A) U z) = 0 by rw [this, smul_zero]
      intro U
      by_cases hU : U = ∅
      · subst hU
        rw [Forms.single_apply_self]
        have h := curveDeriv_linearMap ((e.coord A').comp (LinearMap.proj z))
          (BorelSpace.curve_mem X.rational b (const_mem_regularMaps (e A)))
        rw [BorelSpace.lie]
        refine h.symm.trans ?_
        simp only [LinearMap.comp_apply, LinearMap.proj_apply, BorelSpace.mapRep_apply]
        rcases hAA' with hlt | ⟨rfl, rfl⟩
        · simp [fun t => coord_rootSubgroup he hχ b t hlt.ne, curveDeriv_const]
        · simp [fun t => coord_empty_rootSubgroup he hχ b t, curveDeriv_const]
      · simp [Forms.single_apply_ne hU]
    · simp
  refine ⟨hT, e.equivFun, ⟨fun ⟨s, u⟩ A A' hA v => ?_, fun A A' h v =>
    tensorToForms_injective (funext fun T => funext fun z => ?_), fun A A' h v T z => ?_⟩,
    fun s u v => ?_, fun v => tensorToForms_injective (funext fun T => funext fun z => ?_)⟩
  · simp [hmono, hcomp, hgen, smul_smul, Ne.symm hA]
  · rw [hcol A A' v T z (Or.inl (by omega)), hdeg T z A A' (by omega)]
    simp
  · rw [hcol A A' v T z (Or.inl (by omega))]
    split_ifs with hT'
    · subst hT'
      rw [hlow z A A' (by omega), smul_eq_mul, mul_comm]
    · rw [hdeg T z A A' (by have := Finset.card_ne_zero.2 (Finset.nonempty_iff_ne_empty.2 hT'); omega),
        mul_zero]
  · simp [KoszulAugmentation.bottomAction, hmono, hcomp, hgen, smul_smul, mul_comm]
  · rw [KoszulAugmentation.block_apply, LinearMap.baseChange_tmul,
      hcol ∅ ∅ v T z (Or.inr ⟨rfl, rfl⟩), map_zero]
    suffices h0 : e.repr (X.diff T z (e ∅)) ∅ = 0 by simp [h0]
    by_cases hT' : T = ∅
    · subst hT'
      have h := congrArg (fun v => e.repr v ∅) (X.homogeneous.parity ∅ z (e ∅))
      have hsgn : ∀ v, e.repr (X.sign v) ∅ = (-1 : ℂ) ^ p₀ * e.repr v ∅ :=
        LinearMap.congr_fun (f := e.coord ∅ ∘ₗ X.sign) (g := (-1 : ℂ) ^ p₀ • e.coord ∅)
          (e.ext fun A => by
            rcases eq_or_ne A ∅ with rfl | hA
            · simp [hsign]
            · simp [hsign, Ne.symm hA])
      simp only [hsgn, hsign, map_smul, Finsupp.smul_apply, smul_eq_mul, Finset.card_empty,
        add_zero] at h
      have hp : ((-1 : ℂ) ^ p₀) ≠ 0 := pow_ne_zero _ (by norm_num)
      norm_num at h
      have := mul_left_cancel₀ hp (h.trans (neg_mul_eq_mul_neg _ _))
      exact self_eq_neg.1 this
    · exact hbot T hT' z ∅

/-- Two stabilisations of one presentation with the same characters and parity are isomorphic in
the homotopy category. -/
theorem nonempty_iso (hX : IsKoszulStabilisation
      (fun a => (row a : (configurationSpace n ℓ).Point → ℂ)) χ χ₀ p₀ X)
    (hY : IsKoszulStabilisation
      (fun a => (row a : (configurationSpace n ℓ).Point → ℂ)) χ χ₀ p₀ Y)
    (hχ : ∀ a μ, χ a (scalingElement n ℓ μ) = μ) (hχ₀G : ∀ g, χ₀ (g, 1, 1) = 1)
    (hχG : ∀ a g, χ a (g, 1, 1) = 1)
    {Z : SubMulAction (EquivGroup (GL (Fin n) ℂ) n ℓ) (configurationSpace n ℓ).Point}
    {l : List ι} {k : Fin ℓ}
    (hP : IsInvariantPresentation (configurationSpace n ℓ) Z row l
      (coordinateSection k).retraction)
    (hF : F ∈ (configurationSpace n ℓ).leftInvariants) :
    Nonempty (((CategoryTheory.Quotient.functor EquivariantFactorization.homotopic).obj X :
        LargeHomotopyCategory (configurationSpace n ℓ) F true false) ≅
      (CategoryTheory.Quotient.functor EquivariantFactorization.homotopic).obj Y) := by
  obtain ⟨hXT, Φ, hM, hb, hD⟩ := hX.exists_isKoszulModel hχ hχ₀G hχG
  obtain ⟨hYT, Φ', hM', hb', hD'⟩ := hY.exists_isKoszulModel hχ hχ₀G hχG
  exact KoszulAugmentation.nonempty_iso hM hP hM' hF
    (MonoidHom.ext fun x => LinearMap.ext fun v => (hb x.1 x.2 v).trans (hb' x.1 x.2 v).symm)
    fun v => by simp [hD v, hD' v]

end IsKoszulStabilisation

end OblomkovRozansky
