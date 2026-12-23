import Canon.Other.Proofs.Category.Fusion.Basic
import Canon.Other.Proofs.Category.Unitary
import Canon.Other.Proofs.Lemmas.Category.Modular.Simple
import Canon.Other.Proofs.Lemmas.Category.Modular.SplitFamily
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Lagrange

/-!
# Positive endomorphisms in unitary fusion categories

In a fusion category with a dagger whose forms `(f, g) ↦ g ≫ f†` on morphisms out of simple
objects are positive definite, positive endomorphisms have positive square roots that are natural,
and every isomorphism is uniquely a unitary followed by a positive endomorphism.
-/

open CategoryTheory MonoidalCategory Polynomial ComplexConjugate

noncomputable section

namespace Canon

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]

namespace MonoidalUnitaryStructure

variable (U : MonoidalUnitaryStructure C)

/-- The forms of the dagger on morphisms out of simple objects are positive definite. -/
def IsPositiveDefinite : Prop :=
  ∀ (S X : C) [Simple S] (f : S ⟶ X) (r : ℂ), f ≫ U.dagger f = r • 𝟙 S → f ≠ 0 → 0 < r.re

/-- A self-adjoint endomorphism with positive values on morphisms out of simple objects. -/
def IsPositiveEnd {X : C} (a : X ⟶ X) : Prop :=
  U.dagger a = a ∧
    ∀ (S : C) [Simple S] (f : S ⟶ X) (r : ℂ), f ≫ a ≫ U.dagger f = r • 𝟙 S → f ≠ 0 → 0 < r.re

/-- An isomorphism whose inverse is its dagger. -/
def IsUnitaryHom {X Y : C} (f : X ⟶ Y) : Prop :=
  f ≫ U.dagger f = 𝟙 X ∧ U.dagger f ≫ f = 𝟙 Y

theorem dagger_id' (X : C) : U.dagger (𝟙 X) = 𝟙 X := by
  have h := U.dagger_comp (U.dagger (𝟙 X)) (𝟙 X)
  rw [Category.comp_id, U.dagger_dagger, Category.comp_id] at h
  exact h.symm

theorem dagger_zero' (X Y : C) : U.dagger (0 : X ⟶ Y) = 0 := by
  simpa using U.dagger_smul 0 (0 : X ⟶ Y)

theorem dagger_sum {X Y : C} {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    U.dagger (∑ i ∈ s, f i) = ∑ i ∈ s, U.dagger (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [U.dagger_zero']
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, U.dagger_add, ih]

end MonoidalUnitaryStructure

/-- A real polynomial in an endomorphism. -/
def endPolynomial {X : C} (a : X ⟶ X) (p : ℝ[X]) : X ⟶ X :=
  Polynomial.aeval (show End X from a) (p.map (algebraMap ℝ ℂ))

section endPolynomial

variable {X : C} (a : X ⟶ X)

omit [MonoidalCategory C] in
theorem endPolynomial_C (r : ℝ) : endPolynomial a (Polynomial.C r) = (r : ℂ) • 𝟙 X := by
  rw [endPolynomial, Polynomial.map_C, aeval_C, Algebra.algebraMap_eq_smul_one]
  rfl

omit [MonoidalCategory C] in
theorem endPolynomial_X : endPolynomial a Polynomial.X = a := by
  rw [endPolynomial, Polynomial.map_X, aeval_X]

omit [MonoidalCategory C] in
theorem endPolynomial_add (p q : ℝ[X]) :
    endPolynomial a (p + q) = endPolynomial a p + endPolynomial a q := by
  rw [endPolynomial, Polynomial.map_add, map_add]; rfl

omit [MonoidalCategory C] in
theorem endPolynomial_mul (p q : ℝ[X]) :
    endPolynomial a (p * q) = endPolynomial a p ≫ endPolynomial a q := by
  rw [endPolynomial, mul_comm, Polynomial.map_mul, map_mul]; rfl

omit [MonoidalCategory C] in
theorem endPolynomial_natural {Y : C} {b : Y ⟶ Y} {g : X ⟶ Y} (h : a ≫ g = g ≫ b) (p : ℝ[X]) :
    endPolynomial a p ≫ g = g ≫ endPolynomial b p := by
  induction p using Polynomial.induction_on with
  | C r =>
    rw [endPolynomial_C, endPolynomial_C, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
      Category.comp_id]
  | add p q hp hq => simp [endPolynomial_add, hp, hq]
  | monomial n r ih =>
    rw [pow_succ, ← mul_assoc]
    generalize Polynomial.C r * Polynomial.X ^ n = q at ih ⊢
    rw [endPolynomial_mul, endPolynomial_mul, endPolynomial_X, endPolynomial_X, Category.assoc, h,
      ← Category.assoc, ih, Category.assoc]

theorem dagger_endPolynomial (U : MonoidalUnitaryStructure C) (h : U.dagger a = a) (p : ℝ[X]) :
    U.dagger (endPolynomial a p) = endPolynomial a p := by
  induction p using Polynomial.induction_on with
  | C r => rw [endPolynomial_C, U.dagger_smul, U.dagger_id', Complex.conj_ofReal]
  | add p q hp hq => simp [endPolynomial_add, U.dagger_add, hp, hq]
  | monomial n r ih =>
    rw [pow_succ, ← mul_assoc]
    generalize Polynomial.C r * Polynomial.X ^ n = q at ih ⊢
    rw [endPolynomial_mul, U.dagger_comp, ih, endPolynomial_X, h]
    exact (endPolynomial_natural a (b := a) rfl _).symm

omit [MonoidalCategory C] in
theorem comp_endPolynomial_of_eigen {S : C} {f : S ⟶ X} {l : ℝ} (h : f ≫ a = (l : ℂ) • f)
    (p : ℝ[X]) : f ≫ endPolynomial a p = ((p.eval l : ℝ) : ℂ) • f := by
  induction p using Polynomial.induction_on with
  | C r => rw [endPolynomial_C, Linear.comp_smul, Category.comp_id, eval_C]
  | add p q hp hq => simp [endPolynomial_add, hp, hq, add_smul]
  | monomial n r ih =>
    rw [pow_succ, ← mul_assoc]
    generalize Polynomial.C r * Polynomial.X ^ n = q at ih ⊢
    rw [endPolynomial_mul, ← Category.assoc, ih, endPolynomial_X, Linear.smul_comp, h, smul_smul,
      eval_mul, eval_X, Complex.ofReal_mul]

end endPolynomial

variable [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [IsFusionCategory ℂ C]

/-- Morphisms out of simple objects separate morphisms. -/
theorem hom_ext_simple {X Y : C} {a b : X ⟶ Y}
    (h : ∀ (S : C) [Simple S] (f : S ⟶ X), f ≫ a = f ≫ b) : a = b := by
  have := IsMultifusionCategory.toIsSemisimpleCategory ℂ (C := C)
  obtain ⟨n, idx, u, v, huv⟩ := (isSplittingFamily_simpleRep ℂ (C := C)).exists_sum_eq_id X
  calc a = (∑ i, u i ≫ v i) ≫ a := by rw [huv, Category.id_comp]
    _ = (∑ i, u i ≫ v i) ≫ b := by
        simp only [Preadditive.sum_comp, Category.assoc]
        exact Finset.sum_congr rfl fun i _ => by rw [h (idx i).rep (v i)]
    _ = b := by rw [huv, Category.id_comp]

namespace MonoidalUnitaryStructure

variable (U : MonoidalUnitaryStructure C)

/-- The form of the dagger on morphisms out of a simple object. -/
def homInner {S X : C} [Simple S] (f g : S ⟶ X) : ℂ :=
  endScalar ℂ (g ≫ U.dagger f)

theorem homInner_smul_id {S X : C} [Simple S] (f g : S ⟶ X) :
    g ≫ U.dagger f = U.homInner f g • 𝟙 S :=
  (endScalar_smul_id _).symm

theorem homInner_conj {S X : C} [Simple S] (f g : S ⟶ X) :
    conj (U.homInner g f) = U.homInner f g := by
  have h := congrArg U.dagger (U.homInner_smul_id g f)
  rw [U.dagger_comp, U.dagger_dagger, U.dagger_smul, U.dagger_id'] at h
  exact (endScalar_eq_iff.2 h).symm

variable (hU : U.IsPositiveDefinite)

include hU

theorem re_homInner_pos {S X : C} [Simple S] {f : S ⟶ X} (hf : f ≠ 0) :
    0 < (U.homInner f f).re :=
  hU S X f _ (U.homInner_smul_id f f) hf

/-- The inner product space of morphisms out of a simple object. -/
@[instance_reducible]
def homCore (S X : C) [Simple S] : InnerProductSpace.Core ℂ (S ⟶ X) where
  inner f g := U.homInner f g
  conj_inner_symm f g := U.homInner_conj f g
  re_inner_nonneg f := by
    by_cases hf : f = 0
    · subst hf
      have : U.homInner (0 : S ⟶ X) 0 = 0 := endScalar_eq_iff.2 (by simp)
      simp [this]
    · exact (U.re_homInner_pos hU hf).le
  add_left f g h := by
    refine endScalar_eq_iff.2 ?_
    rw [U.dagger_add, Preadditive.comp_add, U.homInner_smul_id, U.homInner_smul_id, add_smul]
  smul_left f g r := by
    refine endScalar_eq_iff.2 ?_
    rw [U.dagger_smul, Linear.comp_smul, U.homInner_smul_id, smul_smul]
  definite f h := by
    by_contra hf
    exact (U.re_homInner_pos hU hf).ne' (congrArg Complex.re h)

variable {X : C} {a : X ⟶ X}

/-- A self-adjoint endomorphism has, on the morphisms out of each simple object, an orthonormal
basis of eigenvectors. -/
theorem exists_eigenBasis (S : C) [Simple S] (ha : U.dagger a = a) :
    ∃ (n : ℕ) (f : Fin n → (S ⟶ X)) (l : Fin n → ℝ),
      (∀ i, f i ≫ a = (l i : ℂ) • f i) ∧ (∀ i, f i ≫ U.dagger (f i) = 𝟙 S) ∧
      ∀ g : S ⟶ X, ∑ i, U.homInner (f i) g • f i = g := by
  let : NormedAddCommGroup (S ⟶ X) :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℂ _ _ _ _ (U.homCore hU S X)
  let : InnerProductSpace ℂ (S ⟶ X) := InnerProductSpace.ofCore (U.homCore hU S X).toCore
  let T : (S ⟶ X) →ₗ[ℂ] (S ⟶ X) := Linear.rightComp ℂ S a
  have hT : T.IsSymmetric := fun f g => by
    show U.homInner (f ≫ a) g = U.homInner f (g ≫ a)
    rw [homInner, homInner, U.dagger_comp, ha, Category.assoc]
  let b := hT.eigenvectorBasis (n := Module.finrank ℂ (S ⟶ X)) rfl
  refine ⟨_, b, hT.eigenvalues rfl, fun i => hT.apply_eigenvectorBasis rfl i, fun i => ?_,
    fun g => b.sum_repr' g⟩
  rw [U.homInner_smul_id, show U.homInner (b i) (b i) = 1 from
    (inner_self_eq_norm_sq_to_K (b i)).trans (by simp [b.orthonormal.1 i]), one_smul]

/-- A positive endomorphism has a finite spectrum of positive reals: a real polynomial vanishing
there annihilates it. -/
theorem exists_spectrum (ha : U.IsPositiveEnd a) :
    ∃ Λ : Finset ℝ, (∀ l ∈ Λ, 0 < l) ∧
      ∀ p : ℝ[X], (∀ l ∈ Λ, p.eval l = 0) → endPolynomial a p = 0 := by
  classical
  have : Finite (SimpleClass C) := IsMultifusionCategory.finite_simpleClass (k := ℂ)
  cases nonempty_fintype (SimpleClass C)
  choose n f l hl h1 hsum using fun s : SimpleClass C => U.exists_eigenBasis hU s.rep ha.1
  refine ⟨Finset.univ.biUnion fun s => Finset.univ.image (l s), fun x hx => ?_, fun p hp => ?_⟩
  · obtain ⟨s, -, hx⟩ := Finset.mem_biUnion.1 hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    have h := ha.2 s.rep (f s i) (l s i : ℂ)
      (by rw [← Category.assoc, hl, Linear.smul_comp, h1])
      fun h0 => id_nonzero s.rep (by rw [← h1 s i, h0, Limits.zero_comp])
    simpa using h
  · refine hom_ext_simple fun S _ g => ?_
    obtain ⟨e⟩ := SimpleClass.rep_mk S
    rw [Limits.comp_zero, ← cancel_epi e.hom, Limits.comp_zero, ← Category.assoc,
      ← hsum (SimpleClass.mk S) (e.hom ≫ g), Preadditive.sum_comp]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Linear.smul_comp, comp_endPolynomial_of_eigen a (hl _ i), hp _ (Finset.mem_biUnion.2
      ⟨_, Finset.mem_univ _, Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩⟩)]
    simp

omit hU [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  [IsFusionCategory ℂ C] in
/-- Polynomials agreeing on the spectrum agree on the endomorphism. -/
theorem endPolynomial_congr {Λ : Finset ℝ}
    (hΛ : ∀ p : ℝ[X], (∀ l ∈ Λ, p.eval l = 0) → endPolynomial a p = 0) {p q : ℝ[X]}
    (h : ∀ l ∈ Λ, p.eval l = q.eval l) : endPolynomial a p = endPolynomial a q := by
  have e := endPolynomial_add a (p - q) q
  rwa [sub_add_cancel, hΛ (p - q) fun l hl => by rw [eval_sub, h l hl, sub_self],
    zero_add] at e

omit hU in
/-- Any function on a finite set of reals is given by a polynomial. -/
theorem exists_polynomial_eval (Λ : Finset ℝ) (φ : ℝ → ℝ) :
    ∃ p : ℝ[X], ∀ l ∈ Λ, p.eval l = φ l :=
  ⟨Lagrange.interpolate Λ id φ, fun _ hl =>
    Lagrange.eval_interpolate_at_node φ (fun _ _ _ _ h => h) hl⟩

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [IsFusionCategory ℂ C] in
/-- What has the form `r ≫ r†` with `r` a monomorphism is positive. -/
theorem isPositiveEnd_comp_dagger {Y : C} (r : X ⟶ Y)
    (hr : ∀ (S : C) (f : S ⟶ X), f ≫ r = 0 → f = 0) : U.IsPositiveEnd (r ≫ U.dagger r) := by
  refine ⟨by rw [U.dagger_comp, U.dagger_dagger], fun S _ f c h hf => ?_⟩
  refine hU S Y (f ≫ r) c ?_ fun h0 => hf (hr S f h0)
  rw [U.dagger_comp]
  simpa using h

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [IsFusionCategory ℂ C] in
theorem isPositiveEnd_id (X : C) : U.IsPositiveEnd (𝟙 X) := by
  simpa [U.dagger_id'] using U.isPositiveEnd_comp_dagger hU (𝟙 X) fun S f h => by simpa using h

/-- A positive endomorphism is an isomorphism. -/
theorem isIso_of_isPositiveEnd (ha : U.IsPositiveEnd a) : IsIso a := by
  obtain ⟨Λ, hpos, hΛ⟩ := U.exists_spectrum hU ha
  obtain ⟨p, hp⟩ := exists_polynomial_eval Λ fun l => l⁻¹
  have h : endPolynomial a (Polynomial.X * p) = endPolynomial a (Polynomial.C 1) :=
    endPolynomial_congr hΛ fun l hl => by
      rw [eval_mul, eval_X, eval_C, hp l hl, mul_inv_cancel₀ (hpos l hl).ne']
  rw [endPolynomial_mul, endPolynomial_X, endPolynomial_C, Complex.ofReal_one, one_smul] at h
  refine ⟨⟨endPolynomial a p, h, ?_⟩⟩
  rw [endPolynomial_natural a (b := a) rfl p, h]

/-- A positive endomorphism has a positive square root. -/
theorem exists_sqrt (ha : U.IsPositiveEnd a) :
    ∃ s : X ⟶ X, U.IsPositiveEnd s ∧ s ≫ s = a := by
  obtain ⟨Λ, hpos, hΛ⟩ := U.exists_spectrum hU ha
  obtain ⟨p, hp⟩ := exists_polynomial_eval Λ fun l => √√l
  have hr := dagger_endPolynomial a U ha.1 p
  have h4 : (endPolynomial a p ≫ endPolynomial a p) ≫
      endPolynomial a p ≫ endPolynomial a p = a := by
    rw [← endPolynomial_mul, ← endPolynomial_mul,
      endPolynomial_congr hΛ (q := Polynomial.X) fun l hl => ?_, endPolynomial_X]
    rw [eval_mul, eval_mul, hp l hl, eval_X, Real.mul_self_sqrt (Real.sqrt_nonneg _),
      Real.mul_self_sqrt (hpos l hl).le]
  refine ⟨_, ?_, h4⟩
  have h := U.isPositiveEnd_comp_dagger hU (endPolynomial a p) fun S f hf => ?_
  · rwa [hr] at h
  · have := U.isIso_of_isPositiveEnd hU ha
    rw [← cancel_mono a, Limits.zero_comp, ← h4, Category.assoc, ← Category.assoc f, hf,
      Limits.zero_comp]

/-- Square roots are natural. -/
theorem sqrt_natural {Y : C} {s : X ⟶ X} {t : Y ⟶ Y} (hs : U.IsPositiveEnd s)
    (ht : U.IsPositiveEnd t) {g : X ⟶ Y} (h : (s ≫ s) ≫ g = g ≫ t ≫ t) : s ≫ g = g ≫ t := by
  classical
  obtain ⟨Λ, hpos, hΛ⟩ := U.exists_spectrum hU hs
  obtain ⟨M, hpos', hM⟩ := U.exists_spectrum hU ht
  obtain ⟨p, hp⟩ := exists_polynomial_eval ((Λ ∪ M).image fun l => l * l) Real.sqrt
  have key : ∀ {Z : C} (u : Z ⟶ Z) (Γ : Finset ℝ),
      (∀ q : ℝ[X], (∀ l ∈ Γ, q.eval l = 0) → endPolynomial u q = 0) → (∀ l ∈ Γ, 0 < l) →
      Γ ⊆ Λ ∪ M → endPolynomial (u ≫ u) p = u := by
    intro Z u Γ hΓ hΓpos hsub
    have e : ∀ q : ℝ[X], endPolynomial (u ≫ u) q =
        endPolynomial u (q.comp (Polynomial.X * Polynomial.X)) := by
      intro q
      induction q using Polynomial.induction_on with
      | C r => simp [endPolynomial_C]
      | add q q' hq hq' => simp [endPolynomial_add, hq, hq', add_comp]
      | monomial n r ih =>
        rw [pow_succ, ← mul_assoc]
        generalize Polynomial.C r * Polynomial.X ^ n = q' at ih ⊢
        rw [endPolynomial_mul, mul_comp, X_comp,
          endPolynomial_mul u _ (Polynomial.X * Polynomial.X), ih, endPolynomial_mul,
          endPolynomial_X, endPolynomial_X]
    rw [e, endPolynomial_congr hΓ (q := Polynomial.X) fun l hl => ?_, endPolynomial_X]
    rw [eval_comp, eval_mul, eval_X, hp _ (Finset.mem_image.2 ⟨l, hsub hl, rfl⟩),
      Real.sqrt_mul_self (hΓpos l hl).le]
  conv_lhs => rw [← key s Λ hΛ hpos Finset.subset_union_left]
  conv_rhs => rw [← key t M hM hpos' Finset.subset_union_right]
  exact endPolynomial_natural _ h p

/-- A product of two commuting positive endomorphisms is positive. -/
theorem isPositiveEnd_comp {b : X ⟶ X} (ha : U.IsPositiveEnd a) (hb : U.IsPositiveEnd b)
    (h : a ≫ b = b ≫ a) : U.IsPositiveEnd (a ≫ b) := by
  obtain ⟨s, hs, rfl⟩ := U.exists_sqrt hU ha
  obtain ⟨t, ht, rfl⟩ := U.exists_sqrt hU hb
  have hsb : s ≫ t ≫ t = (t ≫ t) ≫ s := U.sqrt_natural hU hs hs h
  have := U.isIso_of_isPositiveEnd hU hs
  have := U.isIso_of_isPositiveEnd hU ht
  have h' := U.isPositiveEnd_comp_dagger hU (s ≫ t) fun S f hf => by
    rwa [← Category.assoc, ← Limits.zero_comp (f := t), cancel_mono, ← Limits.zero_comp (f := s),
      cancel_mono] at hf
  rw [U.dagger_comp, ht.1, hs.1] at h'
  convert h' using 1
  simp only [Category.assoc] at hsb ⊢
  rw [hsb]

/-- Conjugating by an isomorphism's dagger keeps positivity. -/
theorem isPositiveEnd_conj {Y : C} {b : Y ⟶ Y} (hb : U.IsPositiveEnd b) (r : X ⟶ Y) [Mono r] :
    U.IsPositiveEnd (r ≫ b ≫ U.dagger r) := by
  obtain ⟨t, ht, rfl⟩ := U.exists_sqrt hU hb
  have := U.isIso_of_isPositiveEnd hU ht
  have h := U.isPositiveEnd_comp_dagger hU (r ≫ t) fun S f hf => by
    rw [← Category.assoc, ← Limits.zero_comp (f := t), cancel_mono] at hf
    rwa [← Limits.zero_comp (f := r), cancel_mono] at hf
  rw [U.dagger_comp, ht.1] at h
  simpa using h

/-- An isomorphism is a unitary followed by a positive endomorphism. -/
theorem exists_polar {Y : C} (x : X ⟶ Y) [IsIso x] :
    ∃ (w : X ⟶ Y) (p : Y ⟶ Y), U.IsUnitaryHom w ∧ U.IsPositiveEnd p ∧ w ≫ p = x := by
  have hd : U.dagger (inv x) ≫ U.dagger x = 𝟙 _ := by
    rw [← U.dagger_comp, IsIso.hom_inv_id, U.dagger_id']
  have hd' : U.dagger x ≫ U.dagger (inv x) = 𝟙 _ := by
    rw [← U.dagger_comp, IsIso.inv_hom_id, U.dagger_id']
  have : IsIso (U.dagger x) := ⟨⟨U.dagger (inv x), hd', hd⟩⟩
  obtain ⟨p, hp, hpp⟩ := U.exists_sqrt hU (U.isPositiveEnd_comp_dagger hU (U.dagger x)
    fun S f hf => by rwa [← Limits.zero_comp (f := U.dagger x), cancel_mono] at hf)
  rw [U.dagger_dagger] at hpp
  have := U.isIso_of_isPositiveEnd hU hp
  have hq : U.dagger (inv p) = inv p := by
    refine IsIso.eq_inv_of_hom_inv_id ?_
    have e := U.dagger_comp (inv p) p
    rw [IsIso.inv_hom_id, U.dagger_id', hp.1] at e
    exact e.symm
  refine ⟨x ≫ inv p, p, ⟨?_, ?_⟩, hp, by simp⟩
  · have h2 : U.dagger (x ≫ inv p) ≫ x ≫ inv p = 𝟙 Y := by
      rw [U.dagger_comp, hq, Category.assoc, ← Category.assoc (U.dagger x), ← hpp]
      simp
    rw [← cancel_mono (x ≫ inv p), Category.assoc, h2, Category.comp_id, Category.id_comp]
  · rw [U.dagger_comp, hq, Category.assoc, ← Category.assoc (U.dagger x), ← hpp]
    simp

/-- The polar decomposition is natural. -/
theorem polar_natural {Y X' Y' : C} {w : X ⟶ Y} {p : Y ⟶ Y} {w' : X' ⟶ Y'} {p' : Y' ⟶ Y'}
    (hw : U.IsUnitaryHom w) (hp : U.IsPositiveEnd p) (hw' : U.IsUnitaryHom w')
    (hp' : U.IsPositiveEnd p') {g : X ⟶ X'} {h : Y ⟶ Y'}
    (e : (w ≫ p) ≫ h = g ≫ w' ≫ p') (e' : (w' ≫ p') ≫ U.dagger h = U.dagger g ≫ w ≫ p) :
    w ≫ h = g ≫ w' ∧ p ≫ h = h ≫ p' := by
  have e'' : h ≫ p' ≫ U.dagger w' = p ≫ U.dagger w ≫ g := by
    have := congrArg U.dagger e'
    simpa only [U.dagger_comp, U.dagger_dagger, hp.1, hp'.1, Category.assoc] using this
  have hsq : (p ≫ p) ≫ h = h ≫ p' ≫ p' := by
    calc (p ≫ p) ≫ h = (p ≫ (U.dagger w ≫ w) ≫ p) ≫ h := by rw [hw.2, Category.id_comp]
      _ = (p ≫ U.dagger w) ≫ ((w ≫ p) ≫ h) := by simp
      _ = (p ≫ U.dagger w ≫ g) ≫ w' ≫ p' := by rw [e]; simp
      _ = h ≫ p' ≫ (U.dagger w' ≫ w') ≫ p' := by rw [← e'']; simp
      _ = h ≫ p' ≫ p' := by rw [hw'.2, Category.id_comp]
  have hph := U.sqrt_natural hU hp hp' hsq
  refine ⟨?_, hph⟩
  have := U.isIso_of_isPositiveEnd hU hp'
  rw [← cancel_mono p', Category.assoc, ← hph, ← Category.assoc, e, Category.assoc]

/-- The polar decomposition is unique. -/
theorem polar_unique {Y : C} {w w' : X ⟶ Y} {p p' : Y ⟶ Y} (hw : U.IsUnitaryHom w)
    (hp : U.IsPositiveEnd p) (hw' : U.IsUnitaryHom w') (hp' : U.IsPositiveEnd p')
    (e : w ≫ p = w' ≫ p') : w = w' ∧ p = p' := by
  simpa [U.dagger_id'] using U.polar_natural hU hw hp hw' hp' (g := 𝟙 X) (h := 𝟙 Y)
    (by simp [e]) (by simp [e, U.dagger_id'])

omit hU [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [IsFusionCategory ℂ C] in
theorem IsUnitaryHom.comp {U : MonoidalUnitaryStructure C} {Y Z : C} {w : X ⟶ Y} {w' : Y ⟶ Z}
    (hw : U.IsUnitaryHom w) (hw' : U.IsUnitaryHom w') : U.IsUnitaryHom (w ≫ w') := by
  constructor <;> rw [U.dagger_comp, Category.assoc]
  · rw [← Category.assoc w', hw'.1, Category.id_comp, hw.1]
  · rw [← Category.assoc (U.dagger w) w, hw.2, Category.id_comp, hw'.2]

end MonoidalUnitaryStructure

end Canon
