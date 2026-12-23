import Canon.Lemmas.TensorCat.VecG.CStarPositive
import Canon.TensorCat.CStarPositive
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UnitInterval
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Models for C*-categories

* `TensorCat.OneObject A`: the category with one object whose endomorphisms are the elements of
  a `ℂ`-algebra `A` with an involution, composed by multiplication, with the involution as
  dagger.
* `TensorCat.RealPoly`: the complex polynomials with coefficientwise conjugation.  Their supremum
  norm on the unit interval has the C*-identity, and no norm makes them a Banach algebra.
* `TensorCat.EvenDim`: the vector spaces of even dimension, with matrices and the conjugate
  transpose: a dagger category with finite biproducts and no object with scalar endomorphisms.
-/

universe u

open CategoryTheory CategoryTheory.Limits

namespace TensorCat

/-! ### One object -/

/-- The category with one object whose endomorphisms are the elements of `A`. -/
structure OneObject (A : Type u) where

namespace OneObject

variable {A : Type u} [Ring A] [Algebra ℂ A]

/-- Endomorphisms are elements of `A`; `f` followed by `g` is the product `g * f`. -/
instance : Category (OneObject A) where
  Hom _ _ := A
  id _ := (1 : A)
  comp f g := g * f
  id_comp f := @mul_one A _ f
  comp_id f := @one_mul A _ f
  assoc f g h := (@mul_assoc A _ h g f).symm

instance : Preadditive (OneObject A) where
  homGroup _ _ := inferInstanceAs (AddCommGroup A)
  add_comp _ _ _ f f' g := @mul_add A _ _ _ g f f'
  comp_add _ _ _ f g g' := @add_mul A _ _ _ g g' f

instance : Linear ℂ (OneObject A) where
  homModule _ _ := inferInstanceAs (Module ℂ A)
  smul_comp _ _ _ r f g := @mul_smul_comm ℂ A _ _ _ r g f
  comp_smul _ _ _ f r g := @smul_mul_assoc ℂ A _ _ _ r g f

/-- An element as a morphism. -/
def ofElem (X Y : OneObject A) (a : A) : X ⟶ Y := a

/-- A morphism as an element. -/
def toElem {X Y : OneObject A} (f : X ⟶ Y) : A := f

variable [StarRing A] [StarModule ℂ A]

/-- The involution of `A` is the dagger. -/
instance : DaggerCategory (OneObject A) where
  dagger :=
    { toFun := fun a : A => star a
      map_add' := fun a b : A => star_add a b
      map_smul' := fun r (a : A) => star_smul r a }
  dagger_comp f g := @star_mul A _ _ g f
  dagger_dagger f := @star_star A _ f

/-- With one object every `f† ∘ f` is of the form `g† ∘ g` already. -/
theorem isCStarPositive : IsCStarPositive (OneObject A) := fun _ _ f => ⟨f, rfl⟩

omit [Algebra ℂ A] [StarRing A] [StarModule ℂ A] in
/-- One object with a non-trivial algebra of endomorphisms has no finite biproducts: it is not a
zero object. -/
theorem not_hasFiniteBiproducts [Nontrivial A] : ¬ HasFiniteBiproducts (OneObject A) := by
  intro h
  obtain ⟨Z, hZ⟩ := HasZeroObject.zero (C := OneObject A)
  exact one_ne_zero (α := A) (hZ.eq_of_src (𝟙 Z) 0)

end OneObject

/-! ### Polynomials -/

/-- The polynomials with complex coefficients, to carry coefficientwise conjugation. -/
def RealPoly : Type := Polynomial ℂ

namespace RealPoly

noncomputable instance : CommRing RealPoly := inferInstanceAs (CommRing (Polynomial ℂ))

noncomputable instance : Algebra ℂ RealPoly := inferInstanceAs (Algebra ℂ (Polynomial ℂ))

/-- A polynomial as an element of the model. -/
def of (p : Polynomial ℂ) : RealPoly := p

/-- An element of the model as a polynomial. -/
def val (p : RealPoly) : Polynomial ℂ := p

/-- The star conjugates the coefficients. -/
noncomputable instance : StarRing RealPoly where
  star p := of ((val p).map (starRingEnd ℂ))
  star_involutive p := by
    change ((val p).map (starRingEnd ℂ)).map (starRingEnd ℂ) = val p
    rw [Polynomial.map_map]
    simp
  star_mul p q := by
    change (val p * val q).map (starRingEnd ℂ) = _ * _
    rw [Polynomial.map_mul, mul_comm]
    rfl
  star_add p q := Polynomial.map_add (starRingEnd ℂ)

instance : StarModule ℂ RealPoly :=
  ⟨fun r p => by
    change (r • val p).map (starRingEnd ℂ) = starRingEnd ℂ r • (val p).map (starRingEnd ℂ)
    rw [Polynomial.smul_eq_C_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.smul_eq_C_mul]⟩

/-- The inclusion of the unit interval in the complex numbers. -/
def coord : C(unitInterval, ℂ) := ⟨fun t => ((t : ℝ) : ℂ), by fun_prop⟩

/-- A polynomial as a function on the unit interval. -/
noncomputable def eval : RealPoly →ₐ[ℂ] C(unitInterval, ℂ) :=
  Polynomial.aeval coord

/-- The value of a polynomial at a point of the unit interval. -/
theorem eval_apply (p : RealPoly) (t : unitInterval) :
    eval p t = (val p).eval ((t : ℝ) : ℂ) :=
  Polynomial.aeval_continuousMap_apply _ _ _

/-- Evaluation on the unit interval commutes with the stars. -/
theorem eval_star (p : RealPoly) : eval (star p) = star (eval p) := by
  ext t
  rw [eval_apply, ContinuousMap.star_apply, eval_apply]
  change ((val p).map (starRingEnd ℂ)).eval ((t : ℝ) : ℂ) = starRingEnd ℂ _
  conv_lhs => rw [← Complex.conj_ofReal, Polynomial.eval_map_apply]

/-- A polynomial that vanishes on the unit interval is zero. -/
theorem eval_injective : Function.Injective eval := by
  refine (injective_iff_map_eq_zero _).2 fun p hp => Polynomial.eq_zero_of_infinite_isRoot _ ?_
  refine Set.Infinite.mono (s := (fun t : ℝ => (t : ℂ)) '' Set.Icc 0 1) ?_
    ((Set.Icc_infinite zero_lt_one).image Complex.ofReal_injective.injOn)
  rintro z ⟨t, ht, rfl⟩
  exact (eval_apply p ⟨t, ht⟩).symm.trans (by rw [hp]; rfl)

/-- The supremum norm on the unit interval is a C*-norm on the category of one object with the
polynomials as endomorphisms. -/
theorem exists_cstarSeminorm :
    ∃ N : ∀ X Y : OneObject RealPoly, Seminorm ℂ (X ⟶ Y),
      (∀ (X Y : OneObject RealPoly) (f : X ⟶ Y), N X Y f = 0 → f = 0) ∧
        (∀ (X Y Z : OneObject RealPoly) (f : X ⟶ Y) (g : Y ⟶ Z),
          N X Z (f ≫ g) ≤ N X Y f * N Y Z g) ∧
        ∀ (X Y : OneObject RealPoly) (f : X ⟶ Y),
          N X X (f ≫ DaggerCategory.dagger f) = N X Y f ^ 2 := by
  let N : Seminorm ℂ RealPoly := (normSeminorm ℂ C(unitInterval, ℂ)).comp eval.toLinearMap
  refine ⟨fun _ _ => N, fun X Y f hf => eval_injective ?_, fun X Y Z f g => ?_, fun X Y f => ?_⟩
  · exact (norm_eq_zero.1 hf).trans (map_zero eval).symm
  · change ‖eval (OneObject.toElem g * OneObject.toElem f)‖ ≤ _
    rw [map_mul, mul_comm]
    exact norm_mul_le _ _
  · change ‖eval (star (OneObject.toElem f) * OneObject.toElem f)‖ =
      ‖eval (OneObject.toElem f)‖ ^ 2
    rw [map_mul, eval_star, sq]
    exact CStarRing.norm_star_mul_self

/-- No norm makes the polynomials a Banach algebra: the geometric series of a small multiple of
the variable has no sum. -/
theorem not_complete_of_submultiplicative (N : Seminorm ℂ RealPoly)
    (hdef : ∀ p, N p = 0 → p = 0) (hmul : ∀ p q, N (p * q) ≤ N p * N q)
    (hcomplete : ∀ u : ℕ → RealPoly, (∀ ε > 0, ∃ n, ∀ p ≥ n, ∀ q ≥ n, N (u p - u q) < ε) →
      ∃ f, Filter.Tendsto (fun n => N (u n - f)) Filter.atTop (nhds 0)) : False := by
  have hx : of Polynomial.X ≠ 0 := Polynomial.X_ne_zero
  have hNx : 0 < N (of Polynomial.X) :=
    (apply_nonneg N _).lt_of_ne' fun h => hx (hdef _ h)
  let c : ℝ := 1 / (2 * N (of Polynomial.X))
  have hc : 0 < c := by positivity
  let a : RealPoly := (c : ℂ) • of Polynomial.X
  have ha : N a = 1 / 2 := by
    simp only [a, map_smul_eq_mul, Complex.norm_real, Real.norm_of_nonneg hc.le, c]
    field_simp
  have hpow : ∀ i : ℕ, N (a ^ (i + 1)) ≤ (1 / 2) ^ (i + 1) := by
    intro i
    induction i with
    | zero => simp [ha]
    | succ i ih =>
      rw [pow_succ]
      refine (hmul _ _).trans ?_
      rw [ha, pow_succ (1 / 2 : ℝ) (i + 1)]
      exact mul_le_mul_of_nonneg_right ih (by norm_num)
  let u : ℕ → RealPoly := fun n => ∑ i ∈ Finset.range n, a ^ (i + 1)
  have hdist : ∀ n d, N (u (n + d) - u n) ≤ (1 / 2) ^ n := by
    intro n d
    simp only [u, Finset.sum_range_add, add_sub_cancel_left]
    refine (Finset.le_sum_of_subadditive N (map_zero N).le (map_add_le_add N) _ _).trans ?_
    calc ∑ i ∈ Finset.range d, N (a ^ (n + i + 1))
        ≤ ∑ i ∈ Finset.range d, (1 / 2 : ℝ) ^ (n + i + 1) :=
          Finset.sum_le_sum fun i _ => hpow _
      _ = (1 / 2 : ℝ) ^ n * (1 / 2 * ∑ i ∈ Finset.range d, (1 / 2 : ℝ) ^ i) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ (1 / 2 : ℝ) ^ n * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          linarith [sum_geometric_two_le d]
      _ = _ := mul_one _
  obtain ⟨f, hf⟩ := hcomplete u fun ε hε => by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
    refine ⟨n + 2, fun p hp q hq => ?_⟩
    wlog hqp : q ≤ p generalizing p q
    · rw [← neg_sub, map_neg_eq_map]
      exact this q hq p hp (le_of_not_ge hqp)
    obtain ⟨d, rfl⟩ := Nat.le.dest hqp
    exact (hdist q d).trans_lt
      ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (by lia : n ≤ q)).trans_lt hn)
  have hu : ∀ n, (1 - a) * u n = a - a ^ (n + 1) := by
    intro n
    induction n with
    | zero => simp [u]
    | succ n ih =>
      simp only [u, Finset.sum_range_succ, mul_add] at ih ⊢
      rw [ih]
      ring
  have hlim : (1 - a) * f = a := by
    refine sub_eq_zero.1 (hdef _ (le_antisymm ?_ (apply_nonneg N _)))
    have htend : Filter.Tendsto (fun n => N (1 - a) * N (u n - f) + (1 / 2 : ℝ) ^ (n + 1))
        Filter.atTop (nhds 0) := by
      simpa using (hf.const_mul (N (1 - a))).add
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num)).comp (Filter.tendsto_add_atTop_nat 1))
    refine ge_of_tendsto' htend fun n => ?_
    have e : (1 - a) * f - a = -((1 - a) * (u n - f) + a ^ (n + 1)) := by
      rw [mul_sub, hu]
      ring
    rw [e, map_neg_eq_map]
    exact (map_add_le_add N _ _).trans (add_le_add (hmul _ _) (hpow n))
  -- comparison of degrees
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  have h1 : (1 - Polynomial.C (c : ℂ) * Polynomial.X) * val f =
      Polynomial.C (c : ℂ) * Polynomial.X := by
    rw [← Polynomial.smul_eq_C_mul]
    exact hlim
  have h2 := congrArg (Polynomial.eval ((c : ℂ)⁻¹)) h1
  simp [hc0] at h2

end RealPoly

/-! ### Even dimensions -/

/-- The matrix model of the finite-dimensional vector spaces: `Vec_G` for the trivial group. -/
abbrev PlainVec : Type 1 :=
  VecG ℂ (1 : groupCohomology.mulCocycles₃ PUnit.{1} ℂˣ)

/-- The vector spaces of even dimension. -/
structure EvenDim : Type 1 where
  /-- The vector space. -/
  space : PlainVec
  /-- Its dimension is even. -/
  even : Even (Fintype.card space.ι)

namespace EvenDim

instance : Category.{0} EvenDim where
  Hom X Y := X.space ⟶ Y.space
  id X := 𝟙 X.space
  comp f g := CategoryStruct.comp (obj := PlainVec) f g
  id_comp f := Category.id_comp (obj := PlainVec) f
  comp_id f := Category.comp_id (obj := PlainVec) f
  assoc f g h := Category.assoc (obj := PlainVec) f g h

instance : Preadditive EvenDim where
  homGroup X Y := inferInstanceAs (AddCommGroup (X.space ⟶ Y.space))
  add_comp _ _ _ f f' g := Preadditive.add_comp (C := PlainVec) _ _ _ f f' g
  comp_add _ _ _ f g g' := Preadditive.comp_add (C := PlainVec) _ _ _ f g g'

instance : Linear ℂ EvenDim where
  homModule X Y := inferInstanceAs (Module ℂ (X.space ⟶ Y.space))
  smul_comp _ _ _ r f g := Linear.smul_comp (C := PlainVec) _ _ _ r f g
  comp_smul _ _ _ f r g := Linear.comp_smul (C := PlainVec) _ _ _ f r g

/-- The conjugate transpose. -/
noncomputable instance : DaggerCategory EvenDim where
  dagger {X Y} := DaggerCategory.dagger (C := PlainVec) (X := X.space) (Y := Y.space)
  dagger_comp f g := DaggerCategory.dagger_comp (C := PlainVec) f g
  dagger_dagger f := DaggerCategory.dagger_dagger (C := PlainVec) f

/-- The conjugate transpose on spaces of even dimension is C*-positive. -/
theorem isCStarPositive : IsCStarPositive EvenDim := fun X Y f =>
  VecG.isCStarPositive (1 : groupCohomology.mulCocycles₃ PUnit.{1} ℂˣ)
    (X := X.space) (Y := Y.space) f

/-- Sums of spaces of even dimension have even dimension. -/
instance : HasFiniteBiproducts EvenDim where
  out n := ⟨fun F => HasBiproduct.mk
    (let S : EvenDim := ⟨VecG.sigmaObj fun j => (F j).space, by
        rw [Fintype.card_sigma]
        exact Finset.even_sum _ fun j _ => (F j).even⟩
     let b : Bicone F :=
      { pt := S
        π := fun j => VecG.sigmaπ (fun j => (F j).space) j
        ι := fun j => VecG.sigmaι (fun j => (F j).space) j
        ι_π := fun j j' => by
          by_cases h : j = j'
          · subst h
            rw [dif_pos rfl, eqToHom_refl]
            exact VecG.sigmaι_sigmaπ_self _ j
          · rw [dif_neg h]
            exact VecG.sigmaι_sigmaπ_of_ne _ h }
     ⟨b, isBilimitOfTotal b (VecG.sigma_total fun j => (F j).space)⟩)⟩

/-- No object of even dimension has exactly the scalars as endomorphisms. -/
theorem not_bijective_algebraMap_end (X : EvenDim) :
    ¬ Function.Bijective (algebraMap ℂ (End X)) := by
  classical
  intro h
  obtain ⟨m, hm⟩ := X.even
  rcases Nat.eq_zero_or_pos (Fintype.card X.space.ι) with h0 | h0
  · have : IsEmpty X.space.ι := Fintype.card_eq_zero_iff.1 h0
    refine one_ne_zero (h.1 (a₁ := (1 : ℂ)) (a₂ := 0) ?_)
    exact VecG.hom_ext (X := X.space) (Y := X.space) fun i => isEmptyElim i
  · obtain ⟨i, j, hij⟩ := Fintype.exists_pair_of_one_lt_card
      (show 1 < Fintype.card X.space.ι by lia)
    let p : X.space ⟶ X.space :=
      VecG.ofMat (Matrix.diagonal fun l => if l = i then 1 else 0)
        (fun _ _ hd => absurd (Subsingleton.elim _ _) hd)
    obtain ⟨t, ht⟩ := h.2 (show X ⟶ X from p)
    have hii := congrArg (fun f : X.space ⟶ X.space => VecG.mat f i i) ht
    have hjj := congrArg (fun f : X.space ⟶ X.space => VecG.mat f j j) ht
    change VecG.mat (t • 𝟙 X.space) i i = Matrix.diagonal (fun l => if l = i then 1 else 0) i i at hii
    change VecG.mat (t • 𝟙 X.space) j j = Matrix.diagonal (fun l => if l = i then 1 else 0) j j at hjj
    simp [VecG.mat_smul_apply, hij.symm] at hii hjj
    exact one_ne_zero (hii.symm.trans hjj)

end EvenDim

end TensorCat
