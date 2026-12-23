import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.Mixing.Sum
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.Tensor.Comparison
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.Tensor.Mates
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# The tensor product of two representations

A linear presheaf has the weight `x` if its value at every object of weight `y` has the weight
`x + y`. For two representations, with nilpotent dots on the values, dots on the arguments killed
by polynomials with invertible constant term and a mixing with invertible mates, the sum of the two
actions on linear presheaves is a representation on these presheaves.

## Main definitions

* `Canon.TwoKacMoody.Action.tensorWeight`: the weights of linear presheaves.

## Main statements

* `Canon.TwoKacMoody.Action.IsRepresentation.tensor`: the sum is a representation.
* `Canon.TwoKacMoody.Action.IsRepresentation.tensor_crossings`: so is the sum along the mixed
  crossings of the interchange.
-/

noncomputable section

open CategoryTheory Limits Opposite

namespace Canon.TwoKacMoody.Action

open SignedIndex

universe u v₁ v₂ w₁ w₂ z

variable {k : Type z} [Field k] {C₁ : Type v₁} [Category.{w₁} C₁] [Preadditive C₁]
  [Linear k C₁] {C₂ : Type v₂} [Category.{w₂} C₂] [Preadditive C₂] [Linear k C₂] {I : Type u}
  {X : Type*} [AddCommGroup X]

/-- The weights of linear presheaves: the value at an object of weight `y` has the weight
`x + y`. -/
def tensorWeight (HW₁ : C₁ → X → Prop) (HW₂ : C₂ → X → Prop) (M : LinearPresheaf k C₂ C₁)
    (x : X) : Prop :=
  ∀ (N : C₂) (y : X), HW₂ N y → HW₁ (M.obj.obj (op N)) (x + y)

variable {Ca : GeneralizedCartanMatrix I} {R : GeneralizedRootDatum Ca X}
  {A₁ : Action k C₁ I} {A₂ : Action k C₂ I} {Q : I → I → MvPolynomial (Fin 2) k}
  {HW₁ : C₁ → X → Prop} {HW₂ : C₂ → X → Prop}

/-- The sum of the two actions on linear presheaves of two representations is a representation. -/
theorem IsRepresentation.tensor [HasZeroObject C₁] [HasBinaryBiproducts C₁]
    [∀ P P' : C₁, FiniteDimensional k (P ⟶ P')]
    (h₁ : A₁.IsRepresentation R Q HW₁) (h₂ : A₂.IsRepresentation R Q HW₂)
    (hA : A₁.IsQuiverHecke Q) (hB : A₂.IsQuiverHecke Q)
    (hQ : ∀ i j, MvPolynomial.rename (Equiv.swap 0 1) (Q i j) = Q j i) (hQ0 : ∀ i, Q i i = 0)
    (hweight : ∀ N : C₂, ∃ y, HW₂ N y)
    (hiso : ∀ {P P' : C₁} {x : X}, (P ≅ P') → HW₁ P x → HW₁ P' x)
    (hsum : ∀ {P P' : C₁} {x : X}, HW₁ P x → HW₁ P' x → HW₁ (P ⊞ P') x)
    (hz₁ : ∀ i (P : C₁),
      (A₁.G (pos i)).map (A₁.unitApp i P) ≫ A₁.counitApp i ((A₁.G (pos i)).obj P) = 𝟙 _ ∧
      A₁.unitApp i ((A₁.G (neg i)).obj P) ≫ (A₁.G (neg i)).map (A₁.counitApp i P) = 𝟙 _)
    (hnil : ∀ i (P : C₁), IsNilpotent (End.of ((A₁.dot i).app P)))
    (hann : ∀ i (P : C₂), ∃ ψ : Polynomial k, ψ.Monic ∧ ψ.coeff 0 ≠ 0 ∧
      Polynomial.aeval (End.of ((A₂.dot i).app P)) ψ = 0)
    {Y : MixedCrossings (postAction C₂ A₁) (preAction C₁ A₂)} (hY : IsMixing Q Y)
    (hmate : ∀ i j M, IsIso (Y.mate i j M) ∧ IsIso (Y.symm.mate i j M)) :
    (sum Y).IsRepresentation R Q (tensorWeight HW₁ HW₂) := by
  have hz₂ : ∀ i (P : C₂),
      (A₂.G (pos i)).map (A₂.unitApp i P) ≫ A₂.counitApp i ((A₂.G (pos i)).obj P) = 𝟙 _ ∧
      A₂.unitApp i ((A₂.G (neg i)).obj P) ≫ (A₂.G (neg i)).map (A₂.counitApp i P) = 𝟙 _ :=
    fun i P => ⟨h₂.zigzag_pos i (hweight P).choose_spec, h₂.zigzag_neg i (hweight P).choose_spec⟩
  have hA' := hA.postAction (C₂ := C₂)
  have hB' := hB.preAction (C₁ := C₁) hQ
  have T := sumBlocks Y
  have hS := T.isQuiverHecke hY hA' hB' hQ hQ0
  have : HasFiniteProducts (LinearPresheaf k C₂ C₁) :=
    hasFiniteProducts_of_has_binary_and_terminal
  have : HasFiniteBiproducts (LinearPresheaf k C₂ C₁) :=
    HasFiniteBiproducts.of_hasFiniteProducts
  refine
    { map_weight := fun s {M x} hM N y hN => ?_
      zigzag_pos := fun i {M _} _ => T.zigzag_pos i M
        (postAction_zigzag_pos C₂ i (fun P => (hz₁ i P).1) M)
        (preAction_zigzag_pos C₁ i (fun P => (hz₂ i P).1) M)
      zigzag_neg := fun i {M _} _ => T.zigzag_neg i M
        (postAction_zigzag_neg C₂ i (fun P => (hz₁ i P).2) M)
        (preAction_zigzag_neg C₁ i (fun P => (hz₂ i P).2) M)
      nilHecke_left := fun i {M _} _ => hS.nilHecke_left i M
      nilHecke_right := fun i {M _} _ => hS.nilHecke_right i M
      dotSlide_left := fun i j h {M _} _ => hS.dotSlide_left i j h M
      dotSlide_right := fun i j h {M _} _ => hS.dotSlide_right i j h M
      cross_square := fun i j {M _} _ => hS.cross_square i j M
      braid := fun i j l h {M _} _ => hS.braid i j l h M
      braid_difference := fun i j h {M _} _ => hS.braid_difference i j h M
      isIso_sigma := fun i j h {M x} hM =>
        T.isIso_sigma i j M h ?_ ?_ (hmate i j M).1 (hmate i j M).2
      exists_inverse := fun i {M x} hM => ?_ }
  · -- weights
    have := preservesBinaryBiproducts_of_preservesBiproducts (LinearPresheaf.eval k C₂ C₁ N)
    refine hiso (Functor.mapBiprod (LinearPresheaf.eval k C₂ C₁ N)
      (((postAction C₂ A₁).G s).obj M) (((preAction C₁ A₂).G s).obj M)).symm (hsum ?_ ?_)
    · show HW₁ ((A₁.G s).obj (M.obj.obj (op N))) _
      rw [add_right_comm]
      exact h₁.map_weight s (hM N y hN)
    · show HW₁ (M.obj.obj (op ((A₂.G s).obj N))) _
      rw [add_assoc, add_comm _ y]
      exact hM _ _ (h₂.map_weight s hN)
  · refine LinearPresheaf.isIso_of_app _ fun N => ?_
    obtain ⟨y, hy⟩ := hweight N
    exact h₁.isIso_sigma i j h (hM N y hy)
  · refine LinearPresheaf.isIso_of_app _ fun N => ?_
    obtain ⟨y, hy⟩ := hweight N
    have := h₂.isIso_sigma i j h hy
    show IsIso (((preAction C₁ A₂).sigma i j M).hom.app (op N))
    rw [preAction_sigma_app, KLR.crossSign_of_ne h.symm, one_smul]
    have : IsIso (A₂.sigma i j N).op := isIso_op _
    exact Functor.map_isIso M.obj _
  · refine exists_isInverse_of_map_bijective (fun N => LinearPresheaf.eval k C₂ C₁ N)
      (fun f h => LinearPresheaf.isIso_of_app f h) fun N W => ?_
    obtain ⟨y, hy⟩ := hweight N
    obtain ⟨e₁, he₁⟩ := h₁.exists_inverse i (hM N y hy)
    obtain ⟨e₂, he₂⟩ := h₂.exists_inverse i hy
    have hn : R.coroot i x = R.coroot i (x + y) + -R.coroot i y := by
      rw [map_add, add_neg_cancel_right]
    rw [hn]
    exact bijective_comparisonMap_tensor M N i hY T hA hB hQ (hnil i) (hann i) (hmate i i M).1
      (hmate i i M).2 he₁ he₂ W

/-- A dot killed by a polynomial with invertible constant term is invertible. -/
lemma isIso_of_aeval_eq_zero {P : C₂} {f : P ⟶ P} {ψ : Polynomial k} (h₀ : ψ.coeff 0 ≠ 0)
    (h : Polynomial.aeval (End.of f) ψ = 0) : IsIso f := by
  refine (isUnit_iff_isIso (End.of f)).1 ?_
  rw [← Polynomial.X_mul_divX_add ψ, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
    ← neg_eq_iff_add_eq_zero] at h
  have hu : IsUnit (End.of f * Polynomial.aeval (End.of f) ψ.divX) :=
    IsUnit.neg_iff _ |>.1 (h ▸ (isUnit_iff_ne_zero.2 h₀).map _)
  have hc : Commute (End.of f) (Polynomial.aeval (End.of f) ψ.divX) := by
    simpa using (Commute.all Polynomial.X ψ.divX).map (Polynomial.aeval (End.of f))
  exact (hc.isUnit_mul_iff.1 hu).1

/-- The sum along the mixed crossings of the interchange of two representations is a
representation. -/
theorem IsRepresentation.tensor_crossings [HasZeroObject C₁] [HasBinaryBiproducts C₁]
    [∀ P P' : C₁, FiniteDimensional k (P ⟶ P')]
    (h₁ : A₁.IsRepresentation R Q HW₁) (h₂ : A₂.IsRepresentation R Q HW₂)
    (hA : A₁.IsQuiverHecke Q) (hB : A₂.IsQuiverHecke Q)
    (hQ : ∀ i j, MvPolynomial.rename (Equiv.swap 0 1) (Q i j) = Q j i) (hQ0 : ∀ i, Q i i = 0)
    (hQlead : ∀ i j, j ≠ i → ∃ n, IsUnit (MvPolynomial.coeff (Finsupp.single 1 n) (Q j i)) ∧
      ∀ m ∈ (Q j i).support, m 0 = 0 → m = Finsupp.single 1 n)
    (hweight : ∀ N : C₂, ∃ y, HW₂ N y)
    (hiso : ∀ {P P' : C₁} {x : X}, (P ≅ P') → HW₁ P x → HW₁ P' x)
    (hsum : ∀ {P P' : C₁} {x : X}, HW₁ P x → HW₁ P' x → HW₁ (P ⊞ P') x)
    (hz₁ : ∀ i (P : C₁),
      (A₁.G (pos i)).map (A₁.unitApp i P) ≫ A₁.counitApp i ((A₁.G (pos i)).obj P) = 𝟙 _ ∧
      A₁.unitApp i ((A₁.G (neg i)).obj P) ≫ (A₁.G (neg i)).map (A₁.counitApp i P) = 𝟙 _)
    (hnil : ∀ i (P : C₁), IsNilpotent (End.of ((A₁.dot i).app P)))
    (hann : ∀ i (P : C₂), ∃ ψ : Polynomial k, ψ.Monic ∧ ψ.coeff 0 ≠ 0 ∧
      Polynomial.aeval (End.of ((A₂.dot i).app P)) ψ = 0)
    (hd : ∀ i M, IsIso (MixedCrossings.dotSub (postAction C₂ A₁) (preAction C₁ A₂) i M)) :
    (sum ((interchange A₁ A₂).crossings Q hd)).IsRepresentation R Q (tensorWeight HW₁ HW₂) := by
  have hu : ∀ i (P : C₂), IsIso ((A₂.dot i).app P) := fun i P =>
    isIso_of_aeval_eq_zero (hann i P).choose_spec.2.1 (hann i P).choose_spec.2.2
  exact h₁.tensor h₂ hA hB hQ hQ0 hweight hiso hsum hz₁ hnil hann
    ((interchange A₁ A₂).isMixing_crossings hd (hA.postAction (C₂ := C₂))
      (hB.preAction (C₁ := C₁) hQ) hQ)
    fun i j M =>
      ⟨isIso_mate hd i j M fun N => h₂.zigzag_neg j (hweight N).choose_spec,
        isIso_symm_mate hnil hu hd i j M (hQlead i j) (fun N => (hz₁ j N).1)
          fun N => (hz₁ j N).2⟩

end Canon.TwoKacMoody.Action

end
