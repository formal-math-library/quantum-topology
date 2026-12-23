import Canon.Other.Proofs.Category.BraidRepresentation
import Canon.Other.Proofs.Lemmas.Algebra.Antisymmetrizer
import Canon.Other.Proofs.Lemmas.Algebra.IntegralBinomial
import Canon.Other.Proofs.Lemmas.Category.Modular.Balancing
import Canon.Other.Proofs.Lemmas.Category.Modular.Characters
import Canon.Other.Proofs.Lemmas.Category.MuegerCentre.Basic
import Canon.Other.Proofs.Lemmas.Category.Ribbon.PartialTrace
import Canon.Other.Proofs.Lemmas.Category.Strand
import Mathlib.CategoryTheory.Idempotents.Basic

/-!
# Objects with trivial self-monodromy have integer dimensions

In a ribbon fusion category over a field of characteristic zero a simple object `X` that
centralizes itself, in particular a simple transparent object, has as dimension an integer. Its
twist is a sign and its braiding gives antisymmetrizers on the tensor powers, whose traces are the
falling and rising factorials of the dimension; divided by factorials they are dimensions of
direct summands, so algebraic integers.
-/

open CategoryTheory MonoidalCategory Limits Finset

namespace Canon

universe w v u

section Braiding

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The braidings of adjacent factors are involutions when the object centralizes itself. -/
theorem Centralizes.tensorPowBraiding_mul_self {X : C} (h : Centralizes X X) :
    ∀ n i : ℕ, tensorPowBraiding X n i * tensorPowBraiding X n i = 1
  | 0, _ => mul_one _
  | 1, 0 => mul_one _
  | n + 2, 0 => by
    ext
    show (tensorPowBraiding X (n + 2) 0).hom ≫ (tensorPowBraiding X (n + 2) 0).hom = 𝟙 _
    have h' : (β_ X X).hom ≫ (β_ X X).hom = 𝟙 _ := h
    simp [tensorPowBraiding, headBraiding, ← comp_whiskerRight_assoc, h']
  | n + 1, i + 1 => by
    have := congrArg ((tensorLeft X).mapAut _) (h.tensorPowBraiding_mul_self n i)
    simp only [map_mul, map_one] at this
    exact this

variable [Preadditive C] [MonoidalPreadditive C]

/-- Tensoring with `X` on the left, as a ring homomorphism between endomorphism rings of tensor
powers. -/
def tensorPowEndHom (X : C) (n : ℕ) : End (tensorPow X n) →+* End (tensorPow X (n + 1)) where
  toFun f := X ◁ f
  map_one' := whiskerLeft_id _ _
  map_mul' _ _ := whiskerLeft_comp _ _ _
  map_zero' := MonoidalPreadditive.whiskerLeft_zero
  map_add' _ _ := MonoidalPreadditive.whiskerLeft_add _ _

variable {k : Type w} [Field k] [Linear k C] [MonoidalLinear k C]

/-- A multiple of the braiding of two adjacent factors, as an endomorphism. -/
def signedBraiding (u : k) (X : C) (n i : ℕ) : End (tensorPow X n) :=
  u • (tensorPowBraiding X n i).hom

/-- Tensoring on the left shifts the position of a signed braiding. -/
theorem signedBraiding_succ (u : k) (X : C) (n i : ℕ) :
    signedBraiding u X (n + 1) (i + 1) = tensorPowEndHom X n (signedBraiding u X n i) :=
  (MonoidalLinear.whiskerLeft_smul X u (tensorPowBraiding X n i).hom).symm

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- With a sign, the braidings of a self-centralizing object satisfy the relations of adjacent
transpositions. -/
theorem Centralizes.relations_signedBraiding {X : C} (h : Centralizes X X) {u : k}
    (hu : u * u = 1) (n : ℕ) :
    Antisymmetrizer.Relations (signedBraiding u X n) (n - 1) where
  mul_self i _ := by
    have h1 : (tensorPowBraiding X n i).hom ≫ (tensorPowBraiding X n i).hom = 𝟙 _ :=
      congrArg Iso.hom (h.tensorPowBraiding_mul_self n i)
    show (u • (tensorPowBraiding X n i).hom) ≫ (u • (tensorPowBraiding X n i).hom) = 𝟙 _
    rw [Linear.smul_comp, Linear.comp_smul, smul_smul, hu, one_smul, h1]
  braid i hi := by
    have h1 := congrArg Iso.hom (tensorPowBraiding_braid X (n := n) (i := i) (by omega))
    show (u • _) ≫ (u • _) ≫ (u • _) = (u • _) ≫ (u • _) ≫ (u • _)
    simp only [Linear.smul_comp, Linear.comp_smul, smul_smul]
    exact congrArg (fun f : tensorPow X n ⟶ tensorPow X n => (u * u * u) • f) h1
  comm i j hij hj := by
    have h1 := congrArg Iso.hom
      (tensorPowBraiding_comm X (n := n) (i := i) (j := j) hij (by omega))
    show (u • _) ≫ (u • _) = (u • _) ≫ (u • _)
    simp only [Linear.smul_comp, Linear.comp_smul, smul_smul]
    exact congrArg (fun f : tensorPow X n ⟶ tensorPow X n => (u * u) • f) h1

end Braiding

section Fusion

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsFusionCategory k C]

/-- The twist of a simple object that centralizes itself is a sign. -/
theorem Centralizes.twistScalar_mul_self {X : C} [Simple X] (h : Centralizes X X) :
    twistScalar k X * twistScalar k X = 1 := by
  have hn := RibbonCategory.twist_naturality (ExactPairing.coevaluation X (Xᘁ : C))
  have hm : (β_ X (Xᘁ : C)).hom ≫ (β_ (Xᘁ : C) X).hom = 𝟙 _ := h.exactPairing X (Xᘁ : C)
  rw [RibbonCategory.twist_tensorUnit, Iso.refl_hom, Category.id_comp,
    RibbonCategory.twist_tensor, reassoc_of% hm, RibbonCategory.twist_rightDual,
    twist_eq_smul (k := k) X, rightAdjointMate_smul, rightAdjointMate_id] at hn
  have hη : ExactPairing.coevaluation X (Xᘁ : C) ≠ 0 := fun h0 => id_nonzero X <| by
    have := ExactPairing.evaluation_coevaluation X (Xᘁ : C)
    rw [h0, MonoidalPreadditive.zero_whiskerRight, zero_comp] at this
    rw [← cancel_mono (ρ_ X).inv, ← cancel_epi (λ_ X).hom, zero_comp, comp_zero, this,
      Category.id_comp]
  have h2 : (twistScalar k X * twistScalar k X) • ExactPairing.coevaluation X (Xᘁ : C) =
      (1 : k) • ExactPairing.coevaluation X (Xᘁ : C) := by
    rw [one_smul]
    conv_rhs => rw [← hn]
    simp [tensorHom_def, smul_smul]
  exact smul_left_injective k hη h2

omit [IsAlgClosed k] in
/-- The trace of `X ⊗ g` is the dimension of `X` times that of `g`. -/
theorem endScalar_catTrace_whiskerLeft (X : C) {A : C} (g : A ⟶ A) :
    endScalar k (catTrace (X ◁ g)) = qdim k X * endScalar k (catTrace g) := by
  have hc : X ◁ catTrace g = (ρ_ X).hom ≫ (λ_ X).inv ≫ catTrace g ▷ X ≫
      (λ_ X).hom ≫ (ρ_ X).inv := by
    obtain ⟨c, hc⟩ : ∃ c : k, catTrace g = c • 𝟙 (𝟙_ C) := ⟨_, (endScalar_smul_id _).symm⟩
    simp [hc]
  rw [← id_tensorHom, catTrace_tensor _ _ hc, endScalar_comp, catTrace_id, mul_comm, qdim]

/-- A crossing of the first two factors, closed, is a twist. -/
theorem endScalar_catTrace_headBraiding_comp (X : C) [Simple X] {A : C}
    (g : X ⊗ A ⟶ X ⊗ A) :
    endScalar k (catTrace ((headBraiding X A).hom ≫ X ◁ g)) =
      twistScalar k X * endScalar k (catTrace g) := by
  have hb : leftPartialTrace X (β_ X X).hom = (RibbonCategory.twist X).hom := by
    rw [leftPartialTrace_eq_rightPartialTrace, Iso.inv_hom_id_assoc, rightPartialTrace_braiding]
  have hh : leftPartialTrace X (headBraiding X A).hom = twistScalar k X • 𝟙 (X ⊗ A) := by
    simp only [headBraiding, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
    rw [leftPartialTrace_whiskerRight, hb, twist_eq_smul (k := k) X]
    simp
  have hn := leftPartialTrace_naturality (W := X) (𝟙 (X ⊗ A)) (headBraiding X A).hom g
  rw [whiskerLeft_id, Category.id_comp, Category.id_comp, hh, Linear.smul_comp,
    Category.id_comp] at hn
  rw [IsSpherical.trace_eq, rightCatTrace_tensor_eq, hn, ← IsSpherical.trace_eq, catTrace_smul,
    endScalar_smul]

/-- One step in the trace of an alternating sum: tensoring with `X` and adding a crossing. -/
theorem endScalar_catTrace_step (X : C) [Simple X] {A : C} (u m : k)
    (e l : X ⊗ A ⟶ X ⊗ A) (hle : e ≫ l = m • e) :
    endScalar k (catTrace (X ◁ e - X ◁ e ≫ (u • (headBraiding X A).hom) ≫ X ◁ l)) =
      (qdim k X - u * twistScalar k X * m) * endScalar k (catTrace e) := by
  rw [sub_eq_add_neg, catTrace_add, catTrace_neg, Linear.smul_comp, Linear.comp_smul,
    catTrace_smul, endScalar_add, ← neg_one_smul k (u • _ : 𝟙_ C ⟶ 𝟙_ C), endScalar_smul,
    endScalar_smul, endScalar_catTrace_whiskerLeft, catTrace_comp_comm (X ◁ e), Category.assoc,
    ← whiskerLeft_comp, endScalar_catTrace_headBraiding_comp, catTrace_comp_comm l, hle,
    catTrace_smul, endScalar_smul]
  ring

/-- The trace of the alternating sum of signed braidings is a product of linear factors. -/
theorem Centralizes.endScalar_catTrace_alternatingSum {X : C} [Simple X] (h : Centralizes X X)
    {u : k} (hu : u * u = 1) : ∀ n : ℕ,
    endScalar k (catTrace
        (Antisymmetrizer.alternatingSum (signedBraiding u X (n + 1)) 0 n :)) =
      ∏ j ∈ range (n + 1), (qdim k X - u * twistScalar k X * (j : k))
  | 0 => by
    show endScalar k (catTrace (𝟙 (X ⊗ 𝟙_ C))) = _
    rw [catTrace_id, catDim_congr (ρ_ X)]
    simp [qdim]
  | n + 1 => by
    set s := signedBraiding u X (n + 1) with hs
    have hneg : Antisymmetrizer.cosetSum s 0 n * Antisymmetrizer.alternatingSum s 0 n =
        (n + 1) • Antisymmetrizer.alternatingSum s 0 n :=
      Antisymmetrizer.cosetSum_mul_of_neg n 0 _ fun j hj hj' =>
        (h.relations_signedBraiding hu (n + 1)).mul_alternatingSum n 0 (by omega) j hj hj'
    rw [← Nat.cast_smul_eq_nsmul k] at hneg
    simp only [Antisymmetrizer.alternatingSum, Antisymmetrizer.cosetSum]
    rw [Antisymmetrizer.cosetSum_shift s _ (tensorPowEndHom X (n + 1)) (signedBraiding_succ u X _),
      Antisymmetrizer.alternatingSum_shift s _ (tensorPowEndHom X (n + 1))
        (signedBraiding_succ u X _), sub_mul, one_mul, Finset.prod_range_succ _ (n + 1),
      ← endScalar_catTrace_alternatingSum h hu n, mul_comm (endScalar k _)]
    exact endScalar_catTrace_step X (A := tensorPow X n) u ((n + 1 : ℕ) : k) _ _ hneg

/-- The trace of an idempotent is an algebraic integer. -/
theorem isIntegral_endScalar_catTrace_of_idem {Y : C} {e : Y ⟶ Y} (he : e ≫ e = e) :
    IsIntegral ℤ (endScalar k (catTrace e)) := by
  obtain ⟨Z, i, r, hir, hri⟩ := IsIdempotentComplete.idempotents_split Y e he
  rw [← hri, catTrace_comp_comm, hir, catTrace_id]
  have := IsMultifusionCategory.finite_simpleClass k (C := C)
  change IsIntegral ℤ (qdim k Z)
  rw [qdim_eq_sum_multiplicity]
  refine IsIntegral.sum _ fun s _ => IsIntegral.mul ?_ (isIntegral_qdim s)
  exact_mod_cast (isIntegral_algebraMap (x := (multiplicity k Z s : ℤ)) :
    IsIntegral ℤ (algebraMap ℤ k (multiplicity k Z s : ℤ)))

variable [CharZero k]

/-- In a ribbon fusion category whose base field is algebraically closed and has characteristic zero, the
dimension of a simple object that centralizes itself is an integer. -/
theorem Centralizes.exists_qdim_eq_intCast {X : C} [Simple X] (h : Centralizes X X) :
    ∃ n : ℤ, qdim k X = n := by
  have hint : ∀ u : k, u * u = 1 → ∀ n : ℕ, IsIntegral ℤ
      ((∏ j ∈ range (n + 1), (qdim k X - u * twistScalar k X * (j : k))) /
        ((n + 1).factorial : k)) := fun u hu n => by
    have hsq := (h.relations_signedBraiding hu (n + 1)).alternatingSum_mul_self
      (m := n) (a := 0) (by omega)
    rw [← h.endScalar_catTrace_alternatingSum hu n, div_eq_inv_mul, ← endScalar_smul,
      ← catTrace_smul]
    refine isIntegral_endScalar_catTrace_of_idem ?_
    rw [Linear.smul_comp, Linear.comp_smul, smul_smul]
    rw [show ((Antisymmetrizer.alternatingSum (signedBraiding u X (n + 1)) 0 n :) ≫
        (Antisymmetrizer.alternatingSum (signedBraiding u X (n + 1)) 0 n :)) = _ from hsq,
      ← Nat.cast_smul_eq_nsmul k, smul_smul, mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)), mul_one]
  have ht := h.twistScalar_mul_self (k := k)
  refine exists_intCast_of_isIntegral_binomial _ (fun n => ?_) fun n => ?_
  · simpa [ht] using hint (-twistScalar k X) (by simp [ht]) n
  · simpa [ht] using hint (twistScalar k X) ht n

/-- In a ribbon fusion category over an algebraically closed field of characteristic zero simple
transparent objects have integer dimensions. -/
theorem exists_qdim_eq_intCast_of_muegerCentre {X : C} [Simple X] (h : muegerCentre C X) :
    ∃ n : ℤ, qdim k X = n :=
  (h X trivial).exists_qdim_eq_intCast

end Fusion

end Canon
