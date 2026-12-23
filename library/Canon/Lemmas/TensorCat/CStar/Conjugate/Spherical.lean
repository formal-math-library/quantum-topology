import Canon.Lemmas.TensorCat.CStar.Conjugate.Mate
import Canon.Lemmas.TensorCat.CStar.Dimension

/-!
# Spherical exact pairings in a C*-fusion category are standard

An exact pairing in a fusion category with a positive dagger is spherical when its right and its
left trace agree. The file proves two facts about such pairings.

* `TensorCat.rightTr_tensor_eq_leftTr_tensor`: the tensor product of two spherical pairings is
  spherical.
* `TensorCat.rightTr_eq_fpTrace_of_rightTr_eq_leftTr`: when an object has an exact pairing
  whose two traces are the Frobenius–Perron trace, the two traces of every spherical pairing of
  it are the Frobenius–Perron trace.

Together with the uniqueness of standard solutions up to a unitary they show that the tensor
product of two standard solutions of the conjugate equations is standard.
-/

universe v u

open CategoryTheory MonoidalCategory
open scoped ComplexOrder

namespace TensorCat

open DaggerCategory IsUnitaryFusion

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]

/-- A morphism `ψ` with `(ψ ≫ ψ†) ≫ (ψ ≫ ψ†) = 𝟙` has `ψ ≫ ψ† = 𝟙`: a positive involution is the
identity. -/
theorem comp_dagger_eq_id_of_comp_self_eq_id {Y W : C} (ψ : Y ⟶ W)
    (h : (ψ ≫ dagger ψ) ≫ (ψ ≫ dagger ψ) = 𝟙 Y) : ψ ≫ dagger ψ = 𝟙 Y := by
  set w : Y ⟶ Y := 𝟙 Y - ψ ≫ dagger ψ with hw
  have hwd : dagger w = w := by
    rw [hw, map_sub, dagger_id, dagger_comp, dagger_dagger]
  have h1 : w ≫ w + (w ≫ ψ) ≫ dagger (w ≫ ψ) = 0 := by
    rw [dagger_comp, hwd, Category.assoc, ← Category.assoc ψ, ← Preadditive.comp_add]
    have h2 : w + (ψ ≫ dagger ψ) ≫ w = 0 := by
      rw [hw, Preadditive.comp_sub, Category.comp_id, h]
      abel
    rw [h2, Limits.comp_zero]
  have h3 : fpTrace Y (w ≫ dagger w) + fpTrace Y ((w ≫ ψ) ≫ dagger (w ≫ ψ)) = 0 := by
    rw [hwd]
    have := congrArg (fpTrace Y) (show (w ≫ w + (w ≫ ψ) ≫ dagger (w ≫ ψ) : End Y) = 0 from h1)
    rwa [map_add, map_zero] at this
  have h4 : fpTrace Y (w ≫ dagger w) = 0 :=
    ((add_eq_zero_iff_of_nonneg (fpTrace_comp_dagger_nonneg w)
      (fpTrace_comp_dagger_nonneg (w ≫ ψ))).mp h3).1
  have h5 : w = 0 := (fpTrace_comp_dagger_eq_zero_iff w).mp h4
  exact (sub_eq_zero.mp (hw.symm.trans h5)).symm

omit [IsCStarFusion C] in
/-- The dagger of the evaluation of a tensor product of exact pairings. -/
theorem dagger_tensor_evaluation [IsUnitaryFusion C] {X₁ X₂ Y₁ Y₂ : C} [ExactPairing X₁ Y₁]
    [ExactPairing X₂ Y₂] :
    dagger (ε_ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁)) =
      dagger (ε_ X₂ Y₂) ⊗≫ Y₂ ◁ (dagger (ε_ X₁ Y₁) ▷ X₂) ⊗≫ 𝟙 _ := by
  have h : ε_ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁) = (α_ (Y₂ ⊗ Y₁) X₁ X₂).inv ≫ (α_ Y₂ Y₁ X₁).hom ▷ X₂ ≫
      (Y₂ ◁ ε_ X₁ Y₁) ▷ X₂ ≫ (ρ_ Y₂).hom ▷ X₂ ≫ ε_ X₂ Y₂ := by
    rw [ExactPairing.tensor_evaluation]
    monoidal
  rw [h, dagger_comp, dagger_comp, dagger_comp, dagger_comp, dagger_associator_inv,
    dagger_whiskerRight, dagger_whiskerRight, dagger_whiskerRight, dagger_associator,
    dagger_whiskerLeft, dagger_rightUnitor]
  monoidal

/-- **The tensor product of spherical pairings is spherical.** If the right and the left trace
of an exact pairing of `X` agree, and those of an exact pairing of `Y` agree, then so do those
of the tensor product of the two pairings, an exact pairing of `X ⊗ Y`. -/
theorem rightTr_tensor_eq_leftTr_tensor {X X' Y Y' : C} (p : ExactPairing X X')
    (q : ExactPairing Y Y') (hp : rightTr p = leftTr p) (hq : rightTr q = leftTr q) :
    rightTr (@ExactPairing.tensor C _ _ X Y X' Y' p q) =
      leftTr (@ExactPairing.tensor C _ _ X Y X' Y' p q) := by
  have hunit : 𝟙 (𝟙_ C) ≠ 0 :=
    id_ne_zero_of_bijective_algebraMap (IsFusion.unit_end (k := ℂ) (C := C))
  let _ := p
  let _ := q
  refine LinearMap.ext fun z => ?_
  -- the partial traces of `z` over `Y` on the right and over `X` on the left
  let R : X ⟶ X := 𝟙 _ ⊗≫ X ◁ η_ Y Y' ⊗≫ (show X ⊗ Y ⟶ X ⊗ Y from z) ▷ Y' ⊗≫
    X ◁ dagger (η_ Y Y') ⊗≫ 𝟙 _
  let L : Y ⟶ Y := 𝟙 _ ⊗≫ dagger (ε_ X X') ▷ Y ⊗≫ X' ◁ (show X ⊗ Y ⟶ X ⊗ Y from z) ⊗≫
    ε_ X X' ▷ Y ⊗≫ 𝟙 _
  have c1 : η_ (X ⊗ Y) (Y' ⊗ X') ≫ (show X ⊗ Y ⟶ X ⊗ Y from z) ▷ (Y' ⊗ X') ≫
      dagger (η_ (X ⊗ Y) (Y' ⊗ X')) = η_ X X' ≫ R ▷ X' ≫ dagger (η_ X X') := by
    rw [dagger_tensor_coevaluation, ExactPairing.tensor_coevaluation]
    monoidal
  have c2 : dagger (ε_ (X ⊗ Y) (Y' ⊗ X')) ≫ (Y' ⊗ X') ◁ (show X ⊗ Y ⟶ X ⊗ Y from z) ≫
      ε_ (X ⊗ Y) (Y' ⊗ X') = dagger (ε_ Y Y') ≫ Y' ◁ L ≫ ε_ Y Y' := by
    rw [dagger_tensor_evaluation, ExactPairing.tensor_evaluation]
    monoidal
  have c3 : dagger (ε_ X X') ≫ X' ◁ R ≫ ε_ X X' = η_ Y Y' ≫ L ▷ Y' ≫ dagger (η_ Y Y') := by
    calc dagger (ε_ X X') ≫ X' ◁ R ≫ ε_ X X'
        = 𝟙 _ ⊗≫ (dagger (ε_ X X') ▷ 𝟙_ C ≫ (X' ⊗ X) ◁ η_ Y Y') ⊗≫
            X' ◁ (show X ⊗ Y ⟶ X ⊗ Y from z) ▷ Y' ⊗≫
            ((X' ⊗ X) ◁ dagger (η_ Y Y') ≫ ε_ X X' ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
          monoidal
      _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ η_ Y Y' ≫ dagger (ε_ X X') ▷ (Y ⊗ Y')) ⊗≫
            X' ◁ (show X ⊗ Y ⟶ X ⊗ Y from z) ▷ Y' ⊗≫
            (ε_ X X' ▷ (Y ⊗ Y') ≫ 𝟙_ C ◁ dagger (η_ Y Y')) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange, whisker_exchange]
      _ = η_ Y Y' ≫ L ▷ Y' ≫ dagger (η_ Y Y') := by
          monoidal
  have e1 : rightTr (@ExactPairing.tensor C _ _ X Y X' Y' p q) z • 𝟙 (𝟙_ C) =
      rightTr p R • 𝟙 (𝟙_ C) := by
    rw [rightTr_smul_id, rightTr_smul_id]
    exact c1
  have e2 : leftTr (@ExactPairing.tensor C _ _ X Y X' Y' p q) z • 𝟙 (𝟙_ C) =
      leftTr q L • 𝟙 (𝟙_ C) := by
    rw [leftTr_smul_id, leftTr_smul_id]
    exact c2
  have e3 : leftTr p R • 𝟙 (𝟙_ C) = rightTr q L • 𝟙 (𝟙_ C) := by
    rw [leftTr_smul_id, rightTr_smul_id]
    exact c3
  have e4 : rightTr p R = leftTr p R := LinearMap.congr_fun hp _
  have e5 : rightTr q L = leftTr q L := LinearMap.congr_fun hq _
  refine smul_id_injective ℂ hunit ?_
  beta_reduce
  rw [e1, e4, e3, e5, e2]

/-- **A spherical pairing of an object with a standard pairing is standard.** Let `p₀` be an
exact pairing of `Z` whose right and left traces are the Frobenius–Perron trace. Then the right
trace of every exact pairing of `Z` whose right and left traces agree is the Frobenius–Perron
trace. -/
theorem rightTr_eq_fpTrace_of_rightTr_eq_leftTr {Z Z₀ Z' : C} (p₀ : ExactPairing Z Z₀)
    (hR : rightTr p₀ = fpTrace Z) (hL : leftTr p₀ = fpTrace Z) (p : ExactPairing Z Z')
    (hp : rightTr p = leftTr p) : rightTr p = fpTrace Z := by
  have hunit : 𝟙 (𝟙_ C) ≠ 0 :=
    id_ne_zero_of_bijective_algebraMap (IsFusion.unit_end (k := ℂ) (C := C))
  obtain ⟨ψ, hψ⟩ := exists_coevaluation_comp_whiskerLeft_eq p₀ p.coevaluation'
  obtain ⟨m, hm⟩ := exists_coevaluation_comp_whiskerRight_eq p₀
    (p₀.coevaluation' ≫ Z ◁ (ψ ≫ dagger ψ))
  -- the right trace of `p` is the Frobenius–Perron trace twisted by `m`
  have hi : ∀ x : Z ⟶ Z, rightTr p x = fpTrace Z (m ≫ x) := by
    intro x
    have h1 : p.coevaluation' ≫ x ▷ Z' ≫ dagger p.coevaluation' =
        p₀.coevaluation' ≫ (m ≫ x) ▷ Z₀ ≫ dagger p₀.coevaluation' := by
      calc p.coevaluation' ≫ x ▷ Z' ≫ dagger p.coevaluation'
          = p₀.coevaluation' ≫ (Z ◁ ψ ≫ x ▷ Z') ≫ Z ◁ dagger ψ ≫ dagger p₀.coevaluation' := by
            rw [← hψ, dagger_comp, dagger_whiskerLeft]
            simp only [Category.assoc]
        _ = p₀.coevaluation' ≫ (x ▷ Z₀ ≫ Z ◁ (ψ ≫ dagger ψ)) ≫ dagger p₀.coevaluation' := by
            rw [whisker_exchange, MonoidalCategory.whiskerLeft_comp]
            simp only [Category.assoc]
        _ = (p₀.coevaluation' ≫ Z ◁ (ψ ≫ dagger ψ)) ≫ x ▷ Z₀ ≫ dagger p₀.coevaluation' := by
            rw [← whisker_exchange]
            simp only [Category.assoc]
        _ = p₀.coevaluation' ≫ (m ≫ x) ▷ Z₀ ≫ dagger p₀.coevaluation' := by
            rw [← hm, comp_whiskerRight]
            simp only [Category.assoc]
    rw [← rightTr_smul_id, ← rightTr_smul_id, hR] at h1
    exact smul_id_injective ℂ hunit h1
  -- the Frobenius–Perron trace is the left trace of `p` twisted by `m`
  have hev : ψ ▷ Z ≫ p.evaluation' = p₀.evaluation' := by
    have h1 := whiskerRight_comp_evaluation_of_mate p p₀ (f := 𝟙 Z) (k := ψ)
      (by rw [id_whiskerRight, Category.comp_id, hψ])
    rwa [MonoidalCategory.whiskerLeft_id, Category.id_comp] at h1
  have hmate : p.coevaluation' ≫ m ▷ Z' = p.coevaluation' ≫ Z ◁ (dagger ψ ≫ ψ) := by
    rw [← hψ, Category.assoc, whisker_exchange, reassoc_of% hm, Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp, Category.assoc]
  have hev2 : (dagger ψ ≫ ψ) ▷ Z ≫ p.evaluation' = Z' ◁ m ≫ p.evaluation' :=
    whiskerRight_comp_evaluation_of_mate p p hmate
  have hii : ∀ x : Z ⟶ Z, fpTrace Z x = leftTr p (x ≫ m) := by
    intro x
    have h1 : dagger p₀.evaluation' ≫ Z₀ ◁ x ≫ p₀.evaluation' =
        dagger p.evaluation' ≫ Z' ◁ (x ≫ m) ≫ p.evaluation' := by
      calc dagger p₀.evaluation' ≫ Z₀ ◁ x ≫ p₀.evaluation'
          = dagger p.evaluation' ≫ (dagger ψ ▷ Z ≫ Z₀ ◁ x) ≫ ψ ▷ Z ≫ p.evaluation' := by
            rw [← hev, dagger_comp, dagger_whiskerRight]
            simp only [Category.assoc]
        _ = dagger p.evaluation' ≫ Z' ◁ x ≫ (dagger ψ ≫ ψ) ▷ Z ≫ p.evaluation' := by
            rw [← whisker_exchange, comp_whiskerRight]
            simp only [Category.assoc]
        _ = dagger p.evaluation' ≫ Z' ◁ (x ≫ m) ≫ p.evaluation' := by
            rw [hev2, MonoidalCategory.whiskerLeft_comp]
            simp only [Category.assoc]
    rw [← leftTr_smul_id, ← leftTr_smul_id, hL] at h1
    exact smul_id_injective ℂ hunit h1
  -- so `m` is an involution
  have hmm : m ≫ m = 𝟙 Z := by
    refine eq_of_forall_fpTrace_comp_eq fun w => ?_
    have h1 : fpTrace Z w = fpTrace Z (m ≫ w ≫ m) := by
      rw [hii w, ← hi (w ≫ m)]
      exact (LinearMap.congr_fun hp _).symm
    rw [Category.id_comp, h1, fpTrace_comp_comm (m ≫ m) w, fpTrace_comp_comm m (w ≫ m),
      Category.assoc]
  -- and so is its mate `ψ ≫ ψ†`, which is positive
  have hhh : (ψ ≫ dagger ψ) ≫ (ψ ≫ dagger ψ) = 𝟙 Z₀ := by
    refine eq_of_coevaluation_comp_whiskerLeft_eq p₀ ?_
    rw [MonoidalCategory.whiskerLeft_comp, ← reassoc_of% hm, ← whisker_exchange,
      ← reassoc_of% hm, ← comp_whiskerRight, hmm, id_whiskerRight, Category.comp_id,
      MonoidalCategory.whiskerLeft_id, Category.comp_id]
  have hh : ψ ≫ dagger ψ = 𝟙 Z₀ := comp_dagger_eq_id_of_comp_self_eq_id ψ hhh
  have hm1 : m = 𝟙 Z := by
    refine eq_of_coevaluation_comp_whiskerRight_eq p₀ ?_
    rw [hm, hh, MonoidalCategory.whiskerLeft_id, id_whiskerRight]
  refine LinearMap.ext fun x => ?_
  rw [hi x, hm1, Category.id_comp]

end TensorCat
