import Canon.Other.Proofs.Category.FSIndicator
import Canon.Other.Proofs.Category.Ribbon.Pivotal
import Canon.Other.Proofs.Lemmas.Category.PartialTrace
import Canon.Other.Proofs.Lemmas.Category.Pivotal.Trace
import Canon.Other.Proofs.Lemmas.Category.Ribbon.PartialTrace
import Canon.Other.Proofs.Lemmas.Category.Ribbon.Spherical

/-!
# Rotation in a ribbon category

In a ribbon category the rotation of a morphism `𝟙_ C ⟶ V ⊗ W` is a crossing followed by a twist,
so the Frobenius–Schur endomorphism is composition with a cyclic braid. Closing this braid while it
is encircled by a strand `A` gives the trace of a power of the twisted double braiding of `A` and
`V`.
-/

open CategoryTheory MonoidalCategory ExactPairing

namespace Canon

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [RibbonCategory C]

open RibbonCategory (twist twist_naturality)

/-- Closing up a crossing on the left gives the twist. -/
lemma leftPartialTrace_braiding (V : C) :
    leftPartialTrace V (β_ V V).hom = (twist V).hom := by
  rw [leftPartialTrace_eq_rightPartialTrace, Iso.inv_hom_id_assoc, rightPartialTrace_braiding]

/-- Rotation is a crossing followed by a twist. -/
theorem rotateHom_eq {V W : C} (f : 𝟙_ C ⟶ V ⊗ W) :
    rotateHom f = f ≫ (β_ V W).hom ≫ W ◁ (twist V).hom := by
  have h : rotateHom f =
      leftPartialTrace V ((ρ_ V).hom ≫ (λ_ V).inv ≫ f ▷ V ≫ (α_ V W V).hom) := by
    calc rotateHom f
        = η_ Vᘁ (Vᘁ)ᘁ ⊗≫ ((Vᘁ : C) ◁ f ▷ (Vᘁ)ᘁ ⊗≫ (ε_ V Vᘁ ▷ W) ▷ (Vᘁ)ᘁ ⊗≫
            𝟙 (W ⊗ (Vᘁ)ᘁ)) ≫ W ◁ (PivotalCategory.pivotalIso V).inv := by
          rw [rotateHom]; monoidal
      _ = η_ Vᘁ (Vᘁ)ᘁ ⊗≫ ((Vᘁ : C) ◁ (PivotalCategory.pivotalIso V).inv) ⊗≫
            (Vᘁ : C) ◁ f ▷ V ⊗≫ ε_ V Vᘁ ▷ (W ⊗ V) ⊗≫ 𝟙 (W ⊗ V) := by
          have n := whisker_exchange ((Vᘁ : C) ◁ f ⊗≫ ε_ V Vᘁ ▷ W ⊗≫ 𝟙 W)
            (PivotalCategory.pivotalIso V).inv
          calc _ = η_ Vᘁ (Vᘁ)ᘁ ⊗≫ (((Vᘁ : C) ◁ f ⊗≫ ε_ V Vᘁ ▷ W ⊗≫ 𝟙 W) ▷ (Vᘁ)ᘁ ≫
                W ◁ (PivotalCategory.pivotalIso V).inv) := by monoidal
            _ = _ := by rw [← n]; monoidal
      _ = _ := by rw [leftPartialTrace_eq, pivotalCoevaluation]; monoidal
  rw [h, leftPartialTrace_eq_rightPartialTrace]
  have e : (β_ V (𝟙_ C)).inv ≫
      ((ρ_ V).hom ≫ (λ_ V).inv ≫ f ▷ V ≫ (α_ V W V).hom) ≫ (β_ V (W ⊗ V)).hom =
        (f ≫ (β_ V W).hom) ▷ V ≫
          ((α_ W V V).hom ≫ W ◁ (β_ V V).hom ≫ (α_ W V V).inv) ≫ (𝟙 (W ⊗ V)) ▷ V := by
    simp
  rw [e, rightPartialTrace_naturality, rightPartialTrace_whiskerLeft, rightPartialTrace_braiding,
    Category.comp_id, Category.assoc]

/-- The cyclic braid on `n + 1` copies of `X`: the first factor crosses the others, is twisted,
and becomes the last one. -/
def cyclicBraid (X : C) (n : ℕ) : X ⊗ tensorPow X n ⟶ X ⊗ tensorPow X n :=
  (β_ X (tensorPow X n)).hom ≫ tensorPow X n ◁ (twist X).hom ≫ (tensorPowSuccIso X n).hom

/-- The Frobenius–Schur endomorphism is composition with the cyclic braid. -/
theorem fsEndo_succ_apply {k : Type w} [Field k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] (X : C) (n : ℕ)
    (f : 𝟙_ C ⟶ tensorPow X (n + 1)) : fsEndo k X (n + 1) f = f ≫ cyclicBraid X n := by
  change rotateHom (V := X) (W := tensorPow X n) f ≫ (tensorPowSuccIso X n).hom = _
  exact (congrArg (· ≫ (tensorPowSuccIso X n).hom) (rotateHom_eq _)).trans
    ((Category.assoc _ _ _).trans (congrArg (f ≫ ·) (Category.assoc _ _ _)))

lemma cyclicBraid_zero (X : C) : cyclicBraid X 0 = (twist X).hom ▷ 𝟙_ C := by
  simp [cyclicBraid, tensorPowSuccIso]

lemma cyclicBraid_succ (X : C) (n : ℕ) :
    cyclicBraid X (n + 1) = (α_ X X (tensorPow X n)).inv ≫ (β_ X X).hom ▷ tensorPow X n ≫
      (α_ X X (tensorPow X n)).hom ≫ X ◁ cyclicBraid X n := by
  simp [cyclicBraid, tensorPowSuccIso]
  rfl

/-- The double braiding followed by the twist of the second factor. -/
def twistedMonodromy (A X : C) : End (A ⊗ X) :=
  A ◁ (twist X).hom ≫ (β_ A X).hom ≫ (β_ X A).hom

/-- Closing the cyclic braid encircled by `A`, with an endomorphism inserted on the first
strand. -/
theorem catTrace_cyclicBraid_encircled (A X : C) (n : ℕ) (T : A ⊗ X ⟶ A ⊗ X) :
    catTrace ((α_ A X (tensorPow X n)).inv ≫ T ▷ tensorPow X n ≫
        (α_ A X (tensorPow X n)).hom ≫ A ◁ cyclicBraid X n ≫
          (β_ A (X ⊗ tensorPow X n)).hom ≫ (β_ (X ⊗ tensorPow X n) A).hom) =
      catTrace (T ≫ (twistedMonodromy A X ^ (n + 1) : End (A ⊗ X))) := by
  induction n generalizing T with
  | zero =>
    have e : (α_ A X (tensorPow X 0)).inv ≫ T ▷ tensorPow X 0 ≫
        (α_ A X (tensorPow X 0)).hom ≫ A ◁ cyclicBraid X 0 ≫
          (β_ A (X ⊗ tensorPow X 0)).hom ≫ (β_ (X ⊗ tensorPow X 0) A).hom =
        (A ◁ (ρ_ X).hom ≫ (T ≫ twistedMonodromy A X)) ≫ A ◁ (ρ_ X).inv := by
      simp only [cyclicBraid_zero, tensorPow_zero, twistedMonodromy,
        Category.assoc]
      rw [← BraidedCategory.braiding_naturality_left,
        ← BraidedCategory.braiding_naturality_right_assoc,
          ← MonoidalCategory.whiskerLeft_comp_assoc, rightUnitor_inv_naturality,
        MonoidalCategory.whiskerLeft_comp_assoc]
      monoidal
    refine ((congrArg catTrace e).trans (catTrace_comp_comm _ _)).trans ?_
    change catTrace (X := A ⊗ X) ((A ◁ (ρ_ X).inv : A ⊗ X ⟶ A ⊗ (X ⊗ 𝟙_ C)) ≫
      (A ◁ (ρ_ X).hom ≫ T ≫ twistedMonodromy A X)) = _
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
      Category.id_comp, zero_add, pow_one]
  | succ n ih =>
    set W := tensorPow X n
    set g : X ⊗ W ⟶ X ⊗ W := cyclicBraid X n
    set c' : A ⊗ (X ⊗ W) ⟶ A ⊗ (X ⊗ W) :=
      (β_ A (X ⊗ W)).hom ≫ (β_ (X ⊗ W) A).hom with hc'
    have hc : (β_ A (X ⊗ X ⊗ W)).hom ≫ (β_ (X ⊗ X ⊗ W) A).hom =
        ((α_ A X (X ⊗ W)).inv ≫ (β_ A X).hom ▷ (X ⊗ W) ≫ (α_ X A (X ⊗ W)).hom ≫ X ◁ c') ≫
          ((α_ X A (X ⊗ W)).inv ≫ (β_ X A).hom ▷ (X ⊗ W) ≫ (α_ A X (X ⊗ W)).hom) := by
      simp [hc', BraidedCategory.braiding_tensor_right_hom,
        BraidedCategory.braiding_tensor_left_hom]
    simp only [tensorPow_succ]
    rw [cyclicBraid_succ]
    rw [hc]
    refine ((congrArg catTrace (a₂ := ((α_ A X (X ⊗ W)).inv ≫ T ▷ (X ⊗ W) ≫
        (α_ A X (X ⊗ W)).hom ≫ A ◁ ((α_ X X W).inv ≫ (β_ X X).hom ▷ W ≫ (α_ X X W).hom ≫ X ◁ g) ≫
          (α_ A X (X ⊗ W)).inv ≫ (β_ A X).hom ▷ (X ⊗ W) ≫ (α_ X A (X ⊗ W)).hom ≫ X ◁ c') ≫
        ((α_ X A (X ⊗ W)).inv ≫ (β_ X A).hom ▷ (X ⊗ W) ≫ (α_ A X (X ⊗ W)).hom))
      (by simp only [Category.assoc]; rfl)).trans (catTrace_comp_comm _ _)).trans ?_
    let P : X ⊗ (A ⊗ X) ⟶ X ⊗ (A ⊗ X) :=
      X ◁ (β_ A X).hom ≫ ((α_ X X A).inv ≫ (β_ X X).hom ▷ A ≫ (α_ X X A).hom) ≫
        X ◁ ((β_ X A).hom ≫ T)
    have hP : P = (α_ X A X).inv ≫ (β_ X A).hom ▷ X ≫ T ▷ X ≫ (α_ A X X).hom ≫
        A ◁ (β_ X X).hom ≫ (α_ A X X).inv ≫ (β_ A X).hom ▷ X ≫ (α_ X A X).hom := by
      calc P = (α_ X A X).inv ≫ (β_ (X ⊗ A) X).hom ≫ X ◁ ((β_ X A).hom ≫ T) := by
            simp [P, BraidedCategory.braiding_tensor_left_hom]
        _ = (α_ X A X).inv ≫ ((β_ X A).hom ≫ T) ▷ X ≫ (β_ (A ⊗ X) X).hom := by
            rw [BraidedCategory.braiding_naturality_left]
        _ = _ := by simp [BraidedCategory.braiding_tensor_left_hom]
    have hPT : leftPartialTrace X P = twistedMonodromy A X ≫ T := by
      rw [leftPartialTrace_naturality, leftPartialTrace_whiskerRight, leftPartialTrace_braiding,
        twistedMonodromy, BraidedCategory.braiding_naturality_right_assoc]
      simp only [Category.assoc]
    refine Eq.trans (congrArg catTrace
      (a₂ := X ◁ (α_ A X W).inv ≫ ((α_ X (A ⊗ X) W).inv ≫ P ▷ W ≫ (α_ X (A ⊗ X) W).hom) ≫
        X ◁ ((α_ A X W).hom ≫ A ◁ g ≫ c')) ?_) ?_
    · have x : A ◁ X ◁ g ≫ (α_ A X (X ⊗ W)).inv ≫ (β_ A X).hom ▷ (X ⊗ W) ≫
          (α_ X A (X ⊗ W)).hom =
            (α_ A X (X ⊗ W)).inv ≫ (β_ A X).hom ▷ (X ⊗ W) ≫
              (α_ X A (X ⊗ W)).hom ≫ X ◁ A ◁ g := by
        rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
        simp
      simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
      rw [reassoc_of% x, hP]
      monoidal
    · rw [IsSpherical.trace_eq, rightCatTrace_tensor_eq, leftPartialTrace_naturality,
        leftPartialTrace_whiskerRight, hPT, ← IsSpherical.trace_eq]
      rw [ih (twistedMonodromy A X ≫ T)]
      rw [catTrace_comp_comm, ← Category.assoc, catTrace_comp_comm, pow_succ' _ (n + 1),
        End.mul_def]

end Canon
