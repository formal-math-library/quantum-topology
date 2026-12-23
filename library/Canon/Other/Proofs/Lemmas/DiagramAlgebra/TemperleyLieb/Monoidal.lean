import Canon.Other.Proofs.Category.Pivotal
import Canon.Other.Proofs.DiagramAlgebra.TemperleyLieb.Negligible
import Canon.Other.Proofs.Lemmas.Category.ExactPairing
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Bending
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.Trace
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# The Temperley–Lieb category as a pivotal category

Juxtaposition makes the Temperley–Lieb category a linear monoidal category. Nested cups and caps
make every object its own dual, turning a diagram by a half turn is taking duals of morphisms,
and the identities are a pivotal structure. Its trace is the closure trace, so the negligible
morphisms defined by the closure trace are those of this pivotal category.
-/

noncomputable section

universe u

namespace Canon

open CategoryTheory MonoidalCategory

namespace PlanarMatching

variable {n m : ℕ}

/-- A matching that pairs every point with its mirror is the nested cap. -/
theorem cast_eq_nestedCap {k : ℕ} (h : k = n + n) (D : PlanarMatching k 0)
    (hD : ∀ i, D.partner (Sum.inl i) = Sum.inl i.rev) : D.cast h rfl = nestedCap n := by
  subst h
  refine PlanarMatching.ext (funext fun x => ?_)
  rcases x with i | i
  · exact (hD i).trans (nestedCap_partner i).symm
  · exact i.elim0

/-- Nested caps on `n + m` strands are `n` nested caps inside `m` nested caps. -/
theorem bend_id_tensor_nestedCap (n m : ℕ) :
    (((PlanarMatching.id m).tensor (nestedCap n)).bend).cast (by omega) rfl =
      nestedCap (n + m) := by
  refine cast_eq_nestedCap _ _ fun i => ?_
  obtain ⟨x, rfl⟩ := bentPoint_surjective i
  obtain ⟨z, rfl⟩ := (tensorEquiv m m (n + n) 0).surjective x
  rw [bend_partner, tensor_partner]
  refine congrArg Sum.inl (Fin.ext ?_)
  have hl : ∀ j, boundaryPosition (tensorEquiv m m (n + n) 0 (.inl (.inl j))) = (j : ℕ) :=
    fun _ => rfl
  have hr : ∀ j, boundaryPosition (tensorEquiv m m (n + n) 0 (.inl (.inr j))) =
      m + (n + n) + (m - 1 - (j : ℕ)) := fun _ => rfl
  have hm : ∀ j, boundaryPosition (tensorEquiv m m (n + n) 0 (.inr (.inl j))) = m + (j : ℕ) :=
    fun _ => rfl
  rcases z with (j | j) | (j | j)
  · simp [bentPoint, hl, hr, Fin.val_rev]; omega
  · simp [bentPoint, hl, hr, Fin.val_rev]; omega
  · simp [bentPoint, hm, Fin.val_rev]; omega
  · exact j.elim0

end PlanarMatching

namespace TL

variable {R : Type u} [CommRing R] {δ : R} {n m k n' m' : ℕ}

/-- A diagram beside identity strands is the juxtaposed diagram. -/
theorem tensorHom_diagram_id (D : PlanarMatching n m) :
    tensorHom δ (diagram δ D) (𝟙 (TLCat.of δ k)) =
      diagram δ (D.tensor (PlanarMatching.id k)) := by
  rw [← diagram_id, tensorHom_diagram]

/-- Identity strands beside a diagram are the juxtaposed diagram. -/
theorem tensorHom_id_diagram (D : PlanarMatching n m) :
    tensorHom δ (𝟙 (TLCat.of δ k)) (diagram δ D) =
      diagram δ ((PlanarMatching.id k).tensor D) := by
  rw [← diagram_id, tensorHom_diagram]

/-- An equality morphism before a diagram renumbers its bottom points. -/
theorem eqToHom_diagram (h : n' = n) (D : PlanarMatching n m) :
    eqToHom (of_congr (δ := δ) h) ≫ diagram δ D = diagram δ (D.cast h.symm rfl) := by
  subst h
  simp [PlanarMatching.cast]

/-- An equality morphism beside identity strands is an equality morphism. -/
theorem eqToHom_tensorHom_id (h : TLCat.of δ n = TLCat.of δ m) (k : ℕ) :
    tensorHom δ (eqToHom h) (𝟙 (TLCat.of δ k)) =
      eqToHom (of_congr (congrArg (fun a => a.n + k) h)) := by
  obtain rfl : n = m := congrArg TLCat.n h
  simp [tensorHom_id_id]

/-- Identity strands beside an equality morphism are an equality morphism. -/
theorem id_tensorHom_eqToHom (h : TLCat.of δ n = TLCat.of δ m) (k : ℕ) :
    tensorHom δ (𝟙 (TLCat.of δ k)) (eqToHom h) =
      eqToHom (of_congr (congrArg (fun a => k + a.n) h)) := by
  obtain rfl : n = m := congrArg TLCat.n h
  simp [tensorHom_id_id]

end TL

namespace TLCat

open TL

variable {R : Type u} [CommRing R] {δ : R}

instance monoidalStruct : MonoidalCategoryStruct (TLCat δ) where
  tensorObj X Y := TLCat.of δ (X.n + Y.n)
  whiskerLeft X _ _ f := TL.tensorHom δ (𝟙 (TLCat.of δ X.n)) f
  whiskerRight f Y := TL.tensorHom δ f (𝟙 (TLCat.of δ Y.n))
  tensorHom f g := TL.tensorHom δ f g
  tensorUnit := TLCat.of δ 0
  associator X Y Z := eqToIso (of_congr (add_assoc X.n Y.n Z.n))
  leftUnitor X := eqToIso (of_congr (zero_add X.n))
  rightUnitor X := eqToIso (of_congr (add_zero X.n))

/-- Juxtaposition makes the Temperley–Lieb category monoidal. -/
instance monoidal : MonoidalCategory (TLCat δ) :=
  .ofTensorHom
    (id_tensorHom_id := fun _ _ => tensorHom_id_id)
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => tensorHom_comp f₁ f₂ g₁ g₂)
    (associator_naturality := fun {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ => by
      change TL.tensorHom δ (TL.tensorHom δ f₁ f₂) f₃ ≫
          eqToHom (of_congr (add_assoc Y₁.n Y₂.n Y₃.n)) =
        eqToHom (of_congr (add_assoc X₁.n X₂.n X₃.n)) ≫ TL.tensorHom δ f₁ (TL.tensorHom δ f₂ f₃)
      simp [tensorHom_assoc])
    (leftUnitor_naturality := fun {X Y} f => by
      change TL.tensorHom δ (𝟙 (TLCat.of δ 0)) f ≫ eqToHom (of_congr (zero_add Y.n)) =
        eqToHom (of_congr (zero_add X.n)) ≫ f
      simp [id_zero_tensorHom])
    (rightUnitor_naturality := fun {X Y} f => by
      change TL.tensorHom δ f (𝟙 (TLCat.of δ 0)) ≫ 𝟙 (TLCat.of δ Y.n) = 𝟙 (TLCat.of δ X.n) ≫ f
      simp [tensorHom_id_zero])
    (pentagon := fun W X Y Z => by
      change TL.tensorHom δ (eqToHom (of_congr (add_assoc W.n X.n Y.n))) (𝟙 (TLCat.of δ Z.n)) ≫
          eqToHom (of_congr (add_assoc W.n (X.n + Y.n) Z.n)) ≫
          TL.tensorHom δ (𝟙 (TLCat.of δ W.n)) (eqToHom (of_congr (add_assoc X.n Y.n Z.n))) =
        eqToHom (of_congr (add_assoc (W.n + X.n) Y.n Z.n)) ≫
          eqToHom (of_congr (add_assoc W.n X.n (Y.n + Z.n)))
      simp [eqToHom_tensorHom_id, id_tensorHom_eqToHom])
    (triangle := fun X Y => by
      change eqToHom (of_congr (add_assoc X.n 0 Y.n)) ≫
          TL.tensorHom δ (𝟙 (TLCat.of δ X.n)) (eqToHom (of_congr (zero_add Y.n))) =
        TL.tensorHom δ (eqToHom (of_congr (add_zero X.n))) (𝟙 (TLCat.of δ Y.n))
      rw [eqToHom_tensorHom_id, id_tensorHom_eqToHom, eqToHom_trans])

instance : MonoidalPreadditive (TLCat δ) where
  whiskerLeft_zero := tensorHom_zero _
  zero_whiskerRight := zero_tensorHom _
  whiskerLeft_add _ _ := tensorHom_add _ _ _
  add_whiskerRight _ _ := add_tensorHom _ _ _

instance : MonoidalLinear R (TLCat δ) where
  whiskerLeft_smul _ _ _ _ _ := tensorHom_smul _ _ _
  smul_whiskerRight _ _ _ _ _ := smul_tensorHom _ _ _

/-- Nested cups and caps pair an object with itself. -/
instance exactPairing (X : TLCat δ) : ExactPairing X X where
  coevaluation' := diagram δ (PlanarMatching.nestedCup X.n)
  evaluation' := diagram δ (PlanarMatching.nestedCap X.n)
  coevaluation_evaluation' := by
    obtain ⟨h, hl⟩ := PlanarMatching.id_tensor_nestedCup_comp X.n
    change TL.tensorHom δ (𝟙 (TLCat.of δ X.n)) _ ≫ eqToHom (of_congr (add_assoc _ _ _).symm) ≫
      TL.tensorHom δ _ (𝟙 (TLCat.of δ X.n)) =
        eqToHom (of_congr (add_zero X.n)) ≫ eqToHom (of_congr (zero_add X.n).symm)
    rw [tensorHom_id_diagram, tensorHom_diagram_id, eqToHom_diagram (by omega), diagram_comp, hl,
      h, diagram_cast, diagram_id]
    simp
  evaluation_coevaluation' := by
    obtain ⟨h, hl⟩ := PlanarMatching.nestedCup_tensor_id_comp X.n
    change TL.tensorHom δ _ (𝟙 (TLCat.of δ X.n)) ≫ eqToHom (of_congr (add_assoc _ _ _)) ≫
      TL.tensorHom δ (𝟙 (TLCat.of δ X.n)) _ =
        eqToHom (of_congr (zero_add X.n)) ≫ eqToHom (of_congr (add_zero X.n).symm)
    rw [tensorHom_id_diagram, tensorHom_diagram_id, eqToHom_diagram (by omega), diagram_comp, hl,
      h, diagram_cast, diagram_id]
    simp

instance hasRightDual (X : TLCat δ) : HasRightDual X where
  rightDual := X

instance : RightRigidCategory (TLCat δ) where

end TLCat

namespace TL

variable {R : Type u} [CommRing R] {δ : R} {n m : ℕ}

/-- The dual of a diagram is the diagram turned by a half turn. -/
theorem rightAdjointMate_diagram (D : PlanarMatching n m) :
    (diagram δ D)ᘁ = diagram δ D.rotate := by
  refine whiskerRight_comp_evaluation_injective (X := TLCat.of δ n) ?_
  rw [rightAdjointMate_comp_evaluation]
  change TL.tensorHom δ (𝟙 (TLCat.of δ m)) _ ≫ diagram δ (PlanarMatching.nestedCap m) =
    TL.tensorHom δ _ (𝟙 (TLCat.of δ n)) ≫ diagram δ (PlanarMatching.nestedCap n)
  rw [tensorHom_id_diagram, tensorHom_diagram_id, diagram_comp, diagram_comp,
    PlanarMatching.loopCount_id_tensor_nestedCap, PlanarMatching.loopCount_tensor_id_nestedCap,
    PlanarMatching.id_tensor_comp_nestedCap]
  rfl

variable {X Y : TLCat δ}

/-- Taking the dual morphism is additive. -/
theorem rightAdjointMate_add (f g : X ⟶ Y) : (f + g)ᘁ = fᘁ + gᘁ := by
  refine whiskerRight_comp_evaluation_injective (X := X) ?_
  simp [rightAdjointMate_comp_evaluation, MonoidalPreadditive.add_whiskerRight,
    MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp]

/-- Taking the dual morphism commutes with scalars. -/
theorem rightAdjointMate_smul (r : R) (f : X ⟶ Y) : (r • f)ᘁ = r • fᘁ := by
  refine whiskerRight_comp_evaluation_injective (X := X) ?_
  simp [rightAdjointMate_comp_evaluation]

/-- The dual of the zero morphism is zero. -/
theorem rightAdjointMate_zero : (0 : X ⟶ Y)ᘁ = 0 := by
  simpa using rightAdjointMate_smul (0 : R) (0 : X ⟶ Y)

/-- The double dual of a morphism is the morphism. -/
theorem rightAdjointMate_rightAdjointMate (f : X ⟶ Y) : ((fᘁ)ᘁ : X ⟶ Y) = f := by
  obtain ⟨n⟩ := X
  obtain ⟨m⟩ := Y
  induction f using hom_induction with
  | h0 => simp [rightAdjointMate_zero]
  | hadd f g hf hg => simp only [rightAdjointMate_add, hf, hg]
  | hsingle D a =>
    simp only [rightAdjointMate_smul, rightAdjointMate_diagram, PlanarMatching.rotate_rotate]

/-- The dual of an equality morphism is the inverse equality morphism. -/
theorem rightAdjointMate_eqToHom {X Y : TLCat δ} (h : X = Y) :
    (eqToHom h)ᘁ = (eqToHom h.symm : Y ⟶ X) := by
  subst h
  exact rightAdjointMate_id

/-- The comparison of the dual of a tensor product is an equality morphism. -/
theorem rightDualTensorIso_hom (X Y : TLCat δ) :
    (rightDualTensorIso X Y).hom = eqToHom (of_congr (add_comm X.n Y.n)) := by
  obtain ⟨n⟩ := X
  obtain ⟨m⟩ := Y
  refine @whiskerRight_comp_evaluation_injective _ _ _ (TLCat.of δ n ⊗ TLCat.of δ m)
    (TLCat.of δ m ⊗ TLCat.of δ n) _ ExactPairing.tensor _ _ ?_
  rw [rightDualTensorIso, rightDualIso_hom_whiskerRight_comp_evaluation,
    ExactPairing.tensor_evaluation]
  change diagram δ (PlanarMatching.nestedCap (n + m)) = _
  rw [← PlanarMatching.bend_id_tensor_nestedCap, ← eqToHom_diagram (by omega)]
  simp only [monoidalComp, MonoidalCoherence.iso, Iso.trans_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.symm_hom, Iso.refl_hom]
  change _ = tensorHom δ (eqToHom (of_congr (add_comm n m))) (𝟙 (TLCat.of δ (n + m))) ≫
    𝟙 (TLCat.of δ (m + n + (n + m))) ≫
    (eqToHom (of_congr (add_assoc m n (n + m))) ≫ tensorHom δ (𝟙 (TLCat.of δ m))
      (tensorHom δ (𝟙 (TLCat.of δ n)) (𝟙 (TLCat.of δ (n + m))) ≫
        eqToHom (of_congr (add_assoc n n m).symm))) ≫
    tensorHom δ (𝟙 (TLCat.of δ m))
      (tensorHom δ (diagram δ (PlanarMatching.nestedCap n)) (𝟙 (TLCat.of δ m))) ≫
    tensorHom δ (𝟙 (TLCat.of δ m)) (eqToHom (of_congr (zero_add m)) ≫ 𝟙 (TLCat.of δ m)) ≫
    diagram δ (PlanarMatching.nestedCap m)
  have h : diagram δ ((PlanarMatching.id m).tensor (PlanarMatching.nestedCap n)).bend =
      tensorHom δ (tensorHom δ (𝟙 (TLCat.of δ m)) (diagram δ (PlanarMatching.nestedCap n)))
        (𝟙 (TLCat.of δ m)) ≫ diagram δ (PlanarMatching.nestedCap m) := by
    rw [tensorHom_id_diagram, tensorHom_diagram_id, diagram_comp]
    erw [PlanarMatching.loopCount_tensor_id_nestedCap]
    rw [pow_zero, one_smul]
    rfl
  rw [h, tensorHom_assoc]
  simp [eqToHom_tensorHom_id, id_tensorHom_eqToHom, tensorHom_id_id]

end TL

namespace TLCat

variable {R : Type u} [CommRing R] {δ : R}

/-- The identities are a pivotal structure. -/
instance pivotal : PivotalCategory (TLCat δ) where
  pivotalIso X := Iso.refl X
  pivotalIso_naturality f :=
    (Category.comp_id f).trans ((TL.rightAdjointMate_rightAdjointMate f).symm.trans
      (Category.id_comp _).symm)
  pivotalIso_tensor X Y := by
    change 𝟙 (TLCat.of δ (X.n + Y.n)) ≫ ((rightDualTensorIso X Y).invᘁ ≫
      (rightDualTensorIso Y X).hom) = TL.tensorHom δ (𝟙 X) (𝟙 Y)
    have hinv : (rightDualTensorIso X Y).inv = eqToHom (TL.of_congr (add_comm Y.n X.n)) := by
      rw [← cancel_mono (rightDualTensorIso X Y).hom, Iso.inv_hom_id, TL.rightDualTensorIso_hom]
      exact ((eqToHom_trans (C := TLCat δ) _ _).trans (eqToHom_refl _ rfl)).symm
    rw [hinv, TL.rightAdjointMate_eqToHom, TL.rightDualTensorIso_hom, eqToHom_trans, eqToHom_refl,
      Category.comp_id]
    exact (TL.tensorHom_id_id).symm

end TLCat

namespace TL

variable {R : Type u} [CommRing R] {δ : R}

/-- The trace of the pivotal category is the closure trace. -/
theorem catTrace_eq_closureTrace_smul {X : TLCat δ} (f : X ⟶ X) :
    catTrace f = closureTrace f • 𝟙 (𝟙_ (TLCat δ)) := by
  obtain ⟨n⟩ := X
  have key : ∀ g : TLCat.of δ n ⟶ TLCat.of δ n,
      catTrace g = diagram δ (PlanarMatching.nestedCup n) ≫
        tensorHom δ g (𝟙 (TLCat.of δ n)) ≫ diagram δ (PlanarMatching.nestedCap n) :=
    fun g => by
      change _ ≫ tensorHom δ (g ≫ 𝟙 _) _ ≫ _ = _
      rw [Category.comp_id]
      rfl
  rw [key]
  induction f using hom_induction with
  | h0 => simp [zero_tensorHom]
  | hadd f g hf hg => simp [add_tensorHom, add_smul, hf, hg]
  | hsingle D a =>
    simp only [smul_tensorHom, Linear.smul_comp, Linear.comp_smul, map_smul, smul_assoc]
    congr 1
    rw [tensorHom_diagram_id, diagram_comp, PlanarMatching.loopCount_tensor_id_nestedCap,
      pow_zero, one_smul, closureTrace_diagram]
    refine (diagram_comp δ _ _).trans ?_
    exact (congrArg₂ (fun l E => δ ^ l • diagram δ E) (PlanarMatching.loopCount_nestedCup_bend D)
      (PlanarMatching.nestedCup_comp_bend D)).trans rfl

/-- Negligibility by the closure trace is negligibility in the pivotal category. -/
theorem isNegligible_iff_pivotal {X Y : TLCat δ} (f : X ⟶ Y) :
    TL.IsNegligible f ↔ Canon.IsNegligible f := by
  refine forall_congr' fun g => ?_
  rw [catTrace_eq_closureTrace_smul]
  refine ⟨fun h => by rw [h, zero_smul], fun h => ?_⟩
  have := congrArg
    (fun e : TLCat.of δ 0 ⟶ TLCat.of δ 0 => (basis δ 0 0).repr e (PlanarMatching.id 0)) h
  rw [show 𝟙 (𝟙_ (TLCat δ)) = basis δ 0 0 (PlanarMatching.id 0) from
    (basis_apply δ (PlanarMatching.id 0)).symm] at this
  simpa [← basis_apply] using this

end TL

end Canon
