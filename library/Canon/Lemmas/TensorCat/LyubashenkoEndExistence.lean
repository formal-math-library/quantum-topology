/-
Existence of Lyubashenko's end in a finite ribbon tensor category.
-/
import Canon.CategoryTheory.Monoidal.Ribbon.LyubashenkoEnd
import Canon.CategoryTheory.Monoidal.Rigid.Tensor
import Canon.Lemmas.CategoryTheory.DualityFunctor
import Canon.Lemmas.Pivotal.RigidDuals
import Canon.Lemmas.TensorCat.DrinfeldMorphism
import Canon.Lemmas.TensorCat.Finite.Morita

/-!
# The end `∫_X X ⊗ Xᘁ` of a finite ribbon tensor category exists

Let `C` be a braided rigid linear abelian category with finite-dimensional morphism spaces and a
projective object `P` whose finite sums cover every object.  The end of `(X, Y) ↦ X ⊗ Yᘁ` is then
a kernel of a map `P ⊗ Pᘁ ⟶ ⨁ P ⊗ Pᘁ`, one summand for each member of a basis of `End P`:
a family at `P` compatible with all endomorphisms of `P` extends uniquely to a wedge, because
every object is a cokernel of a map between finite sums of copies of `P` and the tensor product
is exact (`EndConstruction.exists_extend`, `EndConstruction.wedge_ext`).

The structure morphisms of Lyubashenko's Hopf algebra are then defined by the universal
property (`LyubashenkoEnd.nonempty_of_isFiniteAbelian`), and the pairs of
projections of any end are jointly monic (`LyubashenkoEnd.tensorHom_π_ext`).  No restriction is put on the universes
of the objects and of the morphisms.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory ExactPairing

namespace CategoryTheory.RibbonCategory.EndConstruction

section Exact

variable {C : Type u} [Category.{v} C]

/-- A right adjoint functor carries the kernel of a morphism to a weak kernel of its image. -/
theorem exists_lift_kernel_ι_map [Preadditive C] [HasKernels C] {L R : C ⥤ C} (adj : L ⊣ R)
    [L.Additive] {A B M : C} (f : A ⟶ B) (u : M ⟶ R.obj A) (hu : u ≫ R.map f = 0) :
    ∃ w : M ⟶ R.obj (kernel f), w ≫ R.map (kernel.ι f) = u := by
  have h : (adj.homEquiv M A).symm u ≫ f = 0 := by
    rw [← Adjunction.homEquiv_naturality_right_symm, hu, Adjunction.homEquiv_counit,
      Functor.map_zero, zero_comp]
  refine ⟨adj.homEquiv M (kernel f) (kernel.lift f _ h), ?_⟩
  rw [← Adjunction.homEquiv_naturality_right, kernel.lift_ι, Equiv.apply_symm_apply]

/-- A right adjoint functor preserves weak kernels. -/
theorem exists_factor_map [Preadditive C] {L R : C ⥤ C} (adj : L ⊣ R) [L.Additive] {A B B' : C}
    (i : A ⟶ B) (j : B ⟶ B')
    (h : ∀ (W : C) (a : W ⟶ B), a ≫ j = 0 → ∃ a' : W ⟶ A, a' ≫ i = a)
    {M : C} (u : M ⟶ R.obj B) (hu : u ≫ R.map j = 0) :
    ∃ u' : M ⟶ R.obj A, u' ≫ R.map i = u := by
  obtain ⟨a, ha⟩ := h _ ((adj.homEquiv M B).symm u)
    (by rw [← Adjunction.homEquiv_naturality_right_symm, hu, Adjunction.homEquiv_counit,
      Functor.map_zero, zero_comp])
  refine ⟨adj.homEquiv M A a, ?_⟩
  rw [← Adjunction.homEquiv_naturality_right, ha, Equiv.apply_symm_apply]

variable [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

omit [BraidedCategory C] in
/-- Tensoring on the left in a right rigid category preserves monomorphisms. -/
theorem mono_whiskerLeft (Z : C) {A B : C} (f : A ⟶ B) [Mono f] : Mono (Z ◁ f) :=
  have := Functor.preservesMonomorphisms_of_adjunction (tensorLeftAdjunction Z (Zᘁ : C))
  inferInstanceAs (Mono ((tensorLeft Z).map f))

/-- Tensoring on the right preserves monomorphisms. -/
theorem mono_whiskerRight (Z : C) {A B : C} (f : A ⟶ B) [Mono f] : Mono (f ▷ Z) :=
  letI := BraidedCategory.exactPairing_swap Z (Zᘁ : C)
  have := Functor.preservesMonomorphisms_of_adjunction (tensorRightAdjunction (Zᘁ : C) Z)
  inferInstanceAs (Mono ((tensorRight Z).map f))

/-- Tensoring on the left preserves epimorphisms. -/
theorem epi_whiskerLeft (Z : C) {A B : C} (f : A ⟶ B) [Epi f] : Epi (Z ◁ f) :=
  letI := BraidedCategory.exactPairing_swap Z (Zᘁ : C)
  have := Functor.preservesEpimorphisms_of_adjunction (tensorLeftAdjunction (Zᘁ : C) Z)
  inferInstanceAs (Epi ((tensorLeft Z).map f))

/-- The dual of an epimorphism is a monomorphism. -/
theorem mono_rightAdjointMate {Q X : C} (q : Q ⟶ X) [Epi q] : Mono (rightAdjointMate q) where
  right_cancellation {W} a b hab := by
    have := epi_whiskerLeft W q
    apply Pivotal.RigidDuals.eq_of_whiskerRight_comp_evaluation_eq (B := X)
    rw [← cancel_epi (W ◁ q), whisker_exchange_assoc, whisker_exchange_assoc,
      ← rightAdjointMate_comp_evaluation, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
      hab]

variable [Abelian C] [MonoidalPreadditive C]

/-- The dual of a cokernel is a weak kernel of the dual. -/
theorem exists_factor_rightAdjointMate {R Q X : C} (r : R ⟶ Q) (q : Q ⟶ X)
    (h : ∀ (Z : C) (c : Q ⟶ Z), r ≫ c = 0 → ∃ c' : X ⟶ Z, q ≫ c' = c)
    {W : C} (a : W ⟶ (Qᘁ : C)) (ha : a ≫ rᘁ = 0) :
    ∃ a' : W ⟶ (Xᘁ : C), a' ≫ qᘁ = a := by
  let _ := BraidedCategory.exactPairing_swap W (Wᘁ : C)
  let adj := tensorLeftAdjunction (Wᘁ : C) W
  let c : W ⊗ Q ⟶ 𝟙_ C := a ▷ Q ≫ ε_ Q (Qᘁ : C)
  have hc : W ◁ r ≫ c = 0 := by
    rw [whisker_exchange_assoc, ← rightAdjointMate_comp_evaluation,
      ← comp_whiskerRight_assoc, ha, MonoidalPreadditive.zero_whiskerRight, zero_comp]
  obtain ⟨b, hb⟩ := h _ (adj.homEquiv Q (𝟙_ C) c) (by
    rw [← Adjunction.homEquiv_naturality_left]
    change adj.homEquiv _ _ (W ◁ r ≫ c) = 0
    rw [hc, Adjunction.homEquiv_unit, Functor.map_zero, comp_zero])
  let b' : W ⊗ X ⟶ 𝟙_ C := (adj.homEquiv X (𝟙_ C)).symm b
  have hb' : W ◁ q ≫ b' = c := by
    have := congrArg (adj.homEquiv Q (𝟙_ C)).symm hb
    rwa [Adjunction.homEquiv_naturality_left_symm, Equiv.symm_apply_apply] at this
  let a' : W ⟶ (Xᘁ : C) := 𝟙 _ ⊗≫ W ◁ η_ X (Xᘁ : C) ⊗≫ b' ▷ (Xᘁ : C) ⊗≫ 𝟙 _
  have hev : a' ▷ X ≫ ε_ X (Xᘁ : C) = b' := by
    calc a' ▷ X ≫ ε_ X (Xᘁ : C)
        = 𝟙 _ ⊗≫ W ◁ η_ X (Xᘁ : C) ▷ X ⊗≫
          (b' ▷ ((Xᘁ : C) ⊗ X) ≫ (𝟙_ C) ◁ ε_ X (Xᘁ : C)) ⊗≫ 𝟙 _ := by
          simp only [a']; monoidal
      _ = 𝟙 _ ⊗≫ W ◁ (η_ X (Xᘁ : C) ▷ X ⊗≫ X ◁ ε_ X (Xᘁ : C)) ⊗≫ b' ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; monoidal
      _ = b' := by
          rw [ExactPairing.evaluation_coevaluation'']; monoidal
  refine ⟨a', Pivotal.RigidDuals.eq_of_whiskerRight_comp_evaluation_eq (B := Q) ?_⟩
  rw [comp_whiskerRight, Category.assoc, rightAdjointMate_comp_evaluation,
    ← whisker_exchange_assoc, hev, hb']

omit [BraidedCategory C] in
/-- The dual of a finite sum of morphisms is the sum of the duals. -/
theorem rightAdjointMate_sum {ι : Type*} (s : Finset ι) {X Y : C} (f : ι → (X ⟶ Y)) :
    (∑ i ∈ s, f i)ᘁ = ∑ i ∈ s, (f i)ᘁ :=
  map_sum (AddMonoidHom.mk' (fun g : X ⟶ Y => gᘁ) rightAdjointMate_add) f s

end Exact

section Extend

attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [BraidedCategory C] [RightRigidCategory C] (P : C)

omit [MonoidalCategory C] [MonoidalPreadditive C] [BraidedCategory C] [RightRigidCategory C] in
/-- If a projective object detects zero objects, every object with finitely generated morphisms
from it receives an epimorphism from a finite sum of its copies. -/
theorem exists_cover_of_detecting (k : Type w) [Field k] [Linear k C] [Projective P]
    (hdet : ∀ X : C, (∀ g : P ⟶ X, g = 0) → IsZero X) (X : C)
    [FiniteDimensional k (P ⟶ X)] :
    ∃ (n : ℕ) (q : (⨁ fun _ : Fin n => P) ⟶ X), Epi q := by
  let b := Module.finBasis k (P ⟶ X)
  refine ⟨_, biproduct.desc fun i => b i,
    Abelian.epi_of_cokernel_π_eq_zero _ ((hdet _ fun g => ?_).eq_of_tgt _ _)⟩
  rw [← Projective.factorThru_comp g (cokernel.π (biproduct.desc fun i => b i)),
    ← b.sum_repr (Projective.factorThru g (cokernel.π (biproduct.desc fun i => b i))),
    Preadditive.sum_comp]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Linear.smul_comp, show b i = biproduct.ι (fun _ => P) i ≫ biproduct.desc fun i => b i by
    simp, Category.assoc, cokernel.condition, comp_zero, smul_zero]

variable {P} (hgen : ∀ X : C, ∃ (n : ℕ) (q : (⨁ fun _ : Fin n => P) ⟶ X), Epi q)

include hgen in
/-- Two wedges into the image of `X ⊗ Xᘁ` under an additive functor preserving monomorphisms
agree as soon as they agree at `P`. -/
theorem wedge_ext {F : C ⥤ C} [F.Additive] (hF : ∀ {A B : C} (i : A ⟶ B), Mono i → Mono (F.map i))
    {M : C} {g g' : ∀ X : C, M ⟶ F.obj (X ⊗ (Xᘁ : C))}
    (hg : ∀ {X Y : C} (f : X ⟶ Y), g X ≫ F.map (f ▷ (Xᘁ : C)) = g Y ≫ F.map (Y ◁ fᘁ))
    (hg' : ∀ {X Y : C} (f : X ⟶ Y), g' X ≫ F.map (f ▷ (Xᘁ : C)) = g' Y ≫ F.map (Y ◁ fᘁ))
    (h : g P = g' P) (X : C) : g X = g' X := by
  obtain ⟨n, q, _⟩ := hgen X
  have := mono_rightAdjointMate q
  have := hF _ (mono_whiskerLeft X (rightAdjointMate q))
  have hQ : g (⨁ fun _ : Fin n => P) = g' (⨁ fun _ : Fin n => P) := by
    have hone : 𝟙 ((⨁ fun _ : Fin n => P) ⊗ ((⨁ fun _ : Fin n => P)ᘁ : C)) =
        ∑ a, (⨁ fun _ : Fin n => P) ◁ (biproduct.ι (fun _ : Fin n => P) a)ᘁ ≫
          (⨁ fun _ : Fin n => P) ◁ (biproduct.π (fun _ : Fin n => P) a)ᘁ := by
      simp only [← MonoidalCategory.whiskerLeft_comp, ← comp_rightAdjointMate, ← whiskerLeft_sum,
        ← rightAdjointMate_sum, biproduct.total, rightAdjointMate_id,
        MonoidalCategory.whiskerLeft_id]
    rw [← Category.comp_id (g _), ← Category.comp_id (g' _), ← F.map_id, hone, F.map_sum,
      Preadditive.comp_sum, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [F.map_comp, ← reassoc_of% hg, ← reassoc_of% hg', h]
  rw [← cancel_mono (F.map (X ◁ rightAdjointMate q)), ← hg q, ← hg' q, hQ]

include hgen in
/-- A morphism into `P ⊗ Pᘁ` compatible with every endomorphism of `P` extends to a wedge. -/
theorem exists_extend [Projective P] {M : C} (g : M ⟶ P ⊗ (Pᘁ : C))
    (hg : ∀ f : P ⟶ P, g ≫ f ▷ (Pᘁ : C) = g ≫ P ◁ fᘁ) :
    ∃ G : ∀ X : C, M ⟶ X ⊗ (Xᘁ : C),
      (∀ {X Y : C} (f : X ⟶ Y), G X ≫ f ▷ (Xᘁ : C) = G Y ≫ Y ◁ fᘁ) ∧ G P = g := by
  classical
  -- the extension to the sums of copies of `P`
  let GQ : ∀ n : ℕ, M ⟶ (⨁ fun _ : Fin n => P) ⊗ ((⨁ fun _ : Fin n => P)ᘁ : C) := fun n =>
    ∑ a, g ≫ biproduct.ι (fun _ : Fin n => P) a ▷ (Pᘁ : C) ≫
      _ ◁ (biproduct.π (fun _ : Fin n => P) a)ᘁ
  have key : ∀ (m : ℕ) (h : P ⟶ ⨁ fun _ : Fin m => P),
      g ≫ h ▷ (Pᘁ : C) = GQ m ≫ _ ◁ hᘁ := by
    intro m h
    simp only [GQ, Preadditive.sum_comp, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
      ← comp_rightAdjointMate]
    simp only [← whisker_exchange, reassoc_of% (hg _).symm]
    simp only [← comp_whiskerRight, ← Preadditive.comp_sum, ← sum_whiskerRight, Category.assoc,
      biproduct.total, Category.comp_id]
  have hQQ : ∀ {n m : ℕ} (f : (⨁ fun _ : Fin n => P) ⟶ ⨁ fun _ : Fin m => P),
      GQ n ≫ f ▷ _ = GQ m ≫ _ ◁ fᘁ := by
    intro n m f
    have hone : 𝟙 ((⨁ fun _ : Fin m => P) ⊗ ((⨁ fun _ : Fin n => P)ᘁ : C)) =
        ∑ a, (⨁ fun _ : Fin m => P) ◁ (biproduct.ι (fun _ : Fin n => P) a)ᘁ ≫
          (⨁ fun _ : Fin m => P) ◁ (biproduct.π (fun _ : Fin n => P) a)ᘁ := by
      simp only [← MonoidalCategory.whiskerLeft_comp, ← comp_rightAdjointMate, ← whiskerLeft_sum,
        ← rightAdjointMate_sum, biproduct.total, rightAdjointMate_id,
        MonoidalCategory.whiskerLeft_id]
    rw [← Category.comp_id (GQ n ≫ _), ← Category.comp_id (GQ m ≫ _), hone, Preadditive.comp_sum,
      Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Category.assoc, ← whisker_exchange_assoc, ← reassoc_of% key n,
      ← comp_whiskerRight_assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← comp_rightAdjointMate, reassoc_of% key m]
  have hQP : ∀ (n : ℕ) (q : (⨁ fun _ : Fin n => P) ⟶ P),
      GQ n ≫ q ▷ _ = g ≫ P ◁ qᘁ := by
    intro n q
    simp only [GQ, Preadditive.sum_comp, Category.assoc, whisker_exchange,
      ← comp_whiskerRight_assoc, reassoc_of% hg, ← MonoidalCategory.whiskerLeft_comp,
      ← comp_rightAdjointMate]
    simp only [← Preadditive.comp_sum, ← whiskerLeft_sum, ← rightAdjointMate_sum,
      ← Category.assoc, ← Preadditive.sum_comp, biproduct.total, Category.id_comp]
  -- presentations
  choose n q hq using hgen
  have hex : ∀ X : C, ∃ u : M ⟶ X ⊗ (Xᘁ : C), u ≫ X ◁ (q X)ᘁ = GQ (n X) ≫ q X ▷ _ := by
    intro X
    have := hq (kernel (q X))
    refine exists_factor_map (tensorLeftAdjunction X (Xᘁ : C)) (rightAdjointMate (q X))
      (rightAdjointMate (q (kernel (q X)) ≫ kernel.ι (q X)))
      (fun W a ha => exists_factor_rightAdjointMate _ (q X) (fun Z c hc => ?_) a ha)
      (R := tensorLeft X) _ ?_
    · have := hq X
      refine ⟨Abelian.epiDesc (q X) c ?_, Abelian.comp_epiDesc _ _ _⟩
      rwa [← cancel_epi (q (kernel (q X))), comp_zero, ← Category.assoc]
    · change (GQ (n X) ≫ q X ▷ _) ≫ X ◁ _ = 0
      rw [Category.assoc, ← whisker_exchange, ← reassoc_of% hQQ, ← comp_whiskerRight,
        Category.assoc, kernel.condition, comp_zero, MonoidalPreadditive.zero_whiskerRight,
        comp_zero]
  choose G hG using hex
  refine ⟨G, fun {X Y} f => ?_, ?_⟩
  · have := TensorCat.projective_biproduct fun _ : Fin (n X) => P
    have := hq Y
    have := hq X
    have hf := Projective.factorThru_comp (q X ≫ f) (q Y)
    have := mono_rightAdjointMate (q X)
    have := mono_whiskerLeft Y (rightAdjointMate (q X))
    rw [← cancel_mono (Y ◁ rightAdjointMate (q X)), Category.assoc, ← whisker_exchange,
      reassoc_of% hG, ← comp_whiskerRight, ← hf, comp_whiskerRight, reassoc_of% hQQ, whisker_exchange,
      ← reassoc_of% hG, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
      ← comp_rightAdjointMate, hf, comp_rightAdjointMate, MonoidalCategory.whiskerLeft_comp]
  · have := hq P
    have := mono_rightAdjointMate (q P)
    have := mono_whiskerLeft P (rightAdjointMate (q P))
    rw [← cancel_mono (P ◁ rightAdjointMate (q P)), hG, hQP]

end Extend

section Maps

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A dual of the unit object is the unit object: its coevaluation is invertible. -/
theorem isIso_coevaluation_unit (D : C) [ExactPairing (𝟙_ C) D] : IsIso (η_ (𝟙_ C) D) := by
  refine ⟨(λ_ D).hom ≫ (ρ_ D).inv ≫ ε_ (𝟙_ C) D, ?_, ?_⟩
  · calc η_ (𝟙_ C) D ≫ (λ_ D).hom ≫ (ρ_ D).inv ≫ ε_ (𝟙_ C) D
        = 𝟙 _ ⊗≫ (η_ (𝟙_ C) D ▷ 𝟙_ C ≫ (α_ _ _ _).hom ≫ 𝟙_ C ◁ ε_ (𝟙_ C) D) ⊗≫ 𝟙 _ := by
          monoidal
      _ = _ := by rw [ExactPairing.evaluation_coevaluation]; monoidal
  · calc ((λ_ D).hom ≫ (ρ_ D).inv ≫ ε_ (𝟙_ C) D) ≫ η_ (𝟙_ C) D
        = 𝟙 _ ⊗≫ (ε_ (𝟙_ C) D ▷ 𝟙_ C ≫ 𝟙_ C ◁ η_ (𝟙_ C) D) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (D ◁ η_ (𝟙_ C) D ≫ (α_ _ _ _).inv ≫ ε_ (𝟙_ C) D ▷ D) ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; monoidal
      _ = _ := by rw [ExactPairing.coevaluation_evaluation]; monoidal

variable [RightRigidCategory C]

/-- Evaluation of the inner factors of `(A ⊗ Xᘁ) ⊗ (X ⊗ Z)`. -/
def innerEval (A X Z : C) : (A ⊗ (Xᘁ : C)) ⊗ (X ⊗ Z) ⟶ A ⊗ Z :=
  (α_ A (Xᘁ : C) (X ⊗ Z)).hom ≫ A ◁ (α_ (Xᘁ : C) X Z).inv ≫ A ◁ (ε_ X (Xᘁ : C) ▷ Z) ≫
    A ◁ (λ_ Z).hom

theorem innerEval_naturality_left {A B : C} (a : A ⟶ B) (X Z : C) :
    (a ▷ (Xᘁ : C)) ▷ (X ⊗ Z) ≫ innerEval B X Z = innerEval A X Z ≫ a ▷ Z := by
  simp only [innerEval, Category.assoc, associator_naturality_left_assoc, ← whisker_exchange,
    ← whisker_exchange_assoc]

theorem innerEval_naturality_right (A X : C) {Z W : C} (b : Z ⟶ W) :
    (A ⊗ (Xᘁ : C)) ◁ (X ◁ b) ≫ innerEval A X W = innerEval A X Z ≫ A ◁ b := by
  simp only [innerEval, Category.assoc, associator_naturality_right_assoc,
    ← MonoidalCategory.whiskerLeft_comp, associator_inv_naturality_right_assoc,
    whisker_exchange_assoc, leftUnitor_naturality]

theorem innerEval_slide (A Z : C) {X Y : C} (f : X ⟶ Y) :
    (A ◁ fᘁ) ▷ (X ⊗ Z) ≫ innerEval A X Z = (A ⊗ (Yᘁ : C)) ◁ (f ▷ Z) ≫ innerEval A Y Z := by
  simp only [innerEval, associator_naturality_middle_assoc, associator_naturality_right_assoc,
    ← MonoidalCategory.whiskerLeft_comp, associator_inv_naturality_left_assoc,
    associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
    rightAdjointMate_comp_evaluation]

variable [BraidedCategory C]

omit [RightRigidCategory C] in
/-- The rearrangement of `(A ⊗ B) ⊗ (B' ⊗ A')` as `(A ⊗ A') ⊗ (B ⊗ B')` by the braiding. -/
def interchange (A B B' A' : C) : (A ⊗ B) ⊗ (B' ⊗ A') ⟶ (A ⊗ A') ⊗ (B ⊗ B') :=
  (α_ A B (B' ⊗ A')).hom ≫ A ◁ (α_ B B' A').inv ≫ A ◁ (β_ (B ⊗ B') A').hom ≫
    (α_ A A' (B ⊗ B')).inv

omit [RightRigidCategory C] in
theorem interchange_naturality {A₁ A₂ B₁ B₂ C₁ C₂ D₁ D₂ : C} (a : A₁ ⟶ A₂) (b : B₁ ⟶ B₂)
    (c : C₁ ⟶ C₂) (d : D₁ ⟶ D₂) :
    ((a ⊗ₘ b) ⊗ₘ (c ⊗ₘ d)) ≫ interchange A₂ B₂ C₂ D₂ =
      interchange A₁ B₁ C₁ D₁ ≫ ((a ⊗ₘ d) ⊗ₘ (b ⊗ₘ c)) := by
  simp only [interchange, Category.assoc]
  rw [associator_naturality_assoc, ← associator_inv_naturality, ← id_tensorHom,
    ← id_tensorHom, ← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
    associator_inv_naturality, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc]
  simp only [Category.assoc, BraidedCategory.braiding_naturality, Category.comp_id,
    Category.id_comp]

/-- The map whose composite with `π_{X ⊗ Y}` is the coproduct followed by `π_X ⊗ π_Y`. -/
def comulMap (X Y : C) :
    (X ⊗ Y) ⊗ ((X ⊗ Y)ᘁ : C) ⟶ (X ⊗ (Xᘁ : C)) ⊗ (Y ⊗ (Yᘁ : C)) :=
  (X ⊗ Y) ◁ (rightDualTensorIso X Y).hom ≫ interchange X Y (Yᘁ : C) (Xᘁ : C)

/-- A family `π` that is a wedge gives a wedge in the first variable of the coproduct. -/
theorem comulMap_wedge_fst {E : C} (π : ∀ X : C, E ⟶ X ⊗ (Xᘁ : C))
    (hπ : ∀ {X Y : C} (f : X ⟶ Y), π X ≫ f ▷ (Xᘁ : C) = π Y ≫ Y ◁ fᘁ) {X X' : C} (f : X ⟶ X')
    (Y : C) :
    (π (X ⊗ Y) ≫ comulMap X Y) ≫ (f ▷ (Xᘁ : C)) ▷ (Y ⊗ (Yᘁ : C)) =
      (π (X' ⊗ Y) ≫ comulMap X' Y) ≫ (X' ◁ fᘁ) ▷ (Y ⊗ (Yᘁ : C)) := by
  have hμ : rightAdjointMate (f ▷ Y) ≫ (rightDualTensorIso X Y).hom =
      (rightDualTensorIso X' Y).hom ≫ (Yᘁ : C) ◁ rightAdjointMate f := by
    rw [← Iso.inv_comp_eq, ← Category.assoc,
      ← whiskerLeft_rightAdjointMate_comp_rightDualTensorIso_inv,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have h₁ := interchange_naturality f (𝟙 Y) (𝟙 (Yᘁ : C)) (𝟙 (Xᘁ : C))
  have h₂ := interchange_naturality (𝟙 X') (𝟙 Y) (𝟙 (Yᘁ : C)) (rightAdjointMate f)
  simp only [id_tensorHom, tensorHom_id, id_whiskerRight] at h₁ h₂
  simp only [comulMap, Category.assoc]
  rw [← h₁, whisker_exchange_assoc, reassoc_of% hπ, ← MonoidalCategory.whiskerLeft_comp_assoc,
    hμ, MonoidalCategory.whiskerLeft_comp_assoc, h₂]

/-- A family `π` that is a wedge gives a wedge in the second variable of the coproduct. -/
theorem comulMap_wedge_snd {E : C} (π : ∀ X : C, E ⟶ X ⊗ (Xᘁ : C))
    (hπ : ∀ {X Y : C} (f : X ⟶ Y), π X ≫ f ▷ (Xᘁ : C) = π Y ≫ Y ◁ fᘁ) (X : C) {Y Y' : C}
    (g : Y ⟶ Y') :
    (π (X ⊗ Y) ≫ comulMap X Y) ≫ (X ⊗ (Xᘁ : C)) ◁ (g ▷ (Yᘁ : C)) =
      (π (X ⊗ Y') ≫ comulMap X Y') ≫ (X ⊗ (Xᘁ : C)) ◁ (Y' ◁ gᘁ) := by
  have hμ : rightAdjointMate (X ◁ g) ≫ (rightDualTensorIso X Y).hom =
      (rightDualTensorIso X Y').hom ≫ rightAdjointMate g ▷ (Xᘁ : C) := by
    rw [← Iso.inv_comp_eq, ← Category.assoc,
      ← rightAdjointMate_whiskerRight_comp_rightDualTensorIso_inv,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have h₁ := interchange_naturality (𝟙 X) g (𝟙 (Yᘁ : C)) (𝟙 (Xᘁ : C))
  have h₂ := interchange_naturality (𝟙 X) (𝟙 Y') (rightAdjointMate g) (𝟙 (Xᘁ : C))
  simp only [id_tensorHom, tensorHom_id, id_whiskerRight] at h₁ h₂
  simp only [comulMap, Category.assoc]
  rw [← h₁, whisker_exchange_assoc, reassoc_of% hπ, ← MonoidalCategory.whiskerLeft_comp_assoc,
    hμ, MonoidalCategory.whiskerLeft_comp_assoc, h₂]

variable [RibbonCategory C]

/-- The pivotal map of a ribbon category is the twist followed by the Drinfeld morphism. -/
theorem canonicalPivotal_eq (X : C) :
    canonicalPivotal X = (BalancedCategory.twist X).hom ≫ TensorCat.drinfeldMorphism X :=
  rfl

/-- The pivotal map of a ribbon category is natural. -/
theorem canonicalPivotal_comp_rightAdjointMate {X Y : C} (f : X ⟶ Y) :
    f ≫ canonicalPivotal Y = canonicalPivotal X ≫ rightAdjointMate (rightAdjointMate f) := by
  rw [canonicalPivotal_eq, canonicalPivotal_eq, ← Category.assoc,
    BalancedCategory.twist_naturality, Category.assoc, TensorCat.drinfeldMorphism_naturality,
    Category.assoc]

/-- The inverse twist of `X`, the inverse braiding and the pivotal map, as a morphism
`X ⊗ W ⟶ W ⊗ Xᘁᘁ`. -/
def pivotalSwap (X W : C) : X ⊗ W ⟶ W ⊗ ((Xᘁ : C)ᘁ : C) :=
  (BalancedCategory.twist X).inv ▷ W ≫ (β_ W X).inv ≫ W ◁ canonicalPivotal X

instance isIso_pivotalSwap (X W : C) : IsIso (pivotalSwap X W) := by
  rw [pivotalSwap, canonicalPivotal_eq]
  infer_instance

theorem twist_inv_naturality {X Y : C} (f : X ⟶ Y) :
    f ≫ (BalancedCategory.twist Y).inv = (BalancedCategory.twist X).inv ≫ f := by
  rw [Iso.comp_inv_eq, Category.assoc, BalancedCategory.twist_naturality, Iso.inv_hom_id_assoc]

theorem pivotalSwap_naturality_left {X Y : C} (f : X ⟶ Y) (W : C) :
    f ▷ W ≫ pivotalSwap Y W = pivotalSwap X W ≫ W ◁ rightAdjointMate (rightAdjointMate f) := by
  simp only [pivotalSwap, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
    ← canonicalPivotal_comp_rightAdjointMate]
  rw [← comp_whiskerRight_assoc, twist_inv_naturality, comp_whiskerRight_assoc,
    BraidedCategory.braiding_inv_naturality_left_assoc, ← MonoidalCategory.whiskerLeft_comp]

theorem pivotalSwap_naturality_right (X : C) {W W' : C} (h : W ⟶ W') :
    X ◁ h ≫ pivotalSwap X W' = pivotalSwap X W ≫ h ▷ ((Xᘁ : C)ᘁ : C) := by
  simp only [pivotalSwap, Category.assoc, whisker_exchange_assoc,
    BraidedCategory.braiding_inv_naturality_right_assoc, ← whisker_exchange]

end Maps

section Main

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [BraidedCategory C] [RightRigidCategory C]

/-- A morphism into `A ⊗ A` killed by `d` on either factor factors through the square of the
kernel of `d`. -/
theorem exists_pair_lift {A B M : C} (d : A ⟶ B) (u : M ⟶ A ⊗ A) (h₁ : u ≫ d ▷ A = 0)
    (h₂ : u ≫ A ◁ d = 0) :
    ∃ h : M ⟶ kernel d ⊗ kernel d, h ≫ (kernel.ι d ⊗ₘ kernel.ι d) = u := by
  let _ := BraidedCategory.exactPairing_swap A (Aᘁ : C)
  obtain ⟨w, hw⟩ := exists_lift_kernel_ι_map (tensorRightAdjunction (Aᘁ : C) A) d u h₁
  simp only [Functor.flip_obj_obj, curriedTensor_obj_obj, Functor.flip_obj_map,
    curriedTensor_map_app] at w hw
  have := mono_whiskerRight B (kernel.ι d)
  have hd : w ≫ kernel d ◁ d = 0 := by
    rw [← cancel_mono (kernel.ι d ▷ B), zero_comp, Category.assoc, whisker_exchange,
      reassoc_of% hw, h₂]
  obtain ⟨h, hh⟩ := exists_lift_kernel_ι_map
    (tensorLeftAdjunction (kernel d) ((kernel d)ᘁ : C)) d w hd
  simp only [curriedTensor_obj_obj, curriedTensor_obj_map] at h hh
  exact ⟨h, by rw [MonoidalCategory.tensorHom_def', reassoc_of% hh, hw]⟩

attribute [local instance] Abelian.hasFiniteBiproducts

variable [RibbonCategory C]

/-- A braided rigid linear abelian category with finite-dimensional morphism spaces and a
projective object covering every object has Lyubashenko's end. -/
theorem nonempty_lyubashenkoEnd (k : Type w) [Field k] [Linear k C] [MonoidalLinear k C]
    (P : C) [Projective P] [FiniteDimensional k (P ⟶ P)]
    (hgen : ∀ X : C, ∃ (n : ℕ) (q : (⨁ fun _ : Fin n => P) ⟶ X), Epi q) :
    Nonempty (LyubashenkoEnd C) := by
  let b := Module.finBasis k (P ⟶ P)
  let d : P ⊗ (Pᘁ : C) ⟶ ⨁ fun _ : Fin (Module.finrank k (P ⟶ P)) => P ⊗ (Pᘁ : C) :=
    biproduct.lift fun a => b a ▷ (Pᘁ : C) - P ◁ (b a)ᘁ
  have hd : ∀ {M : C} {g : M ⟶ P ⊗ (Pᘁ : C)}, g ≫ d = 0 →
      ∀ f : P ⟶ P, g ≫ f ▷ (Pᘁ : C) = g ≫ P ◁ fᘁ := by
    intro M g hg f
    have hb : ∀ a, g ≫ b a ▷ (Pᘁ : C) = g ≫ P ◁ (b a)ᘁ := fun a => by
      have := congrArg (· ≫ biproduct.π _ a) hg
      simp only [Category.assoc, d, biproduct.lift_π, zero_comp, Preadditive.comp_sub] at this
      exact sub_eq_zero.mp this
    rw [← b.sum_repr f, sum_whiskerRight, rightAdjointMate_sum, whiskerLeft_sum,
      Preadditive.comp_sum, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [MonoidalLinear.smul_whiskerRight, rightAdjointMate_smul, MonoidalLinear.whiskerLeft_smul,
      Linear.comp_smul, Linear.comp_smul, hb]
  obtain ⟨π, hπ, hπP⟩ := exists_extend hgen (kernel.ι d) (hd (kernel.condition d))
  have : Mono (π P) := by rw [hπP]; infer_instance
  have hlift : ∀ (M : C) (g : ∀ X : C, M ⟶ X ⊗ (Xᘁ : C)),
      (∀ {X Y : C} (f : X ⟶ Y), g X ≫ f ▷ (Xᘁ : C) = g Y ≫ Y ◁ fᘁ) →
        ∃ h : M ⟶ kernel d, ∀ X, h ≫ π X = g X := by
    intro M g hg
    have hgd : g P ≫ d = 0 := by
      refine biproduct.hom_ext _ _ fun a => ?_
      simp only [Category.assoc, d, biproduct.lift_π, zero_comp, Preadditive.comp_sub]
      exact sub_eq_zero.mpr (hg (b a))
    refine ⟨kernel.lift d (g P) hgd, wedge_ext hgen (F := 𝟭 C) (fun _ h => h)
      (g := fun X => kernel.lift d (g P) hgd ≫ π X) (g' := g) (fun f => ?_) hg ?_⟩
    · simp only [Functor.id_map, Category.assoc, hπ]
    · simp only [hπP, kernel.lift_ι]
  -- the structure morphisms
  obtain ⟨mul, hmul⟩ := hlift _ (fun X => (π X ⊗ₘ π X) ≫ innerEval X X (Xᘁ : C)) fun {X Y} f => by
    simp only [Category.assoc, ← innerEval_naturality_left, ← innerEval_naturality_right]
    simp only [MonoidalCategory.tensorHom_def, Category.assoc]
    rw [ ← whisker_exchange_assoc,
      ← comp_whiskerRight_assoc, hπ, comp_whiskerRight_assoc, innerEval_slide,
      ← whisker_exchange_assoc, ← whisker_exchange_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, hπ, MonoidalCategory.whiskerLeft_comp_assoc,
      whisker_exchange_assoc]
  obtain ⟨one, hone⟩ := hlift _ (fun X => η_ X (Xᘁ : C)) fun f =>
    (coevaluation_comp_rightAdjointMate f).symm
  obtain ⟨S, hS⟩ := hlift _ (fun X => π (Xᘁ : C) ≫ inv (pivotalSwap X (Xᘁ : C))) fun {X Y} f => by
    rw [← cancel_mono (pivotalSwap Y (Xᘁ : C)), Category.assoc, Category.assoc, Category.assoc,
      Category.assoc, pivotalSwap_naturality_left, pivotalSwap_naturality_right,
      IsIso.inv_hom_id_assoc, IsIso.inv_hom_id_assoc, hπ]
  obtain ⟨θ, hθ⟩ := hlift _ (fun X => π X ≫ (BalancedCategory.twist X).hom ▷ (Xᘁ : C))
    fun {X Y} f => by
      rw [Category.assoc, ← comp_whiskerRight, ← BalancedCategory.twist_naturality,
        comp_whiskerRight, reassoc_of% hπ, Category.assoc, whisker_exchange]
  obtain ⟨θ', hθ'⟩ := hlift _ (fun X => π X ≫ (BalancedCategory.twist X).inv ▷ (Xᘁ : C))
    fun {X Y} f => by
      rw [Category.assoc, ← comp_whiskerRight, ← twist_inv_naturality, comp_whiskerRight,
        reassoc_of% hπ, Category.assoc, whisker_exchange]
  obtain ⟨Δ, hΔ⟩ : ∃ h : kernel d ⟶ kernel d ⊗ kernel d,
      h ≫ (π P ⊗ₘ π P) = π (P ⊗ P) ≫ comulMap P P := by
    rw [hπP]
    refine exists_pair_lift d _ ?_ ?_
    · rw [← Category.comp_id (_ ≫ _), ← id_whiskerRight, ← biproduct.total, sum_whiskerRight,
        Preadditive.comp_sum]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [comp_whiskerRight, Category.assoc, ← comp_whiskerRight_assoc, biproduct.lift_π]
      refine (Category.assoc _ _ _).symm.trans ?_
      rw [show (π (P ⊗ P) ≫ comulMap P P) ≫ (b a ▷ (Pᘁ : C) - P ◁ (b a)ᘁ) ▷ _ = 0 from ?_,
        zero_comp]
      change _ ≫ (tensorRight _).map _ = 0
      rw [Functor.map_sub, Preadditive.comp_sub]
      exact sub_eq_zero.mpr (comulMap_wedge_fst π hπ (b a) P)
    · rw [← Category.comp_id (_ ≫ _), ← MonoidalCategory.whiskerLeft_id, ← biproduct.total,
        whiskerLeft_sum, Preadditive.comp_sum]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc,
        ← MonoidalCategory.whiskerLeft_comp_assoc, biproduct.lift_π]
      refine (Category.assoc _ _ _).symm.trans ?_
      rw [show (π (P ⊗ P) ≫ comulMap P P) ≫ _ ◁ (b a ▷ (Pᘁ : C) - P ◁ (b a)ᘁ) = 0 from ?_,
        zero_comp]
      change _ ≫ (tensorLeft _).map _ = 0
      rw [Functor.map_sub, Preadditive.comp_sub]
      exact sub_eq_zero.mpr (comulMap_wedge_snd π hπ P (b a))
  have hΔ' : ∀ X Y : C, Δ ≫ (π X ⊗ₘ π Y) = π (X ⊗ Y) ≫ comulMap X Y := by
    have h₁ : ∀ X : C, Δ ≫ (π X ⊗ₘ π P) = π (X ⊗ P) ≫ comulMap X P :=
      wedge_ext hgen (F := tensorRight (P ⊗ (Pᘁ : C)))
        (fun i _ => mono_whiskerRight _ i)
        (g := fun X => Δ ≫ (π X ⊗ₘ π P)) (g' := fun X => π (X ⊗ P) ≫ comulMap X P)
        (fun {X Y} f => by
          simp only [Functor.flip_obj_map, curriedTensor_map_app, Category.assoc,
            ← tensorHom_id _ (P ⊗ (Pᘁ : C)), tensorHom_comp_tensorHom, hπ, Category.comp_id])
        (fun f => comulMap_wedge_fst π hπ f P) hΔ
    intro X
    exact wedge_ext hgen (F := tensorLeft (X ⊗ (Xᘁ : C))) (fun i _ => mono_whiskerLeft _ i)
        (g := fun Y => Δ ≫ (π X ⊗ₘ π Y)) (g' := fun Y => π (X ⊗ Y) ≫ comulMap X Y)
        (fun {Y Z} f => by
          simp only [curriedTensor_obj_map, Category.assoc, ← id_tensorHom (X ⊗ (Xᘁ : C)),
            tensorHom_comp_tensorHom, hπ, Category.comp_id])
        (fun g => comulMap_wedge_snd π hπ X g) (h₁ X)
  exact ⟨{
    obj := kernel d
    π := π
    dinatural := hπ
    universal := fun M g hg => by
      obtain ⟨h, hh⟩ := hlift M g hg
      exact ⟨h, hh, fun h' hh' => by rw [← cancel_mono (π P), hh, hh']⟩
    mul := mul
    mul_π := hmul
    one := one
    one_π := hone
    counit := π (𝟙_ C) ≫
      @inv _ _ _ _ _ (@isIso_coevaluation_unit C _ _ _
        (RightRigidCategory.rightDual (𝟙_ C)).exact)
    counit_π := by
      rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    comul := Δ
    comul_π := fun X Y => by
      rw [hΔ', comulMap, interchange]
    antipode := S
    antipode_π := fun X => by
      rw [reassoc_of% hS]
      exact (congrArg (π (Xᘁ : C) ≫ ·) (IsIso.inv_hom_id (pivotalSwap X (Xᘁ : C)))).trans
        (Category.comp_id _)
    ribbon :=
      { hom := θ
        inv := θ'
        hom_inv_id := by
          rw [← cancel_mono (π P), Category.assoc, hθ', reassoc_of% hθ, ← comp_whiskerRight,
            Iso.hom_inv_id, id_whiskerRight, Category.comp_id, Category.id_comp]
        inv_hom_id := by
          rw [← cancel_mono (π P), Category.assoc, hθ, reassoc_of% hθ', ← comp_whiskerRight,
            Iso.inv_hom_id, id_whiskerRight, Category.comp_id, Category.id_comp] }
    ribbon_π := hθ }⟩

/-- The pairs of projections of an end are jointly monic when a projective object covers every
object. -/
theorem tensorHom_π_ext {P : C}
    (hgen : ∀ X : C, ∃ (n : ℕ) (q : (⨁ fun _ : Fin n => P) ⟶ X), Epi q)
    (E : LyubashenkoEnd C) {M : C} {f g : M ⟶ E.obj ⊗ E.obj}
    (h : ∀ X Y : C, f ≫ (E.π X ⊗ₘ E.π Y) = g ≫ (E.π X ⊗ₘ E.π Y)) : f = g := by
  have hπ : Mono (E.π P) := ⟨fun {W} a b hab => by
    obtain ⟨u, -, hu⟩ := E.universal W (fun X => b ≫ E.π X)
      (fun f => by simp only [Category.assoc, E.dinatural])
    refine (hu a fun X => wedge_ext hgen (F := 𝟭 C) (fun _ h => h)
      (g := fun X => a ≫ E.π X) (g' := fun X => b ≫ E.π X) (fun f => ?_) (fun f => ?_) hab X).trans
      (hu b fun X => rfl).symm <;> simp only [Functor.id_map, Category.assoc, E.dinatural]⟩
  have := mono_whiskerRight E.obj (E.π P)
  have := mono_whiskerLeft (P ⊗ (Pᘁ : C)) (E.π P)
  have hm : Mono (E.π P ⊗ₘ E.π P) := by rw [MonoidalCategory.tensorHom_def]; exact mono_comp _ _
  exact (cancel_mono _).mp (h P P)

end Main

end CategoryTheory.RibbonCategory.EndConstruction

namespace CategoryTheory.RibbonCategory.LyubashenkoEnd

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsFiniteAbelian k C]

attribute [local instance] Abelian.hasFiniteBiproducts

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A finite linear abelian category has a projective object whose finite sums cover every
object, with finite-dimensional endomorphisms. -/
theorem exists_projective_cover_all :
    ∃ P : C, Projective P ∧ FiniteDimensional k (P ⟶ P) ∧
      ∀ X : C, ∃ (n : ℕ) (q : (⨁ fun _ : Fin n => P) ⟶ X), Epi q := by
  classical
  have := IsFiniteAbelian.enoughProjectives (k := k) (C := C)
  obtain ⟨S, hS⟩ := IsFiniteAbelian.exists_finset_simple (k := k) (C := C)
  obtain ⟨P, hP, hdet⟩ := TensorCat.exists_projective_detecting_isZero (C := C)
    (fun X => (TensorCat.hasFiniteLength_iff_isArtinianObject_and_isNoetherianObject X).2
      ⟨(IsFiniteAbelian.isFiniteLengthObject (k := k) X).isArtinianObject,
        (IsFiniteAbelian.isFiniteLengthObject (k := k) X).isNoetherianObject⟩)
    ⟨_, fun i => (((S.filter fun Y => Simple Y).equivFin.symm i : _) : C),
      fun i => (Finset.mem_filter.mp (((S.filter fun Y => Simple Y).equivFin.symm i)).2).2,
      fun X hX => by
        obtain ⟨Y, hY, ⟨e⟩⟩ := hS X hX
        have hYs : Simple Y := Simple.of_iso e.symm
        exact ⟨(S.filter fun Y => Simple Y).equivFin ⟨Y, Finset.mem_filter.mpr ⟨hY, hYs⟩⟩,
          ⟨e.trans (eqToIso (by simp))⟩⟩⟩
  exact ⟨P, hP, IsFiniteAbelian.finiteDimensional_hom (k := k) P P, fun X =>
    have := IsFiniteAbelian.finiteDimensional_hom (k := k) P X
    EndConstruction.exists_cover_of_detecting P k hdet X⟩

variable [BraidedCategory C] [RightRigidCategory C] [RibbonCategory C]

include k

/-- A ribbon category that is a finite linear abelian category with bilinear tensor product has
Lyubashenko's end `∫_X X ⊗ Xᘁ`. -/
theorem nonempty_of_isFiniteAbelian : Nonempty (LyubashenkoEnd C) :=
  have ⟨P, _, _, hgen⟩ := exists_projective_cover_all k C
  EndConstruction.nonempty_lyubashenkoEnd k P hgen

variable {C}

omit [MonoidalLinear k C] in
/-- In a ribbon category that is a finite linear abelian category with bilinear tensor product
the pairs of projections of any end are jointly monic. -/
theorem tensorHom_π_ext (E : LyubashenkoEnd C) {M : C} {f g : M ⟶ E.obj ⊗ E.obj}
    (h : ∀ X Y : C, f ≫ (E.π X ⊗ₘ E.π Y) = g ≫ (E.π X ⊗ₘ E.π Y)) : f = g :=
  have ⟨_, _, _, hgen⟩ := exists_projective_cover_all k C
  EndConstruction.tensorHom_π_ext hgen E h

end CategoryTheory.RibbonCategory.LyubashenkoEnd
