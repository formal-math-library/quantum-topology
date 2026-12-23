/-
The braided category of dimodules deformed by a Drinfeld associator.
-/
import Canon.Lemmas.Quantization.DrinfeldYetter.Constraints
import Canon.Lemmas.Quantization.SeriesModule

/-!
# The deformed category of Drinfeld–Yetter modules

For a Lie bialgebra and a Drinfeld associator `Φ` with parameter `1`, dimodules with series of
morphisms form a braided monoidal category.

## Main definitions

* `LieBialgebra.FormalDimod`: the category.
-/

open CategoryTheory MonoidalCategory FormalHom TensorProduct

universe u v w

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace LieBialgebra

/-- A Drinfeld associator with parameter `1`. -/
abbrev UnitAssociator (k : Type u) [CommRing k] [Algebra ℚ k] :=
  {Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2)) //
    Associator.IsDrinfeldAssociator (1 : k) Φ}

variable {k : Type u} [CommRing k] [Algebra ℚ k] {g : Type v} [LieRing g] [LieAlgebra k g]

/-- A dimodule, as an object of the deformed category. -/
structure FormalDimod (L : LieBialgebra k g) (Φ : UnitAssociator k) : Type (max u v w + 1) where
  /-- The underlying module. -/
  obj : SeriesModule.{u, w} k
  /-- The structure. -/
  dimod : Dimodule L obj.carrier

namespace FormalDimod

variable {L : LieBialgebra k g} {Φ : UnitAssociator k}

/-- A morphism is a series of morphisms of dimodules. -/
@[ext]
structure Hom (X Y : FormalDimod.{u, v, w} L Φ) : Type (max u w) where
  /-- The series. -/
  hom : X.obj ⟶ Y.obj
  isHom : ∀ n, Dimodule.IsHom LinearMap.id X.dimod Y.dimod (hom.series n)

/-- A morphism of dimodules gives a constant series of morphisms. -/
theorem isHom_const {X Y : FormalDimod.{u, v, w} L Φ} {f : X.obj.carrier →ₗ[k] Y.obj.carrier}
    (hf : Dimodule.IsHom LinearMap.id X.dimod Y.dimod f) (n : ℕ) :
    Dimodule.IsHom LinearMap.id X.dimod Y.dimod (const f n) := by
  cases n
  · exact hf
  · exact Dimodule.IsHom.zero

instance category : Category (FormalDimod.{u, v, w} L Φ) where
  Hom := Hom
  id X := ⟨𝟙 X.obj, isHom_const (Dimodule.IsHom.id X.dimod)⟩
  comp f g := ⟨f.hom ≫ g.hom, fun n =>
    Dimodule.IsHom.sum (Finset.antidiagonal n) fun (p : ℕ × ℕ) _ =>
      Dimodule.IsHom.comp (φ := LinearMap.id) (ψ := LinearMap.id) (g.isHom p.1) (f.isHom p.2)⟩
  id_comp f := Hom.ext (Category.id_comp f.hom)
  comp_id f := Hom.ext (Category.comp_id f.hom)
  assoc f g h := Hom.ext (Category.assoc f.hom g.hom h.hom)

/-- Morphisms with the same series are equal. -/
@[ext]
theorem hom_ext {X Y : FormalDimod.{u, v, w} L Φ} {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

/-- The series of an identity is the identity. -/
@[simp]
theorem hom_id (X : FormalDimod.{u, v, w} L Φ) : Hom.hom (𝟙 X) = 𝟙 X.obj :=
  rfl

/-- The series of a composite is the composite of the series. -/
@[simp]
theorem hom_comp {X Y Z : FormalDimod.{u, v, w} L Φ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = f.hom ≫ g.hom :=
  rfl

/-- A morphism of dimodules, as a series that is constant in `ħ`. -/
def constHom {X Y : FormalDimod.{u, v, w} L Φ} (f : X.obj.carrier →ₗ[k] Y.obj.carrier)
    (hf : Dimodule.IsHom LinearMap.id X.dimod Y.dimod f) : X ⟶ Y :=
  ⟨⟨const f⟩, isHom_const hf⟩

/-- The series of a constant morphism is the constant series. -/
@[simp]
theorem series_constHom {X Y : FormalDimod.{u, v, w} L Φ} (f : X.obj.carrier →ₗ[k] Y.obj.carrier)
    (hf : Dimodule.IsHom LinearMap.id X.dimod Y.dimod f) :
    (constHom f hf).hom.series = const f :=
  rfl

/-- The left unit isomorphism respects the dimodule structures. -/
theorem isHom_lidEquiv (X : FormalDimod.{u, v, w} L Φ) :
    Dimodule.IsHom LinearMap.id ((Dimodule.trivial L (ULift.{w} k)).tensor X.dimod) X.dimod
      (SeriesModule.lidEquiv X.obj.carrier).toLinearMap where
  map_act x := TensorProduct.ext' fun c v => by
    simp [Dimodule.tensor, Dimodule.trivial_rTensor]
  map_coact := TensorProduct.ext' fun c v => by
    simp only [Dimodule.tensor, Dimodule.trivial_rTensor, Dimodule.add_coact,
      Dimodule.trivial_coact, zero_add, Dimodule.lTensor_coact, LinearMap.comp_apply,
      LinearMap.lTensor_tmul, LinearEquiv.coe_coe, SeriesModule.lidEquiv_tmul, map_smul]
    induction X.dimod.coact v using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => simp [TensorProduct.tmul_smul]
    | add p q hp hq => simp only [map_add, tmul_add, hp, hq, smul_add]

/-- The right unit isomorphism respects the dimodule structures. -/
theorem isHom_ridEquiv (X : FormalDimod.{u, v, w} L Φ) :
    Dimodule.IsHom LinearMap.id (X.dimod.tensor (Dimodule.trivial L (ULift.{w} k))) X.dimod
      (SeriesModule.ridEquiv X.obj.carrier).toLinearMap where
  map_act x := TensorProduct.ext' fun v c => by
    simp [Dimodule.tensor, Dimodule.trivial_lTensor]
  map_coact := TensorProduct.ext' fun v c => by
    simp only [Dimodule.tensor, Dimodule.trivial_lTensor, Dimodule.add_coact,
      Dimodule.trivial_coact, add_zero, Dimodule.rTensor_coact, LinearMap.comp_apply,
      LinearMap.rTensor_tmul, LinearEquiv.coe_coe, SeriesModule.ridEquiv_tmul, map_smul]
    induction X.dimod.coact v using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => simp [TensorProduct.tmul_smul]
    | add p q hp hq => simp only [map_add, add_tmul, hp, hq, smul_add]

noncomputable instance monoidalCategoryStruct :
    MonoidalCategoryStruct (FormalDimod.{u, v, w} L Φ) where
  tensorObj X Y := ⟨⟨X.obj.carrier ⊗[k] Y.obj.carrier⟩, X.dimod.tensor Y.dimod⟩
  whiskerLeft X _ _ f := ⟨⟨lTensor X.obj.carrier f.hom.series⟩,
    fun n => (Dimodule.IsHom.id X.dimod).tensor (f.isHom n)⟩
  whiskerRight f Y := ⟨⟨rTensor Y.obj.carrier f.hom.series⟩,
    fun n => (f.isHom n).tensor (Dimodule.IsHom.id Y.dimod)⟩
  tensorUnit := ⟨⟨ULift.{w} k⟩, Dimodule.trivial L _⟩
  associator X Y Z :=
    { hom := ⟨⟨Dimodule.assocSeries Φ.1 X.dimod Y.dimod Z.dimod⟩,
        Dimodule.isHom_assocSeries Φ.1 X.dimod Y.dimod Z.dimod⟩
      inv := ⟨⟨Dimodule.assocInvSeries Φ.1 X.dimod Y.dimod Z.dimod⟩,
        Dimodule.isHom_assocInvSeries Φ.1 X.dimod Y.dimod Z.dimod⟩
      hom_inv_id := hom_ext (SeriesModule.hom_ext (Dimodule.assocInvSeries_comp _ _ _ Φ.2))
      inv_hom_id := hom_ext (SeriesModule.hom_ext (Dimodule.assocSeries_comp_inv _ _ _ Φ.2)) }
  leftUnitor X :=
    { hom := constHom (SeriesModule.lidEquiv X.obj.carrier).toLinearMap (isHom_lidEquiv X)
      inv := constHom (SeriesModule.lidEquiv X.obj.carrier).symm.toLinearMap (isHom_lidEquiv X).symm
      hom_inv_id := hom_ext (SeriesModule.hom_ext ((const_comp_const _ _).trans
        (congrArg const (LinearEquiv.symm_comp _))))
      inv_hom_id := hom_ext (SeriesModule.hom_ext ((const_comp_const _ _).trans
        (congrArg const (LinearEquiv.comp_symm _)))) }
  rightUnitor X :=
    { hom := constHom (SeriesModule.ridEquiv X.obj.carrier).toLinearMap (isHom_ridEquiv X)
      inv := constHom (SeriesModule.ridEquiv X.obj.carrier).symm.toLinearMap (isHom_ridEquiv X).symm
      hom_inv_id := hom_ext (SeriesModule.hom_ext ((const_comp_const _ _).trans
        (congrArg const (LinearEquiv.symm_comp _))))
      inv_hom_id := hom_ext (SeriesModule.hom_ext ((const_comp_const _ _).trans
        (congrArg const (LinearEquiv.comp_symm _)))) }

/-- Whiskering three morphisms commutes with the values of `Φ`. -/
theorem whisker_assocEval {X₁ X₂ X₃ Y₁ Y₂ Y₃ : FormalDimod.{u, v, w} L Φ} (f₁ : X₁ ⟶ Y₁)
    (f₂ : X₂ ⟶ Y₂) (f₃ : X₃ ⟶ Y₃) :
    comp (comp (lTensor (Y₁.obj.carrier ⊗[k] Y₂.obj.carrier) f₃.hom.series)
        (rTensor X₃.obj.carrier
          (comp (lTensor Y₁.obj.carrier f₂.hom.series)
            (rTensor X₂.obj.carrier f₁.hom.series))))
        (ofSeries (Dimodule.assocEval Φ.1 X₁.dimod X₂.dimod X₃.dimod)) =
      comp (ofSeries (Dimodule.assocEval Φ.1 Y₁.dimod Y₂.dimod Y₃.dimod))
        (comp (lTensor (Y₁.obj.carrier ⊗[k] Y₂.obj.carrier) f₃.hom.series)
          (rTensor X₃.obj.carrier
            (comp (lTensor Y₁.obj.carrier f₂.hom.series)
              (rTensor X₂.obj.carrier f₁.hom.series)))) := by
  have h₁ := Dimodule.comp_assocEval Φ.1 X₁.dimod X₂.dimod X₃.dimod Y₁.dimod X₂.dimod X₃.dimod
    (φ := LinearMap.id) (f := rTensor X₃.obj.carrier (rTensor X₂.obj.carrier f₁.hom.series))
    (fun n => ((f₁.isHom n).rTensor LinearMap.id).rTensor LinearMap.id)
    (fun _ => ((Dimodule.IsHom.id X₂.dimod).lTensor _).rTensor LinearMap.id)
    (fun _ => (Dimodule.IsHom.id X₃.dimod).lTensor _)
  have h₂ := Dimodule.comp_assocEval Φ.1 Y₁.dimod X₂.dimod X₃.dimod Y₁.dimod Y₂.dimod X₃.dimod
    (φ := LinearMap.id) (f := rTensor X₃.obj.carrier (lTensor Y₁.obj.carrier f₂.hom.series))
    (fun n => ((Dimodule.IsHom.id Y₁.dimod).rTensor _).rTensor LinearMap.id)
    (fun n => ((f₂.isHom n).lTensor LinearMap.id).rTensor LinearMap.id)
    (fun _ => (Dimodule.IsHom.id X₃.dimod).lTensor _)
  have h₃ := Dimodule.comp_assocEval Φ.1 Y₁.dimod Y₂.dimod X₃.dimod Y₁.dimod Y₂.dimod Y₃.dimod
    (φ := LinearMap.id) (f := lTensor (Y₁.obj.carrier ⊗[k] Y₂.obj.carrier) f₃.hom.series)
    (fun _ => (Dimodule.IsHom.id (Y₁.dimod.rTensor _)).rTensor _)
    (fun _ => (Dimodule.IsHom.id (Y₂.dimod.lTensor _)).rTensor _)
    (fun n => (f₃.isHom n).lTensor LinearMap.id)
  rw [FormalHom.rTensor_comp]
  simp only [FormalHom.comp_assoc]
  rw [h₁, ← FormalHom.comp_assoc (rTensor X₃.obj.carrier (lTensor _ _)), h₂, FormalHom.comp_assoc,
    ← FormalHom.comp_assoc (lTensor (Y₁.obj.carrier ⊗[k] Y₂.obj.carrier) _), h₃,
    FormalHom.comp_assoc]

set_option maxSynthPendingDepth 3 in
noncomputable instance monoidalCategory : MonoidalCategory (FormalDimod.{u, v, w} L Φ) where
  tensorHom_def _ _ := rfl
  id_tensorHom_id X Y := hom_ext (MonoidalCategory.id_tensorHom_id X.obj Y.obj)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ :=
    hom_ext (MonoidalCategory.tensorHom_comp_tensorHom f₁.hom f₂.hom g₁.hom g₂.hom)
  whiskerLeft_id X Y := hom_ext (MonoidalCategory.whiskerLeft_id X.obj Y.obj)
  id_whiskerRight X Y := hom_ext (MonoidalCategory.id_whiskerRight X.obj Y.obj)
  associator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ := hom_ext <| SeriesModule.hom_ext <| by
    change comp (Dimodule.assocSeries Φ.1 Y₁.dimod Y₂.dimod Y₃.dimod)
        (comp (lTensor (Y₁.obj.carrier ⊗[k] Y₂.obj.carrier) f₃.hom.series)
          (rTensor X₃.obj.carrier
            (comp (lTensor Y₁.obj.carrier f₂.hom.series)
              (rTensor X₂.obj.carrier f₁.hom.series)))) =
      comp
        (comp
          (lTensor Y₁.obj.carrier
            (comp (lTensor Y₂.obj.carrier f₃.hom.series)
              (rTensor X₃.obj.carrier f₂.hom.series)))
          (rTensor (X₂.obj.carrier ⊗[k] X₃.obj.carrier) f₁.hom.series))
        (Dimodule.assocSeries Φ.1 X₁.dimod X₂.dimod X₃.dimod)
    have hc := congrArg SeriesModule.Hom.series
      (MonoidalCategory.associator_naturality f₁.hom f₂.hom f₃.hom)
    rw [Dimodule.assocSeries, Dimodule.assocSeries, FormalHom.comp_assoc, ← whisker_assocEval,
      ← FormalHom.comp_assoc, ← FormalHom.comp_assoc _ _ (ofSeries _)]
    exact congrArg (fun F => comp F (ofSeries _)) hc
  leftUnitor_naturality f := hom_ext (MonoidalCategory.leftUnitor_naturality f.hom)
  rightUnitor_naturality f := hom_ext (MonoidalCategory.rightUnitor_naturality f.hom)
  pentagon W X Y Z := hom_ext <| SeriesModule.hom_ext <|
    Dimodule.pentagon W.dimod X.dimod Y.dimod Z.dimod Φ.2
  triangle X Y := hom_ext <| SeriesModule.hom_ext <| by
    change comp (lTensor X.obj.carrier (const (SeriesModule.lidEquiv Y.obj.carrier).toLinearMap))
        (Dimodule.assocSeries Φ.1 X.dimod (Dimodule.trivial L (ULift.{w} k)) Y.dimod) =
      rTensor Y.obj.carrier (const (SeriesModule.ridEquiv X.obj.carrier).toLinearMap)
    rw [Dimodule.triangle X.dimod Y.dimod Φ.2]
    exact congrArg SeriesModule.Hom.series (MonoidalCategory.triangle X.obj Y.obj)

/-- The braiding of two objects. -/
noncomputable def braiding (X Y : FormalDimod.{u, v, w} L Φ) : X ⊗ Y ≅ Y ⊗ X where
  hom := ⟨⟨Dimodule.braidSeries X.dimod Y.dimod⟩, Dimodule.isHom_braidSeries X.dimod Y.dimod⟩
  inv := ⟨⟨Dimodule.braidInvSeries X.dimod Y.dimod⟩,
    Dimodule.isHom_braidInvSeries X.dimod Y.dimod⟩
  hom_inv_id := hom_ext (SeriesModule.hom_ext (Dimodule.braidInvSeries_comp _ _))
  inv_hom_id := hom_ext (SeriesModule.hom_ext (Dimodule.braidSeries_comp_inv _ _))

set_option maxSynthPendingDepth 3 in
noncomputable instance braidedCategory : BraidedCategory (FormalDimod.{u, v, w} L Φ) where
  braiding := braiding
  braiding_naturality_right X {Y Z} f := hom_ext <| SeriesModule.hom_ext <| by
    change comp (Dimodule.braidSeries X.dimod Z.dimod) (lTensor X.obj.carrier f.hom.series) =
      comp (rTensor X.obj.carrier f.hom.series) (Dimodule.braidSeries X.dimod Y.dimod)
    rw [Dimodule.braidSeries, Dimodule.braidSeries, FormalHom.comp_assoc,
      ← Dimodule.comp_halfExp X.dimod Y.dimod X.dimod Z.dimod
        (φ := LinearMap.id) (f := lTensor X.obj.carrier f.hom.series)
        (fun n => (Dimodule.IsHom.id X.dimod).rTensor _)
        (fun n => (f.isHom n).lTensor LinearMap.id),
      ← FormalHom.comp_assoc, ← FormalHom.comp_assoc, comm_lTensor]
  braiding_naturality_left {X Y} f Z := hom_ext <| SeriesModule.hom_ext <| by
    change comp (Dimodule.braidSeries Y.dimod Z.dimod) (rTensor Z.obj.carrier f.hom.series) =
      comp (lTensor Z.obj.carrier f.hom.series) (Dimodule.braidSeries X.dimod Z.dimod)
    rw [Dimodule.braidSeries, Dimodule.braidSeries, FormalHom.comp_assoc,
      ← Dimodule.comp_halfExp X.dimod Z.dimod Y.dimod Z.dimod
        (φ := LinearMap.id) (f := rTensor Z.obj.carrier f.hom.series)
        (fun n => (f.isHom n).rTensor LinearMap.id)
        (fun n => (Dimodule.IsHom.id Z.dimod).lTensor _),
      ← FormalHom.comp_assoc, ← FormalHom.comp_assoc, comm_rTensor]
  hexagon_forward X Y Z := hom_ext <| SeriesModule.hom_ext <|
    Dimodule.hexagon_forward X.dimod Y.dimod Z.dimod Φ.2
  hexagon_reverse X Y Z := hom_ext <| SeriesModule.hom_ext <|
    Dimodule.hexagon_reverse X.dimod Y.dimod Z.dimod Φ.2

end FormalDimod

end LieBialgebra
