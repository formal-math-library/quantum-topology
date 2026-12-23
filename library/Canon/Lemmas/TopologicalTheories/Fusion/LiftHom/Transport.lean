/-
Transport of 2-morphisms between images of endomorphisms of the unit to the images of the
1-morphisms they give at every object.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Fusion.TwoCategory
import Canon.HigherFusion.FusionTwo.DrinfeldCentre
import Canon.Lemmas.Bicategory.HomomorphismUnitTwist
import Canon.Lemmas.TopologicalTheories.Fusion.LiftHom.Averaging
import Canon.Lemmas.HigherFusion.FusionTwo.PointedRecognition.PairLegs

/-!
# Transport from the unit

An endomorphism `a` of the unit gives `A a c : c ⟶ c` at every object `c`, and for a central
homomorphism `U` a 2-morphism `U a ⟶ U a'` gives one `U (A a c) ⟶ U (A a' c)` by the tensor
comparisons, functorially and keeping conjugates at points.

* `FarTopology.Fusion.UnitTransport.transport`: the 2-morphism at an object.
* `FarTopology.Fusion.UnitTransport.related_transport`: conjugates are kept.
-/

universe z w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans Classical

noncomputable section

namespace FarTopology.Fusion.UnitTransport

open HigherFusion HigherFusion.GradedTwoVect PointConjugation

variable {k : Type z} [Field k] {G : Type} [Group G] {ω : (Fin 4 → G) → kˣ}
  {hω : IsNormalizedCocycle ω} {Z : Type u} [Bicategory.{w, v} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors}
  (K : CentralHomomorphism Br (GradedTwoVect.monoidal ω hω))

section Whisker

variable {b c d : Z}

/-- A 2-morphism between images whiskered on the left by a 1-morphism of the source. -/
def mapLeft (f : b ⟶ c) {g g' : c ⟶ d} (θ : K.map g ⟶ K.map g') :
    K.map (f ≫ g) ⟶ K.map (f ≫ g') :=
  (K.mapComp f g).hom ≫ K.map f ◁ θ ≫ (K.mapComp f g').inv

/-- A 2-morphism between images whiskered on the right by a 1-morphism of the source. -/
def mapRight {g g' : b ⟶ c} (θ : K.map g ⟶ K.map g') (f : c ⟶ d) :
    K.map (g ≫ f) ⟶ K.map (g' ≫ f) :=
  (K.mapComp g f).hom ≫ θ ▷ K.map f ≫ (K.mapComp g' f).inv

/-- An image whiskered on the left is the image. -/
theorem mapLeft_map₂ (f : b ⟶ c) {g g' : c ⟶ d} (η : g ⟶ g') :
    mapLeft K f (K.map₂ η) = K.map₂ (f ◁ η) :=
  (K.toPseudofunctor.map₂_whisker_left f η).symm

/-- An image whiskered on the right is the image. -/
theorem mapRight_map₂ {g g' : b ⟶ c} (η : g ⟶ g') (f : c ⟶ d) :
    mapRight K (K.map₂ η) f = K.map₂ (η ▷ f) :=
  (K.toPseudofunctor.map₂_whisker_right η f).symm

/-- Whiskering on the left respects composites. -/
theorem mapLeft_comp (f : b ⟶ c) {g g' g'' : c ⟶ d} (θ : K.map g ⟶ K.map g')
    (θ' : K.map g' ⟶ K.map g'') : mapLeft K f (θ ≫ θ') = mapLeft K f θ ≫ mapLeft K f θ' := by
  simp [mapLeft]

/-- Whiskering on the right respects composites. -/
theorem mapRight_comp {g g' g'' : b ⟶ c} (θ : K.map g ⟶ K.map g')
    (θ' : K.map g' ⟶ K.map g'') (f : c ⟶ d) :
    mapRight K (θ ≫ θ') f = mapRight K θ f ≫ mapRight K θ' f := by
  simp [mapRight]

/-- Whiskering an identity on the left. -/
theorem mapLeft_id (f : b ⟶ c) (g : c ⟶ d) : mapLeft K f (𝟙 (K.map g)) = 𝟙 _ := by
  simp [mapLeft]

/-- Zero whiskered on the left is zero. -/
theorem mapLeft_zero (f : b ⟶ c) {g g' : c ⟶ d} :
    mapLeft K f (0 : K.map g ⟶ K.map g') = 0 := by
  have := LocallyLinear.whiskerLeft_smul (k := k) (K.map f) 0 (0 : K.map g ⟶ K.map g')
  simp only [zero_smul] at this
  rw [mapLeft, this, Limits.zero_comp, Limits.comp_zero]

/-- Zero whiskered on the right is zero. -/
theorem mapRight_zero {g g' : b ⟶ c} (f : c ⟶ d) :
    mapRight K (0 : K.map g ⟶ K.map g') f = 0 := by
  have := LocallyLinear.smul_whiskerRight (k := k) 0 (0 : K.map g ⟶ K.map g') (K.map f)
  simp only [zero_smul] at this
  rw [mapRight, this, Limits.zero_comp, Limits.comp_zero]

/-- The inverse of the comparison of composites is compatible with the cells. -/
theorem related_mapComp_inv (f : b ⟶ c) (g : c ⟶ d) (x : GradedTwoVect k G) :
    Related (compCell (K.cell f) (K.cell g)) (K.cell (f ≫ g)) x (K.mapComp f g).inv
      (K.mapComp f g).inv :=
  LegsComm.inv ((tensorRightBy _ x).map₂Iso (K.mapComp f g))
    ((tensorLeftBy _ x).map₂Iso (K.mapComp f g)) (K.cell_comp f g x)

/-- Whiskering on the left keeps conjugates. -/
theorem related_mapLeft (f : b ⟶ c) {g g' : c ⟶ d} {x : GradedTwoVect k G}
    {θ θ' : K.map g ⟶ K.map g'} (h : Related (K.cell g) (K.cell g') x θ θ') :
    Related (K.cell (f ≫ g)) (K.cell (f ≫ g')) x (mapLeft K f θ) (mapLeft K f θ') :=
  (Related.of_compatible (K.cell_comp f g) x).comp
    ((h.whiskerLeft (K.cell f)).comp (related_mapComp_inv K f g' x))

/-- Whiskering on the right keeps conjugates. -/
theorem related_mapRight {g g' : b ⟶ c} {x : GradedTwoVect k G}
    {θ θ' : K.map g ⟶ K.map g'} (h : Related (K.cell g) (K.cell g') x θ θ') (f : c ⟶ d) :
    Related (K.cell (g ≫ f)) (K.cell (g' ≫ f)) x (mapRight K θ f) (mapRight K θ' f) :=
  (Related.of_compatible (K.cell_comp g f) x).comp
    ((h.whiskerRight (K.cell f)).comp (related_mapComp_inv K g' f x))

end Whisker

section Tensor

variable {b d : Z} {f f' f'' : b ⟶ d} (c : Z)

/-- Precomposition with a component of the tensor comparison is an equivalence. -/
theorem isEquivalence_precomp_χApp (e : GradedTwoVect k G) :
    (precomp e (K.χApp b c)).IsEquivalence := by
  obtain ⟨σ, ⟨u⟩, ⟨i⟩⟩ := (TensorComparison.isEquivalence_app K.χ (b, c)).1
  exact BraidedDualizability.ThreeCells.isEquivalence_precomp e
    (Bicategory.Equivalence.mkOfAdjointifyCounit u i)

/-- A 2-morphism tensored with an identity, seen through the tensor comparisons. -/
def comparisonConj (θ : K.map f ⟶ K.map f') :
    K.χApp b c ≫ K.map (MZ.tensorHom f (𝟙 c)) ⟶
      K.χApp b c ≫ K.map (MZ.tensorHom f' (𝟙 c)) :=
  (TensorComparison.χNat K.χ.hom f (𝟙 c)).inv ≫
    (GradedTwoVect.monoidal ω hω).tensorHom₂ θ (𝟙 (K.map (𝟙 c))) ▷ K.χApp d c ≫
    (TensorComparison.χNat K.χ.hom f' (𝟙 c)).hom

/-- A 2-morphism `U f ⟶ U f'` carried to `U (f ⊗ 1) ⟶ U (f' ⊗ 1)`. -/
def mapTensor (θ : K.map f ⟶ K.map f') :
    K.map (MZ.tensorHom f (𝟙 c)) ⟶ K.map (MZ.tensorHom f' (𝟙 c)) :=
  have := isEquivalence_precomp_χApp K c (K.obj (MZ.tensorObj d c)) (b := b)
  (precomp _ (K.χApp b c)).preimage (comparisonConj K c θ)

/-- The defining equation of the transported 2-morphism. -/
theorem whiskerLeft_mapTensor (θ : K.map f ⟶ K.map f') :
    K.χApp b c ◁ mapTensor K c θ = comparisonConj K c θ :=
  have := isEquivalence_precomp_χApp K c (K.obj (MZ.tensorObj d c)) (b := b)
  (precomp _ (K.χApp b c)).map_preimage _

/-- The tensor comparison is faithful for left whiskering. -/
theorem eq_of_whiskerLeft {g g' : MZ.tensorObj b c ⟶ MZ.tensorObj d c}
    {η θ : K.map g ⟶ K.map g'}
    (h : K.χApp b c ◁ η = K.χApp b c ◁ θ) : η = θ :=
  have := isEquivalence_precomp_χApp K c (K.obj (MZ.tensorObj d c)) (b := b)
  (precomp _ (K.χApp b c)).map_injective h

/-- The transport of an image is the image. -/
theorem mapTensor_map₂ (η : f ⟶ f') :
    mapTensor K c (K.map₂ η) = K.map₂ (MZ.tensorHom₂ η (𝟙 (𝟙 c))) := by
  refine eq_of_whiskerLeft K c ((whiskerLeft_mapTensor K c _).trans ?_)
  have h := K.χ.hom.naturality_naturality (f := f ×ₘ 𝟙 c) (g := f' ×ₘ 𝟙 c) (η ×ₘ 𝟙 (𝟙 c))
  refine (Iso.inv_comp_eq _).2 ?_
  refine Eq.trans ?_ h
  rw [← K.map₂_id]
  rfl

/-- The transport respects composites. -/
theorem mapTensor_comp (θ : K.map f ⟶ K.map f') (θ' : K.map f' ⟶ K.map f'') :
    mapTensor K c (θ ≫ θ') = mapTensor K c θ ≫ mapTensor K c θ' := by
  refine eq_of_whiskerLeft K c ((whiskerLeft_mapTensor K c _).trans
    (Eq.trans ?_ (Bicategory.whiskerLeft_comp _ _ _).symm))
  refine Eq.trans ?_ (congrArg₂ (· ≫ ·) (whiskerLeft_mapTensor K c θ).symm
    (whiskerLeft_mapTensor K c θ').symm)
  have h := HigherFusion.tensorHom₂_comp (MD := GradedTwoVect.monoidal ω hω) θ θ'
    (𝟙 (K.map (𝟙 c))) (𝟙 (K.map (𝟙 c)))
  rw [Category.comp_id] at h
  simp only [comparisonConj, h, comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc]

/-- The transport of zero is zero. -/
theorem mapTensor_zero : mapTensor K c (0 : K.map f ⟶ K.map f') = 0 := by
  refine eq_of_whiskerLeft K c ?_
  refine (whiskerLeft_mapTensor K c _).trans ?_
  rw [comparisonConj, map₂_zero_left (monoidal_isLinear ω hω)]
  have h₁ := LocallyLinear.smul_whiskerRight (k := k) 0
    (0 : (GradedTwoVect.monoidal ω hω).tensorHom (K.map f) (K.map (𝟙 c)) ⟶
      (GradedTwoVect.monoidal ω hω).tensorHom (K.map f') (K.map (𝟙 c))) (K.χApp d c)
  have h₂ := LocallyLinear.whiskerLeft_smul (k := k) (K.χApp b c) 0
    (0 : K.map (MZ.tensorHom f (𝟙 c)) ⟶ K.map (MZ.tensorHom f' (𝟙 c)))
  simp only [zero_smul] at h₁ h₂
  rw [h₁, h₂, Limits.zero_comp, Limits.comp_zero]

/-- The transport is additive. -/
theorem mapTensor_add (θ θ' : K.map f ⟶ K.map f') :
    mapTensor K c (θ + θ') = mapTensor K c θ + mapTensor K c θ' := by
  refine eq_of_whiskerLeft K c ?_
  have h := (monoidal_isLinear ω hω).map₂_add_smul_left θ θ' (𝟙 (K.map (𝟙 c))) 1
  rw [one_smul, one_smul] at h
  refine (whiskerLeft_mapTensor K c _).trans (Eq.trans ?_
    (LocallyLinear.whiskerLeft_add (k := k) (K.χApp b c) _ _).symm)
  refine Eq.trans ?_ (congrArg₂ (· + ·) (whiskerLeft_mapTensor K c θ).symm
    (whiskerLeft_mapTensor K c θ').symm)
  rw [comparisonConj, h, LocallyLinear.add_whiskerRight (k := k), Preadditive.add_comp,
    Preadditive.comp_add]
  rfl

/-- **Transport keeps conjugates.** -/
theorem related_mapTensor {x : G} {θ θ' : K.map f ⟶ K.map f'}
    (h : Related (K.cell f) (K.cell f') (point x) θ θ') :
    Related (K.cell (MZ.tensorHom f (𝟙 c))) (K.cell (MZ.tensorHom f' (𝟙 c))) (point x)
      (mapTensor K c θ) (mapTensor K c θ') := by
  have h₁ := ((h.tensor (Related.of_compatible (CellCompatible.id (K.cell (𝟙 c))) _)).whiskerRight
    (K.tensorLift d c)).comp (Related.of_compatible (K.tensorLift_square f' (𝟙 c)) _)
  have h₂ : Related (compCell (K.tensorLift b c) (K.cell (MZ.tensorHom f (𝟙 c))))
      (compCell (tensorCell (K.cell f) (K.cell (𝟙 c))) (K.tensorLift d c)) (point x)
      (TensorComparison.χNat K.χ.hom f (𝟙 c)).inv (TensorComparison.χNat K.χ.hom f (𝟙 c)).inv :=
    LegsComm.inv ((tensorRightBy _ (point x)).map₂Iso (TensorComparison.χNat K.χ.hom f (𝟙 c)))
      ((tensorLeftBy _ (point x)).map₂Iso (TensorComparison.χNat K.χ.hom f (𝟙 c)))
      (K.tensorLift_square f (𝟙 c) (point x))
  have h₃ := h₂.comp h₁
  change Related _ _ _ (comparisonConj K c θ) (comparisonConj K c θ') at h₃
  rw [← whiskerLeft_mapTensor, ← whiskerLeft_mapTensor] at h₃
  let F := (K.lift _ _).obj (MZ.tensorHom f (𝟙 c))
  let H := (K.lift _ _).obj (MZ.tensorHom f' (𝟙 c))
  have h₄ : Related F.cell H.cell (point x) (conj F H x⁻¹ (mapTensor K c θ'))
      (mapTensor K c θ') := by
    have := related_conj (F := F) (H := H) x (conj F H x⁻¹ (mapTensor K c θ'))
    have e := (conj_conj (F := F) (H := H) x⁻¹ x (mapTensor K c θ')).trans ((congrArg
      (fun y => conj F H y (mapTensor K c θ')) (inv_mul_cancel x)).trans (conj_one _))
    exact (congrArg (Related F.cell H.cell (point x) _) e).mp this
  have h₅ := h₄.whiskerLeft (K.tensorLift b c)
  rw [eq_of_whiskerLeft K c (unique' h₃ h₅)]
  exact h₄

end Tensor

variable (MZ) in
/-- The inverse left unitor at an object. -/
def unitInv (c : Z) : c ⟶ MZ.tensorObj MZ.tensorUnit.unit c :=
  MZ.tensorUnit.leftUnitor.inv.app c

variable (MZ) in
/-- The endomorphism of an object given by an endomorphism of the unit. -/
def twist (a : MZ.tensorUnit.unit ⟶ MZ.tensorUnit.unit) (c : Z) : c ⟶ c :=
  unitInv MZ c ≫
    MZ.tensorHom a (𝟙 c) ≫ MZ.tensorUnit.lApp c

variable (MZ) in
/-- A 2-morphism of endomorphisms of the unit at an object. -/
def twist₂ {a a' : MZ.tensorUnit.unit ⟶ MZ.tensorUnit.unit} (η : a ⟶ a') (c : Z) :
    twist MZ a c ⟶ twist MZ a' c :=
  unitInv MZ c ◁
    (MZ.tensorHom₂ η (𝟙 (𝟙 c)) ▷ MZ.tensorUnit.lApp c)

variable (MZ) in
/-- The identity of the unit gives the identities. -/
def twistId (c : Z) : twist MZ (𝟙 MZ.tensorUnit.unit) c ≅ 𝟙 c :=
  whiskerLeftIso (unitInv MZ c)
      (whiskerRightIso (MZ.toTensorAssociator.tensorIdIso MZ.tensorUnit.unit c) _ ≪≫ λ_ _) ≪≫
    { hom := MZ.tensorUnit.leftUnitor.counit.hom.as.app c
      inv := MZ.tensorUnit.leftUnitor.counit.inv.as.app c
      hom_inv_id := congrArg (fun m => m.as.app c) MZ.tensorUnit.leftUnitor.counit.hom_inv_id
      inv_hom_id := congrArg (fun m => m.as.app c) MZ.tensorUnit.leftUnitor.counit.inv_hom_id }

variable {a a' a'' : MZ.tensorUnit.unit ⟶ MZ.tensorUnit.unit}

/-- The 2-morphisms at an object respect composites. -/
theorem twist₂_comp (η : a ⟶ a') (θ : a' ⟶ a'') (c : Z) :
    twist₂ MZ (η ≫ θ) c = twist₂ MZ η c ≫ twist₂ MZ θ c := by
  have h := HigherFusion.tensorHom₂_comp (MD := MZ) η θ (𝟙 (𝟙 c)) (𝟙 (𝟙 c))
  rw [Category.comp_id] at h
  simp only [twist₂, h, comp_whiskerRight, Bicategory.whiskerLeft_comp]
  rfl

/-- The 2-morphism at an object of an identity. -/
theorem twist₂_id (a : MZ.tensorUnit.unit ⟶ MZ.tensorUnit.unit) (c : Z) :
    twist₂ MZ (𝟙 a) c = 𝟙 (twist MZ a c) := by
  simp only [twist₂, twist, HigherFusion.tensorHom₂_id, id_whiskerRight,
    Bicategory.whiskerLeft_id]

/-- A 2-morphism between images of endomorphisms of the unit, at an object. -/
def transport (θ : K.map a ⟶ K.map a') (c : Z) :
    K.map (twist MZ a c) ⟶ K.map (twist MZ a' c) :=
  mapLeft K (unitInv MZ c)
    (mapRight K (mapTensor K c θ) (MZ.tensorUnit.lApp c))

/-- The transport of an image is the image. -/
theorem transport_map₂ (η : a ⟶ a') (c : Z) :
    transport K (K.map₂ η) c = K.map₂ (twist₂ MZ η c) := by
  rw [transport, mapTensor_map₂, mapRight_map₂, mapLeft_map₂]
  rfl

/-- The transport respects composites. -/
theorem transport_comp (θ : K.map a ⟶ K.map a') (θ' : K.map a' ⟶ K.map a'') (c : Z) :
    transport K (θ ≫ θ') c = transport K θ c ≫ transport K θ' c := by
  rw [transport, mapTensor_comp, mapRight_comp, mapLeft_comp]
  rfl

/-- The transport of an identity. -/
theorem transport_id (a : MZ.tensorUnit.unit ⟶ MZ.tensorUnit.unit) (c : Z) :
    transport K (𝟙 (K.map a)) c = 𝟙 (K.map (twist MZ a c)) := by
  rw [← K.map₂_id, transport_map₂, twist₂_id, K.map₂_id]

/-- The transport of zero. -/
theorem transport_zero (c : Z) : transport K (0 : K.map a ⟶ K.map a') c = 0 := by
  rw [transport, mapTensor_zero, mapRight_zero, mapLeft_zero]
  rfl

/-- The transport at an object is additive. -/
theorem transport_add (θ θ' : K.map a ⟶ K.map a') (c : Z) :
    transport K (θ + θ') c = transport K θ c + transport K θ' c := by
  rw [transport, mapTensor_add, mapRight, LocallyLinear.add_whiskerRight (k := k),
    Preadditive.add_comp, Preadditive.comp_add, mapLeft,
    LocallyLinear.whiskerLeft_add (k := k), Preadditive.add_comp, Preadditive.comp_add]
  rfl

/-- **The transport keeps conjugates.** -/
theorem related_transport {x : G} {θ θ' : K.map a ⟶ K.map a'}
    (h : Related (K.cell a) (K.cell a') (point x) θ θ') (c : Z) :
    Related (K.cell (twist MZ a c)) (K.cell (twist MZ a' c)) (point x) (transport K θ c)
      (transport K θ' c) :=
  related_mapLeft K _ (related_mapRight K (related_mapTensor K c h) _)

end FarTopology.Fusion.UnitTransport

end
