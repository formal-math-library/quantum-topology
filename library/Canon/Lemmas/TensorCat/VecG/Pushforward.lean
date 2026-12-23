/-
Graded vector spaces in the matrix model: change of group.
-/
import Canon.Lemmas.TensorCat.VecG.Basic
import Mathlib.CategoryTheory.EssentialImage
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Change of group for `Vec_G^ω`

A group homomorphism `φ : H →* G` that carries the cocycle of `G` back to the cocycle of `H`
relabels degrees along `φ`. This is a `k`-linear monoidal functor
`TensorCat.VecG.pushforward φ : VecG k ωH ⥤ VecG k ωG`; it is faithful, and full when `φ` is
injective. Its essential image consists of the objects whose degrees lie in the range of
`φ`.
-/

universe u v₁ v₂

open CategoryTheory MonoidalCategory

namespace TensorCat

namespace VecG

variable {k : Type u} [CommRing k] {H : Type v₁} [Group H] {G : Type v₂} [Group G]

/-- A homomorphism of groups compatible with 3-cocycles: the cocycle of the target,
restricted along the homomorphism, is the cocycle of the source. -/
structure CocycleHom (ωH : groupCohomology.mulCocycles₃ H kˣ)
    (ωG : groupCohomology.mulCocycles₃ G kˣ) where
  /-- The underlying homomorphism. -/
  toMonoidHom : H →* G
  map_cocycle : ∀ a b c : H, ωG.1 (toMonoidHom a) (toMonoidHom b) (toMonoidHom c) = ωH.1 a b c

variable {ωH : groupCohomology.mulCocycles₃ H kˣ} {ωG : groupCohomology.mulCocycles₃ G kˣ}

theorem CocycleHom.map_one_one (φ : CocycleHom ωH ωG) (g : H) :
    ωG.1 1 1 (φ.toMonoidHom g) = ωH.1 1 1 g := by
  have h := φ.map_cocycle 1 1 g
  rwa [map_one] at h

theorem CocycleHom.map_one_one_right (φ : CocycleHom ωH ωG) (g : H) :
    ωG.1 (φ.toMonoidHom g) 1 1 = ωH.1 g 1 1 := by
  have h := φ.map_cocycle g 1 1
  rwa [map_one] at h

attribute [local ext (iff := false)] hom_ext

section Push

variable (ωG) (φ : H → G)

/-- Relabelling the degrees of an object along a map of groups. -/
abbrev pushObj (X : VecG k ωH) : VecG k ωG :=
  Obj.of k ωG X.ι fun i => φ (X.deg i)

/-- Relabelling the degrees of a morphism along a map of groups: the same matrix. -/
def pushMap {X Y : VecG k ωH} (f : X ⟶ Y) : pushObj ωG φ X ⟶ pushObj ωG φ Y :=
  ofMat (X := pushObj ωG φ X) (Y := pushObj ωG φ Y) (mat f : Matrix X.ι Y.ι k)
    (fun _ _ h => mat_eq_zero f (fun h' => h (congrArg φ h')))

variable {ωG φ}

theorem mat_pushMap {X Y : VecG k ωH} (f : X ⟶ Y) (i : X.ι) (j : Y.ι) :
    mat (pushMap ωG φ f) i j = mat f i j := rfl

theorem degPreserving_push {X Y : VecG k ωH} {e : X.ι ≃ Y.ι} (he : Obj.DegPreserving X Y e) :
    Obj.DegPreserving (pushObj ωG φ X) (pushObj ωG φ Y) e :=
  fun i => congrArg φ (he i)

theorem pushMap_mono {X Y : VecG k ωH} (e : X.ι ≃ Y.ι) (he : Obj.DegPreserving X Y e)
    (s : X.ι → k) :
    pushMap ωG φ (mono e he s) =
      mono (X := pushObj ωG φ X) (Y := pushObj ωG φ Y) e
        (degPreserving_push (ωG := ωG) (φ := φ) he) s := rfl

theorem pushMap_id (X : VecG k ωH) : pushMap ωG φ (𝟙 X) = 𝟙 (pushObj ωG φ X) := rfl

theorem pushMap_comp {X Y Z : VecG k ωH} (f : X ⟶ Y) (g : Y ⟶ Z) :
    pushMap ωG φ (f ≫ g) = pushMap ωG φ f ≫ pushMap ωG φ g := rfl

theorem pushMap_injective {X Y : VecG k ωH} :
    Function.Injective (pushMap ωG φ : (X ⟶ Y) → _) := by
  intro f g h
  ext i j
  rw [← mat_pushMap (ωG := ωG) (φ := φ) f, h, mat_pushMap]

end Push

section Comparison

variable (φ : CocycleHom ωH ωG)

theorem degPreserving_pushUnit :
    Obj.DegPreserving (𝟙_ (VecG k ωG)) (pushObj ωG φ.toMonoidHom (𝟙_ (VecG k ωH)))
      (Equiv.refl PUnit) :=
  fun _ => φ.toMonoidHom.map_one

theorem degPreserving_pushTensor (X Y : VecG k ωH) :
    Obj.DegPreserving (pushObj ωG φ.toMonoidHom X ⊗ pushObj ωG φ.toMonoidHom Y)
      (pushObj ωG φ.toMonoidHom (X ⊗ Y)) (Equiv.refl (X.ι × Y.ι)) :=
  fun _ => φ.toMonoidHom.map_mul _ _

/-- The comparison `𝟙 ⟶ F 𝟙` of the change of group functor. -/
def pushε : 𝟙_ (VecG k ωG) ≅ pushObj ωG φ.toMonoidHom (𝟙_ (VecG k ωH)) :=
  monoIso (Equiv.refl PUnit) (degPreserving_pushUnit φ) (fun _ => 1)

/-- The comparison `F X ⊗ F Y ⟶ F (X ⊗ Y)` of the change of group functor. -/
def pushμ (X Y : VecG k ωH) :
    pushObj ωG φ.toMonoidHom X ⊗ pushObj ωG φ.toMonoidHom Y ≅
      pushObj ωG φ.toMonoidHom (X ⊗ Y) :=
  monoIso (Equiv.refl (X.ι × Y.ι)) (degPreserving_pushTensor φ X Y) (fun _ => 1)

theorem pushε_hom_eq :
    (pushε φ).hom = mono (Equiv.refl PUnit) (degPreserving_pushUnit φ) (fun _ => 1) :=
  mono_congr (he := degPreserving_pushUnit φ) (fun _ => rfl) (fun _ => Units.val_one)

theorem pushμ_hom_eq (X Y : VecG k ωH) :
    (pushμ φ X Y).hom =
      mono (Equiv.refl (X.ι × Y.ι)) (degPreserving_pushTensor φ X Y) (fun _ => 1) :=
  mono_congr (he := degPreserving_pushTensor φ X Y) (fun _ => rfl) (fun _ => Units.val_one)

theorem mat_pushμ_hom_comp {X Y : VecG k ωH} {W : VecG k ωG}
    (f : pushObj ωG φ.toMonoidHom (X ⊗ Y) ⟶ W) (p : X.ι × Y.ι) (w : W.ι) :
    mat ((pushμ φ X Y).hom ≫ f) p w = mat f p w := by
  rw [pushμ_hom_eq, mat_mono_comp, one_mul]
  rfl

theorem mat_comp_pushμ_hom {X Y : VecG k ωH} {W : VecG k ωG}
    (f : W ⟶ pushObj ωG φ.toMonoidHom X ⊗ pushObj ωG φ.toMonoidHom Y) (w : W.ι)
    (p : X.ι × Y.ι) : mat (f ≫ (pushμ φ X Y).hom) w p = mat f w p := by
  rw [pushμ_hom_eq, mat_comp_mono, mul_one]
  rfl

theorem pushμ_natural_left {X Y : VecG k ωH} (f : X ⟶ Y) (X' : VecG k ωH) :
    pushMap ωG φ.toMonoidHom f ▷ pushObj ωG φ.toMonoidHom X' ≫ (pushμ φ Y X').hom =
      (pushμ φ X X').hom ≫ pushMap ωG φ.toMonoidHom (f ▷ X') := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  rw [mat_comp_pushμ_hom, mat_pushμ_hom_comp, mat_whiskerRight]
  exact (mat_whiskerRight f X' (i, j) (i', j')).symm

theorem pushμ_natural_right {X Y : VecG k ωH} (X' : VecG k ωH) (f : X ⟶ Y) :
    pushObj ωG φ.toMonoidHom X' ◁ pushMap ωG φ.toMonoidHom f ≫ (pushμ φ X' Y).hom =
      (pushμ φ X' X).hom ≫ pushMap ωG φ.toMonoidHom (X' ◁ f) := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  rw [mat_comp_pushμ_hom, mat_pushμ_hom_comp, mat_whiskerLeft]
  exact (mat_whiskerLeft X' f (i, j) (i', j')).symm

theorem push_associativity (X Y Z : VecG k ωH) :
    (pushμ φ X Y).hom ▷ pushObj ωG φ.toMonoidHom Z ≫ (pushμ φ (X ⊗ Y) Z).hom ≫
        pushMap ωG φ.toMonoidHom (α_ X Y Z).hom =
      (α_ (pushObj ωG φ.toMonoidHom X) (pushObj ωG φ.toMonoidHom Y)
          (pushObj ωG φ.toMonoidHom Z)).hom ≫
        pushObj ωG φ.toMonoidHom X ◁ (pushμ φ Y Z).hom ≫ (pushμ φ X (Y ⊗ Z)).hom := by
  rw [pushμ_hom_eq, pushμ_hom_eq, pushμ_hom_eq, pushμ_hom_eq, associator_hom_eq,
    associator_hom_eq, pushMap_mono, mono_whiskerRight, whiskerLeft_mono, mono_comp_mono,
    mono_comp_mono, mono_comp_mono, mono_comp_mono]
  refine mono_congr (fun _ => rfl) ?_
  rintro ⟨⟨x, y⟩, z⟩
  simp [φ.map_cocycle]
  rfl

theorem push_left_unitality (X : VecG k ωH) :
    (λ_ (pushObj ωG φ.toMonoidHom X)).hom =
      (pushε φ).hom ▷ pushObj ωG φ.toMonoidHom X ≫ (pushμ φ (𝟙_ (VecG k ωH)) X).hom ≫
        pushMap ωG φ.toMonoidHom (λ_ X).hom := by
  rw [pushμ_hom_eq, pushε_hom_eq, leftUnitor_hom_eq, leftUnitor_hom_eq, pushMap_mono,
    mono_whiskerRight, mono_comp_mono, mono_comp_mono]
  refine mono_congr (fun _ => rfl) ?_
  rintro ⟨u, x⟩
  rw [one_mul, one_mul]
  exact congrArg (fun t : kˣ => ((t⁻¹ : kˣ) : k)) (φ.map_one_one (X.deg x))

theorem push_right_unitality (X : VecG k ωH) :
    (ρ_ (pushObj ωG φ.toMonoidHom X)).hom =
      pushObj ωG φ.toMonoidHom X ◁ (pushε φ).hom ≫ (pushμ φ X (𝟙_ (VecG k ωH))).hom ≫
        pushMap ωG φ.toMonoidHom (ρ_ X).hom := by
  rw [pushμ_hom_eq, pushε_hom_eq, rightUnitor_hom_eq, rightUnitor_hom_eq, pushMap_mono,
    whiskerLeft_mono, mono_comp_mono, mono_comp_mono]
  refine mono_congr (fun _ => rfl) ?_
  rintro ⟨x, u⟩
  rw [one_mul, one_mul]
  exact congrArg Units.val (φ.map_one_one_right (X.deg x))

end Comparison

section Functor

variable (φ : CocycleHom ωH ωG)

/-- Change of group along a homomorphism compatible with the cocycles: degrees are
relabelled, matrices are unchanged. -/
def pushforward : VecG k ωH ⥤ VecG k ωG where
  obj X := pushObj ωG φ.toMonoidHom X
  map f := pushMap ωG φ.toMonoidHom f
  map_id _ := rfl
  map_comp _ _ := rfl

theorem pushforward_obj (X : VecG k ωH) :
    (pushforward φ).obj X = pushObj ωG φ.toMonoidHom X := rfl

theorem pushforward_map {X Y : VecG k ωH} (f : X ⟶ Y) :
    (pushforward φ).map f = pushMap ωG φ.toMonoidHom f := rfl

instance pushforward_faithful : (pushforward φ).Faithful where
  map_injective h := pushMap_injective h

instance pushforward_additive : (pushforward φ).Additive where
  map_add := rfl

instance pushforward_linear : (pushforward φ).Linear k where
  map_smul _ _ := rfl

theorem pushforward_full (hφ : Function.Injective φ.toMonoidHom) : (pushforward φ).Full where
  map_surjective {X Y} f :=
    ⟨ofMat (Matrix.of fun (i : X.ι) (j : Y.ι) => mat f i j)
      (fun _ _ h => mat_eq_zero f (fun h' => h (hφ h'))), rfl⟩

/-- The monoidal structure of the change of group functor. -/
def pushforwardCoreMonoidal : (pushforward φ).CoreMonoidal where
  εIso := pushε φ
  μIso := pushμ φ
  μIso_hom_natural_left f X' := pushμ_natural_left φ f X'
  μIso_hom_natural_right X' f := pushμ_natural_right φ X' f
  associativity X Y Z := push_associativity φ X Y Z
  left_unitality X := push_left_unitality φ X
  right_unitality X := push_right_unitality φ X

instance pushforward_monoidal : (pushforward φ).Monoidal :=
  (pushforwardCoreMonoidal φ).toMonoidal

end Functor

section EssImage

variable (φ : CocycleHom ωH ωG)

theorem degPreserving_pushChoose (X : VecG k ωG)
    (h : ∀ i, X.deg i ∈ Set.range φ.toMonoidHom) :
    Obj.DegPreserving
      (pushObj ωG φ.toMonoidHom (Obj.of k ωH X.ι fun i => (h i).choose)) X (Equiv.refl X.ι) :=
  fun i => ((h i).choose_spec).symm

/-- The essential image of the change of group functor: the objects whose basis vectors
have degrees in the range of the homomorphism. -/
theorem essImage_pushforward_iff [Nontrivial k] (X : VecG k ωG) :
    (pushforward φ).essImage X ↔ ∀ i, X.deg i ∈ Set.range φ.toMonoidHom := by
  constructor
  · rintro ⟨Y, ⟨e⟩⟩ i
    obtain ⟨j, hj⟩ := exists_deg_eq_of_iso e i
    exact ⟨Y.deg j, hj⟩
  · intro h
    exact ⟨Obj.of k ωH X.ι fun i => (h i).choose,
      ⟨monoIso (Equiv.refl X.ι) (degPreserving_pushChoose φ X h) (fun _ => 1)⟩⟩

end EssImage

end VecG

end TensorCat
