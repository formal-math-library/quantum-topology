/-
Graded vector spaces inside the Drinfeld centre of graded vector spaces, and the toric code.
-/
import Canon.TensorCat.VecG.Braided
import Canon.Lemmas.TensorCat.VecG.Pushforward
import Canon.Lemmas.TensorCat.VecG.ToricCenter
import Canon.Lemmas.TensorCat.VecG.Fusion

/-!
# Graded vector spaces inside the Drinfeld centre of graded vector spaces

Let `G` be a commutative group, `H` a group, `φ : H →* G` a homomorphism and
`σ : H →* G →* kˣ` a pairing. Relabelling degrees along `φ` and equipping the result with the
half-braiding that multiplies the exchange of factors by the pairing is a functor from the
`H`-graded vector spaces to the Drinfeld centre of the `G`-graded vector spaces with trivial
associativity constraint.

## Main definitions

* `TensorCat.VecG.centerLift φ σ`: the functor `VecG k ωH ⥤ DrinfeldCenter (VecG k 1)`; it is
  monoidal, additive, linear and faithful (instances), full when an element of `H` is
  determined by its image and its pairing with `G` (`TensorCat.VecG.centerLift_full`), and
  braided when the braiding scalars of the source are `c x y = σ x (φ y)`
  (`TensorCat.VecG.centerLiftBraided`).

## Main results

* `CategoryTheory.Functor.essSurj_of_sum_comp_eq_id`: a full and faithful additive functor from
  an idempotent complete category with finite biproducts is essentially surjective when the
  identity of every object of the target is a finite sum of morphisms through its image.
* `TensorCat.VecG.exists_braided_equivalence_toricCenter`: for the group with two elements and
  a field in which `2` is invertible, the pointed braided category on the product of two
  copies of the group, with trivial associativity constraint and braiding scalars
  `c (a₁, a₂) (b₁, b₂) = (-1) ^ (a₁ * b₂)`, is braided equivalent to the Drinfeld centre of
  the vector spaces graded by the group with two elements. The functor is `centerLift` for
  the second projection and the pairing `(-1) ^ (a₁ * u)`; it is essentially surjective
  because every object of the centre is covered by the four objects of
  `ToricCenter.PointData.exists_cover_anyon`, which lie in its image.
-/

universe u v₁ v₂

open CategoryTheory MonoidalCategory

section Cover

open Limits

universe w₁ w₂ w₃ w₄

/-- A full and faithful additive functor from an idempotent complete category with finite
biproducts is essentially surjective as soon as the identity of every object of the target is
a finite sum of morphisms through objects of its image. -/
theorem CategoryTheory.Functor.essSurj_of_sum_comp_eq_id {B : Type w₁} [Category.{w₂} B]
    {Z : Type w₃} [Category.{w₄} Z]
    [Preadditive B] [Preadditive Z] [HasFiniteBiproducts B] [IsIdempotentComplete B]
    (F : B ⥤ Z) [F.Additive] [F.Full] [F.Faithful]
    (hcover : ∀ Y : Z, ∃ (J : Type) (_ : Fintype J) (W : J → B)
      (π : ∀ j, Y ⟶ F.obj (W j)) (ι : ∀ j, F.obj (W j) ⟶ Y), ∑ j, π j ≫ ι j = 𝟙 Y) :
    F.EssSurj := by
  constructor
  intro Y
  obtain ⟨J, hJ, W, π, ι, h⟩ := hcover Y
  let _ : Fintype J := hJ
  classical
  let i : Y ⟶ F.obj (⨁ W) := ∑ j, π j ≫ F.map (biproduct.ι W j)
  let q : F.obj (⨁ W) ⟶ Y := ∑ j, F.map (biproduct.π W j) ≫ ι j
  have hiq : i ≫ q = 𝟙 Y := by
    simp only [i, q, Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
    rw [← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j]
    · rw [← F.map_comp_assoc, biproduct.ι_π_self, F.map_id, Category.id_comp]
    · intro j' _ hne
      rw [← F.map_comp_assoc, biproduct.ι_π_ne _ hne, F.map_zero, zero_comp, comp_zero]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  obtain ⟨p', hp'⟩ := F.map_surjective (q ≫ i)
  have hidem : p' ≫ p' = p' :=
    F.map_injective (by rw [F.map_comp, hp', Category.assoc, reassoc_of% hiq])
  obtain ⟨W', m, e, hme, hem⟩ := IsIdempotentComplete.idempotents_split (⨁ W) p' hidem
  refine ⟨W', ⟨⟨F.map m ≫ q, i ≫ F.map e, ?_, ?_⟩⟩⟩
  · have h1 : (F.map m ≫ q) ≫ i ≫ F.map e = F.map (m ≫ p' ≫ e) := by
      rw [F.map_comp, F.map_comp, hp']
      simp only [Category.assoc]
    rw [h1, ← hem, Category.assoc, hme, Category.comp_id, hme, F.map_id]
  · have h2 : (i ≫ F.map e) ≫ F.map m ≫ q = i ≫ F.map p' ≫ q := by
      rw [← hem, F.map_comp]
      simp only [Category.assoc]
    rw [h2, hp', Category.assoc, hiq, Category.comp_id, hiq]

end Cover

namespace TensorCat

namespace DrinfeldCenter

/-- An isomorphism of the centre from an isomorphism of the underlying objects that commutes
with the half-braidings. -/
noncomputable def isoOfHalfBraidingComm {C : Type*} [Category C] [MonoidalCategory C]
    {X Y : DrinfeldCenter C} (e : (forget C).obj X ≅ (forget C).obj Y)
    (comm : ∀ U : C,
      e.hom ▷ U ≫ (halfBraiding Y U).hom = (halfBraiding X U).hom ≫ U ◁ e.hom) :
    X ≅ Y :=
  have : IsIso ((forget C).map (DrinfeldCenter.homMk e.hom comm)) := by
    rw [forget_map_homMk]
    infer_instance
  have := isIso_of_reflects_iso (DrinfeldCenter.homMk e.hom comm) (forget C)
  asIso (DrinfeldCenter.homMk e.hom comm)

/-- The underlying morphism of the isomorphism of the centre is the given isomorphism. -/
theorem forget_map_isoOfHalfBraidingComm_hom {C : Type*} [Category C] [MonoidalCategory C]
    {X Y : DrinfeldCenter C} (e : (forget C).obj X ≅ (forget C).obj Y)
    (comm : ∀ U : C,
      e.hom ▷ U ≫ (halfBraiding Y U).hom = (halfBraiding X U).hom ≫ U ◁ e.hom) :
    (forget C).map (isoOfHalfBraidingComm e comm).hom = e.hom := rfl

end DrinfeldCenter

namespace VecG

open groupCohomology DrinfeldCenter

variable {k : Type u} [CommRing k] {H : Type v₁} [Group H] {G : Type v₂} [CommGroup G]
  {ωH : mulCocycles₃ H kˣ}

section Lift

variable (φ : CocycleHom ωH (1 : mulCocycles₃ G kˣ)) (σ : H →* G →* kˣ)

/-- A homomorphism of groups is compatible with the cocycles when the cocycle of the source
takes the value `1` everywhere and the cocycle of the target is the trivial one. -/
def CocycleHom.ofTrivial (f : H →* G) (h : ∀ a b c : H, ωH.1 a b c = 1) :
    CocycleHom ωH (1 : mulCocycles₃ G kˣ) where
  toMonoidHom := f
  map_cocycle a b c := (h a b c).symm

/-- The trivial cocycle takes the value `1` everywhere. -/
theorem one_cocycle_apply (a b c : G) : ((1 : mulCocycles₃ G kˣ).1 a b c : kˣ) = 1 := rfl

/-- The exchange of an object with relabelled degrees and an object of the target, multiplied
on the basis vector `(i, j)` by the value of the pairing at the original degree of `i` and the
degree of `j`. -/
def liftBraidingIso (X : VecG k ωH) (U : VecG k (1 : mulCocycles₃ G kˣ)) :
    pushObj (1 : mulCocycles₃ G kˣ) φ.toMonoidHom X ⊗ U ≅
      U ⊗ pushObj (1 : mulCocycles₃ G kˣ) φ.toMonoidHom X :=
  monoIso (Equiv.prodComm X.ι U.ι)
    (degPreserving_prodComm (pushObj (1 : mulCocycles₃ G kˣ) φ.toMonoidHom X) U)
    (fun p : X.ι × U.ι => σ (X.deg p.1) (U.deg p.2))

/-- The exchange with the pairing as a monomial morphism. -/
theorem liftBraidingIso_hom (X : VecG k ωH) (U : VecG k (1 : mulCocycles₃ G kˣ)) :
    (liftBraidingIso φ σ X U).hom = mono (Equiv.prodComm X.ι U.ι)
      (degPreserving_prodComm (pushObj (1 : mulCocycles₃ G kˣ) φ.toMonoidHom X) U)
      (fun p : X.ι × U.ι => (σ (X.deg p.1) (U.deg p.2) : k)) := rfl

/-- The exchange with the pairing is natural in the object of the target. -/
theorem liftBraidingIso_naturality (X : VecG k ωH) {U U' : VecG k (1 : mulCocycles₃ G kˣ)}
    (f : U ⟶ U') :
    pushObj (1 : mulCocycles₃ G kˣ) φ.toMonoidHom X ◁ f ≫ (liftBraidingIso φ σ X U').hom =
      (liftBraidingIso φ σ X U).hom ≫
        f ▷ pushObj (1 : mulCocycles₃ G kˣ) φ.toMonoidHom X := by
  apply hom_ext
  rintro ⟨i, j⟩ ⟨j', i'⟩
  rw [liftBraidingIso_hom, liftBraidingIso_hom, mat_comp_mono, mat_mono_comp, mat_whiskerLeft,
    mat_whiskerRight]
  change (if i = i' then mat f j j' else 0) * (σ (X.deg i') (U'.deg j') : k) =
    (σ (X.deg i) (U.deg j) : k) * (if i = i' then mat f j j' else 0)
  by_cases h : i = i'
  · subst h
    by_cases hd : U.deg j = U'.deg j'
    · rw [hd, if_pos rfl]
      ring
    · simp [mat_eq_zero f hd]
  · simp [h]

/-- The exchange with the pairing at a tensor product is the composite of the exchanges at the
two factors: the pairing is multiplicative in its second argument. -/
theorem liftBraidingIso_tensor (X : VecG k ωH) (U U' : VecG k (1 : mulCocycles₃ G kˣ)) :
    (liftBraidingIso φ σ X (U ⊗ U')).hom =
      (α_ _ _ _).inv ≫ (liftBraidingIso φ σ X U).hom ▷ U' ≫ (α_ _ _ _).hom ≫
        U ◁ (liftBraidingIso φ σ X U').hom ≫ (α_ _ _ _).inv := by
  rw [liftBraidingIso_hom, liftBraidingIso_hom, liftBraidingIso_hom, associator_inv_eq,
    associator_inv_eq, associator_hom_eq, mono_whiskerRight, whiskerLeft_mono, mono_comp_mono,
    mono_comp_mono, mono_comp_mono, mono_comp_mono]
  refine mono_congr ?_ ?_
  · rintro ⟨x, u, u'⟩
    rfl
  · rintro ⟨x, u, u'⟩
    change (σ (X.deg x) (U.deg u * U'.deg u') : k) =
      (((1 : kˣ)⁻¹ : kˣ) : k) * ((σ (X.deg x) (U.deg u) : k) * (((1 : kˣ) : k) *
        ((σ (X.deg x) (U'.deg u') : k) * (((1 : kˣ)⁻¹ : kˣ) : k))))
    simp [map_mul]

/-- The half-braiding of an object with relabelled degrees given by the pairing. -/
def liftHalfBraiding (X : VecG k ωH) :
    HalfBraiding (pushObj (1 : mulCocycles₃ G kˣ) φ.toMonoidHom X) where
  β U := liftBraidingIso φ σ X U
  monoidal U U' := liftBraidingIso_tensor φ σ X U U'
  naturality f := liftBraidingIso_naturality φ σ X f

/-- The object of the centre given by an object with relabelled degrees and the half-braiding
of the pairing. -/
def liftObj (X : VecG k ωH) : DrinfeldCenter (VecG k (1 : mulCocycles₃ G kˣ)) :=
  DrinfeldCenter.mk (pushObj (1 : mulCocycles₃ G kˣ) φ.toMonoidHom X) (liftHalfBraiding φ σ X)

/-- The half-braiding of the object of the centre is the exchange with the pairing. -/
theorem halfBraiding_liftObj_hom (X : VecG k ωH) (U : VecG k (1 : mulCocycles₃ G kˣ)) :
    (halfBraiding (liftObj φ σ X) U).hom = (liftBraidingIso φ σ X U).hom := rfl

/-- The exchange with the pairing is natural in the object of the source. -/
theorem liftBraidingIso_comm {X Y : VecG k ωH} (f : X ⟶ Y)
    (U : VecG k (1 : mulCocycles₃ G kˣ)) :
    pushMap (1 : mulCocycles₃ G kˣ) φ.toMonoidHom f ▷ U ≫ (liftBraidingIso φ σ Y U).hom =
      (liftBraidingIso φ σ X U).hom ≫
        U ◁ pushMap (1 : mulCocycles₃ G kˣ) φ.toMonoidHom f := by
  apply hom_ext
  rintro ⟨i, j⟩ ⟨j', i'⟩
  rw [liftBraidingIso_hom, liftBraidingIso_hom, mat_comp_mono, mat_mono_comp, mat_whiskerLeft,
    mat_whiskerRight]
  change (if j = j' then mat f i i' else 0) * (σ (Y.deg i') (U.deg j') : k) =
    (σ (X.deg i) (U.deg j) : k) * (if j = j' then mat f i i' else 0)
  by_cases h : j = j'
  · subst h
    by_cases hd : X.deg i = Y.deg i'
    · rw [hd, if_pos rfl]
      ring
    · simp [mat_eq_zero f hd]
  · simp [h]

/-- The morphism of the centre given by a morphism with relabelled degrees. -/
def liftMap {X Y : VecG k ωH} (f : X ⟶ Y) : liftObj φ σ X ⟶ liftObj φ σ Y :=
  DrinfeldCenter.homMk (pushMap (1 : mulCocycles₃ G kˣ) φ.toMonoidHom f)
    (liftBraidingIso_comm φ σ f)

/-- The underlying morphism of the morphism of the centre is the morphism with relabelled
degrees. -/
theorem forget_map_liftMap {X Y : VecG k ωH} (f : X ⟶ Y) :
    (forget _).map (liftMap φ σ f) = pushMap (1 : mulCocycles₃ G kˣ) φ.toMonoidHom f := rfl

/-- The functor to the centre: degrees are relabelled and the half-braiding is the exchange
multiplied by the pairing. -/
def centerLift : VecG k ωH ⥤ DrinfeldCenter (VecG k (1 : mulCocycles₃ G kˣ)) where
  obj X := liftObj φ σ X
  map f := liftMap φ σ f
  map_id _ := DrinfeldCenter.hom_ext rfl
  map_comp _ _ := DrinfeldCenter.hom_ext rfl

/-- The unit comparison of the relabelling of degrees commutes with the half-braidings. -/
theorem pushε_comm (U : VecG k (1 : mulCocycles₃ G kˣ)) :
    (pushε φ).hom ▷ U ≫ (liftBraidingIso φ σ (𝟙_ (VecG k ωH)) U).hom =
      ((λ_ U).hom ≫ (ρ_ U).inv) ≫ U ◁ (pushε φ).hom := by
  rw [pushε_hom_eq, liftBraidingIso_hom, leftUnitor_hom_eq, rightUnitor_inv_eq,
    mono_whiskerRight, whiskerLeft_mono, mono_comp_mono, mono_comp_mono, mono_comp_mono]
  refine mono_congr ?_ ?_
  · rintro ⟨u, x⟩
    rfl
  · rintro ⟨u, x⟩
    change (1 : k) * (σ (1 : H) (U.deg x) : k) =
      (((1 : kˣ)⁻¹ : kˣ) : k) * (((1 : kˣ)⁻¹ : kˣ) : k) * 1
    simp

/-- The tensor comparison of the relabelling of degrees commutes with the half-braidings: the
pairing is multiplicative in its first argument. -/
theorem pushμ_comm (X Y : VecG k ωH) (U : VecG k (1 : mulCocycles₃ G kˣ)) :
    (pushμ φ X Y).hom ▷ U ≫ (liftBraidingIso φ σ (X ⊗ Y) U).hom =
      ((α_ _ _ _).hom ≫ pushObj (1 : mulCocycles₃ G kˣ) φ.toMonoidHom X ◁
          (liftBraidingIso φ σ Y U).hom ≫ (α_ _ _ _).inv ≫
        (liftBraidingIso φ σ X U).hom ▷ pushObj (1 : mulCocycles₃ G kˣ) φ.toMonoidHom Y ≫
          (α_ _ _ _).hom) ≫ U ◁ (pushμ φ X Y).hom := by
  rw [pushμ_hom_eq, liftBraidingIso_hom, liftBraidingIso_hom, liftBraidingIso_hom,
    associator_hom_eq, associator_hom_eq, associator_inv_eq, mono_whiskerRight,
    mono_whiskerRight, whiskerLeft_mono, whiskerLeft_mono, mono_comp_mono, mono_comp_mono,
    mono_comp_mono, mono_comp_mono, mono_comp_mono, mono_comp_mono]
  refine mono_congr ?_ ?_
  · rintro ⟨⟨x, y⟩, u⟩
    rfl
  · rintro ⟨⟨x, y⟩, u⟩
    change (1 : k) * (σ (X.deg x * Y.deg y) (U.deg u) : k) =
      ((1 : kˣ) : k) * ((σ (Y.deg y) (U.deg u) : k) * ((((1 : kˣ)⁻¹ : kˣ) : k) *
        ((σ (X.deg x) (U.deg u) : k) * ((1 : kˣ) : k)))) * 1
    simp [map_mul, mul_comm]

/-- The monoidal structure of the functor to the centre: the comparison isomorphisms are
those of the relabelling of degrees. -/
noncomputable def centerLiftCoreMonoidal : (centerLift φ σ).CoreMonoidal where
  εIso := isoOfHalfBraidingComm (X := 𝟙_ _) (Y := liftObj φ σ (𝟙_ (VecG k ωH))) (pushε φ)
    (pushε_comm φ σ)
  μIso X Y := isoOfHalfBraidingComm (X := liftObj φ σ X ⊗ liftObj φ σ Y)
    (Y := liftObj φ σ (X ⊗ Y)) (pushμ φ X Y) (pushμ_comm φ σ X Y)
  μIso_hom_natural_left f X' := DrinfeldCenter.hom_ext (pushμ_natural_left φ f X')
  μIso_hom_natural_right X' f := DrinfeldCenter.hom_ext (pushμ_natural_right φ X' f)
  associativity X Y Z := DrinfeldCenter.hom_ext (push_associativity φ X Y Z)
  left_unitality X := DrinfeldCenter.hom_ext (push_left_unitality φ X)
  right_unitality X := DrinfeldCenter.hom_ext (push_right_unitality φ X)

/-- The functor to the centre is monoidal. -/
noncomputable instance centerLift_monoidal : (centerLift φ σ).Monoidal :=
  (centerLiftCoreMonoidal φ σ).toMonoidal

/-- The functor to the centre is faithful. -/
instance centerLift_faithful : (centerLift φ σ).Faithful where
  map_injective h := pushMap_injective (congrArg (fun f => (forget _).map f) h)

/-- The functor to the centre is additive. -/
instance centerLift_additive : (centerLift φ σ).Additive where
  map_add {_ _ f g} := DrinfeldCenter.hom_ext <|
    Eq.trans (b := (forget _).map ((centerLift φ σ).map f) +
      (forget _).map ((centerLift φ σ).map g)) rfl
      (DrinfeldCenter.forget_map_add ((centerLift φ σ).map f) ((centerLift φ σ).map g)).symm

/-- The functor to the centre is linear. -/
instance centerLift_linear : (centerLift φ σ).Linear k where
  map_smul f r := DrinfeldCenter.hom_ext <|
    Eq.trans (b := r • (forget _).map ((centerLift φ σ).map f)) rfl
      (DrinfeldCenter.forget_map_smul k r ((centerLift φ σ).map f)).symm

/-- A morphism between two objects with relabelled degrees that commutes with the exchanges
with a one-dimensional object intertwines the values of the pairing. -/
theorem mat_mul_pairing_of_comm {X Y : VecG k ωH}
    (m : pushObj (1 : mulCocycles₃ G kˣ) φ.toMonoidHom X ⟶
      pushObj (1 : mulCocycles₃ G kˣ) φ.toMonoidHom Y) (u : G)
    (hm : m ▷ single k (1 : mulCocycles₃ G kˣ) u ≫
        (liftBraidingIso φ σ Y (single k (1 : mulCocycles₃ G kˣ) u)).hom =
      (liftBraidingIso φ σ X (single k (1 : mulCocycles₃ G kˣ) u)).hom ≫
        single k (1 : mulCocycles₃ G kˣ) u ◁ m) (i : X.ι) (j : Y.ι) :
    mat m i j * (σ (Y.deg j) u : k) = (σ (X.deg i) u : k) * mat m i j := by
  have h := congrArg (fun f => mat f (i, PUnit.unit) (PUnit.unit, j)) hm
  simp only [liftBraidingIso_hom] at h
  rw [mat_comp_mono, mat_mono_comp, mat_whiskerLeft, mat_whiskerRight] at h
  change (if PUnit.unit = PUnit.unit then mat m i j else 0) * (σ (Y.deg j) u : k) =
    (σ (X.deg i) u : k) * (if PUnit.unit = PUnit.unit then mat m i j else 0) at h
  rwa [if_pos rfl] at h

/-- A morphism between two objects with relabelled degrees that commutes with the exchanges
with the one-dimensional objects has non-zero matrix entries only between basis vectors whose
degrees have the same pairing with every element of the target group. -/
theorem pairing_eq_of_mat_ne_zero [NoZeroDivisors k] {X Y : VecG k ωH}
    (m : pushObj (1 : mulCocycles₃ G kˣ) φ.toMonoidHom X ⟶
      pushObj (1 : mulCocycles₃ G kˣ) φ.toMonoidHom Y) (u : G)
    (hm : m ▷ single k (1 : mulCocycles₃ G kˣ) u ≫
        (liftBraidingIso φ σ Y (single k (1 : mulCocycles₃ G kˣ) u)).hom =
      (liftBraidingIso φ σ X (single k (1 : mulCocycles₃ G kˣ) u)).hom ≫
        single k (1 : mulCocycles₃ G kˣ) u ◁ m) {i : X.ι} {j : Y.ι}
    (hij : mat m i j ≠ 0) : σ (X.deg i) u = σ (Y.deg j) u := by
  have h := mat_mul_pairing_of_comm φ σ m u hm i j
  have h' : ((σ (Y.deg j) u : k) - (σ (X.deg i) u : k)) * mat m i j = 0 := by
    rw [sub_mul, ← h, mul_comm, sub_self]
  rcases mul_eq_zero.1 h' with h0 | h0
  · exact (Units.ext (sub_eq_zero.1 h0)).symm
  · exact absurd h0 hij

/-- The functor to the centre is full when the degree of a basis vector is determined by its
image under the homomorphism and its pairing with the target group. -/
theorem centerLift_full [NoZeroDivisors k]
    (hsep : ∀ x y : H, φ.toMonoidHom x = φ.toMonoidHom y → (∀ u : G, σ x u = σ y u) →
      x = y) :
    (centerLift φ σ).Full where
  map_surjective {X Y} g := by
    obtain ⟨m, hm⟩ : ∃ m : pushObj (1 : mulCocycles₃ G kˣ) φ.toMonoidHom X ⟶
        pushObj (1 : mulCocycles₃ G kˣ) φ.toMonoidHom Y, m = (forget _).map g := ⟨_, rfl⟩
    have hcomm : ∀ u : G, m ▷ single k (1 : mulCocycles₃ G kˣ) u ≫
        (liftBraidingIso φ σ Y (single k (1 : mulCocycles₃ G kˣ) u)).hom =
      (liftBraidingIso φ σ X (single k (1 : mulCocycles₃ G kˣ) u)).hom ≫
        single k (1 : mulCocycles₃ G kˣ) u ◁ m := by
      intro u
      subst hm
      exact halfBraiding_comm g (single k (1 : mulCocycles₃ G kˣ) u)
    refine ⟨ofMat (X := X) (Y := Y) (Matrix.of fun (i : X.ι) (j : Y.ι) => mat m i j)
      (fun i j h => ?_), DrinfeldCenter.hom_ext ?_⟩
    · by_contra hij
      refine h (hsep _ _ ?_ fun u => pairing_eq_of_mat_ne_zero φ σ m u (hcomm u) hij)
      by_contra hd
      exact hij (mat_eq_zero m hd)
    · exact (show (forget _).map ((centerLift φ σ).map
          (ofMat (X := X) (Y := Y) (Matrix.of fun (i : X.ι) (j : Y.ι) => mat m i j) _)) = m
        from rfl).trans hm

end Lift

section Braided

variable {H : Type v₁} [CommGroup H] {ωH : mulCocycles₃ H kˣ}
  (φ : CocycleHom ωH (1 : mulCocycles₃ G kˣ)) (σ : H →* G →* kˣ)

/-- The functor to the centre is braided for the braiding of the source given by the scalars
`c`, when `c x y` is the pairing of `x` with the image of `y`. -/
@[instance_reducible]
noncomputable def centerLiftBraided (c : H → H → kˣ) (h : IsAbelianMulCocycle₃ ωH.1 c)
    (hc : ∀ x y, c x y = σ x (φ.toMonoidHom y)) :
    letI := braidedOfScalars c h
    (centerLift φ σ).Braided :=
  letI := braidedOfScalars c h
  { centerLift_monoidal φ σ with
    braided := fun X Y => DrinfeldCenter.hom_ext (by
      change (pushμ φ X Y).hom ≫ pushMap (1 : mulCocycles₃ G kˣ) φ.toMonoidHom
          (braidingIso c X Y).hom =
        (liftBraidingIso φ σ X (pushObj (1 : mulCocycles₃ G kˣ) φ.toMonoidHom Y)).hom ≫
          (pushμ φ Y X).hom
      rw [pushμ_hom_eq, pushμ_hom_eq, braidingIso_hom, pushMap_mono, liftBraidingIso_hom,
        mono_comp_mono, mono_comp_mono]
      refine mono_congr ?_ ?_
      · rintro ⟨x, y⟩
        rfl
      · rintro ⟨x, y⟩
        change (1 : k) * (c (X.deg x) (Y.deg y) : k) =
          (σ (X.deg x) (φ.toMonoidHom (Y.deg y)) : k) * 1
        rw [hc]
        ring) }

end Braided

section Toric

open ToricCenter

variable (k : Type u) [Field k]

/-- The character of the group with two elements that takes the value `-1` at the non-trivial
element. -/
def toricSignChar : Multiplicative (ZMod 2) →* kˣ where
  toFun u := if u = 1 then 1 else -1
  map_one' := if_pos rfl
  map_mul' u v := by
    rcases eq_one_or_eq_zmodTwoGen u with rfl | rfl <;>
      rcases eq_one_or_eq_zmodTwoGen v with rfl | rfl <;>
      simp [zmodTwoGen_ne_one, zmodTwoGen_mul_self]

/-- The value of the sign character. -/
theorem toricSignChar_apply (u : Multiplicative (ZMod 2)) :
    toricSignChar k u = if u = 1 then 1 else -1 := rfl

/-- The pairing of the product of two copies of the group with two elements with the group with
two elements: the sign character of the product of the first coordinate with the element. -/
def toricPairing : Multiplicative (ZMod 2 × ZMod 2) →* Multiplicative (ZMod 2) →* kˣ where
  toFun p := (toricSignChar k).comp
    (AddMonoidHom.toMultiplicative (AddMonoidHom.mulLeft (Multiplicative.toAdd p).1))
  map_one' := by
    refine MonoidHom.ext fun u => ?_
    change toricSignChar k
      (Multiplicative.ofAdd ((0 : ZMod 2) * (Multiplicative.toAdd u : ZMod 2))) = 1
    rw [zero_mul]
    exact map_one _
  map_mul' p q := by
    refine MonoidHom.ext fun u => ?_
    change toricSignChar k (Multiplicative.ofAdd
        (((Multiplicative.toAdd p).1 + (Multiplicative.toAdd q).1) *
          (Multiplicative.toAdd u : ZMod 2))) =
      toricSignChar k (Multiplicative.ofAdd
          ((Multiplicative.toAdd p).1 * (Multiplicative.toAdd u : ZMod 2))) *
        toricSignChar k (Multiplicative.ofAdd
          ((Multiplicative.toAdd q).1 * (Multiplicative.toAdd u : ZMod 2)))
    rw [add_mul, ofAdd_add, map_mul]

/-- The value of the pairing. -/
theorem toricPairing_apply (p : Multiplicative (ZMod 2 × ZMod 2)) (u : Multiplicative (ZMod 2)) :
    toricPairing k p u =
      if (Multiplicative.toAdd p).1 = 1 ∧ (Multiplicative.toAdd u : ZMod 2) = 1 then -1
      else 1 := by
  have key : ∀ a b : ZMod 2, Multiplicative.ofAdd (a * b) = (1 : Multiplicative (ZMod 2)) ↔
      ¬ (a = 1 ∧ b = 1) := by decide
  change toricSignChar k (Multiplicative.ofAdd
    ((Multiplicative.toAdd p).1 * (Multiplicative.toAdd u : ZMod 2))) = _
  rw [toricSignChar_apply]
  by_cases h : (Multiplicative.toAdd p).1 = 1 ∧ (Multiplicative.toAdd u : ZMod 2) = 1
  · rw [if_pos h, if_neg (fun h' => (key _ _).1 h' h)]
  · rw [if_neg h, if_pos ((key _ _).2 h)]

variable {k}

/-- The projection of the product of two copies of the group with two elements onto its
second factor. -/
def toricProj : Multiplicative (ZMod 2 × ZMod 2) →* Multiplicative (ZMod 2) :=
  AddMonoidHom.toMultiplicative (AddMonoidHom.snd (ZMod 2) (ZMod 2))

/-- If `2` is invertible, the unit `-1` is not `1`. -/
theorem units_neg_one_ne_one (h2 : (2 : k) ≠ 0) : (-1 : kˣ) ≠ 1 := by
  intro h
  have h' : (-1 : k) = 1 := congrArg Units.val h
  apply h2
  rw [← one_add_one_eq_two]
  nth_rewrite 1 [← h']
  exact neg_add_cancel 1

/-- An element of the product of two copies of the group with two elements is determined by
its second coordinate and its pairing with the group with two elements. -/
theorem toric_separated (h2 : (2 : k) ≠ 0) (x y : Multiplicative (ZMod 2 × ZMod 2))
    (h1 : toricProj x = toricProj y) (hp : ∀ u, toricPairing k x u = toricPairing k y u) :
    x = y := by
  have key : ∀ a b : ZMod 2, (a = 1 ↔ b = 1) → a = b := by decide
  have h3 := hp zmodTwoGen
  rw [toricPairing_apply, toricPairing_apply] at h3
  have h4 : (Multiplicative.toAdd zmodTwoGen : ZMod 2) = 1 := rfl
  simp only [h4, and_true] at h3
  have h5 : (Multiplicative.toAdd x).1 = (Multiplicative.toAdd y).1 := by
    apply key
    by_cases hx : (Multiplicative.toAdd x).1 = 1 <;> by_cases hy : (Multiplicative.toAdd y).1 = 1
    · exact iff_of_true hx hy
    · rw [if_pos hx, if_neg hy] at h3
      exact absurd h3 (units_neg_one_ne_one h2)
    · rw [if_neg hx, if_pos hy] at h3
      exact absurd h3.symm (units_neg_one_ne_one h2)
    · exact iff_of_false hx hy
  have h6 : (Multiplicative.toAdd x).2 = (Multiplicative.toAdd y).2 := h1
  exact Prod.ext h5 h6

/-- The functor to the centre given by the second projection and the pairing is full. -/
theorem centerLift_toric_full (h2 : (2 : k) ≠ 0)
    {ωH : mulCocycles₃ (Multiplicative (ZMod 2 × ZMod 2)) kˣ}
    (hω : ∀ a b c, ωH.1 a b c = 1) :
    (centerLift (CocycleHom.ofTrivial toricProj hω) (toricPairing k)).Full :=
  centerLift_full _ _ (toric_separated h2)

/-- The functor to the centre given by the second projection and the pairing is essentially
surjective: its image contains the four central objects that generate the centre, and the
source is idempotent complete with finite direct sums. -/
theorem centerLift_toric_essSurj (h2 : (2 : k) ≠ 0)
    {ωH : mulCocycles₃ (Multiplicative (ZMod 2 × ZMod 2)) kˣ}
    (hω : ∀ a b c, ωH.1 a b c = 1) :
    (centerLift (CocycleHom.ofTrivial toricProj hω) (toricPairing k)).EssSurj := by
  let _ : BraidedCategory (VecG k (1 : mulCocycles₃ (Multiplicative (ZMod 2)) kˣ)) :=
    braidedOfScalars 1 isAbelianMulCocycle₃_one
  have hfull := centerLift_toric_full h2 hω
  have hic : IsIdempotentComplete (VecG k ωH) :=
    SemisimpleAbelian.isIdempotentComplete_of_isLocallyFinite k
  have hiso : ∀ a s : Bool, Nonempty ((zmodTwoPointData k 1).anyon a s ≅
      (centerLift (CocycleHom.ofTrivial toricProj hω) (toricPairing k)).obj
        (single k ωH (Multiplicative.ofAdd (bitOfBool s, bitOfBool a)))) := by
    intro a s
    have hsgn : ((toricPairing k (Multiplicative.ofAdd (bitOfBool s, bitOfBool a))
        zmodTwoGen : kˣ) : k) = (zmodTwoPointData k 1).sgn s := by
      rw [toricPairing_apply]
      cases s
      · rw [if_neg (fun h => (show (0 : ZMod 2) ≠ 1 by decide) h.1)]
        rfl
      · rw [if_pos ⟨rfl, rfl⟩]
        rfl
    have u : (DrinfeldCenter.forget _).obj
        ((centerLift (CocycleHom.ofTrivial toricProj hω) (toricPairing k)).obj
          (single k ωH (Multiplicative.ofAdd (bitOfBool s, bitOfBool a)))) ≅
        (zmodTwoPointData k 1).pt a := by
      cases a
      · exact Iso.refl _
      · exact Iso.refl _
    refine (zmodTwoPointData k 1).nonempty_iso_of_pt (Iso.refl _) u
      ((zmodTwoPointData k 1).psi_anyon a s) ?_
    apply psi_eq_of_halfBraiding
    rw [MonoidalLinear.smul_whiskerRight, MonoidalCategory.id_whiskerRight, Linear.smul_comp,
      Category.id_comp]
    apply hom_ext
    rintro ⟨i, j⟩ ⟨j', i'⟩
    change (if (j, i) = (j', i') then
        ((toricPairing k (Multiplicative.ofAdd (bitOfBool s, bitOfBool a)) zmodTwoGen : kˣ) : k)
      else 0) = (zmodTwoPointData k 1).sgn s * (if (j, i) = (j', i') then ((1 : kˣ) : k) else 0)
    rw [hsgn, Units.val_one, mul_ite, mul_one, mul_zero]
  refine CategoryTheory.Functor.essSurj_of_sum_comp_eq_id _ fun Y => ?_
  obtain ⟨J, hJ, a, s, π, ι, h⟩ := (zmodTwoPointData k 1).exists_cover_anyon h2 Y
  refine ⟨J, hJ, fun j => single k ωH (Multiplicative.ofAdd (bitOfBool (s j), bitOfBool (a j))),
    fun j => π j ≫ (hiso (a j) (s j)).some.hom, fun j => (hiso (a j) (s j)).some.inv ≫ ι j, ?_⟩
  simpa using h

/-- The pointed braided category on the product of two copies of the group with two
elements, with trivial associativity constraint and braiding scalars
`c (a₁, a₂) (b₁, b₂) = (-1) ^ (a₁ * b₂)`, is braided equivalent to the Drinfeld centre of the
vector spaces graded by the group with two elements, over any field in which `2` is
invertible: there is a braided, additive, linear functor between them that is an equivalence
of categories. It sends the one-dimensional object of degree `(a₁, a₂)` to the
one-dimensional object of degree `a₂` with the half-braiding that multiplies the exchange
with an object of degree `u` by `(-1) ^ (a₁ * u)`. -/
theorem exists_braided_equivalence_toricCenter (k : Type u) [Field k] (h2 : (2 : k) ≠ 0)
    (ζ : mulAbelianCocycles₃ (Multiplicative (ZMod 2 × ZMod 2)) kˣ)
    (hω : ∀ a b c, ζ.1.1 a b c = 1)
    (hc : ∀ p q, ζ.1.2 p q =
      if (Multiplicative.toAdd p).1 = 1 ∧ (Multiplicative.toAdd q).2 = 1 then -1 else 1) :
    ∃ (F : VecG k (mulAbelianCocycles₃.toCocycle ζ) ⥤
        DrinfeldCenter (VecG k (1 : mulCocycles₃ (Multiplicative (ZMod 2)) kˣ)))
      (_ : F.Braided), F.Additive ∧ F.Linear k ∧ F.IsEquivalence := by
  have hω' : ∀ a b c, (mulAbelianCocycles₃.toCocycle ζ).1 a b c = 1 := hω
  have hc' : ∀ x y, ζ.1.2 x y =
      toricPairing k x ((CocycleHom.ofTrivial (k := k) toricProj hω').toMonoidHom y) := by
    intro x y
    rw [hc, toricPairing_apply]
    rfl
  have := centerLift_toric_full h2 hω'
  have := centerLift_toric_essSurj h2 hω'
  exact ⟨centerLift (CocycleHom.ofTrivial toricProj hω') (toricPairing k),
    centerLiftBraided (CocycleHom.ofTrivial toricProj hω') (toricPairing k) ζ.1.2 ζ.2 hc',
    inferInstance, inferInstance, { }⟩

end Toric

end VecG

end TensorCat
