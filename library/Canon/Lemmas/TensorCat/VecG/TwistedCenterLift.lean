/-
Graded vector spaces inside the Drinfeld centre of twisted graded vector spaces.
-/
import Canon.Lemmas.TensorCat.VecG.CenterLift

/-!
# Graded vector spaces inside the Drinfeld centre of twisted graded vector spaces

Let `G` be a commutative group with a 3-cocycle `ωG`, `H` a group with a 3-cocycle `ωH`,
`φ : H →* G` a homomorphism that carries `ωG` back to `ωH`, and `σ : H → G → kˣ` a function.
Relabelling degrees along `φ` and exchanging factors with the scalars `σ` is a functor from
the `H`-graded vector spaces to the Drinfeld centre of the `G`-graded vector spaces, as soon
as `σ` is a twisted pairing (`TensorCat.VecG.IsTwistedPairing`): multiplicative in each
variable up to the values of `ωG` that the half-braiding of a tensor product and the tensor
product of two half-braidings involve.  For the trivial cocycle on `G` these are the functions
that are multiplicative in each variable (`TensorCat.VecG.isTwistedPairing_one`), the pairings
of `TensorCat.VecG.centerLift`.

## Main definitions

* `TensorCat.VecG.IsTwistedPairing φ σ`: the two laws.
* `TensorCat.VecG.twistedCenterLift φ hσ`: the functor
  `VecG k ωH ⥤ DrinfeldCenter (VecG k ωG)` of a twisted pairing; it is monoidal, additive,
  linear and faithful (instances), full when an element of `H` is determined by its image and
  its scalars (`TensorCat.VecG.twistedCenterLift_full`), and braided when the braiding scalars
  of the source are `c x y = σ x (φ y)` (`TensorCat.VecG.twistedCenterLiftBraided`).
* `TensorCat.VecG.IsTwistedPairing.abelianCocycle`: for commutative `H`, the abelian
  3-cocycle on `H` made of `ωH` and these braiding scalars.
-/

universe u v₁ v₂

open CategoryTheory MonoidalCategory

namespace TensorCat

namespace VecG

open groupCohomology DrinfeldCenter

variable {k : Type u} [CommRing k] {H : Type v₁} [Group H] {G : Type v₂} [CommGroup G]
  {ωH : mulCocycles₃ H kˣ} {ωG : mulCocycles₃ G kˣ}

section Lift

variable (φ : CocycleHom ωH ωG) (σ : H → G → kˣ)

/-- A function `σ : H → G → kˣ` is a twisted pairing for a homomorphism `φ : H →* G` and a
3-cocycle `ωG` on `G` when, for each `h`, the scalars `σ h u` are those of a half-braiding of
the one-dimensional object of degree `φ h` with the one-dimensional objects of degrees `u`,
and the half-braiding of `h * h'` is the tensor product of those of `h` and `h'`. -/
def IsTwistedPairing : Prop :=
  (∀ (h : H) (u u' : G), σ h (u * u') =
    (ωG.1 (φ.toMonoidHom h) u u')⁻¹ * (σ h u * (ωG.1 u (φ.toMonoidHom h) u' *
      (σ h u' * (ωG.1 u u' (φ.toMonoidHom h))⁻¹)))) ∧
  ∀ (h h' : H) (u : G), σ (h * h') u =
    ωG.1 (φ.toMonoidHom h) (φ.toMonoidHom h') u * (σ h' u *
      ((ωG.1 (φ.toMonoidHom h) u (φ.toMonoidHom h'))⁻¹ *
        (σ h u * ωG.1 u (φ.toMonoidHom h) (φ.toMonoidHom h'))))

variable {φ σ}

/-- The scalars of a twisted pairing at the unit of the source are those of the half-braiding
of the unit object. -/
theorem IsTwistedPairing.map_one (hσ : IsTwistedPairing φ σ) (u : G) :
    σ 1 u = (ωG.1 1 1 u)⁻¹ * (ωG.1 u 1 1)⁻¹ := by
  have h1 : ωG.1 1 u 1 = 1 := by
    have h := (mem_mulCocycles₃.1 ωG.2) 1 1 u 1
    simp only [mul_one, one_mul] at h
    have h' : (ωG.1 1 1 u * ωG.1 1 u 1) * 1 = (ωG.1 1 1 u * ωG.1 1 u 1) * ωG.1 1 u 1 := by
      rw [mul_one, ← h, mul_comm]
    exact (mul_left_cancel h').symm
  have h2 := hσ.2 1 1 u
  rw [mul_one, _root_.map_one, h1, inv_one, one_mul] at h2
  have h3 : σ 1 u * 1 = σ 1 u * (ωG.1 1 1 u * (σ 1 u * ωG.1 u 1 1)) := by
    rw [mul_one]
    nth_rewrite 1 [h2]
    ac_rfl
  have h4 := mul_left_cancel h3
  rw [eq_comm, ← mul_assoc, mul_comm (ωG.1 1 1 u), mul_assoc] at h4
  rw [← mul_inv, eq_inv_iff_mul_eq_one]
  exact h4

/-- For the trivial cocycle on the target, a function that is multiplicative in each variable
is a twisted pairing. -/
theorem isTwistedPairing_one {φ : CocycleHom ωH (1 : mulCocycles₃ G kˣ)} {σ : H → G → kˣ}
    (hl : ∀ (h h' : H) (u : G), σ (h * h') u = σ h u * σ h' u)
    (hr : ∀ (h : H) (u u' : G), σ h (u * u') = σ h u * σ h u') : IsTwistedPairing φ σ := by
  refine ⟨fun h u u' => ?_, fun h h' u => ?_⟩
  · rw [hr, one_cocycle_apply, one_cocycle_apply, one_cocycle_apply, inv_one, one_mul, one_mul,
      mul_one]
  · rw [hl, one_cocycle_apply, one_cocycle_apply, one_cocycle_apply, inv_one, one_mul, one_mul,
      mul_one, mul_comm]

variable (φ σ)

/-- The exchange of an object with relabelled degrees and an object of the target, multiplied
on the basis vector `(i, j)` by the scalar of the original degree of `i` and the degree of
`j`. -/
def twistedLiftBraidingIso (X : VecG k ωH) (U : VecG k ωG) :
    pushObj ωG φ.toMonoidHom X ⊗ U ≅ U ⊗ pushObj ωG φ.toMonoidHom X :=
  monoIso (Equiv.prodComm X.ι U.ι)
    (degPreserving_prodComm (pushObj ωG φ.toMonoidHom X) U)
    (fun p : X.ι × U.ι => σ (X.deg p.1) (U.deg p.2))

/-- The exchange with the scalars as a monomial morphism. -/
theorem twistedLiftBraidingIso_hom (X : VecG k ωH) (U : VecG k ωG) :
    (twistedLiftBraidingIso φ σ X U).hom = mono (Equiv.prodComm X.ι U.ι)
      (degPreserving_prodComm (pushObj ωG φ.toMonoidHom X) U)
      (fun p : X.ι × U.ι => (σ (X.deg p.1) (U.deg p.2) : k)) := rfl

/-- The exchange with the scalars is natural in the object of the target. -/
theorem twistedLiftBraidingIso_naturality (X : VecG k ωH) {U U' : VecG k ωG} (f : U ⟶ U') :
    pushObj ωG φ.toMonoidHom X ◁ f ≫ (twistedLiftBraidingIso φ σ X U').hom =
      (twistedLiftBraidingIso φ σ X U).hom ≫ f ▷ pushObj ωG φ.toMonoidHom X := by
  apply hom_ext
  rintro ⟨i, j⟩ ⟨j', i'⟩
  rw [twistedLiftBraidingIso_hom, twistedLiftBraidingIso_hom, mat_comp_mono, mat_mono_comp,
    mat_whiskerLeft, mat_whiskerRight]
  change (if i = i' then mat f j j' else 0) * (σ (X.deg i') (U'.deg j') : k) =
    (σ (X.deg i) (U.deg j) : k) * (if i = i' then mat f j j' else 0)
  by_cases h : i = i'
  · subst h
    by_cases hd : U.deg j = U'.deg j'
    · rw [hd, if_pos rfl]
      ring
    · simp [mat_eq_zero f hd]
  · simp [h]

variable {σ}

/-- The exchange with the scalars of a twisted pairing at a tensor product is the composite of
the exchanges at the two factors. -/
theorem twistedLiftBraidingIso_tensor (hσ : IsTwistedPairing φ σ) (X : VecG k ωH)
    (U U' : VecG k ωG) :
    (twistedLiftBraidingIso φ σ X (U ⊗ U')).hom =
      (α_ _ _ _).inv ≫ (twistedLiftBraidingIso φ σ X U).hom ▷ U' ≫ (α_ _ _ _).hom ≫
        U ◁ (twistedLiftBraidingIso φ σ X U').hom ≫ (α_ _ _ _).inv := by
  rw [twistedLiftBraidingIso_hom, twistedLiftBraidingIso_hom, twistedLiftBraidingIso_hom,
    associator_inv_eq, associator_inv_eq, associator_hom_eq, mono_whiskerRight,
    whiskerLeft_mono, mono_comp_mono, mono_comp_mono, mono_comp_mono, mono_comp_mono]
  refine mono_congr ?_ ?_
  · rintro ⟨x, u, u'⟩
    rfl
  · rintro ⟨x, u, u'⟩
    change (σ (X.deg x) (U.deg u * U'.deg u') : k) =
      (((ωG.1 (φ.toMonoidHom (X.deg x)) (U.deg u) (U'.deg u'))⁻¹ : kˣ) : k) *
        ((σ (X.deg x) (U.deg u) : k) *
          ((ωG.1 (U.deg u) (φ.toMonoidHom (X.deg x)) (U'.deg u') : k) *
            ((σ (X.deg x) (U'.deg u') : k) *
              (((ωG.1 (U.deg u) (U'.deg u') (φ.toMonoidHom (X.deg x)))⁻¹ : kˣ) : k))))
    rw [hσ.1]
    simp only [Units.val_mul]

/-- The half-braiding of an object with relabelled degrees given by a twisted pairing. -/
def twistedLiftHalfBraiding (hσ : IsTwistedPairing φ σ) (X : VecG k ωH) :
    HalfBraiding (pushObj ωG φ.toMonoidHom X) where
  β U := twistedLiftBraidingIso φ σ X U
  monoidal U U' := twistedLiftBraidingIso_tensor φ hσ X U U'
  naturality f := twistedLiftBraidingIso_naturality φ σ X f

/-- The object of the centre given by an object with relabelled degrees and the half-braiding
of a twisted pairing. -/
def twistedLiftObj (hσ : IsTwistedPairing φ σ) (X : VecG k ωH) :
    DrinfeldCenter (VecG k ωG) :=
  DrinfeldCenter.mk (pushObj ωG φ.toMonoidHom X) (twistedLiftHalfBraiding φ hσ X)

variable (σ)

/-- The exchange with the scalars is natural in the object of the source. -/
theorem twistedLiftBraidingIso_comm {X Y : VecG k ωH} (f : X ⟶ Y) (U : VecG k ωG) :
    pushMap ωG φ.toMonoidHom f ▷ U ≫ (twistedLiftBraidingIso φ σ Y U).hom =
      (twistedLiftBraidingIso φ σ X U).hom ≫ U ◁ pushMap ωG φ.toMonoidHom f := by
  apply hom_ext
  rintro ⟨i, j⟩ ⟨j', i'⟩
  rw [twistedLiftBraidingIso_hom, twistedLiftBraidingIso_hom, mat_comp_mono, mat_mono_comp,
    mat_whiskerLeft, mat_whiskerRight]
  change (if j = j' then mat f i i' else 0) * (σ (Y.deg i') (U.deg j') : k) =
    (σ (X.deg i) (U.deg j) : k) * (if j = j' then mat f i i' else 0)
  by_cases h : j = j'
  · subst h
    by_cases hd : X.deg i = Y.deg i'
    · rw [hd, if_pos rfl]
      ring
    · simp [mat_eq_zero f hd]
  · simp [h]

variable {σ}

/-- The morphism of the centre given by a morphism with relabelled degrees. -/
def twistedLiftMap (hσ : IsTwistedPairing φ σ) {X Y : VecG k ωH} (f : X ⟶ Y) :
    twistedLiftObj φ hσ X ⟶ twistedLiftObj φ hσ Y :=
  DrinfeldCenter.homMk (pushMap ωG φ.toMonoidHom f) (twistedLiftBraidingIso_comm φ σ f)

/-- The functor to the centre of the twisted graded vector spaces: degrees are relabelled and
the half-braiding is the exchange multiplied by the scalars of a twisted pairing. -/
def twistedCenterLift (hσ : IsTwistedPairing φ σ) :
    VecG k ωH ⥤ DrinfeldCenter (VecG k ωG) where
  obj X := twistedLiftObj φ hσ X
  map f := twistedLiftMap φ hσ f
  map_id _ := DrinfeldCenter.hom_ext rfl
  map_comp _ _ := DrinfeldCenter.hom_ext rfl

/-- The unit comparison of the relabelling of degrees commutes with the half-braidings. -/
theorem pushε_comm_twisted (hσ : IsTwistedPairing φ σ) (U : VecG k ωG) :
    (pushε φ).hom ▷ U ≫ (twistedLiftBraidingIso φ σ (𝟙_ (VecG k ωH)) U).hom =
      ((λ_ U).hom ≫ (ρ_ U).inv) ≫ U ◁ (pushε φ).hom := by
  rw [pushε_hom_eq, twistedLiftBraidingIso_hom, leftUnitor_hom_eq, rightUnitor_inv_eq,
    mono_whiskerRight, whiskerLeft_mono, mono_comp_mono, mono_comp_mono, mono_comp_mono]
  refine mono_congr ?_ ?_
  · rintro ⟨u, x⟩
    rfl
  · rintro ⟨u, x⟩
    change (1 : k) * (σ (1 : H) (U.deg x) : k) =
      (((ωG.1 1 1 (U.deg x))⁻¹ : kˣ) : k) * (((ωG.1 (U.deg x) 1 1)⁻¹ : kˣ) : k) * 1
    rw [hσ.map_one]
    simp only [Units.val_mul, one_mul, mul_one]

/-- The tensor comparison of the relabelling of degrees commutes with the half-braidings. -/
theorem pushμ_comm_twisted (hσ : IsTwistedPairing φ σ) (X Y : VecG k ωH) (U : VecG k ωG) :
    (pushμ φ X Y).hom ▷ U ≫ (twistedLiftBraidingIso φ σ (X ⊗ Y) U).hom =
      ((α_ _ _ _).hom ≫ pushObj ωG φ.toMonoidHom X ◁
          (twistedLiftBraidingIso φ σ Y U).hom ≫ (α_ _ _ _).inv ≫
        (twistedLiftBraidingIso φ σ X U).hom ▷ pushObj ωG φ.toMonoidHom Y ≫
          (α_ _ _ _).hom) ≫ U ◁ (pushμ φ X Y).hom := by
  rw [pushμ_hom_eq, twistedLiftBraidingIso_hom, twistedLiftBraidingIso_hom,
    twistedLiftBraidingIso_hom, associator_hom_eq, associator_hom_eq, associator_inv_eq,
    mono_whiskerRight, mono_whiskerRight, whiskerLeft_mono, whiskerLeft_mono, mono_comp_mono,
    mono_comp_mono, mono_comp_mono, mono_comp_mono, mono_comp_mono, mono_comp_mono]
  refine mono_congr ?_ ?_
  · rintro ⟨⟨x, y⟩, u⟩
    rfl
  · rintro ⟨⟨x, y⟩, u⟩
    change (1 : k) * (σ (X.deg x * Y.deg y) (U.deg u) : k) =
      (ωG.1 (φ.toMonoidHom (X.deg x)) (φ.toMonoidHom (Y.deg y)) (U.deg u) : k) *
        ((σ (Y.deg y) (U.deg u) : k) *
          ((((ωG.1 (φ.toMonoidHom (X.deg x)) (U.deg u) (φ.toMonoidHom (Y.deg y)))⁻¹ : kˣ) : k) *
            ((σ (X.deg x) (U.deg u) : k) *
              (ωG.1 (U.deg u) (φ.toMonoidHom (X.deg x)) (φ.toMonoidHom (Y.deg y)) : k)))) * 1
    rw [hσ.2]
    simp only [Units.val_mul, one_mul, mul_one]

/-- The monoidal structure of the functor to the centre: the comparison isomorphisms are
those of the relabelling of degrees. -/
noncomputable def twistedCenterLiftCoreMonoidal (hσ : IsTwistedPairing φ σ) :
    (twistedCenterLift φ hσ).CoreMonoidal where
  εIso := isoOfHalfBraidingComm (X := 𝟙_ _) (Y := twistedLiftObj φ hσ (𝟙_ (VecG k ωH)))
    (pushε φ) (pushε_comm_twisted φ hσ)
  μIso X Y := isoOfHalfBraidingComm (X := twistedLiftObj φ hσ X ⊗ twistedLiftObj φ hσ Y)
    (Y := twistedLiftObj φ hσ (X ⊗ Y)) (pushμ φ X Y) (pushμ_comm_twisted φ hσ X Y)
  μIso_hom_natural_left f X' := DrinfeldCenter.hom_ext (pushμ_natural_left φ f X')
  μIso_hom_natural_right X' f := DrinfeldCenter.hom_ext (pushμ_natural_right φ X' f)
  associativity X Y Z := DrinfeldCenter.hom_ext (push_associativity φ X Y Z)
  left_unitality X := DrinfeldCenter.hom_ext (push_left_unitality φ X)
  right_unitality X := DrinfeldCenter.hom_ext (push_right_unitality φ X)

/-- The functor to the centre is monoidal. -/
noncomputable instance twistedCenterLift_monoidal (hσ : IsTwistedPairing φ σ) :
    (twistedCenterLift φ hσ).Monoidal :=
  (twistedCenterLiftCoreMonoidal φ hσ).toMonoidal

/-- The functor to the centre is faithful. -/
instance twistedCenterLift_faithful (hσ : IsTwistedPairing φ σ) :
    (twistedCenterLift φ hσ).Faithful where
  map_injective h := pushMap_injective (congrArg (fun f => (forget _).map f) h)

/-- The functor to the centre is additive. -/
instance twistedCenterLift_additive (hσ : IsTwistedPairing φ σ) :
    (twistedCenterLift φ hσ).Additive where
  map_add {_ _ f g} := DrinfeldCenter.hom_ext <|
    Eq.trans (b := (forget _).map ((twistedCenterLift φ hσ).map f) +
      (forget _).map ((twistedCenterLift φ hσ).map g)) rfl
      (DrinfeldCenter.forget_map_add ((twistedCenterLift φ hσ).map f)
        ((twistedCenterLift φ hσ).map g)).symm

/-- The functor to the centre is linear. -/
instance twistedCenterLift_linear (hσ : IsTwistedPairing φ σ) :
    (twistedCenterLift φ hσ).Linear k where
  map_smul f r := DrinfeldCenter.hom_ext <|
    Eq.trans (b := r • (forget _).map ((twistedCenterLift φ hσ).map f)) rfl
      (DrinfeldCenter.forget_map_smul k r ((twistedCenterLift φ hσ).map f)).symm

variable (σ)

/-- A morphism between two objects with relabelled degrees that commutes with the exchanges
with a one-dimensional object intertwines the scalars. -/
theorem mat_mul_scalar_of_comm {X Y : VecG k ωH}
    (m : pushObj ωG φ.toMonoidHom X ⟶ pushObj ωG φ.toMonoidHom Y) (u : G)
    (hm : m ▷ single k ωG u ≫ (twistedLiftBraidingIso φ σ Y (single k ωG u)).hom =
      (twistedLiftBraidingIso φ σ X (single k ωG u)).hom ≫ single k ωG u ◁ m)
    (i : X.ι) (j : Y.ι) :
    mat m i j * (σ (Y.deg j) u : k) = (σ (X.deg i) u : k) * mat m i j := by
  have h := congrArg (fun f => mat f (i, PUnit.unit) (PUnit.unit, j)) hm
  simp only [twistedLiftBraidingIso_hom] at h
  rw [mat_comp_mono, mat_mono_comp, mat_whiskerLeft, mat_whiskerRight] at h
  change (if PUnit.unit = PUnit.unit then mat m i j else 0) * (σ (Y.deg j) u : k) =
    (σ (X.deg i) u : k) * (if PUnit.unit = PUnit.unit then mat m i j else 0) at h
  rwa [if_pos rfl] at h

variable {σ}

/-- The functor to the centre is full when the degree of a basis vector is determined by its
image under the homomorphism and its scalars. -/
theorem twistedCenterLift_full [NoZeroDivisors k] (hσ : IsTwistedPairing φ σ)
    (hsep : ∀ x y : H, φ.toMonoidHom x = φ.toMonoidHom y → (∀ u : G, σ x u = σ y u) →
      x = y) :
    (twistedCenterLift φ hσ).Full where
  map_surjective {X Y} g := by
    obtain ⟨m, hm⟩ : ∃ m : pushObj ωG φ.toMonoidHom X ⟶ pushObj ωG φ.toMonoidHom Y,
        m = (forget _).map g := ⟨_, rfl⟩
    have hcomm : ∀ u : G, m ▷ single k ωG u ≫
        (twistedLiftBraidingIso φ σ Y (single k ωG u)).hom =
      (twistedLiftBraidingIso φ σ X (single k ωG u)).hom ≫ single k ωG u ◁ m := by
      intro u
      subst hm
      exact halfBraiding_comm g (single k ωG u)
    refine ⟨ofMat (X := X) (Y := Y) (Matrix.of fun (i : X.ι) (j : Y.ι) => mat m i j)
      (fun i j h => ?_), DrinfeldCenter.hom_ext ?_⟩
    · by_contra hij
      refine h (hsep _ _ ?_ fun u => ?_)
      · by_contra hd
        exact hij (mat_eq_zero m hd)
      · have h1 := mat_mul_scalar_of_comm φ σ m u (hcomm u) i j
        have h2 : ((σ (Y.deg j) u : k) - (σ (X.deg i) u : k)) * mat m i j = 0 := by
          rw [sub_mul, ← h1, mul_comm, sub_self]
        rcases mul_eq_zero.1 h2 with h0 | h0
        · exact (Units.ext (sub_eq_zero.1 h0)).symm
        · exact absurd h0 hij
    · exact (show (forget _).map ((twistedCenterLift φ hσ).map
          (ofMat (X := X) (Y := Y) (Matrix.of fun (i : X.ι) (j : Y.ι) => mat m i j) _)) = m
        from rfl).trans hm

end Lift

section Braided

variable {H : Type v₁} [CommGroup H] {ωH : mulCocycles₃ H kˣ} (φ : CocycleHom ωH ωG)
  {σ : H → G → kˣ}

/-- The functor to the centre is braided for the braiding of the source given by the scalars
`c`, when `c x y` is the scalar of `x` at the image of `y`. -/
@[instance_reducible]
noncomputable def twistedCenterLiftBraided (hσ : IsTwistedPairing φ σ) (c : H → H → kˣ)
    (h : IsAbelianMulCocycle₃ ωH.1 c) (hc : ∀ x y, c x y = σ x (φ.toMonoidHom y)) :
    letI := braidedOfScalars c h
    (twistedCenterLift φ hσ).Braided :=
  letI := braidedOfScalars c h
  { twistedCenterLift_monoidal φ hσ with
    braided := fun X Y => DrinfeldCenter.hom_ext (by
      change (pushμ φ X Y).hom ≫ pushMap ωG φ.toMonoidHom (braidingIso c X Y).hom =
        (twistedLiftBraidingIso φ σ X (pushObj ωG φ.toMonoidHom Y)).hom ≫ (pushμ φ Y X).hom
      rw [pushμ_hom_eq, pushμ_hom_eq, braidingIso_hom, pushMap_mono,
        twistedLiftBraidingIso_hom, mono_comp_mono, mono_comp_mono]
      refine mono_congr ?_ ?_
      · rintro ⟨x, y⟩
        rfl
      · rintro ⟨x, y⟩
        change (1 : k) * (c (X.deg x) (Y.deg y) : k) =
          (σ (X.deg x) (φ.toMonoidHom (Y.deg y)) : k) * 1
        rw [hc]
        ring) }

/-- The cocycle of the source and the scalars `c x y = σ x (φ y)` of a twisted pairing form
an abelian 3-cocycle: the two hexagon equations are the two laws of the pairing at elements
in the image of the homomorphism. -/
theorem IsTwistedPairing.isAbelianMulCocycle₃ {φ : CocycleHom ωH ωG}
    (hσ : IsTwistedPairing φ σ) :
    IsAbelianMulCocycle₃ ωH.1 (fun x y => σ x (φ.toMonoidHom y)) := by
  refine ⟨mem_mulCocycles₃.1 ωH.2, fun g₁ g₂ g₃ => ?_, fun g₁ g₂ g₃ => ?_⟩
  · simp only [← φ.map_cocycle, map_mul]
    rw [hσ.1]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel
  · simp only [← φ.map_cocycle]
    rw [hσ.2]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel

/-- The abelian 3-cocycle of a twisted pairing: the cocycle of the source with the braiding
scalars `c x y = σ x (φ y)`. -/
def IsTwistedPairing.abelianCocycle {φ : CocycleHom ωH ωG} (hσ : IsTwistedPairing φ σ) :
    mulAbelianCocycles₃ H kˣ :=
  ⟨(ωH.1, fun x y => σ x (φ.toMonoidHom y)), hσ.isAbelianMulCocycle₃⟩

end Braided

end VecG

end TensorCat
