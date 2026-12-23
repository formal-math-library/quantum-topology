import Canon.TensorCat.GaussSum
import Canon.TensorCat.Unitary
import Canon.Lemmas.TensorCat.GaussSum
import Canon.Lemmas.TensorCat.DoubleDualLoop
import Canon.Lemmas.TensorCat.Unitary.Positive

/-!
# The reverse of a braided monoidal category

For a braided monoidal category `M`, the type synonym `TensorCat.RevBraided M` is `M` with the
same morphisms, the same linear structure, the same tensor product and the same duals, and
with the reverse braiding `c'_{X,Y} = (c_{Y,X})⁻¹` (Mathlib's `CategoryTheory.reverseBraiding`).
It is the category written `M^rev`, `M^op` or `\bar M` in the literature on modular
categories.

The inverse `θ⁻¹` of a ribbon structure `θ` of `M` is a ribbon structure of `RevBraided M`
(`RevBraided.twist θ`); the two ribbon categories have the same pivotal structure `u ∘ θ`, so
the same traces and dimensions, and inverse twists.

## Main definitions

* `TensorCat.RevBraided M`: the category `M` with the reverse braiding, with its instances
  (linear, monoidal, braided, right rigid, fusion, dagger, unitary braided fusion, unitary
  modular).
* `TensorCat.RevBraided.twist θ`: the inverse of `θ`, on `RevBraided M`.
* `TensorCat.RevBraided.map F`: a functor, between the reversed categories; it is braided when
  `F` is.

## Main results

* `TensorCat.RevBraided.centralize_iff`, `TensorCat.RevBraided.centralizer_eq`,
  `TensorCat.RevBraided.mugerCenter_eq`, `TensorCat.RevBraided.hasTrivialMugerCenter_iff`:
  centralizers and the Müger centre do not change.
* `TensorCat.RevBraided.isRibbon_twist_iff`, `TensorCat.RevBraided.isPremodular_twist_iff`,
  `TensorCat.RevBraided.isPositiveTwist_twist_iff`: ribbon, pre-modular and positive structures
  correspond.
* `TensorCat.RevBraided.ribbonTrace_twist`, `TensorCat.RevBraided.ribbonScalarDim_twist`,
  `TensorCat.RevBraided.twistScalar_twist`, `TensorCat.RevBraided.premodularDim_twist`:
  traces, dimensions and twists of the reverse.
* `TensorCat.RevBraided.gaussSum_twist`: `τ^ε(M^rev) = τ^{-ε}(M)`.
* `TensorCat.RevBraided.centralCharge_twist`: `ξ(M^rev) = ξ(M)⁻¹` for a modular category over
  `ℂ` with positive dimensions.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory

section EndScalar

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- The scalar of an endomorphism that is not a scalar multiple of the identity is `0`. -/
theorem endScalar_eq_zero_of_not_exists {X : C} {f : X ⟶ X} (h : ¬ ∃ a : k, a • 𝟙 X = f) :
    endScalar k f = 0 := by
  unfold endScalar
  rw [dif_neg fun h' => h h'.exists]

/-- The scalar of the inverse of an automorphism is the inverse of its scalar; both are `0`
when the automorphism is not a unique scalar multiple of the identity. -/
theorem endScalar_inv {X : C} (e : X ≅ X) : endScalar k e.inv = (endScalar k e.hom)⁻¹ := by
  have aux : ∀ e : X ≅ X, (∃ a : k, a • 𝟙 X = e.hom) →
      endScalar k e.inv = (endScalar k e.hom)⁻¹ := by
    rintro e ⟨a, ha⟩
    by_cases hX : 𝟙 X = 0
    · have h0 : ∀ f : X ⟶ X, endScalar k f = 0 := fun f => by
        have hf : f = 0 := by rw [← Category.id_comp f, hX, Limits.zero_comp]
        rw [hf, endScalar_zero]
      rw [h0, h0, inv_zero]
    · have ha0 : a ≠ 0 := by
        rintro rfl
        rw [zero_smul] at ha
        exact hX (by rw [← e.hom_inv_id, ← ha, Limits.zero_comp])
      have hinv : e.inv = a⁻¹ • 𝟙 X := by
        rw [← cancel_epi e.hom, e.hom_inv_id, ← ha, Linear.smul_comp, Linear.comp_smul,
          Category.id_comp, smul_smul, mul_inv_cancel₀ ha0, one_smul]
      rw [hinv, ← ha, endScalar_smul_id k hX, endScalar_smul_id k hX]
  by_cases h : ∃ a : k, a • 𝟙 X = e.hom
  · exact aux e h
  · by_cases h' : ∃ a : k, a • 𝟙 X = e.inv
    · have := aux e.symm h'
      rw [Iso.symm_inv, Iso.symm_hom] at this
      rw [this, inv_inv]
    · rw [endScalar_eq_zero_of_not_exists k h, endScalar_eq_zero_of_not_exists k h', inv_zero]

end EndScalar

/-- The braided monoidal category `M` with its braiding reversed: the same objects, morphisms
and tensor product as `M`, with the braiding `c'_{X,Y} = (c_{Y,X})⁻¹`. -/
def RevBraided (M : Type u) : Type u := M

namespace RevBraided

variable {M : Type u} [Category.{v} M]

instance : Category.{v} (RevBraided M) := inferInstanceAs (Category.{v} M)

instance [Preadditive M] : Preadditive (RevBraided M) := inferInstanceAs (Preadditive M)

instance {k : Type w} [Semiring k] [Preadditive M] [Linear k M] : Linear k (RevBraided M) :=
  inferInstanceAs (Linear k M)

instance [MonoidalCategory M] : MonoidalCategory (RevBraided M) :=
  inferInstanceAs (MonoidalCategory M)

instance [MonoidalCategory M] [BraidedCategory M] : BraidedCategory (RevBraided M) :=
  reverseBraiding M

instance [MonoidalCategory M] [RightRigidCategory M] : RightRigidCategory (RevBraided M) :=
  inferInstanceAs (RightRigidCategory M)

instance [Preadditive M] [MonoidalCategory M] [MonoidalPreadditive M] :
    MonoidalPreadditive (RevBraided M) :=
  inferInstanceAs (MonoidalPreadditive M)

instance {k : Type w} [Semiring k] [Preadditive M] [Linear k M] [MonoidalCategory M]
    [MonoidalPreadditive M] [MonoidalLinear k M] : MonoidalLinear k (RevBraided M) :=
  inferInstanceAs (MonoidalLinear k M)

instance {k : Type w} [Field k] [Preadditive M] [Linear k M] [MonoidalCategory M]
    [IsFusion k M] : IsFusion k (RevBraided M) :=
  inferInstanceAs (IsFusion k M)

instance [Preadditive M] [Linear ℂ M] [DaggerCategory M] : DaggerCategory (RevBraided M) :=
  inferInstanceAs (DaggerCategory M)

/-- The inverse of an automorphism of the identity functor of `M`, as an automorphism of the
identity functor of `RevBraided M`: the twist of the reverse of a ribbon category. -/
def twist (θ : 𝟭 M ≅ 𝟭 M) : 𝟭 (RevBraided M) ≅ 𝟭 (RevBraided M) :=
  θ.symm

/-- The component at `X` of the twist of the reverse is the component of the inverse of `θ`. -/
@[simp]
theorem twist_hom_app (θ : 𝟭 M ≅ 𝟭 M) (X : RevBraided M) :
    (twist θ).hom.app X = θ.inv.app X :=
  rfl

section Braided

variable [MonoidalCategory M] [BraidedCategory M]

/-- Two objects centralize each other for the reverse braiding if and only if they do for the
braiding. -/
theorem centralize_iff (X Y : RevBraided M) : Centralize X Y ↔ Centralize (C := M) X Y := by
  let b : ∀ A B : M, A ⊗ B ≅ B ⊗ A := fun A B => @BraidedCategory.braiding M _ _ _ A B
  change (b Y X).inv ≫ (b X Y).inv = 𝟙 _ ↔ (b X Y).hom ≫ (b Y X).hom = 𝟙 _
  constructor
  · intro h
    have := congrArg (fun f => (b X Y).hom ≫ (b Y X).hom ≫ f) h
    simpa using this.symm
  · intro h
    have := congrArg (fun f => f ≫ (b Y X).inv ≫ (b X Y).inv) h
    simpa using this.symm

/-- The centralizer of a class of objects for the reverse braiding is its centralizer for the
braiding. -/
theorem centralizer_eq (P : ObjectProperty M) :
    centralizer (C := RevBraided M) P = centralizer (C := M) P := by
  funext X
  exact propext (forall_congr' fun Y => imp_congr_right fun _ => centralize_iff X Y)

variable (M) in
/-- The Müger centre for the reverse braiding is the Müger centre. -/
theorem mugerCenter_eq : mugerCenter (RevBraided M) = mugerCenter M :=
  centralizer_eq (M := M) ⊤

/-- The Müger centre is trivial for the reverse braiding if and only if it is trivial for the
braiding. -/
theorem hasTrivialMugerCenter_iff [Preadditive M] :
    HasTrivialMugerCenter (RevBraided M) ↔ HasTrivialMugerCenter M := by
  unfold HasTrivialMugerCenter
  rw [mugerCenter_eq M]
  rfl

end Braided

section Ribbon

variable [MonoidalCategory M] [BraidedCategory M] [RightRigidCategory M] {θ : 𝟭 M ≅ 𝟭 M}

/-- The inverse of a ribbon structure is a ribbon structure for the reverse braiding, and
conversely. -/
theorem isRibbon_twist_iff : IsRibbon (twist θ) ↔ IsRibbon θ :=
  ⟨fun h => (IsRibbon.symm_reverseBraiding (C := RevBraided M) h :),
    fun h => h.symm_reverseBraiding⟩

/-- The traces of the reverse of a ribbon category are those of the category: the pivotal
structures `u ∘ θ` of the two are the same. -/
theorem ribbonTrace_twist (h : IsRibbon θ) {X : RevBraided M} (f : X ⟶ X) :
    ribbonTrace (twist θ) f = ribbonTrace (C := M) θ f :=
  congrArg (fun g => quantumTraceB (C := M) (f ≫ g)) (h.app_comp_rightDualLoop X).symm

/-- The dimensions of the reverse of a ribbon category are those of the category. -/
theorem ribbonDim_twist (h : IsRibbon θ) (X : RevBraided M) :
    ribbonDim (twist θ) X = ribbonDim (C := M) θ X :=
  ribbonTrace_twist h (𝟙 X)

end Ribbon

/-- The twist scalars of the reverse are the inverses of the twist scalars. -/
theorem twistScalar_twist (k : Type w) [Field k] [Preadditive M] [Linear k M] (θ : 𝟭 M ≅ 𝟭 M)
    (X : RevBraided M) : twistScalar k (twist θ) X = (twistScalar (C := M) k θ X)⁻¹ :=
  endScalar_inv (C := M) k (θ.app X)

section Scalar

variable (k : Type w) [Field k] [Preadditive M] [Linear k M] [MonoidalCategory M]
  [BraidedCategory M] [RightRigidCategory M] {θ : 𝟭 M ≅ 𝟭 M}

variable {k} in
/-- The scalar dimensions of the reverse of a ribbon category are those of the category. -/
theorem ribbonScalarDim_twist (h : IsRibbon θ) (X : RevBraided M) :
    ribbonScalarDim k (twist θ) X = ribbonScalarDim (C := M) k θ X :=
  congrArg (endScalar (C := M) k) (ribbonDim_twist h X)

variable {k} in
/-- The reverse of a pre-modular category, with the inverse twist, is pre-modular, and
conversely. -/
theorem isPremodular_twist_iff : IsPremodular k (twist θ) ↔ IsPremodular (C := M) k θ :=
  and_congr Iff.rfl isRibbon_twist_iff

/-- The reverse of a pre-modular category has the same dimension. -/
theorem premodularDim_twist (θ : 𝟭 M ≅ 𝟭 M) :
    premodularDim k (twist θ) = premodularDim (C := M) k θ := by
  by_cases h : IsPremodular (C := M) k θ
  · rw [(isPremodular_twist_iff.2 h).premodularDim_eq, h.premodularDim_eq]
    exact finsum_congr fun a => congrArg (· ^ 2) (ribbonScalarDim_twist h.2 _)
  · rw [premodularDim_of_not_isPremodular k h,
      premodularDim_of_not_isPremodular k (mt isPremodular_twist_iff.1 h)]

/-- The Gauss sums of the reverse are the Gauss sums of the opposite sign:
`τ^ε(M^rev) = τ^{-ε}(M)`. -/
theorem gaussSum_twist (θ : 𝟭 M ≅ 𝟭 M) (ε : ℤˣ) :
    gaussSum k (twist θ) ε = gaussSum (C := M) k θ (-ε) := by
  by_cases h : IsPremodular (C := M) k θ
  · rw [(isPremodular_twist_iff.2 h).gaussSum_eq, h.gaussSum_eq]
    exact finsum_congr fun a => by
      rw [twistScalar_twist, ribbonScalarDim_twist h.2, Units.val_neg, zpow_neg, inv_zpow]
      rfl
  · rw [gaussSum_of_not_isPremodular h,
      gaussSum_of_not_isPremodular (mt isPremodular_twist_iff.1 h)]

variable {k} in
/-- The inverse of a positive twist is a positive twist of the reverse, and conversely. -/
theorem isPositiveTwist_twist_iff (φ : k →+* ℂ) :
    IsPositiveTwist φ (twist θ) ↔ IsPositiveTwist (C := M) φ θ := by
  constructor
  · rintro ⟨h1, h2⟩
    have h := isPremodular_twist_iff.1 h1
    refine ⟨h, fun a => ?_⟩
    obtain ⟨r, hr, e⟩ := h2 a
    exact ⟨r, hr, (congrArg φ (ribbonScalarDim_twist h.2 _)).symm.trans e⟩
  · rintro ⟨h, h2⟩
    refine ⟨isPremodular_twist_iff.2 h, fun a => ?_⟩
    obtain ⟨r, hr, e⟩ := h2 a
    exact ⟨r, hr, (congrArg φ (ribbonScalarDim_twist h.2 _)).trans e⟩

end Scalar

section Complex

variable [Preadditive M] [Linear ℂ M] [MonoidalCategory M] [BraidedCategory M]
  [RightRigidCategory M] {θ : 𝟭 M ≅ 𝟭 M}

/-- The multiplicative central charge of the reverse of a modular category over `ℂ` whose
simple objects have positive dimensions is the inverse of its multiplicative central charge:
`ξ(M^rev) = τ⁻(M) / √(dim M)` and `τ⁺ τ⁻ = dim M`. -/
theorem centralCharge_twist (h : IsModular (C := M) ℂ θ)
    (hpos : IsPositiveTwist (C := M) (RingHom.id ℂ) θ) :
    centralCharge (RingHom.id ℂ) (twist θ) = (centralCharge (C := M) (RingHom.id ℂ) θ)⁻¹ := by
  have := h.1.1
  obtain ⟨hfin, -⟩ := h.2
  have : Nonempty (SimpleClass M) := ⟨SimpleClass.unit ℂ M⟩
  obtain ⟨r, hr, hD⟩ := hpos.exists_premodularDim_eq
  have hs : ((Real.sqrt r : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]; exact (Real.sqrt_pos.2 hr).ne'
  have hs2 : ((Real.sqrt r : ℝ) : ℂ) ^ 2 = premodularDim (C := M) ℂ θ := by
    rw [hD, ← Complex.ofReal_pow, Real.sq_sqrt hr.le]
  refine eq_inv_of_mul_eq_one_right ?_
  rw [centralCharge_id, centralCharge_id, gaussSum_twist, premodularDim_twist, hD,
    Complex.ofReal_re, div_mul_div_comm, h.gaussSum_mul_gaussSum ℂ, ← hs2, sq,
    div_self (mul_ne_zero hs hs)]

end Complex

section Unitary

open DaggerCategory

variable [Preadditive M] [Linear ℂ M] [MonoidalCategory M] [IsFusion ℂ M] [DaggerCategory M]

instance [IsUnitaryFusion M] : IsUnitaryFusion (RevBraided M) :=
  inferInstanceAs (IsUnitaryFusion M)

variable [BraidedCategory M]

/-- The reverse of a unitary braided fusion category is a unitary braided fusion category: the
inverse of a unitary braiding is unitary. -/
instance [IsUnitaryBraidedFusion M] : IsUnitaryBraidedFusion (RevBraided M) where
  dagger_braiding X Y := by
    have h := congrArg (dagger (C := M))
      (IsUnitaryBraidedFusion.dagger_braiding (C := M) Y X)
    rw [dagger_dagger] at h
    exact h.symm

/-- The reverse of a unitary modular category is a unitary modular category. -/
instance [IsUnitaryModular M] : IsUnitaryModular (RevBraided M) where
  hasTrivialMugerCenter :=
    hasTrivialMugerCenter_iff.2 (IsUnitaryModular.hasTrivialMugerCenter (C := M))

end Unitary

section Functor

universe v' u'

variable {N : Type u'} [Category.{v'} N] (F : M ⥤ N)

/-- A functor `F : M ⥤ N`, as a functor between the categories with the reverse braidings. -/
def map : RevBraided M ⥤ RevBraided N :=
  F

instance [F.IsEquivalence] : (map F).IsEquivalence :=
  inferInstanceAs F.IsEquivalence

instance [Preadditive M] [Preadditive N] [F.Additive] : (map F).Additive :=
  inferInstanceAs F.Additive

instance {k : Type w} [Semiring k] [Preadditive M] [Preadditive N] [Linear k M] [Linear k N]
    [F.Additive] [F.Linear k] : (map F).Linear k :=
  inferInstanceAs (F.Linear k)

variable [MonoidalCategory M] [MonoidalCategory N]

instance [F.Monoidal] : (map F).Monoidal :=
  inferInstanceAs F.Monoidal

/-- A braided functor is braided for the reverse braidings. -/
instance [BraidedCategory M] [BraidedCategory N] [F.Braided] : (map F).Braided where
  braided X Y := by
    have h := Functor.LaxBraided.braided (F := F) Y X
    change Functor.LaxMonoidal.μ F X Y ≫ F.map (@BraidedCategory.braiding M _ _ _ Y X).inv =
      (@BraidedCategory.braiding N _ _ _ (F.obj Y) (F.obj X)).inv ≫ Functor.LaxMonoidal.μ F Y X
    rw [Iso.eq_inv_comp, ← reassoc_of% h, ← F.map_comp, Iso.hom_inv_id, F.map_id,
      Category.comp_id]

end Functor

end RevBraided

end TensorCat
