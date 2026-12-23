import Canon.Lemmas.DeligneProduct.Centralizer
import Canon.Lemmas.DeligneProduct.ProductFunctor
import Canon.Lemmas.DrinfeldCenter.Factorization
import Canon.Lemmas.DrinfeldCenter.FusionPivotal
import Canon.Lemmas.StringNet.Fusion
import Canon.Lemmas.TensorCat.CentralizerModular
import Canon.Lemmas.TensorCat.Equivalence.Modular
import Canon.Lemmas.TensorCat.GaussSumPositive
import Canon.Lemmas.TensorCat.ModularityCriterion
import Canon.Lemmas.TensorCat.PositiveSpherical
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Canon.Lemmas.TensorCat.TwistCentralize

/-!
# The central charge of the centralizer of a modular subcategory of a Drinfeld centre

Let `F` be a fusion category over `ℂ` with a spherical structure that is positive for the
inclusion `maxCyclotomicReal.toReal` of the real cyclotomic numbers into `ℝ`, `Z` its Drinfeld
centre with the twist `θZ` of the inherited spherical structure, and let `α : A ⥤ Z` be a
braided full embedding of a modular category `A` with a positive twist `θ'`.  Then the
centralizer `K'` of the image of `α` is a modular subcategory of `Z` with a positive twist, and
the multiplicative central charges satisfy `ξ(A) ξ(K') = 1`.

The proof assembles facts of the library.

* Müger's factorization: a modular category is the Deligne product of a modular subcategory and
  its centralizer, compatibly with the twists, and central charges are multiplicative in
  Deligne products (`TensorCat.centralCharge_eq_mul_of_isModularSubcategory`).
* The essential image of a braided full embedding that preserves the twists is a copy of its
  source: it is a modular subcategory when the source is modular, with the same central charge
  (`TensorCat.isModularSubcategory_essImage`, `TensorCat.centralCharge_restrictTwist_essImage`).
* Over `ℂ` a braided full embedding between categories with positive twists preserves the
  twists, because a positive twist is unique (`TensorCat.preservesTwist_of_isPositiveTwist`).
* The Drinfeld centre of a fusion category with a positive spherical structure has a positive
  spherical structure, and central charge `1`: its Gauss sum is the dimension of `F`, a positive
  number, and its dimension is the square of it
  (`TensorCat.DrinfeldCenter.isPositiveSpherical`,
  `TensorCat.DrinfeldCenter.centralCharge_pivotalTwist`).

## Main results

* `TensorCat.DrinfeldCenter.isModularSubcategory_centralizer_essImage`: `K'` is a modular
  subcategory of `Z`.
* `TensorCat.DrinfeldCenter.isFusion_centralizer_essImage`: `K'` is a fusion category with
  trivial Müger centre.
* `TensorCat.DrinfeldCenter.isPositiveTwist_restrictTwist_centralizer`: the twist of `Z`
  restricts to a positive twist on every centralizer.
* `TensorCat.DrinfeldCenter.centralCharge_mul_centralCharge_centralizer_essImage`:
  `ξ(A) ξ(K') = 1`.
* `TensorCat.DrinfeldCenter.centralizer_essImage_iff`: an object `Y` of `Z` lies in `K'` if and
  only if its half-braiding at the underlying object of every `α X` is the inverse of the
  half-braiding of `α X` at the underlying object of `Y`.
-/

open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe w v v₁ u u₁

namespace TensorCat

open CategoryTheory MonoidalCategory CategoryTheory.Limits

/-! ### Modular subcategories: fusion, Müger centre, positivity, central charge -/

section Subcategory

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- The restriction of a positive twist to a fusion subcategory that contains the duals of its
objects is a positive twist: the simple objects of the subcategory are simple objects of the
category, with the same dimensions. -/
theorem IsPositiveTwist.restrictTwist {φ : k →+* ℂ} {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsPositiveTwist φ θ)
    (P : ObjectProperty C) [IsThickMonoidal P] (h : ∀ X : C, P X → P Xᘁ) :
    letI := P.rightRigidFullSubcategory h
    IsPositiveTwist φ (TensorCat.restrictTwist P θ) := by
  let _ := P.rightRigidFullSubcategory h
  have hF := hθ.1.1
  refine ⟨isPremodular_restrictTwist k θ P h hθ.1, fun a => ?_⟩
  have hs : Simple a.out.obj :=
    (SemisimpleAbelian.simple_fullSubcategory_iff k P a.out).1 inferInstance
  have hd : ribbonScalarDim k (TensorCat.restrictTwist P θ) a.out =
      ribbonScalarDim k θ a.out.obj := by
    unfold ribbonScalarDim
    rw [endScalar_fullSubcategory, ribbonDim_restrictTwist_hom]
  rw [hd]
  exact ((isPositiveTwist_iff_forall_simple φ θ).1 hθ).2 a.out.obj hs

variable [IsAlgClosed k]

/-- A modular subcategory of a braided category over an algebraically closed field is, as a
category of its own, a fusion category with trivial Müger centre. -/
theorem IsModularSubcategory.isFusion_and_hasTrivialMugerCenter {θ : 𝟭 C ≅ 𝟭 C}
    {D : ObjectProperty C} [D.IsMonoidal] (hD : IsModularSubcategory k θ D) :
    IsFusion k D.FullSubcategory ∧ HasTrivialMugerCenter D.FullSubcategory := by
  obtain ⟨hmon, hret, hsum, hdual, hm⟩ := hD
  let _ := D.rightRigidFullSubcategory hdual
  have hF : IsFusion k D.FullSubcategory := hm.1.1
  exact ⟨hF, ((isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter k
    (TensorCat.restrictTwist D θ) hm.1 fun X _ =>
      IsLocallyFinite.bijective_algebraMap_end k X).1 hm).2⟩

/-- **The central charge of a modular category is the product of those of a modular subcategory
and of its centralizer**, over an algebraically closed field and for every homomorphism from
the field to `ℂ`: by Müger's factorization the category is the Deligne product of the
subcategory and its centralizer, compatibly with the braidings and the twists. -/
theorem centralCharge_eq_mul_of_isModularSubcategory (θ : 𝟭 C ≅ 𝟭 C) (hC : IsModular k θ)
    (D : ObjectProperty C) [D.IsMonoidal] (hD : IsModularSubcategory k θ D)
    (hdual : ∀ X : C, D X → D Xᘁ) (φ : k →+* ℂ) :
    letI := D.rightRigidFullSubcategory hdual
    letI := (centralizer D).rightRigidFullSubcategory fun _ hX => centralizer_of_exactPairing hX
    centralCharge φ θ = centralCharge φ (TensorCat.restrictTwist D θ) *
      centralCharge φ (TensorCat.restrictTwist (centralizer D) θ) := by
  classical
  let _ := D.rightRigidFullSubcategory hdual
  let _ := (centralizer D).rightRigidFullSubcategory fun _ hX => centralizer_of_exactPairing hX
  have hF : IsFusion k C := hC.1.1
  have hsplit : ∀ X : C, Simple X → Function.Bijective (algebraMap k (End X)) := fun X _ =>
    IsLocallyFinite.bijective_algebraMap_end k X
  obtain ⟨hfus, -, -⟩ := (isModularSubcategory_iff_isThickMonoidal k θ D).1 hD
  obtain ⟨hfin, -⟩ := hC.2
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hD' := IsModularSubcategory.centralizer k θ hC hsplit D hD
  obtain ⟨hfus', -, -⟩ := (isModularSubcategory_iff_isThickMonoidal k θ (centralizer D)).1 hD'
  have hT : IsDeligneProduct k ((D.ι.prod (centralizer D).ι) ⋙ tensor C) :=
    isDeligneProduct_tensor_centralizer k θ hC.1 hsplit D
      (Finset.univ.filter fun a => D a.out) (fun a => by simp)
      ((isModularSubcategory_iff_isUnit_det k θ D hdual hC.1 _ (fun a => by simp)).mp hD)
  have hpD : IsPremodular k (TensorCat.restrictTwist D θ) :=
    isPremodular_restrictTwist k θ D hdual hC.1
  have hpD' : IsPremodular k (TensorCat.restrictTwist (centralizer D) θ) :=
    isPremodular_restrictTwist k θ (centralizer D)
      (fun _ hX => centralizer_of_exactPairing hX) hC.1
  exact centralCharge_eq_mul_of_isDeligneProduct hpD hpD' hC.1 hT
    (isProdBraided_tensor_centralizer D)
    (fun Y X => hC.1.2.1.app_tensor_of_centralize (X.property Y.obj Y.property).symm) φ

end Subcategory

/-! ### The essential image of a braided full embedding -/

section EssImage

variable {k : Type w} [Field k]
  {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
  [BraidedCategory A] [RightRigidCategory A]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C]
  (α : A ⥤ C) [α.Braided] [α.Additive] [α.Linear k] [α.Full] [α.Faithful]
  {θ' : 𝟭 A ≅ 𝟭 A} {θ : 𝟭 C ≅ 𝟭 C}

/-- A braided full embedding `α` of a fusion category that carries a twist `θ'` to a twist `θ`
factors through a linear braided equivalence onto the full subcategory of its essential image,
a fusion subcategory, and the equivalence carries `θ'` to the restriction of `θ`. -/
theorem exists_equivalence_essImage (hA : IsFusion k A) (hθ : PreservesTwist α θ' θ) :
    ∃ (_ : IsThickMonoidal α.essImage),
      letI := α.essImage.rightRigidFullSubcategory fun _ hW => essImage_rightDual α hW
      ∃ (I : A ⥤ α.essImage.FullSubcategory) (_ : I.Braided) (_ : I.Additive)
        (_ : I.Linear k) (_ : I.IsEquivalence),
        PreservesTwist I θ' (restrictTwist α.essImage θ) := by
  have hbi : HasBinaryBiproducts A := by
    have := IsLocallyFinite.hasFiniteBiproducts k A
    exact hasBinaryBiproducts_of_finite_biproducts A
  have hic : IsIdempotentComplete A := by
    obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := A)
    exact Idempotents.isIdempotentComplete_of_abelian A
  have hK : IsThickMonoidal α.essImage := isThickMonoidal_essImage α
  refine ⟨hK, ?_⟩
  let _ := α.essImage.rightRigidFullSubcategory fun _ hW => essImage_rightDual α hW
  let I₀ : A ⥤ α.essImage.FullSubcategory := α.essImage.lift α α.obj_mem_essImage
  let hI₀m : I₀.Monoidal := SubcategoryLift.monoidal α.essImage α _
  let hI₀b : I₀.Braided :=
    { hI₀m with
      braided := fun X Y => by
        ext
        exact Functor.Braided.braided (F := α) X Y }
  have hI₀a : I₀.Additive := SubcategoryLift.additive α.essImage α _
  have hI₀l : I₀.Linear k := SubcategoryLift.linear α.essImage α _
  have hI₀f : I₀.Faithful := inferInstance
  have hI₀u : I₀.Full := inferInstance
  have hI₀e : I₀.EssSurj :=
    ⟨fun W => ⟨W.property.witness, ⟨α.essImage.isoMk W.property.getIso⟩⟩⟩
  have hI₀eq : I₀.IsEquivalence := { }
  exact ⟨I₀, hI₀b, hI₀a, hI₀l, hI₀eq, fun X => by
    ext
    exact hθ X⟩

/-- The essential image of a braided full embedding of a modular category that preserves the
twists is a modular subcategory. -/
theorem isModularSubcategory_essImage (hA : IsModular k θ') (hθ : PreservesTwist α θ' θ) :
    IsModularSubcategory k θ α.essImage := by
  obtain ⟨hK, I, hIb, hIa, hIl, hIe, hI⟩ := exists_equivalence_essImage α hA.1.1 hθ
  let _ := α.essImage.rightRigidFullSubcategory fun _ hW => essImage_rightDual α hW
  exact (isModularSubcategory_iff_isThickMonoidal k θ α.essImage).2
    ⟨hK, fun _ hW => essImage_rightDual α hW, (isModular_iff_of_preservesTwist k I hI).mp hA⟩

/-- The essential image of a braided full embedding of a fusion category that preserves the
twists has the central charge of the source, for the restriction of the twist. -/
theorem centralCharge_restrictTwist_essImage (hA : IsFusion k A) (hθ : PreservesTwist α θ' θ)
    (φ : k →+* ℂ) :
    haveI := isMonoidal_essImage α
    letI := α.essImage.rightRigidFullSubcategory fun _ hW => essImage_rightDual α hW
    centralCharge φ (restrictTwist α.essImage θ) = centralCharge φ θ' := by
  obtain ⟨hK, I, hIb, hIa, hIl, hIe, hI⟩ := exists_equivalence_essImage α hA hθ
  let _ := α.essImage.rightRigidFullSubcategory fun _ hW => essImage_rightDual α hW
  rw [centralCharge_eq, centralCharge_eq, gaussSum_map k I hI, premodularDim_map k I hI]

/-- Let `α` be a braided full embedding of a modular category `A` in a modular category `C`
over an algebraically closed field that preserves the twists.  Then the central charge of `C`
is the product of the central charge of `A` and of that of the centralizer of the image of
`α`. -/
theorem centralCharge_eq_mul_centralizer_essImage [IsAlgClosed k] {A : Type u₁}
    [Category.{v₁} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
    [BraidedCategory A] [RightRigidCategory A]
    (α : A ⥤ C) [α.Braided] [α.Additive] [α.Linear k] [α.Full] [α.Faithful]
    {θ' : 𝟭 A ≅ 𝟭 A}
    (hA : IsModular k θ') (hC : IsModular k θ)
    (hθ : PreservesTwist α θ' θ) (φ : k →+* ℂ) :
    letI := (centralizer α.essImage).rightRigidFullSubcategory
      fun _ hX => centralizer_of_exactPairing hX
    centralCharge φ θ = centralCharge φ θ' *
      centralCharge φ (restrictTwist (centralizer α.essImage) θ) := by
  have := isMonoidal_essImage α
  rw [centralCharge_eq_mul_of_isModularSubcategory θ hC α.essImage
    (isModularSubcategory_essImage α hA hθ) (fun _ hW => essImage_rightDual α hW) φ,
    centralCharge_restrictTwist_essImage α hA.1.1 hθ φ]

end EssImage

/-! ### Positive twists and braided full embeddings -/

section Positive

variable {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear ℂ A] [MonoidalCategory A]
  [BraidedCategory A] [RightRigidCategory A]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C]
  (α : A ⥤ C) [α.Braided] [α.Additive] [α.Linear ℂ] [α.Full] [α.Faithful]
  {θ' : 𝟭 A ≅ 𝟭 A} {θ : 𝟭 C ≅ 𝟭 C}

/-- **A braided full embedding preserves positive twists.**  Over `ℂ`, a linear braided full
embedding between braided categories with positive twists carries the twist of its source to
the twist of its target: the twist of the target restricts to a positive twist on the image,
and a positive twist is unique. -/
theorem preservesTwist_of_isPositiveTwist (hθ' : IsPositiveTwist (RingHom.id ℂ) θ')
    (hθ : IsPositiveTwist (RingHom.id ℂ) θ) : PreservesTwist α θ' θ := by
  let θ'' : 𝟭 A ≅ 𝟭 A := NatIso.ofComponents (fun X => α.preimageIso (θ.app (α.obj X)))
    (fun {X Y} f => by
      apply α.map_injective
      simp only [Functor.id_obj, Functor.id_map, Functor.map_comp, Functor.preimageIso_hom,
        Functor.map_preimage]
      exact θ.hom.naturality (α.map f))
  have h'' : PreservesTwist α θ'' θ := fun X => by
    simp [θ'']
  have hA : IsFusion ℂ A := hθ'.1.1
  obtain ⟨hK, I, hIb, hIa, hIl, hIe, hI⟩ := exists_equivalence_essImage α hA h''
  let _ := α.essImage.rightRigidFullSubcategory fun _ hW => essImage_rightDual α hW
  have hpos : IsPositiveTwist (RingHom.id ℂ) (restrictTwist α.essImage θ) :=
    hθ.restrictTwist α.essImage _
  have hpos'' : IsPositiveTwist (RingHom.id ℂ) θ'' := (isPositiveTwist_map_iff I hI).2 hpos
  have e : θ' = θ'' := IsPositiveTwist.eq_of_isPremodular hθ'.1 hpos''.1 hθ' hpos''
  rw [e]
  exact h''

end Positive

/-! ### The Drinfeld centre of a positive spherical fusion category -/

section Center

variable {k : Type w} [Field k] [IsAlgClosed k] {F : Type u} [Category.{v} F] [Preadditive F]
  [Linear k F] [MonoidalCategory F] [MonoidalPreadditive F] [MonoidalLinear k F]
  [RigidCategory F] [PivotalCategoryB F]

/-- For a positive spherical structure on a fusion category over an algebraically closed field,
every non-zero object has a positive dimension: the dimension is the sum of the dimensions of
the simple objects with their multiplicities, a real cyclotomic number with positive image. -/
theorem IsPositiveSpherical.exists_pos_scalarDim {ϕ : maxCyclotomicReal k →+* ℝ}
    (h : IsPositiveSpherical ϕ F) {X : F} (hX : 𝟙 X ≠ 0) :
    ∃ z : maxCyclotomicReal k, (z : k) = PivotalCategoryB.scalarDim k X ∧ 0 < ϕ z := by
  classical
  have hF := h.1
  have : Finite (SimpleClass F) := SimpleClass.finite_of_isFiniteAbelian k F
  let _ := Fintype.ofFinite (SimpleClass F)
  choose z hz hpos using h.2.2
  refine ⟨∑ a : SimpleClass F, (Module.finrank k (a.out ⟶ X) : maxCyclotomicReal k) * z a,
    ?_, ?_⟩
  · rw [StringNet.scalarDim_eq_sum_finrank_mul k X]
    change (maxCyclotomicReal k).subtype _ = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun a _ => by
      rw [map_mul, map_natCast, Subfield.subtype_apply, hz]
  · rw [map_sum]
    obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := exists_bicone_simple k X
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exfalso
        apply hX
        have h0 : 𝟙 b.pt = 0 := by
          rw [← IsBilimit.total hb]
          exact Finset.sum_of_isEmpty _
        rw [← cancel_mono e.hom, Category.id_comp, zero_comp, ← Category.comp_id e.hom, h0,
          comp_zero]
      · exact hn
    have hSj := hS ⟨0, hn⟩
    obtain ⟨ea⟩ := SimpleClass.nonempty_out_mk_iso (S ⟨0, hn⟩)
    have hne : ea.hom ≫ b.ι ⟨0, hn⟩ ≫ e.inv ≠ 0 := by
      intro h0
      have h1 : (ea.hom ≫ b.ι ⟨0, hn⟩ ≫ e.inv) ≫ e.hom ≫ b.π ⟨0, hn⟩ ≫ ea.inv = 0 := by
        rw [h0, zero_comp]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, bicone_ι_π_self_assoc,
        Iso.hom_inv_id] at h1
      exact id_nonzero _ h1
    have hfin : Module.Finite k ((SimpleClass.mk (S ⟨0, hn⟩)).out ⟶ X) :=
      IsLocallyFinite.finite_hom _ _
    have hfr : 0 < Module.finrank k ((SimpleClass.mk (S ⟨0, hn⟩)).out ⟶ X) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr ⟨_, hne⟩
    have hterm : ∀ a : SimpleClass F,
        ϕ ((Module.finrank k (a.out ⟶ X) : maxCyclotomicReal k) * z a) =
          (Module.finrank k (a.out ⟶ X) : ℝ) * ϕ (z a) := fun a => by
      rw [map_mul, map_natCast]
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun a : SimpleClass F =>
      ϕ ((Module.finrank k (a.out ⟶ X) : maxCyclotomicReal k) * z a))
      (fun a _ => by
        rw [hterm]
        exact mul_nonneg (Nat.cast_nonneg _) (hpos a).le)
      (Finset.mem_univ (SimpleClass.mk (S ⟨0, hn⟩))))
    rw [hterm]
    exact mul_pos (Nat.cast_pos.mpr hfr) (hpos _)

omit [IsAlgClosed k] [MonoidalPreadditive F] [MonoidalLinear k F] in
/-- The dimension of a fusion category with a positive spherical structure, the sum of the
squares of the dimensions of its simple objects, is a real cyclotomic number with positive
image. -/
theorem IsPositiveSpherical.exists_pos_categoryDim {ϕ : maxCyclotomicReal k →+* ℝ}
    (h : IsPositiveSpherical ϕ F) :
    ∃ z : maxCyclotomicReal k,
      (z : k) = PivotalCategoryB.categoryDim k (fun a : SimpleClass F => a.out) ∧ 0 < ϕ z := by
  classical
  have hF := h.1
  have : Finite (SimpleClass F) := SimpleClass.finite_of_isFiniteAbelian k F
  let _ := Fintype.ofFinite (SimpleClass F)
  choose z hz hpos using h.2.2
  refine ⟨∑ a : SimpleClass F, z a ^ 2, ?_, ?_⟩
  · unfold PivotalCategoryB.categoryDim
    rw [finsum_eq_sum_of_fintype]
    change (maxCyclotomicReal k).subtype _ = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [map_pow, Subfield.subtype_apply, hz]
  · rw [map_sum]
    exact Finset.sum_pos (fun a _ => by
      rw [map_pow]
      exact pow_pos (hpos a) 2) ⟨SimpleClass.unit k F, Finset.mem_univ _⟩

omit [IsAlgClosed k] [MonoidalPreadditive F] [MonoidalLinear k F] in
/-- The dimension of a fusion category with a positive spherical structure is not zero. -/
theorem IsPositiveSpherical.categoryDim_ne_zero {ϕ : maxCyclotomicReal k →+* ℝ}
    (h : IsPositiveSpherical ϕ F) :
    PivotalCategoryB.categoryDim k (fun a : SimpleClass F => a.out) ≠ 0 := by
  obtain ⟨z, hz, hpos⟩ := h.exists_pos_categoryDim
  intro h0
  rw [h0] at hz
  have hz0 : z = 0 := Subtype.ext hz
  rw [hz0, map_zero] at hpos
  exact lt_irrefl _ hpos

namespace DrinfeldCenter

/-- **The Drinfeld centre of a positive spherical fusion category is positive.**  Over an
algebraically closed field, the spherical structure that the Drinfeld centre inherits from a
positive spherical structure of a fusion category is positive for the same embedding: the
dimension of an object of the centre is the dimension of its underlying object. -/
theorem isPositiveSpherical {ϕ : maxCyclotomicReal k →+* ℝ} (h : IsPositiveSpherical ϕ F) :
    IsPositiveSpherical ϕ (DrinfeldCenter F) := by
  have hF := h.1
  have := h.2.1
  refine ⟨isFusion_of_isFusion k hF h.categoryDim_ne_zero, inferInstance, fun a => ?_⟩
  rw [scalarDim_eq_forget]
  refine h.exists_pos_scalarDim fun h0 => ?_
  have h1 : 𝟙 a.out = 0 := (forget F).map_injective (by
    rw [CategoryTheory.Functor.map_id, forget_map_zero]
    exact h0)
  exact id_nonzero _ h1

/-- The twist of the spherical structure of the Drinfeld centre of a positive spherical fusion
category is a positive twist, for every homomorphism `φ` from the field to `ℂ` whose restriction
to the real cyclotomic numbers is the embedding of the structure. -/
theorem isPositiveTwist_pivotalTwist {ϕ : maxCyclotomicReal k →+* ℝ} {φ : k →+* ℂ}
    (hφ : ∀ z : maxCyclotomicReal k, φ z = (ϕ z : ℂ)) (h : IsPositiveSpherical ϕ F) :
    IsPositiveTwist φ (pivotalTwist (DrinfeldCenter F) pivotalIso pivotalIso_naturality) :=
  (isPositiveSpherical h).isPositiveTwist_pivotalTwist_of_map_eq hφ

/-- **The central charge of a Drinfeld centre is one**: for a fusion category with a positive
spherical structure over an algebraically closed field, the Gauss sum of the centre is the
dimension of the category, a positive number, and the dimension of the centre is its square.
The homomorphism `φ` to `ℂ` restricts to the embedding of the structure on the real cyclotomic
numbers. -/
theorem centralCharge_pivotalTwist {ϕ : maxCyclotomicReal k →+* ℝ} {φ : k →+* ℂ}
    (hφ : ∀ z : maxCyclotomicReal k, φ z = (ϕ z : ℂ)) (h : IsPositiveSpherical ϕ F) :
    centralCharge φ (pivotalTwist (DrinfeldCenter F) pivotalIso pivotalIso_naturality) = 1 := by
  have hF := h.1
  have := h.2.1
  obtain ⟨z, hz, hpos⟩ := h.exists_pos_categoryDim
  have hd : φ (PivotalCategoryB.categoryDim k (fun a : SimpleClass F => a.out)) =
      ((ϕ z : ℝ) : ℂ) := by rw [← hz, hφ]
  have hdim := h.categoryDim_ne_zero
  have hmod := isModular_pivotalTwist k hF hdim
  have hr0 : ((ϕ z : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  rw [centralCharge_eq, gaussSum_pivotalTwist_one k hF hdim, premodularDim, if_pos hmod.1,
    premodularDimAux_pivotalTwist_eq_categoryDim, categoryDim_eq_sq k hF hdim, map_pow, hd,
    ← Complex.ofReal_pow, Complex.ofReal_re, Real.sqrt_sq hpos.le, div_self hr0]

end DrinfeldCenter

end Center

/-! ### Centralizers in a Drinfeld centre -/

section HalfBraiding

variable {F : Type u} [Category.{v} F] [MonoidalCategory F]

namespace DrinfeldCenter

/-- Two objects `Y` and `W` of a Drinfeld centre centralize each other if and only if the
half-braiding of `Y` at the underlying object of `W` is the inverse of the half-braiding of `W`
at the underlying object of `Y`. -/
theorem centralize_iff_halfBraiding (Y W : DrinfeldCenter F) :
    Centralize Y W ↔
      (halfBraiding Y ((forget F).obj W)).hom = (halfBraiding W ((forget F).obj Y)).inv := by
  have key : (forget F).map ((β_ Y W).hom ≫ (β_ W Y).hom) =
      (halfBraiding Y ((forget F).obj W)).hom ≫ (halfBraiding W ((forget F).obj Y)).hom := rfl
  unfold Centralize
  constructor
  · intro h
    rw [h] at key
    exact (Iso.comp_hom_eq_id _).mp key.symm
  · intro h
    apply hom_ext
    rw [key]
    exact (Iso.comp_hom_eq_id _).mpr h

/-- An object `Y` of a Drinfeld centre centralizes the essential image of a functor `α` to the
centre if and only if, for every object `X` of the source, the half-braiding of `Y` at the
underlying object of `α X` is the inverse of the half-braiding of `α X` at the underlying
object of `Y`. -/
theorem centralizer_essImage_iff {A : Type u₁} [Category.{v₁} A] (α : A ⥤ DrinfeldCenter F)
    (Y : DrinfeldCenter F) :
    centralizer α.essImage Y ↔ ∀ X : A,
      (halfBraiding Y ((forget F).obj (α.obj X))).hom =
        (halfBraiding (α.obj X) ((forget F).obj Y)).inv := by
  constructor
  · intro h X
    exact (centralize_iff_halfBraiding Y (α.obj X)).mp (h _ (α.obj_mem_essImage X))
  · intro h W hW
    exact Centralize.of_iso_right hW.getIso ((centralize_iff_halfBraiding Y _).mpr (h _))

end DrinfeldCenter

end HalfBraiding

/-! ### The centralizer of a modular subcategory of a Drinfeld centre -/

section Main

variable {F : Type u} [Category.{v} F] [Preadditive F] [Linear ℂ F] [MonoidalCategory F]
  [MonoidalPreadditive F] [MonoidalLinear ℂ F] [RigidCategory F] [PivotalCategoryB F]
  {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear ℂ A] [MonoidalCategory A]
  [BraidedCategory A] [RightRigidCategory A]
  (α : A ⥤ DrinfeldCenter F) [α.Braided] [α.Additive] [α.Linear ℂ] [α.Full] [α.Faithful]
  {θ' : 𝟭 A ≅ 𝟭 A}

namespace DrinfeldCenter

/-- A linear braided full embedding of a braided category with a positive twist into the
Drinfeld centre of a positive spherical fusion category over `ℂ` carries the twist to the twist
of the centre. -/
theorem preservesTwist_pivotalTwist (h : IsPositiveSpherical maxCyclotomicReal.toReal F)
    (hθ' : IsPositiveTwist (RingHom.id ℂ) θ') :
    PreservesTwist α θ' (pivotalTwist (DrinfeldCenter F) pivotalIso pivotalIso_naturality) :=
  preservesTwist_of_isPositiveTwist α hθ'
    (isPositiveTwist_pivotalTwist (fun z => (RealCyclotomic.ofReal_re z.2).symm) h)

/-- **The centralizer of a modular subcategory of a Drinfeld centre is modular.**  Let `F` be a
fusion category over `ℂ` with a positive spherical structure and `α` a linear braided full
embedding into its Drinfeld centre of a modular category that carries the twist to the twist
of the centre.  Then the centralizer of the image of `α` is a modular subcategory of the
centre. -/
theorem isModularSubcategory_centralizer_essImage
    (h : IsPositiveSpherical maxCyclotomicReal.toReal F) (hA : IsModular ℂ θ')
    (hα : PreservesTwist α θ' (pivotalTwist (DrinfeldCenter F) pivotalIso pivotalIso_naturality)) :
    IsModularSubcategory ℂ (pivotalTwist (DrinfeldCenter F)
      pivotalIso pivotalIso_naturality) (centralizer α.essImage) := by
  have hF := h.1
  have := h.2.1
  have hZ := isModular_pivotalTwist ℂ hF h.categoryDim_ne_zero
  have := hZ.1.1
  exact IsModularSubcategory.centralizer ℂ _ hZ
    (fun X _ => IsLocallyFinite.bijective_algebraMap_end ℂ X) α.essImage
    (isModularSubcategory_essImage α hA hα)

/-- Under the hypotheses of `TensorCat.DrinfeldCenter.isModularSubcategory_centralizer_essImage`,
the centralizer of the image of `α` is a fusion category with trivial Müger centre. -/
theorem isFusion_centralizer_essImage (h : IsPositiveSpherical maxCyclotomicReal.toReal F)
    (hA : IsModular ℂ θ') (hα : PreservesTwist α θ' (pivotalTwist (DrinfeldCenter F)
      pivotalIso pivotalIso_naturality)) :
    IsFusion ℂ (centralizer α.essImage).FullSubcategory ∧
      HasTrivialMugerCenter (centralizer α.essImage).FullSubcategory :=
  (isModularSubcategory_centralizer_essImage α h hA hα).isFusion_and_hasTrivialMugerCenter

/-- The twist of the Drinfeld centre of a positive spherical fusion category over `ℂ` restricts
to a positive twist on the centralizer of every class of objects, for the duals of the
centre. -/
theorem isPositiveTwist_restrictTwist_centralizer
    (h : IsPositiveSpherical maxCyclotomicReal.toReal F) (P : ObjectProperty (DrinfeldCenter F)) :
    letI := (centralizer P).rightRigidFullSubcategory
      fun _ hX => centralizer_of_exactPairing hX
    IsPositiveTwist (RingHom.id ℂ)
      (restrictTwist (centralizer P) (pivotalTwist (DrinfeldCenter F)
        pivotalIso pivotalIso_naturality)) :=
  (isPositiveTwist_pivotalTwist (fun z => (RealCyclotomic.ofReal_re z.2).symm)
    h).restrictTwist (centralizer P) _

/-- **The central charges of a modular subcategory of a Drinfeld centre and of its centralizer
are inverse to each other.**  Let `F` be a fusion category over `ℂ` with a positive spherical
structure and `α` a linear braided full embedding into its Drinfeld centre of a modular
category `A` with twist `θ'` that carries `θ'` to the twist of the centre.  Then the product of
the central charge of `A` and of the central charge of the centralizer of the image of `α`,
for the restriction of the twist of the centre, is `1`. -/
theorem centralCharge_mul_centralCharge_centralizer_essImage
    (h : IsPositiveSpherical maxCyclotomicReal.toReal F) (hA : IsModular ℂ θ')
    (hα : PreservesTwist α θ' (pivotalTwist (DrinfeldCenter F) pivotalIso pivotalIso_naturality)) :
    letI := (centralizer α.essImage).rightRigidFullSubcategory
      fun _ hX => centralizer_of_exactPairing hX
    centralCharge (RingHom.id ℂ) θ' * centralCharge (RingHom.id ℂ)
      (restrictTwist (centralizer α.essImage) (pivotalTwist (DrinfeldCenter F)
        pivotalIso pivotalIso_naturality)) = 1 := by
  have hF := h.1
  have := h.2.1
  have hZ := isModular_pivotalTwist ℂ hF h.categoryDim_ne_zero
  rw [← centralCharge_eq_mul_centralizer_essImage α hA hZ hα (RingHom.id ℂ),
    centralCharge_pivotalTwist (fun z => (RealCyclotomic.ofReal_re z.2).symm) h]

end DrinfeldCenter

end Main

end TensorCat
