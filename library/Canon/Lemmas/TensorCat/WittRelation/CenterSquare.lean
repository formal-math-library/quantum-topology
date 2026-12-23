/-
The Drinfeld centre of a non-degenerate braided fusion category as a product.
-/
import Canon.Lemmas.DrinfeldCenter.FactorizationPremodular
import Canon.Lemmas.DrinfeldCenter.Regular
import Canon.Lemmas.TensorCat.CentralizerFunctor
import Canon.Lemmas.TensorCat.FusionSubcategory
import Canon.Lemmas.TensorCat.DoubleCentralizerBraided
import Canon.Lemmas.DeligneProduct.Centralizer
import Canon.Lemmas.DeligneProduct.ProductFunctor
import Canon.Lemmas.TensorCat.STilde
import Canon.Lemmas.TensorCat.Subcategory

/-!
# The Drinfeld centre of a non-degenerate braided fusion category

Let `C` be a braided fusion category over an algebraically closed field of characteristic zero
whose Müger centre is trivial.  The image of `C` in its Drinfeld centre is a non-degenerate
fusion subcategory with centralizer the image of the reversed category, so Müger's
factorization theorem shows that the centre is the Deligne product of the two.  No pivotal
structure is used.

* `TensorCat.DrinfeldCenter.isDeligneProduct_ofBraided_ofReverseBraided_of_hasTrivialMugerCenter`:
  the product with the category as the first factor;
* `TensorCat.DrinfeldCenter.isDeligneProduct_revTensor_of_hasTrivialMugerCenter`: the product
  with the reversed category as the first factor.
-/

universe w v u

namespace TensorCat

namespace DrinfeldCenter

open CategoryTheory CategoryTheory.Limits MonoidalCategory

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [BraidedCategory C] [IsFusion k C]

/-- The Drinfeld centre of a non-degenerate braided fusion category is the Deligne product of
the category and of its reverse, through the two embeddings (Müger's theorem, without a
pivotal structure). -/
theorem isDeligneProduct_ofBraided_ofReverseBraided_of_hasTrivialMugerCenter
    (hM : HasTrivialMugerCenter C) :
    IsDeligneProduct k
      (((ofBraided C).prod (ofReverseBraided C)) ⋙ tensor (DrinfeldCenter C)) := by
  let _ : RigidCategory C := IsMultitensor.rigidCategory k C
  have hFZ : IsFusion k (DrinfeldCenter C) := isFusion_of_isFusion_of_charZero k
  have hbi : HasBinaryBiproducts C := by
    have := IsLocallyFinite.hasFiniteBiproducts k C
    exact hasBinaryBiproducts_of_finite_biproducts C
  have hic : IsIdempotentComplete C := by
    obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
    exact Idempotents.isIdempotentComplete_of_abelian C
  have := faithful_ofBraided (C := C)
  have := full_ofBraided (C := C)
  have := additive_ofBraided (C := C)
  have := linear_ofBraided (C := C) k
  have := faithful_ofReverseBraided (C := C)
  have := full_ofReverseBraided (C := C)
  have := additive_ofReverseBraided (C := C)
  have := linear_ofReverseBraided (C := C) k
  let K : ObjectProperty (DrinfeldCenter C) := (ofBraided C).essImage
  have hKt : IsThickMonoidal K := isThickMonoidal_essImage (ofBraided C)
  have hKs : IsFusionSubcategory k K := IsThickMonoidal.isFusionSubcategory k K
  have hKf : IsFusion k K.FullSubcategory := IsThickMonoidal.isFusion_fullSubcategory k K
  let I₀ : C ⥤ K.FullSubcategory := K.lift (ofBraided C) (ofBraided C).obj_mem_essImage
  let hI₀m : I₀.Monoidal := SubcategoryLift.monoidal K (ofBraided C) _
  let hI₀b : I₀.Braided :=
    { hI₀m with
      braided := fun X Y => by
        ext
        exact μ_comp_map_braiding_ofBraided X Y }
  have hI₀a : I₀.Additive := SubcategoryLift.additive K (ofBraided C) _
  have hI₀l : I₀.Linear k := SubcategoryLift.linear K (ofBraided C) _
  have hI₀f : I₀.Faithful := inferInstance
  have hI₀u : I₀.Full := inferInstance
  have hI₀e : I₀.EssSurj := ⟨fun W => ⟨W.property.witness, ⟨K.isoMk W.property.getIso⟩⟩⟩
  have hI₀eq : I₀.IsEquivalence := { }
  have hequiv : IsBraidedEquivalent k C K.FullSubcategory :=
    ⟨I₀, hI₀b, IsTensorFunctor.of_isEquivalence _, hI₀eq⟩
  have hnd : IsNondegenerate k K.FullSubcategory :=
    (isNondegenerate_iff_hasTrivialMugerCenter k).2 (hequiv.hasTrivialMugerCenter_iff.1 hM)
  -- loops on chosen two-sided duals turn non-degeneracy into an invertible matrix
  let _ : RigidCategory (DrinfeldCenter C) := IsMultitensor.rigidCategory k (DrinfeldCenter C)
  have hsplit : ∀ X : DrinfeldCenter C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X :=
    IsLocallyFinite.exists_eq_smul_id_of_simple k
  have hfin : Finite (SimpleClass (DrinfeldCenter C)) :=
    SimpleClass.finite_of_isFiniteAbelian k (DrinfeldCenter C)
  let _ : Fintype (SimpleClass (DrinfeldCenter C)) := Fintype.ofFinite _
  have hsimple1 : Simple (𝟙_ (DrinfeldCenter C)) := simple_unit_of_isSemisimple k
  let X' : SimpleClass (DrinfeldCenter C) → DrinfeldCenter C := fun a => (a.out)ᘁ
  let _ : ∀ a : SimpleClass (DrinfeldCenter C), ExactPairing (X' a) a.out := fun a =>
    Pivotal.twistedSwap a.out (a.out)ᘁ (Iso.refl _)
  choose m hm using fun v i : SimpleClass (DrinfeldCenter C) =>
    hsplit v.out inferInstance (Pivotal.encircle i.out (X' i) v.out)
  choose dR hdR using fun i : SimpleClass (DrinfeldCenter C) =>
    hsplit (𝟙_ (DrinfeldCenter C)) hsimple1 (Pivotal.rightTrace i.out (X' i) (𝟙 i.out))
  classical
  let Kf : Finset (SimpleClass (DrinfeldCenter C)) := Finset.univ.filter fun a => K a.out
  obtain ⟨hD, -⟩ := isDeligneProduct_tensor_centralizer_of_encircle k hsplit K Kf
    (fun a => by simp [Kf]) X' m hm dR hdR
    ((isNondegenerate_fullSubcategory_iff_isUnit_det k K X' m hm dR hdR Kf
      fun a => by simp [Kf]).mp hnd)
  have hcent : ∀ Y : C, centralizer K ((ofReverseBraided C).obj Y) := fun Y => by
    rw [centralizer_essImage_ofBraided]
    exact (ofReverseBraided C).obj_mem_essImage Y
  let J₀ : C ⥤ (centralizer K).FullSubcategory := (centralizer K).lift (ofReverseBraided C) hcent
  have hJ₀a : J₀.Additive := SubcategoryLift.additive (centralizer K) (ofReverseBraided C) _
  have hJ₀l : J₀.Linear k := SubcategoryLift.linear (centralizer K) (ofReverseBraided C) _
  have hJ₀f : J₀.Faithful := inferInstance
  have hJ₀u : J₀.Full := inferInstance
  have hJ₀e : J₀.EssSurj := ⟨fun W => by
    have hW : (ofReverseBraided C).essImage W.obj := by
      rw [← centralizer_essImage_ofBraided]
      exact W.property
    exact ⟨hW.witness, ⟨(centralizer K).isoMk hW.getIso⟩⟩⟩
  exact hD.prod_comp k I₀ J₀

/-- The Drinfeld centre of a non-degenerate braided fusion category `N` is the Deligne product
of `N` with the reversed braiding and `N`, by `TensorCat.DrinfeldCenter.revTensor`, which is
braided by `TensorCat.DrinfeldCenter.isProdBraided_revTensor`. -/
theorem isDeligneProduct_revTensor_of_hasTrivialMugerCenter (hM : HasTrivialMugerCenter C) :
    IsDeligneProduct k (revTensor C) :=
  isDeligneProduct_ofBraided_ofReverseBraided_of_hasTrivialMugerCenter (C := RevBraided C)
    (RevBraided.hasTrivialMugerCenter_iff.2 hM)

end DrinfeldCenter

end TensorCat
