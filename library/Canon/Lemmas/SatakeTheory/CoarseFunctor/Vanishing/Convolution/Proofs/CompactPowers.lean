import Canon.Lemmas.CategoryTheory.Monoidal.PlacedMaps
import Canon.Lemmas.CategoryTheory.Monoidal.TensorTuple
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.FramedConvolution
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.FramedBundles
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.Proofs.FramedGenerators
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.TuplePowers
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.SmoothUnits

/-!
# Exterior powers of compact sheaves on framed bundles

Let `B` be the classifying stack of a connected reductive group and `x` a point of a complete curve.
Exterior products and exterior powers of compact sheaves on the framed bundles near `x` and the
entries of tuples are compact.

## Main results

* `SatakeTheory.CoarseFunctor.factorsFiniteSums_of_isLimit`: exterior products.
* `SatakeTheory.CoarseFunctor.factorsFiniteSums_tensorTuple`: exterior powers.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits InfinityCat DerivedGeometry LanglandsSpectral
  LanglandsSpectral.RankOne MonoidalCategory CartesianMonoidalCategory TensorPullback
  LanglandsStatement LanglandsTheory
open DerivedGeometry.Prestack (pointSlice algebraPoints IsPerfectArtinStack pullbackColourMap)
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)

noncomputable section

namespace CategoryTheory.TensorPullback

variable {S : Type*} [Category* S] {𝒜 : S → Type*} [∀ A, Category* (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] (F : TensorPullback 𝒜)

/-- Pullbacks of exterior products. -/
theorem nonempty_map_exterior_iso {V P A B : S} {e : V ⟶ P} {p : P ⟶ A} {p₁ : P ⟶ B} {t : V ⟶ A}
    {t₁ : V ⟶ B} (h : e ≫ p = t) (h₁ : e ≫ p₁ = t₁) (K : 𝒜 A) (K₁ : 𝒜 B) :
    Nonempty ((F.map e).obj ((F.map p).obj K ⊗ (F.map p₁).obj K₁) ≅
      (F.map t).obj K ⊗ (F.map t₁).obj K₁) :=
  ⟨(Functor.Monoidal.μIso (F.map e) _ _).symm ≪≫ ((F.comp h).app K ⊗ᵢ (F.comp h₁).app K₁)⟩

/-- Pullbacks of tensor products of tuples of pullbacks. -/
theorem nonempty_map_tensorTuple_iso {V A T : S} {r : V ⟶ A} {n : ℕ} {p : Fin n → (A ⟶ T)}
    {q : Fin n → (V ⟶ T)} (h : ∀ j, r ≫ p j = q j) (c : 𝒜 T) :
    Nonempty ((F.map r).obj (tensorTuple fun j => (F.map (p j)).obj c) ≅
      tensorTuple fun j => (F.map (q j)).obj c) := by
  have := isIso_tupleMap (F.map r) fun j => (F.comp (h j)).inv.app c
  exact ⟨(asIso (tupleMap (F.map r) fun j => (F.comp (h j)).inv.app c)).symm⟩

end CategoryTheory.TensorPullback

namespace SatakeTheory.CoarseFunctor

open FramedFamily

section Tuples

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  (x : (algebraPoints X).sections) {K Q : Type u} [Finite K] [Unique K] [Finite Q] [Nonempty Q]

theorem isIso_relabel_of_subsingleton [Subsingleton Q] (q : Q) :
    IsIso (relabel x fun _ : K => q) := by
  refine ⟨relabel x fun _ : Q => default, ?_, ?_⟩
  · exact congrArg (relabel x) (funext fun _ => Subsingleton.elim _ _ : (fun _ : Q => q) = id)
  · exact congrArg (relabel x) (funext fun _ => Subsingleton.elim _ _ : (fun _ : K => default) = id)

/-- A tuple with one more entry. -/
theorem nonempty_isLimit_relabel {n : ℕ} (φ : Fin (n + 2) ≃ Q) :
    Nonempty (IsLimit (BinaryFan.mk (relabel x fun _ : K => φ 0)
      (relabel x fun q : ULift.{u} (Fin (n + 1)) => φ q.down.succ))) := by
  let ψ : ULift.{u} (Fin (n + 1)) ⊕ Fin 1 ≃ Q := Equiv.ofBijective
    (Sum.elim (fun q => φ q.down.succ) fun _ => φ 0) ⟨by
      rintro (q | q) (r | r) h
      · exact congrArg Sum.inl (ULift.ext _ _ (Fin.succ_injective _ (φ.injective h)))
      · exact ((Fin.succ_ne_zero _) (φ.injective h)).elim
      · exact ((Fin.succ_ne_zero _) (φ.injective h).symm).elim
      · exact congrArg Sum.inr (Subsingleton.elim _ _), fun q => by
      obtain ⟨i, rfl⟩ := φ.surjective q
      induction i using Fin.cases with
      | zero => exact ⟨.inr 0, rfl⟩
      | succ i => exact ⟨.inl ⟨i⟩, rfl⟩⟩
  have h {Z : FramedFamily x} (g : Z ⟶ tuples x K) (f : Z ⟶ tuples x (ULift.{u} (Fin (n + 1)))) :=
    existsUnique_comp_relabel x K ψ f fun _ => g
  exact ⟨BinaryFan.IsLimit.mk _ (fun g f => (h g f).choose)
    (fun g f => (h g f).choose_spec.1.2 0) (fun g f => (h g f).choose_spec.1.1)
    fun g f m h₁ h₂ => (h g f).choose_spec.2 m ⟨h₂, fun _ => h₁⟩⟩

end Tuples

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftPullback
  hasCoproductsColours isTriangulated_pullbackColourMap isTriangulatedColours
  Tori.preservesCoproducts_pullbackColourMap

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)}

/-- Pullback along isomorphisms keeps compact sheaves. -/
theorem factorsFiniteSums_pullback_of_isIso {Y Z : Prestack k} (f : Y ⟶ Z) [IsIso f]
    {K : ColoursQCoh hm Z} (hK : factorsFiniteSums.{u} _ K) :
    factorsFiniteSums.{u} _ ((pullbackColourMap hm f).obj K) := by
  have := isEquivalence_pullbackColourMap_of_isIso hm (inv f)
  exact Vanishing.factorsFiniteSums_of_faithful (F := pullbackColourMap hm (inv f))
    ((factorsFiniteSums.{u} _).prop_of_iso ((colourPullbacks hm).idIso K ≪≫
      ((colourPullbacks hm).comp (IsIso.inv_hom_id f)).symm.app K) hK)

variable {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] [IsAlgClosed k]
  [SmoothOfRelativeDimension 1 X.hom] {x : (algebraPoints X).sections} {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {B : Prestack k}
  {η : classifyingPoints k H ⟶ B.obj} (hη : IsClassifyingStack k H η)
  (hH : HopfAlgebra.IsReductive k H) (hL : IsPerfectArtinStack (localSystems X B))

include hη hH hL

/-- Exterior products of compact sheaves are compact. -/
theorem factorsFiniteSums_of_isLimit {I J : Type u} [Finite I] [Nonempty I] [Finite J] [Nonempty J]
    {V : FramedFamily x} {t : V ⟶ tuples x I} {t₁ : V ⟶ tuples x J}
    (hV : IsLimit (BinaryFan.mk t t₁)) {K : ColoursQCoh hm ((framedBundles x η).obj (tuples x I))}
    {K₁ : ColoursQCoh hm ((framedBundles x η).obj (tuples x J))} (hK : factorsFiniteSums.{u} _ K)
    (hK₁ : factorsFiniteSums.{u} _ K₁) : factorsFiniteSums.{u} _
      (((framedPullbacks hm _ _).map t).obj K ⊗ ((framedPullbacks hm _ _).map t₁).obj K₁) := by
  let h := tensorProductIsBinaryProduct (tuples x I) (tuples x J)
  let e := hV.conePointUniqueUpToIso h
  have e₁ : e.hom ≫ fst _ _ = t := hV.conePointUniqueUpToIso_hom_comp h ⟨.left⟩
  have e₂ : e.hom ≫ snd _ _ = t₁ := hV.conePointUniqueUpToIso_hom_comp h ⟨.right⟩
  have h₁ := factorsFiniteSums_framedTuples x I J hη hH hL _ (pointSlice.leftFibrations_points B _)
    (isAffineMorphism_trivialTorsor hη).1 hK hK₁
  obtain ⟨i⟩ := (framedPullbacks hm _ (pointSlice.leftFibrations_points B
    (η.left.app _ (trivialTorsor k H)))).nonempty_map_exterior_iso e₁ e₂ K K₁
  exact (factorsFiniteSums.{u} _).prop_of_iso i
    (factorsFiniteSums_pullback_of_isIso ((framedBundles x η).map e.hom) h₁)

/-- **Exterior powers of compact sheaves are compact.** -/
theorem factorsFiniteSums_tensorTuple {K : Type u} [Finite K] [Unique K]
    {c : ColoursQCoh hm ((framedBundles x η).obj (tuples x K))} (hc : factorsFiniteSums.{u} _ c)
    {n : ℕ} {Q : Type u} [Finite Q] [Nonempty Q] (φ : Fin n ≃ Q) : factorsFiniteSums.{u} _
      (tensorTuple fun j => ((framedPullbacks hm _ _).map (relabel x fun _ : K => φ j)).obj c) := by
  induction n generalizing Q with
  | zero => exact (φ.symm (Classical.arbitrary Q)).elim0
  | succ n ih =>
    obtain _ | n := n
    · have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
      have : Subsingleton Q := φ.symm.subsingleton
      have := isIso_relabel_of_subsingleton x (K := K) (φ 0)
      exact (factorsFiniteSums.{u} _).prop_of_iso (ρ_ _).symm
        (factorsFiniteSums_pullback_of_isIso ((framedBundles x η).map (relabel x fun _ => φ 0)) hc)
    · let ψ : Fin (n + 1) ≃ ULift.{u} (Fin (n + 1)) := Equiv.ulift.symm
      let r : tuples x Q ⟶ tuples x (ULift.{u} (Fin (n + 1))) := relabel x fun q => φ q.down.succ
      obtain ⟨hV⟩ := nonempty_isLimit_relabel x (K := K) φ
      obtain ⟨i⟩ := (framedPullbacks hm _ (pointSlice.leftFibrations_points B
        (η.left.app _ (trivialTorsor k H)))).nonempty_map_tensorTuple_iso (r := r)
          (p := fun j => relabel x fun _ : K => ψ j) (q := fun j => relabel x fun _ : K => φ j.succ)
            (fun j => rfl) c
      exact (factorsFiniteSums.{u} _).prop_of_iso (whiskerLeftIso _ i)
        (factorsFiniteSums_of_isLimit hη hH hL hV hc (ih ψ))

end SatakeTheory.CoarseFunctor

end
