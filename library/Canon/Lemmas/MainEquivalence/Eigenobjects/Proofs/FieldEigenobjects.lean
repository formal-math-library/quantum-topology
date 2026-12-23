import Canon.Lemmas.LanglandsSatake.Convolution.LiftLinear
import Canon.Lemmas.MainEquivalence.Action.Proofs.KernelFunctors
import Canon.Lemmas.MainEquivalence.Action.Proofs.KernelGenerators
import Canon.Lemmas.MainEquivalence.Action.Proofs.LinearLanglands
import Canon.Lemmas.MainEquivalence.Eigenobjects.Proofs.AffineFamilies
import Canon.Lemmas.MainEquivalence.Eigenobjects.Proofs.Basic
import Canon.Lemmas.MainEquivalence.Eigenobjects.Proofs.FieldFibres
import Canon.Lemmas.MainEquivalence.Families.UnitActions
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.FieldSheaves

/-!
# What a Langlands functor kills, from eigenobjects

Points over fields generate the sheaves on the stack of local systems.  The left adjoints of
Langlands functors take their structure sheaves to half-twisted crystals on which the fields act.
The parts of these crystals in the kernel of a Langlands functor `c` are eigenobjects.  So a
localizing subcategory contains the kernel of `c` if it contains the eigenobjects in this kernel.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `SatakeTheory.MainEquivalence.exists_isEigenobject_of_triangle`: parts in the kernel.
* `SatakeTheory.MainEquivalence.prop_of_isEigenobject`: reduction to eigenobjects.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry DerivedGeometry.Prestack InfinityCat LanglandsStatement SSet ClassicalLanglands
  LanglandsTheory LanglandsSpectral SatakeTheory.CoarseFunctor Limits CategoryTheory.Triangulated
  Preadditive Pretriangulated
open LanglandsTheory.RanTuples (Labels)
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {coeff coeff₁ : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}
  {c c₁ : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
  {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
    StableHomotopy (isStableCategory_halfTwisted L)}

/-- **The parts in the kernel of a Langlands functor** of the images of points over fields under the
left adjoint of another one are eigenobjects. -/
theorem exists_isEigenobject_of_triangle (hG : HopfAlgebra.IsReductive k H)
    (hGd : HopfAlgebra.IsReductive k Hd) (hη : IsClassifyingStack k Hd η) (hL : IsDetLine L)
    (hS : IsSatakeMap P Pd η S) (hcoeff : IsCompactlyCorepresented coeff)
    (hc : SSet.PreservesSmallColimits.{u} c) (hc' : HasLanglandsLaws η S coeff c)
    (adj : e ⊣ StableHomotopy.map _ _ c₁) (hc₁ : SSet.PreservesSmallColimits.{u} c₁)
    (hc₁' : HasLanglandsLaws η S coeff₁ c₁) {M} (hM : fieldSheaves (localSystems X BG) M)
    {B N : StableHomotopy (isStableCategory_halfTwisted L)} {f : B ⟶ e.obj M}
    {g : e.obj M ⟶ N} {d : N ⟶ B⟦(1 : ℤ)⟧} (hT : Triangle.mk f g d ∈ distTriang _)
    (hB : ∀ Y, IsZero ((StableHomotopy.map _ (isStableCategory_qcoh _) c).obj Y) →
      ∀ a : B ⟶ Y, a = 0)
    (hN : IsZero ((StableHomotopy.map _ (isStableCategory_qcoh _) c).obj N)) :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra k K)
      (α : K →ₐ[k] End ((ofHalfTwisted L).obj N)), IsEigenobject η S α := by
  have : Algebra.Smooth k Hd := hGd.1
  have hLS := isPerfectArtinStack_localSystems (X := X) hGd hη
  let hD := isStableCategory_halfTwisted L
  let hA := isStableCategory_qcoh (localSystems X BG)
  obtain ⟨K, T, z, σ, G, adjσ, hK, hz, hKz, ⟨i⟩⟩ := hM
  obtain ⟨v, hv, hvK⟩ := exists_isOverResolution hz hKz
  obtain ⟨ψ⟩ := exists_algEquiv_end_of_isOverResolution hv hvK
  let _ : Field K := hK.toField
  have hT' (f : unitObject T ⟶ unitObject T) (hf : f ≠ 0) : IsIso f := by
    obtain ⟨a, rfl⟩ := ψ.surjective f
    have ha : a ≠ 0 := fun h => hf ((congrArg ψ h).trans (map_zero ψ))
    exact ⟨ψ a⁻¹,
      (map_mul ψ a⁻¹ a).symm.trans ((congrArg ψ (inv_mul_cancel₀ ha)).trans (map_one ψ)),
      (map_mul ψ a a⁻¹).symm.trans ((congrArg ψ (mul_inv_cancel₀ ha)).trans (map_one ψ))⟩
  -- functors with labels
  obtain ⟨χ, hχ⟩ := exists_isDetRatio.{u, u + 1} hG hL
  obtain ⟨hlocal, hglobal⟩ := leftFibrations_chains (X := X) hG
  obtain ⟨b, hb⟩ := exists_isColourValue hS.1 (hglobal L χ hχ) hlocal
    (Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ) 0
  obtain ⟨c', hc''⟩ := exists_labelledFunctor hG hS hLS hc' (hχ := hχ) (hglobal L χ hχ) 0
  obtain ⟨c₁', hc₁''⟩ := exists_labelledFunctor hG hS hLS hc₁' (hχ := hχ) (hglobal L χ hχ) 0
  -- parts in the kernel
  have := isRightAdjoint_map_of_hasLanglandsLaws hG hGd hη hS hcoeff hc' hc
  let adj₀ := Adjunction.ofIsRightAdjoint (StableHomotopy.map hD hA c)
  have hD₁ : SSet.IsCocomplete.{u} (halfTwisted L : SSet.{u + 1}) :=
    (CoarseFunctor.Joint.isCompactlyGenerated_halfTwisted hG L hL).2.1
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (hC := hD) hD₁
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (hC := hA) hLS.2.1.2.1
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u} (hC := hD) (hD := hA) hc
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u} (hC := hD) (hD := hA) hc₁
  have := FurtherTheory.StableHomotopy.preservesCoproducts (hC := hD) (hD := hA) hD₁ hc
  obtain ⟨-, ι, E, hE, hE₀⟩ := StableHomotopy.hasCompactGenerators (hC := hA) hLS.2.1
  obtain ⟨_, -⟩ := StableHomotopy.hasCompactGenerators (hC := hD)
    (CoarseFunctor.Joint.isCompactlyGenerated_halfTwisted hG L hL)
  obtain ⟨ℓ, u, _, _, -, hu⟩ := exists_isLocalisation_kernel.{u} adj₀ hE hE₀
  have := isTriangulated_kernel (StableHomotopy.map hD hA c)
  obtain ⟨κ⟩ := hu.nonempty_iso (ObjectProperty.trW.mk' _ hT fun Y a hY => hB Y hY a)
    fun Y a hY => hY a hN
  have := adj.left_adjoint_additive
  have := linear_leftAdjoint_of_hasLanglandsLaws hG hGd hη hL hS hc₁' adj
  have := adjσ.right_adjoint_additive
  have : G.Linear k := adjσ.linear_rightAdjoint
  have := hu.linear k
  let Ψ := (G ⋙ e) ⋙ ℓ
  let j : Ψ.obj (unitObject T) ≅ N := ℓ.mapIso (e.mapIso i.symm) ≪≫ κ
  let α : K →ₐ[k] End ((ofHalfTwisted L).obj N) :=
    ((((ofHalfTwisted L).mapIso j).conjAlgHom k).comp
      ((Ψ ⋙ ofHalfTwisted L).mapEndAlgHom (unitObject T))).comp ψ.toAlgHom
  have hα (a : K) : α a = (ofHalfTwisted L).map (j.inv ≫ Ψ.map (ψ a) ≫ j.hom) := by
    rw [Functor.map_comp, Functor.map_comp]
    rfl
  refine ⟨K, inferInstance, inferInstance, α, χ, hχ, hS.1, hglobal L χ hχ, b, hb, ?_, ?_⟩
  · intro V w hV O hO x
    obtain ⟨n, i, p, h₁, h₂, h₃⟩ := (isSumOfCopies_parts hG hL hGd hη (hS := hS) hb x hc hc''
      adj₀ hu (mem_bundleClasses_of_isRepresentationClass hη hV) hO hc₁'' adj hv hT'
        adjσ).exists_values j
    refine ⟨n, i, p, h₁, h₂, fun a f hf l => ?_⟩
    obtain rfl := (ofHalfTwisted L).map_injective (hf.trans (hα a))
    exact h₃ _ l
  · obtain ⟨P₁, _, _, -, hP₁⟩ := exists_kernelFunctor hG hGd hη hL hS hcoeff hc hc' hu hc₁ hc₁' adj
      (hglobal L χ hχ) 0
    let P₁' : StableHomotopy (isStableCategory_qcoh (prod (localSystems X BG)
        (tuplesDeRham X (Labels.{u} 0)))) ⥤ _ := P₁
    have : P₁'.Additive := inferInstanceAs P₁.Additive
    obtain ⟨Q, _, hQ⟩ := exists_isLabelledPair_pushforward (P₁ := P₁') hP₁ hLS hv adjσ
    apply hasNoCodirectionFor_of_isLabelledPair (hS := hS) hG hη hQ hv hb j
    exact fun f => ⟨ψ.symm f, (hα _).trans (congrArg (fun f => (ofHalfTwisted L).map
      (j.inv ≫ Ψ.map f ≫ j.hom)) (ψ.apply_symm_apply f))⟩

/-- **Reduction to eigenobjects**: a localizing subcategory contains what a Langlands functor kills
if it contains the eigenobjects that this functor kills. -/
theorem prop_of_isEigenobject (hG : HopfAlgebra.IsReductive k H)
    (hGd : HopfAlgebra.IsReductive k Hd) (hη : IsClassifyingStack k Hd η) (hL : IsDetLine L)
    (hS : IsSatakeMap P Pd η S) (hcoeff : IsCompactlyCorepresented coeff)
    (hc : SSet.PreservesSmallColimits.{u} c) (hc' : HasLanglandsLaws η S coeff c)
    (Z : ObjectProperty (StableHomotopy (isStableCategory_halfTwisted L))) [Z.IsLocalizing.{u}]
    (h : ∀ (N : StableHomotopy (isStableCategory_halfTwisted L)) (K : Type u) [Field K]
      [Algebra k K] (α : K →ₐ[k] End ((ofHalfTwisted L).obj N)), IsEigenobject η S α →
      IsZero ((StableHomotopy.map _ (isStableCategory_qcoh _) c).obj N) → Z N)
    {T : StableHomotopy (isStableCategory_halfTwisted L)}
    (hT : IsZero ((StableHomotopy.map _ (isStableCategory_qcoh _) c).obj T)) : Z T := by
  have : Algebra.Smooth k Hd := hGd.1
  refine prop_of_generators hG hGd hη hL hS hcoeff hc hc' Z (fun M => localizingClosure_fieldSheaves
    (isPerfectArtinStack_localSystems hGd hη) (localizingClosure_fieldImages_localSystems hGd hη M))
    (fun _ _ _ adj _ h₁ h₂ M hM B N _ _ _ hd hB hN => ?_) hT
  obtain ⟨K, _, _, α, hα⟩ := exists_isEigenobject_of_triangle hG hGd hη hL hS hcoeff hc hc' adj
    h₁ h₂ hM hd hB hN
  exact h N K α hα hN

end SatakeTheory.MainEquivalence

end
