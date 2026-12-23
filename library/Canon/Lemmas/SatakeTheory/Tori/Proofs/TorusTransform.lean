import Canon.Lemmas.LanglandsTheory.Tori.Proofs.ProductLayout
import Canon.Lemmas.LanglandsTheory.Tori.Proofs.SplitTransform
import Canon.Lemmas.SatakeTheory.Tori.Proofs.TorusClass
import Canon.Lemmas.SatakeTheory.Tori.QuasiSmooth.Proofs.LocalSystems
import Canon.Lemmas.SatakeTheory.Tori.TrivialGroup

/-!
# The transform of a torus to its bundles

Let `P` be a kernel of rank one, on the local systems of the multiplicative group times the line
bundles, whose transform is an equivalence. For a torus with coordinates, the product of the
pullbacks of `P`, one for each coordinate of the local system and of the bundle, is the kernel of a
transform of sheaves on the local systems to crystals on the stack of bundles, and this is an
equivalence too.

## Main definitions

* `SatakeTheory.Tori.IsTransformKernel`: kernels whose transform is an equivalence.

## Main results

* `SatakeTheory.Tori.isTransformKernel_torus`: the kernel of a torus.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.4; Laumon,
*Transformation de Fourier généralisée*, Theorem 3.2.1.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack InfinityCat ClassicalLanglands
  HopfAlgebra LanglandsTheory LanglandsTheory.BunPicard LanglandsStatement LanglandsStatement.RankOne
  LanglandsSpectral InfinityCat.SymmetricMonoidalInfinityCategory

namespace SatakeTheory.Tori

attribute [local instance] flat_hopfGroup locallyOfFinitePresentation_hopfGroup

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k))

/-- The transform of a kernel on a product, pullback to the product, tensor product with the
kernel and pushforward to the second factor, is an equivalence. -/
def IsTransformKernel {W D : Prestack k} (K : (QCoh (prod W D) : SSet.{u + 1}) _⦋0⦌) : Prop :=
  ∀ ⦃S : underlyingQCat (qcohMonoidal hq (prod W D)) ⟶ underlyingQCat (qcohMonoidal hq D)⦄
    (_ : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq D)
      (D := qcohMonoidal hq (prod W D)) (isSymMonFunctor_pullback hq (prod.snd W D))) S)
    ⦃T : (QCoh (prod W D) : SSet.{u + 1}) ⊗ (QCoh (prod W D) : SSet.{u + 1}) ⟶
      (QCoh (prod W D) : SSet.{u + 1})⦄
    (_ : (qcohMonoidal hq (prod W D)).IsTensorProduct T),
    InfinityCat.IsEquivalence (X := (QCoh W : SSet.{u + 1})) (Y := (QCoh D : SSet.{u + 1}))
      (underlyingPullback (prod.fst W D) ≫ (lift (𝟙 _) (SSet.const K) ≫ T) ≫ S.hom)

/-- **Kernels with an invertible transform pull back** along maps that are equivalences on
sheaves. -/
theorem IsTransformKernel.pullback {W V A D : Prestack k} (hW : IsPerfectArtinStack W)
    (hV : IsPerfectArtinStack V) {π : W ⟶ V}
    (hπ : InfinityCat.IsEquivalence (underlyingPullback π)) {u : A ⟶ D}
    (hu : InfinityCat.IsEquivalence (underlyingPullback u))
    {K : (QCoh (prod V D) : SSet.{u + 1}) _⦋0⦌} (hK : IsLineBundle _ K)
    (h : IsTransformKernel hq K) {K' : (QCoh (prod W A) : SSet.{u + 1}) _⦋0⦌}
    (hK' : sheafClass K' = pullbackClass (prod.map π u) (sheafClass K)) :
    IsTransformKernel hq K' := by
  intro S' adj' T' hT'
  obtain ⟨S, adjS, -⟩ := exists_cocontinuous_pushforward_prodSnd hq hV D
  obtain ⟨T, hT⟩ := Operators.exists_tensorProduct (qcohMonoidal hq (prod V D))
  exact (LanglandsTheory.Tori.isEquivalence_kernel_pullback_iff hq π hπ u hu adjS hT hK hW hV adj' hT'
    K' hK').2 (h adjS hT)

/-- A line bundle on a product of two points has an invertible transform. -/
theorem isTransformKernel_of_isIso_toPoint {W D : Prestack k} (hW : IsIso (toPoint W))
    (hD : IsIso (toPoint D)) {K : (QCoh (prod W D) : SSet.{u + 1}) _⦋0⦌}
    (hK : IsLineBundle _ K) : IsTransformKernel hq K := by
  intro S adj T hT
  have : IsIso (prod.fst W D) := ⟨prod.lift (𝟙 W) (toPoint W ≫ inv (toPoint D)),
    prod.hom_ext (by rw [Category.assoc, prod.lift_fst, Category.comp_id, Category.id_comp])
      (by
        rw [Category.assoc, prod.lift_snd, Category.id_comp, ← Category.assoc,
          IsIso.comp_inv_eq]
        exact toPoint_ext _ _),
    prod.lift_fst _ _⟩
  have : IsIso (prod.snd W D) := ⟨prod.lift (toPoint D ≫ inv (toPoint W)) (𝟙 D),
    prod.hom_ext (by
        rw [Category.assoc, prod.lift_fst, Category.id_comp, ← Category.assoc,
          IsIso.comp_inv_eq]
        exact toPoint_ext _ _)
      (by rw [Category.assoc, prod.lift_snd, Category.comp_id, Category.id_comp]),
    prod.lift_snd _ _⟩
  exact isEquivalence_kernel_of_isIso hq _ _ adj hT hK

/-- **The product of two kernels with invertible transforms** has an invertible transform. -/
theorem isTransformKernel_of_kernelClass {W₁ W₂ D₁ D₂ : Prestack k}
    (hW₁ : IsPerfectArtinStack W₁) (hW₂ : IsPerfectArtinStack W₂) (w₁ : point k ⟶ W₁)
    (w₂ : point k ⟶ W₂) {P₁ : (QCoh (prod W₁ D₁) : SSet.{u + 1}) _⦋0⦌}
    {P₂ : (QCoh (prod W₂ D₂) : SSet.{u + 1}) _⦋0⦌} (hP₁ : IsLineBundle _ P₁)
    (hP₂ : IsLineBundle _ P₂) (h₁ : IsTransformKernel hq P₁) (h₂ : IsTransformKernel hq P₂)
    {K : (QCoh (prod (prod W₁ W₂) (prod D₁ D₂)) : SSet.{u + 1}) _⦋0⦌}
    (hK : sheafClass K = ProductKernel.kernelClass (sheafClass P₁) (sheafClass P₂)) :
    IsTransformKernel hq K := fun _ adj _ hT =>
  isEquivalence_productKernel_of_relative hq hW₁ hW₂ hP₂
    (isEquivalence_relativeKernel_of_forall hq hW₁ w₁ hP₁ @h₁ W₂)
    (isEquivalence_relativeKernel_of_forall hq hW₂ w₂ hP₂ @h₂ D₁) adj hT hK

variable [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Z : Prestack k} {ζ : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj}

omit [Quasicategory (DGAlgebra k)] [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- Crystals on the stack of bundles of a torus of rank zero are sheaves on the point. -/
theorem isEquivalence_bunToFinal {H : Type u} [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] (e : H ≃ₐc[k] AddMonoidAlgebra k (Fin 0 → ℤ)) :
    InfinityCat.IsEquivalence (underlyingPullback
      (ClassicalPrestack.deRhamMap (bunStack X (hopfGroup k H)).toFinal)) := by
  have hG := isIso_toUnit_of_rank_zero e
  have := bunToFinal_full X hG
  have := bunToFinal_faithful X hG
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  exact ClassicalPrestack.isEquivalence_pullback_deRhamMap (bunStack X (hopfGroup k H)).toFinal
    fun R _ => isEquivalence_fibre_of_fullyFaithful _ (reachesPoints_bunToFinal X) R

omit [CharZero k] [Quasicategory (DGAlgebra k)] [IsAlgClosed k] in
/-- The de Rham prestack of the final prestack is the point. -/
theorem isIso_toPoint_base : IsIso (toPoint (ClassicalPrestack.base k).deRham) :=
  let ⟨s⟩ := nonempty_pointToBase k
  ⟨s, hom_deRham_base_ext _ _, toPoint_ext _ _⟩

/-- The kernel of a torus of rank zero. -/
theorem isTransformKernel_torus_zero {Hd H : Type u} [CommRing Hd] [HopfAlgebra k Hd] [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] {BG : Prestack k}
    {η : classifyingPoints k Hd ⟶ BG.obj} (hη : IsClassifyingStack k Hd η)
    (ed : Hd ≃ₐc[k] AddMonoidAlgebra k (Fin 0 → ℤ)) (e : H ≃ₐc[k] AddMonoidAlgebra k (Fin 0 → ℤ))
    {K : (QCoh (prod (localSystems X BG) (bunStack X (hopfGroup k H)).deRham) : SSet.{u + 1}) _⦋0⦌}
    (hK : sheafClass K = 1) : IsTransformKernel hq K := by
  obtain ⟨θ, hθ⟩ := LanglandsSpectral.exists_isClassifyingStack_point (k := k)
    (H := AddMonoidAlgebra k (Fin 0 → ℤ)) fun R => ⟨fun p p' => Units.ext
      (WithConv.ofConv_injective (AddMonoidAlgebra.algHom_ext (fun n => by
        rw [show n = 0 from Subsingleton.elim _ _, ← AddMonoidAlgebra.one_def, map_one,
          map_one]) (Subsingleton.elim _ _)))⟩
  obtain ⟨π, hπ⟩ := exists_isEquivalence_underlyingPullback_localSystems X hη hθ ed
  have hW : IsIso (toPoint (localSystems X (point k))) :=
    toPoint_ext (localSystemsPointIso X).hom (toPoint _) ▸ (localSystemsPointIso X).isIso_hom
  have hV : IsPerfectArtinStack (localSystems X (point k)) :=
    isPerfectArtinStack_of_iso (localSystemsPointIso X).symm (isPerfectArtinStack_pointPrestack k)
  exact IsTransformKernel.pullback hq (isPerfectArtinStack_localSystems X hη ed)
    hV hπ (isEquivalence_bunToFinal e) (isLineBundle_structureSheaf _)
    (isTransformKernel_of_isIso_toPoint hq hW isIso_toPoint_base (isLineBundle_structureSheaf _))
    (hK.trans ((congrArg _ (sheafClass_structureSheaf _)).trans (map_one _)).symm)

/-- **The kernel of a torus has an invertible transform**: the product, over the coordinates, of the
pullbacks of a kernel of rank one whose transform is an equivalence. -/
theorem isTransformKernel_torus (hζ : IsClassifyingStack k (AddMonoidAlgebra k ℤ) ζ)
    (hW₁ : IsPerfectArtinStack (localSystems X Z))
    {P : (QCoh (prod (localSystems X Z) (picardPrestack X).deRham) : SSet.{u + 1}) _⦋0⦌}
    (hP : IsLineBundle _ P) (h : IsTransformKernel hq P) (r : ℕ) :
    ∀ {Hd H : Type u} [CommRing Hd] [HopfAlgebra k Hd] [CommRing H] [HopfAlgebra k H]
      [Algebra.FiniteType k H] {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
      (_ : IsClassifyingStack k Hd η) (ed : Hd ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ))
      (e : H ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ)) {f : Fin r → (BG ⟶ Z)}
      (_ : ∀ i, IsInducedClassifyingMap (coordinate ed i) η ζ (f i))
      {K : (QCoh (prod (localSystems X BG) (bunStack X (hopfGroup k H)).deRham) :
        SSet.{u + 1}) _⦋0⦌}
      (_ : sheafClass K = torusClass X f (coordinate e) (sheafClass P)),
      IsTransformKernel hq K := by
  induction r with
  | zero =>
    intro Hd H _ _ _ _ _ BG η hη ed e f _ K hK
    exact isTransformKernel_torus_zero hq hη ed e (hK.trans (torusClass_zero X f _ _))
  | succ r ih =>
    intro Hd H _ _ _ _ _ BG η hη ed e f hf K hK
    obtain ⟨Y, θ, -, hθ, -⟩ := exists_classifyingStack_point k (AddMonoidAlgebra k (Fin r → ℤ))
      (isEquivalence_toAnimated k)
    obtain ⟨f', hf'⟩ := exists_inducedMap hη hθ (remaining ed)
    choose g hg using fun i => exists_inducedMap hθ hζ
      (coordinate (BialgEquiv.refl k (AddMonoidAlgebra k (Fin r → ℤ))) i)
    obtain ⟨-, w₁, -⟩ := exists_trivialLocalSystem X ζ
    obtain ⟨-, w₂, -⟩ := exists_trivialLocalSystem X θ
    have hW₂ : IsPerfectArtinStack (localSystems X Y) :=
      isPerfectArtinStack_localSystems X hθ (BialgEquiv.refl k _)
    obtain ⟨P₂, hP₂⟩ := exists_sheafClass_eq (torusClass X g
      (coordinate (BialgEquiv.refl k (AddMonoidAlgebra k (Fin r → ℤ)))) (sheafClass P))
    have hL₂ := isLineBundle_of_pairClass _ _ hP hP₂
    obtain ⟨K₀, hL₀, hK₀⟩ := ProductKernel.exists_isLineBundle_sheafClass hP hL₂
    refine IsTransformKernel.pullback hq (isPerfectArtinStack_localSystems X hη ed)
      (isPerfectArtinStack_prod hW₁ hW₂)
      (isEquivalence_underlyingPullback_lift_localSystemsMap X hη hζ hθ
        (bijective_pointsPair_coordinate ed) (hf 0) hf')
      (isEquivalence_lift_bunCharacter X (bijective_pointsPair_coordinate e)) hL₀
      (isTransformKernel_of_kernelClass hq hW₁ hW₂ w₁ w₂ hP hL₂ h (ih hθ _ _ hg hP₂) hK₀)
      (hK.trans ((torusClass_succ X hη hζ ed e hf hf' hg _).trans (congrArg _ ?_)))
    rw [hK₀, hP₂]

end SatakeTheory.Tori

end
