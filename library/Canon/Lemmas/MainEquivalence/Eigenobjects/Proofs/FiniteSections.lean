import Canon.Lemmas.MainEquivalence.Covectors.ProductFields
import Canon.Lemmas.MainEquivalence.Covectors.Proofs.FactorDirection
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ChartFunctors
import Canon.Lemmas.MainEquivalence.Eigenobjects.Proofs.ChartOrbits
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.TupleEntries
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.PointVectors

/-!
# Finiteness along the curve over a chart

The crystals of a family of sheaves over a product of an affine prestack with the de Rham prestack
of the curve, carried to a product with the curve by a functor that is linear over the curve: over
every chart, the operators of the curve take a section into what finitely many sections generate
over the functions on the chart of the curve and the functions on the family.

## Main results

* `SatakeTheory.MainEquivalence.exists_finset_exterior`: finitely many sections suffice.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory Simplicial SSet InfinityCat Opposite
  DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne
  DerivedGeometry.SmoothCrystals SatakeTheory.CoarseFunctor SatakeTheory.Tori LanglandsStatement
open DerivedGeometry.ClassicalPrestack (IsProductPoint pointFunctor pointSpec)
open LanglandsTheory.CrystalPoint (openDeRham schemePrestack
  smooth_of_fullSubcategory isSeparated_of_fullSubcategory)
open LanglandsTheory.RanTuples (Labels)

namespace SatakeTheory.MainEquivalence

section Functions

variable {S Z : Type*} [Category* S] [MonoidalCategory S] [Category* Z] [MonoidalCategory Z]

/-- The tensor product with the inverse image of an object that is isomorphic to the unit. -/
def pulledUnitIso (F : S ⥤ Z) [F.Monoidal] {U : S} (e : U ≅ 𝟙_ S) (V : Z) : F.obj U ⊗ V ≅ V :=
  whiskerRightIso (F.mapIso e ≪≫ (Functor.Monoidal.εIso F).symm) V ≪≫ λ_ V

/-- Functions that are pulled back, in terms of an object that is isomorphic to the unit. -/
theorem functionScalar_pulledFunction (F : S ⥤ Z) [F.Monoidal] {U : S} (e : U ≅ 𝟙_ S) (V : Z)
    (a : End (𝟙_ S)) : functionScalar (pulledFunction F a) V =
      (pulledUnitIso F e V).inv ≫ F.map (e.hom ≫ a ≫ e.inv) ▷ V ≫ (pulledUnitIso F e V).hom := by
  have h : F.map (e.hom ≫ a ≫ e.inv) = (F.mapIso e).hom ≫ F.map a ≫ (F.mapIso e).inv := by simp
  rw [h, pulledUnitIso]
  generalize F.mapIso e = i
  simp [functionScalar, pulledFunction]

/-- **Functions that are pulled back**, in terms of a functor that is transported along another
one. -/
theorem exists_iso_functionScalar {T M : Type*} [Category* T] [Category* M] {L : T ⥤ S} [L.Full]
    {F : S ⥤ Z} [F.Monoidal] {V : Z} {R : Z ⥤ M} {B : T ⥤ M} (i : L ⋙ (F ⋙ tensorRight V) ⋙ R ≅ B)
    {U : T} (e : L.obj U ≅ 𝟙_ S) : ∃ j : R.obj V ≅ B.obj U, ∀ a : End (𝟙_ S), ∃ f : U ⟶ U,
      R.map (functionScalar (pulledFunction F a) V) ≫ j.hom = j.hom ≫ B.map f := by
  refine ⟨(R.mapIso (pulledUnitIso F e V)).symm ≪≫ i.app U, fun a =>
    ⟨L.preimage (e.hom ≫ a ≫ e.inv), ?_⟩⟩
  have h := i.hom.naturality (L.preimage (e.hom ≫ a ≫ e.inv))
  dsimp only [Functor.comp_map] at h
  rw [L.map_preimage] at h
  rw [functionScalar_pulledFunction F e V a]
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv, Iso.app_hom, Category.assoc, ← h,
    ← R.map_comp_assoc, Iso.hom_inv_id, Category.comp_id]
  rfl

end Functions

attribute [local instance] sectionsAlgebra preadditiveColours

section Chart

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {S Z : Prestack k} {w : (dgPoints S : SSet.{u + 1}) _⦋0⦌} (hw : IsStronglyInitial w)
  {V V' : sheafColours (prod S (tuplesDeRham X (Labels.{u} 0)))} [ExactPairing V V']
  (hV : toSkeleton V ∈ connectiveClasses _) (hV' : toSkeleton V' ∈ connectiveClasses _)
  {G : StableHomotopy (isStableCategory_qcoh (prod S (tuplesDeRham X (Labels.{u} 0)))) ⥤
    StableHomotopy (isStableCategory_qcoh Z)}
  [G.Additive] {f : Z ⟶ tuplesDeRham X (Labels.{u} 0)} {c d : SheafClasses Z}
  (α : hoPull (prod.snd S _) ⋙ G ≅ hoPull f ⋙ tensorClass c)
  (β : hoPull (prod.snd S _) ⋙ tensorClass (toSkeleton V) ⋙ G ≅ hoPull f ⋙ tensorClass d)
  {P : StableHomotopy (isStableCategory_qcoh S) ⥤ StableHomotopy (isStableCategory_qcoh Z)}
  (γ : hoPull (prod.fst S _) ⋙ tensorClass (toSkeleton V) ⋙ G ≅ P)
  {A : Type u} [CommRing A] [Algebra k A] {M : StableHomotopy (isStableCategory_qcoh Z)}
  {δ : A →ₐ[k] End M} (θ : P.obj (unitObject S) ≅ M)
  (hδ : ∀ f : End (unitObject S), ∃ a, δ a = θ.inv ≫ P.map f ≫ θ.hom)
  {R D : Type u} [CommRing R] [CommRing D] [Algebra k R] [Algebra k D] [Algebra.Smooth k R]
  [Algebra.Smooth k D] {W : X.left.Opens} (hW : IsAffineOpen W) {i j : ℕ}
  (e : CoordinateSystem k R (Fin i)) (e' : CoordinateSystem k Γ(X.left, W) (Fin j))
  {φ : R →ₐ[k] D} {ψ : Γ(X.left, W) →ₐ[k] D}
  (h : Function.Bijective (Algebra.TensorProduct.productMap φ ψ))
  {r : (deRhamSpec k).obj (op (.of k D)) ⟶ Z}
  (hr : (r ≫ f) ≫ entryPoint X ⟨0⟩ = (deRhamSpec k).map (CommAlgCat.ofHom ψ).op ≫
    (schemeDeRham k).map (SmoothCrystalsLight.openPoint hW))
  {c₀ : SheafClasses ((deRhamSpec k).obj (op (.of k R)))}
  (hc : pullbackClass r c = pullbackClass ((deRhamSpec k).map (CommAlgCat.ofHom φ).op) c₀) {q : ℤ}

variable (r) in
/-- The modules over the operators of crystals on an affine scheme over a prestack. -/
abbrev restrictedModule : StableHomotopy (isStableCategory_qcoh Z) ⥤
    ModuleCat.{u} (differentialOperators k D) :=
  hoPull r ⋙ (Joint.moduleCrystal k D).inv ⋙ DerivedCategory.homologyFunctor _ 0

include hw hV hV' α β γ hδ h e e' hr hc in
/-- **Finiteness along the curve, over a chart**: the operators of the curve take a section of the
crystal of a family into what finitely many sections generate over the functions of the curve and
the functions on the family. -/
theorem exists_finset_exterior (x : (restrictedModule r).obj (M⟦q⟧)) :
    ∃ s : Finset ((restrictedModule r).obj (M⟦q⟧)), ∀ (o : differentialOperators k D)
      (O : differentialOperators k Γ(X.left, W)), (∀ a b, (o : Module.End k D) (φ a * ψ b) =
        φ a * ψ ((O : Module.End k Γ(X.left, W)) b)) →
          o • x ∈ AddSubgroup.closure {z | ∃ a b, ∃ y ∈ s,
            z = ((restrictedModule r).map ((δ a)⟦q⟧' )).hom (mulOperator (k := k) (ψ b) • y)} := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨v, hv⟩ := exists_shift_iso_tensorClass k q
  obtain ⟨F, hF⟩ := exists_toSkeleton_eq_mul hm ((deRhamSpec k).map (CommAlgCat.ofHom φ).op) c₀ v
  rw [← hc] at hF
  obtain ⟨α'⟩ := nonempty_restrictedFunctor_iso hm r hv hF α
  obtain ⟨K, hK⟩ := exists_sheafClass_eq (pullbackClass r d * pullbackClass (Prestack.toPoint _) v)
  obtain ⟨β'⟩ := nonempty_tensor_restrictedFunctor_iso hm r hv
    (V := (toColours hm _).obj (hoObj K)) hK V β
  have := SmoothOfRelativeDimension.smooth 1 X.hom
  have : X.left.IsSeparated := ⟨by
    rw [← Limits.terminal.comp_from X.hom]
    infer_instance⟩
  let X' : (smoothSeparatedFiniteType k).FullSubcategory := ⟨X, ‹_›, inferInstance, inferInstance⟩
  let t : tuplesDeRham X (Labels.{u} 0) ⟶ (schemePrestack X'.obj).deRham := entryPoint X ⟨0⟩
  have : IsIso t :=
    (congrArg IsIso (tupleEntry_eq_entryPoint (0 : Fin 1))).mp CoarseFunctor.isIso_tupleEntry
  have : (toColours hm (prod S (tuplesDeRham X (Labels.{u} 0)))).inv.Additive :=
    have : (toColours hm (prod S (tuplesDeRham X (Labels.{u} 0)))).asEquivalence.functor.Additive :=
      inferInstanceAs (toColours hm _).Additive
    Equivalence.inverse_additive (toColours hm _).asEquivalence
  have : (restrictedFunctor hm G r q).Additive := inferInstance
  have H := exists_finset_chart hm (X := X') hW e e' h hw (i := t) hr hV hV' α' β'
  -- the values as modules
  let C := (Joint.moduleCrystal k D).inv ⋙ DerivedCategory.homologyFunctor _ 0
  obtain ⟨E⟩ := nonempty_restrictedFunctor_values_iso hm r q V γ C
  obtain ⟨ε⟩ := nonempty_toColours_unitObject_iso hm S
  obtain ⟨Ψ, hΨ⟩ := exists_iso_functionScalar E ε
  let K₀ := shiftFunctor (StableHomotopy (isStableCategory_qcoh Z)) q ⋙ restrictedModule r
  let Θ := Ψ ≪≫ K₀.mapIso θ
  have hΘ (a : End (𝟙_ (ColoursQCoh hm S))) : ∃ b, (crystalModule hm D).map ((restrictedFunctor hm
      G r q).map (functionScalar (pulledFunction (pullbackColourMap hm (prod.fst S _)) a) V)) ≫
        Θ.hom = Θ.hom ≫ (restrictedModule r).map ((δ b)⟦q⟧' ) := by
    obtain ⟨f, hf⟩ := hΨ a
    obtain ⟨b, hb⟩ := hδ f
    have hb' : P.map f ≫ θ.hom = θ.hom ≫ δ b := by rw [hb, Iso.hom_inv_id_assoc]
    exact ⟨b, ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ K₀.map θ.hom) hf)).trans
      ((Category.assoc _ _ _).trans ((congrArg (Ψ.hom ≫ ·) ((K₀.map_comp _ _).symm.trans
        ((congrArg K₀.map hb').trans (K₀.map_comp _ _)))).trans (Category.assoc _ _ _).symm))⟩
  classical
  let L := Θ.toLinearEquiv
  obtain ⟨s, hs⟩ := H (L.symm x)
  refine ⟨s.image L, fun o O ho => ?_⟩
  have h₁ := AddSubgroup.mem_map_of_mem L.toAddMonoidHom (hs o O ho)
  have h₂ : L (o • L.symm x) = o • x :=
    (map_smul L o _).trans (congrArg (o • ·) (L.apply_symm_apply x))
  rw [AddMonoidHom.map_closure] at h₁
  refine h₂ ▸ AddSubgroup.closure_mono ?_ h₁
  rintro _ ⟨_, ⟨a, b, y, hy, rfl⟩, rfl⟩
  obtain ⟨b', hb'⟩ := hΘ a
  refine ⟨b', b, L y, Finset.mem_image_of_mem L hy, ?_⟩
  exact (congrArg (fun g => g.hom (mulOperator (k := k) (ψ b) • y)) hb').trans
    (congrArg ((restrictedModule r).map ((δ b')⟦q⟧' )).hom (map_smul L _ y))

end Chart

end SatakeTheory.MainEquivalence

end
