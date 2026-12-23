import Canon.Lemmas.MainEquivalence.Deformations.Proofs.InvertibleDeformations
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.OnePointTuples
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.PointFamilies
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.PointGysinExistence
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.PointGysinProperties
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.PowerDeformations
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.TwistedIdentity
import Canon.Lemmas.MainEquivalence.Deformations.SemisimpleClasses
import Canon.Lemmas.MainEquivalence.LeviWeights.CentralWeights
import Canon.Lemmas.MainEquivalence.LeviWeights.Proofs.CentralTwist
import Canon.Lemmas.SatakeTheory.Unique.Proofs.WeightClasses

/-!
# Operators of central cocharacters

A central cocharacter of the group twists local systems by those of rank one.  A class of degree two
on the curve is that of a family of these over a derived point.  So it deforms the identity of the
local systems, and the classes of the deformed sheaves are operators that continue the derivation by
the weights of the cocharacter.

## Main results

* `SatakeTheory.MainEquivalence.exists_centralDeformation`: the deformation of the identity.
* `SatakeTheory.MainEquivalence.exists_continuesDerivation_cocharacter`: the operators.
-/

universe u

open CategoryTheory AlgebraicGeometry SSet InfinityCat DerivedGeometry ClassicalLanglands
  LanglandsStatement LanglandsTheory LanglandsSpectral DerivedGeometry.Prestack MonoidalCategory
  SatakeTheory.Tori MainEquivalence LanglandsSpectral.RankOne Functor.LaxMonoidal

noncomputable section

namespace SatakeTheory.MainEquivalence

section Deformations

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_underlyingSSet_qcohMonoidal
  preadditive_hoQCoh hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh
  pretriangulated_hoQCoh preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftLeftColours
  commShiftRightColours isTriangulatedLeftColours isTriangulatedRightColours commShiftPullback
  isTriangulated_pullbackColourMap RK1.hasShift_hoSheaves

/-- The classes of the inverse images of point values. -/
theorem toSkeleton_pointValues {k : Type u} [Field k] [CharZero k]
    {X : Over (Spec (CommRingCat.of k))} {Z O : Prestack k} {A : Type*} [Category* A]
    (V : A ⥤ sheafColours Z) (g : O ⟶ localSystems X Z) (U : A) :
    toSkeleton ((LanglandsSpectral.colourPullback
      (prod.map g (𝟙 (tuplesDeRham X PUnit.{u + 1})))).obj
        ((ColourProduct.pointValues X V).obj U)) =
      pullbackClass (prod.map g (entryPoint X PUnit.unit) ≫ universalMap X Z)
        (toSkeleton (V.obj U)) := by
  refine (Tori.toSkeleton_colourPullback _ _).trans
    ((congrArg _ (Tori.toSkeleton_colourPullback _ _)).trans
      ((pullbackClass_pullbackClass _ _ _).trans ?_))
  refine congrArg (fun f => pullbackClass f _) ?_
  have h := restrictToTuple_entryValue X Z PUnit.unit.{u + 1}
  refine (congrArg (prod.map g (𝟙 (tuplesDeRham X PUnit.{u + 1})) ≫ ·) h).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ((prod.map_map _ _ _ _).trans ?_)))
  rw [Category.comp_id, Category.id_comp]

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] {BG : Prestack k}
  {η : classifyingPoints k Hd ⟶ BG.obj}

/-- **Central cocharacters and classes on the curve** of degree two deform the identity of the local
systems. -/
theorem exists_centralDeformation (hη : IsClassifyingStack k Hd η)
    {V : FDComod.{u, u} k Hd ⥤ ColoursQCoh hm BG}
    (hV : ∀ U, IsRepresentationClass η (SatakeTheory.degreeZero U) (toSkeleton (V.obj U)))
    {ζ : Hd →ₐc[k] AddMonoidAlgebra k ℤ} (hζ : IsCentralCocharacter ζ)
    {ℓ : ColoursQCoh hm (point k)}
    (i : ℓ ≅ (hoToColours hm (point k)).obj ((LanglandsSpectral.unitSheaf (point k))⟦(2 : ℤ)⟧))
    (s : 𝟙_ (ColoursQCoh hm (tuplesDeRham X PUnit.{u + 1})) ⟶
      (pullbackColourMap hm (toPoint _)).obj ℓ) :
    ∃ (O : Prestack k) (P : SplitThickening hm O) (f : O ⟶ localSystems X BG)
      (κ : (pullbackColourMap hm f ⋙ pullbackColourMap hm P.incl).obj
        ((pullbackColourMap hm (toPoint _)).obj ℓ) ⟶ P.triangle.degree), IsIso κ ∧
      (pullbackColourMap hm f ⋙ pullbackColourMap hm P.incl).IsEquivalence ∧
        ∀ (n : ℤ) (U : FDComod.{u, u} k Hd), HasWeight ζ n U →
          ∀ M : ColoursQCoh hm (prod (localSystems X BG) (tuplesDeRham X PUnit.{u + 1})),
            M = (ColourProduct.pointValues X V).obj U →
              P.GivesClassOver f κ _ (n • ((ρ_ M).inv ≫ M ◁ constantClass _ s)) := by
  have := isIso_entryPoint X
  let L : hoFunctor.obj (QCoh (point k) : SSet.{u + 1}) :=
    (LanglandsSpectral.unitSheaf (point k))⟦(2 : ℤ)⟧
  obtain ⟨e', he'⟩ := (colourClass_bijective hm (L := L)).2
    (s ≫ (pullbackColourMap hm (toPoint _)).map i.hom)
  let e := RK1.pointClassPullback (inv (entryPoint X PUnit.unit)) e'
  have he : RK1.pointClassPullback (entryPoint X PUnit.unit) e = e' := by
    rw [RK1.pointClassPullback_comp, IsIso.hom_inv_id, RK1.pointClassPullback_id]
  obtain ⟨B, ηB, -, hB, -⟩ :=
    exists_classifyingStack_point k (AddMonoidAlgebra k ℤ) (isEquivalence_toAnimated k)
  obtain ⟨o, α, ho, hα, hα'⟩ := exists_centralTwist hB hη hζ
  obtain ⟨O, D, d, φ, hφ, hl⟩ := exists_pointFamily hm (X := X) hB ho (Iso.refl L) e
  obtain ⟨f, hf, hfe⟩ := exists_twistedIdentity D hα hφ
  obtain ⟨E, hE⟩ := exists_weightClass hB
  have hp : (pullbackColourMap hm f ⋙ pullbackColourMap hm (pointThickening D _).incl).obj
      (colourFromPoint hm (localSystems X BG) L) =
        colourFromPoint hm (pointThickening D (localSystems X BG)).closed L :=
    (congrArg _ (colourPullback_constantColour f _)).trans (colourPullback_constantColour _ _)
  have hW : (pullbackColourMap hm f ⋙ pullbackColourMap hm
      (pointThickening D (localSystems X BG)).incl).IsEquivalence := by
    let i := (pointThickening D (localSystems X BG)).incl
    have : (pullbackColourMap hm (i ≫ f)).IsEquivalence := Tori.isEquivalence_colourPullback hfe
    exact Functor.isEquivalence_of_iso (pullbackColourMapComp hm i f).symm
  refine ⟨_, pointThickening D _, f, (pullbackColourMap hm f ⋙ pullbackColourMap hm _).map
    ((pullbackColourMap hm (toPoint _)).map i.hom) ≫ eqToHom hp ≫ (pointDegree d _).hom,
      inferInstance, hW, fun n U hU M hM => ?_⟩
  refine (SplitThickening.givesClassOver_comp_whiskerLeft _ _).1 ?_
  rw [Preadditive.zsmul_comp, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
    ← constantClass_comp, ← he']
  let q := prod.map (prod.fst O (localSystems X BG)) (entryPoint X PUnit.unit.{u + 1})
  refine givesClassOver_of_power (χ := (pullbackClass (q ≫ φ)).comp E) ?_ ?_
  · have h := (hl _ (hE 1)).pullback (v₂ := prod.fst _ _ ≫ prod.fst O (localSystems X BG))
      (prod.snd _ _) q (entryPoint X PUnit.unit) (prod.map_fst _ _) (prod.map_snd _ _)
    rwa [he, pullbackClass_pullbackClass] at h
  · subst hM
    refine (toSkeleton_pointValues V f U).trans
      ((pullbackClass_twist hf (hα' n U hU _ (hV U) _ (hE n)) _).trans ?_)
    exact congrArg (_ * ·) (toSkeleton_pointValues V (prod.snd _ _) U).symm

section

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {O Y Z : Prestack k} {P : SplitThickening hm O}
  {f : O ⟶ Z} {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  [TensorCat.IsSemisimple (FDComod.{u, u} k Hd)]

/-- The weights of a central cocharacter give the classes of all representations. -/
theorem SplitThickening.givesClassOver_of_hasWeight {ζ : Hd →ₐc[k] AddMonoidAlgebra k ℤ}
    (hζ : IsCentralCocharacter ζ) {w : NaturalDerivation (𝟭 (FDComod.{u, u} k Hd)) (𝟙_ _)}
    (hw : ∀ n U, HasWeight ζ n U → w.app U = n • (ρ_ U).inv)
    {F : FDComod.{u, u} k Hd ⥤ ColoursQCoh hm (prod Z Y)} [hF : F.Monoidal]
    [hF' : F.Additive]
    {t T : ColoursQCoh hm Z} (r : t ≅ T) {s : 𝟙_ _ ⟶ (pullbackColourMap hm (prod.fst Z Y)).obj t}
    {κ : (pullbackColourMap hm f ⋙ pullbackColourMap hm P.incl).obj t ⟶ P.triangle.degree}
    (h : ∀ n U, HasWeight ζ n U →
      P.GivesClassOver f κ Y (n • ((ρ_ (F.obj U)).inv ≫ F.obj U ◁ s)))
    {γ : F.obj (𝟙_ _) ⟶ (pullbackColourMap hm (prod.fst Z Y)).obj T}
    (hγ : ε F ≫ γ = s ≫ (pullbackColourMap hm (prod.fst _ _)).map r.hom) (U : FDComod.{u, u} k Hd) :
    P.GivesClassOver f ((pullbackColourMap hm f ⋙ pullbackColourMap hm P.incl).map r.inv ≫ κ) Y
      (withCoefficients F (w.app U) γ) := by
  have := fun B A => P.isIso_projectionMap_prod Y B A
  refine givesClass_of_simple (W := F) (θ := fun U => withCoefficients F (w.app U) γ) ?_ ?_ U
  · intro U U' g
    have h₁ := map_comp_withCoefficients F g (w.app U') γ
    have h₂ := withCoefficients_comp_whiskerRight F (w.app U) γ g
    have h₃ := w.naturality g
    dsimp only [Functor.id_map] at h₃
    rwa [h₃, ← h₂] at h₁
  · intro U hU
    obtain ⟨n, hn⟩ := exists_weightSpace_eq_top hζ U
    have hU : HasWeight ζ n U :=
      fun v => (hn ▸ Submodule.mem_top : v ∈ FDComod.weightSpace ζ U n)
    have h₁ : withCoefficients F (w.app U) γ = (n • ((ρ_ (F.obj U)).inv ≫ F.obj U ◁ s)) ≫
        F.obj U ◁ (pullbackColourMap hm (prod.fst _ _)).map r.hom := by
      rw [hw n U hU, Preadditive.zsmul_comp, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
        ← hγ]
      exact withCoefficients_zsmul_rightUnitor_inv F n γ
    refine (congrArg (GivesClass _ _ _ _) h₁).mpr
      ((SplitThickening.givesClassOver_comp_whiskerLeft r.hom _).2 ?_)
    rw [← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]
    exact h n U hU

end

/-- **Central cocharacters and classes on the curve** of degree two give operators. -/
theorem exists_continuesDerivation_of_constantClass [TensorCat.IsSemisimple (FDComod.{u, u} k Hd)]
    (hη : IsClassifyingStack k Hd η) {V : FDComod.{u, u} k Hd ⥤ ColoursQCoh hm BG} [V.Monoidal]
    [V.Additive]
    (hV : ∀ U, IsRepresentationClass η (SatakeTheory.degreeZero U) (toSkeleton (V.obj U)))
    {ζ : Hd →ₐc[k] AddMonoidAlgebra k ℤ} (hζ : IsCentralCocharacter ζ)
    {w : NaturalDerivation (𝟭 (FDComod.{u, u} k Hd)) (𝟙_ _)}
    (hw : ∀ n U, HasWeight ζ n U → w.app U = n • (ρ_ U).inv) {ℓ : ColoursQCoh hm (point k)}
    (i : ℓ ≅ (hoToColours hm (point k)).obj ((LanglandsSpectral.unitSheaf (point k))⟦(2 : ℤ)⟧))
    {s : 𝟙_ (ColoursQCoh hm (tuplesDeRham X PUnit.{u + 1})) ⟶
      (pullbackColourMap hm (toPoint _)).obj ℓ} {T : ColoursQCoh hm (localSystems X BG)}
    {γ : (ColourProduct.pointValues X V).obj (𝟙_ _) ⟶
      (LanglandsSpectral.colourPullback (forgetTuple X BG PUnit)).obj T}
    (r : (pullbackColourMap hm (toPoint _)).obj ℓ ≅ T)
    (hr : ε (ColourProduct.pointValues X V) ≫ γ = constantClass (localSystems X BG) s ≫
      (pullbackColourMap hm (prod.fst _ _)).map r.hom)
    (M : ColoursQCoh hm (localSystems X BG)) : ∃ b : M ⟶ M ⊗ T, ContinuesDerivation V w γ b := by
  obtain ⟨O, P, f, κ, hκ, hW, key⟩ := exists_centralDeformation hη hV hζ i s
  have : (V ⋙ pullbackColourMap hm (restrictToTuple X BG PUnit ≫
    entryValue X BG PUnit.unit)).Additive := inferInstance
  exact P.exists_continuesDerivation (f := f)
    (κ := (pullbackColourMap hm f ⋙ pullbackColourMap hm P.incl).map r.inv ≫ κ)
    (P.givesClassOver_of_hasWeight (hF := (inferInstance :
      (ColourProduct.pointValues X V).Monoidal)) (hF' := this) hζ hw r
        (fun n U hU => key n U hU _ rfl) hr) M

end Deformations

attribute [local instance] additiveColours

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)] {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}

/-- **Operators of central cocharacters**: the derivation of representations by the weights of a
central cocharacter and the Gysin map at a point of the curve continue to all sheaves on the local
systems. -/
theorem exists_continuesDerivation_cocharacter (hGd : HopfAlgebra.IsReductive k Hd)
    (hη : IsClassifyingStack k Hd η) {V : FDComod.{u, u} k Hd ⥤ sheafColours BG} [V.Monoidal]
    [V.Additive]
    (hV : ∀ U, IsRepresentationClass η (SatakeTheory.degreeZero U) (toSkeleton (V.obj U)))
    {z : point k ⟶ tuplesDeRham X PUnit.{u + 1}}
    {G : sheafColours (tuplesDeRham X PUnit.{u + 1})} {ℓ : sheafColours (point k)} {τ : 𝟙_ _ ⟶ G}
    {χ : G ⟶ (constantColour _).obj ℓ} (i : Nonempty (ℓ ≅ (toColours _).obj
      ((hoObj (structureSheaf (point k)) :
        StableHomotopy (isStableCategory_qcoh (point k)))⟦(2 : ℤ)⟧))) (hz : IsPointClass z τ χ)
    {ζ : Hd →ₐc[k] AddMonoidAlgebra k ℤ} (hζ : IsCentralCocharacter ζ)
    {w : NaturalDerivation (𝟭 (FDComod.{u, u} k Hd)) (𝟙_ _)}
    (hw : ∀ n U, HasWeight ζ n U → w.app U = n • (ρ_ U).inv) :
    ∃ γ : (ColourProduct.pointValues X V).obj (𝟙_ _) ⟶
        (LanglandsSpectral.colourPullback (forgetTuple X BG PUnit)).obj
          (pointCoefficients z ℓ ((ColourProduct.pointValues X V).obj (𝟙_ _))),
      IsPointGysin z τ χ γ ∧ ∀ M : sheafColours (localSystems X BG),
        ∃ b : M ⟶ M ⊗ _, ContinuesDerivation V w γ b := by
  have := quasicategory_dgAlgebra k
  have : TensorCat.IsSemisimple (FDComod.{u, u} k Hd) :=
    ⟨fun N => (hGd.isActSemisimple N).isSemisimpleObject⟩
  let hm := isCoCartesianFamily_moduleFamilyProj k
  have : @Functor.Additive _ _ _ _ _ (preadditiveColours hm BG) V := by
    rw [← additiveColours_eq BG]
    infer_instance
  obtain ⟨γ, hγ⟩ := hz.exists_isPointGysin ((ColourProduct.pointValues X V).obj (𝟙_ _))
  let u := Functor.Monoidal.εIso (ColourProduct.pointValues X V)
  let r : (constantColour _).obj ℓ ≅
      pointCoefficients z ℓ ((ColourProduct.pointValues X V).obj (𝟙_ _)) :=
    (λ_ _).symm ≪≫ whiskerRightIso
      (Functor.Monoidal.εIso (LanglandsSpectral.colourPullback (pointSection _ z)) ≪≫
        (LanglandsSpectral.colourPullback (pointSection _ z)).mapIso u) _
  refine ⟨γ, hγ, exists_continuesDerivation_of_constantClass (hm := hm) (s := τ ≫ χ) hη hV hζ hw
    i.some r ((hγ.comp_section hz u.hom).trans ?_)⟩
  obtain ⟨p, hp⟩ := pullbackSquare_hom_app hm (toPoint_ext
    (prod.fst (localSystems X BG) (tuplesDeRham X PUnit.{u + 1}) ≫ toPoint _)
      (prod.snd _ _ ≫ toPoint _)) ℓ
  rw [constantClass, hp, Category.assoc, Category.assoc, Category.assoc]
  rfl

end SatakeTheory.MainEquivalence

end
