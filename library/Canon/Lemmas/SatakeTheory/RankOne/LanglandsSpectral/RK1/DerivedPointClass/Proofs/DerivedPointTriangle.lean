import Canon.Bridge.Proofs.DerivedGeometry.BaseChange.AffineConservative
import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.PointTriangle
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.DerivedPointClass.Proofs.SheafOrthogonal

/-!
# The triangle on the unit of a derived point

Let `O` be an affine prestack over the point whose pushforward of the structure sheaf is the sum
of the unit and its shift by one, with an initial dg point over a semifree algebra, and let
`q : P ⟶ O` be the slice under a point over the ground field.  Then `P` is the point, `q` is an
affine left fibration and the cofibre of `𝟙 ⟶ q_* 𝟙` is `q_*` of the shift by two of the unit.

## Main results

* `LanglandsSpectral.RankOne.isEquivalence_points_pointSlice`
* `LanglandsSpectral.RankOne.isAffineMorphism_pointSlice_toBase`
* `LanglandsSpectral.RankOne.reflectsIsomorphisms_affinePushforward`
* `LanglandsSpectral.RankOne.exists_unitTriangle_derivedPoint`
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Simplicial MonoidalCategory
  Opposite SSet InfinityCat InfinityCat.Operators InfinityFoundations CommDGAlgCat
open LanglandsSpectral.RankOne
open InfinityCat.SymmetricMonoidalInfinityCategory DerivedGeometry
  SatakeTheory.RankOne.DerivedGeometry DerivedGeometry.Prestack
  SatakeTheory.RankOne.DerivedGeometry.Prestack

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RankOne

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k]

omit [CharZero k] in
/-- The slice under a point over a strongly initial algebra is the point. -/
theorem isEquivalence_points_pointSlice (Y : Prestack k) (z : Y.points _⦋0⦌)
    (hz : IsStronglyInitial (Y.proj.app _ z)) :
    InfinityCat.IsEquivalence (Hom.points (pointSlice.toBase Y z ≫ toPoint Y)) := by
  have := animatedAlgebras.quasicategory k
  have := pointSlice.quasicategory_base Y
  refine SSet.leftFibrations.isEquivalence_of_isStronglyInitial (pointSlice Y z).2
    (MorphismProperty.id_mem SSet.leftHornInclusions.{u + 1}.rlp _) _
        ((Category.comp_id _).trans rfl)
    (b := pointSlice.identityPoint Y z) (HomInitial.isStronglyInitial_identity z) ?_
  convert hz using 1
  exact congrArg (Y.proj.app _) (pointSlice.toBase_identityPoint Y z)

omit [CharZero k] in
/-- The slice under a point of a prestack with a strongly initial point is affine over it. -/
theorem isAffineMorphism_pointSlice_toBase (Y : Prestack k) (z : Y.points _⦋0⦌)
    (hY : ∃ y : Y.points _⦋0⦌, IsStronglyInitial y) :
    IsAffineMorphism (Hom.points (pointSlice.toBase Y z)) := by
  have := animatedAlgebras.quasicategory k
  have := pointSlice.quasicategory_base Y
  exact isAffineMorphism_of_isStronglyInitial (animatedAlgebras.hasPushouts k) _ (q := Y.proj) Y.2
    (by rw [Hom.points_proj]; exact (pointSlice Y z).2)
    ⟨_, HomInitial.isStronglyInitial_identity z⟩ hY

variable [Quasicategory (DGAlgebra k)] (hm : IsCoCartesianFamily (moduleFamilyProj k))

/-- The right adjoint of pullback along an affine left fibration reflects isomorphisms. -/
theorem reflectsIsomorphisms_affinePushforward {Y Z : Prestack k} (q : Y ⟶ Z)
    (hql : leftFibrations (Hom.points q)) (ha : IsAffineMorphism (Hom.points q))
    {Γ : Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hm Y)) ⥤
      Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hm Z))}
    (adj : pullbackColourMap hm q ⊣ Γ) : Γ.ReflectsIsomorphisms := by
  have hT := isEquivalence_toAnimated (k := k)
  have hqd := leftFibrations_dgPointsMap q hql
  have had := isAffineMorphism_dgPointsMap q hql hT ha
  obtain ⟨G, adjG, -⟩ := exists_affinePushforward q hqd had
    (underlyingQCat (qcohMonoidal hm Z)).property (underlyingQCat (qcohMonoidal hm Y)).property
  exact reflectsIsomorphisms_rightAdjoint_colourFunctor (Y := qcohMonoidal hm Z)
    (X₂ := qcohMonoidal hm Y) (isSymMonFunctor_pullback hm q) adjG
    (isConservative_affinePushforward q hqd had adjG) adj

end SatakeTheory.RankOne.LanglandsSpectral.RankOne

namespace SatakeTheory.RankOne.LanglandsSpectral.RankOne

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k)) (O : Prestack k)
  [HasShift (hoFunctor.obj (underlyingSSet (qcohMonoidal hm O))) ℤ]
  [HasZeroObject (hoFunctor.obj (underlyingSSet (qcohMonoidal hm O)))]
  [Preadditive (hoFunctor.obj (underlyingSSet (qcohMonoidal hm O)))]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj (underlyingSSet (qcohMonoidal hm O))) n).Additive]
  [Pretriangulated (hoFunctor.obj (underlyingSSet (qcohMonoidal hm O)))]
  [Preadditive (Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hm O)))]
  [HasShift (Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hm O))) ℤ]
  [HasZeroObject (Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hm O)))]
  [∀ n : ℤ,
    (shiftFunctor (Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hm O))) n).Additive]
  [Pretriangulated (Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hm O)))]
  (LO : hoFunctor.obj (underlyingSSet (qcohMonoidal hm O)) ⥤
    Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hm O)))
  [LO.CommShift ℤ] [LO.IsTriangulated] (hLO : LO = underlyingToColours (qcohMonoidal hm O))
  (φ : SuspensionIso (underlyingSSet (qcohMonoidal hm O))
    (shiftFunctor (hoFunctor.obj (underlyingSSet (qcohMonoidal hm O))) (1 : ℤ)))
  (hd : ∀ T : Triangle (hoFunctor.obj (underlyingSSet (qcohMonoidal hm O))),
    T ∈ distTriang _ ↔ IsCofiberTriangle φ T)
  {z : O.points _⦋0⦌} (hz : IsStronglyInitial (O.proj.app _ z))

include hLO φ hd hz in
/-- **The triangle on the unit of a derived point.** -/
theorem exists_unitTriangle_derivedPoint (haff : IsAffineMorphism O.proj)
    (hO : UnitPushforwardSplits hm O) {c : (dgPoints O : SSet.{u + 1}) _⦋0⦌}
    (hc : IsStronglyInitial c) {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hR : (dgPoints.algebra O).app _ c = algebraVertex R)
    [HasShift (Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hm (pointSlice O z)))) ℤ]
    [(pullbackColourMap hm (pointSlice.toBase O z)).CommShift ℤ]
    {S : Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hm (pointSlice O z))) ⥤
      Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hm O))}
    (adj : pullbackColourMap hm (pointSlice.toBase O z) ⊣ S) :
    ∃ T : UnitTriangle adj, Nonempty (T.degree ≅ (𝟙_ _)⟦(2 : ℤ)⟧) := by
  have := animatedAlgebras.quasicategory k
  have hT := isEquivalence_toAnimated (k := k)
  let pt := Prestack.point k
  let K := groundSemifree k
  let c₁ : (dgPoints pt : SSet.{u + 1}) _⦋0⦌ :=
    ⟨((toAnimated k).app _ (algebraVertex K), algebraVertex K), rfl⟩
  have hc₁ : IsStronglyInitial c₁ := isStronglyInitial_dgPoint_of_point hT pt
    (hT.isStronglyInitial_app (isStronglyInitial_groundSemifree k))
  have hstP : IsStableCategory (underlyingSSet (qcohMonoidal hm pt)) := isStableCategory_qcoh pt
  have := hstP.quasicategory
  have hstO : IsStableCategory (underlyingSSet (qcohMonoidal hm O)) := isStableCategory_qcoh O
  have := hstO.quasicategory
  have := (isStableCategory_qcoh (pointSlice O z)).quasicategory
  have hcoP : SSet.IsCocomplete.{u} (underlyingSSet (qcohMonoidal hm pt)) := isCocomplete_qcoh pt
  obtain ⟨_, _, _, _, _, φP, -, hdP⟩ :=
    exists_isTriangulated_hoFunctor (underlyingSSet (qcohMonoidal hm pt)) hstP
  obtain ⟨_, _, _, _, _, _, _, LP, _, hLP, _, -, -, -, -⟩ :=
    exists_triangulated_monoidal_of_cocomplete hcoP
      (fun _ hT => preservesColimitsInEachVariable_qcoh_of_field hm pt hT)
      hstP.exists_zero φP hdP
  let Q := pullbackColourMap hm (toPoint O)
  obtain ⟨_, hQt, -⟩ := exists_isTriangulated_colourMap.{u} (C := qcohMonoidal hm pt)
    (D := qcohMonoidal hm O) LP hLP LO hLO (isSymMonFunctor_pullback hm (toPoint O)) φP hdP φ hd
    hstP.exists_zero hstO.exists_zero hcoP (preservesSmallColimits_underlyingPullback_field _)
  have : Q.IsTriangulated := hQt
  obtain ⟨Γ, adjP, -⟩ := exists_affineProjection hm (toPoint O) O.2 haff
  -- the composite is an equivalence
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hm' := hm.1
  have := hm'.1
  have : Quasicategory (moduleFamily k) := SSet.quasicategory_of_innerFibration (moduleFamilyProj k)
  have hQI : (Q ⋙ pullbackColourMap hm (pointSlice.toBase O z)).IsEquivalence := by
    let q := pointSlice.toBase O z
    have he : InfinityCat.IsEquivalence (underlyingPullback (q ≫ toPoint O)) :=
      isEquivalence_underlyingPullback_of_isEquivalence _ (isEquivalence_points_pointSlice O z hz)
    rw [underlyingPullback_comp] at he
    have := isEquivalence_hoFunctor_map he
    let F := (hoFunctor.map (underlyingPullback (toPoint O))).toFunctor
    let G := (hoFunctor.map (underlyingPullback q)).toFunctor
    have hFG : (F ⋙ G).IsEquivalence := by
      convert this using 1
      rw [hoFunctor.map_comp]
      rfl
    let L₀ := underlyingToColours (qcohMonoidal hm pt)
    let L₁ := underlyingToColours (qcohMonoidal hm (pointSlice O z))
    have : L₀.IsEquivalence := isEquivalence_underlyingToColours _
    have hL₁ : L₁.IsEquivalence := isEquivalence_underlyingToColours _
    let i : L₀ ⋙ Q ⋙ pullbackColourMap hm q ≅ (F ⋙ G) ⋙ L₁ :=
      Functor.isoWhiskerRight (underlyingToColoursIso (C := qcohMonoidal hm pt)
          (D := qcohMonoidal hm O) (isSymMonFunctor_pullback hm (toPoint O)))
          (pullbackColourMap hm q) ≪≫
        Functor.isoWhiskerLeft F (underlyingToColoursIso (C := qcohMonoidal hm O)
          (D := qcohMonoidal hm (pointSlice O z)) (isSymMonFunctor_pullback hm q))
    have : (L₀ ⋙ Q ⋙ pullbackColourMap hm q).IsEquivalence :=
      @Functor.isEquivalence_of_iso _ _ _ _ _ _ i.symm
        (@Functor.isEquivalence_trans _ _ _ _ _ _ (F ⋙ G) L₁ hFG hL₁)
    exact Functor.isEquivalence_of_comp_left L₀ (Q ⋙ pullbackColourMap hm q)
  have : IsIso ((adjP.comp adj).unit.app (𝟙_ _)) := inferInstance
  -- the splitting
  obtain ⟨v, y, ι, hv, hy, ⟨hι⟩⟩ := hO adjP
  obtain ⟨iy⟩ := (isShift_iff φP hstP 1 v y).1 hy
  obtain ⟨iv⟩ := nonempty_objColour_iso_unit hv
  let i : colourAt (qcohMonoidal hm pt) y ≅
      (𝟙_ (Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hm pt))))⟦(1 : ℤ)⟧ :=
    eqToIso (congrArg (fun F => F.obj (hoObj y)) hLP.symm) ≪≫ (LP.mapIso iy).symm ≪≫
      (LP.commShiftIso (1 : ℤ)).app _ ≪≫ (shiftFunctor _ (1 : ℤ)).mapIso
        (eqToIso (congrArg (fun F => F.obj (hoObj v)) hLP) ≪≫ iv)
  have hsplit : ∃ ι : (𝟙_ _)⟦(1 : ℤ)⟧ ⟶ Γ.obj (𝟙_ _),
      Nonempty (IsColimit (BinaryCofan.mk (adjP.homEquiv _ _ (Functor.OplaxMonoidal.η Q)) ι)) := by
    refine ⟨i.inv ≫ ι, ?_⟩
    rw [adjP.homEquiv_unit]
    exact ⟨BinaryCofan.isColimitCompRightIso _ i.inv hι⟩
  have : Γ.ReflectsIsomorphisms := reflectsIsomorphisms_affinePushforward hm _ O.2 haff adjP
  have hdet : ∀ Z, IsZero (Γ.obj Z) → IsZero Z := fun Z hZ => by
    let := adjP.right_adjoint_additive
    have : IsIso (Γ.map (0 : Z ⟶ Z)) := ⟨0, hZ.eq_of_src _ _, hZ.eq_of_src _ _⟩
    have : IsIso (0 : Z ⟶ Z) := isIso_of_reflects_iso _ Γ
    exact (IsZero.iff_id_eq_zero Z).2
      ((IsIso.hom_inv_id (0 : Z ⟶ Z)).symm.trans zero_comp)
  -- orthogonality
  let := adjP.rightAdjointCommShift ℤ
  have := adjP.right_adjoint_additive
  have hvan : ∀ (W : Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hm O))) (m : ℤ),
      Nonempty (Γ.obj W ≅ (𝟙_ _)⟦m⟧) → ∀ n : ℤ, n ≠ m → ∀ f : (𝟙_ _)⟦n⟧ ⟶ W, f = 0 := by
    rintro W m ⟨j⟩ n hn f
    let i : Q.obj ((𝟙_ _)⟦n⟧) ≅ (𝟙_ _)⟦n⟧ := (Q.commShiftIso n).app _ ≪≫
      (shiftFunctor _ n).mapIso (Functor.Monoidal.εIso Q).symm
    rw [← cancel_epi i.hom, comp_zero]
    refine (adjP.homEquiv _ _).injective ?_
    rw [adjP.homEquiv_unit _ _ 0, Γ.map_zero, comp_zero, ← cancel_mono j.hom, zero_comp]
    exact eq_zero_of_hom_unit_shift_shift LP hLP φP hc₁ rfl
      (homogeneousCycles_groundSemifree_le (by omega)) _
  refine exists_unitTriangle_of_retraction adjP adj hsplit hdet fun Z Z' ⟨j⟩ ⟨j'⟩ f => ?_
  have h : ∀ (W : Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hm O))) (a b m : ℤ)
      (_ : Γ.obj W ≅ (𝟙_ _)⟦a⟧) (_ : a + b = m), Nonempty (Γ.obj (W⟦b⟧) ≅ (𝟙_ _)⟦m⟧) :=
    fun W a b m e hm' => ⟨(Γ.commShiftIso b).app W ≪≫ (shiftFunctor _ b).mapIso e ≪≫
      (shiftFunctorAdd' _ a b m hm').symm.app _⟩
  have h₁ := h Z 2 (-2) 0 (j ≪≫ (shiftFunctorAdd' _ (1 : ℤ) 1 2 (by norm_num)).symm.app _)
    (by norm_num)
  have h₂ := h Z' 1 (-2) (-1) j' (by norm_num)
  refine (shiftFunctor _ (-2 : ℤ)).map_injective ?_
  rw [Functor.map_zero]
  exact eq_zero_of_forall_hom_unit_shift LO hLO φ hc hR (fun n hn => hvan _ 0 h₁ n hn.ne)
    (fun n hn => hvan _ (-1) h₂ n (by omega)) _

end SatakeTheory.RankOne.LanglandsSpectral.RankOne

end
