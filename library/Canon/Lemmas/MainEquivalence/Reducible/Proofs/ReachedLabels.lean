import Canon.Lemmas.MainEquivalence.CompactValues.Proofs.FrameTelescopes
import Canon.Lemmas.MainEquivalence.CompactValues.Proofs.ReachedFrames
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.ProductOperators
import Canon.Lemmas.MainEquivalence.Doubled.Proofs.ImageSheaves
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.LocalSystemPoints
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.ResolvedDiagrams
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ConstantFamilies
import Canon.Lemmas.MainEquivalence.Reducible.ReachedTelescopes

/-!
# The sheaf of a closed point is reached from products of labels

Let `F` be an exact functor of the sheaves on the local systems that keeps sums, and `P` a compact
object.  All maps from `P` to the value of `F` at the sheaf of a local system are sums of maps
through values at products of labels: of values at a point `x`, and of integrals over the curve of
one value with a crystal.

## Main results

* `SatakeTheory.MainEquivalence.reachedObjects_of_rlp`: families over a prestack that is trivially
  fibred over the point.
* `SatakeTheory.MainEquivalence.reachedObjects_isLabelProduct`: the theorem.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial InfinityCat DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsTheory LanglandsSpectral Limits Pretriangulated
  DerivedGeometry.Prestack HopfAlgebra SatakeTheory.CoarseFunctor SatakeTheory.Tori
  Triangulated.CompactThick _root_.MainEquivalence MonoidalCategory

open SSet (hoObj)

namespace SatakeTheory.MainEquivalence

attribute [local instance] DivisionRing.toRatAlgebra additiveColours

/-- A prestack that is trivially fibred over the point has a point. -/
theorem nonempty_hom_of_rlp {k : Type u} [CommRing k] {T : Prestack k}
    (hT : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp T.proj) : Nonempty (point k ⟶ T) := by
  have := hT (initial.to (animatedAlgebras k : SSet.{u + 1}))
    (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq (initial.to _) (initial.to (animatedAlgebras k : SSet.{u + 1})) T.proj (𝟙 _) :=
    ⟨initial.hom_ext _ _⟩
  exact ⟨ObjectProperty.homMk (Over.homMk sq.lift sq.fac_right)⟩

/-- **Inverse images for a product with a constant factor.** -/
theorem nonempty_adjunction_prod_of_rlp {k : Type u} [Field k] [CharZero k] {Y T W : Prestack k}
    (hT : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp T.proj) {ρ : W ⟶ Prestack.prod Y T}
    {r : W ⟶ Y} (hρ : ρ ≫ prod.fst Y T = r) {R : _} (a : inverseImage r ⊣ R) :
    Nonempty (inverseImage ρ ⊣ R ⋙ inverseImage (prod.fst Y T)) := by
  have := quasicategory_dgAlgebra k
  have : SSet.InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  let Φ := inverseImage (prod.fst Y T)
  have : Φ.IsEquivalence := (isPointwiseEquivalence_of_rlp (MorphismProperty.of_isPullback
    (IsPullback.of_hasPullback Y.proj T.proj).flip hT)).isEquivalence_qcohHo_map
  have h : Φ ⋙ inverseImage ρ = inverseImage r := hoPull_comp hρ
  exact ⟨(Φ.asEquivalence.symm.toAdjunction.comp a).ofNatIsoLeft
    (Functor.isoWhiskerLeft _ (eqToIso h.symm) ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight Φ.asEquivalence.counitIso _ ≪≫ Functor.leftUnitor _)⟩

/-- The functors between the two categories of sheaves are inverse. -/
theorem nonempty_toSheafColours_ofSheafColours_iso {k : Type u} [Field k] [CharZero k]
    {Y : Prestack k} (A : sheafColours Y) :
    Nonempty ((toSheafColours Y).obj ((ofSheafColours Y).obj A) ≅ A) := by
  have := quasicategory_qcoh Y
  have := InfinityCat.Operators.isEquivalence_underlyingToColours (LanglandsSpectral.sheafTensor Y)
  have : (toSheafColours Y).IsEquivalence := this
  exact ⟨(toSheafColours Y).asEquivalence.counitIso.app A⟩

/-- The inverse image along a retraction and a section. -/
theorem inverseImage_comp_eq_id {k : Type u} [Field k] [CharZero k] {Y Z : Prestack k} {i : Y ⟶ Z}
    {p : Z ⟶ Y} (hi : i ≫ p = 𝟙 Y) : inverseImage p ⋙ inverseImage i = 𝟭 _ := by
  rw [hoPull_comp hi, hoPull, Prestack.underlyingPullback_id]
  exact congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_id _)

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)] {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {f : Over.mk (nerveMap (localSystemAlgebras X Hd) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
    (localSystems X BG).obj}
  {A : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k)))}
  {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [HasCoproducts.{u} D]

/-- **The telescope of the frames** with a constant family. -/
theorem exists_labelTelescope_of_rlp (x : point k ⟶ schemeDeRham X)
    (hGd : HopfAlgebra.IsReductive k Hd) (hη : IsClassifyingStack k Hd η) {n : ℕ} {C : Type u}
    [CommRing C] [HopfAlgebra k C] {u : Fin n → Fin n → C} (hu : IsGeneralLinear (k := k) u)
    {φ : C →ₐc[k] Hd} (hφ : Function.Surjective φ) {L : Prestack k}
    {ηL : classifyingPoints k C ⟶ L.obj} (hηL : IsClassifyingStack k C ηL) {g : BG ⟶ L}
    (hg : IsInducedClassifyingMap φ η ηL g) {G : _} (hG : IsRealisation η G) {W W' : FDComod k Hd}
    (b : Module.Basis (Fin n) k W) (hb : ∀ i j, FDComod.coeff W b i j = φ (u i j))
    (p : ExactPairing W W') {T : Prestack k} {σ : T ⟶ localSystems X BG}
    (hT : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp T.proj)
    {x₀ : (dgPoints T : SSet.{u + 1}) _⦋0⦌} (hx₀ : IsStronglyInitial x₀)
    [HasCoproducts.{u}
      (StableHomotopy (isStableCategory_qcoh (Prestack.prod (localSystems X BG) T)))]
    {C₁ : sheafColours (Prestack.prod (localSystems X BG) T)}
    {θ : (colourPullback (familyValue (prod.fst _ _))).obj (hG.sheaves.obj W) ⊗
      (colourPullback (familyValue (prod.snd _ _ ≫ σ))).obj (hG.sheaves.obj W') ⟶
        (colourPullback (prod.fst _ (schemeDeRham X))).obj C₁}
    (hθ : (colourPullback (prod.fst _ (schemeDeRham X))).IsUniversalArrowTo θ) {R : _}
    (a : inverseImage (fibreProduct.fst (localSystemsMap X g) (σ ≫ localSystemsMap X g)) ⊣ R) :
    Nonempty (LabelTelescope.{u} (insertLabel x θ) (ofSheafColours _)
      ((R ⋙ inverseImage (prod.fst _ T)).obj (unitObject _))) := by
  have ⟨a'⟩ := nonempty_adjunction_prod_of_rlp hT (prod.lift_fst
    (fibreProduct.fst (localSystemsMap X g) (σ ≫ localSystemsMap X g)) (fibreProduct.snd _ _)) a
  exact (exists_labelTelescope x hGd hu hφ hηL hη hg σ hx₀ b hb p hG hθ rfl a').nonempty

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- The restriction of an inverse image of products of labels. -/
theorem isLabelProduct_inverseImage [IsProper X.hom] {x : point k ⟶ schemeDeRham X} {𝒱 : Type*}
    [Category* 𝒱] {V : 𝒱 ⥤ sheafColours BG} {T : Prestack k}
    {i : localSystems X BG ⟶ Prestack.prod (localSystems X BG) T}
    (hi : i ≫ prod.fst (localSystems X BG) T = 𝟙 _) {M : _}
    (hM : ((IsLabelProduct x V).map (colourPullback (prod.fst _ T))) M) :
    IsLabelProduct x V ((toColours _).obj ((inverseImage i).obj ((ofSheafColours _).obj M))) := by
  obtain ⟨N, hN, ⟨e⟩⟩ := hM
  obtain ⟨q⟩ := nonempty_ofSheafColours_comp_inverseImage i
  obtain ⟨c⟩ := nonempty_toSheafColours_ofSheafColours_iso ((colourPullback i).obj M)
  exact (IsLabelProduct x V).prop_of_iso (eqToIso (colourPullback_obj_eq_self hi N).symm ≪≫
    (colourPullback i).mapIso e ≪≫ c.symm ≪≫ (toColours _).mapIso (q.app M).symm) hN

omit [IsAlgClosed k] in
/-- **Constant families are reached from products of labels**, given the telescope. -/
theorem reachedObjects_of_labelTelescope {x : point k ⟶ schemeDeRham X} {𝒱 𝒟 : Type*}
    [Category* 𝒱] [Category* 𝒟] [MonoidalCategory 𝒟] {V : 𝒱 ⥤ sheafColours BG}
    {F : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤ D} [F.CommShift ℤ]
    [F.IsTriangulated] [∀ J : Type u, PreservesColimitsOfShape (Discrete J) F] {P : D}
    (hP : factorsFiniteSums.{u} D P) {T : Prestack k}
    (hT : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp T.proj)
    [HasCoproducts.{u}
      (StableHomotopy (isStableCategory_qcoh (Prestack.prod (localSystems X BG) T)))]
    {Ψ : 𝒟 ⥤ sheafColours (Prestack.prod (localSystems X BG) T)} [Ψ.OplaxMonoidal] {J : 𝒟}
    {C : sheafColours (Prestack.prod (localSystems X BG) T)} {ι : Ψ.obj J ⟶ C}
    {Z : StableHomotopy (isStableCategory_qcoh (localSystems X BG))}
    (t : LabelTelescope.{u} ι (ofSheafColours _) ((inverseImage (prod.fst _ T)).obj Z))
    (hC : ∀ n K, ((IsLabelProduct x V).map (colourPullback (prod.fst _ T)))
      ((labelProducts Ψ C n).obj K)) :
    reachedObjects (fun N => IsLabelProduct x V ((toColours _).obj N)) F P Z := by
  have ⟨s⟩ := nonempty_hom_of_rlp hT
  let i := prod.lift (𝟙 (localSystems X BG)) (toPoint _ ≫ s)
  have hi : i ≫ prod.fst (localSystems X BG) T = 𝟙 _ := prod.lift_fst _ _
  have ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u}
    (hC := isStableCategory_qcoh (Prestack.prod (localSystems X BG) T))
    (hD := isStableCategory_qcoh (localSystems X BG))
    (preservesSmallColimits_underlyingPullback_field i)
  have (J : Type u) : PreservesColimitsOfShape (Discrete J) (inverseImage i) :=
    preservesCoproducts_hoFunctor_underlyingPullback i J
  have ht := t.reachedObjects_map (I := inverseImage i) (H' := F)
    (S' := fun N => IsLabelProduct x V ((toColours _).obj N))
    (fun m hm M => @isIso_nsmul_id k _ _ _ (_) m hm M) hP fun m K =>
      isLabelProduct_inverseImage hi (hC m K)
  exact (reachedObjects _ F P).prop_of_iso
    (eqToIso (congrArg (fun J => J.obj Z) (inverseImage_comp_eq_id hi))) ht

/-- **Constant families are reached from products of labels.** -/
theorem reachedObjects_of_rlp (x : point k ⟶ schemeDeRham X)
    (hGd : HopfAlgebra.IsReductive k Hd) (hη : IsClassifyingStack k Hd η)
    {V : FDComod.{u, u} k Hd ⥤ sheafColours BG}
    (hV : ∀ U, IsRepresentationClass η (SatakeTheory.degreeZero U) (toSkeleton (V.obj U)))
    {F : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤ D} [F.CommShift ℤ]
    [F.IsTriangulated] [∀ J : Type u, PreservesColimitsOfShape (Discrete J) F] {P : D}
    (hP : factorsFiniteSums.{u} D P) {T : Prestack k} {σ : T ⟶ localSystems X BG}
    (hσ : SSet.leftFibrations (Hom.points σ))
    (hT : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp T.proj)
    {x₀ : (dgPoints T : SSet.{u + 1}) _⦋0⦌} (hx₀ : IsStronglyInitial x₀) {B}
    (hxB : (dgPoints.algebra T).app _ x₀ = algebraVertex B)
    (hB : IsNoetherianRing B.1.zeroHomology) {Q} (adj : inverseImage σ ⊣ Q) :
    reachedObjects (fun N => IsLabelProduct x V ((toColours _).obj N)) F P
      (Q.obj (hoObj (structureSheaf T))) := by
  have ⟨n, C, _, _, u, hu, φ, hφ, L, ηL, hηL, g, hg, R, a, h⟩ :=
    exists_reachedObjects_frames hGd hη (F := F) hP hσ hx₀ hxB hB
      (fun N => IsLabelProduct x V ((toColours _).obj N)) adj
  have ⟨W, b, hb⟩ : ∃ (W : FDComod.{u, u} k Hd) (b : Module.Basis (Fin n) k W),
      ∀ i j, FDComod.coeff W b i j = φ (u i j) := ⟨_, _, coeff_ofMatrix hu.isComatrix.map⟩
  have ⟨W', ⟨p⟩⟩ : ∃ W', Nonempty (ExactPairing W W') :=
    have ⟨r⟩ := FDComod.nonempty_hasRightDual W
    ⟨r.rightDual, ⟨r.exact⟩⟩
  have ⟨G, hG⟩ := exists_isRealisation hη
  have ⟨C₁, θ, hθ⟩ := exists_isUniversalArrowTo_prodFst X
    ((colourPullback (familyValue (prod.fst (localSystems X BG) T))).obj (hG.sheaves.obj W) ⊗
      (colourPullback (familyValue (prod.snd (localSystems X BG) T ≫ σ))).obj (hG.sheaves.obj W'))
  have : HasCoproducts.{u}
      (StableHomotopy (isStableCategory_qcoh (Prestack.prod (localSystems X BG) T))) :=
    FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (isCocomplete_qcoh _)
  have ⟨t⟩ := exists_labelTelescope_of_rlp x hGd hη hu hφ hηL hg hG b hb p hT hx₀ hθ a
  have hV' (U) : Nonempty (hG.sheaves.obj U ≅ V.obj U) :=
    CategoryTheory.toSkeleton_eq_toSkeleton_iff.1
      (IsRepresentationClass.unique hη (hG.isRepresentationClass_sheaves U) (hV U))
  exact h (reachedObjects_of_labelTelescope hP hT t (prop_map_labelProducts hV' hT hθ))

/-- **The sheaf of a closed point is reached from products of labels.** -/
theorem reachedObjects_isLabelProduct (x : point k ⟶ schemeDeRham X)
    (hGd : HopfAlgebra.IsReductive k Hd) (hη : IsClassifyingStack k Hd η)
    {V : FDComod.{u, u} k Hd ⥤ sheafColours BG}
    (hV : ∀ U, IsRepresentationClass η (SatakeTheory.degreeZero U) (toSkeleton (V.obj U)))
    (hA : Function.Bijective (algebraMap k A.toBunPoint.algebra))
    {N : StableHomotopy (isStableCategory_qcoh (localSystems X BG))}
    (hN : IsPointSheaf (localSystems X BG) (localSystemPoint f A).pt N)
    {F : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤ D} [F.CommShift ℤ]
    [F.IsTriangulated] [∀ J : Type u, PreservesColimitsOfShape (Discrete J) F] {P : D}
    (hP : factorsFiniteSums.{u} D P) :
    reachedObjects (fun N' => IsLabelProduct x V ((toColours _).obj N')) F P N := by
  have := quasicategory_dgAlgebra k
  have : IsNoetherianRing A.toBunPoint.algebra :=
    isNoetherianRing_of_ringEquiv k (RingEquiv.ofBijective _ hA)
  have hz : IsStronglyInitial ((localSystems X BG).proj.app _ (localSystemPoint f A).pt) :=
    isStronglyInitial_proj_app hA (𝟙 (localSystems X BG))
  have hT := rlp_monomorphisms_pointSlice_proj _ _ hz
  obtain ⟨G, a, ⟨i⟩⟩ := hN
  obtain ⟨r, h⟩ := exists_isResolvedLift (D := nerveMap (localSystemAlgebras X Hd)) (Over.w f)
  obtain ⟨ε, hε⟩ := h.exists_edge ⟨A, trivial⟩
  obtain ⟨y, hy, hy'⟩ := exists_isStronglyInitial_pointSlice ε hε
  have hyB : (dgPoints.algebra _).app _ y =
      algebraVertex (resolvedObj k A.toBunPoint.algebra) := by
    refine Eq.trans ?_ (h.algebra_app ⟨A, trivial⟩)
    rw [← hy', ← dgPointsMap_algebra]
    rfl
  have hB : IsNoetherianRing (resolvedObj k A.toBunPoint.algebra).1.zeroHomology :=
    isNoetherianRing_of_ringEquiv A.toBunPoint.algebra
      (RingEquiv.ofBijective _ (bijective_resolvedZeroProj A.toBunPoint.algebra)).symm
  exact (reachedObjects _ F P).prop_of_iso i.symm (reachedObjects_of_rlp x hGd hη hV hP
    (pointSlice.leftFibrations_points _ _) hT hy hyB hB a)

end SatakeTheory.MainEquivalence

end
