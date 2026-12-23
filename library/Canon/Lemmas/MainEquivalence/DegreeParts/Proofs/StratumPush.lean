import Canon.Lemmas.MainEquivalence.DegreeParts.KeptSquares
import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.SpreadWeights
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.CocontinuousAdjunction
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.SpreadPushforward
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.StratumCounits

/-!
# Pushforward along maps of classifying stacks, over tuples of points

Let `q : W ⟶ V` be a map of classifying stacks of connected reductive groups.  Pushforward of
sheaves along `W_{X^ι} ⟶ V_{X^ι}` exists, preserves coproducts and commutes with restriction to the
tuples of distinct points indexed by a quotient of `ι`: sheaves on `W_{X^ι}` are extensions of
retracts of pushforwards of sheaves on local systems, for which base change is known.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main results

* `MainEquivalence.hasPerfectFibres_tuples`, `MainEquivalence.hasPerfectFibres_of_isAffineMorphism`:
  maps with perfect fibres.
* `MainEquivalence.hasCocontinuousPush_spreadMap`: pushforward.
* `MainEquivalence.keepsCounits_spreadMap_stratum`: restriction to a stratum.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated MonoidalCategory Opposite
  AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.ClassicalPrestack
  InfinityCat InfinityCat.Operators LanglandsStatement LanglandsSpectral LanglandsSpectral.RankOne
  LanglandsTheory.Kashiwara SatakeTheory.Tori SatakeTheory.CoarseFunctor

noncomputable section

namespace MainEquivalence

section Triangulated

variable {𝓒 𝓓 𝓒' 𝓓' : Type*} [Category* 𝓒] [Category* 𝓓] [Category* 𝓒'] [Category* 𝓓']
  [HasShift 𝓒 ℤ] [HasZeroObject 𝓒] [Preadditive 𝓒] [∀ n : ℤ, (shiftFunctor 𝓒 n).Additive]
  [Pretriangulated 𝓒]
  [HasShift 𝓓 ℤ] [HasZeroObject 𝓓] [Preadditive 𝓓] [∀ n : ℤ, (shiftFunctor 𝓓 n).Additive]
  [Pretriangulated 𝓓]
  [HasShift 𝓒' ℤ] [HasZeroObject 𝓒'] [Preadditive 𝓒'] [∀ n : ℤ, (shiftFunctor 𝓒' n).Additive]
  [Pretriangulated 𝓒']
  [HasShift 𝓓' ℤ] [HasZeroObject 𝓓'] [Preadditive 𝓓'] [∀ n : ℤ, (shiftFunctor 𝓓' n).Additive]
  [Pretriangulated 𝓓']
  {F : 𝓒 ⥤ 𝓓} [F.CommShift ℤ] [F.IsTriangulated] [F.IsLeftAdjoint]
  {F' : 𝓒' ⥤ 𝓓'} [F'.CommShift ℤ] [F'.IsTriangulated] [F'.IsLeftAdjoint]
  {s : 𝓒 ⥤ 𝓒'} [s.CommShift ℤ] [s.IsTriangulated] {t : 𝓓 ⥤ 𝓓'} [t.CommShift ℤ] [t.IsTriangulated]
  (θ : F ⋙ t ≅ s ⋙ F')

/-- **Squares that keep the couniversal arrows** to all shifts of two objects of a triangle keep
those to the third. -/
theorem keepsCouniversal_of_distinguished {T : Triangle 𝓓} (hT : T ∈ distTriang 𝓓)
    (h₁ : ∀ n : ℤ, KeepsCounits θ (T.obj₁⟦n⟧)) (h₃ : ∀ n : ℤ, KeepsCounits θ (T.obj₃⟦n⟧)) (n : ℤ) :
    KeepsCounits θ (T.obj₂⟦n⟧) := by
  let adj := Adjunction.ofIsLeftAdjoint F
  let adj' := Adjunction.ofIsLeftAdjoint F'
  let := adj.rightAdjointCommShift ℤ
  have := adj.commShift_of_leftAdjoint ℤ
  have := adj.isTriangulated_rightAdjoint
  let := adj'.rightAdjointCommShift ℤ
  have := adj'.commShift_of_leftAdjoint ℤ
  have := adj'.isTriangulated_rightAdjoint
  let β := (mateEquiv adj adj' (.mk _ _ _ _ θ.inv)).natTrans
  exact (keepsCouniversal_iff_isIso_mate adj adj' θ _).2
    (β.shiftInvertible.ext_of_isTriangulatedClosed₂ _ hT
      (fun n => (keepsCouniversal_iff_isIso_mate adj adj' θ _).1 (h₁ n))
      (fun n => (keepsCouniversal_iff_isIso_mate adj adj' θ _).1 (h₃ n)) n)

end Triangulated

section Fibres

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

/-- **Maps from the product of a perfect stack with the tuples** over the tuples have perfect
fibres, when the spread prestack has affine paths. -/
theorem isAffineMorphism_fibreToProd_tuples {L V : Prestack k} (ι : Type u)
    (h : IsAffineMorphism (SSet.VerticalPath.ends
      (mappingFibration (incidenceDeRham X ι) (targetOverTuples X V ι)).hom))
    {g : prod L (tuplesDeRham X ι) ⟶ spreadPrestack X V ι}
    (hg : g ≫ spreadProj X V ι = prod.snd L (tuplesDeRham X ι))
    {U : Prestack k} (u : U ⟶ spreadPrestack X V ι) :
    IsAffineMorphism (Hom.points (fibreToProd (prod.fst L (tuplesDeRham X ι)) u g)) := by
  have := animatedAlgebras.quasicategory k
  exact isAffineMorphism_pathFibreProduct_overDiscrete
    (M := mappingFibration (incidenceDeRham X ι) (targetOverTuples X V ι))
    (L := L.obj) (U := U.obj) (u := u.hom)
    (r := Over.homMk g.hom.left (congrArg Hom.points hg))
    (isDiscreteLeftFibration_nerveElements _ _) (tuplesDeRham X ι).property
    (mappingFibration.leftFibrations_hom
      (MorphismProperty.pullback_snd (P := SSet.leftHornInclusions.rlp) _ _ V.property))
    L.property U.property h

variable [CharZero k]

/-- **Affine morphisms have perfect fibres.** -/
theorem hasPerfectFibres_of_isAffineMorphism {Y W : Prestack k} {f : Y ⟶ W}
    (ha : IsAffineMorphism (Hom.points f)) : HasPerfectFibres f := fun A a ⟨_, hy⟩ => by
  have := animatedAlgebras.quasicategory k
  exact qcoh_perfect_of_isAffineMorphism_pathReplacement (fibreProduct.fst a f)
    ((isAffineMorphism_pathReplacement_iff _).2 ((isAffineMorphism_points_of_dgPointsMap _
      ((isAffineMorphism_pathReplacement_iff f).2 ha)).of_isPullback_over
        (pathReplacement.leftFibrations_points f) W.property
          (by rw [Hom.points_proj a]; exact A.property) (isPullback_points_toPathReplacement a f)))
    (isPerfectArtinStack_of_isStronglyInitial hy)

variable [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {V L : Prestack k} {η : classifyingPoints k H ⟶ V.obj}

/-- **Maps over the tuples from a product with a perfect stack** to the spread prestack of a
classifying stack have perfect fibres. -/
theorem hasPerfectFibres_tuples (hη : IsClassifyingStack k H η) (hL : IsPerfectArtinStack L)
    {ι : Type u} [Finite ι] [Nonempty ι] {g : prod L (tuplesDeRham X ι) ⟶ spreadPrestack X V ι}
    (hg : g ≫ spreadProj X V ι = prod.snd L (tuplesDeRham X ι)) : HasPerfectFibres g :=
  qcoh_perfect_fibres_of_affine _ _ hL fun _ u _ => isAffineMorphism_fibreToProd_tuples X ι
    (isAffineMorphism_ends_spread X V ι hη.2.1 (hasAffineDiagonal_of_isClassifyingStack hη)
      isAffineMorphism_partInclusion_nilArrows_animated
      (restricts_ι_of_isNilpotent_mul_animated fun _ _ hv _ hx a _ hP hPa _ hW hw =>
        isAffineMorphism_partInclusion_of_isStronglyInitial hv hx a hP hPa hW hw)) hg u

end Fibres

section Squares

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) {W V : Prestack k} (q : W ⟶ V)
  {ι κ : Type u} {φ : ι → κ}

/-- The square of a map of targets and a stratum. -/
theorem stratum_spreadMap (φ : ι → κ) :
    (distinctSpreadInclusion X W κ ≫ spreadDiagonal X W φ) ≫ spreadMap X q ι =
      distinctSpreadMap X q κ ≫ distinctSpreadInclusion X V κ ≫ spreadDiagonal X V φ := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (spreadDiagonal_spreadMap X q φ)).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (distinctSpreadMap_inclusion X q κ)).symm.trans (Category.assoc _ _ _))

/-- **The strata are base changes** along maps of targets. -/
theorem isPullback_stratum_spreadMap (hφ : Function.Surjective φ) :
    IsPullback (distinctSpreadMap X q κ).hom.left
      (distinctSpreadInclusion X W κ ≫ spreadDiagonal X W φ).hom.left
      (distinctSpreadInclusion X V κ ≫ spreadDiagonal X V φ).hom.left
      (spreadMap X q ι).hom.left := by
  have h := isPullback_distinct_surjective X (B := W) hφ
  have h₁ : (spreadMap X q ι).hom.left ≫ (spreadProj X V ι).hom.left =
    (spreadProj X W ι).hom.left := congrArg Hom.points (spreadMap_proj X q ι)
  have h₂ : (distinctSpreadMap X q κ).hom.left ≫ (distinctSpreadProj X V κ).hom.left =
    (distinctSpreadProj X W κ).hom.left := congrArg Hom.points (distinctSpreadMap_proj X q κ)
  rw [← h₁, ← h₂] at h
  exact .of_right h (congrArg Hom.points (stratum_spreadMap X q φ)).symm
    (isPullback_distinct_surjective X (B := V) hφ)

omit V in
variable (W) in
/-- The strata are left fibrations. -/
theorem leftFibrations_stratum (hφ : Function.Surjective φ) : SSet.leftFibrations
    (distinctSpreadInclusion X W κ ≫ spreadDiagonal X W φ).hom.left :=
  MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp)
    (isPullback_distinct_surjective X (B := W) hφ) (MorphismProperty.comp_mem
      SSet.leftHornInclusions.{u + 1}.rlp _ _
        (leftFibrations_fullSubcomplex_ι _ distinctPoints_closed)
          (isDiscreteLeftFibration_tuplesDiagonal X _).leftFibrations)

end Squares

variable {k : Type u} [Field k] [CharZero k] {B D D₀ T : Prestack k} {J K : Type u} {f : J → K}
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom]
  [Finite J] (hB : IsDerivedStack B.obj) (hI : SplitsInvariants B)
  [(sheafPullback (spreadProj X B J)).IsLeftAdjoint] {σ : T ⟶ spreadPrestack X B J}
  (hσ : HasPerfectFibres σ) (hq : HasPerfectFibres (σ ≫ spreadProj X B J))
  {s : tuplesDeRham X J ⟶ T} (hs : s ≫ σ ≫ spreadProj X B J = 𝟙 _)
  {p : spreadPrestack X B J ⟶ D} {p₀ : distinctSpread X B K ⟶ D₀} {t : D₀ ⟶ D}
  (ht : SSet.leftFibrations t.hom.left)
  (hY : IsPullback p₀.hom.left (distinctSpreadInclusion X B K ≫ spreadDiagonal X B f).hom.left
    t.hom.left p.hom.left)
  (e : sheafPullback p ⋙ sheafPullback (distinctSpreadInclusion X B K ≫ spreadDiagonal X B f) =
    sheafPullback t ⋙ sheafPullback p₀)
  (hp : HasPerfectFibres (σ ≫ p)) [(sheafPullback p).IsLeftAdjoint]
  [(sheafPullback p₀).IsLeftAdjoint]

include hB hI hσ hq hs ht hY hp in
/-- **Pushforward from the spread prestack commutes with restriction to a stratum**, if it does for
pushforwards of sheaves of local systems. -/
theorem keepsCouniversal_spread_of_strata (V : qcohHo.obj (op (spreadPrestack X B J))) :
    KeepsCounits (eqToIso e) V := by
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  let : ∀ T : Prestack k, HasShift (qcohHo.obj (op T)) ℤ := fun T => hasShift_hoQCoh hm T
  let : ∀ T : Prestack k, Preadditive (qcohHo.obj (op T)) := fun T => preadditive_hoQCoh hm T
  have : ∀ T : Prestack k, HasZeroObject (qcohHo.obj (op T)) := fun T => hasZeroObject_hoQCoh hm T
  have : ∀ (T : Prestack k) (n : ℤ), (shiftFunctor (qcohHo.obj (op T)) n).Additive :=
    fun T => additive_shift_hoQCoh hm T
  let : ∀ T : Prestack k, Pretriangulated (qcohHo.obj (op T)) :=
    fun T => pretriangulated_hoQCoh hm T
  have h : ∀ {Y Z : Prestack k} (f : Y ⟶ Z), ∃ _ : (sheafPullback f).CommShift ℤ,
    (sheafPullback f).IsTriangulated := fun f => exists_isTriangulated_hoQCoh hm f
  choose _ _ using @h
  have : Finite (Setoid J) := .of_injective (fun r : Setoid J => r.r)
    fun _ _ h => Setoid.ext fun i j => iff_of_eq (congrFun₂ h i j)
  let adj := Adjunction.ofIsLeftAdjoint (sheafPullback p)
  let adj' := Adjunction.ofIsLeftAdjoint (sheafPullback p₀)
  have key : ∀ n : ℤ, KeepsCounits (eqToIso e) (V⟦n⟧) := by
    refine induction_strata (spreadProj X B J ≫ tuplesToPower X J)
      (fun T => ⟨suspensionHoQCoh hm T, fun _ => Iff.rfl⟩) cutOut_constantOn constantOn_sup
      (Set.eq_univ_of_forall fun _ {_ _} hij => congrArg _ hij)
      (P := fun V => ∀ n : ℤ, KeepsCounits (eqToIso e) (V⟦n⟧))
      (fun _ hT h₁ h₃ => keepsCouniversal_of_distinguished (eqToIso e) hT h₁ h₃)
      (fun r V hV hV' n => ?_) V
    obtain ⟨W, L, v, ⟨ρ⟩, hv⟩ := exists_retract_pushforward hB hI hσ hq hs hV hV'
    obtain ⟨_, v', hv'⟩ := exists_couniversal_of_equivalence
      ((sheafPullback σ).commShiftIso (-n)) ((shiftFunctorCompIsoId _ n (-n) (by simp)).app W) hv
    exact .of_retract adj adj' (ρ.map (shiftFunctor _ n)) (keepsCouniversal_of_pushforward ht hY
      (ObjectProperty.hom_ext _ (Over.OverMorphism.ext hY.w)) hσ hp _ v' hv')
  exact .of_retract adj adj' (.ofIso ((shiftFunctorZero _ ℤ).app V).symm) (key 0)

section Classifying

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom] {W V : Prestack k} {G H : Type u}
  [CommRing G] [HopfAlgebra k G] [ConnectedSpace (PrimeSpectrum G)] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {η : classifyingPoints k G ⟶ W.obj}
  (hη : IsClassifyingStack k G η) (hG : HopfAlgebra.IsReductive k G)
  (hW : IsPerfectArtinStack (localSystems X W)) {η' : classifyingPoints k H ⟶ V.obj}
  (hη' : IsClassifyingStack k H η') (hH : HopfAlgebra.IsReductive k H)
  (hV : IsPerfectArtinStack (localSystems X V)) (q : W ⟶ V) {ι κ : Type u} [Finite ι] [Nonempty ι]

include hη hG hW hη' hH hV in
/-- **Pushforward of sheaves on spread prestacks** along a map of classifying stacks preserves
coproducts. -/
theorem hasCocontinuousPush_spreadMap [SSet.Quasicategory (DGAlgebra k)]
    (hm : IsCoCartesianFamily (moduleFamilyProj k)) : HasCocontinuousPush hm (spreadMap X q ι) := by
  have := Fintype.ofFinite ι
  refine .of_comp_spreadProj hη' hH hV ?_
  rw [spreadMap_proj]
  exact exists_pushforward_spread hη hG hW

include hη hG hW hη' hH hV in
/-- **Pushforward of sheaves on spread prestacks** along a map of classifying stacks commutes with
restriction to a stratum. -/
theorem keepsCounits_spreadMap_stratum {φ : ι → κ} (hφ : Function.Surjective φ)
    [(sheafPullback (distinctSpreadMap X q κ)).IsLeftAdjoint]
    (b : qcohHo.obj (op (spreadPrestack X W ι))) :
    KeepsCounits (eqToIso (sheafPullback_square (stratum_spreadMap X q φ))) b := by
  have := Fintype.ofFinite ι
  have : Algebra.Smooth k G := hG.1
  have : Algebra.FiniteType k G := inferInstance
  have : Algebra.Smooth k H := hH.1
  have : Algebra.FiniteType k H := inferInstance
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨-, w, -⟩ := LanglandsTheory.exists_trivialLocalSystem X η
  obtain ⟨_, ⟨a⟩⟩ := exists_pushforward_spreadProj (X := X) (J := ι) hη hG hm
  have : (sheafPullback (spreadProj X W ι)).IsLeftAdjoint :=
    a.homotopyCategoryAdjunction.isLeftAdjoint
  obtain ⟨_, ⟨a'⟩, -⟩ :=
    (hasCocontinuousPush_spreadMap hη hG hW hη' hH hV q (ι := ι) hm).exists_rightAdjoint
  have : (sheafPullback (spreadMap X q ι)).IsLeftAdjoint := a'.isLeftAdjoint
  refine keepsCouniversal_spread_of_strata hη.2.1 (splitsInvariants_classifyingStack hG hη)
    (hasPerfectFibres_restrictToTuple X hη hW ι)
    (hasPerfectFibres_restrictToTuple_spreadProj X hW ι) (s := prod.lift (toPoint _ ≫ w) (𝟙 _)) ?_
    (leftFibrations_stratum X V hφ) (isPullback_stratum_spreadMap X q hφ) _
      (hasPerfectFibres_tuples X hη' hW ?_) b
  · rw [restrictToTuple_comp_spreadProj]
    exact prod.lift_snd _ _
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (spreadMap_proj X q ι)).trans
      (restrictToTuple_comp_spreadProj X W ι))

end Classifying

end MainEquivalence
