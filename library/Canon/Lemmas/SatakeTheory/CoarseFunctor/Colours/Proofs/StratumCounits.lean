import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.CouniversalMates
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.ReductiveProjection
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Strata.Proofs.StrataConnective

/-!
# Pushforward to the tuples of points, stratum by stratum

Let `B` be the classifying stack of a connected reductive group and `p` the projection of the spread
prestack `B_{X^J}` to the tuples of points.  Pushforward along `p` commutes with restriction to the
tuples of distinct points indexed by a quotient of `J`.  There pushforward takes the invariants,
which are a direct summand.

Sheaves on the spread prestack are extensions of sheaves on the strata, and these are retracts of
pushforwards along the restriction of local systems, for which base change is known.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main results

* `SatakeTheory.CoarseFunctor.exists_retract_pushforward`: sheaves on one stratum.
* `SatakeTheory.CoarseFunctor.keepsCouniversal_stratum`: base change to a stratum.
* `SatakeTheory.CoarseFunctor.isSplitMono_counit_stratum`: counits split over the strata.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated MonoidalCategory Opposite
  AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.ClassicalPrestack
  InfinityCat InfinityCat.Operators LanglandsStatement LanglandsSpectral LanglandsSpectral.RankOne
  LanglandsTheory.Kashiwara SatakeTheory.Tori

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] {B : Prestack k} {J K : Type u} {f : J → K}

section

variable (X : Over (Spec (CommRingCat.of k))) (hf : Function.Surjective f)

include hf

/-- Restriction to a stratum is compatible with the projections. -/
theorem sheafPullback_stratum :
    sheafPullback (spreadProj X B J) ⋙ sheafPullback (distinctSpreadInclusion X B K ≫
      spreadDiagonal X B f) = sheafPullback (distinctInclusion X K ≫ tuplesDiagonal X f) ⋙
        sheafPullback (distinctSpreadProj X B K) :=
  sheafPullback_square (ObjectProperty.hom_ext _ (Over.OverMorphism.ext
    (isPullback_distinct_surjective X hf).w.symm))

end

variable {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom]
  [Finite J]

section

variable (hB : IsDerivedStack B.obj) (hI : SplitsInvariants B)
  [(sheafPullback (spreadProj X B J)).IsLeftAdjoint] {T : Prestack k}
  {σ : T ⟶ spreadPrestack X B J} (hσ : HasPerfectFibres σ)
  (hq : HasPerfectFibres (σ ≫ spreadProj X B J)) {s : tuplesDeRham X J ⟶ T}
  (hs : s ≫ σ ≫ spreadProj X B J = 𝟙 _)

include hB hI hσ hq hs

/-- **Sheaves on one stratum are retracts of pushforwards.** -/
theorem exists_retract_pushforward {r : Setoid J} {V : qcohHo.obj (op (spreadPrestack X B J))}
    (hV : AcyclicOver (spreadProj X B J ≫ tuplesToPower X J) (avoidingOn X J r) V)
    (hV' : ∀ s : Setoid J, r < s → IsZero ((restrictTo (spreadProj X B J ≫ tuplesToPower X J)
      (cutOut_constantOn s)).obj V)) :
    ∃ (W : qcohHo.obj (op (spreadPrestack X B J))) (L : qcohHo.obj (op T))
      (v : (sheafPullback σ).obj W ⟶ L), Nonempty (Retract V W) ∧
        ∀ Z, Function.Bijective fun f : Z ⟶ W => (sheafPullback σ).map f ≫ v := by
  have := quasicategory_dgAlgebra k
  let F := toSheafColours (spreadPrestack X B J)
  let F' := toSheafColours T
  have : F.IsEquivalence := isEquivalence_underlyingToColours _
  have : F'.IsEquivalence := isEquivalence_underlyingToColours _
  let κ : F ⋙ LanglandsSpectral.colourPullback σ ≅ sheafPullback σ ⋙ F' :=
    underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback _)
  obtain ⟨G, adj, h⟩ := exists_colourPullback_adjunction σ hσ
  obtain ⟨A, i, Y, u, hu⟩ := exists_isSplitMono_of_strata hB hI hσ hq hs adj
  have := hu r V hV hV'
  have := h Y (F.obj V)
  let Z := Y ⊗ (LanglandsSpectral.colourPullback σ).obj (F.obj V)
  let a := F.objObjPreimageIso (G.obj Z)
  let b := F'.objObjPreimageIso Z
  let ρ : Retract (F.obj V) (G.obj Z) :=
    { i := (λ_ _).inv ≫ i.hom ▷ F.obj V ≫ u ▷ F.obj V ≫ adj.projectionMapRight Y (F.obj V)
      r := inv (adj.projectionMapRight Y (F.obj V)) ≫ retraction (u ▷ F.obj V) ≫
        i.inv ▷ F.obj V ≫ (λ_ _).hom
      retract := by simp }
  let ρ' := ρ.trans (.ofIso a.symm)
  refine ⟨_, _, F'.preimage (κ.inv.app _ ≫ (LanglandsSpectral.colourPullback σ).map a.hom ≫
    adj.counit.app Z ≫ b.inv), ⟨F.preimage ρ'.i, F.preimage ρ'.r, F.map_injective (by simp)⟩,
      (couniversal_iff_of_equivalences κ _).1 fun N => ?_⟩
  refine Eq.mp (congrArg Function.Bijective (funext fun f => ?_)) (b.symm.homToEquiv.bijective.comp
    ((adj.homEquiv N Z).symm.bijective.comp a.homToEquiv.bijective))
  simp [adj.homEquiv_counit]

/-- Pushforward commutes with restriction to a stratum if sheaves on strata are retracts of
pushforwards. -/
theorem keepsCouniversal_of_strata (hf : Function.Surjective f)
    (V : qcohHo.obj (op (spreadPrestack X B J))) :
    KeepsCounits (eqToIso (sheafPullback_stratum (B := B) X hf)) V := by
  have := quasicategory_dgAlgebra k
  have : Finite K := .of_surjective f hf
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
  have := (isSplitEmbedding_distinctSpreadProj X hB hI K).isLeftAdjoint
  let adj := Adjunction.ofIsLeftAdjoint (sheafPullback (spreadProj X B J))
  let adj' := Adjunction.ofIsLeftAdjoint (sheafPullback (distinctSpreadProj X B K))
  let := adj.rightAdjointCommShift ℤ
  have := adj.commShift_of_leftAdjoint ℤ
  have := adj.isTriangulated_rightAdjoint
  let := adj'.rightAdjointCommShift ℤ
  have := adj'.commShift_of_leftAdjoint ℤ
  have := adj'.isTriangulated_rightAdjoint
  have : Finite (Setoid J) := .of_injective (fun r : Setoid J => r.r)
    fun _ _ h => Setoid.ext fun i j => iff_of_eq (congrFun₂ h i j)
  have hY := isPullback_distinct_surjective X (B := B) hf
  let β := (mateEquiv adj adj' (.mk _ _ _ _ (eqToIso (sheafPullback_stratum X hf)).inv)).natTrans
  have key : β.shiftInvertible V := by
    refine induction_strata (spreadProj X B J ≫ tuplesToPower X J)
      (fun T => ⟨suspensionHoQCoh hm T, fun _ => Iff.rfl⟩) cutOut_constantOn constantOn_sup
      (Set.eq_univ_of_forall fun _ {_ _} hij => congrArg _ hij) (P := β.shiftInvertible)
      (fun _ hT h₁ h₃ => β.shiftInvertible.ext_of_isTriangulatedClosed₂ _ hT h₁ h₃)
      (fun r V hV hV' n => ?_) V
    obtain ⟨W, L, v, ⟨ρ⟩, hv⟩ := exists_retract_pushforward hB hI hσ hq hs hV hV'
    obtain ⟨_, v', hv'⟩ := exists_couniversal_of_equivalence
      ((sheafPullback σ).commShiftIso (-n)) ((shiftFunctorCompIsoId _ n (-n) (by simp)).app W) hv
    refine (keepsCouniversal_iff_isIso_mate adj adj' _ _).1 (.of_retract adj adj'
      (ρ.map (shiftFunctor _ n)) (keepsCouniversal_of_pushforward ?_ hY
        (ObjectProperty.hom_ext _ (Over.OverMorphism.ext hY.w)) hσ hq _ v' hv'))
    exact MorphismProperty.comp_mem SSet.leftHornInclusions.{u + 1}.rlp _ _
      (leftFibrations_fullSubcomplex_ι _ distinctPoints_closed)
      (isDiscreteLeftFibration_tuplesDiagonal X _).leftFibrations
  exact (keepsCouniversal_iff_isIso_mate adj adj' _ _).2 ((NatTrans.isIso_app_iff_of_iso β
    ((CategoryTheory.shiftFunctorZero _ ℤ).app V)).1 (key 0))

end

variable [IsAlgClosed k] [Nonempty J] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {η : classifyingPoints k H ⟶ B.obj}
  (hη : IsClassifyingStack k H η) (hH : HopfAlgebra.IsReductive k H)
  (hL : IsPerfectArtinStack (localSystems X B)) (hf : Function.Surjective f)

include hη hH hL

/-- **Pushforward to the tuples of points commutes with restriction to a stratum.** -/
theorem keepsCouniversal_stratum (V : qcohHo.obj (op (spreadPrestack X B J))) :
    KeepsCounits (eqToIso (sheafPullback_stratum (B := B) X hf)) V := by
  have : Algebra.Smooth k H := hH.1
  have : Algebra.FiniteType k H := inferInstance
  have := quasicategory_dgAlgebra k
  obtain ⟨-, w, -⟩ := LanglandsTheory.exists_trivialLocalSystem X η
  obtain ⟨_, ⟨a⟩⟩ := exists_pushforward_spreadProj (X := X) (J := J) hη hH
    (isCoCartesianFamily_moduleFamilyProj k)
  have : (sheafPullback (spreadProj X B J)).IsLeftAdjoint :=
    a.homotopyCategoryAdjunction.isLeftAdjoint
  refine keepsCouniversal_of_strata hη.2.1 (splitsInvariants_classifyingStack hH hη)
    (hasPerfectFibres_restrictToTuple X hη hL J)
    (hasPerfectFibres_restrictToTuple_spreadProj X hL J) (s := prod.lift (toPoint _ ≫ w) (𝟙 _)) ?_
    hf V
  rw [restrictToTuple_comp_spreadProj]
  exact prod.lift_snd _ _

include hf in
/-- **Counits of pushforward split over the strata.** -/
theorem isSplitMono_counit_stratum {E : qcohHo.obj (op (tuplesDeRham X J))}
    {V : qcohHo.obj (op (spreadPrestack X B J))} (a : (sheafPullback (spreadProj X B J)).obj E ⟶ V)
    (ha : ∀ Z, Function.Bijective fun φ : Z ⟶ E => (sheafPullback (spreadProj X B J)).map φ ≫ a) :
    IsSplitMono ((sheafPullback (distinctSpreadInclusion X B K ≫ spreadDiagonal X B f)).map a) := by
  have : Algebra.Smooth k H := hH.1
  have : Algebra.FiniteType k H := inferInstance
  have : Finite K := .of_surjective f hf
  let t := distinctSpreadInclusion X B K ≫ spreadDiagonal X B f
  let e := eqToIso (sheafPullback_stratum (B := B) X hf)
  have : IsSplitMono (e.inv.app E ≫ (sheafPullback t).map a) :=
    (isSplitEmbedding_distinctSpreadProj X hη.2.1 (splitsInvariants_classifyingStack hH hη)
      K).isSplitMono _ (keepsCouniversal_stratum hη hH hL hf V a ha)
  have h : IsSplitMono ((sheafPullback t).map a) := by
    rw [← e.hom_inv_id_app_assoc _ ((sheafPullback t).map a)]
    infer_instance
  exact h

end SatakeTheory.CoarseFunctor

end
