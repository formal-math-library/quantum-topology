import Canon.Lemmas.FurtherTheory.InfinityCat.AdjointGeneration
import Canon.Lemmas.MainEquivalence.Action.GeneratorReduction
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.Edges
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Strata.Proofs.DiagonalParts
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.FaithfulPullback

/-!
# Sheaves near tuples of points, from the strata

Let `B_{X^ι}` be the spread prestack of a prestack `B` over the tuples of points of a curve `X`.
The tuples are stratified by which points coincide.  Suppose that over each stratum a sheaf `M` on
`B_{X^ι}` is built from products of crystals and values of sheaves on `B` at the points.  Then `M`
is built from such products, if the families of values on the strata are restrictions of those on
`B_{X^ι}`.

For a crystal `N` that lives on one stratum, the product of `M` and `N` does so, too, and such
sheaves are the values of an exact functor at their restrictions to the stratum.  All crystals are
extensions of such `N`.

## Main results

* `SatakeTheory.MainEquivalence.exists_stratumFunctor`: sheaves on one stratum.
* `SatakeTheory.MainEquivalence.induction_tuplesStrata`: crystals are extensions of those on strata.
* `SatakeTheory.MainEquivalence.prop_of_strata`: the theorem.
-/

universe u

open CategoryTheory Limits Opposite SSet AlgebraicGeometry InfinityCat DerivedGeometry
  DerivedGeometry.Prestack DerivedGeometry.ClassicalPrestack LanglandsStatement LanglandsSpectral
  LanglandsTheory.Kashiwara SatakeTheory.Tori SatakeTheory.CoarseFunctor

noncomputable section

namespace SatakeTheory.MainEquivalence

section Classes

variable {k : Type u} [Field k] [CharZero k] {Y D : Prestack k}

/-- The class of a sheaf tensored with a class. -/
theorem sheafClass_tensorClass (c : SheafClasses Y) (N : qcohHo.obj (op Y)) :
    sheafClass ((tensorClass c).obj N).as.as = sheafClass N.as.as * c := by
  obtain ⟨o, rfl⟩ := Quotient.exists_rep c
  obtain ⟨i⟩ := nonempty_toSheafColours_comp_tensorRight_iso o
  exact (CategoryTheory.toSkeleton_eq_toSkeleton_iff.2 ⟨(i.app N).symm⟩).trans
    (Skeleton.toSkeleton_tensorObj _ o)

/-- The class of a pullback tensored with a class. -/
theorem sheafClass_twist (p : Y ⟶ D) (c : SheafClasses Y) (N : qcohHo.obj (op D)) :
    sheafClass ((sheafPullback p ⋙ tensorClass c).obj N).as.as =
      pullbackClass p (sheafClass N.as.as) * c :=
  (sheafClass_tensorClass c _).trans (congrArg (· * c) (pullbackClass_sheafClass p _).symm)

/-- A sheaf that is zero on a locus stays so after pullback and tensoring. -/
theorem isZero_restrictTo_twist {W : ClassicalPrestack k} {S O : Set W.obj} (h : CutOut W S O)
    {p : Y ⟶ D} {t : D ⟶ deRham W} (c : SheafClasses Y) {N : qcohHo.obj (op D)}
    (hN : IsZero ((restrictTo t h).obj N)) :
    IsZero ((restrictTo (p ≫ t) h).obj ((sheafPullback p ⋙ tensorClass c).obj N)) := by
  obtain ⟨κ⟩ := nonempty_tensorClass_comp_sheafPullback_iso (subprestackMap Y
    (subprestack.preimage_closed h.deRhamSet_closed (p ≫ t))) c
  exact (isZero_tensorClass _ (isZero_restrictTo_sheafPullback h hN p)).of_iso (κ.app _)

/-- Tensoring with a class is exact. -/
theorem exists_isTriangulated_tensorClass (c : SheafClasses Y) :
    ∃ F : StableHomotopy (isStableCategory_qcoh Y) ⥤ StableHomotopy (isStableCategory_qcoh Y),
      F = tensorClass c ∧ (∃ _ : F.CommShift ℤ, F.IsTriangulated) ∧
        ∀ J : Type u, PreservesColimitsOfShape (Discrete J) F := by
  obtain ⟨T, hT, h⟩ := exists_tensorClass_eq_map c
  exact ⟨_, h.symm, StableHomotopy.exists_isTriangulated_map.{u, u + 1} hT,
    FurtherTheory.StableHomotopy.preservesCoproducts.{u, u + 1} (isCocomplete_qcoh Y) hT⟩

end Classes

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) {B : Prestack k}
  {ι : Type u} [Fintype ι]

/-- **Sheaves on one stratum** are the values of an exact functor at their restrictions to the
stratum. -/
theorem exists_stratumFunctor (B : Prestack k) [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom]
    [Nonempty ι] (r : Setoid ι) :
    ∃ Φ : StableHomotopy (isStableCategory_qcoh (distinctSpread X B (Quotient r))) ⥤
        StableHomotopy (isStableCategory_qcoh (spreadPrestack X B ι)),
      (∃ _ : Φ.CommShift ℤ, Φ.IsTriangulated) ∧
      (∀ J : Type u, PreservesColimitsOfShape (Discrete J) Φ) ∧
      ∀ V : qcohHo.obj (op (spreadPrestack X B ι)),
        AcyclicOver (spreadProj X B ι ≫ tuplesToPower X ι) (avoidingOn X ι r) V →
        (∀ s, r < s → IsZero ((restrictTo (spreadProj X B ι ≫ tuplesToPower X ι)
          (cutOut_constantOn s)).obj V)) →
        Nonempty (Φ.obj ((sheafPullback (distinctSpreadInclusion X B (Quotient r) ≫
          spreadDiagonal X B (Quotient.mk r))).obj V) ≅ V) := by
  have := Fintype.ofFinite (Quotient r)
  obtain ⟨_, _, _, _, _, _, -, _, -, -, hψ⟩ := exists_triangulated_qcohHo (k := k)
  obtain ⟨G, hG, adj, hR, hR'⟩ := exists_pushforward_distinct_preimage
    (spreadProj X B (Quotient r))
  let δ := spreadDiagonal X B (Quotient.mk r : ι → Quotient r)
  obtain ⟨l, hl, ⟨a⟩⟩ := exists_adjunction_spreadDiagonal X B
    (f := (Quotient.mk r : ι → Quotient r)) Quotient.mk_surjective
  have h := PresentableObj.preservesSmallColimits_comp hG hl
  obtain ⟨c, hc⟩ := StableHomotopy.exists_isTriangulated_map
    (hC := isStableCategory_qcoh (distinctSpread X B (Quotient r)))
    (hD := isStableCategory_qcoh (spreadPrestack X B ι)) h
  refine ⟨StableHomotopy.map _ _ (G ≫ l), ⟨c, hc⟩, fun J =>
    FurtherTheory.StableHomotopy.preservesCoproducts.{u, u + 1} (isCocomplete_qcoh _) h J,
    fun V hV hV' => ?_⟩
  let Z := (sheafPullback δ).obj V
  have h₁ : IsIso (adj.unit.app Z) :=
    @isIso_unit_of_eq_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ adj hR hR' _ _ Z
      fun K f hK => eq_zero_of_isZero_distinct X hψ (isZero_restrictTo_spreadDiagonal hV') hK f
  have h₂ := (a.isUniversalArrowTo_iff (N := V) (𝟙 _)).1 fun W => by
    obtain ⟨E, hE, e⟩ := exists_sheafPullback_spreadDiagonal_eq (X := X) B r
    have hb : Function.Bijective fun g : V ⟶ W => (sheafPullback δ).map g := by
      rw [e]
      exact (Functor.FullyFaithful.ofFullyFaithful E).homEquiv.bijective.comp
        (hV.bijective_map (cutOut_constantOn r) W)
    exact (congrArg Function.Bijective (funext fun g => (Category.id_comp _).symm)).mp hb
  let L := StableHomotopy.map (isStableCategory_qcoh (spreadPrestack X B (Quotient r)))
    (isStableCategory_qcoh (spreadPrestack X B ι)) l
  have e : (StableHomotopy.map (isStableCategory_qcoh _) (isStableCategory_qcoh _) (G ≫ l)).obj
      ((sheafPullback (distinctSpreadInclusion X B (Quotient r) ≫ δ)).obj V) =
        L.obj ((hoFunctor.map G).toFunctor.obj
          ((sheafPullback (distinctSpreadInclusion X B (Quotient r))).obj Z)) := by
    rw [sheafPullback_comp]
    rfl
  exact ⟨eqToIso e ≪≫ L.mapIso (asIso (adj.unit.app Z)).symm ≪≫ @asIso _ _ _ _ _ h₂⟩

variable {X} in
/-- **Induction over the strata** of the tuples of points: a property of crystals that passes to
extensions holds for all of them if it does for those that live on one stratum. -/
theorem induction_tuplesStrata [IsProper X.hom]
    {P : ObjectProperty (StableHomotopy (isStableCategory_qcoh (tuplesDeRham X ι)))}
    [P.IsTriangulatedClosed₂] [P.IsClosedUnderIsomorphisms]
    (hP : ∀ (r : Setoid ι) (N : qcohHo.obj (op (tuplesDeRham X ι))),
      AcyclicOver (tuplesToPower X ι) (avoidingOn X ι r) N →
      (∀ s, r < s → IsZero ((restrictTo (tuplesToPower X ι) (cutOut_constantOn s)).obj N)) → P N)
    (N) : P N := by
  let iH (T : Prestack k) : HasShift (qcohHo.obj (op T)) ℤ :=
    (inferInstance : HasShift (StableHomotopy (isStableCategory_qcoh T)) ℤ)
  let iP (T : Prestack k) : Preadditive (qcohHo.obj (op T)) :=
    (inferInstance : Preadditive (StableHomotopy (isStableCategory_qcoh T)))
  have iZ (T : Prestack k) : HasZeroObject (qcohHo.obj (op T)) :=
    (inferInstance : HasZeroObject (StableHomotopy (isStableCategory_qcoh T)))
  have iA (T : Prestack k) (n : ℤ) : (shiftFunctor (qcohHo.obj (op T)) n).Additive :=
    (inferInstance : (shiftFunctor (StableHomotopy (isStableCategory_qcoh T)) n).Additive)
  let iT (T : Prestack k) : Pretriangulated (qcohHo.obj (op T)) :=
    (inferInstance : Pretriangulated (StableHomotopy (isStableCategory_qcoh T)))
  have h {Y Z : Prestack k} (f : Y ⟶ Z) : ∃ _ : (sheafPullback f).CommShift ℤ,
      (sheafPullback f).IsTriangulated :=
    StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh Z)
      (hD := isStableCategory_qcoh Y) (preservesSmallColimits_underlyingPullback_field f)
  choose _ _ using @h
  have : Finite (Setoid ι) := .of_injective (fun r : Setoid ι => r.r)
    fun _ _ h => Setoid.ext fun i j => iff_of_eq (congrFun₂ h i j)
  exact induction_strata (tuplesToPower X ι)
    (fun T => ⟨suspensionShiftIso (isStableCategory_qcoh T), fun _ => Iff.rfl⟩) cutOut_constantOn
    constantOn_sup (Set.eq_univ_of_forall fun _ {_ _} hij => congrArg _ hij) (P := P)
    (fun D hD h₁ h₃ => P.ext_of_isTriangulatedClosed₂ D hD h₁ h₃) hP N

variable {X} in
/-- Crystals over the tuples of distinct points extend, up to isomorphism. -/
theorem exists_pullbackClass_eq [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
    (r : Setoid ι) (N : qcohHo.obj (op (distinctTuples X (Quotient r)))) :
    ∃ N' : qcohHo.obj (op (tuplesDeRham X ι)),
      pullbackClass (distinctInclusion X (Quotient r) ≫ tuplesDiagonal X (Quotient.mk r))
        (sheafClass N'.as.as) = sheafClass N.as.as := by
  obtain ⟨R, -, adj, hR, hR'⟩ := exists_pushforward_subprestackMap
    (Y := tuplesDeRham X (Quotient r)) distinctPoints_closed
    (isAffineMorphism_dgPointsMap_distinctInclusion X (Quotient r))
  have := @Adjunction.counit_isIso_of_R_fully_faithful _ _ _ _ _ _ adj hR hR'
  let i := asIso (adj.counit.app N)
  have h : tuplesDiagonal X (Quotient.mk r : ι → Quotient r) ≫ tuplesDiagonal X Quotient.out =
      𝟙 _ := by
    rw [← tuplesDiagonal_comp, show Quotient.mk r ∘ Quotient.out = id from funext Quotient.out_eq,
      tuplesDiagonal_id]
  refine ⟨(sheafPullback (tuplesDiagonal X Quotient.out)).obj ((hoFunctor.map R).toFunctor.obj N),
    (congrArg _ (pullbackClass_sheafClass (tuplesDiagonal X Quotient.out) _).symm).trans ?_⟩
  refine (pullbackClass_pullbackClass _ (tuplesDiagonal X Quotient.out) _).trans ?_
  rw [Category.assoc, h, Category.comp_id]
  exact (pullbackClass_sheafClass _ _).trans (sheafClass_eq_iff.2 ⟨i⟩)

/-- **Sheaves near tuples of points are built from values** if they are so on the strata. -/
theorem prop_of_strata [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom] [Nonempty ι]
    [∀ r : Setoid ι, DecidableEq (Quotient r)] [∀ r : Setoid ι, Fintype (Quotient r)]
    {S : Set (ι → SheafClasses B)} {S' : ∀ r : Setoid ι, Set (Quotient r → SheafClasses B)}
    (hS : ∀ r, ∀ v ∈ S' r, ∃ v' ∈ S, (fun c => ∏ i with Quotient.mk r i = c, v' i) = v)
    {M : StableHomotopy (isStableCategory_qcoh (spreadPrestack X B ι))}
    (hM : ∀ r : Setoid ι, ObjectProperty.localizingClosure.{u}
      (fun A : StableHomotopy (isStableCategory_qcoh (distinctSpread X B (Quotient r))) =>
        ∃ v ∈ S' r, ∃ N, A = (distinctFunctor X v).obj N)
      ((inverseImage (distinctSpreadInclusion X B (Quotient r) ≫
        spreadDiagonal X B (Quotient.mk r))).obj M))
    (𝒬 : ObjectProperty (StableHomotopy (isStableCategory_qcoh (spreadPrestack X B ι))))
    [𝒬.IsLocalizing.{u}] (h𝒬 : ∀ v ∈ S, ∀ N, 𝒬 ((spreadFunctor X v).obj N)) : 𝒬 M := by
  let p := spreadProj X B ι
  obtain ⟨P, hP, ⟨_, _⟩, -⟩ := exists_isTriangulated_sheafPullback p
  obtain ⟨E, hE, ⟨_, _⟩, -⟩ := exists_isTriangulated_tensorClass (sheafClass M.as.as)
  have key (N : qcohHo.obj (op (tuplesDeRham X ι))) : 𝒬 (E.obj (P.obj N)) := by
    refine induction_tuplesStrata (P := 𝒬.inverseImage (P ⋙ E)) (fun r N hN hN' => ?_) N
    obtain ⟨Φ, ⟨_, _⟩, _, hΦ⟩ := exists_stratumFunctor X B r
    let t := distinctSpreadInclusion X B (Quotient r) ≫ spreadDiagonal X B (Quotient.mk r)
    obtain ⟨Ψ, hΨ, ⟨_, _⟩, _⟩ :=
      exists_isTriangulated_tensorClass (pullbackClass (t ≫ p) (sheafClass N.as.as))
    have h₁ := hM r _ (𝒬.isLocalizing_inverseImage (Ψ ⋙ Φ)) ?_
    · obtain ⟨i⟩ := hΦ (E.obj (P.obj N))
        (hE ▸ hP ▸ acyclicOver_twist (cutOut_constantOn r) _ hN)
        fun s hs => hE ▸ hP ▸ isZero_restrictTo_twist _ _ (hN' s hs)
      obtain ⟨j⟩ : Nonempty ((sheafPullback t).obj (E.obj (P.obj N)) ≅
          Ψ.obj ((sheafPullback t).obj M)) := sheafClass_eq_iff.1 <| by
        refine (pullbackClass_sheafClass t _).symm.trans ?_
        rw [hE, hP, hΨ, sheafClass_tensorClass, sheafClass_tensorClass, map_mul, mul_comm]
        exact congrArg₂ (· * ·) (pullbackClass_sheafClass t _) ((congrArg (pullbackClass t)
          (pullbackClass_sheafClass p _).symm).trans (pullbackClass_pullbackClass t p _))
      exact 𝒬.prop_of_iso (Φ.mapIso j.symm ≪≫ i) h₁
    · rintro _ ⟨_, h, N', rfl⟩
      obtain ⟨v, hv, rfl⟩ := hS r _ h
      obtain ⟨N₁, h₁⟩ := exists_pullbackClass_eq r N'
      let V := (sheafPullback p ⋙ tensorClass (pullbackClass p (sheafClass N₁.as.as) *
        spreadClass X v)).obj N
      obtain ⟨i⟩ := hΦ V (acyclicOver_twist (cutOut_constantOn r) _ hN)
        fun s hs => isZero_restrictTo_twist _ _ (hN' s hs)
      have hV : 𝒬 V := by
        obtain ⟨N₂, h₂⟩ := exists_sheafClass_eq (sheafClass N.as.as * sheafClass N₁.as.as)
        obtain ⟨j⟩ : Nonempty ((spreadFunctor X v).obj (hoObj N₂) ≅ V) := sheafClass_eq_iff.1 <|
          (sheafClass_twist _ _ _).trans (((congrArg (· * _) ((congrArg (pullbackClass p) h₂).trans
            (map_mul _ _ _))).trans (mul_assoc _ _ _)).trans (sheafClass_twist _ _ _).symm)
        exact 𝒬.prop_of_iso j (h𝒬 v hv _)
      have w : distinctSpreadProj X B (Quotient r) ≫ distinctInclusion X (Quotient r) ≫
          tuplesDiagonal X (Quotient.mk r : ι → Quotient r) = t ≫ p :=
        ObjectProperty.hom_ext _ (Over.OverMorphism.ext (isPullback_distinct_diagonal X r).w)
      have e₁ : pullbackClass t (pullbackClass p (sheafClass N₁.as.as)) =
          pullbackClass (distinctSpreadProj X B (Quotient r)) (sheafClass N'.as.as) := by
        rw [← h₁, pullbackClass_pullbackClass, pullbackClass_pullbackClass, w]
      have e₂ : pullbackClass t (spreadClass X v) = pullbackClass (distinctSpreadInclusion X B _)
          (spreadClass X fun c => ∏ i with Quotient.mk r i = c, v i) := by
        rw [← pullbackClass_spreadDiagonal_spreadClass, pullbackClass_pullbackClass]
      obtain ⟨j⟩ : Nonempty ((sheafPullback t).obj V ≅ Ψ.obj ((distinctFunctor X fun c =>
          ∏ i with Quotient.mk r i = c, v i).obj N')) := sheafClass_eq_iff.1 <| by
        refine (pullbackClass_sheafClass t _).symm.trans ?_
        refine (congrArg (pullbackClass t) (sheafClass_twist _ _ _)).trans ?_
        rw [hΨ, sheafClass_tensorClass, sheafClass_twist]
        exact (map_mul _ _ _).trans ((congrArg₂ (· * ·) (pullbackClass_pullbackClass t p _)
          ((map_mul _ _ _).trans (congrArg₂ (· * ·) e₁ e₂))).trans (mul_comm _ _))
      exact 𝒬.prop_of_iso (i.symm ≪≫ Φ.mapIso j) hV
  obtain ⟨N, hN⟩ := exists_sheafClass_eq (1 : SheafClasses (tuplesDeRham X ι))
  obtain ⟨i⟩ : Nonempty (E.obj (P.obj (hoObj N)) ≅ M) := sheafClass_eq_iff.1 (by
    rw [hE, hP]
    exact (sheafClass_twist p _ (hoObj N)).trans
      ((congrArg (· * _) ((congrArg (pullbackClass p) hN).trans (map_one _))).trans (one_mul _)))
  exact 𝒬.prop_of_iso i (key _)

end SatakeTheory.MainEquivalence
