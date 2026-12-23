import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ColourGenerators
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Exterior.Proofs.Detection
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.LabelSquares

/-!
# Maps from colours with several labels

A colour on the stack of local systems is a product of values of the universal local system at the
points of a tuple, twisted by a sheaf on the tuples. This file treats the labels of a tuple one
after the other: a class of sheaves that receives no map from the structure sheaf, and that is
closed under products with the values of one representation at one point, receives no map from any
colour. Maps are taken between classes of sheaves up to isomorphism, in the skeleton.

## Main results

* `SatakeTheory.MainEquivalence.subsingleton_hom_of_isUniversalArrowTo`: maps from a product of
  sheaves that are pulled back from the two factors of a fibre product.
* `SatakeTheory.MainEquivalence.valuesClass_eq_mul`: the values at the points of a tuple for a
  decomposition of its labels.
* `SatakeTheory.MainEquivalence.subsingleton_hom_of_oneLabel`: colours from colours with one label.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite SSet InfinityCat MonoidalCategory
open DerivedGeometry DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral
open SatakeTheory.CoarseFunctor SatakeTheory.Tori InfinityCat.Operators
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- Maps between classes. -/
theorem subsingleton_toSkeleton_iff {C : Type*} [Category* C] {A B : C} :
    Subsingleton (toSkeleton A ⟶ toSkeleton B) ↔ Subsingleton (A ⟶ B) :=
  ((Functor.FullyFaithful.ofFullyFaithful (fromSkeleton C)).homEquiv.trans
    ((fromSkeletonToSkeletonIso A).homCongr (fromSkeletonToSkeletonIso B))).subsingleton_congr

variable {k : Type u} [Field k] [CharZero k]

/-- Maps of sheaves in terms of their classes. -/
theorem subsingleton_sheafClass_iff {Y : Prestack k} {x y : (QCoh Y : SSet.{u + 1}) _⦋0⦌} :
    Subsingleton (sheafClass x ⟶ sheafClass y) ↔
      Subsingleton ((hoObj x : qcohHo.obj (op Y)) ⟶ hoObj y) := by
  have := quasicategory_dgAlgebra k
  have : (toSheafColours Y).IsEquivalence := isEquivalence_underlyingToColours (sheafTensor Y)
  exact Iff.trans (subsingleton_toSkeleton_iff (A := (toSheafColours Y).obj (hoObj x))
    (B := (toSheafColours Y).obj (hoObj y)))
    (Functor.FullyFaithful.ofFullyFaithful (toSheafColours Y)).homEquiv.subsingleton_congr.symm

variable {P S B Q : Prestack k} {p : P ⟶ S} {q : Q ⟶ P} {b : Q ⟶ B} {r : B ⟶ S}

/-- **Maps from a product** of sheaves that are pulled back from the two factors of a fibre
product. -/
theorem subsingleton_hom_of_isUniversalArrowTo (hp : IsUniversallyLeftAdjointable p)
    (hp' : SSet.leftFibrations p.hom.left)
    (sq : IsPullback q.hom.left b.hom.left p.hom.left r.hom.left)
    {F : sheafColours P} {E : sheafColours S} {η : F ⟶ (colourPullback p).obj E}
    (hη : (colourPullback p).IsUniversalArrowTo η) {κ ν : SheafClasses B} :
    Subsingleton (pullbackClass q (toSkeleton F) * pullbackClass b κ ⟶ pullbackClass b ν) ↔
      Subsingleton (pullbackClass r (toSkeleton E) * κ ⟶ ν) := by
  obtain ⟨K, rfl⟩ := Quotient.exists_rep κ
  obtain ⟨N, rfl⟩ := Quotient.exists_rep ν
  have w : q ≫ p = b ≫ r := ObjectProperty.hom_ext _ (Over.OverMorphism.ext sq.w)
  obtain ⟨e, -, he⟩ := exists_colourPullback_square w
  have h := isUniversalArrowTo_pullback_tensor hp hp' sq (fun A => ⟨_, he A⟩) hη K
  have e₁ : pullbackClass q (toSkeleton F) * pullbackClass b (toSkeleton K) =
      toSkeleton ((colourPullback q).obj F ⊗ (colourPullback b).obj K) := by
    rw [Skeleton.toSkeleton_tensorObj, toSkeleton_colourPullback, toSkeleton_colourPullback]
  have e₂ : pullbackClass r (toSkeleton E) * toSkeleton K =
      toSkeleton ((colourPullback r).obj E ⊗ K) := by
    rw [Skeleton.toSkeleton_tensorObj, toSkeleton_colourPullback]
  have e₃ : pullbackClass b (toSkeleton N) = toSkeleton ((colourPullback b).obj N) :=
    (toSkeleton_colourPullback b N).symm
  change Subsingleton (_ * pullbackClass b (toSkeleton K) ⟶ pullbackClass b (toSkeleton N)) ↔
    Subsingleton (_ * toSkeleton K ⟶ toSkeleton N)
  rw [e₁, e₂, e₃, subsingleton_toSkeleton_iff, subsingleton_toSkeleton_iff]
  exact (Equiv.ofBijective _ (h N)).subsingleton_congr.symm

section Labels

variable {X : Over (Spec (CommRingCat.of k))} {T B : Prestack k} {ι κ τ : Type u} {φ : ι → τ}
  {ψ : κ → τ}

omit [CharZero k] in
/-- Entries of a tuple with other labels. -/
theorem tuplesDiagonal_comp_entryPoint (φ : ι → τ) (i : ι) :
    tuplesDiagonal X φ ≫ entryPoint X i = entryPoint X (φ i) := by
  have := isIso_stackTuples X τ
  rw [← cancel_epi (stackTuples X τ), ← Category.assoc, ← pointsStackMap_stackTuples,
    Category.assoc, stackTuples_entryPoint, stackTuples_entryPoint]
  exact (ClassicalPrestack.deRhamMap_comp _ _).symm

omit [CharZero k] in
variable (T) in
/-- Points of a prestack with a tuple, for a decomposition of the labels. -/
theorem isPullback_prodMap_tuplesDiagonal (h : Function.Bijective (Sum.elim φ ψ)) :
    IsPullback (Hom.points (prod.map (𝟙 T) (tuplesDiagonal X φ)))
      (Hom.points (prod.map (𝟙 T) (tuplesDiagonal X ψ)))
      (Hom.points (prod.fst T (tuplesDeRham X ι)))
      (Hom.points (prod.fst T (tuplesDeRham X κ))) := by
  have h₁ := (isPullback_prodMap_id T (tuplesDiagonal X ψ)).flip.paste_horiz
    (isPullback_tuplesDiagonal_of_bijective X h)
  rw [Hom.points_proj] at h₁
  refine LanglandsTheory.isPullback_points_of_bases
    (LanglandsTheory.isPullback_points_prodFst T (tuplesDeRham X ι))
    (f' := prod.map (𝟙 T) (tuplesDiagonal X ψ)) (c' := prod.snd _ _ ≫ tuplesDiagonal X φ)
    h₁.flip ?_ ?_
  · rw [Prestack.prod.map_fst, Prestack.prod.map_fst]
  · rw [Prestack.prod.map_snd]

/-- **Values at the points of a tuple**, for a decomposition of the labels. -/
theorem valuesClass_eq_mul [Fintype ι] [Fintype κ] [Fintype τ]
    (h : Function.Bijective (Sum.elim φ ψ)) (σ : prod T (schemeDeRham X) ⟶ B)
    (v : τ → SheafClasses B) : valuesClass σ v =
      pullbackClass (prod.map (𝟙 T) (tuplesDiagonal X φ)) (valuesClass σ (v ∘ φ)) *
        pullbackClass (prod.map (𝟙 T) (tuplesDiagonal X ψ)) (valuesClass σ (v ∘ ψ)) := by
  have key {μ : Type u} (f : μ → τ) (i : μ) : pullbackClass (prod.map (𝟙 T) (tuplesDiagonal X f))
      (pullbackClass (prod.map (𝟙 T) (entryPoint X i) ≫ σ) (v (f i))) =
        pullbackClass (prod.map (𝟙 T) (entryPoint X (f i)) ≫ σ) (v (f i)) := by
    rw [pullbackClass_pullbackClass, ← Category.assoc, Prestack.prod.map_map, Category.id_comp,
      tuplesDiagonal_comp_entryPoint]
  rw [valuesClass, valuesClass, valuesClass, map_prod, map_prod,
    ← (Equiv.ofBijective _ h).prod_comp, Fintype.prod_sum_type]
  simp only [Function.comp_apply, key]
  rfl

/-- **Maps from the values at the points of a tuple** to pullbacks from the base, one part of the
labels after the other. -/
theorem subsingleton_hom_valuesClass [IsProper X.hom] [Fintype ι] [Fintype κ] [Fintype τ]
    (h : Function.Bijective (Sum.elim φ ψ)) (σ : prod T (schemeDeRham X) ⟶ B)
    (v : τ → SheafClasses B) {𝒯 : Set (SheafClasses T)} {N : SheafClasses (tuplesDeRham X ι)}
    {N' : SheafClasses (tuplesDeRham X κ)}
    (h₁ : ∀ M ∈ 𝒯, Subsingleton (valuesClass σ (v ∘ φ) * pullbackClass (prod.snd _ _) N ⟶
      pullbackClass (prod.fst _ _) M))
    (h₂ : ∀ Z : SheafClasses T, (∀ M ∈ 𝒯, Subsingleton (Z ⟶ M)) → ∀ M ∈ 𝒯, Subsingleton
      (pullbackClass (prod.fst _ _) Z * (valuesClass σ (v ∘ ψ) * pullbackClass (prod.snd _ _) N') ⟶
        pullbackClass (prod.fst _ _) M)) {M : SheafClasses T} (hM : M ∈ 𝒯) :
    Subsingleton (valuesClass σ v * pullbackClass (prod.snd _ _)
      (pullbackClass (tuplesDiagonal X φ) N * pullbackClass (tuplesDiagonal X ψ) N') ⟶
        pullbackClass (prod.fst _ _) M) := by
  have := quasicategory_dgAlgebra k
  have hp := isUniversallyLeftAdjointable_prodFst_tuplesDeRham (S := T) X ι
  obtain ⟨F, hF⟩ := Quotient.exists_rep
    (valuesClass σ (v ∘ φ) * pullbackClass (prod.snd T (tuplesDeRham X ι)) N)
  let F : sheafColours (prod T (tuplesDeRham X ι)) := F
  replace hF : toSkeleton F = _ := hF
  have : (colourPullback (prod.fst T (tuplesDeRham X ι))).IsRightAdjoint :=
    isRightAdjoint_colourPullback (isCoCartesianFamily_moduleFamilyProj k) hp
  have hη := (Adjunction.ofIsRightAdjoint
    (colourPullback (prod.fst T (tuplesDeRham X ι)))).isUniversalArrowTo_unit F
  have h₃ := (subsingleton_hom_of_isUniversalArrowTo hp (leftFibrations_points_prodFst T _)
    (isPullback_prodMap_tuplesDiagonal T h) (F := F) hη (ν := pullbackClass (prod.fst _ _) M)).2
      (h₂ _ (fun M' hM' => ?_) M hM)
  · rw [hF, map_mul, map_mul, pullbackClass_pullbackClass, pullbackClass_pullbackClass,
      pullbackClass_pullbackClass, Prestack.prod.map_snd, Prestack.prod.map_snd,
      Prestack.prod.map_fst, Category.comp_id] at h₃
    rw [valuesClass_eq_mul h, map_mul, pullbackClass_pullbackClass, pullbackClass_pullbackClass,
      mul_mul_mul_comm]
    exact h₃
  · obtain ⟨M', rfl⟩ := Quotient.exists_rep M'
    have h₄ := h₁ _ hM'
    rw [← hF] at h₄
    change Subsingleton (_ ⟶ pullbackClass _ (toSkeleton M')) at h₄
    rw [← toSkeleton_colourPullback, subsingleton_toSkeleton_iff] at h₄
    exact subsingleton_toSkeleton_iff.2 ((Equiv.ofBijective _ (hη M')).subsingleton_congr.2 h₄)

end Labels

/-- Maps from values of a family at the points of a tuple, in terms of classes. -/
theorem subsingleton_valuesFunctor_iff {X : Over (Spec (CommRingCat.of k))} {T B : Prestack k}
    {ι : Type u} [Fintype ι] {σ : prod T (schemeDeRham X) ⟶ B} {v : ι → SheafClasses B}
    {N : (QCoh (tuplesDeRham X ι) : SSet.{u + 1}) _⦋0⦌} {M : (QCoh T : SSet.{u + 1}) _⦋0⦌} :
    Subsingleton ((valuesFunctor σ v).obj (hoObj N) ⟶
        (sheafPullback (prod.fst T (tuplesDeRham X ι))).obj (hoObj M)) ↔
      Subsingleton (valuesClass σ v * pullbackClass (prod.snd _ _) (sheafClass N) ⟶
        pullbackClass (prod.fst _ _) (sheafClass M)) := by
  obtain ⟨x, hx⟩ := exists_sheafClass_eq
    (valuesClass σ v * pullbackClass (prod.snd T (tuplesDeRham X ι)) (sheafClass N))
  obtain ⟨i⟩ := Tori.nonempty_tensorClass_obj_iso
    (a := (underlyingPullback (prod.snd T (tuplesDeRham X ι))).app _ N)
      (hx.trans ((mul_comm _ _).trans (congrArg (· * _) (pullbackClass_sheafClass _ N))))
  rw [← hx, pullbackClass_sheafClass, subsingleton_sheafClass_iff]
  exact i.homFromEquiv.subsingleton_congr

variable [IsAlgClosed k] (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] {BG : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}
  [ConnectedSpace (PrimeSpectrum H)]

/-- **Colours from colours with one label**: sheaves on the local systems have no maps from colours
if a class of sheaves without maps to them contains the structure sheaf and is closed under products
with the values of one representation at one point. -/
theorem subsingleton_hom_of_oneLabel (hη : IsClassifyingStack k H η)
    (hH : HopfAlgebra.IsReductive k H) (hL : IsPerfectArtinStack (localSystems X BG)) {L : Type u}
    {c : L → SheafClasses BG} (hd : ∀ l, c l ∈ dualisableClasses BG)
    {𝒯 : Set (SheafClasses (localSystems X BG))} (h₀ : ∀ M ∈ 𝒯, Subsingleton (1 ⟶ M))
    (h₁ : ∀ Z : SheafClasses (localSystems X BG), (∀ M ∈ 𝒯, Subsingleton (Z ⟶ M)) →
      ∀ l N, ∀ M ∈ 𝒯, Subsingleton (pullbackClass (prod.fst _ _) Z *
        (valuesClass (universalMap X BG) (fun _ : Labels.{u} 0 => c l) *
          pullbackClass (prod.snd _ _) N) ⟶ pullbackClass (prod.fst _ _) M)) {m : ℕ}
    (l : Labels.{u} m → L) (N : SheafClasses (tuplesDeRham X (Labels.{u} m)))
    {M : SheafClasses (localSystems X BG)} (hM : M ∈ 𝒯) :
    Subsingleton (valuesClass (universalMap X BG) (c ∘ l) * pullbackClass (prod.snd _ _) N ⟶
      pullbackClass (prod.fst _ _) M) := by
  induction m generalizing M with
  | zero =>
    have h := h₁ 1 h₀ (l ⟨0⟩) N M hM
    rw [map_one, one_mul] at h
    have : Subsingleton (Labels.{u} 0) := inferInstanceAs (Subsingleton (ULift.{u} (Fin 1)))
    have e : (fun _ => c (l ⟨0⟩)) = c ∘ l :=
      funext fun _ => congrArg (c ∘ l) (Subsingleton.elim _ _)
    rwa [← e]
  | succ m ih =>
    let φ (i : Labels.{u} m) : Labels.{u} (m + 1) := ⟨i.down.castSucc⟩
    let ψ (_ : Labels.{u} 0) : Labels.{u} (m + 1) := ⟨Fin.last _⟩
    have hB : Function.Bijective (Sum.elim φ ψ) := by
      refine ⟨?_, fun ⟨j⟩ => ?_⟩
      · rintro (i | i) (j | j) h
        · exact congrArg _ (ULift.ext _ _ (Fin.castSucc_injective _ (congrArg ULift.down h)))
        · exact ((Fin.castSucc_lt_last i.down).ne (congrArg ULift.down h)).elim
        · exact ((Fin.castSucc_lt_last j.down).ne' (congrArg ULift.down h)).elim
        · exact congrArg _ (ULift.ext _ _ (Subsingleton.elim (α := Fin 1) _ _))
      · exact j.lastCases ⟨Sum.inr ⟨0⟩, rfl⟩ fun i => ⟨Sum.inl ⟨i⟩, rfl⟩
    have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
    obtain ⟨Y, q, hq⟩ := exists_isPerfectCover_tuplesDeRham X (Labels.{u} 0)
    obtain ⟨J, K, hK⟩ := hq.exists_detecting
    obtain ⟨R, ⟨adj⟩, -⟩ := exists_adjunction_colour X hη hH hL (v := c ∘ l) fun i => hd _
    obtain ⟨y, rfl⟩ := exists_sheafClass_eq M
    obtain ⟨n, rfl⟩ := exists_sheafClass_eq N
    let w := R.obj ((sheafPullback (prod.fst _ (tuplesDeRham X _))).obj (hoObj y))
    have hw : IsZero w := by
      refine hK (isIso_prodLift_of_isPullback
        (isPullback_tuplesDiagonal_of_bijective X hB).flip) w.as.as fun j N₁ M₁ hM₁ => ?_
      refine (adj.homEquiv _ _).subsingleton_congr.1 (subsingleton_valuesFunctor_iff.2 ?_)
      rw [hM₁]
      exact subsingleton_hom_valuesClass hB (universalMap X BG) (c ∘ l)
        (fun M hM => ih (l ∘ φ) (sheafClass N₁) hM)
        (fun Z hZ M hM => h₁ Z hZ (l ⟨Fin.last _⟩) (sheafClass (K j)) M hM) hM
    exact subsingleton_valuesFunctor_iff.1
      ((adj.homEquiv _ _).subsingleton_congr.2 ⟨fun _ _ => hw.eq_of_tgt _ _⟩)

end SatakeTheory.MainEquivalence
