import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.ConstantFibres
import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.SumOfDegrees
import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.UniversalHomology
import Canon.Lemmas.MainEquivalence.HorizontalSections.Proofs.SpreadMapAffine

/-!
# The functions of an affine family by degrees

Let `V` and `B = V × T` be classifying stacks of connected reductive groups, where the powers of an
invertible class `c` on `T` are weights, for example `T = B 𝔾ₘ`.  Let `W' ⟶ B` be an affine family
whose functions over `V` have no negative weights and are constants in weight `0`, for example the
quotient of an affine cone.  Then the functions near finite subsets of a curve `X` have degrees: for
all `m`, a symmetric sheaf near tuples of `m` points, with an arrow to the functions near finite
subsets with marks.  At local systems, the homology of the functions over the Ran space is the sum
of the invariants of the homologies of these sheaves.

See more: Beilinson and Drinfeld, *Chiral algebras*, Section 3.4.

## Main definitions

* `MainEquivalence.FunctionDegrees`: the functions near finite subsets by degrees.

## Main results

* `MainEquivalence.nonempty_functionDegrees`: their existence.
* `MainEquivalence.FunctionDegrees.exists_isUniversalInvariant`: the homology over the Ran space.
-/

universe u

open CategoryTheory Opposite DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral SatakeTheory SatakeTheory.Tori SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence
  AlgebraicGeometry FurtherNotions InfinityCat
open Limits (terminal)

attribute [local instance] hasFiniteProducts_prestack

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {W' V T : Prestack k} {f : W' ⟶ prod V T}

/-- Affine families over a product with a perfect Artin stack have perfect fibres over the first
factor. -/
theorem hasPerfectFibres_comp_prodFst (ha : IsAffineMorphism (Hom.points f))
    (hT : IsPerfectArtinStack T) : HasPerfectFibres (f ≫ prod.fst V T) := by
  refine qcoh_perfect_fibres_of_affine (f ≫ prod.snd V T) _ hT fun U u _ => ?_
  have := animatedAlgebras.quasicategory k
  have := quasicategory_dgAlgebra k
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  have := pointSlice.quasicategory_base (prod T U)
  have := pointSlice.quasicategory_base (prod V T)
  have := pointSlice.quasicategory_base (fibreProduct u (prod.fst V T))
  have w : prod.fst U T ≫ u = prod.map u (𝟙 T) ≫ prod.fst V T := (prod.map_fst _ _).symm
  let i : prod U T ⟶ fibreProduct u (prod.fst V T) := fibreProduct.lift _ _ w
  have hi : InfinityCat.IsEquivalence (Hom.points i) :=
    isEquivalence_points_of_isPointwiseEquivalence (isPointwiseEquivalence_lift_right
      (leftFibrations_points_prodFst V T) (isPullback_prodMap_fst u T).flip w)
  have e : i ≫ fibreToProd (prod.snd V T) u (prod.fst V T) = (prodSwap U T).hom := by
    refine prod.hom_ext ?_ ?_
    · rw [Category.assoc, prod.lift_fst, fibreProduct.lift_snd_assoc, prod.map_snd,
        Category.comp_id, prodSwap, prod.lift_fst]
    · rw [Category.assoc, prod.lift_snd, fibreProduct.lift_fst, prodSwap, prod.lift_snd]
  have h₁ : IsAffineMorphism (Hom.points (fibreToProd (prod.snd V T) u (prod.fst V T))) := by
    refine IsAffineMorphism.of_isEquivalence_comp (i := Hom.points i) ?_ hi
    rw [show Hom.points i ≫ Hom.points (fibreToProd (prod.snd V T) u (prod.fst V T)) =
      Hom.points (prodSwap U T).hom from congrArg (fun m : prod U T ⟶ prod T U => Hom.points m) e]
    have : IsIso (Hom.points (prodSwap U T).hom) :=
      inferInstanceAs (IsIso ((ObjectProperty.ι _ ⋙ Over.forget _).map (prodSwap U T).hom))
    exact isAffineMorphism_of_isEquivalence (isEquivalence_of_isIso _)
  have h₂ : IsAffineMorphism (Hom.points (fibreProduct.mapRight u f rfl :
      fibreProduct u (f ≫ prod.fst V T) ⟶ fibreProduct u (prod.fst V T))) :=
    ha.of_isPullback (fibreProduct.isPullback_mapRight_snd u _ f).flip
      (fibreProduct.leftFibrations_snd _ _)
  have e' : fibreToProd (f ≫ prod.snd V T) u (f ≫ prod.fst V T) =
      fibreProduct.mapRight u f rfl ≫ fibreToProd (prod.snd V T) u (prod.fst V T) := by
    refine prod.hom_ext ?_ ?_
    · rw [Category.assoc, prod.lift_fst, prod.lift_fst]
      exact ((Category.assoc _ _ _).symm.trans (congrArg (fun z => z ≫ prod.snd V T)
        (fibreProduct.mapRight_snd (f := u) (v := f) rfl).symm)).trans (Category.assoc _ _ _)
    · rw [Category.assoc, prod.lift_snd, prod.lift_snd, fibreProduct.mapRight_fst]
  rw [e']
  exact h₂.comp h₁

/-- **No functions of a weight** stay none over products with any prestack. -/
theorem subsingleton_times (ha : IsAffineMorphism (Hom.points f)) (hT' : IsPerfectArtinStack T)
    (ℓ : (SheafClasses (prod V T))ˣ) (h : ∀ N : qcohHo.obj (op V), Subsingleton
      ((sheafPullback f).obj ((sheafPullback (prod.fst V T) ⋙
        tensorClass (ℓ : SheafClasses (prod V T))).obj N) ⟶ Tori.unitSheaf W'))
    (Z : Prestack k) (N : qcohHo.obj (op (prod Z V))) :
    Subsingleton ((sheafPullback (prod.map (𝟙 Z) f)).obj
      ((sheafPullback (prod.map (𝟙 Z) (prod.fst V T)) ⋙ tensorClass (pullbackClass
        (prod.snd Z (prod V T)) (ℓ : SheafClasses (prod V T)))).obj N) ⟶
          Tori.unitSheaf (prod Z W')) := by
  obtain ⟨_, _, _, _, _, _, -, ht, -⟩ := exists_triangulated_qcohHo (k := k)
  have : (sheafPullback (prod.fst V T)).IsTriangulated := ht _
  have : (sheafPullback (prod.snd Z (prod V T))).IsTriangulated := ht _
  have := isEquivalence_tensorClass ℓ
  let Q := sheafPullback (prod.fst V T) ⋙ tensorClass (ℓ : SheafClasses (prod V T))
  obtain ⟨O, hO⟩ : ∃ O : qcohHo.obj (op V), Limits.IsZero O := ⟨_, Limits.isZero_zero _⟩
  have hQ : Limits.IsZero (Q.obj O) := (tensorClass (ℓ : SheafClasses (prod V T))).map_isZero
    ((sheafPullback (prod.fst V T)).map_isZero hO)
  have hw : IsDegreePart f (prod.fst V T) (ℓ : SheafClasses (prod V T))
      (0 : (sheafPullback f).obj (Q.obj O) ⟶ Tori.unitSheaf W') :=
    ⟨O, Iso.refl _, fun N => ⟨fun x y _ => hO.eq_of_tgt _ _, fun y => ⟨0, (h N).elim _ _⟩⟩⟩
  obtain ⟨M, i, hi⟩ := hw.times ha hT' ℓ Z
  refine ⟨fun a b => ?_⟩
  obtain ⟨x, rfl⟩ := (hi N).2 a
  obtain ⟨y, rfl⟩ := (hi N).2 b
  have h₀ : Limits.IsZero ((sheafPullback (prod.snd Z (prod V T))).obj (Q.obj O)) :=
    (sheafPullback (prod.snd Z (prod V T))).map_isZero hQ
  exact congrArg (fun z => (sheafPullback (prod.map (𝟙 Z) f)).map z ≫ _) (h₀.eq_of_tgt _ _)

variable {X : Over (Spec (CommRingCat.of k))} {c : (SheafClasses T)ˣ}
  {b : qcohHo.obj (op (ranSpread X (prod V T)))}
  {β : (sheafPullback (ranSpreadMap X f)).obj b ⟶ Tori.unitSheaf (ranSpread X W')}

variable (c β) in
/-- **The functions of a family near finite subsets by degrees**: for all `m` a symmetric sheaf near
tuples of `m` points, the functions of weight one at all entries, with an invariant arrow to the
functions near finite subsets. -/
structure FunctionDegrees where
  /-- The functions of degree `m + 1` near tuples of points. -/
  sheaf (m : ℕ) : SymmetricSpreadSheaf X (prod V T) (ULift.{u} (Fin (m + 1)))
  /-- They are functions. -/
  function (m : ℕ) : (sheafPullback (spreadMap X f _)).obj (sheaf m).obj ⟶
    Tori.unitSheaf (spreadPrestack X W' _)
  move_function (m : ℕ) (σ) : (sheafPullback (spreadMap X f _)).map ((sheaf m).move σ).hom ≫
    pullFunctions (spreadDiagonal_spreadMap X f σ) (function m) = function m
  isDegreePart (m : ℕ) : IsDegreePart (spreadMap X f _) (spreadMap X (prod.fst V T) _)
    (spreadClass X fun _ => pullbackClass (prod.snd V T) (c : SheafClasses T)) (function m)
  /-- The arrow to the functions near finite subsets with marks. -/
  arrow (m : ℕ) : (sheafPullback (restrictToMarks X (prod V T) _)).obj (sheaf m).obj ⟶
    (sheafPullback (spreadOver.toRan X (prod V T) _)).obj b
  map_arrow (m : ℕ) : (sheafPullback (spreadOverMap X f (.markedSubsets X _))).map (arrow m) ≫
    pullFunctions (spreadOverMap_toRan X f (.markedSubsets X _)).symm β =
      pullFunctions (restrictToMarks_spreadMap X f) (function m)
  isDegreeArrow (m : ℕ) : IsDegreeArrow c β (evaluatedSheaf (sheaf m)) (evaluatedArrow (arrow m))
  /-- The constants. -/
  unit : (sheafPullback (terminal.from _)).obj (Tori.unitSheaf (⊤_ (Prestack k))) ⟶
    (sheafPullback (spreadOver.toRan X (prod V T)
      (familyMap X (SubsetFamily.markedSubsets X (ULift.{u} (Fin 0))).subset))).obj b
  map_unit : (sheafPullback (spreadOverMap X f (.markedSubsets X _))).map unit ≫
    pullFunctions (spreadOverMap_toRan X f (.markedSubsets X _)).symm β =
      pullFunctions (terminal.hom_ext (terminal.from _ ≫ 𝟙 _) _)
        (eqToHom (sheafPullback_unitSheaf _))
  isDegreeArrow_unit :
    IsDegreeArrow c β (constantSymmetricSheaf X (prod V T) _) (constantArrow unit)

namespace FunctionDegrees

variable (d : FunctionDegrees c β)

/-- The sheaves of all degrees at tuples of points. -/
def atTuples : ∀ i : ℕ, SymmetricSheaf (localSystems X (prod V T)) X (ULift.{u} (Fin i))
  | 0 => constantSymmetricSheaf X (prod V T) _
  | m + 1 => evaluatedSheaf (d.sheaf m)

/-- Their arrows to the functions near finite subsets. -/
def toFunctions : ∀ i : ℕ, (d.atTuples i).marked.obj ⟶
    (sheafPullback (prod.map (𝟙 _) (markedRan.subset X _))).obj
      ((sheafPullback (ranEvaluation X (prod V T))).obj b)
  | 0 => constantArrow d.unit
  | m + 1 => evaluatedArrow (d.arrow m)

theorem isDegreeArrow_toFunctions : ∀ i : ℕ, IsDegreeArrow c β (d.atTuples i) (d.toFunctions i)
  | 0 => d.isDegreeArrow_unit
  | m + 1 => d.isDegreeArrow m

end FunctionDegrees

variable [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom]
  (hW' : IsDerivedStack W'.obj) (hT : IsDerivedStack T.obj) (hT' : IsPerfectArtinStack T)
  (hf : SSet.leftFibrations (Hom.points f)) (ha : IsAffineMorphism (Hom.points f))
  (hc : HasWeights T fun n : ℤ => ((c ^ n : (SheafClasses T)ˣ) : SheafClasses T))
  (hβ : ∀ N, Function.Bijective fun x : N ⟶ b => (sheafPullback (ranSpreadMap X f)).map x ≫ β)

section Existence

variable [IsAlgClosed k] {G H : Type u} [CommRing G] [HopfAlgebra k G]
  [ConnectedSpace (PrimeSpectrum G)] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {η : classifyingPoints k G ⟶ (prod V T).obj}
  (hη : IsClassifyingStack k G η) (hG : HopfAlgebra.IsReductive k G)
  (hW : IsPerfectArtinStack (localSystems X (prod V T))) {η' : classifyingPoints k H ⟶ V.obj}
  (hη' : IsClassifyingStack k H η') (hH : HopfAlgebra.IsReductive k H)
  (hV : IsPerfectArtinStack (localSystems X V))
  (h₀ : ∀ N, Function.Bijective fun x : N ⟶ Tori.unitSheaf V =>
    (sheafPullback (f ≫ prod.fst V T)).map x ≫ eqToHom (sheafPullback_unitSheaf _))

include hη hG hW hη' hH hV hW' hT hT' hf ha hc h₀ hβ in
/-- **The functions of an affine family have degrees** near finite subsets, if those of weight zero
are constants. -/
theorem nonempty_functionDegrees : Nonempty (FunctionDegrees c β) := by
  have hp := hasPerfectFibres_of_isAffineMorphism (isAffineMorphism_ranSpreadMap X hf ha)
  have hι (m : ℕ) := isAffineMorphism_spreadMap X hf ha (ULift.{u} (Fin (m + 1)))
  have hF := nonempty_fullyFaithful_times (hasPerfectFibres_comp_prodFst ha hT') h₀
  obtain ⟨x₀, hx₀, hx₀'⟩ := exists_isDegreeArrow_of_isEmpty (ι := ULift.{u} (Fin 0)) c β ha hW'
    hη'.2.1 hT hT' hF hp hβ
  choose M w hM hw using fun m : ℕ =>
    exists_symmetricSpreadSheaf c (ULift.{u} (Fin (m + 1))) hη hG hW hη' hH hV hT hc (hι m)
  choose ω hω hi using fun m : ℕ => exists_isDegreeArrow c β hη hG hW hη' hH hV ha hW' hT hT' hF
    (hι m) hp hβ (M m) (hM m) (hw m)
  exact ⟨M, w, hM, hw, ω, hω, hi, x₀, hx₀, hx₀'⟩

end Existence

variable [GeometricallyConnected X.hom] (hV : IsDerivedStack V.obj)
  (h₁ : ∀ n : ℤ, n < 0 → ∀ N : qcohHo.obj (op V), Subsingleton ((sheafPullback f).obj
    ((sheafPullback (prod.fst V T) ⋙ tensorClass (pullbackClass (prod.snd V T)
      ((c ^ n : (SheafClasses T)ˣ) : SheafClasses T))).obj N) ⟶ Tori.unitSheaf W'))

include hW' hV hT hT' hf ha hc h₁ hβ in
/-- **The homology of the functions over the Ran space** is the sum of the invariants of the
homologies of their degrees, if there are no functions of negative weights. -/
theorem FunctionDegrees.exists_isUniversalInvariant (d : FunctionDegrees c β)
    {N : qcohHo.obj (op (localSystems X (prod V T)))}
    {θ : (sheafPullback (ranEvaluation X (prod V T))).obj b ⟶
      (sheafPullback (prod.fst _ (ranSpace X))).obj N}
    (hθ : (sheafPullback (prod.fst _ (ranSpace X))).IsUniversalArrowTo θ) :
    ∃ t : ∀ i, (d.atTuples i).obj ⟶
        (sheafPullback (prod.fst _ (tuplesDeRham X (ULift.{u} (Fin i))))).obj N,
      IsUniversalInvariant (fun i => (d.atTuples i).onArrows) t ∧ ∀ i,
        d.toFunctions i ≫ pullArrow (prod.map (𝟙 _) (markedRan.subset X _)) (prodMap_fst _ _) θ =
          pullArrow (prod.map (𝟙 _) (markedRan.tuple X _)) (prodMap_fst _ _) (t i) := by
  have hp := hasPerfectFibres_of_isAffineMorphism (isAffineMorphism_ranSpreadMap X hf ha)
  refine exists_isUniversalInvariant_homology d.atTuples
    (fun i => (d.isDegreeArrow_toFunctions i).isInvariant)
    (exists_isColimit_pullArrow c hW' hV hT hT' hc (fun n hn Z N => ?_) hp hβ
      d.isDegreeArrow_toFunctions) hθ
  have h := subsingleton_times ha hT' (Units.map (pullbackClass (prod.snd V T)) (c ^ n))
    (h₁ n hn) Z N
  rwa [Units.coe_map, pullbackClass_pullbackClass] at h

end MainEquivalence
