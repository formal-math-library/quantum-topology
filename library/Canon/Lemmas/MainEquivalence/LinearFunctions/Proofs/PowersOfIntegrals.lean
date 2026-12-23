import Canon.Lemmas.BraidRep.Basic
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.RanTimes
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.OnePointTuples
import Canon.Lemmas.MainEquivalence.LinearFunctions.Proofs.PowersOverPoints
import Canon.Lemmas.MainEquivalence.LinearFunctions.Proofs.SquareArrows
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.LabelSquares
import Canon.Lemmas.SatakeTheory.Tori.DiscreteLines.Proofs.DeterminedPowers

/-!
# Powers of integrals

Let a sheaf `M` over the Ran space of a proper connected curve be the sum, over the points of the
finite subsets, of the values of a family of local systems at these points.  Its homology is the
integral `C` of the values over the curve.  The powers of the arrow from `M` to the inverse image of
`C` present the powers of `C` as the homology of the powers of `M`.

See more: Gaitsgory, *Contractibility of the space of rational maps*, Section 1.5.

## Main results

* `MainEquivalence.isTensorUniversal_arrowPow`: the powers over finite subsets with marks.
* `MainEquivalence.isUniversalArrowTo_tensorPow`: the powers over the Ran space.
-/

universe u

open CategoryTheory MonoidalCategory Limits AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral SatakeTheory SatakeTheory.Tori
  SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence Functor.LaxMonoidal InfinityCat BraidRep

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- Tuples with one entry more are pairs of a point and a tuple. -/
theorem isPullback_prodMap_tuplesDiagonal (S : Prestack k) {κ τ : Type u} {φ : PUnit.{u + 1} → τ}
    {ψ : κ → τ} (h : Function.Bijective (Sum.elim φ ψ)) :
    IsPullback (Hom.points (prod.map (𝟙 S) (tuplesDiagonal X φ ≫ entryPoint X PUnit.unit)))
      (Hom.points (prod.map (𝟙 S) (tuplesDiagonal X ψ))) (Hom.points (prod.fst S (schemeDeRham X)))
      (Hom.points (prod.fst S (tuplesDeRham X κ))) := by
  have : IsIso (entryPoint X PUnit.unit.{u + 1}) := isIso_entryPoint X
  have : IsIso (Hom.points (entryPoint X PUnit.unit.{u + 1})) :=
    inferInstanceAs (IsIso ((ObjectProperty.ι _ ⋙ Over.forget _).map (entryPoint X _)))
  have h₁ : IsPullback (Hom.points (entryPoint X PUnit.unit.{u + 1}))
      (tuplesDeRham X PUnit.{u + 1}).proj (schemeDeRham X).proj (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨(Hom.points_proj _).trans (Category.comp_id _).symm⟩
  have h₂ := (isPullback_tuplesDiagonal_of_bijective X h).paste_horiz h₁
  have h₃ := (Tori.isPullback_prodMap_id S (tuplesDiagonal X ψ)).flip.paste_horiz h₂
  rw [Category.comp_id] at h₃
  refine IsPullback.of_right (h₁₂ := Hom.points (prod.snd S (schemeDeRham X))) (h₂₂ := S.proj)
    (v₁₃ := (schemeDeRham X).proj) ?_ ?_ (LanglandsTheory.isPullback_points_prodFst S _).flip
  · have e₁ : Hom.points (prod.map (𝟙 S) (tuplesDiagonal X φ ≫ entryPoint X PUnit.unit)) ≫
        Hom.points (prod.snd S (schemeDeRham X)) = Hom.points (prod.snd S (tuplesDeRham X τ)) ≫
          Hom.points (tuplesDiagonal X φ) ≫ Hom.points (entryPoint X PUnit.unit) :=
      congrArg Hom.points (prod.map_snd (𝟙 S) (tuplesDiagonal X φ ≫ entryPoint X PUnit.unit))
    have e₂ : Hom.points (prod.fst S (tuplesDeRham X κ)) ≫ S.proj =
        Hom.points (prod.snd S (tuplesDeRham X κ)) ≫ (tuplesDeRham X κ).proj :=
      (Hom.points_proj _).trans (Hom.points_proj _).symm
    rw [e₁, e₂]
    exact h₃
  · exact congrArg Hom.points ((prodMap_fst S _).trans (prodMap_fst S _).symm)

/-- The projection from a product is a left fibration on points. -/
theorem leftFibrations_prodFst (S E : Prestack k) :
    SSet.leftFibrations (Hom.points (prod.fst S E)) :=
  MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
    (LanglandsTheory.isPullback_points_prodFst S E).flip E.property

/-- Finite subsets with marks, over finite subsets. -/
theorem leftFibrations_prodMap_subset (X : Over (Spec (CommRingCat.of k))) (S : Prestack k)
    (κ : Type u) : SSet.leftFibrations (Hom.points (prod.map (𝟙 S) (markedRan.subset X κ))) :=
  MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
    (Tori.isPullback_prodMap_id S (markedRan.subset X κ)).flip (leftFibrations_markedRan_subset X κ)

variable [CharZero k] [IsProper X.hom]

variable (X) in
/-- **Integration over a proper curve** keeps base changes. -/
theorem isUniversallyLeftAdjointable_prodFst_schemeDeRham (S : Prestack k) :
    IsUniversallyLeftAdjointable (prod.fst S (schemeDeRham X)) := by
  have : IsIso (entryPoint X PUnit.unit.{u + 1}) := isIso_entryPoint X
  have : IsIso (prod.map (𝟙 S) (inv (entryPoint X PUnit.unit.{u + 1}))) :=
    ⟨prod.map (𝟙 S) (entryPoint X _),
      (prodMap_of_comp S (IsIso.inv_hom_id _)).trans (prodMap_id S _),
      (prodMap_of_comp S (IsIso.hom_inv_id _)).trans (prodMap_id S _)⟩
  have := quasicategory_dgAlgebra k
  have : SSet.InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  refine (isUniversallyLeftAdjointable_prodFst_tuplesDeRham (S := S) X PUnit).of_square
    (isPointwiseEquivalence_of_isIso (prod.map (𝟙 S) (inv (entryPoint X PUnit.unit.{u + 1}))))
    (isPointwiseEquivalence_id _) ?_
  rw [prodMap_fst, Category.comp_id]

section Powers

variable {P R S D : Prestack k} {s : P ⟶ R} {q : R ⟶ S} {t : P ⟶ D} {p : D ⟶ S}
  (w : s ≫ q = t ≫ p) {M : sheafColours R} {C : sheafColours S} (u : M ⟶ (colourPullback q).obj C)

/-- The powers of an arrow to an inverse image. -/
def arrowPow (n : ℕ) : tensorPow M n ⟶ (colourPullback q).obj (tensorPow C n) :=
  tensorPowMap u n ≫ (tensorPowIso (colourPullback q) C n).hom

/-- One factor more. -/
theorem arrowPow_succ (n : ℕ) :
    arrowPow u (n + 1) = arrowMul (colourPullback q) u (arrowPow u n) := by
  change (u ⊗ₘ tensorPowMap u n) ≫ (_ ◁ (tensorPowIso (colourPullback q) C n).hom ≫ μ _ _ _) = _
  rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id]
  rfl

/-- The power of degree zero. -/
theorem isTensorUniversal_arrowPow_zero [(colourPullback t).Full] [(colourPullback t).Faithful] :
    IsTensorUniversal (colourPullback t) (arrowAlong w (arrowPow u 0)) := by
  have : IsIso (arrowPow u 0) :=
    inferInstanceAs (IsIso (𝟙 _ ≫ (Functor.Monoidal.εIso (colourPullback q)).hom))
  have : IsIso (arrowAlong w (arrowPow u 0)) :=
    inferInstanceAs (IsIso ((colourPullback s).map (arrowPow u 0) ≫ eqToHom _))
  exact .of_isIso _

end Powers

section Marks

variable [GeometricallyConnected X.hom] {S B : Prestack k} {σ : prod S (schemeDeRham X) ⟶ B}
  {N : sheafColours B} {M : sheafColours (prod S (ranSpace X))}
  {m : (colourPullback (valueAtMark X σ)).obj N ⟶
      (colourPullback (prod.map (𝟙 S) (markedRan.subset X PUnit))).obj M}
  (hm : (colourPullback (prod.map (𝟙 S) (markedRan.subset X PUnit))).IsUniversalArrowTo m)
  {C : sheafColours S}
  {η : (colourPullback σ).obj N ⟶ (colourPullback (prod.fst S (schemeDeRham X))).obj C}
  (hη : (colourPullback (prod.fst S (schemeDeRham X))).IsUniversalArrowTo η)
  {u : M ⟶ (colourPullback (prod.fst S (ranSpace X))).obj C}
  (hu : m ≫ (colourPullback (prod.map (𝟙 S) (markedRan.subset X PUnit))).map u ≫
      eqToHom (colourPullback_obj_of_comp (prodMap_fst _ _) C).symm =
    restrictArrow (prod.map (𝟙 S) (markedRan.tuple X PUnit ≫ entryPoint X PUnit.unit)) rfl
      (prodMap_fst _ _) η)

include hm hη hu

/-- **The powers over finite subsets with marks**: the finite subsets with given marks do not
contribute to the homology. -/
theorem isTensorUniversal_arrowPow (n : ℕ) (κ : Type u) [Finite κ] :
    IsTensorUniversal (colourPullback (prod.map (𝟙 S) (markedRan.tuple X κ)))
      (arrowAlong ((prodMap_fst S (markedRan.subset X κ)).trans (prodMap_fst S _).symm)
        (arrowPow u n)) := by
  induction n generalizing κ with
  | zero =>
    obtain ⟨_, _⟩ := full_and_faithful_prodMap_tuple (X := X) S κ
    have := full_colourPullback (prod.map (𝟙 S) (markedRan.tuple X κ))
    have := faithful_colourPullback (prod.map (𝟙 S) (markedRan.tuple X κ))
    exact isTensorUniversal_arrowPow_zero _ u
  | succ n ih =>
    have hB : Function.Bijective
        (Sum.elim (fun _ : PUnit.{u + 1} => none) (some : κ → Option κ)) := by
      refine ⟨?_, ?_⟩
      · rintro (_ | a) (_ | b) h
        · rfl
        · cases h
        · cases h
        · exact congrArg Sum.inr (Option.some_injective _ h)
      · rintro (_ | a)
        · exact ⟨.inl .unit, rfl⟩
        · exact ⟨.inr a, rfl⟩
    rw [arrowPow_succ]
    have e {ι τ : Type u} (f : ι → τ) := relabelMarks_tuple X f
    refine isTensorUniversal_arrowAlong_arrowMul (w₁ := prodMap_fst S _)
      (isUniversallyLeftAdjointable_prodMap_subset X PUnit S)
      (leftFibrations_prodMap_subset X S PUnit)
      (isUniversallyLeftAdjointable_prodFst_schemeDeRham X S) (leftFibrations_prodFst S _) hm hη
      hu _
      (isPullback_prodMap_square S (isPullback_relabelMarks X hB))
      (isPullback_prodMap_tuplesDiagonal S hB)
      ((prodMap_of_comp S (e some)).trans (prodMap_of_comp S rfl).symm)
      ((prodMap_of_comp S ?_).trans (prodMap_of_comp S rfl).symm)
      (prodMap_of_comp S (relabelMarks_subset X some)) (prodMap_fst S _) _ (ih (Option κ))
    rw [← Category.assoc, e, Category.assoc]

/-- **Tensor powers of the sum over the points** of finite subsets, and the integral over the
curve. -/
theorem isUniversalArrowTo_tensorPow (n : ℕ) :
    (colourPullback (prod.fst S (ranSpace X))).IsUniversalArrowTo
      (tensorPowMap u n ≫ (tensorPowIso (colourPullback (prod.fst S (ranSpace X))) C n).hom) := by
  have w : 𝟙 _ ≫ prod.fst S (ranSpace X) = prod.fst S (ranSpace X) ≫ 𝟙 _ := by
    rw [Category.id_comp, Category.comp_id]
  have key : IsTensorUniversal (colourPullback (prod.fst S (ranSpace X)))
      (arrowAlong w (arrowPow u n)) := by
    cases n with
    | zero =>
      obtain ⟨_, _⟩ := full_and_faithful_sheafPullback_prodFst_ranSpace X S
      have := full_colourPullback (prod.fst S (ranSpace X))
      have := faithful_colourPullback (prod.fst S (ranSpace X))
      exact isTensorUniversal_arrowPow_zero w u
    | succ n =>
      have h := isTensorUniversal_arrowPow hm hη hu n PUnit
      have : IsIso (entryPoint X PUnit.unit.{u + 1}) := isIso_entryPoint X
      have : IsIso (prod.map (𝟙 S) (entryPoint X PUnit.unit.{u + 1})) :=
        ⟨prod.map (𝟙 S) (inv (entryPoint X _)),
          (prodMap_of_comp S (IsIso.hom_inv_id _)).trans (prodMap_id S _),
          (prodMap_of_comp S (IsIso.inv_hom_id _)).trans (prodMap_id S _)⟩
      have : IsIso (Hom.points (prod.map (𝟙 S) (entryPoint X PUnit.unit.{u + 1}))) :=
        inferInstanceAs (IsIso ((ObjectProperty.ι _ ⋙ Over.forget _).map
          (prod.map (𝟙 S) (entryPoint X PUnit.unit.{u + 1}))))
      have : IsIso (Hom.points (𝟙 S)) := inferInstanceAs (IsIso (𝟙 _))
      rw [arrowPow_succ]
      refine isTensorUniversal_arrowAlong_arrowMul (w₁ := prodMap_fst S _) (r₁ := 𝟙 _)
        (r := prod.map (𝟙 S) (markedRan.subset X PUnit))
        (t' := prod.map (𝟙 S) (markedRan.tuple X PUnit)) (π := prod.fst S (tuplesDeRham X PUnit))
        (π₁ := prod.map (𝟙 S) (entryPoint X PUnit.unit.{u + 1}))
        (isUniversallyLeftAdjointable_prodMap_subset X PUnit S)
        (leftFibrations_prodMap_subset X S PUnit)
        (isUniversallyLeftAdjointable_prodFst_schemeDeRham X S) (leftFibrations_prodFst S _) hm hη
        hu w
        (IsPullback.id_horiz _) (IsPullback.of_horiz_isIso
          ⟨congrArg Hom.points ((prodMap_fst S _).trans (Category.comp_id _).symm)⟩)
        ((prodMap_fst S _).trans (prodMap_fst S _).symm)
        ((Category.id_comp _).trans (prodMap_of_comp S rfl).symm) (Category.comp_id _)
        (Category.comp_id _) _ h
  obtain ⟨e, -, he⟩ := exists_colourPullback_square w
  have := Tori.isEquivalence_colourPullback (isPointwiseEquivalence_id S)
  have := Tori.isEquivalence_colourPullback (isPointwiseEquivalence_id (prod S (ranSpace X)))
  refine (Functor.IsUniversalArrowTo.map_equivalence_iff e (arrowPow u n)).1 ?_
  rw [he]
  exact key.isUniversalArrowTo

end Marks

end MainEquivalence

end
