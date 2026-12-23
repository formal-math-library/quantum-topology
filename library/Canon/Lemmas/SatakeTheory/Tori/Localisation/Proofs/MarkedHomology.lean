import Canon.Lemmas.LanglandsSpectral.SL.Proofs.RanAdjointable
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.TensorHomology
import Canon.Lemmas.SatakeTheory.Tori.Localisation.CouniversalTensor
import Canon.Lemmas.SatakeTheory.Tori.Localisation.MarkedSubsets

/-!
# Homology of extendable sheaves on the finite subsets with marks

A sheaf on `S × Ran X` that extends along enlargements of finite subsets has, on the finite subsets
that contain given points of `X`, the same homology over these points as over `S`: adding the points
to a finite subset does not change it.

See more: Gaitsgory, *Contractibility of the space of rational maps*, 2.5.

## Main results

* `SatakeTheory.isUniversalArrowTo_tensor_restrict`: homology of restrictions of tensor products.
* `SatakeTheory.bijective_map_subsetsWithMarks`: restriction to the finite subsets with marks.
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory Functor.LaxMonoidal
open DerivedGeometry DerivedGeometry.Prestack InfinityCat InfinityCat.Operators
open InfinityCat.SymmetricMonoidalInfinityCategory LanglandsSpectral
open AlgebraicGeometry (GeometricallyConnected IsProper IsSeparated LocallyOfFiniteType
  QuasiCompact)

noncomputable section

namespace SatakeTheory

section Subsets

variable {C : Type*} [Category* C] (P : C ⥤ Type u) (ι : Type u)

/-- The smaller end of an enlargement, with its marks. -/
abbrev markedSrc : enlargementsAndMarks P ι ⟶ subsetsAndMarks P ι :=
  FunctorToTypes.prod.lift (FunctorToTypes.prod.fst ≫ subsetSrc P) FunctorToTypes.prod.snd

/-- The larger end of an enlargement, with its marks. -/
abbrev markedTgt : enlargementsAndMarks P ι ⟶ subsetsAndMarks P ι :=
  FunctorToTypes.prod.lift (FunctorToTypes.prod.fst ≫ subsetTgt P) FunctorToTypes.prod.snd

/-- The trivial enlargement, with its marks. -/
abbrev markedTrivial : subsetsAndMarks P ι ⟶ enlargementsAndMarks P ι :=
  FunctorToTypes.prod.lift (FunctorToTypes.prod.fst ≫ subsetTrivial P) FunctorToTypes.prod.snd

/-- Marks that are in the subset enlarge nothing. -/
theorem ι_enlargeByMarks [Finite ι] : (subsetsWithMarks P ι).ι ≫ enlargeByMarks P ι =
    (subsetsWithMarks P ι).ι ≫ markedTrivial P ι := by
  ext S p
  · exact Subtype.ext (Prod.ext rfl (Subtype.ext (Set.union_eq_self_of_subset_right p.2)))
  · rfl

end Subsets

section Extendable

variable {k : Type u} [Field k] [CharZero k] {Q M : Prestack k} {src tgt : M ⟶ Q} {s : Q ⟶ M}
  {a : colourPullback src ⋙ colourPullback s ≅ 𝟭 (sheafColours Q)}
  (ha : ∀ A, ∃ h, a.hom.app A = eqToHom h)
  {b : colourPullback tgt ⋙ colourPullback s ≅ 𝟭 (sheafColours Q)}
  (hb : ∀ A, ∃ h, b.hom.app A = eqToHom h)

include ha hb

/-- Pullbacks of extendable sheaves along maps that carry enlargements are extendable. -/
theorem isExtendable_colourPullback {P S : Prestack k} {p : P ⟶ S} (E : DiagonalEnlargements p)
    {q : Q ⟶ P} {π : M ⟶ E.enlarged} (h₁ : src ≫ q = π ≫ E.src) (h₂ : tgt ≫ q = π ≫ E.tgt)
    (h₃ : s ≫ π = q ≫ E.trivial) {F : sheafColours P} (hF : IsExtendableSheaf E F) :
    IsExtendable a b ((colourPullback q).obj F) := by
  obtain ⟨a', _, ha'⟩ := exists_colourPullback_id E.trivial_src
  obtain ⟨b', _, hb'⟩ := exists_colourPullback_id E.trivial_tgt
  obtain ⟨c, _, hc⟩ := exists_colourPullback_square h₁
  obtain ⟨c', _, hc'⟩ := exists_colourPullback_square h₂
  obtain ⟨d, _, hd⟩ := exists_colourPullback_square h₃
  exact IsExtendable.map_of_eqToHom c c' d (fun A => ⟨_, ha' A⟩) (fun A => ⟨_, hb' A⟩) ha hb
    (fun A => ⟨_, hc A⟩) (fun A => ⟨_, hc' A⟩) (fun A => ⟨_, hd A⟩)
    ((isExtendable_iff E ha' hb' F).2 hF)

/-- Pullbacks from a space over which the two ends of an enlargement agree are extendable. -/
theorem isExtendable_colourPullback_of_eq {B : Prestack k} {q : Q ⟶ B} (h : src ≫ q = tgt ≫ q)
    (K : sheafColours B) : IsExtendable a b ((colourPullback q).obj K) := by
  obtain ⟨hs, ha'⟩ := ha ((colourPullback q).obj K)
  obtain ⟨ht, hb'⟩ := hb ((colourPullback q).obj K)
  rw [IsExtendable, inv_app_eq_eqToHom ha', hb']
  exact exists_extension_of_eq hs ht (colourPullback_obj_eq h K)

/-- Restriction to a retract on which enlargements are trivial is bijective on maps from extendable
sheaves to sheaves that agree on the two ends. -/
theorem bijective_map_of_retract [(sheafPullback src).Full] {A : Prestack k} {i : A ⟶ Q} {r : Q ⟶ A}
    {σ : Q ⟶ M} (h₁ : σ ≫ src = 𝟙 Q) (h₂ : σ ≫ tgt = r ≫ i) (h₃ : i ≫ r = 𝟙 A)
    (h₄ : i ≫ σ = i ≫ s) {H K : sheafColours Q} (hH : IsExtendable a b H)
    (hK : (colourPullback src).obj K = (colourPullback tgt).obj K) :
    Function.Bijective ((colourPullback i).map : (H ⟶ K) → _) := by
  have := full_colourPullback src
  obtain ⟨a₁, _, ha₁⟩ := exists_colourPullback_id h₁
  obtain ⟨b₁, _, hb₁⟩ := exists_colourPullback_square h₂
  obtain ⟨γ, _, hγ⟩ := exists_colourPullback_id h₃
  obtain ⟨c, _, hc⟩ := exists_colourPullback_square h₄
  exact bijective_map_of_isExtendable_of_eqToHom a₁ b₁ γ c ha hb (fun B => ⟨_, ha₁ B⟩)
    (fun B => ⟨_, hb₁ B⟩) (fun B => ⟨_, hγ B⟩) (fun B => ⟨_, hc B⟩) hH hK

end Extendable

section Universal

variable {k : Type u} [Field k] [CharZero k] {P S B Q A : Prestack k} {p : P ⟶ S} {q : Q ⟶ P}
  {b : Q ⟶ B} {r : B ⟶ S}

/-- **Homology of restrictions of tensor products** with pullbacks from the base, where restriction
is bijective on maps to pullbacks from the base. -/
theorem isUniversalArrowTo_tensor_restrict (hp : IsUniversallyLeftAdjointable p)
    (hp' : SSet.leftFibrations p.hom.left)
    (sq : IsPullback q.hom.left b.hom.left p.hom.left r.hom.left)
    {e : colourPullback p ⋙ colourPullback q ≅ colourPullback r ⋙ colourPullback b}
    (he : ∀ A, ∃ h, e.hom.app A = eqToHom h)
    {F : sheafColours P} {E : sheafColours S} {η : F ⟶ (colourPullback p).obj E}
    (hη : (colourPullback p).IsUniversalArrowTo η) {K : sheafColours B} {i : A ⟶ Q}
    (hi : ∀ N : sheafColours B, Function.Bijective ((colourPullback i).map :
      ((colourPullback q).obj F ⊗ (colourPullback b).obj K ⟶ (colourPullback b).obj N) → _)) :
    (colourPullback b ⋙ colourPullback i).IsUniversalArrowTo
      ((colourPullback i).map ((colourPullback q).map η ≫ e.hom.app E) ▷
          (colourPullback b ⋙ colourPullback i).obj K ≫
        μ (colourPullback b ⋙ colourPullback i) ((colourPullback r).obj E) K) := by
  have := quasicategory_dgAlgebra k
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  obtain ⟨_, _, hf, ⟨l, ⟨adj⟩⟩, hlin⟩ := hasLinearLeftAdjoint_pullback (hp.of_isPullback hp' sq)
  have w : q ≫ p = b ≫ r := ObjectProperty.hom_ext _ (Over.OverMorphism.ext sq.w)
  have h₁ := isUniversalArrowTo_colourPullback_push w (fun ζ hζ =>
    (hp.isLeftAdjointableAt_field (𝟙 S)).isKeptUniversal_of_isPullback hp' sq w hζ) hη
      fun A => (he A).choose_spec
  exact isUniversalArrowTo_map_tensor (isUniversalArrowTo_whiskerRight_of_leftProjectionFormula
    (isSymmetricMonoidalFunctor_pullback b) adj (hlin l adj) h₁ K) hi

end Universal

variable {k : Type u} [Field k] [CharZero k] (S : Prestack k)
  (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))) (ι : Type u)

/-- Forgetting the larger end of an enlargement, with marks, is full on pullbacks. -/
theorem full_sheafPullback_markedSrc [IsSeparated X.hom] [LocallyOfFiniteType X.hom]
    [QuasiCompact X.hom] [GeometricallyConnected X.hom] :
    (sheafPullback ((timesDeRham S).map (markedSrc (algebraPoints X) ι))).Full := by
  let P := algebraPoints X
  let R := finiteSubsets P
  let N := FunctorToTypes.prod (subsetsAndMarks P ι) R
  let Φ := (timesDeRham S).op ⋙ qcohHo
  let u : N ⟶ enlargementsAndMarks P ι := FunctorToTypes.prod.lift
    (FunctorToTypes.prod.lift (FunctorToTypes.prod.fst ≫ FunctorToTypes.prod.fst)
      FunctorToTypes.prod.snd ≫ subsetToUnion P) (FunctorToTypes.prod.fst ≫ FunctorToTypes.prod.snd)
  let v : enlargementsAndMarks P ι ⟶ N := FunctorToTypes.prod.lift (markedSrc P ι)
    (FunctorToTypes.prod.fst ≫ subsetTgt P)
  have hv : v ≫ u = 𝟙 _ := by
    have e : v ≫ u = FunctorToTypes.prod.lift
        (FunctorToTypes.prod.fst ≫ (subsetEnlargements P).ι ≫ subsetToUnion P)
        FunctorToTypes.prod.snd := rfl
    rw [e, ι_subsetToUnion P]
    rfl
  have := faithful_map_op_of_section Φ u v hv
  have h : (Φ.map (u ≫ markedSrc P ι).op).toFunctor.Full :=
    (full_and_faithful_sheafPullback_prodMap_fst X S (subsetsAndMarks P ι)).1
  rw [map_op_comp_toFunctor] at h
  exact Functor.Full.of_comp_faithful (Φ.map (markedSrc P ι).op).toFunctor (Φ.map u.op).toFunctor

omit [CharZero k] in
/-- The images of commuting maps of functors of points commute. -/
theorem timesDeRham_square {A B C D : CommAlgCat.{u} k ⥤ Type u} {f : A ⟶ B} {g : B ⟶ D}
    {f' : A ⟶ C} {g' : C ⟶ D} (w : f ≫ g = f' ≫ g') :
    (timesDeRham S).map f ≫ (timesDeRham S).map g =
      (timesDeRham S).map f' ≫ (timesDeRham S).map g' := by
  rw [← (timesDeRham S).map_comp, w, (timesDeRham S).map_comp]

omit [CharZero k] in
/-- The images of maps that compose to the identity do so. -/
theorem timesDeRham_id {A B : CommAlgCat.{u} k ⥤ Type u} {f : A ⟶ B} {g : B ⟶ A}
    (w : f ≫ g = 𝟙 A) : (timesDeRham S).map f ≫ (timesDeRham S).map g = 𝟙 _ := by
  rw [← (timesDeRham S).map_comp, w, (timesDeRham S).map_id]

variable [Finite ι] {S X}

/-- **Restriction to the finite subsets with marks** is bijective on maps from the product of an
extendable sheaf and a pullback from the marks to pullbacks from the marks. -/
theorem bijective_map_subsetsWithMarks [IsSeparated X.hom] [LocallyOfFiniteType X.hom]
    [QuasiCompact X.hom] [GeometricallyConnected X.hom] {F : sheafColours (prod S (ranSpace X))}
    (hF : IsExtendableSheaf (ranEnlargements S X) F)
    (K N : sheafColours ((timesDeRham S).obj (marks (algebraPoints X) ι))) :
    let p : subsetsAndMarks (algebraPoints X) ι ⟶ finiteSubsets _ := FunctorToTypes.prod.fst
    let m : subsetsAndMarks (algebraPoints X) ι ⟶ marks _ ι := FunctorToTypes.prod.snd
    Function.Bijective ((colourPullback
        ((timesDeRham S).map (subsetsWithMarks (algebraPoints X) ι).ι)).map :
      ((colourPullback ((timesDeRham S).map p)).obj F ⊗
        (colourPullback ((timesDeRham S).map m)).obj K ⟶
          (colourPullback ((timesDeRham S).map m)).obj N) → _) := by
  have := full_sheafPullback_markedSrc S X ι
  obtain ⟨a, _, ha₀⟩ := exists_colourPullback_id (timesDeRham_id S
    (rfl : markedTrivial (algebraPoints X) ι ≫ markedSrc (algebraPoints X) ι = 𝟙 _))
  obtain ⟨b, _, hb₀⟩ := exists_colourPullback_id (timesDeRham_id S
    (rfl : markedTrivial (algebraPoints X) ι ≫ markedTgt (algebraPoints X) ι = 𝟙 _))
  have ha : ∀ A, ∃ h, a.hom.app A = eqToHom h := fun A => ⟨_, ha₀ A⟩
  have hb : ∀ A, ∃ h, b.hom.app A = eqToHom h := fun A => ⟨_, hb₀ A⟩
  have h : (timesDeRham S).map (markedSrc (algebraPoints X) ι) ≫
      (timesDeRham S).map FunctorToTypes.prod.snd =
        (timesDeRham S).map (markedTgt (algebraPoints X) ι) ≫
          (timesDeRham S).map FunctorToTypes.prod.snd := timesDeRham_square S rfl
  refine bijective_map_of_retract (r := (timesDeRham S).map (addMarks (algebraPoints X) ι))
    (σ := (timesDeRham S).map (enlargeByMarks (algebraPoints X) ι)) ha hb (timesDeRham_id S rfl)
    (timesDeRham_square S rfl) (timesDeRham_id S (ι_addMarks (algebraPoints X) ι))
    (timesDeRham_square S (ι_enlargeByMarks (algebraPoints X) ι))
    (IsExtendable.tensor a b ?_ (isExtendable_colourPullback_of_eq ha hb h K))
    (colourPullback_obj_eq h N)
  exact isExtendable_colourPullback ha hb (ranEnlargements S X)
    (π := (timesDeRham S).map FunctorToTypes.prod.fst) (timesDeRham_square S rfl)
    (timesDeRham_square S rfl) (timesDeRham_square S rfl) hF

end SatakeTheory

end
