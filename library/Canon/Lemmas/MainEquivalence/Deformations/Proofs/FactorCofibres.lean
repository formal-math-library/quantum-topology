import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.CocontinuousPush

/-!
# Sheaves without fibre along a family of parts

Let `p` be the inclusion of a part of a prestack with a left adjoint of the inverse image.  The
cofibre `P` of the map from the sheaf pushed forward from the part to the unit has no fibre along
the part.  A map from a sheaf `K` to a sheaf `N` factors through the product of `K` with an inverse
image of `P` if the restrictions of `K` to the part have no maps to those of `N`.  Products of such
sheaves do the same for finitely many parts that do not meet.

## Main results

* `SatakeTheory.MainEquivalence.exists_factor_cofibre`: one part.
* `SatakeTheory.MainEquivalence.exists_finset_cofibre`: finitely many parts.
-/

noncomputable section

universe u

open CategoryTheory SSet InfinityCat DerivedGeometry LanglandsSpectral Limits
  Functor.LaxMonoidal Functor.OplaxMonoidal DerivedGeometry.Prestack MonoidalCategory
  SatakeTheory.CoarseFunctor LanglandsSpectral.RankOne Pretriangulated

namespace SatakeTheory.MainEquivalence

/-- If `K ⊗ E` has only one map to `N`, then the maps from `K` to `N` factor through the tensor
product of `K` with the cofibre of `E ⟶ 𝟙`. -/
theorem exists_eq_whiskerLeft_comp {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    {K N : C} [(tensorLeft K).CommShift ℤ] [(tensorLeft K).IsTriangulated] {T : Triangle C}
    (hT : T ∈ distTriang C) (i : 𝟙_ C ≅ T.obj₂) (h : Subsingleton (K ⊗ T.obj₁ ⟶ N)) (g : K ⟶ N) :
    ∃ g', g = (ρ_ K).inv ≫ K ◁ (i.hom ≫ T.mor₂) ≫ g' := by
  obtain ⟨g', h'⟩ : ∃ g' : K ⊗ T.obj₃ ⟶ N, K ◁ i.inv ≫ (ρ_ K).hom ≫ g = K ◁ T.mor₂ ≫ g' :=
    Triangle.yoneda_exact₂ _ ((tensorLeft K).map_distinguished _ hT) _ (h.elim _ _)
  refine ⟨g', ?_⟩
  rw [whiskerLeft_comp, Category.assoc, ← h', whiskerLeft_hom_inv_assoc, Iso.inv_hom_id_assoc]

/-- A point of a product, pulled back and multiplied by an object, is given by the factors. -/
theorem whiskerLeft_map_comp_unitor {C D : Type*} [Category* C] [MonoidalCategory C] [Category* D]
    [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal] (K : D) {P P' : C} (u : 𝟙_ C ⟶ P)
    (u' : 𝟙_ C ⟶ P') :
    K ◁ (ε F ≫ F.map (u ≫ (ρ_ P).inv ≫ P ◁ u')) ≫ K ◁ δ F P P' ≫ (α_ K _ _).inv =
      K ◁ (ε F ≫ F.map u) ≫ (ρ_ (K ⊗ F.obj P)).inv ≫ (K ⊗ F.obj P) ◁ (ε F ≫ F.map u') := by
  have h : F.map ((ρ_ P).inv ≫ P ◁ u') ≫ δ F P P' =
      (ρ_ (F.obj P)).inv ≫ F.obj P ◁ (ε F ≫ F.map u') := by
    simp
  rw [← whiskerLeft_comp_assoc, Category.assoc, F.map_comp u, Category.assoc, h,
    rightUnitor_tensor_inv, Category.assoc, ← associator_inv_naturality_right,
    ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, Category.assoc, Category.assoc]

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftLeftColours
  isTriangulatedLeftColours commShiftPullback isTriangulated_pullbackColourMap

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k)) {W Y : Prestack k}

/-- **Sheaves without fibre along a part**: the cofibre of the map from the sheaf pushed forward
from the part to the unit.  Maps factor through products with it if they vanish on the part. -/
theorem exists_factor_cofibre {p : W ⟶ Y} (hp : IsUniversallyLeftAdjointable p)
    (hp' : SSet.leftFibrations p.hom.left) [Mono p.hom.left] :
    ∃ (P : ColoursQCoh hm Y) (u : 𝟙_ _ ⟶ P), IsZero ((pullbackColourMap hm p).obj P) ∧
      (∀ {B : Prestack k} (f : B ⟶ Y), (∀ {L : ColoursQCoh hm W ⥤ ColoursQCoh hm Y},
        (L ⊣ pullbackColourMap hm p) → ∀ A, IsZero ((pullbackColourMap hm f).obj (L.obj A))) →
          IsIso ((pullbackColourMap hm f).map u)) ∧
      ∀ {Z B : Prestack k} {q : Z ⟶ W} {b : Z ⟶ B} {r : B ⟶ Y},
        IsPullback q.hom.left b.hom.left p.hom.left r.hom.left → ∀ {K N : ColoursQCoh hm B},
          Subsingleton ((pullbackColourMap hm b).obj K ⟶ (pullbackColourMap hm b).obj N) →
            ∀ g : K ⟶ N, ∃ g', g = (ρ_ K).inv ≫
              K ◁ (ε (pullbackColourMap hm r) ≫ (pullbackColourMap hm r).map u) ≫ g' := by
  have : (pullbackColourMap hm p).IsRightAdjoint := isRightAdjoint_colourPullback hm hp
  let adj := Adjunction.ofIsRightAdjoint (pullbackColourMap hm p)
  let E := (pullbackColourMap hm p).leftAdjoint.obj (𝟙_ (ColoursQCoh hm W))
  let c : E ⟶ 𝟙_ (ColoursQCoh hm Y) := (adj.homEquiv _ _).symm (ε (pullbackColourMap hm p))
  obtain ⟨P, u, d, hT⟩ := distinguished_cocone_triangle c
  refine ⟨P, u, ?_, fun f hf => ?_, fun {Z B q b r} sq {K N} hKN g => ?_⟩
  · have hc : adj.unit.app (𝟙_ _) ≫ (pullbackColourMap hm p).map c = ε (pullbackColourMap hm p) :=
      (adj.homEquiv_unit _ _ _).symm.trans (Equiv.apply_symm_apply _ _)
    have := isIso_unit_of_mono hp hp' adj
    have : IsIso ((pullbackColourMap hm p).map c) := IsIso.of_isIso_fac_left hc
    exact (Triangle.isZero₃_iff_isIso₁ _
      ((pullbackColourMap hm p).map_distinguished _ hT)).2 this
  · exact (Triangle.isZero₁_iff_isIso₂ _
      ((pullbackColourMap hm f).map_distinguished _ hT)).1 (hf adj _)
  · have w : q ≫ p = b ≫ r := ObjectProperty.hom_ext _ (Over.OverMorphism.ext sq.w)
    obtain ⟨e, -, he⟩ := exists_colourPullback_square w
    have hu := isUniversalArrowTo_pullback_tensor hp hp' sq (fun A => ⟨_, he A⟩)
      (adj.isUniversalArrowTo_unit (𝟙_ _)) K
    have hN : Subsingleton (K ⊗ (pullbackColourMap hm r).obj E ⟶ N) := by
      refine ⟨fun f f' => (cancel_epi (β_ ((pullbackColourMap hm r).obj E) K).hom).1
        ((hu N).1 ((cancel_epi (ε (pullbackColourMap hm q) ▷ _)).1
          ((cancel_epi (λ_ _).inv).1 (hKN.elim _ _))))⟩
    exact exists_eq_whiskerLeft_comp ((pullbackColourMap hm r).map_distinguished _ hT)
      (Functor.Monoidal.εIso (pullbackColourMap hm r)) hN g

/-- **Sheaves without fibre along finitely many parts** that do not meet. -/
theorem exists_finset_cofibre {ι : Type*} {p : ι → (W ⟶ Y)}
    (hp : ∀ i, IsUniversallyLeftAdjointable (p i)) (hp' : ∀ i, SSet.leftFibrations (p i).hom.left)
    [∀ i, Mono (p i).hom.left] (hd : ∀ {i j}, i ≠ j → ∀ {L : ColoursQCoh hm W ⥤ ColoursQCoh hm Y},
      (L ⊣ pullbackColourMap hm (p i)) → ∀ A, IsZero ((pullbackColourMap hm (p j)).obj (L.obj A)))
    (S : Finset ι) :
    ∃ (P : ColoursQCoh hm Y) (u : 𝟙_ _ ⟶ P),
      (∀ i ∈ S, IsZero ((pullbackColourMap hm (p i)).obj P)) ∧
      ∀ {B : Prestack k} {r : B ⟶ Y} {K N : ColoursQCoh hm B},
        (∀ i ∈ S, ∃ (Z : Prestack k) (q : Z ⟶ W) (b : Z ⟶ B),
          IsPullback q.hom.left b.hom.left (p i).hom.left r.hom.left ∧
            Subsingleton ((pullbackColourMap hm b).obj K ⟶ (pullbackColourMap hm b).obj N)) →
        ∀ g : K ⟶ N, ∃ g', g = (ρ_ K).inv ≫
          K ◁ (ε (pullbackColourMap hm r) ≫ (pullbackColourMap hm r).map u) ≫ g' := by
  classical
  induction S using Finset.induction with
  | empty =>
    refine ⟨𝟙_ _, 𝟙 _, by simp, fun {B r K N} _ g =>
      ⟨K ◁ η (pullbackColourMap hm r) ≫ (ρ_ K).hom ≫ g, ?_⟩⟩
    simp [← whiskerLeft_comp_assoc]
  | insert i S hi ih =>
    obtain ⟨P, u, hP, hu, h⟩ := exists_factor_cofibre hm (hp i) (hp' i)
    obtain ⟨P', u', hP', h'⟩ := ih
    refine ⟨P ⊗ P', u ≫ (ρ_ P).inv ≫ P ◁ u', fun j hj => ?_, fun {B r K N} hB g => ?_⟩
    · refine IsZero.of_iso ?_ (Functor.Monoidal.μIso (pullbackColourMap hm (p j)) P P').symm
      obtain rfl | hj := Finset.mem_insert.1 hj
      · exact (MonoidalCategory.tensorRight _).map_isZero hP
      · exact (tensorLeft _).map_isZero (hP' j hj)
    · obtain ⟨Z, q, b, sq, hb⟩ := hB i (Finset.mem_insert_self i S)
      obtain ⟨g₁, rfl⟩ := h sq hb g
      obtain ⟨g₂, rfl⟩ := h' (r := r) (K := K ⊗ _) (N := N) (fun j hj => by
        obtain ⟨Z, q, b, sq, hb⟩ := hB j (Finset.mem_insert_of_mem hj)
        have := hu (p j) (hd (ne_of_mem_of_not_mem hj hi).symm)
        have w : b ≫ r = q ≫ p j := ObjectProperty.hom_ext _ (Over.OverMorphism.ext sq.w.symm)
        have : IsIso ((pullbackColourMap hm b).map ((pullbackColourMap hm r).map u)) :=
          (NatIso.isIso_map_iff ((pullbackColourMapOfEq hm w).symm ≪≫
            pullbackColourMapOfEq hm rfl) u).2 (inferInstanceAs (IsIso
              ((pullbackColourMap hm q).map ((pullbackColourMap hm (p j)).map u))))
        let v := ε (pullbackColourMap hm r) ≫ (pullbackColourMap hm r).map u
        have : IsIso ((pullbackColourMap hm b).map (K ◁ v)) := by
          rw [Functor.Monoidal.map_whiskerLeft, Functor.map_comp]
          infer_instance
        exact ⟨Z, q, b, sq, ⟨fun f f' => (cancel_epi ((pullbackColourMap hm b).map (K ◁ v))).1
          ((cancel_epi ((pullbackColourMap hm b).map (ρ_ K).inv)).1 (hb.elim _ _))⟩⟩) g₁
      refine ⟨K ◁ δ (pullbackColourMap hm r) P P' ≫ (α_ _ _ _).inv ≫ g₂, ?_⟩
      have e := whiskerLeft_map_comp_unitor (pullbackColourMap hm r) K u u'
      simp only [← Category.assoc] at e ⊢
      exact congrArg (· ≫ g₂) (by simpa using congrArg ((ρ_ K).inv ≫ ·) e.symm)

end SatakeTheory.MainEquivalence
