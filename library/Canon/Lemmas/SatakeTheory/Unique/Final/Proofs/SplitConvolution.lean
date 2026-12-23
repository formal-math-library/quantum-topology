import Canon.Lemmas.SatakeTheory.Unique.Final.Proofs.UnitProducts
import Canon.Lemmas.SatakeTheory.Unique.SumImages

/-!
# The convolution of induced representations is split

The representations induced from the structure sheaves on tuples are an algebra whose unit is the
trivial representation.  So the map from the convolution of two copies of the induced representation
at one label to this representation is split.

## Main results

* `SatakeTheory.IsExteriorSection.isSplitOver_map_convolvePair`: the abstract form.
* `SatakeTheory.isSplitOver_inducedUnits`: the induced representations.
-/

universe w v u v₁ u₁ v₂ u₂

open CategoryTheory InfinityCat LanglandsStatement FactorisationOperad MonoidalCategory
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory

section

variable {𝒳 : Type u} [Category.{v} 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{w}} {𝒯 : Type u₂}
  [Category.{v₂} 𝒯] {M : 𝒯 ⥤ FactorisationOperad.{w}} {L : 𝒳 ⥤ 𝒯} {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C]

/-- **The convolution of a section cofree on units is split**, if its value at one label is a sum of
values of a monoidal functor whose unit goes to the unit. -/
theorem IsExteriorSection.isSplitOver_map_convolvePair (hP : HasTuples P) (hL : L ⋙ M = P)
    (hk : ∀ ⦃R S : FactorisationOperad.{w}⦄ (f : R ⟶ S) (x : 𝒳), KeepsAt P M L f x)
    {H : FactorisationOperad.{w} ⥤ 𝒳} (hH : IsExteriorSection P H) {O : FactorisationOperad.{w} ⥤ 𝒯}
    (hu : HasUnitArrows M O) (c : H ⋙ L ⟶ O) (hc : ∀ X, IsFinalFrom P M L X (c.app X))
    {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] (F : OneLabelFunctor C P)
    {Λ : Type*} {V : Λ → C} {κ : ∀ l, F.toFunctor.obj (V l) ⟶ H.obj (steps 1)}
    (hκ : ∀ l, P.IsHomLift (𝟙 (steps 1)) (κ l)) (hs : KeepsSums P κ)
    (i : L.obj (F.toFunctor.obj (𝟙_ C)) ≅ O.obj (steps 1)) (hi : M.IsHomLift (𝟙 (steps 1)) i.hom) :
    IsSplitOver P convolvePair (H.map convolvePair) := by
  subst hL
  have hm := fun {X Y : FactorisationOperad.{w}} (f : X ⟶ Y) => hH.isHomLift_map f
  have hcl := fun X => (hc X).isHomLift
  have hK : (L ⋙ M).obj (H.obj (steps 1)) = steps 1 :=
    IsHomLift.domain_eq (L ⋙ M) (𝟙 _) (H.map (𝟙 (steps 1)))
  obtain ⟨ε, ⟨hε, eε⟩, -⟩ := (hc (steps 1)).existsUnique i.hom hi
  have key : ∀ l, ∃ s : F.pair (V l) (𝟙_ C) ⟶ H.obj (steps 2), (L ⋙ M).IsHomLift (𝟙 (steps 2)) s ∧
      s ≫ H.map convolvePair = F.mul (V l) (𝟙_ C) ≫ F.toFunctor.map (ρ_ (V l)).hom ≫ κ l := by
    intro l
    have hf : (L ⋙ M).IsStronglyCocartesian (singleStep (0 : Fin 2)) (F.fst (V l) (𝟙_ C)) :=
      firstSteps_one ▸ F.isStronglyCocartesian_fst _ _
    have hg : (L ⋙ M).IsStronglyCocartesian (singleStep (1 : Fin 2)) (F.snd (V l) (𝟙_ C)) :=
      lastSteps_one ▸ F.isStronglyCocartesian_snd _ _
    have hmul : (L ⋙ M).IsStronglyCocartesian convolvePair (F.mul (V l) (𝟙_ C)) :=
      F.isStronglyCocartesian_mul _ _
    have hi' : M.IsStronglyCocartesian (𝟙 (steps 1)) i.hom := .of_isIso M (𝟙 _) i.hom
    obtain ⟨r, hr, er⟩ := hu (hk _ _ _ hf)
      (isStronglyCocartesian_comp (hk _ _ _ hg) hi' (Category.comp_id _).symm)
    have hq : (L ⋙ M).IsHomLift (𝟙 (steps 1)) (F.toFunctor.map (ρ_ (V l)).hom ≫ κ l) :=
      isHomLift_comp_id (F.isHomLift_map _) (hκ l)
    have hq' := isHomLift_map_of_comp L M (𝟙 (steps 1)) (F.toFunctor.map (ρ_ (V l)).hom ≫ κ l)
    obtain ⟨f, hf', ef⟩ := exists_fac (g := 𝟙 (steps 1)) hr
      (isHomLift_comp_id (hk _ _ _ hmul).toIsHomLift (isHomLift_comp_id hq' (hcl _)))
      (Category.comp_id _).symm
    obtain ⟨x, ⟨hx, ex⟩, -⟩ := (hc (steps 1)).existsUnique f hf'
    obtain ⟨s, ⟨hs', es⟩, -⟩ := hH.existsUnique_steps hP.hasMembers (𝟙 (steps 2))
      (IsHomLift.domain_eq (L ⋙ M) (singleStep (0 : Fin 2)) (F.fst (V l) (𝟙_ C)))
      (Fin.cons (F.fst _ _ ≫ x) (Fin.cons (F.snd _ _ ≫ ε) finZeroElim)) (Fin.forall_fin_two.2
        ⟨inferInstanceAs ((L ⋙ M).IsHomLift (𝟙 _ ≫ singleStep 0) (F.fst _ _ ≫ x)),
          inferInstanceAs ((L ⋙ M).IsHomLift (𝟙 _ ≫ singleStep 1) (F.snd _ _ ≫ ε))⟩)
    have es₀ : s ≫ H.map (singleStep 0) = F.fst _ _ ≫ x := es 0
    have es₁ : s ≫ H.map (singleStep 1) = F.snd _ _ ≫ ε := es 1
    refine ⟨s, hs', ?_⟩
    obtain ⟨χ, hχ, eχ⟩ := exists_fac (g := 𝟙 (steps 1)) hmul
      (isHomLift_comp hs' (hm convolvePair) (Category.id_comp _).symm) (Category.comp_id _).symm
    have hχ' := isHomLift_map_of_comp L M (𝟙 (steps 1)) χ
    have hs'' := isHomLift_map_of_comp L M (𝟙 (steps 2)) s
    have hn : ∀ {X Y : FactorisationOperad.{w}} (g : X ⟶ Y), L.map (H.map g) ≫ c.app Y =
      c.app X ≫ O.map g := fun g => c.naturality g
    rw [← eχ]
    congr 1
    refine ((hc (steps 1)).existsUnique (L.map χ ≫ c.app (steps 1))
      (isHomLift_comp_id hχ' (hcl _))).unique ⟨hχ, rfl⟩ ⟨hq, ?_⟩
    refine eq_of_fac (hk _ _ _ hmul) (isHomLift_comp_id hq' (hcl _))
      (isHomLift_comp_id hχ' (hcl _)) ?_
    rw [← ef, ← er f (L.map s ≫ c.app (steps 2)) hf' (isHomLift_comp_id hs'' (hcl _)) ?_ ?_,
      ← L.map_comp_assoc, eχ, L.map_comp_assoc, Category.assoc, ← hn]
    · rw [Category.assoc, ← hn, ← L.map_comp_assoc, es₀, L.map_comp_assoc, ex]
    · rw [Category.assoc, ← hn, ← L.map_comp_assoc, es₁, L.map_comp_assoc, eε]
  choose s hs₂ es using key
  obtain ⟨y, φ, hφ⟩ := hP.hasImages convolvePair (H.obj (steps 2))
    (IsHomLift.domain_eq (L ⋙ M) convolvePair (H.map convolvePair))
  obtain ⟨μ, hμ, e⟩ := exists_fac (g := 𝟙 (steps 1)) hφ (hm convolvePair) (Category.comp_id _).symm
  have hy := IsHomLift.codomain_eq (L ⋙ M) convolvePair φ
  choose χ hχ eχ using fun l => exists_fac (g := 𝟙 (steps 1))
    (F.isStronglyCocartesian_mul (V l) (𝟙_ C))
    (isHomLift_comp (hs₂ l) hφ.toIsHomLift (Category.id_comp _).symm) (Category.comp_id _).symm
  have hsum := hs.isSumOver hK hκ
  have h₁ : ∀ a, Hom.index (𝟙 (steps.{w} 1)) a ≠ none := fun _ => Option.some_ne_none _
  obtain ⟨σ, ⟨hσ, eσ⟩, -⟩ := hsum (𝟙 _) h₁ hy
    (fun l => F.toFunctor.map (ρ_ (V l)).inv ≫ χ l) fun l =>
      isHomLift_comp_id (F.isHomLift_map _) (hχ l)
  refine ⟨y, φ, μ, σ, hφ, hμ, hσ, e, (hsum (𝟙 _) h₁ hK κ hκ).unique
    ⟨isHomLift_comp_id hσ hμ, fun l => ?_⟩ ⟨IsHomLift.id hK, fun l => Category.comp_id _⟩⟩
  have h : χ l ≫ μ = F.toFunctor.map (ρ_ (V l)).hom ≫ κ l :=
    eq_of_fac (F.isStronglyCocartesian_mul (V l) (𝟙_ C)) (isHomLift_comp_id (hχ l) hμ)
      (isHomLift_comp_id (F.isHomLift_map _) (hκ l)) (by rw [reassoc_of% eχ, e, es])
  rw [reassoc_of% eσ, h, ← F.toFunctor.map_comp_assoc]
  simp

end

open AlgebraicGeometry Simplicial Limits DerivedGeometry SSet LanglandsSpectral LanglandsTheory
  InfinityCat.vertArrows
open InfinityCat.SegalFibration (mapHo)

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {k : Type u} [Field k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  (s : Over.mk (𝟙 (operationTuples X).left) ⟶ representationPoints X W)
  {σ : tupleFamily X ⟶ vertArrows (tupleFamily.proj X) (restrictToTuples s) (𝟙 _)}
  (hσ₁ : σ ≫ π₁ _ _ _ = 𝟙 _) {G : tupleFamily X ⟶ representationFamily X W}
  (hσ₀ : σ ≫ π₀ _ _ _ = G) (hσ : ∀ y, IsFinalOver (π₁ _ _ _) (σ.app _ y))

include hσ₁ hσ₀ hσ

/-- **The convolution of the representations induced from structure sheaves is split.** -/
theorem isSplitOver_inducedUnits
    (hH : IsExteriorSection (indexFunctor (representationFamily.proj X W)) (inducedUnits G))
    (F : OneLabelFunctor C (indexFunctor (representationFamily.proj X W))) {Λ : Type*} {V : Λ → C}
    {κ : ∀ l, F.toFunctor.obj (V l) ⟶ (inducedUnits G).obj (steps 1)}
    (hκ : ∀ l, (indexFunctor (representationFamily.proj X W)).IsHomLift (𝟙 (steps 1)) (κ l))
    (hs : KeepsSums (indexFunctor (representationFamily.proj X W)) κ)
    (i : (mapHo (restrictToTuples s)).obj (F.toFunctor.obj (𝟙_ C)) ≅
      (nerveHoFunctor (unitTuples X)).obj (steps 1))
    (hi : (indexFunctor (tupleFamily.proj X)).IsHomLift (𝟙 (steps 1)) i.hom) :
    IsSplitOver (indexFunctor (representationFamily.proj X W)) convolvePair
      ((inducedUnits G).map convolvePair) := by
  obtain ⟨c, hc⟩ := exists_natTrans_inducedUnits s hσ₁ hσ₀ hσ
  exact hH.isSplitOver_map_convolvePair (hasSheafTuples_representationPoints X W).hasTuples
    (mapHo_restrictToTuples_comp s) (keepsAt_restrictToTuples s) (hasUnitArrows_unitTuples X) c hc F
    hκ hs i hi

end SatakeTheory

end
