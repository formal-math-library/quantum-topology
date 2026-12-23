import Canon.LanglandsStatement.LocalSystem
import Canon.Lemmas.DerivedGeometry.IndProper.CoverSheaves
import Canon.Lemmas.DerivedGeometry.IndProper.FunctorUnionSheaves
import Canon.Lemmas.DerivedGeometry.IndProper.PointwiseEquivalences
import Canon.Lemmas.DerivedGeometry.QCohSmall.BasicCoverDescent
import Canon.Lemmas.DerivedGeometry.SchemeChartPoints

/-!
# Crystals on a scheme covered by two open subschemes

A functor of points that is covered by two open subfunctors has the crystals of their union, and
these glue from the crystals on the two along those on the intersection. An example are a scheme and
two open subschemes that cover it.

## Main results

* `DerivedGeometry.isEquivalence_sheafPullback_iSup`: unions.
* `DerivedGeometry.exists_gluedPair_functor`: functors of points.
* `DerivedGeometry.exists_gluedPair_scheme`: schemes.
-/

universe u v

open CategoryTheory Limits SSet Simplicial Opposite AlgebraicGeometry

noncomputable section

namespace CategoryTheory.Triangulated.GluedPair

variable {C C' : Type*} [Category* C] [Category* C'] {C₀ C₁ C₀₁ : Type*} [Category* C₀]
  [Category* C₁] [Category* C₀₁] {R₀ : C ⥤ C₀} {R₁ : C ⥤ C₁} {S₀ : C₀ ⥤ C₀₁} {S₁ : C₁ ⥤ C₀₁}

/-- A pair is glued after an equivalence. -/
@[simps iso] def ofEquivalence (P : GluedPair R₀ R₁ S₀ S₁) (E : C' ⥤ C) [E.IsEquivalence] :
    GluedPair (E ⋙ R₀) (E ⋙ R₁) S₀ S₁ where
  iso X := P.iso (E.obj X)
  natural f := P.natural (E.map f)
  lift f₀ f₁ h := by
    obtain ⟨f, hf₀, hf₁⟩ := P.lift f₀ f₁ h
    obtain ⟨g, rfl⟩ := E.map_surjective f
    exact ⟨g, hf₀, hf₁⟩
  detect f h₀ h₁ :=
    have := P.detect (E.map f) h₀ h₁
    isIso_of_reflects_iso f E
  glue X₀ X₁ φ := by
    obtain ⟨X, α, β, h⟩ := P.glue X₀ X₁ φ
    let i := E.objObjPreimageIso X
    refine ⟨E.objPreimage X, R₀.mapIso i ≪≫ α, R₁.mapIso i ≪≫ β, ?_⟩
    have hi := P.natural i.hom
    simp only [Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp, Category.assoc, h]
    exact (reassoc_of% hi) _

/-- Glued pairs of equal functors, with agreement by identifications. -/
theorem exists_of_eq {R₀' : C ⥤ C₀} {R₁' : C ⥤ C₁} (h₀ : R₀ = R₀') (h₁ : R₁ = R₁')
    (P : GluedPair R₀ R₁ S₀ S₁) (hP : ∀ M, ∃ h, P.iso M = eqToIso h) :
    ∃ P' : GluedPair R₀' R₁' S₀ S₁, ∀ M, ∃ h, P'.iso M = eqToIso h := by
  subst h₀ h₁
  exact ⟨P, hP⟩

end CategoryTheory.Triangulated.GluedPair

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

section

variable {F F₀ F₁ F₀₁ : CommAlgCat.{u} k ⥤ Type u} {α : F₀ ⟶ F} {β : F₁ ⟶ F} {a : F₀₁ ⟶ F₀}
  {b : F₀₁ ⟶ F₁}

theorem mono_points_deRhamOfFunctor_map {F G : CommAlgCat.{u} k ⥤ Type u} {α : F ⟶ G}
    (h : ∀ R, Function.Injective (α.app R)) :
    Mono (Prestack.Hom.points (deRhamOfFunctor.map α)) :=
  mono_deRhamMap_ofFunctorMap α h

/-- The points of the de Rham prestack of a functor covered by two subfunctors. -/
theorem exists_points_deRhamOfFunctor (hα : ∀ R, Function.Injective (α.app R))
    (hβ : ∀ R, Function.Injective (β.app R))
    (hcov : ∀ R x, (∃ y, α.app R y = x) ∨ ∃ y, β.app R y = x) (Δ : SimplexCategoryᵒᵖ)
    (x : (deRhamOfFunctor.obj F).points.obj Δ) :
    (∃ y, (Prestack.Hom.points (deRhamOfFunctor.map α)).app Δ y = x) ∨
      ∃ y, (Prestack.Hom.points (deRhamOfFunctor.map β)).app Δ y = x := by
  let σ : ComposableArrows F.Elements Δ.unop.len := x.1.1
  have key {G : CommAlgCat.{u} k ⥤ Type u} {γ : G ⟶ F} (hγ : ∀ R, Function.Injective (γ.app R))
      (h : ∃ a, γ.app (σ.obj 0).1 a = (σ.obj 0).2) :
      ∃ y, (Prestack.Hom.points (deRhamOfFunctor.map γ)).app Δ y = x := by
    obtain ⟨a, ha⟩ := h
    refine (range_deRhamMap_ofFunctorMap _ hγ).ge Δ fun v => ?_
    let f := σ.map (homOfLE (Fin.zero_le (v.toOrderHom 0)) : (0 : Fin _) ⟶ v.toOrderHom 0)
    refine ⟨G.map f.1 a, ?_⟩
    change γ.app (σ.obj (v.toOrderHom 0)).1 _ = (σ.obj (v.toOrderHom 0)).2
    rw [NatTrans.naturality_apply, ha]
    exact f.2
  exact (hcov _ (σ.obj 0).2).imp (key hα) (key hβ)

/-- The intersection of two subfunctors on points of the de Rham prestack. -/
theorem exists_points_inter_deRhamOfFunctor (w : a ≫ α = b ≫ β)
    (hα : ∀ R, Function.Injective (α.app R)) (hβ : ∀ R, Function.Injective (β.app R))
    (ha : ∀ R, Function.Injective (a.app R))
    (hint : ∀ R x y, α.app R x = β.app R y → ∃ p, a.app R p = x ∧ b.app R p = y)
    (Δ : SimplexCategoryᵒᵖ) (x : (deRhamOfFunctor.obj F₀).points.obj Δ)
    (y : (deRhamOfFunctor.obj F₁).points.obj Δ)
    (h : (Prestack.Hom.points (deRhamOfFunctor.map α)).app Δ x =
      (Prestack.Hom.points (deRhamOfFunctor.map β)).app Δ y) :
    ∃ p, (Prestack.Hom.points (deRhamOfFunctor.map a)).app Δ p = x ∧
      (Prestack.Hom.points (deRhamOfFunctor.map b)).app Δ p = y :=
  Types.exists_of_isPullback ((isPullback_deRhamMap_ofFunctorMap w ha hα hβ hint).map
    ((evaluation _ _).obj Δ)) x y h

theorem deRhamOfFunctor_square (w : a ≫ α = b ≫ β) :
    deRhamOfFunctor.map a ≫ deRhamOfFunctor.map α =
      deRhamOfFunctor.map b ≫ deRhamOfFunctor.map β := by
  rw [← Functor.map_comp, w, Functor.map_comp]

variable [Algebra ℚ k]

/-- **A union of opens covering a functor over reduced algebras has its sheaves.** -/
theorem isEquivalence_sheafPullback_iSup {ι : Type v} (P : ι → Subfunctor F)
    (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hP : ∀ (R : CommAlgCat.{u} k), IsReduced R → ∀ x : F.obj R,
      ∃ W : ι → TopologicalSpace.Opens (PrimeSpectrum R), (∀ p, ∃ a, p ∈ W a) ∧
        ∀ a {S : CommAlgCat.{u} k} (g : R ⟶ S), IsReduced S → (F.map g x ∈ (P a).obj S ↔
          Set.range (PrimeSpectrum.comap g.hom.toRingHom) ⊆ (W a : Set _))) :
    (Prestack.sheafPullback (deRhamOfFunctor.map (⨆ a, P a).ι)).IsEquivalence := by
  have := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have := quasicategory_moduleFamily k
  let X := deRhamOfFunctor.obj F
  let i := deRhamOfFunctor.map (⨆ a, P a).ι
  have h := isEquivalence_sheafPullback_mapLeft_iSup P hT descends_unitArrows_toAnimated hP
    (𝟙 X) (Category.comp_id i)
  have h₁ {U : Prestack k} (f : U ⟶ X) :
      (Prestack.sheafPullback (Prestack.fibreProduct.fst f (𝟙 X))).IsEquivalence :=
    (Prestack.isPointwiseEquivalence_of_rlp
      ((Prestack.isPointwiseEquivalence_id X).rlp_monomorphisms_fst f)).isEquivalence_qcohHo_map
  have e : Prestack.sheafPullback i ⋙ Prestack.sheafPullback (Prestack.fibreProduct.fst i (𝟙 X)) =
      Prestack.sheafPullback (Prestack.fibreProduct.fst (𝟙 X) (𝟙 X)) ⋙ Prestack.sheafPullback
        (Prestack.fibreProduct.mapLeft (g := 𝟙 X) i (Category.comp_id i)) := by
    rw [← Prestack.sheafPullback_comp, ← Prestack.sheafPullback_comp,
      Prestack.fibreProduct.mapLeft_fst]
  have := h₁ i
  have := h₁ (𝟙 X)
  have : (Prestack.sheafPullback i ⋙
      Prestack.sheafPullback (Prestack.fibreProduct.fst i (𝟙 X))).IsEquivalence := by
    rw [e]
    infer_instance
  exact Functor.isEquivalence_of_comp_right _
    (Prestack.sheafPullback (Prestack.fibreProduct.fst i (𝟙 X)))

/-- **Sheaves on a functor covered by two subfunctors glue**, the agreement being the strict one. -/
theorem exists_gluedPair_of_forall (w : a ≫ α = b ≫ β)
    (hα : ∀ R, Function.Injective (α.app R)) (hβ : ∀ R, Function.Injective (β.app R))
    (ha : ∀ R, Function.Injective (a.app R)) (hb : ∀ R, Function.Injective (b.app R))
    (hint : ∀ R x y, α.app R x = β.app R y → ∃ p, a.app R p = x ∧ b.app R p = y)
    (hcov : ∀ R x, (∃ y, α.app R y = x) ∨ ∃ y, β.app R y = x) :
    ∃ P : Triangulated.GluedPair (Prestack.sheafPullback (deRhamOfFunctor.map α))
      (Prestack.sheafPullback (deRhamOfFunctor.map β))
      (Prestack.sheafPullback (deRhamOfFunctor.map a))
      (Prestack.sheafPullback (deRhamOfFunctor.map b)), ∀ M,
        P.iso M = eqToIso (Functor.congr_obj (Prestack.sheafPullback_square
          (deRhamOfFunctor_square w)) M) := by
  have := mono_points_deRhamOfFunctor_map hα
  have := mono_points_deRhamOfFunctor_map hβ
  have := mono_points_deRhamOfFunctor_map hb
  exact Prestack.exists_gluedPair _ _ _ _ (deRhamOfFunctor_square w)
    (exists_points_deRhamOfFunctor hα hβ hcov)
    (exists_points_inter_deRhamOfFunctor w hα hβ ha hint)

/-- **Sheaves on a functor covered by two opens glue**, the agreement being the strict one. -/
theorem exists_gluedPair_functor (hT : InfinityCat.IsEquivalence (toAnimated k))
    (w : a ≫ α = b ≫ β) (hα : ∀ R, Function.Injective (α.app R))
    (hβ : ∀ R, Function.Injective (β.app R)) (ha : ∀ R, Function.Injective (a.app R))
    (hb : ∀ R, Function.Injective (b.app R))
    (hint : ∀ R x y, α.app R x = β.app R y → ∃ p, a.app R p = x ∧ b.app R p = y)
    (hcov : ∀ R : CommAlgCat.{u} k, IsReduced R → ∀ x : F.obj R,
      ∃ W₀ W₁ : TopologicalSpace.Opens (PrimeSpectrum R), (∀ p, p ∈ W₀ ∨ p ∈ W₁) ∧
        ∀ {S : CommAlgCat.{u} k} (g : R ⟶ S),
          ((∃ y, α.app S y = F.map g x) ↔
            Set.range (PrimeSpectrum.comap g.hom.toRingHom) ⊆ (W₀ : Set _)) ∧
          ((∃ y, β.app S y = F.map g x) ↔
            Set.range (PrimeSpectrum.comap g.hom.toRingHom) ⊆ (W₁ : Set _))) :
    ∃ P : Triangulated.GluedPair (Prestack.sheafPullback (deRhamOfFunctor.map α))
      (Prestack.sheafPullback (deRhamOfFunctor.map β))
      (Prestack.sheafPullback (deRhamOfFunctor.map a))
      (Prestack.sheafPullback (deRhamOfFunctor.map b)), ∀ M,
        P.iso M = eqToIso (Functor.congr_obj (Prestack.sheafPullback_square
          (deRhamOfFunctor_square w)) M) := by
  let P : Bool → Subfunctor F := fun c => cond c (Subfunctor.range β) (Subfunctor.range α)
  let G := (⨆ c, P c).toFunctor
  let α' : F₀ ⟶ G := Subfunctor.lift α (le_iSup P false)
  let β' : F₁ ⟶ G := Subfunctor.lift β (le_iSup P true)
  have w' : a ≫ α' = b ≫ β' := by
    rw [← cancel_mono (⨆ c, P c).ι]
    exact w
  obtain ⟨Q, hQ⟩ := exists_gluedPair_of_forall w' (fun R x y h => hα R (congrArg Subtype.val h))
    (fun R x y h => hβ R (congrArg Subtype.val h)) ha hb
    (fun R x y h => hint R x y (congrArg Subtype.val h)) (fun R x => by
      have hx : x.1 ∈ (⨆ c, P c).obj R := x.2
      obtain ⟨c, hc⟩ := Set.mem_iUnion.1
        ((congrArg (fun S => x.1 ∈ S) (Subfunctor.iSup_obj _ R)).mp hx)
      cases c
      · obtain ⟨y, hy⟩ := hc
        exact Or.inl ⟨y, Subtype.ext hy⟩
      · obtain ⟨y, hy⟩ := hc
        exact Or.inr ⟨y, Subtype.ext hy⟩)
  have := isEquivalence_sheafPullback_iSup P hT (fun R hR x => by
    obtain ⟨W₀, W₁, hW, h⟩ := hcov R hR x
    refine ⟨fun c => cond c W₁ W₀, fun p => ?_, fun c S g _ => ?_⟩
    · obtain h | h := hW p
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
    · cases c
      · exact (h g).1
      · exact (h g).2)
  have h₀ : Prestack.sheafPullback (deRhamOfFunctor.map (⨆ c, P c).ι) ⋙
      Prestack.sheafPullback (deRhamOfFunctor.map α') =
        Prestack.sheafPullback (deRhamOfFunctor.map α) :=
    (Prestack.sheafPullback_comp _ _).symm
  have h₁ : Prestack.sheafPullback (deRhamOfFunctor.map (⨆ c, P c).ι) ⋙
      Prestack.sheafPullback (deRhamOfFunctor.map β') =
        Prestack.sheafPullback (deRhamOfFunctor.map β) :=
    (Prestack.sheafPullback_comp _ _).symm
  obtain ⟨Q', hQ'⟩ := Triangulated.GluedPair.exists_of_eq h₀ h₁ (Q.ofEquivalence _)
    fun M => ⟨_, hQ _⟩
  exact ⟨Q', fun M => (hQ' M).choose_spec⟩

end

variable {W U₀ U₁ U₀₁ : Over (Spec (CommRingCat.of k))}

/-- The map of de Rham prestacks of a map of schemes. -/
abbrev schemeDeRhamMap {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y) :
    LanglandsStatement.schemeDeRham X ⟶ LanglandsStatement.schemeDeRham Y :=
  deRhamOfFunctor.map ((Scheme.schemePoints (CommRingCat.of k)).map f)

variable {i : U₀ ⟶ W} {j : U₁ ⟶ W} {a : U₀₁ ⟶ U₀} {b : U₀₁ ⟶ U₁}

theorem schemePoints_square (w : a ≫ i = b ≫ j) :
    (Scheme.schemePoints (CommRingCat.of k)).map a ≫ (Scheme.schemePoints _).map i =
      (Scheme.schemePoints _).map b ≫ (Scheme.schemePoints _).map j := by
  rw [← Functor.map_comp, w, Functor.map_comp]

theorem schemeDeRhamMap_square (w : a ≫ i = b ≫ j) :
    schemeDeRhamMap a ≫ schemeDeRhamMap i = schemeDeRhamMap b ≫ schemeDeRhamMap j :=
  deRhamOfFunctor_square (schemePoints_square w)

/-- **Crystals on a scheme covered by two open subschemes glue**, the agreement being the strict
one. -/
theorem exists_gluedPair_scheme [Algebra ℚ k] [IsOpenImmersion i.left] [IsOpenImmersion j.left]
    (hT : InfinityCat.IsEquivalence (toAnimated k)) (sq : IsPullback a b i j)
    (hcov : ∀ x, x ∈ Set.range i.left ∨ x ∈ Set.range j.left) :
    ∃ P : Triangulated.GluedPair (Prestack.sheafPullback (schemeDeRhamMap i))
      (Prestack.sheafPullback (schemeDeRhamMap j)) (Prestack.sheafPullback (schemeDeRhamMap a))
      (Prestack.sheafPullback (schemeDeRhamMap b)), ∀ M,
        P.iso M = eqToIso (Functor.congr_obj (Prestack.sheafPullback_square
          (schemeDeRhamMap_square sq.w)) M) := by
  have : Mono i := (Over.forget _).mono_of_mono_map (inferInstanceAs (Mono i.left))
  have : Mono j := (Over.forget _).mono_of_mono_map (inferInstanceAs (Mono j.left))
  have : Mono a := MorphismProperty.of_isPullback (P := .monomorphisms _) sq.flip ‹Mono j›
  have : Mono b := MorphismProperty.of_isPullback (P := .monomorphisms _) sq ‹Mono i›
  refine exists_gluedPair_functor hT (schemePoints_square sq.w)
    (Scheme.injective_schemePoints_map i) (Scheme.injective_schemePoints_map j)
    (Scheme.injective_schemePoints_map a) (Scheme.injective_schemePoints_map b)
    (fun R x y h => ?_) fun R _ x => ?_
  · exact ⟨sq.lift x y h, sq.lift_fst _ _ _, sq.lift_snd _ _ _⟩
  · obtain ⟨V₀, h₀, h₀'⟩ := Scheme.exists_open_schemePoints i R x
    obtain ⟨V₁, h₁, h₁'⟩ := Scheme.exists_open_schemePoints j R x
    exact ⟨V₀, V₁, fun p => (hcov (x.left p)).imp (h₀ p).2 (h₁ p).2, fun g => ⟨h₀' g, h₁' g⟩⟩

end DerivedGeometry

end
