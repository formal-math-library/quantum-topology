/-
Simplicial sets placed in one direction of a multi-index.
-/
import Canon.AlgebraicTopology.SimplicialSpace.SmoothDCategory.Globular
import Canon.Lemmas.SimplicialPresheaf.SegalLocal

/-! # A simplicial set in one direction

A simplicial set can be placed in one of the directions of `Δ^ι`. These lemmas say when the
presheaf obtained is local for maps placed in all the directions, and for the globular maps. -/

open CategoryTheory Limits Opposite Simplicial

noncomputable section

namespace CategoryTheory.DiscretePresheaf

variable {ι : Type}

/-- Splitting off the `k`th entry of a multi-index is full: a map is given by its components. -/
theorem full_splitEntry (k : ι) : ((Multisimplex.restrict ({k}ᶜ : Set ι)).op.prod'
    (Pi.eval (fun _ => SimplexCategory) k).op).Full := by
  refine ⟨fun {x y} f => ⟨Quiver.Hom.op (glueHom k f.2.unop f.1.unop), ?_⟩⟩
  refine Prod.ext (Quiver.Hom.unop_inj (funext fun i => ?_)) (Quiver.Hom.unop_inj ?_)
  · exact glueHom_of_ne k _ _ i
  · exact glueHom_self k _ _

/-- Splitting off the `k`th entry of a multi-index is essentially surjective: an index with given
entries exists. -/
theorem essSurj_splitEntry (k : ι) : ((Multisimplex.restrict ({k}ᶜ : Set ι)).op.prod'
    (Pi.eval (fun _ => SimplexCategory) k).op).EssSurj := by
  classical
  refine ⟨fun y => ⟨op fun i => if h : i = k then y.2.unop else y.1.unop ⟨i, h⟩, ⟨eqToIso ?_⟩⟩⟩
  refine Prod.ext (congrArg op (funext fun i => ?_)) (congrArg op ?_)
  · exact dif_neg i.2
  · exact dif_pos rfl

/-- The simplicial set `X` in the `k`th direction: the presheaf on `Δ^ι` with the set `X_a` at an
index with `k`th entry `a`, as a discrete simplicial set. -/
abbrev inDirection (k : ι) (X : SSet.{0}) : (ι → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  ((Pi.eval (fun _ : ι => SimplexCategory) k).op ⋙ X) ⋙ Functor.const SimplexCategoryᵒᵖ

/-- The maps `Y_c ⊠ w`, with `w` in `W` placed in one of the directions of `Δ^ι`. -/
abbrev directionProducts (ι : Type) (W : MorphismProperty (SimplexCategoryᵒᵖ ⥤ SSet.{0})) :
    MorphismProperty ((ι → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) :=
  ⨆ k : ι, MorphismProperty.externalProducts (Multisimplex.restrict ({k}ᶜ : Set ι)).op
    (Pi.eval (fun _ => SimplexCategory) k).op discreteCorepr W

/-- A simplicial set `X` in the `k`th direction sees the maps `Y_c ⊠ w` as weak equivalences if `X`
and the constant simplicial sets see every `w` as a bijection on maps. -/
theorem weakEquivalences_of_directionProducts (k : ι) (X : SSet.{0})
    (W : MorphismProperty (SimplexCategoryᵒᵖ ⥤ SSet.{0}))
    (hX : ∀ ⦃A B : SimplexCategoryᵒᵖ ⥤ SSet.{0}⦄ (s : A ⟶ B), W s → Function.Bijective
      fun ψ : B ⟶ X ⋙ Functor.const SimplexCategoryᵒᵖ => s ≫ ψ)
    (hconst : ∀ (T : Type) ⦃A B : SimplexCategoryᵒᵖ ⥤ SSet.{0}⦄ (s : A ⟶ B), W s →
      Function.Bijective fun ψ : B ⟶ (Functor.const SimplexCategoryᵒᵖ).obj T ⋙
        Functor.const SimplexCategoryᵒᵖ => s ≫ ψ)
    ⦃A B : (ι → SimplexCategory)ᵒᵖ ⥤ SSet.{0}⦄ (s : A ⟶ B) (hs : directionProducts ι W s) :
    SSet.weakEquivalences (SimplicialPresheaf.mappingSpacePrecomp s (inDirection k X)) := by
  obtain ⟨k', hk'⟩ := (MorphismProperty.iSup_iff _ _).1 hs
  have := full_splitEntry k'
  have := essSurj_splitEntry k'
  by_cases e : k = k'
  · subst e
    exact weakEquivalences_mappingSpacePrecomp_of_externalProducts
      (Multisimplex.restrict ({k}ᶜ : Set ι)).op (Pi.eval (fun _ => SimplexCategory) k).op
      (Prod.snd _ _ ⋙ X) W (fun _ _ _ s hs => hX s hs) s hk'
  · refine weakEquivalences_mappingSpacePrecomp_of_externalProducts
      (Multisimplex.restrict ({k'}ᶜ : Set ι)).op (Pi.eval (fun _ => SimplexCategory) k').op
      (Prod.fst _ _ ⋙ (Pi.eval (fun _ : ↥({k'}ᶜ : Set ι) => SimplexCategory) ⟨k, e⟩).op ⋙ X) W
      (fun c A B s hs => ?_) s hk'
    have e' : Prod.sectR c SimplexCategoryᵒᵖ ⋙ Prod.fst _ _ ⋙
        (Pi.eval (fun _ : ↥({k'}ᶜ : Set ι) => SimplexCategory) ⟨k, e⟩).op ⋙ X =
        (Functor.const SimplexCategoryᵒᵖ).obj (X.obj (op (c.unop ⟨k, e⟩))) :=
      Functor.ext (fun _ => rfl) fun _ _ _ => by
        simp only [Functor.const_obj_obj, Functor.const_obj_map]
        exact X.map_id _
    rw [e']
    exact hconst _ s hs

/-- Conversely, a simplicial set `X` sees `w` as a bijection on maps if `X` in the `k`th direction
sees `Y_c ⊠ w`, placed in the `k`th direction, as a weak equivalence for every `c`. -/
theorem bijective_of_directionProducts (k : ι) (X : SSet.{0})
    (W : MorphismProperty (SimplexCategoryᵒᵖ ⥤ SSet.{0}))
    (hZ : ∀ ⦃A B : (ι → SimplexCategory)ᵒᵖ ⥤ SSet.{0}⦄ (s : A ⟶ B), directionProducts ι W s →
      SSet.weakEquivalences (SimplicialPresheaf.mappingSpacePrecomp s (inDirection k X)))
    ⦃A B : SimplexCategoryᵒᵖ ⥤ SSet.{0}⦄ (s : A ⟶ B) (hs : W s) :
    Function.Bijective fun ψ : B ⟶ X ⋙ Functor.const SimplexCategoryᵒᵖ => s ≫ ψ := by
  have := full_splitEntry k
  have := essSurj_splitEntry k
  exact (bijective_whiskerLeft_extReprMap_comp_iff
    (op fun _ => ⦋0⦌ : (↥({k}ᶜ : Set ι) → SimplexCategory)ᵒᵖ)
    (Prod.snd (↥({k}ᶜ : Set ι) → SimplexCategory)ᵒᵖ SimplexCategoryᵒᵖ ⋙ X)
    (Multisimplex.restrict ({k}ᶜ : Set ι)).op (Pi.eval (fun _ => SimplexCategory) k).op s).1
    ((weakEquivalences_mappingSpacePrecomp_iff _ _).1
      (hZ _ ((MorphismProperty.iSup_iff _ _).2 ⟨k, MorphismProperty.ofHoms.mk
        (⟨op fun _ => ⦋0⦌, ⟨Arrow.mk s, hs⟩⟩ : (↥({k}ᶜ : Set ι) → SimplexCategory)ᵒᵖ ×
            {f : Arrow (SimplexCategoryᵒᵖ ⥤ SSet.{0}) // W f.hom})⟩)))

/-- A simplicial set sees the Segal maps and the completeness map as bijections on maps if and only
if its simplices compose uniquely and every map to it from the nerve of the groupoid with two
isomorphic objects factors through the point in exactly one way. -/
theorem bijective_of_rezkLocalizingMaps_iff (X : SSet.{0}) :
    (∀ ⦃A B : SimplexCategoryᵒᵖ ⥤ SSet.{0}⦄ (s : A ⟶ B), SimplicialPresheaf.rezkLocalizingMaps s →
      Function.Bijective fun ψ : B ⟶ X ⋙ Functor.const SimplexCategoryᵒᵖ => s ≫ ψ) ↔
      (∀ (a b : ℕ) (p : X _⦋a⦌) (q : X _⦋b⦌),
        X.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ (Fin.last a)).op p =
          X.map (SimplexCategory.const ⦋0⦌ ⦋b⦌ 0).op q →
        ∃! z : X _⦋a + b⦌, X.map (SimplexCategory.subinterval 0 a (by omega)).op z = p ∧
          X.map (SimplexCategory.subinterval a b le_rfl).op z = q) ∧
        Function.Bijective fun v : Δ[0] ⟶ X =>
          SSet.stdSimplex.isTerminalObj₀.from SSet.coherentIso ≫ v := by
  constructor
  · exact fun h => ⟨fun a b => (bijective_comp_deltaSegalLocalizer_iff X a b).1
      (h _ (Or.inl (MorphismProperty.ofHoms.mk ((a, b) : ℕ × ℕ)))),
      (bijective_whiskerRight_comp_iff _ _).1 (h _ (Or.inr (MorphismProperty.ofHoms.mk ())))⟩
  · rintro ⟨hseg, hcomp⟩ A B s (⟨⟨a, b⟩⟩ | ⟨⟨⟩⟩)
    · exact (bijective_comp_deltaSegalLocalizer_iff _ a b).2 (hseg a b)
    · exact (bijective_whiskerRight_comp_iff _ _).2 hcomp

/-- Composition with an equality of objects does not matter for the bijectivity of an operator. -/
theorem bijective_map_comp_eqToHom_iff (X : SSet.{0}) {a b c : SimplexCategory} (f : a ⟶ b)
    (e : b = c) {g : a ⟶ c} (hg : g = f ≫ eqToHom e) :
    Function.Bijective (X.map g.op) ↔ Function.Bijective (X.map f.op) := by
  subst e
  rw [hg, eqToHom_refl, Category.comp_id]

/-- A simplicial set `X` in the `k`th direction sees the globular map of the index `m` as a weak
equivalence if and only if `m` has no entry `[0]` before the `k`th or else `X_0 → X_a` is a
bijection, where `[a]` is the `k`th entry. -/
theorem weakEquivalences_globularMap_iff {d : ℕ} (k : Fin d) (X : SSet.{0}) (m : Multisimplex d) :
    SSet.weakEquivalences
        (SimplicialPresheaf.mappingSpacePrecomp (Multisimplex.globularMap m) (inDirection k X)) ↔
      ((∃ i < k, (m i).len = 0) →
        Function.Bijective (X.map (SimplexCategory.const (m k) ⦋0⦌ 0).op)) := by
  refine (weakEquivalences_mappingSpacePrecomp_coyoneda_iff (Multisimplex.toGlobularize m).op
    ((Pi.eval (fun _ => SimplexCategory) k).op ⋙ X)).trans ?_
  by_cases h : ∃ i < k, (m i).len = 0
  · exact (bijective_map_comp_eqToHom_iff X (SimplexCategory.const (m k) ⦋0⦌ 0) (if_pos h).symm
      (dif_pos h)).trans ⟨fun h' _ => h', fun h' => h' h⟩
  · refine (bijective_map_comp_eqToHom_iff X (𝟙 (m k)) (if_neg h).symm
      ((dif_neg h).trans (Category.id_comp _).symm)).trans (iff_of_true ?_ fun h' => absurd h' h)
    rw [op_id, X.map_id]
    exact Function.bijective_id

end CategoryTheory.DiscretePresheaf
