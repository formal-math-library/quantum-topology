import Canon.AlgebraicTopology.SimplicialSpace.SmoothDCategory.Multiple
import Canon.Lemmas.SimplicialPresheaf.External

/-! # Levelwise discrete local objects for Segal's Γ-maps and Rezk's Δ-maps

A Γ-set whose Segal maps are bijections, made levelwise discrete, sees Segal's Γ-maps as
bijections on maps; a constant Δ-set sees Rezk's maps as bijections on maps. Pulled back to
`Γ × Δ^ι`, such a Γ-set is local for the external products `Y_c ⊠ w` of both kinds. The Γ-set of
subsets `⟨k⟩ ↦ 𝒫{1, …, k}` is one. -/

open CategoryTheory Limits MonoidalCategory Opposite Simplicial

noncomputable section

namespace CategoryTheory.DiscretePresheaf

open FinPointed

section Subsets

/-- The direct image of a subset of `{1, …, a}` under a pointed map `⟨a⟩ → ⟨b⟩`: the points sent
to the basepoint are forgotten. -/
def subsetPush {a b : FinPointed} (f : a ⟶ b) (S : Set (Fin a)) : Set (Fin b) :=
  {j | ∃ i ∈ S, f.hom.toFun (some i) = some j}

/-- The Γ-set of subsets, `⟨k⟩ ↦ 𝒫{1, …, k}`, a pointed map acting by direct image: the Γ-set
of the commutative monoid of truth values under `or`. -/
def subsetGamma : GammaObject Type where
  obj n := Set (Fin n)
  map f := TypeCat.ofHom (subsetPush f)
  map_id a := by
    ext S j
    change (∃ i ∈ S, some i = some j) ↔ j ∈ S
    simp
  map_comp {a b c} f g := by
    ext S m
    change (∃ i ∈ S, g.hom.toFun (f.hom.toFun (some i)) = some m) ↔
      ∃ j ∈ subsetPush f S, g.hom.toFun (some j) = some m
    constructor
    · rintro ⟨i, hi, h⟩
      rcases hf : f.hom.toFun (some i) with _ | j
      · rw [hf, g.hom.map_point] at h
        exact absurd h (by simp)
      · exact ⟨j, ⟨i, hi, hf⟩, hf ▸ h⟩
    · rintro ⟨j, ⟨i, hi, hf⟩, h⟩
      exact ⟨i, hi, hf ▸ h⟩

/-- Keeping the first `k` points: the direct image under `collapseLeft` is the trace on the
first block. -/
theorem subsetPush_collapseLeft (k l : ℕ) (S : Set (Fin (k + l))) :
    subsetPush (collapseLeft k l) S = {j : Fin k | Fin.castAdd l j ∈ S} := by
  ext j
  change (∃ i ∈ S, (collapseLeft k l).hom.toFun (some i) = some j) ↔ Fin.castAdd l j ∈ S
  constructor
  · rintro ⟨i, hi, h⟩
    induction i using Fin.addCases with
    | left i =>
      have h' : some i = some j := by simpa [collapseLeft, ofPartial] using h
      exact Option.some.inj h' ▸ hi
    | right i => simp [collapseLeft, ofPartial] at h
  · intro h
    exact ⟨_, h, by simp [collapseLeft, ofPartial]⟩

/-- Keeping the last `l` points: the direct image under `collapseRight` is the trace on the
second block. -/
theorem subsetPush_collapseRight (k l : ℕ) (S : Set (Fin (k + l))) :
    subsetPush (collapseRight k l) S = {j : Fin l | Fin.natAdd k j ∈ S} := by
  ext j
  change (∃ i ∈ S, (collapseRight k l).hom.toFun (some i) = some j) ↔ Fin.natAdd k j ∈ S
  constructor
  · rintro ⟨i, hi, h⟩
    induction i using Fin.addCases with
    | left i => simp [collapseRight, ofPartial] at h
    | right i =>
      have h' : some i = some j := by simpa [collapseRight, ofPartial] using h
      exact Option.some.inj h' ▸ hi
  · intro h
    exact ⟨_, h, by simp [collapseRight, ofPartial]⟩

/-- A subset of a disjoint union is a pair of subsets: the two traces determine it and can be
prescribed. -/
theorem bijective_subsetPush_collapse (k l : ℕ) :
    Function.Bijective fun S : Set (Fin (k + l)) =>
      (subsetPush (collapseLeft k l) S, subsetPush (collapseRight k l) S) := by
  constructor
  · intro S S' h
    simp only [subsetPush_collapseLeft, subsetPush_collapseRight, Prod.mk.injEq] at h
    ext i
    induction i using Fin.addCases with
    | left i => exact Set.ext_iff.1 h.1 i
    | right i => exact Set.ext_iff.1 h.2 i
  · rintro ⟨U, V⟩
    refine ⟨{i | Fin.addCases (motive := fun _ => Prop) (fun j => j ∈ U) (fun j => j ∈ V) i},
      ?_⟩
    simp only [subsetPush_collapseLeft, subsetPush_collapseRight]
    refine Prod.ext (Set.ext fun j => ?_) (Set.ext fun j => ?_)
    · simp
    · simp

/-- The Segal maps of the Γ-set of subsets are bijections. -/
theorem bijective_subsetGamma_collapse (k l : ℕ) :
    Function.Bijective fun S : subsetGamma.obj (of (k + l)) =>
      (subsetGamma.map (collapseLeft k l) S, subsetGamma.map (collapseRight k l) S) :=
  bijective_subsetPush_collapse k l

/-- The value of the Γ-set of subsets at `⟨0⟩` is a point. -/
theorem nonempty_unique_subsetGamma_zero : Nonempty (Unique (subsetGamma.obj (of 0))) :=
  ⟨(Set.uniqueEmpty : Unique (Set (Fin 0)))⟩

/-- Both singletons of `{1, 2}` have the whole of `{1}` as direct image under the fold map. -/
theorem subsetPush_fold_singleton (i : Fin 2) :
    subsetPush (fold 2) ({i} : Set (Fin 2)) = Set.univ := by
  ext j
  change (∃ i' ∈ ({i} : Set (Fin 2)), (fold 2).hom.toFun (some i') = some j) ↔ j ∈ Set.univ
  have hj : j = 0 := Subsingleton.elim _ _
  simp [fold, ofPartial, hj]

/-- The multiplication `𝒫{1, 2} → 𝒫{1}` of the Γ-set of subsets is not injective: both
singletons go to the whole of `{1}`. -/
theorem not_injective_subsetGamma_map_fold :
    ¬ Function.Injective (subsetGamma.map (fold 2)) := by
  intro h
  have e : ({0} : Set (Fin 2)) = {1} :=
    h ((subsetPush_fold_singleton 0).trans (subsetPush_fold_singleton 1).symm)
  have h01 := Set.ext_iff.1 e 0
  simp at h01

end Subsets

section Generators

/-- A Γ-set whose Segal maps `G⟨k+l⟩ → G⟨k⟩ × G⟨l⟩` are bijections and whose value at `⟨0⟩` is a
point, made levelwise discrete, sees Segal's Γ-maps `t_{k,l}` and `τ` as bijections on maps. -/
theorem bijective_comp_of_gammaLocalizingMaps (G : GammaObject Type)
    (h₁ : ∀ k l : ℕ, Function.Bijective fun g : G.obj (of (k + l)) =>
      (G.map (collapseLeft k l) g, G.map (collapseRight k l) g))
    (h₀ : Nonempty (Unique (G.obj (of 0)))) ⦃A B : GammaObject SSet.{0}⦄ (s : A ⟶ B)
    (hs : GammaObject.localizingMaps s) :
    Function.Bijective fun ψ : B ⟶ G ⋙ Functor.const SimplexCategoryᵒᵖ => s ≫ ψ := by
  rcases hs with ⟨⟨k, l⟩⟩ | ⟨⟨⟩⟩
  · refine bijective_comp_of_pushout_repr (ofPartial (m := k) (n := 0) fun _ => none)
      (ofPartial (m := l) (n := 0) fun _ => none) (collapseLeft k l) (collapseRight k l)
      (GammaObject.segalLocalizer k l) (pushout.inl_desc _ _ _) (pushout.inr_desc _ _ _) G
      (fun g g' e1 e2 => (h₁ k l).1 (Prod.ext e1 e2)) fun p q _ => ?_
    obtain ⟨g, hg⟩ := (h₁ k l).2 (p, q)
    exact ⟨g, (Prod.mk.inj hg).1, (Prod.mk.inj hg).2⟩
  · exact bijective_initial_to_comp_repr (of 0) G h₀

/-- A constant Δ-set, made levelwise discrete, sees Rezk's maps `φ_{a,b}` and `N(J) → Y_[0]` as
bijections on maps: their sources and targets are glued from connected simplicial sets. -/
theorem bijective_comp_of_rezkLocalizingMaps (T : Type)
    ⦃A B : SimplexCategoryᵒᵖ ⥤ SSet.{0}⦄ (s : A ⟶ B)
    (hs : SimplicialPresheaf.rezkLocalizingMaps s) :
    Function.Bijective fun ψ : B ⟶ (Functor.const SimplexCategoryᵒᵖ).obj T ⋙
      Functor.const SimplexCategoryᵒᵖ => s ≫ ψ := by
  have key : ∀ {X X' : SSet.{0}} (i : X ⟶ X') (_ : X _⦋0⦌), HasConstantMaps X →
      HasConstantMaps X' → Function.Bijective
        fun ψ : SimplicialPresheaf.discrete.obj X' ⟶ (Functor.const SimplexCategoryᵒᵖ).obj T ⋙
          Functor.const SimplexCategoryᵒᵖ => SimplicialPresheaf.discrete.map i ≫ ψ :=
    fun i x hX hX' => (bijective_whiskerRight_comp_iff i _).2
      (bijective_comp_of_hasConstantMaps i x hX hX' T)
  rcases hs with ⟨⟨a, b⟩⟩ | ⟨⟨⟩⟩
  · refine bijective_comp_of_pushout_of_bijective _ _ (SimplicialPresheaf.deltaSegalLocalizer a b)
      ?_ ?_
    · rw [SimplicialPresheaf.deltaSegalLocalizer, pushout.inl_desc]
      exact key _ (SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ 0)))
        (hasConstantMaps_stdSimplex a)
        (hasConstantMaps_stdSimplex (a + b))
    · exact (key _ (SSet.yonedaEquiv (𝟙 Δ[0])) (hasConstantMaps_stdSimplex 0)
        (hasConstantMaps_stdSimplex b)).1
  · exact key _ SSet.coherentIso.x₀ hasConstantMaps_coherentIso (hasConstantMaps_stdSimplex 0)

end Generators

section Index

variable {C : Type*} [Category* C]

variable {ι : Type} (k : ι)

/-- The map of multisimplices with a given component in the `k`th direction and given components
in the other directions. -/
def glueHom {m n : ι → SimplexCategory} (fk : m k ⟶ n k)
    (fo : ∀ i : ({k}ᶜ : Set ι), m i.1 ⟶ n i.1) : m ⟶ n := by
  classical
  exact fun i => if h : i = k then by subst h; exact fk else fo ⟨i, h⟩

/-- The `k`th component of `glueHom`. -/
theorem glueHom_self {m n : ι → SimplexCategory} (fk : m k ⟶ n k)
    (fo : ∀ i : ({k}ᶜ : Set ι), m i.1 ⟶ n i.1) : glueHom k fk fo k = fk := by
  simp [glueHom]

/-- The other components of `glueHom`. -/
theorem glueHom_of_ne {m n : ι → SimplexCategory} (fk : m k ⟶ n k)
    (fo : ∀ i : ({k}ᶜ : Set ι), m i.1 ⟶ n i.1) (i : ({k}ᶜ : Set ι)) :
    glueHom k fk fo i.1 = fo i := by
  have h : ¬ i.1 = k := i.2
  simp [glueHom, h]

/-- Splitting off the `k`th direction of `C × Δ^ι`, to `(C × Δ^{ι ∖ k}) × Δ`, is full: a map is
given by its components. -/
theorem full_splitDirection :
    (((𝟭 C).prod (Multisimplex.restrict ({k}ᶜ : Set ι)).op).prod'
      (Prod.snd C (ι → SimplexCategory)ᵒᵖ ⋙ (Pi.eval (fun _ => SimplexCategory) k).op)).Full := by
  refine ⟨fun {x y} f => ?_⟩
  refine ⟨(f.1.1, Quiver.Hom.op (glueHom k f.2.unop f.1.2.unop)), ?_⟩
  refine Prod.ext (Prod.ext rfl (Quiver.Hom.unop_inj (funext fun i => ?_)))
    (Quiver.Hom.unop_inj ?_)
  · exact glueHom_of_ne k _ _ i
  · exact glueHom_self k _ _

/-- Splitting off the `k`th direction of `C × Δ^ι` is essentially surjective: a multisimplex
with given `k`th entry and given other entries exists. -/
theorem essSurj_splitDirection :
    (((𝟭 C).prod (Multisimplex.restrict ({k}ᶜ : Set ι)).op).prod'
      (Prod.snd C (ι → SimplexCategory)ᵒᵖ ⋙
        (Pi.eval (fun _ => SimplexCategory) k).op)).EssSurj := by
  classical
  refine ⟨fun y => ⟨(y.1.1, op fun i => if h : i = k then y.2.unop else y.1.2.unop ⟨i, h⟩),
    ⟨eqToIso ?_⟩⟩⟩
  refine Prod.ext (Prod.ext rfl (congrArg op (funext fun i => ?_))) (congrArg op ?_)
  · exact dif_neg i.2
  · exact dif_pos rfl

end Index

section Local

variable {C D : Type} [SmallCategory C] [SmallCategory D]

/-- A Γ-set with bijective Segal maps, pulled back to `Γ × D` and made levelwise discrete, sees
the external products `Y_n ⊠ t_{k,l}` and `Y_n ⊠ τ` of Segal's Γ-maps as weak equivalences. -/
theorem weakEquivalences_mappingSpacePrecomp_of_gammaProducts (G : GammaObject Type)
    (h₁ : ∀ k l : ℕ, Function.Bijective fun g : G.obj (of (k + l)) =>
      (G.map (collapseLeft k l) g, G.map (collapseRight k l) g))
    (h₀ : Nonempty (Unique (G.obj (of 0)))) ⦃X Y : FinPointed × D ⥤ SSet.{0}⦄ (f : X ⟶ Y)
    (hf : MorphismProperty.externalProducts (Prod.snd FinPointed D) (Prod.fst FinPointed D)
      discreteCorepr GammaObject.localizingMaps f) :
    SSet.weakEquivalences (SimplicialPresheaf.mappingSpacePrecomp f
      ((Prod.fst FinPointed D ⋙ G) ⋙ Functor.const SimplexCategoryᵒᵖ)) := by
  have := full_snd_prod'_fst FinPointed D
  have := essSurj_snd_prod'_fst FinPointed D
  exact weakEquivalences_mappingSpacePrecomp_of_externalProducts (Prod.snd FinPointed D)
    (Prod.fst FinPointed D) (Prod.snd D FinPointed ⋙ G) GammaObject.localizingMaps
    (fun _ _ _ s hs => bijective_comp_of_gammaLocalizingMaps G h₁ h₀ s hs) f hf

/-- A presheaf of sets on `C`, pulled back to `C × Δ^ι` (so constant in the simplicial
directions) and made levelwise discrete, sees the external products `Y_c ⊠ w` of Rezk's maps in
the `k`th direction as weak equivalences. -/
theorem weakEquivalences_mappingSpacePrecomp_of_rezkProducts {ι : Type} (k : ι) (G : C ⥤ Type)
    ⦃X Y : C × (ι → SimplexCategory)ᵒᵖ ⥤ SSet.{0}⦄ (f : X ⟶ Y)
    (hf : MorphismProperty.externalProducts
      ((𝟭 C).prod (Multisimplex.restrict ({k}ᶜ : Set ι)).op)
      (Prod.snd C (ι → SimplexCategory)ᵒᵖ ⋙ (Pi.eval (fun _ => SimplexCategory) k).op)
      discreteCorepr SimplicialPresheaf.rezkLocalizingMaps f) :
    SSet.weakEquivalences (SimplicialPresheaf.mappingSpacePrecomp f
      ((Prod.fst C (ι → SimplexCategory)ᵒᵖ ⋙ G) ⋙ Functor.const SimplexCategoryᵒᵖ)) := by
  have := full_splitDirection (C := C) k
  have := essSurj_splitDirection (C := C) k
  refine weakEquivalences_mappingSpacePrecomp_of_externalProducts
    ((𝟭 C).prod (Multisimplex.restrict ({k}ᶜ : Set ι)).op)
    (Prod.snd C (ι → SimplexCategory)ᵒᵖ ⋙ (Pi.eval (fun _ => SimplexCategory) k).op)
    (Prod.fst _ _ ⋙ Prod.fst _ _ ⋙ G) SimplicialPresheaf.rezkLocalizingMaps
    (fun c A B s hs => ?_) f hf
  have e : Prod.sectR c SimplexCategoryᵒᵖ ⋙ Prod.fst _ _ ⋙ Prod.fst _ _ ⋙ G =
      (Functor.const SimplexCategoryᵒᵖ).obj (G.obj c.1) :=
    Functor.ext (fun _ => rfl) fun _ _ _ => by
      simp only [Functor.const_obj_obj, Functor.const_obj_map]
      exact G.map_id c.1
  rw [e]
  exact bijective_comp_of_rezkLocalizingMaps (G.obj c.1) s hs

end Local

end CategoryTheory.DiscretePresheaf
