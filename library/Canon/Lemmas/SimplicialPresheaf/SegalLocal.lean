import Canon.Lemmas.SimplicialPresheaf.GammaLocal
import Canon.Lemmas.SimplicialPresheaf.RelNerve

/-! # Levelwise discrete local objects for Segal maps and completeness maps

The lemmas of `Canon.Lemmas.SimplicialPresheaf.GammaLocal` say when a levelwise discrete presheaf
sees Segal's maps as bijections on maps. Here are the converses: a levelwise discrete presheaf
that sees the map out of a pushout of representables as a bijection on maps has the gluing
property, and one that sees `∅ → Y_e` as a bijection on maps has a single element at `e`.

For Δ-spaces, a simplicial set, made levelwise discrete, sees the Segal map `φ_{a,b}` as a
bijection on maps exactly when its simplices compose uniquely. The simplicial set of chains of a
relation (`Canon.Lemmas.SimplicialPresheaf.RelNerve`) serves as a supply of examples. -/

open CategoryTheory Limits MonoidalCategory Opposite Simplicial

noncomputable section

namespace CategoryTheory.DiscretePresheaf

open FinPointed

section Converse

universe u

variable {J : Type u} [SmallCategory J]

/-- If the map from the initial presheaf to the levelwise discrete representable at `e` induces a
bijection on maps into a levelwise discrete `Z`, then `Z₀(e)` is a point. -/
theorem nonempty_unique_of_bijective_initial_to_comp (e : J) (Z₀ : J ⥤ Type u)
    (h : Function.Bijective fun φ : coyoneda.obj (op e) ⋙ Functor.const SimplexCategoryᵒᵖ ⟶
      Z₀ ⋙ Functor.const SimplexCategoryᵒᵖ => initial.to _ ≫ φ) :
    Nonempty (Unique (Z₀.obj e)) := by
  obtain ⟨φ, -⟩ := h.2 (initial.to _)
  exact ⟨⟨⟨reprHomEquiv e Z₀ φ⟩, fun z' => by_contra fun hz =>
    not_injective_initial_to_comp_repr e Z₀ hz h.1⟩⟩

/-- If a map `t : Y_a ⊔_{Y_e} Y_b ⟶ Y_n` from a pushout of levelwise discrete representables,
with legs the maps of `cL : n ⟶ a` and `cR : n ⟶ b`, induces a bijection on maps into a levelwise
discrete `Z`, then `Z₀(n) → Z₀(a) ×_{Z₀(e)} Z₀(b)` is a bijection. -/
theorem gluing_of_bijective_comp_pushout_repr {a b e n : J} (u : a ⟶ e) (v : b ⟶ e) (cL : n ⟶ a)
    (cR : n ⟶ b)
    (t : pushout (Functor.whiskerRight (coyoneda.map u.op) (Functor.const SimplexCategoryᵒᵖ))
        (Functor.whiskerRight (coyoneda.map v.op) (Functor.const SimplexCategoryᵒᵖ)) ⟶
      coyoneda.obj (op n) ⋙ Functor.const SimplexCategoryᵒᵖ)
    (hL : pushout.inl _ _ ≫ t =
      Functor.whiskerRight (coyoneda.map cL.op) (Functor.const SimplexCategoryᵒᵖ))
    (hR : pushout.inr _ _ ≫ t =
      Functor.whiskerRight (coyoneda.map cR.op) (Functor.const SimplexCategoryᵒᵖ))
    (Z₀ : J ⥤ Type u)
    (h : Function.Bijective fun φ : coyoneda.obj (op n) ⋙ Functor.const SimplexCategoryᵒᵖ ⟶
      Z₀ ⋙ Functor.const SimplexCategoryᵒᵖ => t ≫ φ) :
    (∀ g g' : Z₀.obj n, Z₀.map cL g = Z₀.map cL g' → Z₀.map cR g = Z₀.map cR g' → g = g') ∧
      ∀ (p : Z₀.obj a) (q : Z₀.obj b), Z₀.map u p = Z₀.map v q →
        ∃ g : Z₀.obj n, Z₀.map cL g = p ∧ Z₀.map cR g = q := by
  constructor
  · intro g g' e1 e2
    refine (reprHomEquiv n Z₀).symm.injective (h.1 (pushout.hom_ext ?_ ?_))
    · rw [← Category.assoc, ← Category.assoc, hL]
      apply (reprHomEquiv a Z₀).injective
      rw [reprHomEquiv_comp, reprHomEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
        e1]
    · rw [← Category.assoc, ← Category.assoc, hR]
      apply (reprHomEquiv b Z₀).injective
      rw [reprHomEquiv_comp, reprHomEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
        e2]
  · intro p q hpq
    have w : Functor.whiskerRight (coyoneda.map u.op) (Functor.const SimplexCategoryᵒᵖ) ≫
        (reprHomEquiv a Z₀).symm p =
        Functor.whiskerRight (coyoneda.map v.op) (Functor.const SimplexCategoryᵒᵖ) ≫
          (reprHomEquiv b Z₀).symm q := by
      apply (reprHomEquiv e Z₀).injective
      rw [reprHomEquiv_comp, reprHomEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
        hpq]
    obtain ⟨φ, hφ⟩ := h.2 (pushout.desc _ _ w)
    have hφ' : t ≫ φ = pushout.desc _ _ w := hφ
    refine ⟨reprHomEquiv n Z₀ φ, ?_, ?_⟩
    · rw [← reprHomEquiv_comp, ← hL, Category.assoc, hφ', pushout.inl_desc,
        Equiv.apply_symm_apply]
    · rw [← reprHomEquiv_comp, ← hR, Category.assoc, hφ', pushout.inr_desc,
        Equiv.apply_symm_apply]

end Converse

section Gamma

/-- A Γ-set `G`, made levelwise discrete, sees Segal's Γ-maps `t_{k,l}` and `τ` as bijections on
maps exactly when its Segal maps `G⟨k+l⟩ → G⟨k⟩ × G⟨l⟩` are bijections and `G⟨0⟩` is a point. -/
theorem bijective_comp_gammaLocalizingMaps_iff (G : GammaObject Type) :
    (∀ ⦃A B : GammaObject SSet.{0}⦄ (s : A ⟶ B), GammaObject.localizingMaps s →
        Function.Bijective fun ψ : B ⟶ G ⋙ Functor.const SimplexCategoryᵒᵖ => s ≫ ψ) ↔
      (∀ k l : ℕ, Function.Bijective fun g : G.obj (of (k + l)) =>
        (G.map (collapseLeft k l) g, G.map (collapseRight k l) g)) ∧
        Nonempty (Unique (G.obj (of 0))) := by
  refine ⟨fun h => ?_, fun h _ _ s hs => bijective_comp_of_gammaLocalizingMaps G h.1 h.2 s hs⟩
  have h₀ : Nonempty (Unique (G.obj (of 0))) :=
    nonempty_unique_of_bijective_initial_to_comp (of 0) G
      (h _ (Or.inr (MorphismProperty.ofHoms.mk ())))
  refine ⟨fun k l => ?_, h₀⟩
  obtain ⟨u₀⟩ := h₀
  obtain ⟨hi, hs⟩ := gluing_of_bijective_comp_pushout_repr
    (ofPartial (m := k) (n := 0) fun _ => none) (ofPartial (m := l) (n := 0) fun _ => none)
    (collapseLeft k l) (collapseRight k l) (GammaObject.segalLocalizer k l)
    (pushout.inl_desc _ _ _) (pushout.inr_desc _ _ _) G
    (h _ (Or.inl (MorphismProperty.ofHoms.mk ((k, l) : ℕ × ℕ))))
  refine ⟨fun g g' e => hi g g' (Prod.mk.inj e).1 (Prod.mk.inj e).2, fun pq => ?_⟩
  obtain ⟨g, hg1, hg2⟩ := hs pq.1 pq.2 (Subsingleton.elim _ _)
  exact ⟨g, Prod.ext hg1 hg2⟩

end Gamma

section GammaFixtures

/-- A Γ-set `G` as a simplicial presheaf on `S × Γ × Δ^ι`: pulled back along the projection to
`Γ`, so constant in the other coordinates, and levelwise discrete. -/
abbrev ofGammaSet (S : Type) [SmallCategory S] (ι : Type) (G : GammaObject Type) :
    (Sᵒᵖ × FinPointed) × (ι → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  ((Prod.fst _ _ ⋙ Prod.snd _ _ : (Sᵒᵖ × FinPointed) × (ι → SimplexCategory)ᵒᵖ ⥤ FinPointed) ⋙
    G) ⋙ Functor.const SimplexCategoryᵒᵖ

/-- The Γ-set of underlying sets, `⟨k⟩ ↦ {∗, 1, …, k}`, a pointed map acting as itself: the
Γ-set represented by `⟨1⟩`. -/
def pointedGamma : GammaObject Type where
  obj n := Option (Fin n)
  map f := TypeCat.ofHom f.hom.toFun
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The value of the Γ-set of underlying sets at `⟨0⟩` is a point. -/
theorem nonempty_unique_pointedGamma_zero : Nonempty (Unique (pointedGamma.obj (of 0))) :=
  ⟨(inferInstance : Unique (Option (Fin 0)))⟩

/-- The Segal map `{∗, 1, 2} → {∗, 1} × {∗, 1}` of the Γ-set of underlying sets is not a
bijection: three elements against four. -/
theorem not_bijective_pointedGamma_collapse :
    ¬ Function.Bijective fun g : pointedGamma.obj (of (1 + 1)) =>
      (pointedGamma.map (collapseLeft 1 1) g, pointedGamma.map (collapseRight 1 1) g) := by
  intro h
  have h' : Function.Bijective (fun g : Option (Fin 2) =>
      (((collapseLeft 1 1).hom.toFun g, (collapseRight 1 1).hom.toFun g) :
        Option (Fin 1) × Option (Fin 1))) := h
  have e := Fintype.card_of_bijective h'
  simp at e

end GammaFixtures

section SplitGamma

variable (C D E : Type*) [Category* C] [Category* D] [Category* E]

/-- Splitting off the middle coordinate of `(C × D) × E`, to `(C × E) × D`, is full. -/
theorem full_splitMiddle :
    (((Prod.fst _ _ ⋙ Prod.fst _ _).prod' (Prod.snd _ _)).prod' (Prod.fst _ _ ⋙ Prod.snd _ _) :
      (C × D) × E ⥤ (C × E) × D).Full :=
  ⟨fun {_ _} f => ⟨((f.1.1, f.2), f.1.2), rfl⟩⟩

/-- Splitting off the middle coordinate of `(C × D) × E`, to `(C × E) × D`, is essentially
surjective. -/
theorem essSurj_splitMiddle :
    (((Prod.fst _ _ ⋙ Prod.fst _ _).prod' (Prod.snd _ _)).prod' (Prod.fst _ _ ⋙ Prod.snd _ _) :
      (C × D) × E ⥤ (C × E) × D).EssSurj :=
  ⟨fun y => ⟨((y.1.1, y.2), y.1.2), ⟨Iso.refl _⟩⟩⟩

end SplitGamma

section Delta

open SimplicialPresheaf

/-- A simplicial set `X`, made a levelwise discrete Δ-space, sees the Segal map `φ_{a,b}` as a
bijection on maps exactly when every pair of an `a`-simplex and a `b`-simplex, the last vertex
of the first being the first vertex of the second, is the pair of the two ends of exactly one
`(a + b)`-simplex. -/
theorem bijective_comp_deltaSegalLocalizer_iff (X : SSet.{0}) (a b : ℕ) :
    Function.Bijective (fun ψ : discrete.obj Δ[a + b] ⟶ X ⋙ Functor.const SimplexCategoryᵒᵖ =>
        deltaSegalLocalizer a b ≫ ψ) ↔
      ∀ (p : X _⦋a⦌) (q : X _⦋b⦌),
        X.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ (Fin.last a)).op p =
          X.map (SimplexCategory.const ⦋0⦌ ⦋b⦌ 0).op q →
        ∃! z : X _⦋a + b⦌, X.map (SimplexCategory.subinterval 0 a (by omega)).op z = p ∧
          X.map (SimplexCategory.subinterval a b le_rfl).op z = q :=
  bijective_comp_pushout_stdSimplex_iff _ _ _ _ (deltaSegalLocalizer a b)
    (pushout.inl_desc _ _ _) (pushout.inr_desc _ _ _) X

section Direction

variable {C : Type} [SmallCategory C] {ι : Type}

/-- A simplicial set `X`, placed in the `k`th simplicial direction of `C × Δ^ι`: pulled back
along the projection to the `k`th copy of `Δ`, so constant in the other coordinates, and
levelwise discrete. -/
abbrev ofSimplicialSet (C : Type) [SmallCategory C] {ι : Type} (k : ι) (X : SSet.{0}) :
    C × (ι → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  ((Prod.snd C (ι → SimplexCategory)ᵒᵖ ⋙ (Pi.eval (fun _ : ι => SimplexCategory) k).op) ⋙ X) ⋙
    Functor.const SimplexCategoryᵒᵖ

/-- A simplicial set `X`, placed in the `k`th direction of `C × Δ^ι`, is a fibrant local object
for the external products `Y_c ⊠ w`, `w ∈ W`, in all directions, as soon as `X` and every
constant simplicial set, made levelwise discrete Δ-spaces, see every `w ∈ W` as a bijection on
maps. -/
theorem isLocal_iSup_directionProducts (k : ι) (X : SSet.{0})
    (W : MorphismProperty (SimplexCategoryᵒᵖ ⥤ SSet.{0}))
    (hX : ∀ ⦃A B : SimplexCategoryᵒᵖ ⥤ SSet.{0}⦄ (s : A ⟶ B), W s → Function.Bijective
      fun ψ : B ⟶ X ⋙ Functor.const SimplexCategoryᵒᵖ => s ≫ ψ)
    (hconst : ∀ (T : Type) ⦃A B : SimplexCategoryᵒᵖ ⥤ SSet.{0}⦄ (s : A ⟶ B), W s →
      Function.Bijective fun ψ : B ⟶ (Functor.const SimplexCategoryᵒᵖ).obj T ⋙
        Functor.const SimplexCategoryᵒᵖ => s ≫ ψ) :
    SimplicialPresheaf.IsLocal
      (⨆ k' : ι, MorphismProperty.externalProducts
        ((𝟭 C).prod (Multisimplex.restrict ({k'}ᶜ : Set ι)).op)
        (Prod.snd C (ι → SimplexCategory)ᵒᵖ ⋙ (Pi.eval (fun _ => SimplexCategory) k').op)
        discreteCorepr W)
      (ofSimplicialSet C k X) := by
  refine ⟨injectiveFibrations_disc _, fun A B s hs => ?_⟩
  obtain ⟨k', hk'⟩ := (MorphismProperty.iSup_iff _ _).1 hs
  have := full_splitDirection (C := C) k'
  have := essSurj_splitDirection (C := C) k'
  by_cases e : k = k'
  · subst e
    exact weakEquivalences_mappingSpacePrecomp_of_externalProducts
      ((𝟭 C).prod (Multisimplex.restrict ({k}ᶜ : Set ι)).op)
      (Prod.snd C (ι → SimplexCategory)ᵒᵖ ⋙ (Pi.eval (fun _ => SimplexCategory) k).op)
      (Prod.snd _ _ ⋙ X) W (fun _ _ _ s hs => hX s hs) s hk'
  · refine weakEquivalences_mappingSpacePrecomp_of_externalProducts
      ((𝟭 C).prod (Multisimplex.restrict ({k'}ᶜ : Set ι)).op)
      (Prod.snd C (ι → SimplexCategory)ᵒᵖ ⋙ (Pi.eval (fun _ => SimplexCategory) k').op)
      (Prod.fst _ _ ⋙ Prod.snd _ _ ⋙
        (Pi.eval (fun _ : ↥({k'}ᶜ : Set ι) => SimplexCategory) ⟨k, e⟩).op ⋙ X) W
      (fun c A B s hs => ?_) s hk'
    have e' : Prod.sectR c SimplexCategoryᵒᵖ ⋙ Prod.fst _ _ ⋙ Prod.snd _ _ ⋙
        (Pi.eval (fun _ : ↥({k'}ᶜ : Set ι) => SimplexCategory) ⟨k, e⟩).op ⋙ X =
        (Functor.const SimplexCategoryᵒᵖ).obj (X.obj (op (c.2.unop ⟨k, e⟩))) :=
      Functor.ext (fun _ => rfl) fun _ _ _ => by
        simp only [Functor.const_obj_obj, Functor.const_obj_map]
        exact X.map_id _
    rw [e']
    exact hconst _ s hs

/-- Conversely, when `C` has an object: a simplicial set `X` whose copy in the `k`th direction
of `C × Δ^ι` is a local object for the external products `Y_c ⊠ w`, `w ∈ W`, in all directions,
sees every `w ∈ W` as a bijection on maps. -/
theorem bijective_comp_of_isLocal_iSup_directionProducts [Nonempty C] (k : ι) (X : SSet.{0})
    (W : MorphismProperty (SimplexCategoryᵒᵖ ⥤ SSet.{0}))
    (hZ : SimplicialPresheaf.IsLocal
      (⨆ k' : ι, MorphismProperty.externalProducts
        ((𝟭 C).prod (Multisimplex.restrict ({k'}ᶜ : Set ι)).op)
        (Prod.snd C (ι → SimplexCategory)ᵒᵖ ⋙ (Pi.eval (fun _ => SimplexCategory) k').op)
        discreteCorepr W)
      (ofSimplicialSet C k X))
    ⦃A B : SimplexCategoryᵒᵖ ⥤ SSet.{0}⦄ (s : A ⟶ B) (hs : W s) :
    Function.Bijective fun ψ : B ⟶ X ⋙ Functor.const SimplexCategoryᵒᵖ => s ≫ ψ := by
  have := full_splitDirection (C := C) k
  have := essSurj_splitDirection (C := C) k
  obtain ⟨c₀⟩ := ‹Nonempty C›
  exact (bijective_whiskerLeft_extReprMap_comp_iff
    ((c₀, op fun _ => ⦋0⦌) : C × (↥({k}ᶜ : Set ι) → SimplexCategory)ᵒᵖ)
    (Prod.snd (C × (↥({k}ᶜ : Set ι) → SimplexCategory)ᵒᵖ) SimplexCategoryᵒᵖ ⋙ X)
    ((𝟭 C).prod (Multisimplex.restrict ({k}ᶜ : Set ι)).op)
    (Prod.snd C (ι → SimplexCategory)ᵒᵖ ⋙ (Pi.eval (fun _ => SimplexCategory) k).op) s).1
    ((weakEquivalences_mappingSpacePrecomp_iff _ _).1
      (hZ.2 _ ((MorphismProperty.iSup_iff _ _).2 ⟨k, MorphismProperty.ofHoms.mk
        (⟨(c₀, op fun _ => ⦋0⦌), ⟨Arrow.mk s, hs⟩⟩ :
          (C × (↥({k}ᶜ : Set ι) → SimplexCategory)ᵒᵖ) ×
            {f : Arrow (SimplexCategoryᵒᵖ ⥤ SSet.{0}) // W f.hom})⟩)))

/-- A constant presheaf, levelwise discrete, is a fibrant local object for the external
products `Y_c ⊠ w`, `w ∈ W`, in all directions, as soon as every constant simplicial set, made
a levelwise discrete Δ-space, sees every `w ∈ W` as a bijection on maps. -/
theorem isLocal_iSup_directionProducts_const (C : Type) [SmallCategory C] (ι : Type) (T : Type)
    (W : MorphismProperty (SimplexCategoryᵒᵖ ⥤ SSet.{0}))
    (hconst : ∀ ⦃A B : SimplexCategoryᵒᵖ ⥤ SSet.{0}⦄ (s : A ⟶ B), W s →
      Function.Bijective fun ψ : B ⟶ (Functor.const SimplexCategoryᵒᵖ).obj T ⋙
        Functor.const SimplexCategoryᵒᵖ => s ≫ ψ) :
    SimplicialPresheaf.IsLocal
      (⨆ k' : ι, MorphismProperty.externalProducts
        ((𝟭 C).prod (Multisimplex.restrict ({k'}ᶜ : Set ι)).op)
        (Prod.snd C (ι → SimplexCategory)ᵒᵖ ⋙ (Pi.eval (fun _ => SimplexCategory) k').op)
        discreteCorepr W)
      ((Functor.const (C × (ι → SimplexCategory)ᵒᵖ)).obj T ⋙
        Functor.const SimplexCategoryᵒᵖ) := by
  refine ⟨injectiveFibrations_disc _, fun A B s hs => ?_⟩
  obtain ⟨k', hk'⟩ := (MorphismProperty.iSup_iff _ _).1 hs
  have := full_splitDirection (C := C) k'
  have := essSurj_splitDirection (C := C) k'
  exact weakEquivalences_mappingSpacePrecomp_of_externalProducts
    ((𝟭 C).prod (Multisimplex.restrict ({k'}ᶜ : Set ι)).op)
    (Prod.snd C (ι → SimplexCategory)ᵒᵖ ⋙ (Pi.eval (fun _ => SimplexCategory) k').op)
    ((Functor.const _).obj T) W (fun _ _ _ s hs => hconst s hs) s hk'

end Direction

section Constant

/-- A constant simplicial set, made a levelwise discrete Δ-space, sees the Segal map `φ_{a,b}`
as a bijection on maps. -/
theorem bijective_comp_deltaSegalLocalizer_const (T : Type) (a b : ℕ) :
    Function.Bijective fun ψ : discrete.obj Δ[a + b] ⟶
      (Functor.const SimplexCategoryᵒᵖ).obj T ⋙ Functor.const SimplexCategoryᵒᵖ =>
        deltaSegalLocalizer a b ≫ ψ :=
  bijective_comp_of_rezkLocalizingMaps T _
    (Or.inl (MorphismProperty.ofHoms.mk ((a, b) : ℕ × ℕ)))

/-- A constant simplicial set, made a levelwise discrete Δ-space, sees the map `E ⟶ Y_[0]` from
the nerve of the walking isomorphism to the point as a bijection on maps. -/
theorem bijective_comp_discrete_from_coherentIso_const (T : Type) :
    Function.Bijective fun ψ : discrete.obj Δ[0] ⟶
      (Functor.const SimplexCategoryᵒᵖ).obj T ⋙ Functor.const SimplexCategoryᵒᵖ =>
        discrete.map (SSet.stdSimplex.isTerminalObj₀.from SSet.coherentIso) ≫ ψ :=
  (bijective_whiskerRight_comp_iff _ _).2 (bijective_comp_of_hasConstantMaps _
    SSet.coherentIso.x₀ hasConstantMaps_coherentIso (hasConstantMaps_stdSimplex 0) T)

end Constant

end Delta

end CategoryTheory.DiscretePresheaf
