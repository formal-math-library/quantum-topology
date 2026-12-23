import Canon.InfinityCat.MultilinearTransformation
import Canon.Lemmas.InfinityCat.InverseOverBase
import Canon.Lemmas.SatakeTheory.HeckeAssembly.FamilyClasses

/-!
# Transformations over cospans of transports

Let `c` and `d` be composable arrows of the base of a coCartesian fibration with composite `e`, let
`H` be a functor on the fibre over the end of `c` and `G` one on the fibre over its start, and let
`G` be the composite of `H` and the functor associated to `c`.  If `H` followed by `ρ` factors
through the functor associated to `d`, then `H` and `G` followed by `ρ` agree on all cospans of
transports over `e` and `d`, naturally, and this identification restricts to that of `G` with the
composite.

## Main results

* `SatakeTheory.exists_cospan_transformation`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  InfinityCat.MapEdge InfinityCat.TwoCells SimplicialCategory

noncomputable section

namespace SatakeTheory

variable {K K' X Y D C C' : SSet.{u}}

section Naturality

/-- The transformation between the values of two functors at a family. -/
abbrev transHom {F₀ F₁ : X ⟶ Y} {β : X ⊗ Δ[1] ⟶ Y} (β₀ : ι₀ ≫ β = F₀) (β₁ : ι₁ ≫ β = F₁)
    (a : K ⟶ X) {b₀ b₁ : K ⟶ Y} (h₀ : a ≫ F₀ = b₀) (h₁ : a ≫ F₁ = b₁) : famObj b₀ ⟶ famObj b₁ :=
  cls (a ▷ Δ[1] ≫ β) (by rw [ι₀_comp_assoc, β₀, h₀]) (by rw [ι₁_comp_assoc, β₁, h₁])

/-- A transformation of functors is natural at a transformation of families. -/
theorem postHom_cls_comp_transHom [Quasicategory Y] {F₀ F₁ : X ⟶ Y} {β : X ⊗ Δ[1] ⟶ Y}
    (β₀ : ι₀ ≫ β = F₀) (β₁ : ι₁ ≫ β = F₁) {a b : K ⟶ X} {a₀ a₁ b₀ b₁ : K ⟶ Y} (ha₀ : a ≫ F₀ = a₀)
    (ha₁ : a ≫ F₁ = a₁) (hb₀ : b ≫ F₀ = b₀) (hb₁ : b ≫ F₁ = b₁) {h : K ⊗ Δ[1] ⟶ X}
    (h₀ : ι₀ ≫ h = a) (h₁ : ι₁ ≫ h = b) :
    postHom F₀ ha₀ hb₀ (cls h h₀ h₁) ≫ transHom β₀ β₁ b hb₀ hb₁ =
      transHom β₀ β₁ a ha₀ ha₁ ≫ postHom F₁ ha₁ hb₁ (cls h h₀ h₁) := by
  subst h₀ h₁ β₀ β₁ ha₀ ha₁ hb₀ hb₁
  rw [postHom_cls, postHom_cls]
  exact cls_square (h ▷ Δ[1] ≫ β) (h ≫ ι₀ ≫ β) ((ι₁ ≫ h) ▷ Δ[1] ≫ β) ((ι₀ ≫ h) ▷ Δ[1] ≫ β)
    (h ≫ ι₁ ≫ β) _ _ _ _ _ _ _ _ (ι₀_comp_assoc _ _) (comp_whiskerRight_assoc _ _ _ _).symm
    (comp_whiskerRight_assoc _ _ _ _).symm (ι₁_comp_assoc _ _)

/-- A transformation of functors, restricted along a map of the parameters. -/
theorem preHom_transHom {F₀ F₁ : X ⟶ Y} {β : X ⊗ Δ[1] ⟶ Y} (β₀ : ι₀ ≫ β = F₀) (β₁ : ι₁ ≫ β = F₁)
    {a : K ⟶ X} {b₀ b₁ : K ⟶ Y} (h₀ : a ≫ F₀ = b₀) (h₁ : a ≫ F₁ = b₁) (k : K' ⟶ K) {a' : K' ⟶ X}
    {b₀' b₁' : K' ⟶ Y} (ha : k ≫ a = a') (e₀ : k ≫ b₀ = b₀') (e₁ : k ≫ b₁ = b₁') :
    preHom k e₀ e₁ (transHom β₀ β₁ a h₀ h₁) = transHom β₀ β₁ a'
      (by rw [← ha, Category.assoc, h₀, e₀]) (by rw [← ha, Category.assoc, h₁, e₁]) := by
  subst ha
  rw [preHom_cls]
  congr 1

/-- Two maps applied to the class of a transformation. -/
theorem postHom_postHom [Quasicategory X] {Z : SSet.{u}} (F : X ⟶ Y) (G : Y ⟶ Z) {a b : K ⟶ X}
    {a' b' : K ⟶ Y} {a'' b'' : K ⟶ Z} (ha : a ≫ F = a') (hb : b ≫ F = b') (ha' : a' ≫ G = a'')
    (hb' : b' ≫ G = b'') (κ : famObj a ⟶ famObj b) :
    postHom G ha' hb' (postHom F ha hb κ) = postHom (F ≫ G)
      (by rw [← Category.assoc, ha, ha']) (by rw [← Category.assoc, hb, hb']) κ := by
  obtain ⟨h, rfl, rfl, rfl⟩ := exists_cls_eq κ
  simp only [postHom_cls, Category.assoc]

/-- A functor of two variables followed by a map, applied to a transformation in the first. -/
theorem postHom_postHom_whiskerHom [Quasicategory X] (F : X ⊗ D ⟶ C) (G : C ⟶ C') {a b : K ⟶ X}
    (κ : famObj a ⟶ famObj b) :
    postHom G (Category.assoc _ _ _) (Category.assoc _ _ _)
        (postHom F rfl rfl (whiskerHom D κ)) = postHom (F ≫ G) rfl rfl (whiskerHom D κ) := by
  obtain ⟨h, rfl, rfl, rfl⟩ := exists_cls_eq κ
  simp only [postHom_cls, whiskerHom_cls, Category.assoc]

/-- A map applied to a transformation that is restricted along a map of the parameters. -/
theorem preHom_postHom [Quasicategory X] (F : X ⟶ Y) (k : K' ⟶ K) {a b : K ⟶ X} {a' b' : K ⟶ Y}
    {a₁ b₁ : K' ⟶ X} {a'' b'' : K' ⟶ Y} (ha : a ≫ F = a') (hb : b ≫ F = b') (ha' : k ≫ a' = a'')
    (hb' : k ≫ b' = b'') (ha₁ : k ≫ a = a₁) (hb₁ : k ≫ b = b₁) (κ : famObj a ⟶ famObj b) :
    preHom k ha' hb' (postHom F ha hb κ) = postHom F (by rw [← ha₁, Category.assoc, ha, ha'])
      (by rw [← hb₁, Category.assoc, hb, hb']) (preHom k ha₁ hb₁ κ) := by
  obtain ⟨h, rfl, rfl, rfl⟩ := exists_cls_eq κ
  simp only [postHom_cls, preHom_cls, Category.assoc]

/-- Composites of transformations restrict along maps of the parameters. -/
theorem restrict_cls_comp (k : K' ⟶ K) {f g j : K ⟶ X} {f' g' j' : K' ⟶ X} (hf : k ≫ f = f')
    (hg : k ≫ g = g') (hj : k ≫ j = j') {a b c : K ⊗ Δ[1] ⟶ X} {a₀ : ι₀ ≫ a = f} {a₁ : ι₁ ≫ a = g}
    {b₀ : ι₀ ≫ b = g} {b₁ : ι₁ ≫ b = j} {c₀ : ι₀ ≫ c = f} {c₁ : ι₁ ≫ c = j}
    (e : cls a a₀ a₁ ≫ cls b b₀ b₁ = cls c c₀ c₁) :
    cls (k ▷ Δ[1] ≫ a) (f := f') (g := g') (by rw [ι₀_comp_assoc, a₀, hf])
        (by rw [ι₁_comp_assoc, a₁, hg]) ≫
      cls (k ▷ Δ[1] ≫ b) (g := j') (by rw [ι₀_comp_assoc, b₀, hg]) (by rw [ι₁_comp_assoc, b₁, hj]) =
        cls (k ▷ Δ[1] ≫ c) (by rw [ι₀_comp_assoc, c₀, hf]) (by rw [ι₁_comp_assoc, c₁, hj]) := by
  have := congrArg (preHom k hf hj) e
  rwa [preHom_comp k hf hg hj, preHom_cls, preHom_cls, preHom_cls] at this

/-- The comparison of two transformations restricts along maps of the parameters. -/
theorem restrict_comparison [Quasicategory X] (F : X ⟶ Y) (k : K' ⟶ K) {a : K ⟶ Y} {b b' : K ⟶ X}
    {a₁ : K' ⟶ Y} {b₁ b₁' : K' ⟶ X} (ha : k ≫ a = a₁) (hb : k ≫ b = b₁) (hb' : k ≫ b' = b₁')
    {h h' : K ⊗ Δ[1] ⟶ Y} {h₀ : ι₀ ≫ h = a} {h₁ : ι₁ ≫ h = b ≫ F} {h₀' : ι₀ ≫ h' = a}
    {h₁' : ι₁ ≫ h' = b' ≫ F} {κ : famObj b ⟶ famObj b'}
    (e : cls h h₀ h₁ ≫ postHom F rfl rfl κ = cls h' h₀' h₁') :
    cls (k ▷ Δ[1] ≫ h) (f := a₁) (g := b₁ ≫ F) (by rw [ι₀_comp_assoc, h₀, ha])
        (by rw [ι₁_comp_assoc, h₁, ← Category.assoc, hb]) ≫
          postHom F rfl rfl (preHom k hb hb' κ) =
      cls (k ▷ Δ[1] ≫ h') (by rw [ι₀_comp_assoc, h₀', ha])
        (by rw [ι₁_comp_assoc, h₁', ← Category.assoc, hb']) := by
  have := congrArg (preHom k (f' := a₁) (g' := b₁' ≫ F) ha
    (by rw [← Category.assoc, hb'])) e
  rw [preHom_cls, preHom_comp k ha (show k ≫ b ≫ F = b₁ ≫ F by rw [← Category.assoc, hb]),
    preHom_cls, preHom_postHom F k rfl rfl _ _ hb hb'] at this
  exact this

/-- A functor of two variables that factors in the first, applied to a transformation. -/
theorem postHom_whiskerRight_comp [Quasicategory X] (T : X ⟶ Y) (F : Y ⊗ D ⟶ C) {a b : K ⟶ X}
    {a' b' : K ⟶ Y} {a'' b'' : K ⊗ D ⟶ C} (ha : a ≫ T = a') (hb : b ≫ T = b')
    (ha' : (a' ▷ D) ≫ F = a'') (hb' : (b' ▷ D) ≫ F = b'') (κ : famObj a ⟶ famObj b) :
    postHom ((T ▷ D) ≫ F) (by rw [← comp_whiskerRight_assoc, ha, ha'])
        (by rw [← comp_whiskerRight_assoc, hb, hb']) (whiskerHom D κ) =
      postHom F ha' hb' (whiskerHom D (postHom T ha hb κ)) := by
  obtain ⟨h, rfl, rfl, rfl⟩ := exists_cls_eq κ
  subst ha hb
  simp only [postHom_cls, whiskerHom_cls]
  rfl

/-- A functor of two variables applied to a transformation in the first, restricted along a map
of the parameters. -/
theorem preHom_postHom_whiskerHom [Quasicategory X] (F : X ⊗ D ⟶ C) (k : K' ⟶ K) {a b : K ⟶ X}
    {a' b' : K' ⟶ X} {a₀ b₀ : K ⊗ D ⟶ C} {a₁ b₁ : K' ⊗ D ⟶ C} (ha : (a ▷ D) ≫ F = a₀)
    (hb : (b ▷ D) ≫ F = b₀) (ha₁ : (k ▷ D) ≫ a₀ = a₁) (hb₁ : (k ▷ D) ≫ b₀ = b₁) (ha' : k ≫ a = a')
    (hb' : k ≫ b = b') (κ : famObj a ⟶ famObj b) :
    preHom (k ▷ D) ha₁ hb₁ (postHom F ha hb (whiskerHom D κ)) =
      postHom F (by rw [← ha', comp_whiskerRight_assoc, ha, ha₁])
        (by rw [← hb', comp_whiskerRight_assoc, hb, hb₁]) (whiskerHom D (preHom k ha' hb' κ)) := by
  obtain ⟨h, rfl, rfl, rfl⟩ := exists_cls_eq κ
  simp only [postHom_cls, whiskerHom_cls, preHom_cls]
  rfl

section Factor

variable {F : X ⊗ D ⟶ C} {T : X ⟶ Y} {G : Y ⊗ D ⟶ C} {β : (X ⊗ D) ⊗ Δ[1] ⟶ C}
  (β₀ : ι₀ ≫ β = F) (β₁ : ι₁ ≫ β = (T ▷ D) ≫ G)

/-- The transformation from a functor of two variables to one that factors through `T` in the
first, at a family, followed by the image of a transformation of families. -/
def factorHom {a : K ⟶ X} {a' e : K ⟶ Y} (ha : a ≫ T = a') (δ : famObj a' ⟶ famObj e) :
    famObj ((a ▷ D) ≫ F) ⟶ famObj ((e ▷ D) ≫ G) :=
  transHom β₀ β₁ (a ▷ D) rfl (by rw [← ha, comp_whiskerRight_assoc]) ≫
    postHom G rfl rfl (whiskerHom D δ)

theorem isIso_factorHom [Quasicategory C] (hβ : IsInvertibleTransformation β) {a : K ⟶ X}
    {a' e : K ⟶ Y} (ha : a ≫ T = a') (δ : famObj a' ⟶ famObj e) [IsIso δ] :
    IsIso (factorHom β₀ β₁ ha δ) :=
  IsIso.comp_isIso' (isIso_cls _ _ _ (hβ.restrict _)) inferInstance

variable [Quasicategory X] [Quasicategory Y] [Quasicategory C]

omit [Quasicategory X] [Quasicategory Y] [Quasicategory C] in
theorem factorHom_comp {a : K ⟶ X} {a' e e' : K ⟶ Y} (ha : a ≫ T = a') (δ : famObj a' ⟶ famObj e)
    (ε : famObj e ⟶ famObj e') : factorHom β₀ β₁ ha (δ ≫ ε) =
      factorHom β₀ β₁ ha δ ≫ postHom G rfl rfl (whiskerHom D ε) := by
  rw [factorHom, factorHom, whiskerHom_comp, postHom_comp _ _ rfl, Category.assoc]

omit [Quasicategory Y] in
/-- The transformations to the functor that factors are natural. -/
theorem postHom_comp_factorHom {a b : K ⟶ X} {a' b' e : K ⟶ Y} (ha : a ≫ T = a') (hb : b ≫ T = b')
    (κ : famObj a ⟶ famObj b) {δ : famObj b' ⟶ famObj e} {ε : famObj a' ⟶ famObj e}
    (h : postHom T ha hb κ ≫ δ = ε) :
    postHom F rfl rfl (whiskerHom D κ) ≫ factorHom β₀ β₁ hb δ = factorHom β₀ β₁ ha ε := by
  obtain ⟨t, t₀, t₁, rfl⟩ := exists_cls_eq κ
  rw [factorHom, factorHom, ← Category.assoc, whiskerHom_cls, postHom_cls_comp_transHom β₀ β₁ rfl
    (a₁ := (a' ▷ D) ≫ G) (by rw [← ha, comp_whiskerRight_assoc]) rfl,
    ← whiskerHom_cls D t₀ t₁, Category.assoc, postHom_whiskerRight_comp T G ha hb rfl rfl,
    ← postHom_comp, ← whiskerHom_comp, h]

omit [Quasicategory X] [Quasicategory C] in
/-- The transformations to the functor that factors restrict along maps of the parameters. -/
theorem preHom_factorHom (k : K' ⟶ K) {a : K ⟶ X} {a₁ : K' ⟶ X} {a' e : K ⟶ Y} {a₁' e₁ : K' ⟶ Y}
    (ha : a ≫ T = a') (δ : famObj a' ⟶ famObj e) (h₁ : k ≫ a = a₁) (h₁' : k ≫ a' = a₁')
    (he : k ≫ e = e₁) :
    preHom (k ▷ D) (f' := (a₁ ▷ D) ≫ F) (g' := (e₁ ▷ D) ≫ G)
        (by rw [← h₁, comp_whiskerRight_assoc]) (by rw [← he, comp_whiskerRight_assoc])
        (factorHom β₀ β₁ ha δ) =
      factorHom β₀ β₁ (a := a₁) (by rw [← h₁, Category.assoc, ha, h₁']) (preHom k h₁' he δ) := by
  rw [factorHom, factorHom, preHom_comp _ _ (g' := (a₁' ▷ D) ≫ G)
    (by rw [← h₁', comp_whiskerRight_assoc]), preHom_transHom β₀ β₁ _ _ _ (a' := a₁ ▷ D)
    (by rw [← h₁, comp_whiskerRight]), preHom_postHom_whiskerHom G k rfl rfl _ _ h₁' he]

end Factor

private theorem comp_comp_inv_eq {C : Type*} [Category* C] {x y z w : C} {a : x ⟶ y} {b : y ⟶ z}
    {c : x ⟶ w} {d : w ⟶ z} [IsIso d] (h : a ≫ b = c ≫ d) : a ≫ b ≫ inv d = c := by
  rw [← Category.assoc, h, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

section Cospan

variable {Z : SSet.{u}} [Quasicategory Y] [Quasicategory Z] [Quasicategory C]
  [Quasicategory C'] {T : X ⟶ Y} {T' : Y ⟶ Z} {G : X ⊗ D ⟶ C} {H : Y ⊗ D ⟶ C} {ρ : C ⟶ C'}
  {H' : Z ⊗ D ⟶ C'} {γ : (X ⊗ D) ⊗ Δ[1] ⟶ C} (γ₀ : ι₀ ≫ γ = G) (γ₁ : ι₁ ≫ γ = (T ▷ D) ≫ H)
  {β : (Y ⊗ D) ⊗ Δ[1] ⟶ C'} (β₀ : ι₀ ≫ β = H ≫ ρ) (β₁ : ι₁ ≫ β = (T' ▷ D) ≫ H')

/-- The identification, after `ρ`, of the functors `G` at `P` and `H` at `Q`, if the image of `Q`
under `T'` and that of the image of `P` under `T` are compared with the same family. -/
def cospanHom {P : K ⟶ X} {Q : K ⟶ Y} {E : K ⟶ Z} (δ : famObj (Q ≫ T') ⟶ famObj E)
    (ε : famObj ((P ≫ T) ≫ T') ⟶ famObj E) [IsIso (factorHom β₀ β₁ rfl δ)] :
    famObj ((P ▷ D) ≫ G ≫ ρ) ⟶ famObj ((Q ▷ D) ≫ H ≫ ρ) :=
  postHom ρ (Category.assoc _ _ _) (Category.assoc _ _ _)
    (factorHom γ₀ γ₁ rfl (𝟙 (famObj (P ≫ T)))) ≫ factorHom β₀ β₁ rfl ε ≫
      inv (factorHom β₀ β₁ rfl δ)

theorem preHom_cospanHom (k : K' ⟶ K) {P : K ⟶ X} {Q : K ⟶ Y} {E : K ⟶ Z}
    (δ : famObj (Q ≫ T') ⟶ famObj E) (ε : famObj ((P ≫ T) ≫ T') ⟶ famObj E)
    [IsIso (factorHom β₀ β₁ rfl δ)] {κ : famObj (k ≫ P ≫ T) ⟶ famObj (k ≫ Q)}
    (h : postHom T' (Category.assoc _ _ _) (Category.assoc _ _ _) κ ≫ preHom k rfl rfl δ =
      preHom k rfl rfl ε) :
    preHom (k ▷ D) (f' := ((k ≫ P) ▷ D) ≫ G ≫ ρ) (g' := ((k ≫ Q) ▷ D) ≫ H ≫ ρ)
        (comp_whiskerRight_assoc _ _ _ _).symm (comp_whiskerRight_assoc _ _ _ _).symm
        (cospanHom γ₀ γ₁ β₀ β₁ δ ε) =
      postHom ρ (Category.assoc _ _ _) (Category.assoc _ _ _)
        (factorHom γ₀ γ₁ (Category.assoc _ _ _) κ) := by
  have e₁ : k ≫ Q ≫ T' = (k ≫ Q) ≫ T' := (Category.assoc _ _ _).symm
  have e₂ : k ≫ (P ≫ T) ≫ T' = (k ≫ P ≫ T) ≫ T' := (Category.assoc _ _ _).symm
  have hδ := preHom_factorHom β₀ β₁ k rfl δ rfl rfl rfl
  have hε := preHom_factorHom β₀ β₁ k rfl ε rfl rfl rfl
  have hγ := preHom_factorHom γ₀ γ₁ k rfl (𝟙 (famObj (P ≫ T))) rfl rfl rfl
  have hκ := postHom_comp_factorHom β₀ β₁ e₂.symm e₁.symm κ h
  have hκ' := factorHom_comp γ₀ γ₁ (Category.assoc k P T) (𝟙 (famObj (k ≫ P ≫ T))) κ
  rw [Category.id_comp] at hκ'
  rw [cospanHom, preHom_comp (k ▷ D) _ (g' := ((k ≫ P ≫ T) ▷ D) ≫ H ≫ ρ)
    (comp_whiskerRight_assoc _ _ _ _).symm, preHom_comp (k ▷ D) _ (g' := ((k ≫ E) ▷ D) ≫ H')
    (comp_whiskerRight_assoc _ _ _ _).symm, preHom_inv]
  refine comp_comp_inv_eq ?_
  rw [hδ, hε, ← hκ, hκ', preHom_postHom ρ (k ▷ D) _ _ _ _ (comp_whiskerRight_assoc _ _ _ _).symm
    (comp_whiskerRight_assoc _ _ _ _).symm, hγ, preHom_id, postHom_comp ρ _
    (g' := ((k ≫ P ≫ T) ▷ D) ≫ H ≫ ρ) (Category.assoc _ _ _), postHom_postHom_whiskerHom]
  exact (Category.assoc _ _ _).symm

end Cospan

end Naturality

/-- The calculation behind the comparison of two transports with their composite. -/
private theorem comp_eq_of_square {C : Type*} [Category* C] {x y y' z z' t : C} {a : x ⟶ y}
    {b : y ⟶ z} {ab : x ⟶ z} (hab : a ≫ b = ab) {α : y ⟶ y'} {b' : y' ⟶ z'} {α' : z ⟶ z'}
    (h : α ≫ b' = b ≫ α') {δ : z' ⟶ t} {ε : z ⟶ t} {c : x ⟶ y'} {d : y' ⟶ t} {e : x ⟶ t}
    (hc : a ≫ α = c) (hd : b' ≫ δ = d) (he : a ≫ b ≫ ε = e) (H : c ≫ d = e) :
    ab ≫ α' ≫ δ = ab ≫ ε := by
  rw [← hab, Category.assoc, Category.assoc, he, ← H, ← hc, ← hd, Category.assoc,
    ← Category.assoc α, h, Category.assoc]

section Transports

variable {O : Type u} [Category.{0} O] {A : SSet.{u}} {q : A ⟶ nerve O}
  {p w s : (nerve O) _⦋0⦌}

/-- A transport restricts along maps of the parameters. -/
theorem IsTransport.comp_left {f : Edge p w} {a : K ⟶ (fibre q p : SSet.{u})}
    {b : K ⟶ (fibre q w : SSet.{u})} {h : K ⊗ Δ[1] ⟶ A} (hh : IsTransport q f a b h)
    (k : K' ⟶ K) : IsTransport q f (k ≫ a) (k ≫ b) (k ▷ Δ[1] ≫ h) := by
  refine ⟨⟨?_, fun x => ?_⟩, ?_, ?_⟩
  · rw [Category.assoc, hh.1.1, whiskerRight_snd_assoc]
  · rw [lift_whiskerRight_assoc, const_comp]
    exact hh.1.2 _
  · rw [ι₀_comp_assoc, hh.2.1, Category.assoc]
  · rw [ι₁_comp_assoc, hh.2.2, Category.assoc]

/-- The transport of a family given by an associated functor. -/
theorem IsTransport.family {f : Edge p w} {T : (fibre q p : SSet.{u}) ⟶ (fibre q w : SSet.{u})}
    {τ : (fibre q p : SSet.{u}) ⊗ Δ[1] ⟶ A} (hT : IsTransport q f (𝟙 _) T τ)
    {a : K ⟶ (fibre q p : SSet.{u})} {b : K ⟶ (fibre q w : SSet.{u})} (h : a ≫ T = b) :
    IsTransport q f a b (a ▷ Δ[1] ≫ τ) := by
  simpa [h] using hT.comp_left a

/-- The class of a transport. -/
abbrev IsTransport.cls {f : Edge p w} {a : K ⟶ (fibre q p : SSet.{u})}
    {b : K ⟶ (fibre q w : SSet.{u})} {h : K ⊗ Δ[1] ⟶ A} (hh : IsTransport q f a b h) :
    famObj (a ≫ (fibre q p).ι) ⟶ famObj (b ≫ (fibre q w).ι) :=
  MapEdge.cls h hh.2.1 hh.2.2

variable [Quasicategory A] {c : Edge p w} {d : Edge w s} {e : Edge p s}

/-- Transports over a triangle of the base compose. -/
theorem IsTransport.exists_cls_comp (hq : InnerFibration q) (hcd : Edge.CompStruct c d e)
    {P : K ⟶ (fibre q p : SSet.{u})} {Q : K ⟶ (fibre q w : SSet.{u})}
    {E : K ⟶ (fibre q s : SSet.{u})} {hc hd : K ⊗ Δ[1] ⟶ A} (Hc : IsTransport q c P Q hc)
    (Hd : IsTransport q d Q E hd) :
    ∃ (he : K ⊗ Δ[1] ⟶ A) (He : IsTransport q e P E he), Hc.cls ≫ Hd.cls = He.cls := by
  obtain ⟨τ, -, h₂, h₀, H⟩ := Hc.exists_comp hq hcd Hd
  exact ⟨_, H, (cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2 ⟨τ, h₂, h₀, rfl⟩⟩

variable (hq : IsCoCartesianFibration q) (hcd : Edge.CompStruct c d e)
  {Tc : (fibre q p : SSet.{u}) ⟶ (fibre q w : SSet.{u})} {τc : (fibre q p : SSet.{u}) ⊗ Δ[1] ⟶ A}
  (hTc : IsTransport q c (𝟙 _) Tc τc)
  {Td : (fibre q w : SSet.{u}) ⟶ (fibre q s : SSet.{u})} {τd : (fibre q w : SSet.{u}) ⊗ Δ[1] ⟶ A}
  (hTd : IsTransport q d (𝟙 _) Td τd)

include hq in
/-- The transports along the functor associated to an edge are natural. -/
theorem postHom_comp_family {a b : K ⟶ (fibre q w : SSet.{u})} {a' b' : K ⟶ (fibre q s : SSet.{u})}
    (ha : a ≫ Td = a') (hb : b ≫ Td = b') (κ : famObj a ⟶ famObj b) :
    postHom (fibre q w).ι rfl rfl κ ≫ (hTd.family hb).cls =
      (hTd.family ha).cls ≫ postHom (fibre q s).ι rfl rfl (postHom Td ha hb κ) := by
  have := hq.1
  have : Quasicategory (fibre q w : SSet.{u}) := quasicategory_fibre _ _
  rw [postHom_postHom]
  obtain ⟨h, h₀, h₁, rfl⟩ := exists_cls_eq κ
  exact postHom_cls_comp_transHom (hTd.2.1.trans (Category.id_comp _)) hTd.2.2 rfl
    (by rw [← ha, Category.assoc]) rfl (by rw [← hb, Category.assoc]) h₀ h₁

include hq hcd in
/-- The comparisons of transports along `d` with those along `c` and along the composite are
compatible. -/
theorem map_comparison_comp {P : K ⟶ (fibre q p : SSet.{u})} {Q N : K ⟶ (fibre q w : SSet.{u})}
    {E Q' N' : K ⟶ (fibre q s : SSet.{u})} (hN : P ≫ Tc = N) (hQ' : Q ≫ Td = Q')
    (hN' : N ≫ Td = N') {hc hd he : K ⊗ Δ[1] ⟶ A} (Hc : IsTransport q c P Q hc)
    (Hd : IsTransport q d Q E hd) (He : IsTransport q e P E he) (H : Hc.cls ≫ Hd.cls = He.cls)
    {κc : famObj N ⟶ famObj Q}
    (ec : (hTc.family hN).cls ≫ postHom (fibre q w).ι rfl rfl κc = Hc.cls)
    {κd : famObj Q' ⟶ famObj E}
    (ed : (hTd.family hQ').cls ≫ postHom (fibre q s).ι rfl rfl κd = Hd.cls)
    {κe : famObj N' ⟶ famObj E} (ee : (hTc.family hN).cls ≫ (hTd.family hN').cls ≫
      postHom (fibre q s).ι rfl rfl κe = He.cls) : postHom Td hN' hQ' κc ≫ κd = κe := by
  obtain ⟨t, Ht, ht⟩ := (hTc.family hN).exists_cls_comp hq.1 hcd (hTd.family hN')
  refine cls_eq_of_comp_cls_eq hq.1 Ht.1 Ht.2.1 Ht.2.2 ?_
  rw [postHom_comp _ rfl rfl rfl]
  exact comp_eq_of_square ht (postHom_comp_family hq hTd hN' hQ' κc) ec ed ee H

include hq hcd hTc hTd in
/-- **Transformations over cospans of transports.**  If `G` is `H` after transport along `c`, and
`H` followed by `ρ` factors through transport along `d`, then `H` and `G` followed by `ρ` agree on
the pairs of families with a common transport along `d` and `e`, and this identification is that
of `G` and `H` where the pair comes from a transport along `c`. -/
theorem exists_cospan_transformation [Quasicategory C] [Quasicategory C']
    {H : (fibre q w : SSet.{u}) ⊗ D ⟶ C} {G : (fibre q p : SSet.{u}) ⊗ D ⟶ C} (ρ : C ⟶ C')
    {HU : (fibre q s : SSet.{u}) ⊗ D ⟶ C'} (hG : AreNaturallyEquivalent G ((Tc ▷ D) ≫ H))
    (hU : AreNaturallyEquivalent (H ≫ ρ) ((Td ▷ D) ≫ HU)) {P : K ⟶ (fibre q p : SSet.{u})}
    {Q : K ⟶ (fibre q w : SSet.{u})} {E : K ⟶ (fibre q s : SSet.{u})} {hd he : K ⊗ Δ[1] ⟶ A}
    (Hd : IsTransport q d Q E hd) (He : IsTransport q e P E he) :
    ∃ (Φ : (K ⊗ D) ⊗ Δ[1] ⟶ C') (Φ₀ : ι₀ ≫ Φ = (Q ▷ D) ≫ H ≫ ρ)
      (Φ₁ : ι₁ ≫ Φ = (P ▷ D) ≫ G ≫ ρ), IsInvertibleTransformation Φ ∧
      ∀ {K' : SSet.{u}} (k : K' ⟶ K) (hc : K' ⊗ Δ[1] ⟶ A)
        (Hc : IsTransport q c (k ≫ P) (k ≫ Q) hc),
        Hc.cls ≫ (Hd.comp_left k).cls = (He.comp_left k).cls →
        ∃ (θ : (K' ⊗ D) ⊗ Δ[1] ⟶ C) (θ₀ : ι₀ ≫ θ = ((k ≫ Q) ▷ D) ≫ H)
          (θ₁ : ι₁ ≫ θ = ((k ≫ P) ▷ D) ≫ G), IsInvertibleTransformation θ ∧
          MapEdge.cls (θ ≫ ρ) (f := ((k ≫ Q) ▷ D) ≫ H ≫ ρ) (g := ((k ≫ P) ▷ D) ≫ G ≫ ρ)
              (by rw [← Category.assoc, θ₀, Category.assoc])
              (by rw [← Category.assoc, θ₁, Category.assoc]) =
            MapEdge.cls ((k ▷ D) ▷ Δ[1] ≫ Φ)
              (by rw [ι₀_comp_assoc, Φ₀, comp_whiskerRight_assoc])
              (by rw [ι₁_comp_assoc, Φ₁, comp_whiskerRight_assoc]) := by
  have := hq.1
  have : Quasicategory (fibre q p : SSet.{u}) := quasicategory_fibre _ _
  have : Quasicategory (fibre q w : SSet.{u}) := quasicategory_fibre _ _
  have : Quasicategory (fibre q s : SSet.{u}) := quasicategory_fibre _ _
  obtain ⟨t, Ht, ht⟩ := (hTc.family rfl).exists_cls_comp hq.1 hcd
    (hTd.family (a := P ≫ Tc) rfl)
  obtain ⟨κe, _, ee⟩ := exists_isIso_comparison hq Ht.1 He.1 Ht.2.1 Ht.2.2 He.2.1 He.2.2
  obtain ⟨κd, _, ed⟩ := exists_isIso_comparison hq (hTd.family (a := Q) rfl).1 Hd.1
    (hTd.family (a := Q) rfl).2.1 (hTd.family (a := Q) rfl).2.2 Hd.2.1 Hd.2.2
  obtain ⟨β, β₀, β₁, hβ⟩ := hU
  obtain ⟨γ, γ₀, γ₁, hγ⟩ := hG
  have hδ := isIso_factorHom β₀ β₁ hβ rfl κd
  have hε := isIso_factorHom β₀ β₁ hβ rfl κe
  have hΓ := isIso_factorHom γ₀ γ₁ hγ rfl (𝟙 (famObj (P ≫ Tc)))
  have hΨ : IsIso (cospanHom γ₀ γ₁ β₀ β₁ κd κe) :=
    IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' hε inferInstance)
  obtain ⟨Φ, Φ₀, Φ₁, hΦ⟩ := exists_cls_eq (inv (cospanHom γ₀ γ₁ β₀ β₁ κd κe))
  refine ⟨Φ, Φ₀, Φ₁, ?_, fun {K'} k hc Hc H => ?_⟩
  · have : IsIso (MapEdge.cls Φ Φ₀ Φ₁) := hΦ ▸ inferInstance
    exact isInvertibleTransformation_of_isIso_cls Φ₀ Φ₁
  obtain ⟨κc, _, ec⟩ := exists_isIso_comparison hq (hTc.family (Category.assoc k P Tc)).1 Hc.1
    (hTc.family (Category.assoc k P Tc)).2.1 (hTc.family (Category.assoc k P Tc)).2.2 Hc.2.1 Hc.2.2
  have hκ := isIso_factorHom γ₀ γ₁ hγ (Category.assoc k P Tc) κc
  obtain ⟨θ, θ₀, θ₁, hθ⟩ := exists_cls_eq (inv (factorHom γ₀ γ₁ (Category.assoc k P Tc) κc))
  refine ⟨θ, θ₀, θ₁, ?_, ?_⟩
  · have : IsIso (MapEdge.cls θ θ₀ θ₁) := hθ ▸ inferInstance
    exact isInvertibleTransformation_of_isIso_cls θ₀ θ₁
  have ed' := restrict_comparison (fibre q s).ι k (Category.assoc k Q (fibre q w).ι).symm rfl rfl ed
  have ee' := restrict_comparison (fibre q s).ι k (Category.assoc k P (fibre q p).ι).symm rfl rfl ee
  have ht' := restrict_cls_comp k (Category.assoc k P (fibre q p).ι).symm
    (Category.assoc k (P ≫ Tc) (fibre q w).ι).symm
      (Category.assoc k ((P ≫ Tc) ≫ Td) (fibre q s).ι).symm ht
  simp only [← comp_whiskerRight_assoc] at ed' ht'
  have key := map_comparison_comp hq hcd hTc hTd (Category.assoc k P Tc) (Category.assoc k Q Td)
    (Category.assoc k (P ≫ Tc) Td) Hc (Hd.comp_left k) (He.comp_left k) H ec ed'
    (κe := preHom k rfl rfl κe)
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ht').trans ee'))
  have hρ := preHom_cospanHom γ₀ γ₁ β₀ β₁ k κd κe key
  have hθρ := postHom_cls ρ (Category.assoc _ _ _) (Category.assoc _ _ _) θ₀ θ₁
  have hΦk := preHom_cls (k ▷ D) (comp_whiskerRight_assoc _ _ _ _).symm
    (comp_whiskerRight_assoc _ _ _ _).symm Φ₀ Φ₁
  rw [hθ, postHom_inv] at hθρ
  rw [hΦ, preHom_inv] at hΦk
  exact hθρ.symm.trans ((IsIso.inv_eq_inv.2 hρ.symm).trans hΦk)

end Transports

end SatakeTheory
