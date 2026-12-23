import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.CurveClasses.TransitionUnit

/-!
# Maps with the same values have naturally isomorphic restrictions to two charts

Two maps from the points of an integral scheme to the classifying stack of `𝔾ₘ` with isomorphic
values at all points, trivial on two affine charts glued along `τ`, are isomorphic naturally on
the points of the two charts.

Original citation: Jouanolou, Une suite exacte de Mayer-Vietoris en K-théorie algébrique.
See more: Schnell, Complex Manifolds (after Jouanolou, 1973).

## Main results

* `LanglandsSpectral.CurveClasses.exists_natural_of_compatible`: compatible isomorphisms at two
  points extend naturally to the points they reach;
* `LanglandsSpectral.CurveClasses.exists_natural_of_values`: the two charts.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite DerivedGeometry
open SatakeTheory.RankOne.SmoothCrystalsLight (openPoint)
open ClassicalLanglands (germAlgHom schemePrestack)
open AlgebraicSet (functionFieldAlgebra)
open SatakeTheory.RankOne.LanglandsSpectral.RK1 (classifyingGm trivialPointGm autTrivialPointGmEquiv)
open SatakeTheory.RankOne.LanglandsStatement.RankOne (gmPointsEquiv)

namespace SatakeTheory.RankOne.LanglandsSpectral.CurveClasses

/-- **Compatible isomorphisms at two points extend naturally to the points they reach**, when
morphisms out of each are unique. -/
theorem exists_natural_of_compatible {k : Type u} [CommRing k] {P Q : ClassicalPrestack k}
    {F F' : P.toBasedCategory ⥤ᵇ Q.toBasedCategory} {a b : P.obj}
    {φ : F.obj a ⟶ F'.obj a} {ψ : F.obj b ⟶ F'.obj b}
    (hφ : Q.p.map φ = eqToHom ((F.w_obj a).trans (F'.w_obj a).symm))
    (hψ : Q.p.map ψ = eqToHom ((F.w_obj b).trans (F'.w_obj b).symm))
    (ha : ∀ q (f f' : a ⟶ q), f = f') (hb : ∀ q (f f' : b ⟶ q), f = f')
    (hab : ∀ q (f : a ⟶ q) (f' : b ⟶ q), ∃ g : F.obj q ⟶ F'.obj q,
      Q.p.map g = eqToHom ((F.w_obj q).trans (F'.w_obj q).symm) ∧
        F.map f ≫ g = φ ≫ F'.map f ∧ F.map f' ≫ g = ψ ≫ F'.map f') :
    ∃ η : ∀ q, Nonempty (a ⟶ q) ∨ Nonempty (b ⟶ q) → (F.obj q ⟶ F'.obj q),
      (∀ q hq, Q.p.map (η q hq) = eqToHom ((F.w_obj q).trans (F'.w_obj q).symm)) ∧
      ∀ {p q : P.obj} (hp : Nonempty (a ⟶ p) ∨ Nonempty (b ⟶ p))
        (hq : Nonempty (a ⟶ q) ∨ Nonempty (b ⟶ q)) (m : p ⟶ q),
        F.map m ≫ η q hq = η p hp ≫ F'.map m := by
  have hsq : ∀ {p q : P.obj} {g : F.obj p ⟶ F'.obj p},
      Q.p.map g = eqToHom ((F.w_obj p).trans (F'.w_obj p).symm) → ∀ m : p ⟶ q,
      Q.p.map (F.map m) ≫ eqToHom ((F.w_obj q).trans (F'.w_obj q).symm) =
        Q.p.map (g ≫ F'.map m) := fun {p q g} hg m => by
    have e := Functor.congr_hom F.w m
    have e' := Functor.congr_hom F'.w m
    simp only [Functor.comp_map] at e e'
    rw [Functor.map_comp, hg, e, e']
    simp
  have key : ∀ q, Nonempty (a ⟶ q) ∨ Nonempty (b ⟶ q) → ∃ g : F.obj q ⟶ F'.obj q,
      Q.p.map g = eqToHom ((F.w_obj q).trans (F'.w_obj q).symm) ∧
        (∀ f : a ⟶ q, F.map f ≫ g = φ ≫ F'.map f) ∧ ∀ f : b ⟶ q, F.map f ≫ g = ψ ≫ F'.map f := by
    intro q hq
    rcases isEmpty_or_nonempty (a ⟶ q) with h | ⟨⟨f⟩⟩
    · obtain ⟨f⟩ := hq.resolve_left fun h' => h.elim h'.some
      obtain ⟨g, ⟨hg, eg⟩, -⟩ := ClassicalPrestack.existsUnique_factor Q (F.map f) (ψ ≫ F'.map f)
        (eqToHom ((F.w_obj q).trans (F'.w_obj q).symm)) (hsq hψ f)
      exact ⟨g, hg, fun f' => h.elim f', fun f' => hb q f f' ▸ eg⟩
    · rcases isEmpty_or_nonempty (b ⟶ q) with h | ⟨⟨f'⟩⟩
      · obtain ⟨g, ⟨hg, eg⟩, -⟩ := ClassicalPrestack.existsUnique_factor Q (F.map f) (φ ≫ F'.map f)
          (eqToHom ((F.w_obj q).trans (F'.w_obj q).symm)) (hsq hφ f)
        exact ⟨g, hg, fun f'' => ha q f f'' ▸ eg, fun f'' => h.elim f''⟩
      · obtain ⟨g, hg, e₁, e₂⟩ := hab q f f'
        exact ⟨g, hg, fun f'' => ha q f f'' ▸ e₁, fun f'' => hb q f' f'' ▸ e₂⟩
  choose η hη hηa hηb using key
  refine ⟨η, hη, fun {p q} hp hq m => ?_⟩
  have hbase : Q.p.map (F.map m ≫ η q hq) = Q.p.map (η p hp ≫ F'.map m) := by
    rw [Functor.map_comp, hη q hq]
    exact hsq (hη p hp) m
  rcases id hp with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
  · refine hom_ext_of_comp Q (F.map f) hbase ?_
    have h := hηa q hq (f ≫ m)
    rw [F.map_comp, F'.map_comp, ← Category.assoc φ, ← hηa p hp f, Category.assoc] at h
    simpa using h
  · refine hom_ext_of_comp Q (F.map f) hbase ?_
    have h := hηb q hq (f ≫ m)
    rw [F.map_comp, F'.map_comp, ← Category.assoc ψ, ← hηb p hp f, Category.assoc] at h
    simpa using h

/-- An adjusted square restricts the adjusted sides. -/
theorem comp_eq_of_square {C : Type*} [Category C] {o o' x x' y y' : C} {t : o ⟶ o'} {a : o ⟶ x}
    [IsIso a] {a' : o' ⟶ x'} {g : o ⟶ y} {g' : o' ⟶ y'} {f : x ⟶ x'} {f' : y ⟶ y'} {θ : x' ⟶ y'}
    (ea : t ≫ a' = a ≫ f) (eθ : f ≫ θ = (inv a ≫ g) ≫ f') (eg : t ≫ g' = g ≫ f') :
    t ≫ (a' ≫ θ) = t ≫ g' := by
  rw [← Category.assoc, ea, Category.assoc, eθ, eg, Category.assoc, IsIso.hom_inv_id_assoc]

/-- Restricted sides that agree give the adjusted square. -/
theorem square_of_comp_eq {C : Type*} [Category C] {o o' x x' y y' : C} {t : o ⟶ o'} {a : o ⟶ x}
    [IsIso a] {a' : o' ⟶ x'} {g : o ⟶ y} {g' : o' ⟶ y'} {f : x ⟶ x'} {f' : y ⟶ y'} {θ : x' ⟶ y'}
    (ea : t ≫ a' = a ≫ f) (d : a' ≫ θ = g') (eg : t ≫ g' = g ≫ f') :
    f ≫ θ = (inv a ≫ g) ≫ f' := by
  rw [← cancel_epi a, ← Category.assoc, ← ea, Category.assoc, d, eg, Category.assoc,
    IsIso.hom_inv_id_assoc]

section

variable {k : CommRingCat.{u}} {R : CommAlgCat.{u} k} {y : (classifyingGm k).obj}

/-- Trivialisations of ratio one are equal. -/
theorem IsTrivialisation.eq_of_ratio_eq_one {α β : (trivialPointGm k).obj R ⟶ y}
    (hα : IsTrivialisation α) (hβ : IsTrivialisation β) (h : trivialisationRatio hα hβ = 1) :
    α = β := by
  obtain ⟨v, hv, e⟩ := exists_comparison hα hβ
  rw [trivialisationRatio_eq hα hβ v hv e, ← trivialisationRatio_self hα,
    trivialisationRatio_eq hα hα (𝟙 _) (CategoryTheory.Functor.map_id _ _)
      (Category.id_comp _)] at h
  have hv' : (⟨v, hv⟩ : {g : (trivialPointGm k).obj R ⟶ (trivialPointGm k).obj R //
      (classifyingGm k).p.map g = 𝟙 _}) = ⟨𝟙 _, CategoryTheory.Functor.map_id _ _⟩ :=
    (autTrivialPointGmEquiv R).injective ((gmPointsEquiv R).injective h)
  rw [← e, show v = 𝟙 _ from congrArg Subtype.val hv', Category.id_comp]

/-- There is a trivialisation with any ratio to a given one. -/
theorem IsTrivialisation.exists_ratio_eq {α : (trivialPointGm k).obj R ⟶ y}
    (hα : IsTrivialisation α) (u : Rˣ) :
    ∃ (β : (trivialPointGm k).obj R ⟶ y) (hβ : IsTrivialisation β),
      trivialisationRatio hα hβ = u := by
  obtain ⟨⟨v, hv⟩, hu⟩ := (autTrivialPointGmEquiv R).surjective ((gmPointsEquiv R).symm u)
  obtain ⟨h, hα'⟩ := id hα
  have hβ : IsTrivialisation (v ≫ α) :=
    ⟨h, by rw [Functor.map_comp, hv, hα', Category.id_comp]⟩
  refine ⟨v ≫ α, hβ, (trivialisationRatio_eq hα hβ v hv rfl).trans ?_⟩
  rw [trivialUnit, hu, Equiv.apply_symm_apply]

end

section Points

variable {k : CommRingCat.{u}} {X : Over (Spec k)}
  {F F₀ : (schemePrestack X).toBasedCategory ⥤ᵇ (classifyingGm k).toBasedCategory}
  {c₁ c₂ w : (schemePrestack X).obj}

/-- Cancelling in two products with one value. -/
theorem eq_of_mul_eq {G : Type*} [CommGroup G] {v a x b y r s z : G} (h₁ : v = a * x)
    (h₂ : v = b * y) (ha : a = r) (hy : y = s) (h : b * s = z * r) : x = z := by
  subst ha hy
  exact mul_left_cancel (h₁.symm.trans (h₂.trans (h.trans (mul_comm z a))))

/-- An isomorphism of values carrying one of two trivialisations to another carries the second to
the one in the same ratio. -/
theorem comp_eq_of_ratio {z : (schemePrestack X).obj} {θ : F.obj z ⟶ F₀.obj z}
    (hθ : (classifyingGm k).p.map θ = eqToHom ((F.w_obj z).trans (F₀.w_obj z).symm))
    {α α' : (trivialPointGm k).obj z.1 ⟶ F.obj z} {γ γ' : (trivialPointGm k).obj z.1 ⟶ F₀.obj z}
    (hα : IsTrivialisation α) (hα' : IsTrivialisation α') (hγ : IsTrivialisation γ)
    (hγ' : IsTrivialisation γ') (h : α ≫ θ = γ)
    (hr : trivialisationRatio hγ hγ' = trivialisationRatio hα hα') : α' ≫ θ = γ' := by
  subst h
  refine (hα'.comp hθ).eq_of_ratio_eq_one hγ' ?_
  refine (mul_right_inj (trivialisationRatio (hα.comp hθ) (hα'.comp hθ))).1 ?_
  rw [mul_one, ← trivialisationRatio_trans, trivialisationRatio_comp hα hα' hθ]
  exact hr

/-- The composite of an inverse trivialisation with a trivialisation is over the identity. -/
theorem map_inv_comp {z : (schemePrestack X).obj}
    {α : (trivialPointGm k).obj z.1 ⟶ F.obj z} {γ : (trivialPointGm k).obj z.1 ⟶ F₀.obj z}
    (hα : IsTrivialisation α) (hγ : IsTrivialisation γ) [IsIso α] :
    (classifyingGm k).p.map (inv α ≫ γ) = eqToHom ((F.w_obj z).trans (F₀.w_obj z).symm) := by
  obtain ⟨h, hα⟩ := hα
  obtain ⟨h', hγ⟩ := hγ
  rw [Functor.map_comp, Functor.map_inv, IsIso.inv_comp_eq, hα, hγ, eqToHom_trans]

/-- Where the transitions differ by units of the two points, isomorphisms of values can be chosen
to agree after restriction. -/
theorem exists_agreeing_restrictions (r₁ : c₁ ⟶ w) (r₂ : c₂ ⟶ w)
    {α₁ : (trivialPointGm k).obj c₁.1 ⟶ F.obj c₁} {α₂ : (trivialPointGm k).obj c₂.1 ⟶ F.obj c₂}
    {β₁ : (trivialPointGm k).obj c₁.1 ⟶ F₀.obj c₁} {β₂ : (trivialPointGm k).obj c₂.1 ⟶ F₀.obj c₂}
    (hα₁ : IsTrivialisation α₁) (hα₂ : IsTrivialisation α₂) (hβ₁ : IsTrivialisation β₁)
    (hβ₂ : IsTrivialisation β₂) {α₁' α₂' : (trivialPointGm k).obj w.1 ⟶ F.obj w}
    {β₁' β₂' : (trivialPointGm k).obj w.1 ⟶ F₀.obj w} (hα₁' : IsTrivialisation α₁')
    (hα₂' : IsTrivialisation α₂') (hβ₁' : IsTrivialisation β₁') (hβ₂' : IsTrivialisation β₂')
    (ea₁ : (trivialPointGm k).map r₁.1 ≫ α₁' = α₁ ≫ F.map r₁)
    (ea₂ : (trivialPointGm k).map r₂.1 ≫ α₂' = α₂ ≫ F.map r₂)
    (eb₁ : (trivialPointGm k).map r₁.1 ≫ β₁' = β₁ ≫ F₀.map r₁)
    (eb₂ : (trivialPointGm k).map r₂.1 ≫ β₂' = β₂ ≫ F₀.map r₂) (r : c₁.1ˣ) (s : c₂.1ˣ)
    (hrs : trivialisationRatio hβ₁' hβ₂' * Units.map r₂.1.hom.toRingHom.toMonoidHom s =
      trivialisationRatio hα₁' hα₂' * Units.map r₁.1.hom.toRingHom.toMonoidHom r) :
    ∃ (φ₁ : F.obj c₁ ⟶ F₀.obj c₁) (φ₂ : F.obj c₂ ⟶ F₀.obj c₂) (θ : F.obj w ⟶ F₀.obj w),
      (classifyingGm k).p.map φ₁ = eqToHom ((F.w_obj _).trans (F₀.w_obj _).symm) ∧
      (classifyingGm k).p.map φ₂ = eqToHom ((F.w_obj _).trans (F₀.w_obj _).symm) ∧
      (classifyingGm k).p.map θ = eqToHom ((F.w_obj _).trans (F₀.w_obj _).symm) ∧
      F.map r₁ ≫ θ = φ₁ ≫ F₀.map r₁ ∧ F.map r₂ ≫ θ = φ₂ ≫ F₀.map r₂ := by
  -- the adjusted trivialisations of the values of `F₀`
  obtain ⟨γ₁, hγ₁, hr⟩ := hβ₁.exists_ratio_eq r
  obtain ⟨γ₂, hγ₂, hs⟩ := hβ₂.exists_ratio_eq s
  obtain ⟨γ₁', hγ₁', ec₁⟩ := exists_pointRestriction hγ₁ r₁
  obtain ⟨γ₂', hγ₂', ec₂⟩ := exists_pointRestriction hγ₂ r₂
  have hr' := (trivialisationRatio_restrict hβ₁ hγ₁ hβ₁' hγ₁' r₁.1 (F₀.map r₁) eb₁ ec₁).trans
    (congrArg _ hr)
  have hs' := (trivialisationRatio_restrict hβ₂ hγ₂ hβ₂' hγ₂' r₂.1 (F₀.map r₂) eb₂ ec₂).trans
    (congrArg _ hs)
  have := hα₁.isIso
  have := hα₂.isIso
  have hφ₁ := map_inv_comp hα₁ hγ₁
  have hφ₂ := map_inv_comp hα₂ hγ₂
  obtain ⟨θW, hθW, eW₁⟩ := exists_valueRestriction (inv α₁ ≫ γ₁) hφ₁ r₁
  -- the two restrictions to the overlap agree
  have d₁ : α₁' ≫ θW = γ₁' :=
    IsTrivialisation.eq_of_comp (hα₁'.comp hθW) hγ₁' r₁.1 (comp_eq_of_square ea₁ eW₁ ec₁)
  have d₂ : α₂' ≫ θW = γ₂' := by
    refine comp_eq_of_ratio hθW hα₁' hα₂' hγ₁' hγ₂' d₁ ?_
    exact eq_of_mul_eq (trivialisationRatio_trans hβ₁' hγ₁' hγ₂')
      (trivialisationRatio_trans hβ₁' hβ₂' hγ₂') hr' hs' hrs
  have eW₂ : F.map r₂ ≫ θW = (inv α₂ ≫ γ₂) ≫ F₀.map r₂ := square_of_comp_eq ea₂ d₂ ec₂
  exact ⟨inv α₁ ≫ γ₁, inv α₂ ≫ γ₂, θW, hφ₁, hφ₂, hθW, eW₁, eW₂⟩

/-- Isomorphisms agreeing after restriction to a common point agree on all its targets. -/
theorem exists_filler {φ₁ : F.obj c₁ ⟶ F₀.obj c₁} {φ₂ : F.obj c₂ ⟶ F₀.obj c₂}
    {θ : F.obj w ⟶ F₀.obj w}
    (hθ : (classifyingGm k).p.map θ = eqToHom ((F.w_obj w).trans (F₀.w_obj w).symm))
    {r₁ : c₁ ⟶ w} {r₂ : c₂ ⟶ w} (e₁ : F.map r₁ ≫ θ = φ₁ ≫ F₀.map r₁)
    (e₂ : F.map r₂ ≫ θ = φ₂ ≫ F₀.map r₂) {q : (schemePrestack X).obj} {f₁ : c₁ ⟶ q}
    {f₂ : c₂ ⟶ q} (m : w ⟶ q) (hm₁ : f₁ = r₁ ≫ m) (hm₂ : f₂ = r₂ ≫ m) :
    ∃ g : F.obj q ⟶ F₀.obj q,
      (classifyingGm k).p.map g = eqToHom ((F.w_obj q).trans (F₀.w_obj q).symm) ∧
        F.map f₁ ≫ g = φ₁ ≫ F₀.map f₁ ∧ F.map f₂ ≫ g = φ₂ ≫ F₀.map f₂ := by
  obtain ⟨g, hg, eg⟩ := exists_valueRestriction θ hθ m
  refine ⟨g, hg, ?_, ?_⟩
  · rw [hm₁, F.map_comp, F₀.map_comp, Category.assoc, eg, ← Category.assoc, e₁, Category.assoc]
  · rw [hm₂, F.map_comp, F₀.map_comp, Category.assoc, eg, ← Category.assoc, e₂, Category.assoc]

/-- **Agreeing isomorphisms at two points extend naturally to the points they reach**, when
morphisms out of each are unique and targets of both come from their common restriction. -/
theorem exists_natural_of_agreeing {φ₁ : F.obj c₁ ⟶ F₀.obj c₁} {φ₂ : F.obj c₂ ⟶ F₀.obj c₂}
    {θ : F.obj w ⟶ F₀.obj w}
    (hφ₁ : (classifyingGm k).p.map φ₁ = eqToHom ((F.w_obj _).trans (F₀.w_obj _).symm))
    (hφ₂ : (classifyingGm k).p.map φ₂ = eqToHom ((F.w_obj _).trans (F₀.w_obj _).symm))
    (hθ : (classifyingGm k).p.map θ = eqToHom ((F.w_obj w).trans (F₀.w_obj w).symm))
    {r₁ : c₁ ⟶ w} {r₂ : c₂ ⟶ w} (e₁ : F.map r₁ ≫ θ = φ₁ ≫ F₀.map r₁)
    (e₂ : F.map r₂ ≫ θ = φ₂ ≫ F₀.map r₂)
    (h₁ : ∀ q (f f' : c₁ ⟶ q), f = f') (h₂ : ∀ q (f f' : c₂ ⟶ q), f = f')
    (hw : ∀ q, (c₁ ⟶ q) → (c₂ ⟶ q) → Nonempty (w ⟶ q)) :
    ∃ η : ∀ q, Nonempty (c₁ ⟶ q) ∨ Nonempty (c₂ ⟶ q) → (F.obj q ⟶ F₀.obj q),
      (∀ q hq, (classifyingGm k).p.map (η q hq) =
        eqToHom ((F.w_obj q).trans (F₀.w_obj q).symm)) ∧
      ∀ {p q} (hp : Nonempty (c₁ ⟶ p) ∨ Nonempty (c₂ ⟶ p))
        (hq : Nonempty (c₁ ⟶ q) ∨ Nonempty (c₂ ⟶ q)) (φ : p ⟶ q),
        F.map φ ≫ η q hq = η p hp ≫ F₀.map φ :=
  exists_natural_of_compatible (F := F) (F' := F₀) hφ₁ hφ₂ h₁ h₂ fun q f₁ f₂ =>
    (hw q f₁ f₂).elim fun m => exists_filler hθ e₁ e₂ m (h₁ _ _ _) (h₂ _ _ _)

end Points

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] DerivedGeometry.sectionsAlgebra

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- A point through an affine open comes from it in one way. -/
theorem chartPoint_hom_ext {U : X.left.Opens} (hU : IsAffineOpen U) {q : (schemePrestack X).obj}
    (f f' : chartPoint hU ⟶ q) : f = f' :=
  CategoryOfElements.ext _ _ _ (congrArg Quiver.Hom.unop (algSpec.fullyFaithful.map_injective
    ((cancel_mono (openPoint hU)).1 (f.2.trans f'.2.symm))))

/-- A point through two affine opens comes from their intersection. -/
theorem exists_chartPoint_inf_hom {U₁ U₂ : X.left.Opens} (hU₁ : IsAffineOpen U₁)
    (hU₂ : IsAffineOpen U₂) (hW : IsAffineOpen (U₁ ⊓ U₂)) {q : (schemePrestack X).obj}
    (f₁ : chartPoint hU₁ ⟶ q) (f₂ : chartPoint hU₂ ⟶ q) :
    Nonempty (chartPoint hW ⟶ q) := by
  have key : ∀ {U : X.left.Opens} (hU : IsAffineOpen U) (f : chartPoint hU ⟶ q),
      Set.range q.2.left ⊆ (U : Set X.left) := fun {U} hU f => by
    rw [← show (algSpec (CommRingCat.of k)).map f.1.op ≫ openPoint hU = q.2 from f.2,
      Over.comp_left]
    rintro _ ⟨x, rfl⟩
    rw [← hU.range_fromSpec]
    exact ⟨_, rfl⟩
  have hr : Set.range q.2.left ⊆ Set.range hW.fromSpec := by
    rw [hW.range_fromSpec]
    exact fun x hx => ⟨key hU₁ f₁ hx, key hU₂ f₂ hx⟩
  let l : (algSpec (CommRingCat.of k)).obj (op q.1) ⟶
      (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k Γ(X.left, U₁ ⊓ U₂))) :=
    Over.homMk (IsOpenImmersion.lift hW.fromSpec q.2.left hr) (by
      rw [← Over.w (openPoint hW), ← Category.assoc]
      exact (congrArg (· ≫ X.hom) (IsOpenImmersion.lift_fac _ _ hr)).trans (Over.w q.2))
  obtain ⟨φ, hφ⟩ := (algSpec.fullyFaithful.map_bijective _ _).2 l
  exact ⟨⟨φ.unop, (congrArg (· ≫ openPoint hW) hφ).trans
    (Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ hr))⟩⟩

variable [AlgebraicGeometry.IsIntegral X.left]
  {F F₀ : (schemePrestack X).toBasedCategory ⥤ᵇ
    (classifyingGm (CommRingCat.of k)).toBasedCategory}

/-- **Maps with the same values are naturally isomorphic on the points of two charts.** -/
theorem exists_natural_of_values
    (hiso : ∀ z, ∃ θ : F.obj z ⟶ F₀.obj z, (classifyingGm (CommRingCat.of k)).p.map θ =
      eqToHom ((F.w_obj z).trans (F₀.w_obj z).symm))
    {U₁ U₂ : X.left.Opens} [Nonempty U₁] [Nonempty U₂] [Nonempty ↑(U₁ ⊓ U₂)]
    (hU₁ : IsAffineOpen U₁) (hU₂ : IsAffineOpen U₂) (hW : IsAffineOpen (U₁ ⊓ U₂))
    {α₁ : (trivialPointGm _).obj (chartPoint hU₁).1 ⟶ F.obj (chartPoint hU₁)}
    {α₂ : (trivialPointGm _).obj (chartPoint hU₂).1 ⟶ F.obj (chartPoint hU₂)}
    (hα₁ : IsTrivialisation α₁) (hα₂ : IsTrivialisation α₂) :
    letI := functionFieldAlgebra X.hom
    ∀ {τ : X.left.functionField}, τ ≠ 0 → τ ∈ (germAlgHom U₁).range →
      τ⁻¹ ∈ (germAlgHom U₂).range →
      (∀ x ∈ (germAlgHom U₁).range, ∃ n : ℕ, x * τ⁻¹ ^ n ∈ (germAlgHom U₂).range) →
      (∀ x ∈ (germAlgHom U₂).range, ∃ n : ℕ, x * τ ^ n ∈ (germAlgHom U₁).range) →
      (∀ x ∈ (germAlgHom (U₁ ⊓ U₂)).range, ∃ n : ℕ, x * τ ^ n ∈ (germAlgHom U₁).range) →
      ∃ η : ∀ q, Nonempty (chartPoint hU₁ ⟶ q) ∨ Nonempty (chartPoint hU₂ ⟶ q) →
          (F.obj q ⟶ F₀.obj q),
        (∀ q hq, (classifyingGm (CommRingCat.of k)).p.map (η q hq) =
          eqToHom ((F.w_obj q).trans (F₀.w_obj q).symm)) ∧
        ∀ {p q} (hp : Nonempty (chartPoint hU₁ ⟶ p) ∨ Nonempty (chartPoint hU₂ ⟶ p))
          (hq : Nonempty (chartPoint hU₁ ⟶ q) ∨ Nonempty (chartPoint hU₂ ⟶ q)) (φ : p ⟶ q),
          F.map φ ≫ η q hq = η p hp ≫ F₀.map φ := by
  let _ := functionFieldAlgebra X.hom
  intro τ hτ hτ₁ hτ₂ h₁₂ h₂₁ h₀
  obtain ⟨θ₁, hθ₁⟩ := hiso (chartPoint hU₁)
  obtain ⟨θ₂, hθ₂⟩ := hiso (chartPoint hU₂)
  have hβ₁ := hα₁.comp hθ₁
  have hβ₂ := hα₂.comp hθ₂
  obtain ⟨α₁', hα₁', ea₁⟩ := exists_pointRestriction hα₁ (chartRestriction hU₁ hW inf_le_left)
  obtain ⟨α₂', hα₂', ea₂⟩ := exists_pointRestriction hα₂ (chartRestriction hU₂ hW inf_le_right)
  obtain ⟨β₁', hβ₁', eb₁⟩ := exists_pointRestriction hβ₁ (chartRestriction hU₁ hW inf_le_left)
  obtain ⟨β₂', hβ₂', eb₂⟩ := exists_pointRestriction hβ₂ (chartRestriction hU₂ hW inf_le_right)
  obtain ⟨r, s, hrs⟩ := exists_units_transition (F := F) (F₀ := F₀) hiso hU₁ hU₂ hW hα₁ hα₂
    hβ₁ hβ₂ hα₁' hα₂' hβ₁' hβ₂' ea₁ ea₂ eb₁ eb₂ hτ hτ₁ hτ₂ h₁₂ h₂₁ h₀
  obtain ⟨φ₁, φ₂, θW, hφ₁, hφ₂, hθW, eW₁, eW₂⟩ := exists_agreeing_restrictions (F := F) (F₀ := F₀)
    (chartRestriction hU₁ hW inf_le_left)
    (chartRestriction hU₂ hW inf_le_right) hα₁ hα₂ hβ₁ hβ₂ hα₁' hα₂' hβ₁' hβ₂' ea₁ ea₂ eb₁ eb₂
    r s hrs
  exact exists_natural_of_agreeing hφ₁ hφ₂ hθW eW₁ eW₂ (fun _ => chartPoint_hom_ext hU₁)
    (fun _ => chartPoint_hom_ext hU₂) fun _ => exists_chartPoint_inf_hom hU₁ hU₂ hW

end SatakeTheory.RankOne.LanglandsSpectral.CurveClasses

end
