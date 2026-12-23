import Mathlib.CategoryTheory.HomCongr
import Mathlib.CategoryTheory.Products.Basic

/-!
# Arrows given by constants

Sheaves `N` act on modules `y` with values `R (N, y)`, and `Q` is the functor of constant sheaves.
The arrows from the values of a module `A` to those of `y` at a constant sheaf may come from arrows
`A ⟶ y`.  Let a functor `Φ` of modules commute with the actions, and let an arrow `u : O ⟶ Φ A`
corepresent it.  Then the values of `u` corepresent `Φ` at all sheaves.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.HasConstants`: arrows given by those of modules.
* `SatakeTheory.CoarseFunctor.HasConstants.of_iso`,
  `SatakeTheory.CoarseFunctor.HasConstants.of_iso_right`: isomorphic values and modules.
* `SatakeTheory.CoarseFunctor.hasConstants_comp_iff`,
  `SatakeTheory.CoarseFunctor.hasConstants_prod_comp_iff`: values and modules in larger categories.
* `SatakeTheory.CoarseFunctor.bijective_of_hasConstants`: the values of `u`.
-/

open CategoryTheory
open scoped CategoryTheory.Prod

namespace SatakeTheory.CoarseFunctor

variable {V T C D B E : Type*} [Category* V] [Category* T] [Category* C] [Category* D] [Category* B]
  [Category* E]

/-- Arrows `R (Q S, A) ⟶ R (Q S, y)` given by arrows `A ⟶ y` come from one couniversal arrow out of
values of `Q`. -/
def HasConstants (Q : V ⥤ T) (R : T × C ⥤ D) (A : C) (S : V) (y : C) : Prop :=
  ∃ (c : V) (ε : R.obj (Q.obj c, A) ⟶ R.obj (Q.obj S, y)) (e : (A ⟶ y) ≃ (S ⟶ c)),
    (∀ N, Function.Bijective fun φ : N ⟶ Q.obj c => R.map (φ ×ₘ 𝟙 A) ≫ ε) ∧
      ∀ h, R.map (Q.map (e h) ×ₘ 𝟙 A) ≫ ε = R.map (𝟙 (Q.obj S) ×ₘ h)

section Comparison

variable {C' D' : Type*} [Category* C'] [Category* D'] {Q : V ⥤ T} {R : T × C ⥤ D} {S : V}

/-- Isomorphic values have the same constants. -/
theorem HasConstants.of_iso {R' : T × C ⥤ D} (α : R ≅ R') {A y : C} (h : HasConstants Q R A S y) :
    HasConstants Q R' A S y := by
  obtain ⟨c, ε, e, hε, he⟩ := h
  refine ⟨c, α.inv.app _ ≫ ε ≫ α.hom.app _, e, fun N => ?_, fun h => ?_⟩
  · refine (congrArg Function.Bijective (funext fun φ => ?_)).mp
      ((Iso.homCongr (α.app (N, A)) (α.app (Q.obj S, y))).bijective.comp (hε N))
    simp
  · rw [α.inv.naturality_assoc, reassoc_of% he h]
    simp

/-- Isomorphic modules have the same constants. -/
theorem HasConstants.of_iso_right {A y y' : C} (f : y ≅ y') (h : HasConstants Q R A S y) :
    HasConstants Q R A S y' := by
  obtain ⟨c, ε, e, hε, he⟩ := h
  let j : R.obj (Q.obj S, y) ≅ R.obj (Q.obj S, y') := R.mapIso ((Iso.refl _).prod f)
  refine ⟨c, ε ≫ j.hom, f.symm.homToEquiv.trans e, fun N => ?_, fun h => ?_⟩
  · refine (congrArg Function.Bijective (funext fun φ => ?_)).mp
      (j.homToEquiv.bijective.comp (hε N))
    simp
  · rw [← Category.assoc]
    refine (congrArg (· ≫ j.hom) (he _)).trans ?_
    rw [Functor.mapIso_hom, ← R.map_comp]
    exact congrArg R.map (Prod.ext (Category.comp_id _) (by simp))

/-- The values may be moved by a fully faithful functor. -/
theorem hasConstants_comp_iff (G : D ⥤ D') [G.Full] [G.Faithful] {A y : C} :
    HasConstants Q (R ⋙ G) A S y ↔ HasConstants Q R A S y := by
  have key {c : V} (ε : R.obj (Q.obj c, A) ⟶ R.obj (Q.obj S, y)) (N : T) :
      (Function.Bijective fun φ : N ⟶ Q.obj c => (R ⋙ G).map (φ ×ₘ 𝟙 A) ≫ G.map ε) ↔
        Function.Bijective fun φ : N ⟶ Q.obj c => R.map (φ ×ₘ 𝟙 A) ≫ ε := by
    refine Iff.trans (iff_of_eq (congrArg Function.Bijective (funext fun φ => ?_)))
      (Function.Bijective.of_comp_iff' (Functor.FullyFaithful.ofFullyFaithful G).homEquiv.bijective
        _)
    exact (G.map_comp _ _).symm
  constructor
  · rintro ⟨c, ε, e, hε, he⟩
    obtain ⟨ε, rfl⟩ := G.map_surjective ε
    exact ⟨c, ε, e, fun N => (key ε N).1 (hε N), fun h =>
      G.map_injective ((G.map_comp _ _).trans (he h))⟩
  · rintro ⟨c, ε, e, hε, he⟩
    exact ⟨c, G.map ε, e, fun N => (key ε N).2 (hε N), fun h =>
      (G.map_comp _ _).symm.trans (congrArg G.map (he h))⟩

/-- The modules may be moved by a fully faithful functor. -/
theorem hasConstants_prod_comp_iff (K : C' ⥤ C) [K.Full] [K.Faithful] {A y : C'} :
    HasConstants Q ((𝟭 T).prod K ⋙ R) A S y ↔ HasConstants Q R (K.obj A) S (K.obj y) := by
  have key {c : V} (ε : R.obj (Q.obj c, K.obj A) ⟶ R.obj (Q.obj S, K.obj y)) (N : T) :
      (fun φ : N ⟶ Q.obj c => ((𝟭 T).prod K ⋙ R).map (φ ×ₘ 𝟙 A) ≫ ε) =
        fun φ => R.map (φ ×ₘ 𝟙 (K.obj A)) ≫ ε :=
    funext fun φ => congrArg (fun f => R.map (φ ×ₘ f) ≫ ε) (K.map_id A)
  let f := (Functor.FullyFaithful.ofFullyFaithful K).homEquiv (X := A) (Y := y)
  constructor
  · rintro ⟨c, ε, e, hε, he⟩
    refine ⟨c, ε, f.symm.trans e, fun N => key ε N ▸ hε N, fun h => ?_⟩
    obtain ⟨h, rfl⟩ := f.surjective h
    rw [Equiv.trans_apply, Equiv.symm_apply_apply]
    exact (congrFun (key ε _) (Q.map (e h))).symm.trans (he h)
  · rintro ⟨c, ε, e, hε, he⟩
    exact ⟨c, ε, f.trans e, fun N => (key ε N).symm ▸ hε N, fun h =>
      (congrFun (key ε _) _).trans (he (f h))⟩

end Comparison

section Couniversal

variable (R : T × C ⥤ D) (A : C)

/-- Values of composites of maps of sheaves. -/
theorem map_comp_mkHom {N N' N'' : T} (φ : N ⟶ N') (ψ : N' ⟶ N'') :
    R.map (φ ×ₘ 𝟙 A) ≫ R.map (ψ ×ₘ 𝟙 A) = R.map ((φ ≫ ψ) ×ₘ 𝟙 A) := by
  rw [← R.map_comp]
  exact congrArg R.map (Prod.ext rfl (Category.comp_id _))

variable {R A} {F F' : D} {c c' : T} {ε : R.obj (c, A) ⟶ F} {ε' : R.obj (c', A) ⟶ F'}

/-- Couniversal arrows to isomorphic objects have isomorphic sources. -/
theorem exists_iso_of_couniversal
    (h : ∀ N, Function.Bijective fun φ : N ⟶ c => R.map (φ ×ₘ 𝟙 A) ≫ ε)
    (h' : ∀ N, Function.Bijective fun φ : N ⟶ c' => R.map (φ ×ₘ 𝟙 A) ≫ ε') (j : F ≅ F') :
    ∃ m : c ≅ c', R.map (m.hom ×ₘ 𝟙 A) ≫ ε' = ε ≫ j.hom := by
  have id (N : T) : R.map (𝟙 N ×ₘ 𝟙 A) = 𝟙 _ := R.map_id _
  obtain ⟨f, hf⟩ := (h' c).2 (ε ≫ j.hom)
  obtain ⟨g, hg⟩ := (h c').2 (ε' ≫ j.inv)
  dsimp only at hf hg
  refine ⟨⟨f, g, (h c).1 ?_, (h' c').1 ?_⟩, hf⟩ <;> dsimp only
  · rw [← map_comp_mkHom, Category.assoc, hg, reassoc_of% hf, j.hom_inv_id, Category.comp_id, id,
      Category.id_comp]
  · rw [← map_comp_mkHom, Category.assoc, hf, reassoc_of% hg, j.inv_hom_id, Category.comp_id, id,
      Category.id_comp]

end Couniversal

variable {Q : V ⥤ T} {R : T × C ⥤ D} {R' : T × B ⥤ E} {Φ : C ⥤ B} {Φ' : D ⥤ E}
  (l : R ⋙ Φ' ≅ (𝟭 T).prod Φ ⋙ R') {A : C} {O : B} {u : O ⟶ Φ.obj A}

/-- **The values of a corepresenting arrow corepresent**, if arrows of values at enough constant
sheaves are given by arrows of modules. -/
theorem bijective_of_hasConstants (hu : ∀ y, Function.Bijective fun h : A ⟶ y => u ≫ Φ.map h)
    {ι : Type*} [Nonempty ι] {S : ι → V} {F : D}
    (hR : ∀ i, ∃ y, Nonempty (R.obj (Q.obj (S i), y) ≅ F) ∧ HasConstants Q R A (S i) y)
    (hR' : ∀ i y, HasConstants Q R' O (S i) (Φ.obj y))
    (heart : ∀ {c c'} (τ : Q.obj c ⟶ Q.obj c'), (∀ i, ∃ (d d' : V) (m : Q.obj d ≅ Q.obj c)
      (m' : Q.obj d' ≅ Q.obj c') (e : (S i ⟶ d) ≃ (S i ⟶ d')), ∀ s,
        Q.map s ≫ m.hom ≫ τ = Q.map (e s) ≫ m'.hom) → IsIso τ) (N : T) :
    Function.Bijective fun g : R.obj (N, A) ⟶ F =>
      R'.map (𝟙 N ×ₘ u) ≫ l.inv.app (N, A) ≫ Φ'.map g := by
  choose y j c ε e hε he using hR
  choose c' ε' e' hε' he' using hR'
  -- the values of `u` are natural
  have nat {N N' : T} (φ : N ⟶ N') {z : C} (h : A ⟶ z) {G : D} (g : R.obj (N', z) ⟶ G) :
      R'.map (𝟙 N ×ₘ u) ≫ l.inv.app (N, A) ≫ Φ'.map (R.map (φ ×ₘ h) ≫ g) =
        R'.map (φ ×ₘ (u ≫ Φ.map h)) ≫ l.inv.app (N', z) ≫ Φ'.map g := by
    have h₁ : l.inv.app (N, A) ≫ Φ'.map (R.map (φ ×ₘ h)) =
      R'.map (φ ×ₘ Φ.map h) ≫ l.inv.app (N', z) := (l.inv.naturality (φ ×ₘ h)).symm
    have h₂ : R'.map (𝟙 N ×ₘ u) ≫ R'.map (φ ×ₘ Φ.map h) = R'.map (φ ×ₘ (u ≫ Φ.map h)) := by
      rw [← R'.map_comp]
      exact congrArg R'.map (Prod.ext (Category.id_comp _) rfl)
    rw [Φ'.map_comp, reassoc_of% h₁, reassoc_of% h₂]
  have split {N N' : T} (φ : N ⟶ N') : R'.map (φ ×ₘ 𝟙 O) ≫ R'.map (𝟙 N' ×ₘ u) =
      R'.map (φ ×ₘ (u ≫ Φ.map (𝟙 A))) := by
    rw [← R'.map_comp]
    exact congrArg R'.map (Prod.ext (Category.comp_id _) (by simp))
  -- couniversal arrows to `F` and its image
  let δ i : R.obj (Q.obj (c i), A) ⟶ F := ε i ≫ (j i).some.hom
  let δ' i : R'.obj (Q.obj (c' i (y i)), O) ⟶ Φ'.obj F :=
    ε' i (y i) ≫ l.inv.app (Q.obj (S i), y i) ≫ Φ'.map (j i).some.hom
  have hδ i N : Function.Bijective fun φ : N ⟶ Q.obj (c i) => R.map (φ ×ₘ 𝟙 A) ≫ δ i := by
    convert ((j i).some.homToEquiv).bijective.comp (hε i N) using 2 with φ
    exact (Category.assoc _ _ _).symm
  have hδ' i N : Function.Bijective fun φ : N ⟶ Q.obj (c' i (y i)) =>
      R'.map (φ ×ₘ 𝟙 O) ≫ δ' i := by
    convert ((l.symm.app (Q.obj (S i), y i) ≪≫ Φ'.mapIso (j i).some).homToEquiv).bijective.comp
      (hε' i (y i) N) using 2 with φ
    exact (Category.assoc _ _ _).symm
  let i₀ := Classical.arbitrary ι
  obtain ⟨τ, hτ⟩ := (hδ' i₀ _).2 (R'.map (𝟙 _ ×ₘ u) ≫ l.inv.app (Q.obj (c i₀), A) ≫ Φ'.map (δ i₀))
  dsimp only at hτ
  have hφ {N} (φ : N ⟶ Q.obj (c i₀)) : R'.map ((φ ≫ τ) ×ₘ 𝟙 O) ≫ δ' i₀ =
      R'.map (𝟙 N ×ₘ u) ≫ l.inv.app (N, A) ≫ Φ'.map (R.map (φ ×ₘ 𝟙 A) ≫ δ i₀) := by
    rw [nat, ← map_comp_mkHom, Category.assoc, hτ, ← split, Category.assoc]
    rfl
  have key : IsIso τ := heart τ fun i => by
    obtain ⟨m, hm⟩ := exists_iso_of_couniversal (hδ i) (hδ i₀) (Iso.refl F)
    obtain ⟨m', hm'⟩ := exists_iso_of_couniversal (hδ' i) (hδ' i₀) (Iso.refl (Φ'.obj F))
    refine ⟨c i, c' i (y i), m, m', (e i).symm.trans ((Equiv.ofBijective _ (hu (y i))).trans
      (e' i (y i))), fun s => ?_⟩
    obtain ⟨h, rfl⟩ := (e i).surjective s
    have h₁ : R.map ((Q.map (e i h) ≫ m.hom) ×ₘ 𝟙 A) ≫ δ i₀ =
        R.map (𝟙 (Q.obj (S i)) ×ₘ h) ≫ (j i).some.hom := by
      rw [← map_comp_mkHom, Category.assoc, hm, ← he]
      simp [δ]
    have h₂ : R'.map ((Q.map (e' i (y i) (u ≫ Φ.map h)) ≫ m'.hom) ×ₘ 𝟙 O) ≫ δ' i₀ =
        R'.map (𝟙 (Q.obj (S i)) ×ₘ (u ≫ Φ.map h)) ≫ l.inv.app (Q.obj (S i), y i) ≫
          Φ'.map (j i).some.hom := by
      rw [← map_comp_mkHom, Category.assoc, hm', ← he']
      simp [δ']
    rw [← Category.assoc]
    refine (hδ' i₀ _).1 ((hφ _).trans ?_)
    rw [h₁, nat, ← h₂]
    simp
  have h₁ : Function.Bijective fun φ : N ⟶ Q.obj (c i₀) => φ ≫ τ :=
    (asIso τ).homToEquiv.bijective
  refine ((hδ i₀ N).of_comp_iff _).1 ?_
  convert (hδ' i₀ N).comp h₁ using 1
  exact funext fun φ => (hφ φ).symm

end SatakeTheory.CoarseFunctor
