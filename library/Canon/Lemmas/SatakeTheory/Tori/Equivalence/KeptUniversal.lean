import Canon.Lemmas.CategoryTheory.UniversalArrowSquare

/-!
# Universal arrows that left adjoints keep

In a square of functors with two left adjoints `Φ` and `F` all universal arrows are pushed to
universal ones as soon as this holds for arrows out of objects that detect isomorphisms.  It holds
for an arrow out of a value of a functor `E` which `Φ` keeps, if its target is a coproduct of
objects whose isomorphisms in the square come from the base.

## Main results

* `CategoryTheory.Functor.IsUniversalArrowTo.map_of_detecting`: arrows out of objects that detect
  isomorphisms suffice.
* `CategoryTheory.Functor.IsUniversalArrowTo.map_of_isColimit`: arrows out of values of a functor
  that is kept.
-/

namespace CategoryTheory.Functor

open Category Limits

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  {e : C ⥤ A} {e' : D ⥤ B} {Φ : A ⥤ B} {F : C ⥤ D} (α : e ⋙ Φ ≅ F ⋙ e')

/-- If all endomorphisms of `e y` come from `y`, isomorphisms of images of objects isomorphic to `y`
come from isomorphisms. -/
theorem exists_iso_of_endomorphisms [e.Faithful] {x y z : C}
    (hy : ∀ g : e.obj y ⟶ e.obj y, ∃ h, e.map h = g) (i : x ≅ y) (j : z ≅ y)
    (f : e.obj x ≅ e.obj z) : ∃ g : x ≅ z, e.map g.hom = f.hom := by
  obtain ⟨h, hh⟩ := hy (e.map i.inv ≫ f.hom ≫ e.map j.hom)
  obtain ⟨h', hh'⟩ := hy (e.map j.inv ≫ f.inv ≫ e.map i.hom)
  refine ⟨⟨i.hom ≫ h ≫ j.inv, j.hom ≫ h' ≫ i.inv, e.map_injective ?_, e.map_injective ?_⟩, ?_⟩ <;>
    simp [hh, hh', ← Functor.map_comp_assoc]

namespace IsUniversalArrowTo

section Detecting

variable {G : D ⥤ C} (adj : F ⊣ G) {Ψ : B ⥤ A} (adj' : Φ ⊣ Ψ)

/-- A universal arrow is pushed to one that is universal at `W` when arrows out of its source see
the mate at `W` as an isomorphism. -/
theorem bijective_map_iff {x : A} {n : C} {u : x ⟶ e.obj n} (hu : e.IsUniversalArrowTo u) (W : D) :
    (Function.Bijective fun ψ : F.obj n ⟶ W => (Φ.map u ≫ α.hom.app n) ≫ e'.map ψ) ↔
      Function.Bijective fun g : x ⟶ e.obj (G.obj W) =>
        g ≫ adj'.homEquiv _ _ (α.hom.app (G.obj W) ≫ e'.map (adj.counit.app W)) := by
  have h : (fun ψ : F.obj n ⟶ W => (Φ.map u ≫ α.hom.app n) ≫ e'.map ψ) =
      (adj'.homEquiv _ _).symm ∘ (fun g : x ⟶ e.obj (G.obj W) =>
        g ≫ adj'.homEquiv _ _ (α.hom.app (G.obj W) ≫ e'.map (adj.counit.app W))) ∘
          (fun g => u ≫ e.map g) ∘ adj.homEquiv n W := by
    funext ψ
    have h₁ := α.hom.naturality (adj.homEquiv n W ψ)
    have h₂ : F.map (adj.homEquiv n W ψ) ≫ adj.counit.app W = ψ :=
      (adj.homEquiv_counit _ _ _).symm.trans (Equiv.symm_apply_apply _ _)
    dsimp at h₁ ⊢
    rw [adj'.homEquiv_naturality_left_symm, Equiv.symm_apply_apply, Functor.map_comp]
    simp only [assoc]
    rw [reassoc_of% h₁, ← e'.map_comp, h₂]
  rw [h, Function.Bijective.of_comp_iff' (Equiv.bijective _), ← Function.comp_assoc,
    Function.Bijective.of_comp_iff _ (Equiv.bijective _), Function.Bijective.of_comp_iff _ (hu _)]

include adj adj' in
/-- **Universal arrows are pushed to universal ones** in a square with two left adjoints, if this
holds for arrows out of objects that detect isomorphisms. -/
theorem map_of_detecting {ι : Sort*} {z : ι → A}
    (hz : ∀ {x y : A} (f : x ⟶ y), (∀ i, Function.Bijective fun g : z i ⟶ x => g ≫ f) → IsIso f)
    (h : ∀ i, ∃ (x : A) (_ : z i ≅ x) (n : C) (u : x ⟶ e.obj n), e.IsUniversalArrowTo u ∧
      e'.IsUniversalArrowTo (Φ.map u ≫ α.hom.app n)) {x : A} {n : C} {u : x ⟶ e.obj n}
    (hu : e.IsUniversalArrowTo u) : e'.IsUniversalArrowTo (Φ.map u ≫ α.hom.app n) := by
  refine fun W => (bijective_map_iff α adj adj' hu W).2 ?_
  have := hz (adj'.homEquiv _ _ (α.hom.app (G.obj W) ≫ e'.map (adj.counit.app W))) fun i => by
    obtain ⟨_, j, n, v, hv, hv'⟩ := h i
    refine (bijective_map_iff α adj adj' ((precomp_iff j.hom v).2 hv) W).1 ?_
    rw [Functor.map_comp, assoc]
    exact (precomp_iff _ _).2 hv' W
  exact (asIso (adj'.homEquiv _ _ _)).homToEquiv.bijective

end Detecting

section Values

variable {V Z : Type*} [Category* V] [Category* Z] {e : C ⥤ A} {Φ : A ⥤ A} {F : C ⥤ C}
  (α : e ⋙ Φ ≅ F ⋙ e) {P : V ⥤ Z} {E : Z ⥤ A} {R : V ⥤ C} (i : P ⋙ E ≅ R ⋙ e) (t : E ⋙ Φ ≅ E)

include t in
/-- **Universal arrows out of values of a functor** that is kept: if the target comes from a
coproduct and the isomorphisms between the terms come from the base, they are pushed to universal
arrows. -/
theorem map_of_isColimit {J : Type*} [PreservesColimitsOfShape (Discrete J) e]
    [PreservesColimitsOfShape (Discrete J) F] [PreservesColimitsOfShape (Discrete J) R] {v : V}
    {w : J → V} {c : ∀ j, w j ⟶ v} (hc : IsColimit (Cofan.mk v c))
    (hr : ∀ (j) (f : e.obj (R.obj (w j)) ≅ e.obj (F.obj (R.obj (w j)))),
      ∃ g : R.obj (w j) ≅ F.obj (R.obj (w j)), e.map g.hom = f.hom)
    {x : Z} {u : x ⟶ P.obj v} (hu : e.IsUniversalArrowTo (E.map u ≫ i.hom.app v)) :
    e.IsUniversalArrowTo (Φ.map (E.map u ≫ i.hom.app v) ≫ α.hom.app (R.obj v)) := by
  have hR := isColimitCofanMkObjOfIsColimit R _ _ hc
  have hF := isColimitCofanMkObjOfIsColimit F _ _ hR
  have he := isColimitCofanMkObjOfIsColimit e _ _ hR
  choose g hg using fun j => hr j ((i.app (w j)).symm ≪≫ (t.app (P.obj (w j))).symm ≪≫
    Φ.mapIso (i.app (w j)) ≪≫ α.app (R.obj (w j)))
  let ψ : R.obj v ≅ F.obj (R.obj v) := hR.coconePointsIsoOfNatIso hF
    (Discrete.natIso fun j => g j.as)
  have hψ (j) : R.map (c j) ≫ ψ.hom = (g j).hom ≫ F.map (R.map (c j)) :=
    hR.comp_coconePointsIsoOfNatIso_hom hF _ ⟨j⟩
  have key : i.inv.app v ≫ t.inv.app (P.obj v) ≫ Φ.map (i.hom.app v) ≫ α.hom.app (R.obj v) =
      e.map ψ.hom := Cofan.IsColimit.hom_ext he _ _ fun j => by
    have h₀ := i.inv.naturality (c j)
    have h₁ := t.inv.naturality (P.map (c j))
    have h₂ := i.hom.naturality (c j)
    have h₃ := α.hom.naturality (R.map (c j))
    have h₄ := hg j
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Functor.mapIso_hom, Iso.app_hom] at h₄
    dsimp at h₀ h₁ h₂ h₃
    dsimp
    rw [reassoc_of% h₀, reassoc_of% h₁, ← Functor.map_comp_assoc, h₂, Functor.map_comp_assoc, h₃,
      ← e.map_comp, hψ, e.map_comp, h₄]
    simp
  have h : Φ.map (E.map u ≫ i.hom.app v) ≫ α.hom.app (R.obj v) =
      t.hom.app x ≫ (E.map u ≫ i.hom.app v) ≫ e.map ψ.hom := by
    have h₁ := t.hom.naturality u
    dsimp at h₁
    rw [assoc, ← key, ← reassoc_of% h₁]
    simp
  rw [h]
  exact (precomp_iff _ _).2 ((postcomp_iff _ _).2 hu)

end Values

section Equivalences

variable {A C Z V A' C' Z' : Type*} [Category* A] [Category* C] [Category* Z] [Category* V]
  [Category* A'] [Category* C'] [Category* Z'] {e : C ⥤ A} {e' : C' ⥤ A'} {E : Z ⥤ A} {E' : Z' ⥤ A'}
  {P : V ⥤ Z'} {R : V ⥤ C'} (UA : A ⥤ A') [UA.IsEquivalence] (UC : C ⥤ C') [UC.IsEquivalence]
  (UZ : Z ⥤ Z') [UZ.IsEquivalence]

/-- Values of functors that are universal after equivalences are universal. -/
theorem exists_iso_of_equivalences (ν : e ⋙ UA ≅ UC ⋙ e') (a : E ⋙ UA ≅ UZ ⋙ E')
    (s : P ⋙ E' ≅ R ⋙ e') :
    ∃ i : P ⋙ UZ.inv ⋙ E ≅ (R ⋙ UC.inv) ⋙ e, ∀ {v : V} {x : Z'} {u : x ⟶ P.obj v},
      e'.IsUniversalArrowTo (E'.map u ≫ s.hom.app v) →
        e.IsUniversalArrowTo ((UZ.inv ⋙ E).map u ≫ i.hom.app v) := by
  let ν' : e' ⋙ UA.inv ≅ UC.inv ⋙ e :=
    (Iso.inverseCompIso (G := UC.asEquivalence) (Iso.isoCompInverse (H := UA.asEquivalence) ν)).symm
  let a' : UZ.inv ⋙ E ≅ E' ⋙ UA.inv :=
    Iso.inverseCompIso (G := UZ.asEquivalence) (Iso.isoCompInverse (H := UA.asEquivalence) a)
  refine ⟨isoWhiskerLeft P a' ≪≫ (associator _ _ _).symm ≪≫ isoWhiskerRight s UA.inv ≪≫
    associator _ _ _ ≪≫ isoWhiskerLeft R ν' ≪≫ (associator _ _ _).symm, fun {v x u} hu => ?_⟩
  have h := (precomp_iff (a'.hom.app x) _).2 ((map_equivalence_iff ν' _).2 hu)
  have h' := a'.hom.naturality u
  dsimp at h h' ⊢
  simp only [Functor.map_comp, assoc] at h
  simpa only [id_comp, comp_id, reassoc_of% h'] using h

end Equivalences

end IsUniversalArrowTo

end CategoryTheory.Functor
