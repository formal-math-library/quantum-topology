import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.TelescopeHomology

/-!
# Comparison of two functors at coproducts and telescopes

Let `F` and `G` be homological functors that keep coproducts.  Isomorphisms of their values at the
terms of a sequence that respect the steps give one of their values at the telescope.  The same is
true for coproducts.

## Main results

* `SatakeTheory.MainEquivalence.exists_sigma_iso`: coproducts.
* `SatakeTheory.MainEquivalence.exists_telescope_iso`: telescopes.
* `SatakeTheory.MainEquivalence.exists_telescope_natIso`: functorial telescopes.
-/

universe w t v u

open CategoryTheory Limits Pretriangulated Triangulated.CompactThick SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

/-- **Isomorphisms of values at a coproduct**, from those at the summands. -/
theorem exists_sigma_iso {C D : Type*} [Category* C] [Category* D] {J : Type*} {Y : J → C}
    [HasCoproduct Y] [HasCoproductsOfShape J D] (F G : C ⥤ D)
    [PreservesColimit (Discrete.functor Y) F] [PreservesColimit (Discrete.functor Y) G]
    (Φ : ∀ j, F.obj (Y j) ≅ G.obj (Y j)) :
    ∃ Ψ : F.obj (∐ Y) ≅ G.obj (∐ Y), ∀ j,
      F.map (Sigma.ι Y j) ≫ Ψ.hom = (Φ j).hom ≫ G.map (Sigma.ι Y j) := by
  refine ⟨PreservesCoproduct.iso F Y ≪≫ Limits.Sigma.mapIso Φ ≪≫ (PreservesCoproduct.iso G Y).symm,
    fun j => ?_⟩
  have h (F : C ⥤ D) [PreservesColimit (Discrete.functor Y) F] :
      Sigma.ι _ j ≫ (PreservesCoproduct.iso F Y).inv = F.map (Sigma.ι Y j) := by
    rw [PreservesCoproduct.inv_hom, ι_comp_sigmaComparison]
  rw [← h F, ← h G, Iso.trans_hom, Iso.trans_hom, Category.assoc, Iso.inv_hom_id_assoc]
  exact ι_colimMap_assoc _ _ _

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [HasCoproducts.{w} C]
  (F G : C ⥤ AddCommGrpCat.{t}) [F.IsHomological] [G.IsHomological]
  [PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) F]
  [PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) G] {W : ℕ → C} {s : ∀ n, W n ⟶ W (n + 1)}
  {Z : C} {a : (∐ fun n : ULift.{w} ℕ => W n.down) ⟶ Z}
  {b : Z ⟶ (∐ fun n : ULift.{w} ℕ => W n.down)⟦(1 : ℤ)⟧}

/-- **Isomorphisms of values at a telescope**, from those at its terms. -/
theorem exists_telescope_iso (hT : Triangle.mk (telescopeMap W s) a b ∈ distTriang C)
    (Φ : ∀ n, F.obj (W n) ≅ G.obj (W n))
    (hΦ : ∀ n, F.map (s n) ≫ (Φ (n + 1)).hom = (Φ n).hom ≫ G.map (s n)) :
    ∃ Ψ : F.obj Z ≅ G.obj Z, ∀ n,
      F.map (Sigma.ι (fun n : ULift.{w} ℕ => W n.down) ⟨n⟩ ≫ a) ≫ Ψ.hom =
        (Φ n).hom ≫ G.map (Sigma.ι (fun n : ULift.{w} ℕ => W n.down) ⟨n⟩ ≫ a) := by
  let c (n : ℕ) : W n ⟶ Z := Sigma.ι (fun n : ULift.{w} ℕ => W n.down) ⟨n⟩ ≫ a
  have hc {n m : ℕ} (h : n ≤ m) : stepTo W s n m ≫ c m = c n :=
    stepTo_ι_comp (comp_distTriang_mor_zero₁₂ _ hT) h
  have hcF {n m : ℕ} (h : n ≤ m) (y) : F.map (c m) (F.map (stepTo W s n m) y) = F.map (c n) y := by
    rw [← ConcreteCategory.comp_apply, ← F.map_comp, hc h]
  have hcG {n m : ℕ} (h : n ≤ m) (y) : G.map (c m) (G.map (stepTo W s n m) y) = G.map (c n) y := by
    rw [← ConcreteCategory.comp_apply, ← G.map_comp, hc h]
  have hs {n m : ℕ} (h : n ≤ m) (y) :
      (Φ m).hom (F.map (stepTo W s n m) y) = G.map (stepTo W s n m) ((Φ n).hom y) := by
    have h' : F.map (stepTo W s n m) ≫ (Φ m).hom = (Φ n).hom ≫ G.map (stepTo W s n m) := by
      induction h with
      | refl => simp [stepTo_self]
      | step h ih => rw [← stepTo_comp W s h, F.map_comp, G.map_comp, Category.assoc, hΦ,
          reassoc_of% ih]
    exact ConcreteCategory.congr_hom h' y
  have h₀ (n y) : F.map (c n) y = 0 ↔ G.map (c n) ((Φ n).hom y) = 0 := by
    constructor <;> intro h
    · obtain ⟨m, hm, h⟩ := exists_map_step_eq_zero hT F h
      rw [← hcG hm, ← hs hm, h, map_zero, map_zero]
    · obtain ⟨m, hm, h⟩ := exists_map_step_eq_zero hT G h
      rw [← hs hm, map_eq_zero_iff _ (ConcreteCategory.injective_of_mono_of_preservesPullback
        (Φ m).hom)] at h
      rw [← hcF hm, h, map_zero]
  have key (n m y z) (h : F.map (c n) y = F.map (c m) z) :
      G.map (c n) ((Φ n).hom y) = G.map (c m) ((Φ m).hom z) := by
    have h₁ := le_max_left n m
    have h₂ := le_max_right n m
    have h' := (h₀ _ (F.map (stepTo W s n (max n m)) y - F.map (stepTo W s m (max n m)) z)).1 (by
      rw [map_sub, hcF h₁, hcF h₂, h, sub_self])
    rw [map_sub, map_sub, hs h₁, hs h₂, hcG h₁, hcG h₂] at h'
    exact sub_eq_zero.1 h'
  choose i x hx using exists_map_telescope_eq hT F
  have hΨ (n y) : G.map (c _) ((Φ _).hom (x (F.map (c n) y))) = G.map (c n) ((Φ n).hom y) :=
    key _ _ _ _ (hx _)
  let Ψ : F.obj Z →+ G.obj Z := AddMonoidHom.mk' (fun z => G.map (c (i z)) ((Φ _).hom (x z)))
    fun z z' => by
      have h₁ := le_max_left (i z) (i z')
      have h₂ := le_max_right (i z) (i z')
      have h : F.map (c _) (F.map (stepTo W s _ (max (i z) (i z'))) (x z) +
          F.map (stepTo W s _ (max (i z) (i z'))) (x z')) = z + z' := by
        rw [map_add, hcF h₁, hcF h₂]
        exact congrArg₂ _ (hx z) (hx z')
      rw [← h, hΨ, map_add, map_add, hs h₁, hs h₂, hcG h₁, hcG h₂]
  have hb : Function.Bijective Ψ := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun z hz => (hx z).symm.trans ((h₀ _ _).2 hz),
      fun z => ?_⟩
    obtain ⟨n, y, rfl⟩ := exists_map_telescope_eq hT G z
    exact ⟨F.map (c n) ((Φ n).inv y),
      (hΨ _ _).trans (congrArg _ (ConcreteCategory.congr_hom (Φ n).inv_hom_id y))⟩
  exact ⟨(AddEquiv.ofBijective Ψ hb).toAddCommGrpIso, fun n => ConcreteCategory.hom_ext _ _ (hΨ n)⟩

/-- **Comparison at functorial telescopes.** -/
theorem exists_telescope_natIso {B : Type*} [Category* B] {U : B ⥤ C} {T : ℕ → B ⥤ C}
    {s : ∀ n, T n ⟶ T (n + 1)} {c : ∀ n, T n ⟶ U}
    (hT : ∀ X, ∃ a b, Triangle.mk (telescopeMap (fun n => (T n).obj X) fun n => (s n).app X) a b ∈
      distTriang C ∧ ∀ n, Sigma.ι (fun n : ULift.{w} ℕ => (T n.down).obj X) ⟨n⟩ ≫ a = (c n).app X)
    (Φ : ∀ n, T n ⋙ F ≅ T n ⋙ G) (hΦ : ∀ n X, F.map ((s n).app X) ≫ (Φ (n + 1)).hom.app X =
      (Φ n).hom.app X ≫ G.map ((s n).app X)) :
    ∃ Ψ : U ⋙ F ≅ U ⋙ G, ∀ n X,
      F.map ((c n).app X) ≫ Ψ.hom.app X = (Φ n).hom.app X ≫ G.map ((c n).app X) := by
  choose a b h hc using hT
  choose Ψ hΨ using fun X => exists_telescope_iso F G (h X) (fun n => (Φ n).app X) (hΦ · X)
  simp only [hc, Iso.app_hom] at hΨ
  refine ⟨NatIso.ofComponents Ψ fun {X Y} f => ConcreteCategory.hom_ext _ _ fun z => ?_,
    fun n X => hΨ X n⟩
  obtain ⟨n, y, rfl⟩ := exists_map_telescope_eq (h X) F z
  rw [hc]
  refine ConcreteCategory.congr_hom (?_ : F.map ((c n).app X) ≫ F.map (U.map f) ≫ (Ψ Y).hom =
    F.map ((c n).app X) ≫ (Ψ X).hom ≫ G.map (U.map f)) y
  rw [← F.map_comp_assoc, ← (c n).naturality, F.map_comp_assoc, hΨ, reassoc_of% hΨ X n,
    ← G.map_comp, ← (c n).naturality, G.map_comp]
  exact (Φ n).hom.naturality_assoc f _

end SatakeTheory.MainEquivalence
