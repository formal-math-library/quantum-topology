import Canon.Lemmas.CategoryTheory.Monoidal.ProjectionFormula
import Canon.Lemmas.MainEquivalence.CompactValues.ReachedObjects
import Canon.Lemmas.MainEquivalence.Deformations.ContinuedOperators

/-!
# Vectors from tensor products, by the projection formula

Let a monoidal functor `W` have a right adjoint `Γ` with `Γ 𝟙 ⊗ M = Γ W M`.  A map from `U` to
`Γ W M` comes then from a map `U ⟶ N ⊗ M` and a map `N ⟶ Γ 𝟙`, which is a map from `W N` to the
unit, as soon as `Γ 𝟙` is reached from the objects `N`.  If maps from `W M` are seen on the objects
`U`, they are seen on these vectors.

## Main results

* `SatakeTheory.MainEquivalence.mem_closure_of_reachedObjects`
* `SatakeTheory.MainEquivalence.hasVectorsFrom_of_adjunction`
* `SatakeTheory.MainEquivalence.HasVectorsFrom.of_iso`: the vectors are kept by an equivalence.
-/

noncomputable section

open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace SatakeTheory.MainEquivalence

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  {T M : C} {𝒰 : Set C} {𝒩 : ∀ N : C, (N ⟶ N ⊗ T) → Prop} {W : C ⥤ D} [W.Monoidal]

section Adjunction

variable [Preadditive C]

/-- Maps to the tensor product with a reached object. -/
theorem mem_closure_of_reachedObjects {B : Type*} [Category* B] [Preadditive B] {E : B ⥤ C}
    [E.Full] [E.Additive] {F : B ⥤ B} (t : E ⋙ tensorRight M ≅ F ⋙ E)
    {S : ObjectProperty B} {P Y : B} (h : reachedObjects S F P Y) {R : C} (q : E.obj Y ≅ R)
    (hS : ∀ N, S N → ∃ g, 𝒩 (E.obj N) g) (a : E.obj P ⟶ R ⊗ M) :
    a ∈ AddSubgroup.closure {b | ∃ (N : C) (g : N ⟶ N ⊗ T) (_ : 𝒩 N g) (x : E.obj P ⟶ N ⊗ M)
      (n : N ⟶ R), b = x ≫ n ▷ M} := by
  obtain ⟨a', ha'⟩ := E.map_surjective (a ≫ q.inv ▷ M ≫ t.hom.app Y)
  have ha : a = E.map a' ≫ t.inv.app Y ≫ q.hom ▷ M := by
    rw [ha']
    have := t.hom_inv_id_app_assoc Y (q.hom ▷ M)
    simp only [assoc] at this ⊢
    rw [this]
    simp [← comp_whiskerRight]
  rw [ha]
  clear ha ha' a
  induction h a' using AddSubgroup.closure_induction with
  | mem b hb =>
    obtain ⟨N, hN, a'', g, rfl⟩ := hb
    obtain ⟨g', hg'⟩ := hS N hN
    refine AddSubgroup.subset_closure ⟨_, g', hg', E.map a'' ≫ t.inv.app N, E.map g ≫ q.hom, ?_⟩
    have := t.inv.naturality_assoc g (q.hom ▷ M)
    dsimp at this
    rw [E.map_comp, assoc, this, comp_whiskerRight, assoc]
  | zero => simp
  | add b c _ _ hb hc =>
    rw [E.map_add, Preadditive.add_comp]
    exact add_mem hb hc
  | neg b _ hb =>
    rw [E.map_neg, Preadditive.neg_comp]
    exact neg_mem hb

variable [Preadditive D] [W.Additive] {Γ : D ⥤ C}

/-- **Vectors from products, by the projection formula.**  Let `W` have a right adjoint `Γ` with
`Γ 𝟙 ⊗ M = Γ W M`.  If maps from `W M` are seen on `𝒰`, and the maps from `𝒰` to `Γ 𝟙 ⊗ M` come from
objects with operators, then maps from `W M` are seen on the vectors of these. -/
theorem hasVectorsFrom_of_adjunction (adj : W ⊣ Γ)
    [IsIso (adj.projectionMapRight (𝟙_ D) M)]
    (h₁ : ∀ {Z : D} (f : W.obj M ⟶ Z),
      (∀ U ∈ 𝒰, ∀ y : W.obj U ⟶ W.obj M, y ≫ f = 0) → f = 0)
    (h₂ : ∀ U ∈ 𝒰, ∀ a : U ⟶ Γ.obj (𝟙_ D) ⊗ M, a ∈ AddSubgroup.closure
      {b | ∃ (N : C) (g : N ⟶ N ⊗ T) (_ : 𝒩 N g) (x : U ⟶ N ⊗ M) (n : N ⟶ Γ.obj (𝟙_ D)),
        b = x ≫ n ▷ M}) : HasVectorsFrom 𝒰 𝒩 W M := fun {Z} f hf => h₁ f fun U hU y => by
  let v (a : U ⟶ Γ.obj (𝟙_ D) ⊗ M) : W.obj U ⟶ W.obj M :=
    W.map a ≫ δ W _ M ≫ adj.counit.app _ ▷ W.obj M ≫ (λ_ _).hom
  have hv (a : U ⟶ Γ.obj (𝟙_ D) ⊗ M) : v a ≫ f = 0 := by
    induction h₂ U hU a using AddSubgroup.closure_induction with
    | mem a ha =>
      obtain ⟨N, g, hg, x, n, rfl⟩ := ha
      refine Eq.trans ?_ (hf hg hU x (W.map n ≫ adj.counit.app _))
      simp only [v, W.map_comp, assoc, comp_whiskerRight, δ_natural_left_assoc]
    | zero => simp [v]
    | add a b _ _ ha hb => simpa [v, Preadditive.add_comp] using congrArg₂ (· + ·) ha hb
    | neg a _ ha => simpa [v, Preadditive.neg_comp] using ha
  refine Eq.trans (congrArg (· ≫ f) ?_)
    (hv (adj.homEquiv _ _ (y ≫ (λ_ _).inv) ≫ inv (adj.projectionMapRight (𝟙_ D) M)))
  have h (a : U ⟶ Γ.obj (𝟙_ D) ⊗ M) :
      (adj.homEquiv _ _).symm (a ≫ adj.projectionMapRight (𝟙_ D) M) ≫ (λ_ _).hom = v a := by
    rw [adj.homEquiv_naturality_left_symm, Adjunction.projectionMapRight, Equiv.symm_apply_apply]
    simp [v]
  rw [← h, assoc, IsIso.inv_hom_id, comp_id, Equiv.symm_apply_apply, assoc, Iso.inv_hom_id, comp_id]

end Adjunction

variable {D' : Type*} [Category* D'] [MonoidalCategory D'] [Preadditive D] [Preadditive D']

/-- Vectors are kept by an equivalence. -/
theorem HasVectorsFrom.of_iso (h : HasVectorsFrom 𝒰 𝒩 W M) {E : D ⥤ D'} [E.Monoidal]
    [E.IsEquivalence] {W' : C ⥤ D'} [W'.Monoidal] (i : W ⋙ E ≅ W')
    [NatTrans.IsMonoidal i.hom] : HasVectorsFrom 𝒰 𝒩 W' M := fun {Z} f hf => by
  let a := E.preimage (i.hom.app M ≫ f ≫ (E.objObjPreimageIso Z).inv)
  suffices h₀ : a = 0 by
    have := congrArg E.map h₀
    rw [E.map_preimage, E.map_zero] at this
    rw [← cancel_epi (i.hom.app M), ← cancel_mono (E.objObjPreimageIso Z).inv, assoc, this]
    simp
  refine h _ fun {N} _ hg {U} hU x n => E.map_injective ?_
  have hδ : i.hom.app (N ⊗ M) ≫ δ W' N M =
      E.map (δ W N M) ≫ δ E _ _ ≫ (W ⋙ E).obj N ◁ i.hom.app M ≫ i.hom.app N ▷ _ := by
    rw [← cancel_epi (μ (W ⋙ E) N M), NatTrans.IsMonoidal.tensor_assoc, Functor.Monoidal.μ_δ,
      comp_id, ← assoc (E.map _), ← comp_δ, Functor.Monoidal.μ_δ_assoc, tensorHom_def']
  have key : E.map (W.map x ≫ δ W N M ≫ n ▷ W.obj M ≫ (λ_ _).hom) ≫ i.hom.app M =
      i.hom.app U ≫ W'.map x ≫ δ W' N M ≫ (i.inv.app N ≫ E.map n ≫ η E) ▷ W'.obj M ≫
        (λ_ _).hom := by
    rw [← i.hom.naturality_assoc, reassoc_of% hδ, ← comp_whiskerRight_assoc, i.hom_inv_id_app_assoc,
      whisker_exchange_assoc, leftUnitor_naturality, comp_whiskerRight_assoc, δ_natural_left_assoc,
      left_unitality_hom_assoc]
    simp only [E.map_comp, assoc, Functor.comp_map]
  have h₁ : W.map x ≫ δ W N M ≫ n ▷ W.obj M ≫ (λ_ _).hom ≫ a =
      (W.map x ≫ δ W N M ≫ n ▷ W.obj M ≫ (λ_ _).hom) ≫ a := by simp only [assoc]
  rw [h₁, E.map_comp, E.map_preimage, reassoc_of% key, reassoc_of% (hf hg hU x)]
  simp

end SatakeTheory.MainEquivalence

end
