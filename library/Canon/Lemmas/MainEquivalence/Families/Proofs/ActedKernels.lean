import Canon.Lemmas.MainEquivalence.Families.Proofs.PointActions
import Canon.Lemmas.MainEquivalence.Families.Proofs.UniversalPairs

/-!
# Kernels with an action

A group acts on two prestacks and on a map `t` between them.  An operation from a pair of values on
the source to a value on the target is universal for inverse images along `t` and respects the
actions.  Then the second value of the pair is a sheaf with an action, a kernel, and the operation
is a universal map from the product with this kernel that respects the actions.

See more: Lurie, *Higher algebra*, Section 2.1.1.

## Main results

* `SatakeTheory.MainEquivalence.exists_actedKernel`: pairs of values of sheaves.
* `SatakeTheory.MainEquivalence.exists_kernel_of_components`: pairs of tuples in one position that are
  isomorphic to values of sheaves.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry LanglandsSpectral InfinityCat InfinityCat.Operators
  MonoidalCategory
open InfinityCat.SegalFibration (mapHo)

namespace SatakeTheory.MainEquivalence

/-- Universal arrows stay universal after isomorphisms. -/
theorem isUniversalOver_comp_iso {C C' D : Type*} [Category* C] [Category* C'] [Category* D]
    {P : C ⥤ D} {P' : C' ⥤ D} {R : C' ⥤ C} {a b : D} {φ : a ⟶ b} {x : C} {y z : C'}
    {θ : x ⟶ R.obj y} (h : IsUniversalOver P P' R φ (𝟙 b) θ) (i : y ≅ z)
    (hi : P'.IsHomLift (𝟙 b) i.hom) : IsUniversalOver P P' R φ (𝟙 b) (θ ≫ R.map i.hom) := by
  intro W g hg
  obtain ⟨f, ⟨hf, e⟩, hu⟩ := h g hg
  refine ⟨i.inv ≫ f, ⟨inferInstance, ?_⟩, fun f' ⟨h₁, h₂⟩ => ?_⟩
  · rw [Category.assoc, ← R.map_comp, Iso.hom_inv_id_assoc, e]
  · rw [← hu (i.hom ≫ f') ⟨inferInstance, ?_⟩, Iso.inv_hom_id_assoc]
    rw [R.map_comp, ← Category.assoc]
    exact h₂

variable {k : Type u} [Field k] [CharZero k] {Y Y' : Prestack k}

/-- Inverse images of isomorphisms of values keep the positions. -/
theorem isHomLift_pullValues {t : Y ⟶ Y'}
    {x y : ((SSet.truncation 2).obj (valueTensor Y').total).HomotopyCategory} {i : x ⟶ y}
    (hi : (valuePositions Y').IsHomLift (𝟙 (FinPtd.of 1)) i) :
    (valuePositions Y).IsHomLift (𝟙 (FinPtd.of 1)) ((mapHo (pullValues t)).map i) := by
  have : (mapHo (pullValues t) ⋙ valuePositions Y).IsHomLift (𝟙 (FinPtd.of 1)) i :=
    (ofSymMon (isSymmetricMonoidalFunctor_pullValues t)).over_eq.symm ▸ hi
  exact isHomLift_map_of_comp _ _ _ i

variable {G : Type} [Group G] {s : G → (Y ⟶ Y)} {hs : ∀ σ τ, s σ ≫ s τ = s (σ * τ)}
  {s' : G → (Y' ⟶ Y')} {hs' : ∀ σ τ, s' σ ≫ s' τ = s' (σ * τ)} {t : Y ⟶ Y'}
  (ht : ∀ σ, s σ ≫ t = t ≫ s' σ) {a K₁ : ActedTuple hs} {M : ActedSheaf hs} {N : ActedSheaf hs'}
  {o : FinPtd.{u + 1}} {φ ψ θ : o ⟶ FinPtd.of 1}

/-- **Operations from pairs that respect actions** are given by kernels with actions. -/
theorem exists_actedKernel {p : a.obj ⟶ (ActedSheaf.values M).obj} {q : a.obj ⟶ K₁.obj}
    {m : a.obj ⟶ (mapHo (pullValues t)).obj (ActedSheaf.values N).obj}
    (hp : a.IsEquivariant (ActedSheaf.values M) p)
    (hp₁ : IsUniversalArrow (valuePositions Y) p) (hp₂ : (valuePositions Y).IsHomLift φ p)
    (hK : (valuePositions Y).obj K₁.obj = FinPtd.of 1)
    (hK' : ∀ σ, (valuePositions Y).IsHomLift (𝟙 (FinPtd.of 1)) (K₁.move σ).hom)
    (hq : a.IsEquivariant K₁ q) (hq₁ : IsUniversalArrow (valuePositions Y) q)
    (hq₂ : (valuePositions Y).IsHomLift ψ q)
    (hm : a.IsEquivariant (ActedTuple.pull (hs := hs) (ActedSheaf.values N) ht) m)
    (hm₁ : LanglandsSpectral.IsUniversalOver (valuePositions Y) (valuePositions Y')
      (mapHo (pullValues t)) θ (𝟙 _) m) (hm₂ : (valuePositions Y).IsHomLift θ m)
    (hd : Disjoint φ ψ) (hθ : θ = union φ ψ) :
    ∃ (K : ActedSheaf hs) (i : (ActedSheaf.values K).obj ≅ K₁.obj),
      (valuePositions Y).IsHomLift (𝟙 (FinPtd.of 1)) i.hom ∧
        (ActedSheaf.values K).IsEquivariant K₁ i.hom ∧
          ∃ η : (M.tensor K).obj ⟶ (colourPullback t).obj N.obj,
            (colourPullback t).IsUniversalArrowTo η ∧
              (M.tensor K).IsEquivariant (N.pullback hs t ht) η := by
  subst hθ
  obtain ⟨K, i, hi, hi'⟩ := exists_actedSheaf K₁ hK hK'
  let v := eqToHom (Functor.congr_obj (sheafValues_pull t) N.obj).symm
  have hv : (ActedTuple.pull (hs := hs) (ActedSheaf.values N) ht).IsEquivariant
      (ActedSheaf.values (N.pullback hs t ht)) v :=
    N.isEquivariant_eqToHom_square (fun σ => sheafValues_pull (s' σ)) _ _
      (fun σ => sheafValues_pull (s σ)) (sheafValues_pull t).symm
  have hq₃ : IsUniversalArrow (valuePositions Y) (q ≫ i.inv) :=
    hq₁.comp (isUniversalArrow_of_isIso _)
  have e₁ := selection_of_isHomLift (x := (valueColours Y).obj M.obj) p hp₂
  have e₂ := selection_of_isHomLift (x := (valueColours Y).obj K.obj) (φ := ψ) (q ≫ i.inv)
    (have := IsHomLift.lift_id_inv (valuePositions Y) (FinPtd.of 1) i
     IsHomLift.comp_lift_id_right (valuePositions Y) ψ q i.inv)
  have e₃ := selection_of_isHomLift (x := (valueColours Y).obj (N.pullback hs t ht).obj)
    (φ := union φ ψ) (m ≫ v) (IsHomLift.eqToHom_comp_lift _ _ _ _)
  have h : Disjoint (selection (x := (valueColours Y).obj M.obj) p)
      (selection (x := (valueColours Y).obj K.obj) (q ≫ i.inv)) := by
    rw [e₁, e₂]
    exact hd.comp _
  obtain ⟨η, hη, hη'⟩ := exists_isEquivariant_of_operations (a := a) (M := M) (N := K)
    (L := N.pullback hs t ht) (p := p) (q := q ≫ i.inv) (m := m ≫ v) (h := h) hp
    (hq.comp hi'.inv) (hm.comp hv) hp₁ hq₃ (by rw [e₁, e₂, e₃, comp_union])
  exact ⟨K, i, hi, hi', η, isUniversalArrowTo_of_operations hp₁ hq₃ hm₂ hm₁ hη', hη⟩

variable {M₁ N₁ : ActedTuple hs} {T : ActedTuple hs'}

/-- **Kernels of operations on tuples** that are isomorphic to values of sheaves. -/
theorem exists_kernel_of_components {p : a.obj ⟶ M₁.obj} (hp : a.IsEquivariant M₁ p)
    (hp₁ : IsUniversalArrow (valuePositions Y) p) (hp₂ : (valuePositions Y).IsHomLift φ p)
    {u : M₁.obj ≅ (ActedSheaf.values M).obj} (hu : M₁.IsEquivariant (ActedSheaf.values M) u.hom)
    (hu₁ : (valuePositions Y).IsHomLift (𝟙 (FinPtd.of 1)) u.hom)
    (hK : (valuePositions Y).obj K₁.obj = FinPtd.of 1)
    (hK' : ∀ σ, (valuePositions Y).IsHomLift (𝟙 (FinPtd.of 1)) (K₁.move σ).hom)
    {q : a.obj ⟶ K₁.obj} (hq : a.IsEquivariant K₁ q) (hq₁ : IsUniversalArrow (valuePositions Y) q)
    (hq₂ : (valuePositions Y).IsHomLift ψ q) {m : a.obj ⟶ N₁.obj} (hm : a.IsEquivariant N₁ m)
    (hm₁ : (valuePositions Y).IsHomLift θ m)
    {e : N₁.obj = (ActedTuple.pull (hs := hs) T ht).obj}
    (he : N₁.IsEquivariant (ActedTuple.pull (hs := hs) T ht) (eqToHom e))
    (hm₂ : LanglandsSpectral.IsUniversalOver (valuePositions Y) (valuePositions Y')
      (mapHo (pullValues t)) θ (𝟙 _) (y := T.obj) (m ≫ eqToHom e))
    {v : T.obj ≅ (ActedSheaf.values N).obj} (hv : T.IsEquivariant (ActedSheaf.values N) v.hom)
    (hv₁ : (valuePositions Y').IsHomLift (𝟙 (FinPtd.of 1)) v.hom)
    (hd : Disjoint φ ψ) (hθ : θ = union φ ψ) :
    ∃ (K : ActedSheaf hs) (i : (ActedSheaf.values K).obj ≅ K₁.obj),
      (valuePositions Y).IsHomLift (𝟙 (FinPtd.of 1)) i.hom ∧
        (ActedSheaf.values K).IsEquivariant K₁ i.hom ∧
          ∃ η : (M.tensor K).obj ⟶ (colourPullback t).obj N.obj,
            (colourPullback t).IsUniversalArrowTo η ∧
              (M.tensor K).IsEquivariant (N.pullback hs t ht) η := by
  have h₁ : (valuePositions Y).IsHomLift φ (p ≫ u.hom) := IsHomLift.comp_lift_id_right _ _ _ _
  have h₂ := @IsHomLift.eqToHom_comp_lift _ _ _ _ (valuePositions Y) _ _ _ _ _ _ hm₁ _ e
  have h₃ := isHomLift_pullValues (t := t) hv₁
  have h₄ : (valuePositions Y).IsHomLift θ ((m ≫ eqToHom e) ≫ (mapHo (pullValues t)).map v.hom) :=
    @IsHomLift.comp_lift_id_right _ _ _ _ (valuePositions Y) _ _ _ _ _ _ _ h₂ _ h₃
  have h₅ := hv.map (mapHo (pullValues t)) (hQ := fun σ τ => pullValues_comp (hs σ τ))
    fun σ => (pullValues_comp rfl).trans ((congrArg (fun f => mapHo (pullValues f))
      (ht σ).symm).trans (pullValues_comp rfl).symm)
  exact exists_actedKernel ht (hp.comp hu) (hp₁.comp (isUniversalArrow_of_isIso u.hom)) h₁ hK hK' hq
    hq₁ hq₂ ((hm.comp he).comp h₅) (isUniversalOver_comp_iso hm₂ v hv₁) h₄ hd hθ

end SatakeTheory.MainEquivalence

end
