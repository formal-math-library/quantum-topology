import Canon.Lemmas.MainEquivalence.DegreeParts.UniversalInvariants

/-!
# Universal invariant arrows along equivalences

Equivalences of categories carry jointly universal invariant arrows to such arrows.

Original citation: Mac Lane, Categories for the Working Mathematician.
See more: Stacks Project, Definition 4.2.17.

## Main results

* `SatakeTheory.MainEquivalence.IsUniversalInvariant.map_equivalence`: the images.
-/

open CategoryTheory

namespace SatakeTheory.MainEquivalence

variable {B B' I : Type*} [Category* B] [Category* B'] {D E : I → Type*} [∀ i, Category* (D i)]
  [∀ i, Category* (E i)] {H : I → Type*} [∀ i, Group (H i)] {P : ∀ i, H i → D i ⥤ D i}
  {hP : ∀ i σ τ, P i τ ⋙ P i σ = P i (σ * τ)} {Q : ∀ i, H i → E i ⥤ E i}
  {hQ : ∀ i σ τ, Q i τ ⋙ Q i σ = Q i (σ * τ)} {f : ∀ i, B ⥤ D i} {g : ∀ i, B' ⥤ E i} {e : B ⥤ B'}
  {a : ∀ i, D i ⥤ E i}

/-- **Equivalences carry jointly universal invariant arrows** to such arrows. -/
theorem IsUniversalInvariant.map_equivalence (c : ∀ i, ActedObject (P i) (hP i))
    (hf : ∀ i σ, f i ⋙ P i σ = f i) {N : B} {t : ∀ i, (c i).obj ⟶ (f i).obj N}
    (ht : IsUniversalInvariant (fun i => (c i).onArrows (hf i)) t) [e.IsEquivalence]
    (ha : ∀ i, (a i).IsEquivalence) (w : ∀ i, f i ⋙ a i = e ⋙ g i)
    (hPQ : ∀ i σ, P i σ ⋙ a i = a i ⋙ Q i σ) (hg : ∀ i σ, g i ⋙ Q i σ = g i) :
    IsUniversalInvariant (fun i => ((c i).map (a i) (hQ := hQ i) (hPQ i)).onArrows (hg i))
      fun i => MainEquivalence.squareArrow (w i) (t i) := by
  have key (i σ) {R : B} (x : (c i).obj ⟶ (f i).obj R) :=
    (c i).act_squareArrow (w i) (hQ := hQ i) (hPQ i) (hf i) (hg i) σ x
  have hinj (i) {R : B} : Function.Bijective fun x : (c i).obj ⟶ (f i).obj R =>
      MainEquivalence.squareArrow (w i) x := by
    refine ⟨fun x y h => (a i).map_injective ((cancel_mono _).1 h), fun y =>
      ⟨(a i).preimage (y ≫ eqToHom (Functor.congr_obj (w i) R).symm), ?_⟩⟩
    simp [MainEquivalence.squareArrow]
  refine ⟨fun i σ => (key i σ _).trans (congrArg _ (ht.1 i σ)), fun R' x' hx' => ?_⟩
  let j := e.objObjPreimageIso R'
  choose x hx using fun i => (hinj i).2 (x' i ≫ (g i).map j.inv)
  simp only at hx
  obtain ⟨φ, hφ, hφ'⟩ := ht.2 x fun i σ => (hinj i).1 ((key i σ _).symm.trans
    ((congrArg _ (hx i)).trans (((hx' i).comp j.inv σ).trans (hx i).symm)))
  have h₁ (i) (ψ : N ⟶ e.objPreimage R') : MainEquivalence.squareArrow (w i) (t i) ≫
      (g i).map (e.map ψ ≫ j.hom) =
        MainEquivalence.squareArrow (w i) (t i ≫ (f i).map ψ) ≫ (g i).map j.hom := by
    rw [squareArrow_comp, Functor.map_comp, Category.assoc]
  have h₂ (i) (y : (a i).obj (c i).obj ⟶ (g i).obj R') :
      (y ≫ (g i).map j.inv) ≫ (g i).map j.hom = y := by
    rw [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
      Category.comp_id]
  have h₃ (i) (y : (a i).obj (c i).obj ⟶ (g i).obj (e.obj (e.objPreimage R'))) :
      (y ≫ (g i).map j.hom) ≫ (g i).map j.inv = y := by
    rw [Category.assoc, ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
      Category.comp_id]
  refine ⟨e.map φ ≫ j.hom, fun i => (h₁ i φ).trans ((congrArg (fun y =>
    MainEquivalence.squareArrow (w i) y ≫ (g i).map j.hom) (hφ i)).trans
      ((congrArg (· ≫ (g i).map j.hom) (hx i)).trans (h₂ i (x' i)))), fun ψ hψ => ?_⟩
  obtain ⟨φ', h'⟩ := e.map_surjective (ψ ≫ j.inv)
  have h₄ : ψ = e.map φ' ≫ j.hom := by rw [h', Category.assoc, Iso.inv_hom_id, Category.comp_id]
  subst h₄
  exact congrArg (e.map · ≫ j.hom) (hφ' φ' fun i => (hinj i).1 ((h₃ i _).symm.trans
    ((congrArg (· ≫ (g i).map j.inv) ((h₁ i φ').symm.trans (hψ i))).trans (hx i).symm)))

end SatakeTheory.MainEquivalence
