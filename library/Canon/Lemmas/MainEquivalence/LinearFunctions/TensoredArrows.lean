import Canon.Lemmas.CategoryTheory.Monoidal.LeftProjectionFormula

/-!
# Arrows that are universal after tensoring

Let `F` be a monoidal functor, for example pullback of sheaves along a map `p`.  Arrows
`a : A ⟶ F X` and `b : B ⟶ F Y` have a product `A ⊗ B ⟶ F (X ⊗ Y)`.  When `a` presents `X` as the
homology of `A` along `p`, and the projection formula holds, the products of `a` with the identities
of values of `F` are universal.  Such arrows compose, and so do products of arrows that become
universal along different maps.

## Main definitions

* `MainEquivalence.arrowMul F a b`: the product.
* `MainEquivalence.IsTensorUniversal F a`: arrows that are universal after tensoring.

## Main results

* `MainEquivalence.IsTensorUniversal.comp_iff`: composites and cancellation.
* `MainEquivalence.isTensorUniversal_arrowMul`: products.
-/

noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace MainEquivalence

variable {C D E C' D' : Type*} [Category* C] [Category* D] [Category* E] [Category* C']
  [Category* D'] [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
  [MonoidalCategory C'] [MonoidalCategory D']

section Products

variable (F : C ⥤ D) [F.LaxMonoidal] {A B : D} {X Y : C}

/-- **The product** of arrows to values of a monoidal functor. -/
def arrowMul (a : A ⟶ F.obj X) (b : B ⟶ F.obj Y) : A ⊗ B ⟶ F.obj (X ⊗ Y) :=
  (a ⊗ₘ b) ≫ μ F X Y

variable {F} {a : A ⟶ F.obj X} {b : B ⟶ F.obj Y}

/-- Products are natural in the sources. -/
theorem comp_arrowMul {A' B' : D} (c : A' ⟶ A) (d : B' ⟶ B) :
    arrowMul F (c ≫ a) (d ≫ b) = (c ⊗ₘ d) ≫ arrowMul F a b := by
  rw [arrowMul, arrowMul, tensorHom_comp_tensorHom_assoc]

/-- Products are natural in the targets. -/
theorem arrowMul_comp_map {X' Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    arrowMul F (a ≫ F.map f) (b ≫ F.map g) = arrowMul F a b ≫ F.map (f ⊗ₘ g) := by
  rw [arrowMul, arrowMul, Category.assoc, ← μ_natural, tensorHom_comp_tensorHom_assoc]

/-- Products for a composite of functors. -/
theorem arrowMul_comp {G : E ⥤ C} [G.LaxMonoidal] {S T : E} (x : X ⟶ G.obj S) (y : Y ⟶ G.obj T) :
    arrowMul (G ⋙ F) (a ≫ F.map x) (b ≫ F.map y) = arrowMul F a b ≫ F.map (arrowMul G x y) := by
  rw [arrowMul, arrowMul, Functor.LaxMonoidal.comp_μ, arrowMul, F.map_comp]
  simp only [Category.assoc]
  rw [← μ_natural_assoc, tensorHom_comp_tensorHom_assoc]

/-- Products are natural in the functor. -/
theorem arrowMul_comp_app {F' : C ⥤ D} [F'.LaxMonoidal] (e : F ⟶ F') [NatTrans.IsMonoidal e] :
    arrowMul F' (a ≫ e.app X) (b ≫ e.app Y) = arrowMul F a b ≫ e.app (X ⊗ Y) := by
  rw [arrowMul, arrowMul, Category.assoc, NatTrans.IsMonoidal.tensor,
    tensorHom_comp_tensorHom_assoc]

/-- Products of arrows are associative. -/
theorem associator_comp_arrowMul {T : D} {Z : C} {c : T ⟶ F.obj Z} :
    (α_ A B T).hom ≫ arrowMul F a (arrowMul F b c) =
      arrowMul F (arrowMul F a b) c ≫ F.map (α_ X Y Z).hom := by
  have h₁ : arrowMul F a (arrowMul F b c) = (a ⊗ₘ b ⊗ₘ c) ≫ F.obj X ◁ μ F Y Z ≫ μ F X (Y ⊗ Z) := by
    rw [arrowMul, arrowMul, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id]
  have h₂ : arrowMul F (arrowMul F a b) c =
      ((a ⊗ₘ b) ⊗ₘ c) ≫ μ F X Y ▷ F.obj Z ≫ μ F (X ⊗ Y) Z := by
    rw [arrowMul, arrowMul, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id]
  rw [h₁, h₂]
  simp only [Category.assoc]
  rw [Functor.LaxMonoidal.associativity, ← associator_naturality_assoc]

end Products

section Universal

/-- Arrows that are **universal after tensoring** with the values of a functor. -/
def IsTensorUniversal (F : C ⥤ D) [F.LaxMonoidal] {A : D} {X : C} (a : A ⟶ F.obj X) : Prop :=
  ∀ K, F.IsUniversalArrowTo (arrowMul F a (𝟙 (F.obj K)))

namespace IsTensorUniversal

open Functor.IsUniversalArrowTo

variable {F : C ⥤ D} [F.Monoidal] {A : D} {X : C} {a : A ⟶ F.obj X}

/-- For fully faithful functors isomorphisms are universal after tensoring. -/
theorem of_isIso [F.Full] [F.Faithful] (a : A ⟶ F.obj X) [IsIso a] : IsTensorUniversal F a := by
  intro K
  have h : F.IsUniversalArrowTo (𝟙 (F.obj (X ⊗ K))) := fun W => by
    simpa using (Functor.FullyFaithful.ofFullyFaithful _).map_bijective _ W
  have e : arrowMul F a (𝟙 (F.obj K)) = ((a ⊗ₘ 𝟙 _) ≫ μ F X K) ≫ 𝟙 _ := by
    rw [Category.comp_id, arrowMul]
  rw [e]
  exact (precomp_iff _ _).2 h

/-- They are universal. -/
theorem isUniversalArrowTo (h : IsTensorUniversal F a) : F.IsUniversalArrowTo a := by
  have e : arrowMul F a (𝟙 (F.obj (𝟙_ C))) = (A ◁ η F ≫ (ρ_ A).hom) ≫ a ≫ F.map (ρ_ X).inv := by
    have h₁ : arrowMul F a (𝟙 (F.obj (𝟙_ C))) ≫ F.map (ρ_ X).hom = (A ◁ η F ≫ (ρ_ A).hom) ≫ a := by
      have h₂ : μ F X (𝟙_ C) ≫ F.map (ρ_ X).hom = F.obj X ◁ η F ≫ (ρ_ _).hom := by
        simp
      rw [arrowMul, Category.assoc, h₂, tensorHom_id, Category.assoc, ← rightUnitor_naturality,
        whisker_exchange_assoc]
    rw [← Category.assoc, ← h₁, Category.assoc, ← F.map_comp, Iso.hom_inv_id, F.map_id,
      Category.comp_id]
  have h' := h (𝟙_ C)
  rw [e] at h'
  exact (postcomp_iff _ _).1 ((precomp_iff _ _).1 h')

/-- Isomorphisms of the source and the target. -/
theorem of_iso (h : IsTensorUniversal F a) {A' : D} {X' : C} (i : A' ≅ A) (j : X ≅ X')
    {a' : A' ⟶ F.obj X'} (e : a' = i.hom ≫ a ≫ F.map j.hom) : IsTensorUniversal F a' := by
  subst e
  intro K
  have e : arrowMul F (i.hom ≫ a ≫ F.map j.hom) (𝟙 (F.obj K)) =
      (i.hom ⊗ₘ 𝟙 _) ≫ arrowMul F a (𝟙 (F.obj K)) ≫ F.map (j.hom ⊗ₘ 𝟙 K) := by
    rw [← arrowMul_comp_map, ← comp_arrowMul, F.map_id, Category.id_comp, Category.comp_id]
  rw [e]
  exact (precomp_iff _ _).2 ((postcomp_iff _ _).2 (h K))

/-- Isomorphisms of the functor. -/
theorem comp_app_iff {F' : C ⥤ D} [F'.Monoidal] (e : F ≅ F') [NatTrans.IsMonoidal e.hom] :
    IsTensorUniversal F' (a ≫ e.hom.app X) ↔ IsTensorUniversal F a := by
  refine forall_congr' fun K => ?_
  have h' := arrowMul_comp_app e.hom (a := a) (b := e.inv.app K)
  rw [Iso.inv_hom_id_app] at h'
  rw [h', comp_iso_iff e, ← Category.comp_id a, ← Category.comp_id (e.inv.app K)]
  have := comp_arrowMul (a := a) (b := 𝟙 (F.obj K)) (𝟙 _) (e.inv.app K)
  rw [Category.id_comp] at this
  rw [Category.comp_id a, this]
  exact precomp_iff _ _

/-- Tensored arrows. -/
theorem tensor (h : IsTensorUniversal F a) (L : C) :
    IsTensorUniversal F (arrowMul F a (𝟙 (F.obj L))) := by
  intro K
  have e := associator_comp_arrowMul (a := a) (b := 𝟙 (F.obj L)) (c := 𝟙 (F.obj K))
  have e' : arrowMul F (𝟙 (F.obj L)) (𝟙 (F.obj K)) = μ F L K ≫ 𝟙 _ := by simp [arrowMul]
  have e₂ := comp_arrowMul (a := a) (b := 𝟙 (F.obj (L ⊗ K))) (𝟙 _) (μ F L K)
  rw [Category.id_comp] at e₂
  rw [e', e₂] at e
  refine (postcomp_iff (α_ X L K).hom _).1 ?_
  rw [← e]
  exact (precomp_iff _ _).2 ((precomp_iff _ _).2 (h _))

/-- **Composites and cancellation.** -/
theorem comp_iff {G : E ⥤ C} [G.Monoidal] {S : E} (h : IsTensorUniversal F a) (x : X ⟶ G.obj S) :
    IsTensorUniversal (G ⋙ F) (a ≫ F.map x) ↔ IsTensorUniversal G x := by
  refine forall_congr' fun K => ?_
  have e := arrowMul_comp (a := a) (b := 𝟙 (F.obj (G.obj K))) x (𝟙 (G.obj K))
  rw [F.map_id, Category.comp_id] at e
  refine (iff_of_eq (congrArg (Functor.IsUniversalArrowTo (G ⋙ F)) e)).trans ?_
  exact Functor.IsUniversalArrowTo.comp_iff (h _) _

/-- Tensored arrows, with the other factor first. -/
theorem tensorLeft [BraidedCategory C] [BraidedCategory D] {F : C ⥤ D} [F.Braided] {A : D} {X : C}
    {a : A ⟶ F.obj X} (h : IsTensorUniversal F a) (L : C) :
    IsTensorUniversal F (arrowMul F (𝟙 (F.obj L)) a) := by
  refine (h.tensor L).of_iso (β_ _ _).symm (β_ _ _) ?_
  have e : μ F X L ≫ F.map (β_ X L).hom = (β_ (F.obj X) (F.obj L)).hom ≫ μ F L X :=
    Functor.LaxBraided.braided X L
  rw [arrowMul, arrowMul, Category.assoc, e, BraidedCategory.braiding_naturality_assoc,
    Iso.symm_hom, Iso.inv_hom_id_assoc]

end IsTensorUniversal

/-- Restrictions of products are products of restrictions. -/
theorem isTensorUniversal_map_arrowMul {q : E ⥤ C} [q.Monoidal] {s : C ⥤ C'} [s.Monoidal]
    {p : E ⥤ D} [p.Monoidal] {t : D ⥤ C'} [t.Monoidal] (e : q ⋙ s ≅ p ⋙ t)
    [NatTrans.IsMonoidal e.hom] {A B : C} {X Y : E} {x : A ⟶ q.obj X} {y : B ⟶ q.obj Y}
    (h : IsTensorUniversal t (arrowMul t (s.map x ≫ e.hom.app X) (s.map y ≫ e.hom.app Y))) :
    IsTensorUniversal t (s.map (arrowMul q x y) ≫ e.hom.app (X ⊗ Y)) := by
  have h₁ := arrowMul_comp (F := t) (a := s.map x ≫ e.hom.app X) (b := s.map y ≫ e.hom.app Y)
    (𝟙 (p.obj X)) (𝟙 (p.obj Y))
  have h₂ := arrowMul_comp (F := s) (a := 𝟙 (s.obj A)) (b := 𝟙 (s.obj B)) x y
  have h₃ := arrowMul_comp_app (F := q ⋙ s) (F' := p ⋙ t) (a := s.map x) (b := s.map y) e.hom
  rw [t.map_id, t.map_id, Category.comp_id, Category.comp_id] at h₁
  rw [Category.id_comp, Category.id_comp] at h₂
  refine h.of_iso (Functor.Monoidal.μIso s A B).symm (Functor.Monoidal.μIso p X Y) ?_
  have h₄ : arrowMul p (𝟙 (p.obj X)) (𝟙 (p.obj Y)) = μ p X Y := by simp [arrowMul]
  have h₅ : arrowMul s (𝟙 (s.obj A)) (𝟙 (s.obj B)) = μ s A B := by simp [arrowMul]
  rw [h₄] at h₁
  rw [h₅] at h₂
  rw [Functor.Monoidal.μIso_hom, ← h₁, h₃, h₂]
  simp

/-- **Products of arrows that are universal after tensoring.** -/
theorem isTensorUniversal_arrowMul [BraidedCategory D] [BraidedCategory D'] [BraidedCategory C]
    [BraidedCategory C'] {t : D ⥤ C} [t.Monoidal] {r : C ⥤ C'} [r.Monoidal] {π : D ⥤ D'}
    [π.Monoidal] {t' : D' ⥤ C'} [t'.Braided] (e : t ⋙ r ≅ π ⋙ t') [NatTrans.IsMonoidal e.hom]
    {A B : C} {X Y : D} {x : A ⟶ t.obj X}
    {y : B ⟶ t.obj Y} {A' : C'} {a : A' ⟶ r.obj A} (ha : IsTensorUniversal r a) {N : D'}
    (i : A' ≅ t'.obj N) {θ : N ⟶ π.obj X} (hθ : IsTensorUniversal π θ)
    (h : a ≫ r.map x ≫ e.hom.app X = i.hom ≫ t'.map θ)
    (hy : IsTensorUniversal t' (r.map y ≫ e.hom.app Y)) : IsTensorUniversal t (arrowMul t x y) := by
  have h₁ := arrowMul_comp (a := a) (b := 𝟙 (r.obj B)) x y
  rw [← (ha.tensor B).comp_iff, ← h₁, Category.id_comp, ← IsTensorUniversal.comp_app_iff e,
    ← arrowMul_comp_app]
  have h₂ := arrowMul_comp (F := t') (a := i.hom) (b := r.map y ≫ e.hom.app Y) θ (𝟙 (π.obj Y))
  rw [t'.map_id, Category.comp_id] at h₂
  rw [Category.assoc, h, h₂, IsTensorUniversal.comp_iff]
  · exact hθ.tensor Y
  · refine (hy.tensorLeft N).of_iso (i ⊗ᵢ Iso.refl _) (Iso.refl _) ?_
    simp [arrowMul, tensorHom_def]

end Universal

end MainEquivalence

end
