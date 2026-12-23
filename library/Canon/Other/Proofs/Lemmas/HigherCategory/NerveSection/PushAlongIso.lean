import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.SectionEquivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.IsoArrow

/-!
# Restrictions of a section along isomorphic functors

A section with values in quasicategories, restricted along one of two naturally isomorphic
functors and pushed along the isomorphism, is equivalent to its restriction along the other.

## Main results

* `Canon.NerveSection.isEquivalentTo_pushAlong_of_natIso`
-/

open CategoryTheory Opposite Simplicial

universe u

noncomputable section

namespace Canon.NerveSection

variable {C D I : Type} [SmallCategory C] [SmallCategory D] [SmallCategory I]
  {G : D ⥤ I} {F : I ⥤ SSet.{u}}

/-- Restrictions along isomorphic functors agree up to equivalence, after pushing along the
isomorphism. -/
theorem isEquivalentTo_pushAlong_of_natIso (hF : ∀ i, SSet.Quasicategory (F.obj i))
    (s : NerveSection (nerveMap G) F) {L R : C ⥤ D} (τ : L ≅ R) {G₀ G₁ : C ⥤ I}
    (h₀ : L ⋙ G = G₀) (h₁ : R ⋙ G = G₁) (η : G₀ ⟶ G₁)
    (hη : ∀ c, HEq (η.app c) (G.map (τ.hom.app c))) :
    (NerveSection.pushAlong (K := 𝟭 I) (s.restrictAlong L h₀) η).IsEquivalentTo
      fun {_} σ ↦ (s.restrictAlong R h₁).app σ := by
  subst h₀ h₁
  obtain rfl : η = Functor.whiskerRight τ.hom G :=
    NatTrans.ext (funext fun c ↦ eq_of_heq (hη c))
  let U := Functor.uncurry.obj (ComposableArrows.mk₁ τ.hom)
  let toOne : ∀ x : Fin 2 × C, x ⟶ ((1 : Fin 2), x.2) := fun x ↦ (homOfLE (Fin.le_last _), 𝟙 x.2)
  have hR : Prod.sectR (1 : Fin 2) C ⋙ U = R := sectR_one_uncurry_mk₁ τ.hom
  let θ : U ⋙ G ⟶ CategoryTheory.Prod.snd (Fin 2) C ⋙ R ⋙ G :=
    { app := fun x ↦ G.map (U.map (toOne x))
      naturality := fun x y f ↦ by
        show G.map (U.map f) ≫ G.map (U.map (toOne y)) =
          G.map (U.map (toOne x)) ≫ G.map (R.map f.2)
        have h : R.map f.2 = U.map ((𝟙 (1 : Fin 2), f.2) : ((1 : Fin 2), x.2) ⟶
            ((1 : Fin 2), y.2)) :=
          (Category.id_comp _).symm
        have hp : f ≫ toOne y = toOne x ≫ ((𝟙 (1 : Fin 2), f.2) :
            ((1 : Fin 2), x.2) ⟶ ((1 : Fin 2), y.2)) :=
          Prod.ext (Subsingleton.elim _ _) ((Category.comp_id f.2).trans
              (Category.id_comp f.2).symm)
        exact ((G.map_comp _ _).symm.trans ((congrArg G.map ((U.map_comp _ _).symm.trans
          ((congrArg U.map hp).trans (U.map_comp _ _)))).trans (G.map_comp _ _))).trans
            (congrArg (fun q ↦ G.map (U.map (toOne x)) ≫ G.map q) h.symm) }
  let w : NerveSection (nerveMap (CategoryTheory.Prod.snd (Fin 2) C ⋙ R ⋙ G)) F :=
    NerveSection.pushAlong (K := 𝟭 I) (s.restrictAlong U rfl) θ
  let arrow : Prod.sectR (0 : Fin 2) C ⟶ Prod.sectR (1 : Fin 2) C :=
    { app := fun c ↦ (homOfLE (Fin.zero_le _), 𝟙 c)
      naturality := fun c c' f ↦ Prod.ext (Subsingleton.elim _ _)
        ((Category.comp_id f).trans (Category.id_comp f).symm) }
  have hL : Prod.sectR (0 : Fin 2) C ⋙ U = L :=
    CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ heq_of_eq (Category.id_comp _)
  refine w.isEquivalentTo_of_natTrans arrow (G₀ := R ⋙ G) ?_ ?_ _ ?_ _ ?_
  · exact CategoryTheory.Functor.hext (fun x ↦ by
      obtain ⟨i, c⟩ := x
      match i with
      | 0 => rfl
      | 1 => rfl) (by
      rintro ⟨i, c⟩ ⟨j, c'⟩ ⟨h, f⟩
      match i, j with
      | 0, 0 => exact heq_of_eq (congrArg (fun p ↦ G.map (R.map p)) (Category.id_comp f))
      | 0, 1 => exact heq_of_eq (congrArg (fun p ↦ G.map (R.map p)) (Category.id_comp f))
      | 1, 0 => exact absurd (leOfHom h : (1 : Fin 2) ≤ 0) (by decide)
      | 1, 1 => exact heq_of_eq (congrArg (fun p ↦ G.map (R.map p)) (Category.id_comp f)))
  · intro c
    have hu : U.map (arrow.app c) = τ.hom.app c :=
      (congrArg (τ.hom.app c ≫ ·) (R.map_id c)).trans (Category.comp_id _)
    have hiso : IsIso (U.map (arrow.app c)) := by
      rw [hu]
      exact NatIso.hom_app_isIso τ c
    have key : ∀ (x y : ComposableArrows D 1), x = y →
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s.app (m := op ⦋1⦌) y)) → ∀ {i : I}
        (a : G.obj x.right ⟶ i), SSet.IsEquivalenceEdge_o
          (SSet.Edge.mk' ((F.map a).app _ (s.app (m := op ⦋1⦌) x))) := by
      rintro x _ rfl hx i a
      exact SSet.isEquivalenceEdge_mk'_app hx _
    exact key ((nerveMap U).app (op ⦋1⦌) (ComposableArrows.mk₁ (arrow.app c)))
      (ComposableArrows.mk₁ (U.map (arrow.app c)))
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
      (s.isEquivalenceEdge_arrowValue_of_isIso hF _) (θ.app ((1 : Fin 2), c))
  · intro m σ
    refine HEq.symm ?_
    have hθ : ∀ c : C, θ.app ((0 : Fin 2), c) = G.map (τ.hom.app c) := fun c ↦
      congrArg G.map ((congrArg (τ.hom.app c ≫ ·) (R.map_id c)).trans (Category.comp_id _))
    show HEq ((F.map (θ.app _)).app m ((s.restrictAlong U rfl).app _))
      ((F.map (G.map (τ.hom.app _))).app m ((s.restrictAlong L rfl).app σ))
    have key : ∀ (x y : ComposableArrows D m.unop.len), x = y → ∀ {i : I}
        (a : G.obj x.right ⟶ i) (b : G.obj y.right ⟶ i), HEq a b →
        HEq ((F.map a).app m (s.app (m := m) x)) ((F.map b).app m (s.app (m := m) y)) := by
      rintro x _ rfl i a b hab
      rw [eq_of_heq hab]
    exact key _ _ (congrArg (fun P ↦ (nerveMap P).app m σ) hL) _ _ (heq_of_eq (hθ _))
  · intro m σ
    refine HEq.symm ?_
    show HEq ((F.map (θ.app _)).app m ((s.restrictAlong U rfl).app _))
      ((s.restrictAlong R rfl).app σ)
    have key : ∀ (x y : ComposableArrows D m.unop.len), x = y →
        ∀ (a : G.obj x.right ⟶ G.obj x.right), a = 𝟙 _ →
        HEq ((F.map a).app m (s.app (m := m) x)) (s.app (m := m) y) := by
      rintro x _ rfl a rfl
      rw [F.map_id]
      rfl
    refine key _ _ (congrArg (fun P ↦ (nerveMap P).app m σ) hR) _ ?_
    refine (congrArg G.map ?_).trans (G.map_id _)
    exact (congrArg U.map (Prod.ext (Subsingleton.elim _ _) rfl :
      toOne ((Prod.sectR (1 : Fin 2) C).obj σ.right) = 𝟙 _)).trans (U.map_id _)

end Canon.NerveSection
