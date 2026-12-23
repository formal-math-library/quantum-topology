import Canon.Lemmas.CategoryTheory.Monoidal.UniversalCounit
import Canon.Lemmas.CategoryTheory.UniversalArrowSquare

/-!
# Fully faithful left adjoints and arrows out of their values

A natural transformation of universal arrows is the unit of an adjunction.  If the left adjoint is
fully faithful, an arrow that the right adjoint inverts is couniversal for it.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.adjunctionOfUniversalArrows`: adjunctions from universal arrows.
* `SatakeTheory.CoarseFunctor.tensorLeftAdjunction`: tensor products with the image of the unit under
  a left adjoint.
* `SatakeTheory.CoarseFunctor.bijective_map_comp_of_isIso`: arrows that the right adjoint inverts.
* `SatakeTheory.CoarseFunctor.exists_isIso_map`: such arrows exist.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

noncomputable section

namespace SatakeTheory.CoarseFunctor

section Adjunction

variable {C D : Type*} [Category* C] [Category* D]

/-- A natural transformation of universal arrows is the unit of an adjunction. -/
def adjunctionOfUniversalArrows {L : C ⥤ D} {G : D ⥤ C} (η : 𝟭 C ⟶ L ⋙ G)
    (hη : ∀ X, G.IsUniversalArrowTo (η.app X)) : L ⊣ G :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y => Equiv.ofBijective _ (hη X Y)
      homEquiv_naturality_left_symm := fun {X X' Y} f g => by
        refine (Equiv.symm_apply_eq _).2 ?_
        have h := (Equiv.ofBijective _ (hη X' Y)).apply_symm_apply g
        dsimp at h ⊢
        have hn := η.naturality f
        dsimp at hn
        rw [Functor.map_comp, ← reassoc_of% hn]
        exact congrArg (f ≫ ·) h.symm
      homEquiv_naturality_right := fun f g => by simp }

variable [MonoidalCategory C] [MonoidalCategory D]

/-- Let `I` be a monoidal functor with a section `P`, and let `R` be the image of the unit under a
left adjoint of `I`, with a projection formula.  Then `R ⊗ P (-)` is left adjoint to `I`. -/
def tensorLeftAdjunction {P : C ⥤ D} {I : D ⥤ C} [I.Monoidal] (d : P ⋙ I ≅ 𝟭 C) {R : D}
    (v : 𝟙_ C ⟶ I.obj R)
    (hv : ∀ K, I.IsUniversalArrowTo (v ▷ I.obj (P.obj K) ≫ μ I R (P.obj K))) :
    P ⋙ tensorLeft R ⊣ I :=
  adjunctionOfUniversalArrows
    { app := fun K => d.inv.app K ≫ (λ_ _).inv ≫ v ▷ I.obj (P.obj K) ≫ μ I R (P.obj K)
      naturality := fun K K' f => by
        have h := d.inv.naturality f
        dsimp at h ⊢
        rw [reassoc_of% h]
        simp only [Category.assoc]
        rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, μ_natural_right] }
    fun K => (Functor.IsUniversalArrowTo.precomp_iff (d.inv.app K) _).2
      ((Functor.IsUniversalArrowTo.precomp_iff (λ_ _).inv _).2 (hv K))

end Adjunction

section Restriction

variable {C₀ C D' D S T : Type*} [Category* C₀] [Category* C] [Category* D'] [Category* D]
  [Category* S] [Category* T] {L : S ⥤ T} {I : T ⥤ S} (adj : L ⊣ I) [IsIso adj.unit]

include adj

/-- **Arrows out of the values of a fully faithful left adjoint** only depend on the images under
the right adjoint. -/
theorem bijective_map_comp_of_isIso {p : C₀ ⥤ C} {a : C ⥤ D} {b : C₀ ⥤ D'} {ψ : D' ⥤ D}
    (α : p ⋙ a ≅ b ⋙ ψ) {E : C ⥤ S} {E' : D ⥤ T} [E.Full] [E.Faithful] [E'.Full] [E'.Faithful]
    (t : a ⋙ E' ≅ E ⋙ L) {F : C₀} {G : D'} {ε : b.obj F ⟶ G}
    (h : IsIso (I.map (E'.map (ψ.map ε)))) (W : C) :
    Function.Bijective fun g : W ⟶ p.obj F => a.map g ≫ α.hom.app F ≫ ψ.map ε := by
  have hf : IsIso (adj.homEquiv _ _ (t.inv.app (p.obj F) ≫ E'.map (α.hom.app F ≫ ψ.map ε))) := by
    rw [Adjunction.homEquiv_unit, Functor.map_comp, Functor.map_comp, Functor.map_comp]
    infer_instance
  refine (Function.Bijective.of_comp_iff'
    (Functor.FullyFaithful.ofFullyFaithful E').homEquiv.bijective _).1 ?_
  have e : (fun g : W ⟶ p.obj F => E'.map (a.map g ≫ α.hom.app F ≫ ψ.map ε)) = fun g =>
      t.hom.app W ≫ L.map (E.map g) ≫ t.inv.app (p.obj F) ≫ E'.map (α.hom.app F ≫ ψ.map ε) := by
    funext g
    have hn := t.hom.naturality g
    dsimp at hn
    rw [Functor.map_comp, ← reassoc_of% hn, t.hom_inv_id_app_assoc]
  change Function.Bijective fun g : W ⟶ p.obj F => E'.map (a.map g ≫ α.hom.app F ≫ ψ.map ε)
  rw [e]
  exact (t.app W).symm.homFromEquiv.bijective.comp
    (((adj.isIso_homEquiv_iff_bijective _).1 hf (E.obj W)).comp
      (Functor.FullyFaithful.ofFullyFaithful E).homEquiv.bijective)

/-- An arrow to a section of the right adjoint that this inverts. -/
theorem exists_isIso_map {b u : C₀ ⥤ D} {E₀ : C₀ ⥤ S} {E : D ⥤ T} [E.Full] (t : b ⋙ E ≅ E₀ ⋙ L)
    {P : S ⥤ T} (s : u ⋙ E ≅ E₀ ⋙ P) (d : P ⋙ I ≅ 𝟭 S) (F : C₀) :
    ∃ ε : b.obj F ⟶ u.obj F, IsIso (I.map (E.map ε)) := by
  let φ := (adj.homEquiv (E₀.obj F) (P.obj (E₀.obj F))).symm (d.inv.app (E₀.obj F))
  have hφ : adj.unit.app (E₀.obj F) ≫ I.map φ = d.inv.app (E₀.obj F) :=
    (adj.homEquiv_unit ..).symm.trans (Equiv.apply_symm_apply _ _)
  have : IsIso (I.map φ) := by
    have h : IsIso (adj.unit.app (E₀.obj F) ≫ I.map φ) := hφ ▸ inferInstance
    exact IsIso.of_isIso_comp_left (adj.unit.app (E₀.obj F)) (I.map φ)
  obtain ⟨ε, hε⟩ := E.map_surjective (t.hom.app F ≫ φ ≫ s.inv.app F)
  refine ⟨ε, ?_⟩
  rw [hε, Functor.map_comp, Functor.map_comp]
  infer_instance

end Restriction

end SatakeTheory.CoarseFunctor
