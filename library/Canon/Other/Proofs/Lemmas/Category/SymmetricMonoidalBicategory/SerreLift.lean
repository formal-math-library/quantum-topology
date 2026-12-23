import Canon.Other.Proofs.Category.Biequivalence
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.DualEquivalence

/-!
# Existence and uniqueness of lifts to duals

Every equivalence lifts to the duals, the Serre square does not depend on the lift, and any two
choices of dual and right adjoint give isomorphic Serre automorphisms.
-/

namespace Canon

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData HomFunctor

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]

/-- The mate of an invertible square whose vertical sides are equivalences is invertible. -/
theorem isIso_mateEquiv {a b c d : B} {l₁ : a ⟶ b} {r₁ : b ⟶ a} {l₂ : c ⟶ d} {r₂ : d ⟶ c}
    (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (e₁ : a ≌ c) (e₂ : b ≌ d)
    (α : e₁.hom ≫ l₂ ≅ l₁ ≫ e₂.hom) : IsIso (mateEquiv adj₁ adj₂ α.hom) := by
  let adj₃ : e₁.hom ⊣ e₁.inv :=
    ⟨e₁.unit.hom, e₁.counit.hom, e₁.left_triangle_hom, e₁.right_triangle_hom⟩
  let adj₄ : e₂.hom ⊣ e₂.inv :=
    ⟨e₂.unit.hom, e₂.counit.hom, e₂.left_triangle_hom, e₂.right_triangle_hom⟩
  have h : IsIso (mateEquiv adj₄ adj₃ (mateEquiv adj₁ adj₂ α.hom)) := by
    rw [iterated_mateEquiv_conjugateEquiv]
    infer_instance
  generalize hβ : mateEquiv adj₁ adj₂ α.hom = β at h ⊢
  rw [← (mateEquiv adj₄ adj₃).symm_apply_apply β, mateEquiv_symm_apply']
  dsimp [bicategoricalComp, adj₃, adj₄]
  infer_instance

variable [SymmetricMonoidalBicategory B] {X Y : B}

namespace SerreData

variable (d : SerreData X) (d' : SerreData Y)

/-- Sends a map of duals `g` to the composite of `f ⊗ g` with the evaluation. -/
abbrev liftFunctor (f : X ⟶ Y) : (d.dual ⟶ d'.dual) ⥤ ((tensorObj X d.dual) ⟶ unit) where
  obj g := (tensorHom f g) ≫ d'.ev
  map η := (tensorHom₂ (𝟙 f) η) ▷ d'.ev
  map_id g := by rw [tensorHom₂_id, id_whiskerRight]
  map_comp η θ := by
    rw [← comp_whiskerRight, ← tensorHom₂_comp, Category.comp_id]

/-- Tensoring an equivalence with an identity gives an equivalence. -/
theorem isInternalEquivalence_tensor {a b a' b' : B} {f : a ⟶ b} {g : a' ⟶ b'}
    (hf : IsInternalEquivalence f) (hg : IsInternalEquivalence g) :
    IsInternalEquivalence (tensorHom f g) := by
  obtain ⟨f', ⟨u⟩, ⟨c⟩⟩ := hf
  obtain ⟨g', ⟨u'⟩, ⟨c'⟩⟩ := hg
  exact ⟨(tensorHom f' g'), ⟨(tensorId a a').symm ≪≫ tensorIso u u' ≪≫ (tensorComp f g f' g').symm⟩,
    ⟨tensorComp f' g' f g ≪≫ tensorIso c c' ≪≫ tensorId b b'⟩⟩

/-- Composing with the evaluation is an equivalence from maps of duals to 1-morphisms into the
unit, when the given 1-morphism is an equivalence. -/
theorem isEquivalence_liftFunctor {f : X ⟶ Y} (hf : IsInternalEquivalence f) :
    (liftFunctor d d' f).IsEquivalence := by
  obtain ⟨f', ⟨u⟩, ⟨c⟩⟩ := hf
  have h₁ := d'.isEquivalence_evFunctor d.dual
  have h₂ := isEquivalence_precomp ((WeakInverse.mk u c).tensorRight d.dual) (unit : B)
  refine Functor.isEquivalence_of_iso
    (F := d'.evFunctor d.dual ⋙ precomp unit (tensorHom f (𝟙 d.dual))) (NatIso.ofComponents
    (fun g => (α_ _ _ _).symm ≪≫ whiskerRightIso
      (tensorComp f (𝟙 d.dual) (𝟙 Y) g ≪≫ tensorIso (ρ_ f) (λ_ g)) d'.ev) fun {g g'} η => ?_)
  have h := tensorComp_natural (𝟙 f) (𝟙 (𝟙 d.dual)) (𝟙 (𝟙 Y)) η
  simp only [tensorHom₂_id, Bicategory.whiskerLeft_id, id_whiskerRight, Category.comp_id,
    Category.id_comp] at h
  change (tensorHom f (𝟙 d.dual)) ◁ ((tensorHom₂ (𝟙 (𝟙 Y)) η) ▷ d'.ev) ≫ (α_ _ _ _).inv ≫
      ((tensorComp f (𝟙 d.dual) (𝟙 Y) g').hom ≫ (tensorHom₂ ((ρ_ f).hom) ((λ_ g').hom))) ▷ d'.ev =
    ((α_ _ _ _).inv ≫ ((tensorComp f (𝟙 d.dual) (𝟙 Y) g).hom ≫
      (tensorHom₂ ((ρ_ f).hom) ((λ_ g).hom))) ▷ d'.ev) ≫ (tensorHom₂ (𝟙 f) η) ▷ d'.ev
  rw [associator_inv_naturality_middle_assoc, Category.assoc, ← comp_whiskerRight,
    ← comp_whiskerRight, reassoc_of% h, Category.assoc, ← tensorHom₂_comp, ← tensorHom₂_comp]
  simp

variable {d d'}

/-- Any two lifts of an equivalence are joined by an invertible 2-cell between the maps of duals
that is compatible with the evaluation squares. -/
theorem EvalLift.exists_iso {f : X ⟶ Y} (hf : IsInternalEquivalence f) (l l₁ : EvalLift f d d') :
    ∃ θ : l.dualMap ≅ l₁.dualMap,
      l₁.evSquare =
      BicatSquare.changeSides (tensorIso (Iso.refl f) θ) (Iso.refl _) l.evSquare := by
  have := isEquivalence_liftFunctor d d' hf
  refine ⟨(liftFunctor d d' f).preimageIso (l.evSquare ≪≫ l₁.evSquare.symm), ?_⟩
  have h := (liftFunctor d d' f).map_preimage (l.evSquare ≪≫ l₁.evSquare.symm).hom
  change (tensorHom₂ (𝟙 f) _) ▷ d'.ev = _ at h
  refine BicatSquare.eq_changeSides ?_
  change (tensorHom₂ (𝟙 f) _) ▷ d'.ev ≫ l₁.evSquare.hom = _
  rw [Functor.preimageIso_hom, h]
  simp

/-- The Serre square of an equivalence does not depend on the lift. -/
theorem serreSquare_eq {f : X ⟶ Y} (hf : IsInternalEquivalence f) (l l₁ : EvalLift f d d') :
    (serreSquare l).symm = (serreSquare l₁).symm := by
  obtain ⟨θ, hθ⟩ := EvalLift.exists_iso hf l l₁
  rw [BicatSquare.serreSquare_natural (Iso.refl f) θ hθ, BicatSquare.changeSides_refl]

variable (d d')

/-- A map of duals commuting with the evaluations exists over every equivalence. -/
theorem exists_evSquare {f : X ⟶ Y} (hf : IsInternalEquivalence f) :
    ∃ g : d.dual ⟶ d'.dual, Nonempty (BicatSquare d.ev d'.ev (tensorHom f g) (𝟙 unit)) := by
  have := isEquivalence_liftFunctor d d' hf
  obtain ⟨g, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := liftFunctor d d' f) d.ev
  exact ⟨g, ⟨e ≪≫ (ρ_ _).symm⟩⟩

/-- A map of duals commuting with the evaluations over an equivalence is an equivalence. -/
theorem isInternalEquivalence_of_evSquare {f : X ⟶ Y} (hf : IsInternalEquivalence f)
    {g : d.dual ⟶ d'.dual} (s : BicatSquare d.ev d'.ev (tensorHom f g) (𝟙 unit)) :
    IsInternalEquivalence g := by
  obtain ⟨f', ⟨u⟩, ⟨c⟩⟩ := hf
  obtain ⟨g', ⟨s'⟩⟩ := exists_evSquare d' d (f := f') ⟨f, ⟨c.symm⟩, ⟨u.symm⟩⟩
  have hX : (liftFunctor d d (𝟙 X)).IsEquivalence :=
    isEquivalence_liftFunctor d d ⟨𝟙 X, ⟨(λ_ _).symm⟩, ⟨λ_ _⟩⟩
  have hY : (liftFunctor d' d' (𝟙 Y)).IsEquivalence :=
    isEquivalence_liftFunctor d' d' ⟨𝟙 Y, ⟨(λ_ _).symm⟩, ⟨λ_ _⟩⟩
  have e₁ : (liftFunctor d d (𝟙 X)).obj (g ≫ g') ≅ (liftFunctor d d (𝟙 X)).obj (𝟙 d.dual) :=
    whiskerRightIso (tensorIso u (Iso.refl _) ≪≫ (tensorComp f g f' g').symm) _ ≪≫
      s.comp s' ≪≫ whiskerLeftIso _ (λ_ _) ≪≫ ρ_ _ ≪≫ (λ_ _).symm ≪≫
      whiskerRightIso (tensorId X d.dual).symm _
  have e₂ : (liftFunctor d' d' (𝟙 Y)).obj (g' ≫ g) ≅ (liftFunctor d' d' (𝟙 Y)).obj (𝟙 d'.dual) :=
    whiskerRightIso (tensorIso c.symm (Iso.refl _) ≪≫ (tensorComp f' g' f g).symm) _ ≪≫
      s'.comp s ≪≫ whiskerLeftIso _ (λ_ _) ≪≫ ρ_ _ ≪≫ (λ_ _).symm ≪≫
      whiskerRightIso (tensorId Y d'.dual).symm _
  exact ⟨g', ⟨((liftFunctor d d (𝟙 X)).preimageIso e₁).symm⟩,
    ⟨(liftFunctor d' d' (𝟙 Y)).preimageIso e₂⟩⟩

/-- Every equivalence lifts to the chosen duals and right adjoints. -/
theorem exists_lift {f : X ⟶ Y} (hf : IsInternalEquivalence f) : Nonempty (EvalLift f d d') := by
  obtain ⟨g, ⟨s⟩⟩ := exists_evSquare d d' hf
  obtain ⟨h, ⟨u⟩, ⟨c⟩⟩ :=
    isInternalEquivalence_tensor hf (isInternalEquivalence_of_evSquare d d' hf s)
  have hm : IsIso (mateEquiv d.adj d'.adj s.hom) :=
    isIso_mateEquiv d.adj d'.adj (Bicategory.Equivalence.mkOfAdjointifyCounit u c)
      (Bicategory.Equivalence.id unit) s
  exact ⟨{ dualMap := g, evSquare := s,
           evRightSquare := (asIso (mateEquiv d.adj d'.adj s.hom)).symm, isMate := rfl }⟩

/-- Any two choices of dual and right adjoint give isomorphic Serre automorphisms. -/
theorem nonempty_serreAutomorphism_iso (d₁ : SerreData X) :
    Nonempty (serreAutomorphism d₁ ≅ serreAutomorphism d) := by
  obtain ⟨l⟩ := exists_lift d d₁ (f := 𝟙 X) ⟨𝟙 X, ⟨(λ_ _).symm⟩, ⟨λ_ _⟩⟩
  exact ⟨(λ_ _).symm ≪≫ (serreSquare l).symm ≪≫ ρ_ _⟩

end SerreData

end Canon
