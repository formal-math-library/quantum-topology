import Canon.Lemmas.ClassicalLanglands.Fourier.ExtendPushforwardAdjunct
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Fourier.CechComparison

/-!
# Base change for Čech complexes over the pulled back functions

In a cartesian square the map between direct images of Čech complexes induced by maps
`Mᵢ ⟶ ρ_* Eᵢ` with invertible adjuncts has invertible adjunct along the base.

## Main results

* `ClassicalLanglands.isIso_adjunct_cechComparisonApp`
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules (qcProp qcPushforward qcCechComplexSystem cechFunctor)

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.RankOne.ClassicalLanglands

open _root_.ClassicalLanglands

variable {Z Z₀ Y S : Scheme.{u}} {ρ : Z ⟶ Z₀} {q : Z ⟶ S} {f : Z₀ ⟶ Y} {π : S ⟶ Y}
  {ι : Type} [LinearOrder ι] [Fintype ι] {V : ι → Z₀.Opens} {V' : ι → Z.Opens}
  [∀ s : Finset ι, QuasiCompact (s.inf V).ι] [QuasiCompact f] [QuasiSeparated f]

omit [LinearOrder ι] [Fintype ι] [∀ s : Finset ι, QuasiCompact (s.inf V).ι] [QuasiCompact f]
    [QuasiSeparated f] in
/-- If `V' i = ρ⁻¹ (V i)` the intersections correspond too. -/
theorem preimage_le_finsetInf (hV : ∀ i, ρ ⁻¹ᵁ V i ≤ V' i) (s : Finset ι) :
    ρ ⁻¹ᵁ s.inf V ≤ s.inf V' := by
  rw [Scheme.Modules.preimage_finsetInf]
  exact Finset.inf_mono_fun fun i _ => hV i

/-- **Base change for Čech complexes**: the adjuncts of the degrees of the comparison are
invertible. -/
theorem isIso_adjunct_cechComparisonApp (H : IsPullback q ρ π f) (hV : ∀ i, V' i ≤ ρ ⁻¹ᵁ V i)
    (hV' : ∀ i, ρ ⁻¹ᵁ V i ≤ V' i)
    (hVf : ∀ s : Finset ι, s.Nonempty → ∀ W : Y.Opens, IsAffineOpen W →
      IsAffineOpen (s.inf V ⊓ f ⁻¹ᵁ W))
    {K : CochainComplex (qcProp Z₀).FullSubcategory ℤ}
    {E : CochainComplex (qcProp Z).FullSubcategory ℤ}
    (η : ((restrictQuasicoherent f).mapHomologicalComplex (ComplexShape.up ℤ)).obj K ⟶
      ((pulledBackPushforward H.w.symm).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((restrictQuasicoherent q).mapHomologicalComplex (ComplexShape.up ℤ)).obj E))
    (g : ∀ i, (K.X i).obj ⟶ (Scheme.Modules.pushforward ρ).obj (E.X i).obj)
    (hη : ∀ i, η.f i = restrictPushforward H.w.symm (g i))
    (hg : ∀ i, IsIso (((Scheme.Modules.pullbackPushforwardAdjunction ρ).homEquiv _ _).symm (g i)))
    (n : ℤ) :
    IsIso (((Scheme.Modules.pullbackPushforwardAdjunction π).homEquiv _ _).symm
      (((cechComparisonApp H.w.symm hV η).f n) :
        (qcPushforward f ⋙ (qcProp Y).ι).obj (((cechFunctor V).obj K).X n) ⟶
          (Scheme.Modules.pushforward π).obj ((relativePushforward q).obj
            (((AlternatingCech.totalOn (extendSystem (R := pulledBackSheaf q) V')
              (AlternatingCech.isUpperFamily_nonemptyFamily ι)).obj
                (((restrictQuasicoherent q).mapHomologicalComplex
                  (ComplexShape.up ℤ)).obj E)).X n)))) := by
  let U := AlternatingCech.nonemptyFamily ι
  let L := ((restrictQuasicoherent q).mapHomologicalComplex (ComplexShape.up ℤ)).obj E
  let G₁ := (qcCechComplexSystem V).obj K
  let G₂ := (AlternatingCech.system (extendSystem (R := pulledBackSheaf q) V')).obj L
  let H₁ := qcPushforward f ⋙ (qcProp Y).ι
  let H₂ := relativePushforward q ⋙ Scheme.Modules.pushforward π
  let adj := Scheme.Modules.pullbackPushforwardAdjunction π
  have : (Scheme.Modules.pullback π).Additive := adj.left_adjoint_additive
  let F := H₁ ⋙ Scheme.Modules.pullback π
  let T₁ : U → (qcProp Z₀).FullSubcategory := fun s => (G₁.obj s.1).X (n + 1 - (s.1.card : ℤ))
  let T₂ : U → SheafOfModules.{u} (pulledBackSheaf q) :=
    fun s => (G₂.obj s.1).X (n + 1 - (s.1.card : ℤ))
  let a : ∀ s : U, H₁.obj (T₁ s) ⟶ H₂.obj (T₂ s) := fun s =>
    extendPushforwardMap H.w.symm (η.f (n + 1 - (s.1.card : ℤ))) (finsetInf_le_preimage hV s.1)
  let A : H₁.obj (∏ᶜ T₁) ⟶ H₂.obj (∏ᶜ T₂) := (cechComparisonApp H.w.symm hV η).f n
  have hproj : ∀ (G : Finset ι ⥤ CochainComplex Y.Modules ℤ) (s : U),
      AlternatingCech.proj G U n s.1 (n + 1 - (s.1.card : ℤ)) =
        Pi.π (fun t : U => (G.obj t.1).X (n + 1 - (t.1.card : ℤ))) s := fun G s => by
    simp [AlternatingCech.proj]
  have hA : ∀ s : U, A ≫ H₂.map (Pi.π T₂ s) = H₁.map (Pi.π T₁ s) ≫ a s := fun s => by
    let p : ℤ := n + 1 - (s.1.card : ℤ)
    let hu := AlternatingCech.isUpperFamily_nonemptyFamily ι
    let σ : G₁ ⋙ H₁.mapHomologicalComplex (ComplexShape.up ℤ) ⟶
        G₂ ⋙ H₂.mapHomologicalComplex (ComplexShape.up ℤ) := cechSystemComparison H.w.symm hV η
    have e₁ : H₁.map (Pi.π T₁ s) = (AlternatingCech.mapObjIso H₁ U G₁ n).hom ≫
        AlternatingCech.proj (G₁ ⋙ H₁.mapHomologicalComplex (ComplexShape.up ℤ)) U n s.1 p := by
      rw [hproj]
      exact (piComparison_comp_π H₁ T₁ s).symm
    have e₂ : H₂.map (Pi.π T₂ s) = (AlternatingCech.mapObjIso H₂ U G₂ n).hom ≫
        AlternatingCech.proj (G₂ ⋙ H₂.mapHomologicalComplex (ComplexShape.up ℤ)) U n s.1 p := by
      rw [hproj]
      exact (piComparison_comp_π H₂ T₂ s).symm
    change ((AlternatingCech.mapObjIso H₁ U G₁ n).hom ≫ AlternatingCech.mapObj U σ n ≫
      (AlternatingCech.mapObjIso H₂ U G₂ n).inv) ≫ _ = _
    rw [e₁, e₂, Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
    exact congrArg (_ ≫ ·) (AlternatingCech.mapObj_proj σ n s.1 p)
  let β := (adj.homEquiv _ _).symm A
  let b : ∀ s : U, F.obj (T₁ s) ⟶ (relativePushforward q).obj (T₂ s) :=
    fun s => (adj.homEquiv _ _).symm (a s)
  change IsIso β
  have hb : ∀ s : U, IsIso (b s) := fun s => by
    obtain ⟨j, hj⟩ := AlternatingCech.mem_nonemptyFamily.1 s.2
    let p : ℤ := n + 1 - (s.1.card : ℤ)
    have : (K.X p).obj.IsQuasicoherent := (K.X p).property
    have := hg p
    change IsIso ((adj.homEquiv _ _).symm
      (extendPushforwardMap H.w.symm (η.f p) (finsetInf_le_preimage hV s.1)))
    rw [hη p]
    exact isIso_adjunct_extendPushforwardMap H (g p) (finsetInf_le_preimage hV s.1)
      (preimage_le_finsetInf hV' s.1) (hVf s.1 ⟨j, hj⟩)
  have e : β ≫ piComparison (relativePushforward q) T₂ =
      piComparison F T₁ ≫ Limits.Pi.map b := by
    refine Pi.hom_ext _ _ fun s => ?_
    refine (Category.assoc _ _ _).trans ((congrArg (β ≫ ·)
      (piComparison_comp_π (relativePushforward q) T₂ s)).trans ?_)
    refine Eq.trans ?_ (Category.assoc (piComparison F T₁) (Limits.Pi.map b) (Pi.π _ s)).symm
    refine Eq.trans ?_ (congrArg (piComparison F T₁ ≫ ·) (Pi.map_π b s)).symm
    refine Eq.trans ?_ ((congrArg (· ≫ b s) (piComparison_comp_π F T₁ s)).symm.trans
      (Category.assoc _ _ _))
    exact ((adj.homEquiv_naturality_right_symm A
      ((relativePushforward q).map (Pi.π T₂ s))).symm.trans
      ((congrArg (adj.homEquiv _ _).symm (hA s)).trans
        (adj.homEquiv_naturality_left_symm (H₁.map (Pi.π T₁ s)) (a s))))
  have : IsIso (β ≫ piComparison (relativePushforward q) T₂) := by
    rw [e]
    infer_instance
  exact IsIso.of_isIso_comp_right β (piComparison (relativePushforward q) T₂)

end SatakeTheory.RankOne.ClassicalLanglands

end
