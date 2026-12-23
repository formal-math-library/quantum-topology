import Canon.Lemmas.CategoryTheory.Triangulated.UnitCovers
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.EtaleFree
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.SectionCrystals

/-!
# Crystals on prestacks that are covered by two affine open parts

Let two affine open parts cover a prestack.  The direct images of the unit from the parts and from
their intersection are crystals of functions, and every crystal is built from its products with
these three.  So the dual of a crystal that is free on both parts is built from section crystals.

## Main result

* `SatakeTheory.Transforms.IsOpenCover.prop_of_isDualPair`: duals of crystals that are free on the
  parts.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory Pretriangulated DerivedGeometry
  DerivedGeometry.ClassicalPrestack SatakeTheory.CoarseFunctor LanglandsSpectral
  LanglandsSpectral.RankOne

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k] [CharZero k] {Γ : ClassicalPrestack k} {w₀ w₁ w : Γ.obj}

/-- A crystal that represents the maps to the unit on a part of a prestack. -/
private def IsFunctions (w : Γ.obj) (J : Crystals Γ) : Prop :=
  ∃ ε : (Crystals.pull (pointPrestack w)).obj J ⟶ 𝟙_ _,
    ∀ Z, Function.Bijective fun f : Z ⟶ J => (Crystals.pull (pointPrestack w)).map f ≫ ε

/-- Direct images of the unit represent the maps to the unit. -/
private theorem isFunctions_of_adjunction {R : Crystals (affinePoints (Γ.p.obj w)) ⥤ Crystals Γ}
    (a : Crystals.pull (pointPrestack w) ⊣ R) {O : Crystals (affinePoints (Γ.p.obj w))}
    (i : O ≅ 𝟙_ _) {J : Crystals Γ} (e : J ≅ R.obj O) : IsFunctions w J := by
  refine ⟨(Crystals.pull (pointPrestack w)).map e.hom ≫ a.counit.app O ≫ i.hom, fun Z => ?_⟩
  refine (congrArg Function.Bijective (funext fun f => ?_)).mp
    (e.homToEquiv.trans ((a.homEquiv Z O).symm.trans i.homToEquiv)).bijective
  simp [Adjunction.homEquiv_counit]

/-- Inverse images on a smaller part. -/
private theorem nonempty_pull_iso_comp (f : w₀ ⟶ w) : Nonempty
    (Crystals.pull (pointPrestack w) ≅
      Crystals.pull (pointPrestack w₀) ⋙ Crystals.pull (affineMap (Γ.p.map f))) := by
  obtain ⟨n, hn⟩ := exists_hom_pointPrestack w (universalPoint (Γ.p.obj w))
  exact Crystals.nonempty_pull_iso_pointPrestack (pointPrestack w) (f ≫ n) <| by
    rw [imageMap, Functor.map_comp, Category.assoc, hn, universalHom_universalPoint]
    exact Category.comp_id _

/-- **Crystals of functions** on two affine open parts and on their intersection. -/
private theorem IsOpenCover.exists_isFunctions {f₀ : w₀ ⟶ w} {f₁ : w₁ ⟶ w}
    (h : IsOpenCover f₀ f₁) : ∃ (J₀ J₁ : Crystals Γ) (η₀ : 𝟙_ (Crystals Γ) ⟶ J₀)
      (η₁ : 𝟙_ (Crystals Γ) ⟶ J₁), IsIso ((Crystals.pull (pointPrestack w₀)).map η₀) ∧
        IsIso ((Crystals.pull (pointPrestack w₁)).map η₁) ∧ IsFunctions w₀ J₀ ∧
          IsFunctions w₁ J₁ ∧ IsFunctions w (J₀ ⊗ J₁) := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  let F₀ := Crystals.pull (pointPrestack w₀)
  let F₁ := Crystals.pull (pointPrestack w₁)
  let G := Crystals.pull (affineMap (Γ.p.map f₁))
  have sq := h.isPullback.flip
  obtain ⟨R₀, a₀, r₀, s₀, p₀⟩ := h.isAffineInclusion₀.exists_pushforward hm
  obtain ⟨R₁, a₁, r₁, s₁, -⟩ := h.isAffineInclusion₁.exists_pushforward hm
  obtain ⟨R, a, -⟩ := (h.isAffineInclusion₁.of_isPullback sq).exists_pushforward hm
  obtain ⟨c, -, -, hc⟩ := exists_baseChangeSquare hm (deRhamMap (pointPrestack w₁))
    h.isAffineInclusion₁.leftFibrations h.isAffineInclusion₁.isAffineMorphism
    (deRhamMap (pointPrestack w₀)) (ObjectProperty.hom_ext _ (Over.OverMorphism.ext sq.w)) sq
  have hη {V : Γ.obj} {R : Crystals (affinePoints (Γ.p.obj V)) ⥤ Crystals Γ}
      (a : Crystals.pull (pointPrestack V) ⊣ R) (_ : R.Full) (_ : R.Faithful) :
      IsIso ((Crystals.pull (pointPrestack V)).map (a.unit.app (𝟙_ _))) :=
    IsIso.of_isIso_fac_right (hh := IsIso.id _) (a.left_triangle_components (𝟙_ _))
  let i₀ : F₀.obj (𝟙_ _) ≅ 𝟙_ _ := (Functor.Monoidal.εIso F₀).symm
  let i₁ : F₁.obj (𝟙_ _) ≅ 𝟙_ _ := (Functor.Monoidal.εIso F₁).symm
  let J₁ := R₁.obj (F₁.obj (𝟙_ _))
  have := p₀ J₁ (F₀.obj (𝟙_ _))
  let e : R₀.obj (F₀.obj (𝟙_ _)) ⊗ J₁ ≅ (R ⋙ R₀).obj (G.obj (F₁.obj (𝟙_ _))) :=
    β_ _ _ ≪≫ asIso (a₀.projectionMap J₁ (F₀.obj (𝟙_ _))) ≪≫
      R₀.mapIso (whiskerLeftIso (F₀.obj J₁) i₀ ≪≫ ρ_ _ ≪≫
        @asIso _ _ _ _ _ (hc a₁ a (F₁.obj (𝟙_ _))))
  obtain ⟨j⟩ := nonempty_pull_iso_comp f₀
  exact ⟨_, J₁, a₀.unit.app _, a₁.unit.app _, hη a₀ r₀ s₀, hη a₁ r₁ s₁,
    isFunctions_of_adjunction a₀ i₀ (Iso.refl _), isFunctions_of_adjunction a₁ i₁ (Iso.refl _),
    isFunctions_of_adjunction ((a₀.comp a).ofNatIsoLeft j.symm)
      (G.mapIso i₁ ≪≫ (Functor.Monoidal.εIso G).symm) e⟩

/-- A crystal whose factor is the cone of a map that is invertible on a part vanishes there. -/
private theorem isZero_pull_tensor {X : ClassicalPrestack k}
    {F : X.toBasedCategory ⥤ᵇ Γ.toBasedCategory} {A B D : Crystals Γ} {f : A ⟶ B} {g : B ⟶ D}
    {d : D ⟶ A⟦(1 : ℤ)⟧} (hT : Triangle.mk f g d ∈ distTriang (Crystals Γ))
    (hf : IsIso ((Crystals.pull F).map f)) (E : Crystals Γ) :
    IsZero ((Crystals.pull F).obj (D ⊗ E)) := by
  have h := (Triangle.isZero₃_iff_isIso₁ _ ((Crystals.pull F).map_distinguished _ hT)).2 hf
  exact ((tensorRight ((Crystals.pull F).obj E)).map_isZero h).of_iso
    (Functor.Monoidal.μIso (Crystals.pull F) D E).symm

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- **Crystals are built from their direct images from the parts of an open cover**: the dual of a
crystal that is free on two parts is built from section crystals. -/
theorem IsOpenCover.prop_of_isDualPair [Algebra.Smooth k (Γ.p.obj w₀)]
    [Algebra.Smooth k (Γ.p.obj w₁)] [Algebra.Smooth k (Γ.p.obj w)] {f₀ : w₀ ⟶ w} {f₁ : w₁ ⟶ w}
    (h : IsOpenCover f₀ f₁) {N N' : Crystals Γ} (hN : IsDualPair N N')
    (h₀ : Nonempty ((Crystals.pull (pointPrestack w₀)).obj N ≅ freeCrystal (Γ.p.obj w₀)))
    (h₁ : Nonempty ((Crystals.pull (pointPrestack w₁)).obj N ≅ freeCrystal (Γ.p.obj w₁)))
    {Q : ObjectProperty (Crystals Γ)} [Q.IsClosedUnderIsomorphisms] [Q.IsTriangulatedClosed₂]
    (hQ : ∀ K, Q K → Q (K⟦(-1 : ℤ)⟧)) (hQ₀ : ∀ K, IsSectionCrystal w₀ K → Q K)
    (hQ₁ : ∀ K, IsSectionCrystal w₁ K → Q K) (hQ₂ : ∀ K, IsSectionCrystal w K → Q K) : Q N' := by
  obtain ⟨J₀, J₁, η₀, η₁, hη₀, hη₁, ⟨ε₀, hε₀⟩, ⟨ε₁, hε₁⟩, ε, hε⟩ := h.exists_isFunctions
  obtain ⟨j⟩ := nonempty_pull_iso_comp f₀
  obtain ⟨i⟩ := nonempty_pull_freeCrystal h.etale
  have h₂ := h₀.map fun e => j.app N ≪≫ (Crystals.pull (affineMap (Γ.p.map f₀))).mapIso e ≪≫ i
  obtain ⟨D₀, a₀, b₀, hT₀⟩ := distinguished_cocone_triangle η₀
  obtain ⟨D₁, a₁, b₁, hT₁⟩ := distinguished_cocone_triangle η₁
  exact ObjectProperty.prop_of_isZero_tensor hT₀ hT₁
    (h.isZero (isZero_pull_tensor hT₀ hη₀ D₁)
      ((isZero_pull_tensor hT₁ hη₁ D₀).of_iso ((Crystals.pull _).mapIso (β_ D₀ D₁)))) hQ
    (hQ₀ _ ⟨N, N', J₀, ε₀, hN, h.isAffineInclusion₀, h₀, hε₀, ⟨Iso.refl _⟩⟩)
    (hQ₁ _ ⟨N, N', J₁, ε₁, hN, h.isAffineInclusion₁, h₁, hε₁, ⟨Iso.refl _⟩⟩)
    (hQ₂ _ ⟨N, N', J₀ ⊗ J₁, ε, hN, h.isAffineInclusion, h₂, hε, ⟨Iso.refl _⟩⟩)

end SatakeTheory.Transforms

end
