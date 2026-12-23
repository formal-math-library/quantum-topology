/-
Middle unit cells of a tricategory behind an identity.
-/
import Canon.Lemmas.Bicategory.EquivalenceCancellation
import Canon.Lemmas.Bicategory.QuasiInverse
import Canon.Lemmas.RefinedNotions.SegalForm.FrontUnit

/-!
# Middle unit cells behind an identity

A string of arrows in a monoidal bicategory is given with an identity in front.  The comparison of
this identity with the right unitor can be chosen so that the middle unit cells lie over it,
whatever arrow stands behind.

* `RefinedNotions.SegalForm.exists_middleAt`: the choice of the comparison.
* `RefinedNotions.SegalForm.MiddleAt.of_second_composite`: the first unit axiom of a tricategory.
* `RefinedNotions.SegalForm.exists_middleOver`: all middle unit cells lie over this comparison.
-/

universe w v u u₀

open CategoryTheory AlgebraicTricategory
open Bicategory hiding idNat pasteNat
open StatementNotions StatementNotions.Trifunctor StatementNotions.SegalTricategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace RefinedNotions.SegalForm

/-- A whiskering on the left with an equivalence lies over an object only if the cell does. -/
theorem triangleComm_of_whiskerLeft {B : Type u} [Bicategory.{w, v} B] {a b c z : B} {x : a ⟶ z}
    {y : b ⟶ z} {k : c ⟶ z} {s : a ⟶ b} {u u' : b ⟶ c} {n : u ≫ k ≅ y} {n' : u' ≫ k ≅ y}
    {t : u ⟶ u'} (hs : Bicategory.IsEquivalence s) (m : s ≫ y ≅ x)
    (h : TriangleComm (compTri m n) (compTri m n') (s ◁ t)) : TriangleComm n n' t := by
  unfold TriangleComm at *
  refine SymBicatGeneral.whiskerLeft_injective_of_isEquivalence hs _ _ ?_
  simp only [compTri, Iso.trans_hom, whiskerLeftIso_hom, associator_naturality_middle_assoc] at h
  replace h := (cancel_epi _).1 h
  rw [← Category.assoc] at h
  rw [whiskerLeft_comp]
  exact (cancel_mono m.hom).1 h

section Tricategory

variable {𝒯 : AlgebraicTricategory.{w, v, u, u₀}} {a b c d : 𝒯.Obj}
  {f₀₁ : 𝒯.Hom a b} {f₁₂ : 𝒯.Hom b c} {f₂₃ : 𝒯.Hom c d} {f₀₂ : 𝒯.Hom a c}
  {f₁₃ : 𝒯.Hom b d} {f₀₃ : 𝒯.Hom a d} {j : 𝒯.Hom b b} {ι₁ : idObj 𝒯.id b ⟶ j}
  {χ₀₁₁ : compObj 𝒯.comp f₀₁ j ⟶ f₀₁} {χ₁₁₂ : compObj 𝒯.comp j f₁₂ ⟶ f₁₂}
  {χ₁₁₃ : compObj 𝒯.comp j f₁₃ ⟶ f₁₃} {χ₀₁₂ : compObj 𝒯.comp f₀₁ f₁₂ ⟶ f₀₂}
  {χ₀₁₃ : compObj 𝒯.comp f₀₁ f₁₃ ⟶ f₀₃} {χ₀₂₃ : compObj 𝒯.comp f₀₂ f₂₃ ⟶ f₀₃}
  {χ₁₂₃ : compObj 𝒯.comp f₁₂ f₂₃ ⟶ f₁₃}

/-- Composition with the identity of an identity is full on invertible 3-morphisms. -/
theorem exists_map₂_eq {A A' : 𝒯.Hom a b} {u u' : A ⟶ A'}
    (s : compHom 𝒯.comp u (𝟙 (idObj 𝒯.id b)) ≅ compHom 𝒯.comp u' (𝟙 (idObj 𝒯.id b))) :
    ∃ t : u ≅ u', (𝒯.comp a b b).map₂ (t.hom ×ₘ 𝟙 (𝟙 (idObj 𝒯.id b))) = s.hom := by
  let P := compId 𝒯.comp 𝒯.id a b
  have hP : (P.mapFunctor A A').IsEquivalence := by
    refine Pseudofunctor.StrongTrans.IsPseudonaturalEquivalence.isEquivalence_mapFunctor
      (θ := (𝒯.rightUnitor a b).hom) (fun X => ?_) A A'
    obtain ⟨r, ⟨η⟩, ⟨ε⟩⟩ := Checks.MonoidalBicategory.isEquivalence_app (𝒯.rightUnitor a b) X
    exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit η ε, rfl⟩
  let κ (v : A ⟶ A') : compHom 𝒯.comp v (idHom 𝒯.id b) ≅ compHom 𝒯.comp v (𝟙 _) :=
    compHomIso 𝒯.comp (Iso.refl v) ((𝒯.id b).mapId pt)
  obtain ⟨t, ht⟩ : ∃ t : u ≅ u', P.map₂ t.hom = (κ u ≪≫ s ≪≫ (κ u').symm).hom :=
    ⟨(P.mapFunctor A A').preimageIso (κ u ≪≫ s ≪≫ (κ u').symm), (P.mapFunctor A A').map_preimage _⟩
  have e : s = (κ u).symm ≪≫ (κ u ≪≫ s ≪≫ (κ u').symm) ≪≫ κ u' := by ext; simp
  refine ⟨t, ?_⟩
  rw [e, Iso.trans_hom, Iso.trans_hom, ← ht]
  let C := 𝒯.comp a b b
  change _ = C.map₂ (f := u ×ₘ 𝟙 _) (g := u ×ₘ idHom 𝒯.id b) (𝟙 u ×ₘ ((𝒯.id b).mapId pt).inv) ≫
    C.map₂ (f := u ×ₘ idHom 𝒯.id b) (g := u' ×ₘ idHom 𝒯.id b)
      (t.hom ×ₘ (𝒯.id b).map₂ (𝟙 (𝟙 pt))) ≫
    C.map₂ (f := u' ×ₘ idHom 𝒯.id b) (g := u' ×ₘ 𝟙 _) (𝟙 u' ×ₘ ((𝒯.id b).mapId pt).hom)
  rw [← C.map₂_comp, ← C.map₂_comp]
  refine congrArg C.map₂ (Prod.ext ?_ ?_)
  · change t.hom = 𝟙 u ≫ t.hom ≫ 𝟙 u'
    simp
  · change 𝟙 _ = ((𝒯.id b).mapId pt).inv ≫ (𝒯.id b).map₂ (𝟙 (𝟙 pt)) ≫ ((𝒯.id b).mapId pt).hom
    simp

/-- There is a comparison with the right unitor, over which a middle unit cell lies. -/
theorem exists_middleAt {g : 𝒯.Hom b b} {h : 𝒯.Hom a b} {χ : compObj 𝒯.comp f₀₁ g ⟶ h}
    {χ' : compObj 𝒯.comp j g ⟶ g} (hχ : Bicategory.IsEquivalence χ)
    (ω : AssocCell χ₀₁₁ χ χ' χ) (γ : LeftCell ι₁ χ') {y : idObj 𝒯.id b ⟶ g}
    (hy : Bicategory.IsEquivalence y) : ∃ δ₀₁ : RightCell ι₁ χ₀₁₁, MiddleAt ω γ δ₀₁ (𝟙 f₀₁) y := by
  let x := compHom 𝒯.comp (𝟙 f₀₁) ι₁ ≫ χ₀₁₁
  obtain ⟨s, hs⟩ := TriangleComm.exists_iso (isEquivalence_end hχ (.id f₀₁) hy)
    (compTri (assocTri 𝒯.associator ω (𝟙 f₀₁) ι₁ y)
      (tensorTri χ (λ_ (𝟙 f₀₁)) (leftTri 𝒯.leftUnitor γ y))) (tensorTri χ (ρ_ x) (λ_ y))
  obtain ⟨t, ht⟩ := exists_map₂_eq ((𝒯.middleUnit f₀₁ (idObj 𝒯.id b)).symm ≪≫ s)
  have hr : rightTri 𝒯.rightUnitor t.symm (𝟙 f₀₁) = ρ_ _ ≪≫ t :=
    conjTri_appTri_id (𝒯.rightUnitor a b).hom (o := f₀₁) _ (compId_mapId_triangleComm ι₁ χ₀₁₁)
      (id_mapId_triangleComm f₀₁)
  have h : TriangleComm (rightTri 𝒯.rightUnitor t.symm (𝟙 f₀₁)) (ρ_ x) t.hom := by
    rw [hr]
    simp [TriangleComm]
  have h' := map₂_triangleComm χ h (.refl (λ_ y))
  rw [ht] at h'
  exact ⟨t.symm, by simpa [MiddleAt] using hs.comp h'.inv⟩

/-- A comparison with the left unitor: a composite with an identity is an equivalence. -/
theorem isEquivalence_of_leftCell {i : 𝒯.Hom a a} {ι₀ : idObj 𝒯.id a ⟶ i}
    (hι : Bicategory.IsEquivalence ι₀) {χ₀₀₁ : compObj 𝒯.comp i f₀₁ ⟶ f₀₁}
    (γ₀₁ : LeftCell ι₀ χ₀₀₁) : Bicategory.IsEquivalence χ₀₀₁ :=
  .of_comp_left (SymBicatGeneral.isEquivalence_pseudofunctor_map (𝒯.comp a a b)
      (isEquivalence_pair hι (.id f₀₁)))
    (.of_iso γ₀₁.symm (Checks.MonoidalBicategory.isEquivalence_app (𝒯.leftUnitor a b) f₀₁))

/-- The first unit axiom: a middle unit cell with a composite in the second place. -/
theorem MiddleAt.of_second_composite {ω₀₁₁₂ : AssocCell χ₀₁₁ χ₀₁₂ χ₁₁₂ χ₀₁₂}
    {ω₀₁₁₃ : AssocCell χ₀₁₁ χ₀₁₃ χ₁₁₃ χ₀₁₃} {ω₀₁₂₃ : AssocCell χ₀₁₂ χ₀₂₃ χ₁₂₃ χ₀₁₃}
    {ω₁₁₂₃ : AssocCell χ₁₁₂ χ₁₂₃ χ₁₂₃ χ₁₁₃} {γ₁₂ : LeftCell ι₁ χ₁₁₂} {γ₁₃ : LeftCell ι₁ χ₁₁₃}
    {δ₀₁ : RightCell ι₁ χ₀₁₁} (hπ : PentagonOver ω₀₁₁₂ ω₀₁₁₃ ω₀₁₂₃ ω₀₁₂₃ ω₁₁₂₃)
    (hℓ : LeftOver ω₁₁₂₃ γ₁₂ γ₁₃) (hμ : MiddleOver ω₀₁₁₂ γ₁₂ δ₀₁) {A : 𝒯.Hom a b} {C : 𝒯.Hom b c}
    {D : 𝒯.Hom c d} (x : A ⟶ f₀₁) (y : C ⟶ f₁₂) (z : D ⟶ f₂₃) :
    MiddleAt ω₀₁₁₃ γ₁₃ δ₀₁ x (compHom 𝒯.comp y z ≫ χ₁₂₃) := by
  have h := 𝒯.unitPrisms.1 A C D
  simp only [bicategoricalComp, ← Category.assoc] at h
  unfold PentagonOver PentagonAt at hπ
  unfold MiddleOver MiddleAt at hμ
  unfold LeftOver LeftAt at hℓ
  exact triangleComm_of_whiskerLeft
    (Checks.MonoidalBicategory.isEquivalence_app (𝒯.associator _ _ _ _) _)
    (assocTri 𝒯.associator ω₀₁₂₃ (compHom 𝒯.comp x ι₁ ≫ χ₀₁₁) y z)
    (triangleComm_of_eq h (n := compTri
        (compTri (tensorTri χ₀₂₃ (assocTri 𝒯.associator ω₀₁₁₂ x ι₁ y) (λ_ z))
          (assocTri 𝒯.associator ω₀₁₂₃ x (compHom 𝒯.comp ι₁ y ≫ χ₁₁₂) z))
        (tensorTri χ₀₁₃ (λ_ x) (tensorTri χ₁₂₃ (leftTri 𝒯.leftUnitor γ₁₂ y) (λ_ z))))
      (triangleComm_of_over _ _) (triangleComm_of_over _ _))

end Tricategory

section Monoidal

variable {ι : Type u₀} {M : Type u} [Bicategory.{w, v} M] {K : MonoidalBicategory M}
  {a : (indiscreteTricategory ι K).Obj} {i : (indiscreteTricategory ι K).Hom a a}
  {ι₀ : idObj (indiscreteTricategory ι K).id a ⟶ i}
  {χ₀₀₀ : compObj (indiscreteTricategory ι K).comp i i ⟶ i}

/-- There is a comparison of an identity with the right unitor, over which the middle unit cells
lie. -/
theorem exists_middleOver (hι : Bicategory.IsEquivalence ι₀) (γ₀₀ : LeftCell ι₀ χ₀₀₀) :
    ∃ δ₀₀ : RightCell ι₀ χ₀₀₀, ∀ {b : (indiscreteTricategory ι K).Obj}
      {f₀₁ : (indiscreteTricategory ι K).Hom a b}
      {χ₀₀₁ : compObj (indiscreteTricategory ι K).comp i f₀₁ ⟶ f₀₁} (γ₀₁ : LeftCell ι₀ χ₀₀₁)
      (ω : AssocCell χ₀₀₀ χ₀₀₁ χ₀₀₁ χ₀₀₁), LeftOver ω γ₀₀ γ₀₁ → MiddleOver ω γ₀₁ δ₀₀ := by
  obtain ⟨α, hα⟩ := exists_leftOver hι χ₀₀₀ γ₀₀ γ₀₀
  obtain ⟨δ, hδ⟩ := exists_middleAt (isEquivalence_of_leftCell hι γ₀₀) α γ₀₀ hι
  exact ⟨δ, fun {_ f _} γ ω hω => (MiddleAt.of_second_composite
    (PentagonOver.of_left hι ω hα hω hω) hω (hδ.over (.id i) hι) (𝟙 i) (𝟙 i) (𝟙 f)).over (.id i)
      (isEquivalence_end (isEquivalence_of_leftCell hι γ) (.id i) (.id f))⟩

end Monoidal

end RefinedNotions.SegalForm
