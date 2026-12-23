import Canon.Other.Proofs.Lemmas.Category.Center.DualCoend
import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.Semisimple
import Canon.Other.Proofs.Lemmas.Category.IndFiniteSemisimple.Compact
import Canon.Other.Proofs.Lemmas.Category.InternalEnd.Section
import Canon.Other.Proofs.Lemmas.Category.SeparableLift
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BalancedProduct.Existence
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BalancedProduct.Semisimple

/-!
# Separability of internal endomorphism algebras in characteristic zero

Over a field of characteristic zero the evaluations at the compact objects of the ind-completion
of a finite semisimple module category over a cocomplete multifusion category have sections
linear over the compact objects acting: a natural section is averaged by the invariant element of
the coend of pairings. So the internal endomorphism algebra of a compact generator is separable.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Theorem 2.6.7 and
Corollary 2.6.8.
-/

open CategoryTheory Limits MonoidalCategory
open scoped MonoidalLeftAction

namespace Canon

universe v u₁ u₂

attribute [local instance] Cardinal.fact_isRegular_aleph0

variable {k : Type v} [Field k]
  {A : Type u₁} [Category.{v} A] [Abelian A] [Linear k A] [MonoidalCategory A]
  [MonoidalPreadditive A] [MonoidalLinear k A] [IsIndMultifusionCategory k A]
  {N : Type u₂} [Category.{v} N] [Abelian N] [Linear k N] [IsIndFiniteSemisimple k N]
  [MonoidalLeftAction A N]
  (hNr : ∀ n : N, IsCocontinuousLinear k (MonoidalLeftAction.actionRight A n))
  (hNl : ∀ a : A, IsCocontinuousLinear k (MonoidalLeftAction.actionLeft N a))
  {g : N} {U : N ⥤ A} (adj : MonoidalLeftAction.actionRight A g ⊣ U)

namespace InternalEnd

omit [MonoidalPreadditive A] [MonoidalLinear k A] [IsIndMultifusionCategory k A] in
include hNr in
/-- Over a perfect field split evaluations have sections natural in compact objects. -/
theorem exists_natural_section [PerfectField k] (hU : IsCocontinuousLinear k U)
    (hsplit : ∀ n, ∃ s : n ⟶ U.obj n ⊙ₗ g, s ≫ ev adj n = 𝟙 n) :
    ∃ δ : ∀ n : N, IsFinitelyPresentable.{v} n → (n ⟶ U.obj n ⊙ₗ g),
      (∀ n hn, δ n hn ≫ ev adj n = 𝟙 n) ∧
        ∀ (n n' : N) (hn : IsFinitelyPresentable.{v} n) (hn' : IsFinitelyPresentable.{v} n')
          (u : n ⟶ n'), u ≫ δ n' hn' = δ n hn ≫ U.map u ⊵ₗ g := by
  let P := isCardinalPresentable N Cardinal.aleph0.{v}
  have : P.IsClosedUnderSubobjects := IsIndFiniteSemisimple.isClosedUnderSubobjects_compact k
  have : P.IsClosedUnderQuotients := IsIndFiniteSemisimple.isClosedUnderQuotients_compact k
  have : P.ContainsZero := IsIndFiniteSemisimple.containsZero_compact
  have : P.IsClosedUnderFiniteProducts :=
    IsIndFiniteSemisimple.isClosedUnderFiniteProducts_compact k
  have : IsSemisimpleCategory P.FullSubcategory :=
    IsIndFiniteSemisimple.isSemisimpleCategory_compact k
  have : ∀ X Y : P.FullSubcategory, Module.Finite k (X ⟶ Y) := fun X Y ↦
    have : IsFinitelyPresentable.{v} X.obj := X.property
    have : IsFinitelyPresentable.{v} Y.obj := Y.property
    have := IsIndFiniteSemisimple.finite_hom k X.obj Y.obj
    finite_hom_fullSubcategory _ k X Y
  have := hU.additive
  have := hU.linear
  have := (hNr g).additive
  have := (hNr g).linear
  let τ : (P.ι ⋙ U) ⋙ MonoidalLeftAction.actionRight A g ⟶ P.ι :=
    { app := fun n ↦ ev adj n.obj
      naturality := fun _ _ f ↦ map_ev adj f.hom }
  have : ∀ e, Epi (τ.app e) := fun e ↦ by
    obtain ⟨s, hs⟩ := hsplit e.obj
    exact epi_of_epi_fac hs
  obtain ⟨δ, hδ⟩ := exists_natTrans_lift (k := k) (G := P.ι)
    (fun e ↦ IsIndFiniteSemisimple.projective k _) τ (𝟙 _)
  refine ⟨fun n hn ↦ δ.app ⟨n, hn⟩, fun n hn ↦ NatTrans.congr_app hδ ⟨n, hn⟩,
    fun n n' hn hn' u ↦ δ.naturality (ObjectProperty.homMk u : (⟨n, hn⟩ : P.FullSubcategory) ⟶
      ⟨n', hn'⟩)⟩

section Average

variable {P : ObjectProperty A} (hP : ∀ X, P X → IsFinitelyPresentable.{v} X)

omit [IsIndFiniteSemisimple k N] in
include hNl hP in
lemma isFinitelyPresentable_compact_act (Q : P.FullSubcategory) (n : N)
    [IsFinitelyPresentable.{v} n] : IsFinitelyPresentable.{v} (Q.obj ⊙ₗ n) :=
  have : IsFinitelyPresentable.{v} Q.obj := hP _ Q.property
  isFinitelyPresentable_actionObj hNl Q.obj n

omit [MonoidalPreadditive A] [MonoidalLinear k A] [IsIndMultifusionCategory k A]
  [IsIndFiniteSemisimple k N] in
include hNr in
lemma additive_act (n : N) : (P.ι ⋙
    MonoidalLeftAction.actionRight A n).Additive :=
  have := (hNr n).additive
  inferInstance

variable [P.IsMonoidal]

/-- The evaluation of a pairing of compact objects, acting on an object. -/
def evalAct (Q X : P.FullSubcategory) [ExactPairing Q X] (n : N) : X.obj ⊙ₗ (Q.obj ⊙ₗ n) ⟶ n :=
  (αₗ X.obj Q.obj n).inv ≫ (ε_ Q X).hom ⊵ₗ n ≫ (λₗ n).hom

omit [Abelian A] [MonoidalPreadditive A] [Abelian N] in
lemma evalAct_slide (c c' Q X : P.FullSubcategory) [ExactPairing c c'] [ExactPairing Q X] (n : N) :
    X.obj ⊴ₗ (αₗ Q.obj c.obj n).inv ≫
        ((λ_ X).inv ≫ η_ c c' ▷ X ≫ (α_ c c' X).hom).hom ⊵ₗ ((Q ⊗ c).obj ⊙ₗ n) ≫
          (αₗ c.obj (c' ⊗ X).obj ((Q ⊗ c).obj ⊙ₗ n)).hom ≫
            c.obj ⊴ₗ evalAct (Q ⊗ c) (c' ⊗ X) n = evalAct Q X (c.obj ⊙ₗ n) := by
  have hz : ((λ_ X).inv ≫ η_ c c' ▷ X ≫ (α_ c c' X).hom) ▷ (Q ⊗ c) ≫ (α_ _ _ _).hom ≫
      c ◁ ε_ (Q ⊗ c) (c' ⊗ X) ≫ (ρ_ c).hom = (α_ X Q c).inv ≫ ε_ Q X ▷ c ≫ (λ_ c).hom := by
    calc _ = 𝟙 _ ⊗≫ (η_ c c' ▷ ((X ⊗ Q) ⊗ c) ≫ (c ⊗ c') ◁ (ε_ Q X ▷ c)) ⊗≫ c ◁ ε_ c c' ⊗≫
          𝟙 _ := by
          rw [ExactPairing.tensor_evaluation]; monoidal
      _ = 𝟙 _ ⊗≫ ε_ Q X ▷ c ⊗≫ (η_ c c' ▷ c ⊗≫ c ◁ ε_ c c') ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; monoidal
      _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal
  let V : X.obj ⟶ c.obj ⊗ (c'.obj ⊗ X.obj) := ((λ_ X).inv ≫ η_ c c' ▷ X ≫ (α_ c c' X).hom).hom
  let e : X.obj ⊗ Q.obj ⟶ 𝟙_ A := (ε_ Q X).hom
  let e' : (c'.obj ⊗ X.obj) ⊗ (Q.obj ⊗ c.obj) ⟶ 𝟙_ A := (ε_ (Q ⊗ c) (c' ⊗ X)).hom
  have hz' : V ▷ (Q.obj ⊗ c.obj) ≫ (α_ _ _ _).hom ≫ c.obj ◁ e' ≫ (ρ_ c.obj).hom =
      (α_ X.obj Q.obj c.obj).inv ≫ e ▷ c.obj ≫ (λ_ c.obj).hom :=
    congrArg (·.hom) hz
  change X.obj ⊴ₗ (αₗ Q.obj c.obj n).inv ≫ V ⊵ₗ ((Q.obj ⊗ c.obj) ⊙ₗ n) ≫
      (αₗ c.obj (c'.obj ⊗ X.obj) ((Q.obj ⊗ c.obj) ⊙ₗ n)).hom ≫
        c.obj ⊴ₗ ((αₗ (c'.obj ⊗ X.obj) (Q.obj ⊗ c.obj) n).inv ≫ e' ⊵ₗ n ≫ (λₗ n).hom) =
    (αₗ X.obj Q.obj (c.obj ⊙ₗ n)).inv ≫ e ⊵ₗ (c.obj ⊙ₗ n) ≫ (λₗ (c.obj ⊙ₗ n)).hom
  have h₁ : (αₗ c.obj (c'.obj ⊗ X.obj) ((Q.obj ⊗ c.obj) ⊙ₗ n)).hom ≫
      c.obj ⊴ₗ (αₗ (c'.obj ⊗ X.obj) (Q.obj ⊗ c.obj) n).inv =
      (αₗ (c.obj ⊗ (c'.obj ⊗ X.obj)) (Q.obj ⊗ c.obj) n).inv ≫
        (α_ c.obj (c'.obj ⊗ X.obj) (Q.obj ⊗ c.obj)).hom ⊵ₗ n ≫ (αₗ c.obj _ n).hom := by
    rw [← cancel_mono (c.obj ⊴ₗ (αₗ (c'.obj ⊗ X.obj) (Q.obj ⊗ c.obj) n).hom)]
    simp
  have h₂ : V ⊵ₗ ((Q.obj ⊗ c.obj) ⊙ₗ n) ≫
      (αₗ (c.obj ⊗ (c'.obj ⊗ X.obj)) (Q.obj ⊗ c.obj) n).inv =
      (αₗ X.obj (Q.obj ⊗ c.obj) n).inv ≫ (V ▷ (Q.obj ⊗ c.obj)) ⊵ₗ n := by simp
  have h₃ : (αₗ c.obj ((c'.obj ⊗ X.obj) ⊗ Q.obj ⊗ c.obj) n).hom ≫ c.obj ⊴ₗ (e' ⊵ₗ n) =
      (c.obj ◁ e') ⊵ₗ n ≫ (αₗ c.obj (𝟙_ A) n).hom := by simp
  have h₄ : (αₗ c.obj (𝟙_ A) n).hom ≫ c.obj ⊴ₗ (λₗ n).hom = (ρ_ c.obj).hom ⊵ₗ n := by simp
  have h₅ : X.obj ⊴ₗ (αₗ Q.obj c.obj n).inv ≫ (αₗ X.obj (Q.obj ⊗ c.obj) n).inv ≫
      (α_ X.obj Q.obj c.obj).inv ⊵ₗ n =
      (αₗ X.obj Q.obj (c.obj ⊙ₗ n)).inv ≫ (αₗ (X.obj ⊗ Q.obj) c.obj n).inv := by
    rw [← cancel_mono ((αₗ (X.obj ⊗ Q.obj) c.obj n).hom ≫ (αₗ X.obj Q.obj (c.obj ⊙ₗ n)).hom)]
    conv_lhs => rw [← MonoidalLeftAction.associator_actionHom X.obj Q.obj c.obj n]
    simp [-MonoidalLeftAction.associator_actionHom]
  simp only [MonoidalLeftAction.actionHomRight_comp]
  rw [reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h₃, h₄,
    ← MonoidalLeftAction.comp_actionHomLeft, ← MonoidalLeftAction.comp_actionHomLeft,
    ← MonoidalLeftAction.comp_actionHomLeft, hz',
    MonoidalLeftAction.comp_actionHomLeft, MonoidalLeftAction.comp_actionHomLeft,
    reassoc_of% h₅]
  simp [MonoidalLeftAction.actionHomLeft_action]

variable [P.IsClosedUnderSubobjects] [P.IsClosedUnderQuotients] [P.ContainsZero]
  [P.IsClosedUnderFiniteProducts] [RigidCategory P.FullSubcategory]
  [IsMultifusionCategory k P.FullSubcategory] [HasFiniteBiproducts P.FullSubcategory]
  (δ : ∀ n : N, IsFinitelyPresentable.{v} n → (n ⟶ U.obj n ⊙ₗ g))
  (hδ : ∀ (n n' : N) (hn : IsFinitelyPresentable.{v} n) (hn' : IsFinitelyPresentable.{v} n')
    (u : n ⟶ n'), u ≫ δ n' hn' = δ n hn ≫ U.map u ⊵ₗ g)

/-- The dinatural family that averages the section `δ` over pairings. -/
noncomputable def family (n : N) [IsFinitelyPresentable.{v} n] :
    Dinatural (P.ι ⋙
      MonoidalLeftAction.actionRight A n) (U.obj n ⊙ₗ g) where
  app Q X _ := (αₗ X.obj Q.obj n).hom ≫
    liftAlong adj (δ _ (isFinitelyPresentable_compact_act hNl hP Q n)) (evalAct Q X n)
  dinatural {P X Q Y} _ _ {f h} hfh := by
    have hfh' : X.obj ◁ h.hom ≫ (ε_ P X).hom = f.hom ▷ Q.obj ≫ (ε_ Q Y).hom :=
      congrArg (·.hom) hfh
    change (X.obj ◁ h.hom) ⊵ₗ n ≫ (αₗ X.obj P.obj n).hom ≫ liftAlong adj _ (evalAct P X n) =
      (f.hom ▷ Q.obj) ⊵ₗ n ≫ (αₗ Y.obj Q.obj n).hom ≫ liftAlong adj _ (evalAct Q Y n)
    rw [MonoidalLeftAction.whiskerLeft_actionHomLeft,
      MonoidalLeftAction.whiskerRight_actionHomLeft]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [actionHomRight_comp_liftAlong adj _
        (hδ _ _ (isFinitelyPresentable_compact_act hNl hP Q n)
          (isFinitelyPresentable_compact_act hNl hP P n) (h.hom ⊵ₗ n)),
      actionHomLeft_comp_liftAlong adj]
    congr 2
    have h₁ : X.obj ⊴ₗ h.hom ⊵ₗ n ≫ (αₗ X.obj P.obj n).inv =
        (αₗ X.obj Q.obj n).inv ≫ (X.obj ◁ h.hom) ⊵ₗ n := by simp
    have h₂ : f.hom ⊵ₗ (Q.obj ⊙ₗ n) ≫ (αₗ Y.obj Q.obj n).inv =
        (αₗ X.obj Q.obj n).inv ≫ (f.hom ▷ Q.obj) ⊵ₗ n := by simp
    rw [evalAct, evalAct, reassoc_of% h₁, reassoc_of% h₂,
      ← MonoidalLeftAction.comp_actionHomLeft_assoc, hfh',
      MonoidalLeftAction.comp_actionHomLeft_assoc]

variable (G : P.FullSubcategory)
  (hG : ∀ X : P.FullSubcategory, ∃ (m : ℕ) (p : Fin m → (X ⟶ G)) (s : Fin m → (G ⟶ X)),
    ∑ a, p a ≫ s a = 𝟙 X)

omit [IsIndMultifusionCategory k A] [IsIndFiniteSemisimple k N]
  [HasFiniteBiproducts P.FullSubcategory] in
include hNr in
lemma preservesFiniteColimits_act (n : N) :
    PreservesFiniteColimits (P.ι ⋙
      MonoidalLeftAction.actionRight A n) :=
  have := additive_act (P := P) hNr n
  have : IsSemisimpleCategory P.FullSubcategory := IsMultifusionCategory.toIsSemisimpleCategory k
  preservesFiniteColimits_of_forall_projective projective_of_isSemisimpleCategory _

/-- The average of `δ`, as a morphism out of the coend acting on an object. -/
noncomputable def average (n : N) [IsFinitelyPresentable.{v} n] :
    (DualCoend.obj k G).obj ⊙ₗ n ⟶ U.obj n ⊙ₗ g :=
  have := additive_act (P := P) hNr n
  have := preservesFiniteColimits_act (P := P) hNr n
  DualCoend.desc k G (family hNl adj hP δ hδ n)

omit [IsIndFiniteSemisimple k N] in
lemma ι_average (n : N) [IsFinitelyPresentable.{v} n] (Q X : P.FullSubcategory) [ExactPairing Q X] :
    (DualCoend.ι k G hG Q X).hom ⊵ₗ n ≫ average hNr hNl adj hP δ hδ G n =
      (αₗ X.obj Q.obj n).hom ≫
        liftAlong adj (δ _ (isFinitelyPresentable_compact_act hNl hP Q n)) (evalAct Q X n) :=
  have := additive_act (P := P) hNr n
  have := preservesFiniteColimits_act (P := P) hNr n
  DualCoend.ι_desc k G hG (family hNl adj hP δ hδ n) Q X

omit [IsIndMultifusionCategory k A] [IsIndFiniteSemisimple k N] in
include hNr hG in
lemma hom_ext (n : N) {Z : N} {a b : (DualCoend.obj k G).obj ⊙ₗ n ⟶ Z}
    (h : ∀ (Q X : P.FullSubcategory) [ExactPairing Q X],
      (DualCoend.ι k G hG Q X).hom ⊵ₗ n ≫ a = (DualCoend.ι k G hG Q X).hom ⊵ₗ n ≫ b) : a = b :=
  have := additive_act (P := P) hNr n
  have := preservesFiniteColimits_act (P := P) hNr n
  DualCoend.hom_ext k G hG (F := P.ι ⋙
    MonoidalLeftAction.actionRight A n) h

omit [IsIndFiniteSemisimple k N] in
include hG in
lemma average_ev (hδev : ∀ n hn, δ n hn ≫ ev adj n = 𝟙 n) (n : N)
    [IsFinitelyPresentable.{v} n] : average hNr hNl adj hP δ hδ G n ≫ ev adj n =
      (DualCoend.counit k G).hom ⊵ₗ n ≫ (λₗ n).hom := by
  refine hom_ext hNr G hG n fun Q X _ ↦ ?_
  rw [reassoc_of% (ι_average hNr hNl adj hP δ hδ G hG n Q X), liftAlong_ev adj _ (hδev _ _),
    evalAct,
    Iso.hom_inv_id_assoc, ← MonoidalLeftAction.comp_actionHomLeft_assoc]
  exact congrArg (· ⊵ₗ n ≫ (λₗ n).hom)
    (congrArg (·.hom) (DualCoend.ι_counit k G hG Q X)).symm

omit [IsIndFiniteSemisimple k N] in
include hG in
lemma average_naturality {n n' : N} [IsFinitelyPresentable.{v} n]
    [IsFinitelyPresentable.{v} n'] (u : n ⟶ n') :
    (DualCoend.obj k G).obj ⊴ₗ u ≫ average hNr hNl adj hP δ hδ G n' =
      average hNr hNl adj hP δ hδ G n ≫ U.map u ⊵ₗ g := by
  refine hom_ext hNr G hG n fun Q X _ ↦ ?_
  rw [← MonoidalLeftAction.action_exchange_assoc, ι_average hNr hNl adj hP δ hδ G hG n' Q X,
    reassoc_of% (ι_average hNr hNl adj hP δ hδ G hG n Q X), liftAlong_map]
  have h₁ : (X ⊗ Q).obj ⊴ₗ u ≫ (αₗ X.obj Q.obj n').hom =
      (αₗ X.obj Q.obj n).hom ≫ X.obj ⊴ₗ (Q.obj ⊴ₗ u) := by
    change (X.obj ⊗ Q.obj) ⊴ₗ u ≫ (αₗ X.obj Q.obj n').hom = _
    simp
  rw [reassoc_of% h₁, actionHomRight_comp_liftAlong adj _
    (hδ _ _ (isFinitelyPresentable_compact_act hNl hP Q n)
      (isFinitelyPresentable_compact_act hNl hP Q n') (Q.obj ⊴ₗ u))]
  congr 2
  let e : X.obj ⊗ Q.obj ⟶ 𝟙_ A := (ε_ Q X).hom
  change X.obj ⊴ₗ (Q.obj ⊴ₗ u) ≫ (αₗ X.obj Q.obj n').inv ≫ e ⊵ₗ n' ≫ (λₗ n').hom =
    ((αₗ X.obj Q.obj n).inv ≫ e ⊵ₗ n ≫ (λₗ n).hom) ≫ u
  have h₂ : X.obj ⊴ₗ (Q.obj ⊴ₗ u) ≫ (αₗ X.obj Q.obj n').inv =
      (αₗ X.obj Q.obj n).inv ≫ (X.obj ⊗ Q.obj) ⊴ₗ u := by simp
  rw [reassoc_of% h₂, MonoidalLeftAction.action_exchange_assoc]
  simp

variable [∀ c : P.FullSubcategory, PreservesFiniteColimits (tensorRight c)]

omit [IsIndFiniteSemisimple k N] in
include hG in
/-- The average is compatible with sliding past a compact object. -/
lemma average_braiding (c : P.FullSubcategory) (n : N) [IsFinitelyPresentable.{v} n]
    [IsFinitelyPresentable.{v} (c.obj ⊙ₗ n)] :
    (DualCoend.braiding k G hG c).hom ⊵ₗ n ≫ (αₗ c.obj (DualCoend.obj k G).obj n).hom ≫
        c.obj ⊴ₗ average hNr hNl adj hP δ hδ G n ≫ (αₗ c.obj (U.obj n) g).inv ≫
          tau adj c.obj n ⊵ₗ g =
      (αₗ (DualCoend.obj k G).obj c.obj n).hom ≫
        average hNr hNl adj hP δ hδ G (c.obj ⊙ₗ n) := by
  have := additive_act (P := P) hNr n
  have := preservesFiniteColimits_act (P := P) hNr n
  have : PreservesFiniteColimits
      (tensorRight c ⋙ P.ι ⋙ MonoidalLeftAction.actionRight A n) :=
    comp_preservesFiniteColimits _ _
  refine DualCoend.hom_ext k G hG
    (F := tensorRight c ⋙ P.ι ⋙ MonoidalLeftAction.actionRight A n) fun Q X _ ↦ ?_
  let o := (DualCoend.obj k G).obj
  let c' : P.FullSubcategory := cᘁ
  let ι₀ : X.obj ⊗ Q.obj ⟶ o := (DualCoend.ι k G hG Q X).hom
  let ι₁ : (c'.obj ⊗ X.obj) ⊗ (Q.obj ⊗ c.obj) ⟶ o :=
    (DualCoend.ι k G hG (Q ⊗ c) (c' ⊗ X)).hom
  let β : o ⊗ c.obj ⟶ c.obj ⊗ o := (DualCoend.braiding k G hG c).hom
  let V : X.obj ⟶ c.obj ⊗ (c'.obj ⊗ X.obj) := ((λ_ X).inv ≫ η_ c c' ▷ X ≫ (α_ c c' X).hom).hom
  have hV : ι₀ ▷ c.obj ≫ β = (α_ X.obj Q.obj c.obj).hom ≫ V ▷ (Q.obj ⊗ c.obj) ≫
      (α_ c.obj (c'.obj ⊗ X.obj) (Q.obj ⊗ c.obj)).hom ≫ c.obj ◁ ι₁ := by
    refine congrArg (·.hom) (a₁ := DualCoend.ι k G hG Q X ▷ c ≫ DualCoend.braiding k G hG c)
      (a₂ := (α_ X Q c).hom ≫ ((λ_ X).inv ≫ η_ c c' ▷ X ≫ (α_ c c' X).hom) ▷ (Q ⊗ c) ≫
        (α_ _ _ _).hom ≫ c ◁ DualCoend.ι k G hG (Q ⊗ c) (c' ⊗ X)) ?_
    rw [DualCoend.ι_braiding k G hG c c' Q X]
    dsimp only [DualCoend.slide]
    monoidal
  change (ι₀ ▷ c.obj) ⊵ₗ n ≫ β ⊵ₗ n ≫ (αₗ c.obj o n).hom ≫
      c.obj ⊴ₗ average hNr hNl adj hP δ hδ G n ≫ (αₗ c.obj (U.obj n) g).inv ≫
        tau adj c.obj n ⊵ₗ g =
    (ι₀ ▷ c.obj) ⊵ₗ n ≫ (αₗ o c.obj n).hom ≫ average hNr hNl adj hP δ hδ G (c.obj ⊙ₗ n)
  have hR : (ι₀ ▷ c.obj) ⊵ₗ n ≫ (αₗ o c.obj n).hom =
      (αₗ (X.obj ⊗ Q.obj) c.obj n).hom ≫ ι₀ ⊵ₗ (c.obj ⊙ₗ n) := by simp
  have hav : ι₀ ⊵ₗ (c.obj ⊙ₗ n) ≫ average hNr hNl adj hP δ hδ G (c.obj ⊙ₗ n) =
      (αₗ X.obj Q.obj (c.obj ⊙ₗ n)).hom ≫ liftAlong adj
        (δ _ (isFinitelyPresentable_compact_act hNl hP Q (c.obj ⊙ₗ n)))
        (evalAct Q X (c.obj ⊙ₗ n)) :=
    ι_average hNr hNl adj hP δ hδ G hG _ Q X
  have hav' : c.obj ⊴ₗ (ι₁ ⊵ₗ n) ≫ c.obj ⊴ₗ average hNr hNl adj hP δ hδ G n =
      c.obj ⊴ₗ (αₗ (c'.obj ⊗ X.obj) (Q.obj ⊗ c.obj) n).hom ≫ c.obj ⊴ₗ liftAlong adj
        (δ _ (isFinitelyPresentable_compact_act hNl hP (Q ⊗ c) n))
        (evalAct (Q ⊗ c) (c' ⊗ X) n) :=
    (MonoidalLeftAction.actionHomRight_comp _ _ _).symm.trans
      ((congrArg _ (ι_average hNr hNl adj hP δ hδ G hG n (Q ⊗ c) (c' ⊗ X))).trans
        (MonoidalLeftAction.actionHomRight_comp _ _ _))
  rw [← MonoidalLeftAction.comp_actionHomLeft_assoc, hV, reassoc_of% hR, hav]
  have h₁ : (c.obj ◁ ι₁) ⊵ₗ n ≫ (αₗ c.obj o n).hom =
      (αₗ c.obj _ n).hom ≫ c.obj ⊴ₗ (ι₁ ⊵ₗ n) := by simp
  have h₂ : (V ▷ (Q.obj ⊗ c.obj)) ⊵ₗ n ≫
      (αₗ (c.obj ⊗ (c'.obj ⊗ X.obj)) (Q.obj ⊗ c.obj) n).hom =
      (αₗ X.obj (Q.obj ⊗ c.obj) n).hom ≫ V ⊵ₗ ((Q.obj ⊗ c.obj) ⊙ₗ n) := by simp
  have h₃ : (α_ X.obj Q.obj c.obj).hom ⊵ₗ n ≫ (αₗ X.obj (Q.obj ⊗ c.obj) n).hom =
      (αₗ (X.obj ⊗ Q.obj) c.obj n).hom ≫ (αₗ X.obj Q.obj (c.obj ⊙ₗ n)).hom ≫
        X.obj ⊴ₗ (αₗ Q.obj c.obj n).inv := by
    rw [← MonoidalLeftAction.associator_actionHom_assoc]
    simp
  have hc : IsFinitelyPresentable.{v} (Q.obj ⊙ₗ (c.obj ⊙ₗ n)) :=
    isFinitelyPresentable_compact_act hNl hP Q (c.obj ⊙ₗ n)
  simp only [MonoidalLeftAction.comp_actionHomLeft, Category.assoc]
  rw [reassoc_of% h₁, reassoc_of% hav', actionHomRight_liftAlong adj]
  refine Eq.trans (b := (α_ X.obj Q.obj c.obj).hom ⊵ₗ n ≫ (V ▷ (Q.obj ⊗ c.obj)) ⊵ₗ n ≫
    (αₗ (c.obj ⊗ (c'.obj ⊗ X.obj)) (Q.obj ⊗ c.obj) n).hom ≫ liftAlong adj
      (δ _ (isFinitelyPresentable_compact_act hNl hP (Q ⊗ c) n))
      ((αₗ c.obj (c'.obj ⊗ X.obj) ((Q.obj ⊗ c.obj) ⊙ₗ n)).hom ≫
        c.obj ⊴ₗ evalAct (Q ⊗ c) (c' ⊗ X) n)) ?_ ?_
  · refine congrArg _ (congrArg _ ?_)
    rw [MonoidalLeftAction.associator_actionHom_assoc, Iso.hom_inv_id_assoc]
  rw [reassoc_of% h₂, reassoc_of% h₃]
  refine congrArg _ (congrArg _ ?_)
  rw [actionHomLeft_comp_liftAlong adj, actionHomRight_comp_liftAlong adj _
    (hδ (Q.obj ⊙ₗ (c.obj ⊙ₗ n)) ((Q.obj ⊗ c.obj) ⊙ₗ n) hc
      (isFinitelyPresentable_compact_act hNl hP (Q ⊗ c) n) (αₗ Q.obj c.obj n).inv)]
  exact congrArg _ (evalAct_slide c c' Q X n)

omit [IsIndFiniteSemisimple k N] in
include hNr hG hδ in
/-- Averaging by an invariant element gives sections natural and linear in compact objects. -/
theorem exists_linear_section_of_invariant (hδev : ∀ n hn, δ n hn ≫ ev adj n = 𝟙 n)
    (i : 𝟙_ P.FullSubcategory ⟶ DualCoend.obj k G) (hi : i ≫ DualCoend.counit k G = 𝟙 _)
    (hic : ∀ c : P.FullSubcategory, i ▷ c ≫ DualCoend.braiding k G hG c =
      (λ_ c).hom ≫ (ρ_ c).inv ≫ c ◁ i) (hNl : ∀ a : A,
        IsCocontinuousLinear k (MonoidalLeftAction.actionLeft N a))
    (hP' : ∀ X, IsFinitelyPresentable.{v} X → P X) (hPc : ∀ X, P X → IsFinitelyPresentable.{v} X) :
    ∃ σ : ∀ n : N, IsFinitelyPresentable.{v} n → (n ⟶ U.obj n ⊙ₗ g),
      (∀ n hn, σ n hn ≫ ev adj n = 𝟙 n) ∧
      (∀ (n n' : N) (hn : IsFinitelyPresentable.{v} n) (hn' : IsFinitelyPresentable.{v} n')
        (u : n ⟶ n'), u ≫ σ n' hn' = σ n hn ≫ U.map u ⊵ₗ g) ∧
      ∀ (c : A) (_ : IsFinitelyPresentable.{v} c) (n : N) (hn : IsFinitelyPresentable.{v} n)
        (hcn : IsFinitelyPresentable.{v} (c ⊙ₗ n)),
        σ (c ⊙ₗ n) hcn = c ⊴ₗ σ n hn ≫ (αₗ c (U.obj n) g).inv ≫ tau adj c n ⊵ₗ g := by
  let i₀ : 𝟙_ A ⟶ (DualCoend.obj k G).obj := i.hom
  refine ⟨fun n hn ↦ have := hn; (λₗ n).inv ≫ i₀ ⊵ₗ n ≫ average hNr hNl adj hPc δ hδ G n,
    fun n hn ↦ ?_, fun n n' hn hn' u ↦ ?_, fun c hc n hn hcn ↦ ?_⟩
  · have hi₀ : i₀ ≫ (DualCoend.counit k G).hom = 𝟙 (𝟙_ A) := congrArg (·.hom) hi
    simp only [Category.assoc]
    rw [average_ev hNr hNl adj hPc δ hδ G hG hδev n,
      ← MonoidalLeftAction.comp_actionHomLeft_assoc]
    rw [show i₀ ≫ (DualCoend.counit k G).hom = 𝟙 (𝟙_ A) from hi₀,
      MonoidalLeftAction.id_actionHomLeft, Category.id_comp, Iso.inv_hom_id]
  · simp only [Category.assoc]
    rw [← MonoidalLeftAction.actionUnitIso_inv_naturality_assoc,
      MonoidalLeftAction.action_exchange_assoc,
      average_naturality hNr hNl adj hPc δ hδ G hG u]
  · let c₀ : P.FullSubcategory := ⟨c, hP' c hc⟩
    let β : (DualCoend.obj k G).obj ⊗ c ⟶ c ⊗ (DualCoend.obj k G).obj :=
      (DualCoend.braiding k G hG c₀).hom
    have hβ : i₀ ▷ c ≫ β = (λ_ c).hom ≫ (ρ_ c).inv ≫ c ◁ i₀ := congrArg (·.hom) (hic c₀)
    have hav : average hNr hNl adj hPc δ hδ G (c ⊙ₗ n) =
        (αₗ (DualCoend.obj k G).obj c n).inv ≫ β ⊵ₗ n ≫ (αₗ c (DualCoend.obj k G).obj n).hom ≫
          c ⊴ₗ average hNr hNl adj hPc δ hδ G n ≫ (αₗ c (U.obj n) g).inv ≫
            tau adj c n ⊵ₗ g :=
      (Iso.eq_inv_comp _).2 (average_braiding hNr hNl adj hPc δ hδ G hG c₀ n).symm
    have h₁ : (λₗ (c ⊙ₗ n)).inv ≫ i₀ ⊵ₗ (c ⊙ₗ n) ≫ (αₗ (DualCoend.obj k G).obj c n).inv =
        ((λ_ c).inv ≫ i₀ ▷ c) ⊵ₗ n := by
      rw [← cancel_epi ((λ_ c).hom ⊵ₗ n), ← MonoidalLeftAction.comp_actionHomLeft,
        Iso.hom_inv_id_assoc]
      simp
    have h₂ : ((ρ_ c).inv ≫ c ◁ i₀) ⊵ₗ n ≫ (αₗ c (DualCoend.obj k G).obj n).hom =
        c ⊴ₗ ((λₗ n).inv ≫ i₀ ⊵ₗ n) := by
      rw [← cancel_epi ((ρ_ c).hom ⊵ₗ n), ← MonoidalLeftAction.comp_actionHomLeft_assoc,
        Iso.hom_inv_id_assoc, MonoidalLeftAction.rightUnitor_actionHom]
      simp
    simp only [hav]
    rw [reassoc_of% h₁, ← MonoidalLeftAction.comp_actionHomLeft_assoc, Category.assoc, hβ,
      Iso.inv_hom_id_assoc, reassoc_of% h₂]
    simp

end Average

include hNr hNl in
/-- In characteristic zero the evaluations at compact objects have sections natural and linear in
compact objects. -/
theorem exists_linear_section [CharZero k] (hU : IsCocontinuousLinear k U)
    (hsplit : ∀ n, ∃ s : n ⟶ U.obj n ⊙ₗ g, s ≫ ev adj n = 𝟙 n) :
    ∃ σ : ∀ n : N, IsFinitelyPresentable.{v} n → (n ⟶ U.obj n ⊙ₗ g),
      (∀ n hn, σ n hn ≫ ev adj n = 𝟙 n) ∧
      (∀ (n n' : N) (hn : IsFinitelyPresentable.{v} n) (hn' : IsFinitelyPresentable.{v} n')
        (u : n ⟶ n'), u ≫ σ n' hn' = σ n hn ≫ U.map u ⊵ₗ g) ∧
      ∀ (c : A) (_ : IsFinitelyPresentable.{v} c) (n : N) (hn : IsFinitelyPresentable.{v} n)
        (hcn : IsFinitelyPresentable.{v} (c ⊙ₗ n)),
        σ (c ⊙ₗ n) hcn = c ⊴ₗ σ n hn ≫ (αₗ c (U.obj n) g).inv ≫ tau adj c n ⊵ₗ g := by
  let P := isCardinalPresentable A Cardinal.aleph0.{v}
  have : P.IsClosedUnderSubobjects := IsIndFiniteSemisimple.isClosedUnderSubobjects_compact k
  have : P.IsClosedUnderQuotients := IsIndFiniteSemisimple.isClosedUnderQuotients_compact k
  have : P.ContainsZero := IsIndFiniteSemisimple.containsZero_compact
  have : P.IsClosedUnderFiniteProducts :=
    IsIndFiniteSemisimple.isClosedUnderFiniteProducts_compact k
  have : P.IsMonoidal := IsIndMultifusionCategory.isMonoidal_compact k
  obtain ⟨_⟩ := IsIndMultifusionCategory.nonempty_rigidCategory_compact k (C := A)
  have : IsMultifusionCategory k P.FullSubcategory :=
    IsIndMultifusionCategory.isMultifusionCategory_compact k
  have := Abelian.hasFiniteBiproducts (C := P.FullSubcategory)
  have : IsSemisimpleCategory P.FullSubcategory := IsMultifusionCategory.toIsSemisimpleCategory k
  have : Finite (SimpleClass P.FullSubcategory) :=
    IsMultifusionCategory.finite_simpleClass (k := k)
  have : ∀ c : P.FullSubcategory, PreservesFiniteColimits (tensorRight c) := fun c ↦
    preservesFiniteColimits_of_forall_projective projective_of_isSemisimpleCategory _
  let G : P.FullSubcategory := ⨁ fun s : SimpleClass P.FullSubcategory ↦ s.rep
  have hG : ∀ X : P.FullSubcategory, ∃ (m : ℕ) (p : Fin m → (X ⟶ G)) (s : Fin m → (G ⟶ X)),
      ∑ a, p a ≫ s a = 𝟙 X := fun X ↦ by
    obtain ⟨m, f, p, s, hf, -, htot⟩ :=
      (IsSemisimpleCategory.isSemisimpleObject X).exists_total
    have a : ∀ b, Nonempty ((@SimpleClass.mk _ _ _ (f b) (hf b)).rep ≅ f b) := fun b ↦
      @SimpleClass.rep_mk _ _ _ (f b) (hf b)
    refine ⟨m, fun b ↦ p b ≫ (a b).some.inv ≫
        biproduct.ι (fun t : SimpleClass P.FullSubcategory ↦ t.rep) _,
      fun b ↦ biproduct.π (fun t : SimpleClass P.FullSubcategory ↦ t.rep) _ ≫
        (a b).some.hom ≫ s b, ?_⟩
    simpa using htot
  obtain ⟨i, hi, hic⟩ := DualCoend.exists_invariant (k := k) G hG
  obtain ⟨δ, hδev, hδ⟩ := exists_natural_section hNr adj hU hsplit
  exact exists_linear_section_of_invariant hNr adj δ hδ G hG hδev i hi hic hNl (fun _ h ↦ h)
    fun _ h ↦ h

include hNr hNl in
/-- In characteristic zero the internal endomorphism algebra of a compact object with split
evaluations has a section of its multiplication that is a map of bimodules. -/
theorem exists_bimodule_section [CharZero k] (hU : IsCocontinuousLinear k U)
    (hUc : IsCompactPreserving U) [hg : IsFinitelyPresentable.{v} g]
    [∀ c n, IsIso (tau adj c n)]
    (hsplit : ∀ n, ∃ s : n ⟶ U.obj n ⊙ₗ g, s ≫ ev adj n = 𝟙 n) :
    ∃ s : U.obj g ⟶ U.obj g ⊗ U.obj g,
      act adj g ≫ s = U.obj g ◁ s ≫ (α_ _ _ _).inv ≫ act adj g ▷ U.obj g ∧
      act adj g ≫ s = s ▷ U.obj g ≫ (α_ _ _ _).hom ≫ U.obj g ◁ act adj g ∧
      s ≫ act adj g = 𝟙 _ := by
  obtain ⟨σ, hev, hnat, hlin⟩ := exists_linear_section hNr hNl adj hU hsplit
  have hUg : IsFinitelyPresentable.{v} (U.obj g) := hUc g hg
  have hUgg := isFinitelyPresentable_actionObj hNl (U.obj g) g
  refine ⟨comulOfSection adj (σ g hg), act_comulOfSection_left adj ?_,
    act_comulOfSection_right adj, comulOfSection_act adj (hev g hg)⟩
  rw [hnat _ _ hUgg hg (ev adj g), hlin _ hUg g hg hUgg]
  simp [act]

end InternalEnd

include hNr hNl in
/-- Over a field of characteristic zero, the balanced Deligne–Kelly product over a cocomplete
multifusion category of two ind-completions of finite semisimple categories exists and is again
one. -/
theorem exists_isBalancedDeligneKellyProduct_isIndFiniteSemisimple [CharZero k] {M : Type u₂}
    [Category.{v} M] [Abelian M] [Linear k M] [IsIndFiniteSemisimple k M]
    [MonoidalRightAction A M]
    (hMr : ∀ a : A, IsCocontinuousLinear k (MonoidalRightAction.actionRight M a))
    (hMl : ∀ m, IsCocontinuousLinear k (MonoidalRightAction.actionLeft A m : A ⥤ M)) :
    ∃ (P : Type (max u₂ v)) (_ : Category.{v} P) (_ : Abelian P) (_ : Linear k P)
      (B : BalancedFunctor k A M N P),
      B.IsBalancedDeligneKellyProduct ∧ IsIndFiniteSemisimple k P := by
  obtain ⟨g, U, adj, ⟨hg, hUc⟩, hU, _, hsplit⟩ := exists_splitGenerator hNr hNl
  obtain ⟨s, hl, hr, hs⟩ := InternalEnd.exists_bimodule_section hNr hNl adj hU hUc hsplit
  have := IsIndFiniteSemisimple.isLocallyPresentable k (M := M)
  have := (InternalEnd.monad_isCocontinuousLinear adj M hMr).additive
  have := (InternalEnd.monad_isCocontinuousLinear adj M hMr).linear
  have := hUc g hg
  let _ := InternalEnd.algebraLinear k (InternalEnd.monad adj M)
  obtain ⟨h, hP⟩ := InternalEnd.exists_isIndFiniteSemisimple_algebra hMr adj hl hr hs
  exact ⟨_, _, h.abelian, _, _,
    InternalEnd.isBalancedDeligneKellyProduct adj hMr hMl hU hsplit, hP⟩

end Canon
