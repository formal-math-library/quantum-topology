/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.InfinityCat.CatTransfer.Uniqueness
import Canon.Lemmas.InfinityCat.ModuleCategory.FoldColimits
import Canon.Lemmas.InfinityCat.OperadicColimitFunctors.Proofs.UniversalTransport
import Canon.Lemmas.InfinityCat.PrLExchange.FamilyAdjoints
import Canon.Lemmas.InfinityCat.PrLExchange.UniversalGeneration
import Canon.Lemmas.InfinityCat.PrLExchange.UniversalSquares
import Canon.Lemmas.Supplements.AlgebrasUnder.Presentable
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.WordProducts

/-!
# Tensor products of left adjoints are natural

Let the entries of an arrow between families of presentable infinity-categories have right adjoints
that keep small colimits.  Then so has the functor between the tensor products, and it is natural in
the entries where the arrow is invertible: the square of tensor products is right adjointable.

## Main definitions and results

* `Supplements.PrLModel.HasAdjointAt`: the entry of an arrow has a good right adjoint.
* `Supplements.PrLModel.isRightAdjointableAlong_tensor`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open FoundationalLemmas.PrL (preservesSmallColimits_iff_of_areNaturallyEquivalent)

noncomputable section

/-- A triangle in a larger universe. -/
def SSet.Edge.CompStruct.ulift {K : SSet.{u}} {x y z : K _⦋0⦌} {e : Edge x y} {f : Edge y z}
    {g : Edge x z} (s : Edge.CompStruct e f g) :
    Edge.CompStruct (Edge.ulift.{w} e) (Edge.ulift.{w} f) (Edge.ulift.{w} g) :=
  Edge.CompStruct.mk ⟨s.simplex⟩ (congrArg ULift.up s.d₂) (congrArg ULift.up s.d₀)
    (congrArg ULift.up s.d₁)

namespace InfinityCat.PrLTensor

attribute [local instance] TwoCells.homCategoryQCat InfinityCat.Adjunction.quasicategory_obj

variable {x y : PrLTensor.{w, w + 1} _⦋0⦌} {W T : SSet.QCat.{w + 1}}

/-- The functor of an arrow of the operad. -/
abbrev arrowFunctor (e : Edge x y) :
    CatInfty.obj (toCatInfty.app _ x) ⟶ CatInfty.obj (toCatInfty.app _ y) :=
  CatInfty.functor (e.map toCatInfty)

/-- Preserving colimits in each variable only depends on the class of a functor. -/
theorem IsMulti.congr {H H' : CatInfty.obj (toCatInfty.app _ x) ⟶ T} (hH : IsMulti x T H)
    (h : AreNaturallyEquivalent H.hom H'.hom) : IsMulti x T H' :=
  PreservesColimitsSeparately.congr hH h

variable {e : Edge x y} (he : IsCoCartesianEdge proj.{w, w + 1} e.edge) {n : ℕ}
  (hp : proj.{w, w + 1}.app (op ⦋1⦌) e.edge = (NFin.fold.{w + 2} n).edge)
  {ψ : W ⟶ CatInfty.obj (toCatInfty.app _ x)} {φ : CatInfty.obj (toCatInfty.app _ x) ⟶ W}
  (i : 𝟙 W ≅ ψ ≫ φ) (j : φ ≫ ψ ≅ 𝟙 _) {θ : T ⟶ CatInfty.obj (toCatInfty.app _ y)}
  (hθ : IsEquivalence θ.hom) {P : W ⟶ T}
  (h : AreNaturallyEquivalent (P.hom ≫ θ.hom) (ψ.hom ≫ (arrowFunctor e).hom))

include he hp i j hθ h in
/-- A functor that corresponds to a tensor product is universal. -/
theorem isUniversalFor_of_square :
    IsUniversalFor.{w} (fun E H => IsMulti x E (φ ≫ H)) P := by
  obtain ⟨-, -, l, h₁, h₂⟩ := id hθ
  let l' : CatInfty.obj (toCatInfty.app _ y) ⟶ T := ObjectProperty.homMk l
  have hl : IsEquivalence l'.hom :=
    ⟨(CatInfty.obj _).property, T.property, θ.hom, h₂.symm, h₁.symm⟩
  obtain ⟨k⟩ := nonempty_iso_of_areNaturallyEquivalent (f := (ψ ≫ arrowFunctor e) ≫ l') (g := P) (by
    have a₁ := h.symm.comp_right l
    have a₂ := (h₁.comp_left P.hom).symm
    rw [Category.comp_id] at a₂
    simp only [Category.assoc] at a₁
    exact a₁.trans a₂)
  exact (((isUniversalFor_of_fold e he hp).precomp i j).comp_isEquivalence l' hl).congr k

include hp j hθ h in
/-- A functor that corresponds to a tensor product preserves colimits in each variable. -/
theorem isMulti_of_square : IsMulti x T (φ ≫ P) := fun k v => by
  have : Quasicategory ((PresentableFamily.toCatFamily (vertexFamily x)).member k) :=
    ((PresentableFamily.toCatFamily (vertexFamily x)).2 k).property
  refine preservesSmallColimits_of_comp_isEquivalence hθ ?_
  have a₁ := (h.comp_left φ.hom).trans
    ((areNaturallyEquivalent_hom_of_iso j).comp_right (arrowFunctor e).hom)
  have a₂ := a₁.comp_left (piSSetInsert k v)
  refine (preservesSmallColimits_iff_of_areNaturallyEquivalent a₂).2 ?_
  exact preservesColimitsSeparately_of_fold e hp k v

include he hp i j hθ h in
/-- The values of such a functor generate. -/
theorem generatesSmall_of_square (hT : HasSmall.{w} T) :
    GeneratesSmall.{w} T.obj (Set.range (P.hom.app (op ⦋0⦌))) :=
  (isUniversalFor_of_square he hp i j hθ h).generatesSmall hT fun _ _ hcl k v =>
    (preservesSmallColimits_fullSubcomplex_lift_iff hT _ hcl _).2
      (isMulti_of_square hp j hθ h k v)

include hp i hθ h j in
/-- The right adjoint of a functor between families, for equivalent infinity-categories. -/
theorem exists_rightAdjoint_of_square {x' : PrLTensor.{w, w + 1} _⦋0⦌} {W' : SSet.QCat.{w + 1}}
    {ψ' : W' ⟶ CatInfty.obj (toCatInfty.app _ x')} (hψ' : IsEquivalence ψ'.hom)
    {φ' : CatInfty.obj (toCatInfty.app _ x') ⟶ W'} (j' : φ' ≫ ψ' ≅ 𝟙 _)
    {d : CatInfty.obj (toCatInfty.app _ x) ⟶ CatInfty.obj (toCatInfty.app _ x')}
    {D : W ⟶ W'} (hD : AreNaturallyEquivalent (D.hom ≫ ψ'.hom) (ψ.hom ≫ d.hom))
    (hd : ∃ R : CatInfty.obj (toCatInfty.app _ x') ⟶ CatInfty.obj (toCatInfty.app _ x),
      Nonempty (Bicategory.Adjunction d R) ∧ ∀ {E : SSet.QCat.{w + 1}}
        {H : CatInfty.obj (toCatInfty.app _ x) ⟶ E}, IsMulti x E H → IsMulti x' E (R ≫ H)) :
    ∃ r : W' ⟶ W, Nonempty (Bicategory.Adjunction D r) ∧ IsMulti x' T (φ' ≫ r ≫ P) := by
  obtain ⟨R, hR, hm⟩ := hd
  have hψ : IsEquivalence ψ.hom := ⟨W.property, (CatInfty.obj _).property, φ.hom,
    areNaturallyEquivalent_hom_of_iso i, areNaturallyEquivalent_hom_of_iso j⟩
  obtain ⟨r, hr, hr'⟩ := exists_rightAdjoint_square D
    ((Adjunction.nonempty_iff_bicategory _ _).2 hR).some hψ hψ' hD
  refine ⟨r, (Adjunction.nonempty_iff_bicategory _ _).1 hr,
    (hm (isMulti_of_square hp j hθ h)).congr ?_⟩
  have a₁ := ((areNaturallyEquivalent_hom_of_iso j').comp_right (R.hom ≫ φ.hom ≫ P.hom)).symm
  have a₂ := (hr'.symm.comp_left φ'.hom).comp_right (φ.hom ≫ P.hom)
  have a₃ := (((areNaturallyEquivalent_hom_of_iso i).comp_left (φ'.hom ≫ r.hom)).comp_right
    P.hom).symm
  exact a₁.trans (a₂.trans a₃)

end InfinityCat.PrLTensor

namespace Supplements.PrLModel

open InfinityCat

attribute [local instance] TwoCells.homCategoryQCat InfinityCat.Adjunction.quasicategory_obj

variable (S : PrLModel) {n : ℕ}

/-- The functor of an arrow of families. -/
abbrev functorOf {x y : S.V _⦋0⦌} (e : Edge x y) :
    CatInfty.obj (S.categories.app _ ⟨x⟩) ⟶ CatInfty.obj (S.categories.app _ ⟨y⟩) :=
  CatInfty.functor (e.ulift.map S.categories)

/-- The functor between the entries `k` of an arrow of families has a right adjoint that keeps small
colimits. -/
def HasAdjointAt (k : Fin n) (d : S.V _⦋1⦌) : Prop :=
  ∃ (x x' y y' : S.V _⦋0⦌) (e : Edge x x') (r : Edge x y) (r' : Edge x' y') (c : Edge y y')
    (s : Edge x y'), e.edge = d ∧
    Nonempty (Edge.CompStruct r c s) ∧ Nonempty (Edge.CompStruct e r' s) ∧
    (S.proj.app _ r.edge = (NFin.rho n k).edge ∧ IsCoCartesianEdge S.proj r.edge) ∧
    (S.proj.app _ r'.edge = (NFin.rho n k).edge ∧ IsCoCartesianEdge S.proj r'.edge) ∧
    ∃ G, Nonempty (Bicategory.Adjunction (S.functorOf c) G) ∧ SSet.PreservesSmallColimits.{0} G.hom

variable {S}

/-- Families of length `n` lie over the pointed set with `n` points. -/
theorem proj_toPrL_app {x : S.V _⦋0⦌} (hx : S.proj.app _ x = NFin.pt n) :
    PrLTensor.proj.app _ (S.toPrL.app _ ⟨x⟩) = NFin.pt n :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app S.comp_proj _) _).trans
    (congrArg (fun a => NFin.ofULift.app _ ⟨a⟩) hx)

/-- **The functor between families has a right adjoint** if those of the entries have good ones. -/
theorem exists_rightAdjoint {x x' : S.V _⦋0⦌} (hx : S.proj.app _ x = NFin.pt n)
    (hx' : S.proj.app _ x' = NFin.pt n) {d : Edge x x'}
    (hd : ∀ k : Fin n, S.HasAdjointAt k d.edge) :
    ∃ R : CatInfty.obj (S.categories.app _ ⟨x'⟩) ⟶ CatInfty.obj (S.categories.app _ ⟨x⟩),
      Nonempty (Bicategory.Adjunction (S.functorOf d) R) ∧ ∀ {E : SSet.QCat.{1}}
        {H : CatInfty.obj (S.categories.app _ ⟨x⟩) ⟶ E},
          PrLTensor.IsMulti (S.toPrL.app _ ⟨x⟩) E H →
            PrLTensor.IsMulti (S.toPrL.app _ ⟨x'⟩) E (R ≫ H) := by
  have hd (k : Fin n) : ∃ (y y' : S.V _⦋0⦌) (r : Edge x y) (r' : Edge x' y') (c : Edge y y')
      (s : Edge x y'), Nonempty (Edge.CompStruct r c s) ∧ Nonempty (Edge.CompStruct d r' s) ∧
      (S.proj.app _ r.edge = (NFin.rho n k).edge ∧ IsCoCartesianEdge S.proj r.edge) ∧
      (S.proj.app _ r'.edge = (NFin.rho n k).edge ∧ IsCoCartesianEdge S.proj r'.edge) ∧
      ∃ G, Nonempty (Bicategory.Adjunction (S.functorOf c) G) ∧
        SSet.PreservesSmallColimits.{0} G.hom := by
    obtain ⟨x₁, x₁', y, y', e, r, r', c, s, he, h⟩ := hd k
    obtain rfl : x₁ = x := e.src_eq.symm.trans ((congrArg _ he).trans d.src_eq)
    obtain rfl : x₁' = x' := e.tgt_eq.symm.trans ((congrArg _ he).trans d.tgt_eq)
    obtain rfl : e = d := Edge.ext he
    exact ⟨y, y', r, r', c, s, h⟩
  choose y y' r r' c s h₁ h₂ hr hr' G hG hG' using hd
  have up {x y : S.V _⦋0⦌} {e : Edge x y} {k : Fin n}
      (h : S.proj.app _ e.edge = (NFin.rho n k).edge ∧ IsCoCartesianEdge S.proj e.edge) :
      PrLTensor.proj.app _ (e.ulift.map S.toPrL).edge = (NFin.rho n k).edge ∧
        IsCoCartesianEdge PrLTensor.proj (e.ulift.map S.toPrL).edge :=
    ⟨(S.proj_toPrL e).trans ((congrArg (fun a => NFin.ofULift.app _ ⟨a⟩) h.1).trans
      (PrLTensor.ofULift_rho n k)), S.isCoCartesianEdge_toPrL h.2⟩
  exact PrLTensor.exists_rightAdjoint (d := S.functorOf d) (proj_toPrL_app hx) (proj_toPrL_app hx')
    (fun k => up (hr k)) (fun k => up (hr' k)) (F := fun k => S.functorOf (c k))
    (fun k => (CatTransfer.areNaturallyEquivalent_functor_compStruct
      ((h₂ k).some.ulift.map S.categories)).symm.trans
        (CatTransfer.areNaturallyEquivalent_functor_compStruct
          ((h₁ k).some.ulift.map S.categories)))
    (fun k => (hG k).some) hG'

/-- The fold of one point is the identity. -/
theorem fold_one : (NFin.fold.{u} 1).edge = NFin.{u}.σ 0 (NFin.pt 1) := by
  have hid : FinPtd.fold.{u} 1 = 𝟙 _ := by
    funext i
    exact congrArg some (Subsingleton.elim (α := Fin 1) _ _)
  exact (congrArg (fun f => (nerve.edgeMk f).edge) hid).trans
    (congrArg Edge.edge (nerve.edgeMk_id (FinPtd.of.{u} 1)))

/-- Functors of presentable infinity-categories keep small colimits. -/
theorem preservesSmallColimits_functorOf {x y : S.V _⦋0⦌} {e : Edge x y}
    (he : S.proj.app _ e.edge = NFin.{1}.σ 0 (NFin.pt 1)) :
    SSet.PreservesSmallColimits.{0} (S.functorOf e).hom :=
  AlgebrasUnder.preservesSmallColimits_functor (e.ulift.map S.toPrL) ((S.proj_toPrL e).trans
    ((congrArg (fun a => NFin.ofULift.app _ ⟨a⟩) (he.trans fold_one.symm)).trans
      (PrLTensor.ofULift_fold 1)))

/-- The infinity-categories of single objects are presentable. -/
theorem isPresentable {x : S.V _⦋0⦌} (hx : S.proj.app _ x = NFin.pt 1) :
    InfinityCat.IsPresentable.{0} (CatInfty.obj (S.categories.app _ ⟨x⟩)).obj := by
  have : Quasicategory NFin.{1} := inferInstanceAs (Quasicategory (nerve FinPtd.{1}))
  have h : S.proj.app _ (Edge.id x).edge = (NFin.rho 1 0).edge := by
    have hid : FinPtd.rho.{1} 1 0 = FinPtd.fold 1 := by
      funext i
      obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      rfl
    refine (σ_naturality_apply S.proj 0 x).trans ((congrArg (NFin.{1}.σ 0) hx).trans
      (fold_one.symm.trans (congrArg (fun f => (nerve.edgeMk f).edge) hid.symm)))
  obtain ⟨_, hP⟩ := PrLTensor.isPresentable_of_rho (proj_toPrL_app hx)
    ((Edge.id x).ulift.map S.toPrL) (S.isCoCartesianEdge_toPrL
      (isCoCartesianEdge_σ S.isSymmetricMonoidal.isCoCartesianFibration.1 x))
    ((S.proj_toPrL _).trans ((congrArg (fun a => NFin.ofULift.app _ ⟨a⟩) h).trans
      (PrLTensor.ofULift_rho 1 0)))
  exact hP

variable {P : Type 1} [Category.{1} P] [Quiver.IsThin P] {g : nerve P ⟶ S.V}
  [InnerFibration (pullback.snd S.familyObjectsProj g)]
  {R₀ R₁ R₀' R₁' T₀ T₁ T₀' T₁' : P} {e : R₀ ⟶ R₁} {f : R₀ ⟶ R₀'} {f' : R₁ ⟶ R₁'} {e' : R₀' ⟶ R₁'}
  {d : T₀ ⟶ T₁} {h : T₀ ⟶ T₀'} {h' : T₁ ⟶ T₁'} {d' : T₀' ⟶ T₁'}
  {t₀ : R₀ ⟶ T₀} {t₁ : R₁ ⟶ T₁} {t₀' : R₀' ⟶ T₀'} {t₁' : R₁' ⟶ T₁'}

/-- **Tensoring left adjoints is natural**: let a cube of families take four families of length `n`
to their tensor products.  If the entries of `e` and `e'` have good right adjoints, and in each
entry two opposite sides of the square of families are invertible, then the square of tensor
products is right adjointable. -/
theorem isRightAdjointableAlong_tensor
    (he : S.proj.app _ (g.app _ (nerve.edgeMk e).edge) = NFin.{1}.σ 0 (NFin.pt n))
    (hf : S.proj.app _ (g.app _ (nerve.edgeMk f).edge) = NFin.{1}.σ 0 (NFin.pt n))
    (hf' : S.proj.app _ (g.app _ (nerve.edgeMk f').edge) = NFin.{1}.σ 0 (NFin.pt n))
    (he' : S.proj.app _ (g.app _ (nerve.edgeMk e').edge) = NFin.{1}.σ 0 (NFin.pt n))
    (hd : S.proj.app _ (g.app _ (nerve.edgeMk d).edge) = NFin.{1}.σ 0 (NFin.pt 1))
    (hh : S.proj.app _ (g.app _ (nerve.edgeMk h).edge) = NFin.{1}.σ 0 (NFin.pt 1))
    (hh' : S.proj.app _ (g.app _ (nerve.edgeMk h').edge) = NFin.{1}.σ 0 (NFin.pt 1))
    (hd' : S.proj.app _ (g.app _ (nerve.edgeMk d').edge) = NFin.{1}.σ 0 (NFin.pt 1))
    (k₀ : S.proj.app _ (g.app _ (nerve.edgeMk t₀).edge) = (NFin.fold n).edge ∧
      IsCoCartesianEdge S.proj (g.app _ (nerve.edgeMk t₀).edge))
    (k₁ : S.proj.app _ (g.app _ (nerve.edgeMk t₁).edge) = (NFin.fold n).edge ∧
      IsCoCartesianEdge S.proj (g.app _ (nerve.edgeMk t₁).edge))
    (k₀' : S.proj.app _ (g.app _ (nerve.edgeMk t₀').edge) = (NFin.fold n).edge ∧
      IsCoCartesianEdge S.proj (g.app _ (nerve.edgeMk t₀').edge))
    (k₁' : S.proj.app _ (g.app _ (nerve.edgeMk t₁').edge) = (NFin.fold n).edge ∧
      IsCoCartesianEdge S.proj (g.app _ (nerve.edgeMk t₁').edge))
    (ha : ∀ k : Fin n, S.HasAdjointAt k (g.app _ (nerve.edgeMk e).edge))
    (ha' : ∀ k : Fin n, S.HasAdjointAt k (g.app _ (nerve.edgeMk e').edge))
    (hi : ∀ k : Fin n, (IsInvertibleEntry S.proj k (g.app _ (nerve.edgeMk e).edge) ∧
        IsInvertibleEntry S.proj k (g.app _ (nerve.edgeMk e').edge)) ∨
      (IsInvertibleEntry S.proj k (g.app _ (nerve.edgeMk f).edge) ∧
        IsInvertibleEntry S.proj k (g.app _ (nerve.edgeMk f').edge))) :
    IsRightAdjointableAlong (pullback.snd S.familyObjectsProj g) d h h' d' := by
  let p := pullback.snd S.familyObjectsProj g
  have hp : IsCoCartesianFibration p :=
    S.isCoCartesianFibration_familyObjectsProj.of_isPullback (.of_hasPullback _ _)
  obtain ⟨ψ, hψ, hF⟩ := catElements.exists_isEquivalence_fibreQCat S.categories g
  have inv (a : P) : ∃ φ, Nonempty (𝟙 (fibreQCat p a) ≅ ψ a ≫ φ) ∧ Nonempty (φ ≫ ψ a ≅ 𝟙 _) := by
    obtain ⟨φ, -, -, i, j⟩ := exists_adjoints_of_isEquivalence (hψ a)
    exact ⟨φ, i, j⟩
  choose φ i j using inv
  -- the ends of arrows
  have src {a b : P} {t : a ⟶ b} {m m' : ℕ} {z : FinPtd.of.{1} m ⟶ FinPtd.of m'}
      (h : S.proj.app _ (g.app _ (nerve.edgeMk t).edge) = (nerve.edgeMk z).edge) :
      S.proj.app _ (g.app (op ⦋0⦌) (nerveEquiv.symm a)) = NFin.pt m ∧
        S.proj.app _ (g.app (op ⦋0⦌) (nerveEquiv.symm b)) = NFin.pt m' :=
    ⟨(((nerve.edgeMk t).map g).map S.proj).src_eq.symm.trans
      ((congrArg (NFin.{1}.δ 1) h).trans (nerve.edgeMk z).src_eq),
      (((nerve.edgeMk t).map g).map S.proj).tgt_eq.symm.trans
      ((congrArg (NFin.{1}.δ 0) h).trans (nerve.edgeMk z).tgt_eq)⟩
  have fold {a b : P} (t : a ⟶ b)
      (h : S.proj.app _ (g.app _ (nerve.edgeMk t).edge) = (NFin.fold n).edge ∧
        IsCoCartesianEdge S.proj (g.app _ (nerve.edgeMk t).edge)) :=
    And.intro (S.isCoCartesianEdge_toPrL (e := (nerve.edgeMk t).map g) h.2)
      ((S.proj_toPrL ((nerve.edgeMk t).map g)).trans
        ((congrArg (fun a => NFin.ofULift.app _ ⟨a⟩) h.1).trans (PrLTensor.ofULift_fold n)))
  have small {a : P} (ha : S.proj.app _ (g.app (op ⦋0⦌) (nerveEquiv.symm a)) = NFin.pt 1) :
      HasSmall.{0} (fibreQCat p a) := fun K hK =>
        .of_isEquivalence (hasColimitsOfShape_of_isCocomplete (isPresentable ha).1 hK) (hψ a)
  have cocont {a b : P} {t : a ⟶ b}
      (h : S.proj.app _ (g.app _ (nerve.edgeMk t).edge) = NFin.{1}.σ 0 (NFin.pt 1))
      (τ : Transport p t) : SSet.PreservesSmallColimits.{0} τ.functor.hom :=
    preservesSmallColimits_of_comp_isEquivalence (hψ b)
      ((preservesSmallColimits_iff_of_areNaturallyEquivalent (hF τ)).2
        (PresentableObj.preservesSmallColimits_comp (hψ a).preservesSmallColimits
          (preservesSmallColimits_functorOf (e := (nerve.edgeMk t).map g) h)))
  obtain ⟨E⟩ := Transport.exists_transport hp e
  obtain ⟨E'⟩ := Transport.exists_transport hp e'
  obtain ⟨D⟩ := Transport.exists_transport hp d
  obtain ⟨D'⟩ := Transport.exists_transport hp d'
  obtain ⟨H₀⟩ := Transport.exists_transport hp h
  obtain ⟨H₁⟩ := Transport.exists_transport hp h'
  obtain ⟨G₀⟩ := Transport.exists_transport hp t₀
  obtain ⟨G₁⟩ := Transport.exists_transport hp t₁
  obtain ⟨G₀'⟩ := Transport.exists_transport hp t₀'
  obtain ⟨G₁'⟩ := Transport.exists_transport hp t₁'
  have u {a b : P} {t : a ⟶ b} (G : Transport p t) (k) :=
    PrLTensor.isUniversalFor_of_square (fold t k).1 (fold t k).2 (i a).some (j a).some (hψ b) (hF G)
  obtain ⟨r, ⟨adj⟩, hr⟩ := PrLTensor.exists_rightAdjoint_of_square (fold t₀ k₀).2
    (i R₀).some (j R₀).some (hψ T₀) (hF G₀) (hψ R₁) (j R₁).some (hF E)
    (exists_rightAdjoint (src k₀.1).1 (src k₁.1).1 ha)
  obtain ⟨r', ⟨adj'⟩, hr'⟩ := PrLTensor.exists_rightAdjoint_of_square
    (fold t₀' k₀').2 (i R₀').some (j R₀').some (hψ T₀') (hF G₀') (hψ R₁') (j R₁').some (hF E')
    (exists_rightAdjoint (src k₀'.1).1 (src k₁'.1).1 ha')
  exact isRightAdjointableAlong_of_universal_cube hp (u G₀ k₀) (u G₁ k₁) (u G₀' k₀') (u G₁' k₁')
    (small (src k₀.1).2) (small (src k₁.1).2) (small (src k₀'.1).2) (small (src k₁'.1).2)
    adj hr adj' hr' (cocont hd D) (cocont hd' D') (cocont hh H₀) (cocont hh' H₁)
    (PrLTensor.generatesSmall_of_square (fold t₁ k₁).1 (fold t₁ k₁).2 (i R₁).some (j R₁).some
      (hψ T₁) (hF G₁) (small (src k₁.1).2)) (S.preservesCartesianAlong he hf hf' he' hi)

end Supplements.PrLModel

end
