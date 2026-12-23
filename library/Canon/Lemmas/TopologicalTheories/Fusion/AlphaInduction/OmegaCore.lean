/-
The core of the closed form of alpha induction's associativity cell.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Symmetric
import Canon.CategoryTheory.Bicategory.TwoCore
import Canon.Lemmas.Bicategory.InverseSquare
import Canon.Lemmas.CategoryTheory.Bicategory.ConjugateLoop
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.ModificationSquares

/-!
# Comparing a descended cell with a composite of cells

A 2-morphism descended along `th₃` agrees, after an end `z`, with a composite of cells if the
cells satisfy three relations: the source is rewritten by a cancelling pair, the squares of the
two associativities agree, and one shuffle equation holds.

* `FarTopology.Fusion.core_omega`: the statement over plain cells.
* `FarTopology.Fusion.core_counit`: the relation between the squares of two associativities.
* `FarTopology.Fusion.core_pentagon`: the relation rewriting the source.
-/

universe w v u

open CategoryTheory Bicategory

namespace FarTopology.Fusion

variable {B : Type u} [Bicategory.{w, v} B] {o O Q W U U' E O' t : B}
  {p₀ : o ⟶ O} {p₄ : O ⟶ Q} {bb₀ : Q ⟶ U'} {oA : U' ⟶ U} {e' : Q ⟶ W} {bb : W ⟶ U}
  {A₀ : O ⟶ o} {qp : o ⟶ W} {z : U ⟶ E} {z' : U' ⟶ E} {th₃ : O ⟶ O'} {chiT : O' ⟶ U'}
  {tl : O' ⟶ E} {A' : O' ⟶ t} {P' : t ⟶ O'} {th₂ : o ⟶ t} {body : t ⟶ U} {tl' : t ⟶ E}

/-- The descended cell, followed by an end, is the composite of the cells. -/
theorem core_omega (κT : th₃ ≫ chiT ≅ p₄ ≫ bb₀) (nb : e' ≫ bb ≅ bb₀ ≫ oA)
    (wR : p₄ ≫ e' ≅ A₀ ≫ qp) (nT : th₃ ≫ A' ≅ A₀ ≫ th₂) (K : qp ≫ bb ≅ th₂ ≫ body)
    (J : oA ≫ z ≅ z') (cT : chiT ≫ z' ≅ tl) (i' : 𝟙 O' ≅ A' ≫ P') (cX : P' ≫ tl ≅ tl')
    (Ψ : body ≫ z ≅ tl') (i₀ : p₀ ≫ A₀ ≅ 𝟙 o) (pre : p₀ ≫ p₄ ≫ bb₀ ≫ z' ≅ qp ≫ bb ≫ z)
    (nP : p₀ ≫ th₃ ≅ th₂ ≫ P')
    (hp₀ : IsEquivalence p₀)
    (hp : 𝟙 (p₀ ≫ p₄ ≫ bb₀ ≫ oA ≫ z) ⊗≫ p₀ ◁ (p₄ ◁ nb.inv) ▷ z ⊗≫ p₀ ◁ wR.hom ▷ (bb ≫ z) ⊗≫
        i₀.hom ▷ (qp ≫ bb ≫ z) ⊗≫ 𝟙 (qp ≫ bb ≫ z) =
      (𝟙 (p₀ ≫ p₄ ≫ bb₀ ≫ oA ≫ z) ≫ p₀ ◁ p₄ ◁ bb₀ ◁ J.hom ≫ pre.hom))
    (hs : pre.inv ⊗≫ p₀ ◁ (κT.inv ▷ z') ⊗≫ (p₀ ≫ th₃) ◁ cT.hom ⊗≫ nP.hom ▷ tl ⊗≫
        th₂ ◁ cX.hom ⊗≫ 𝟙 (th₂ ≫ tl') =
      𝟙 (qp ≫ bb ≫ z) ⊗≫ K.hom ▷ z ⊗≫ th₂ ◁ Ψ.hom ⊗≫ 𝟙 (th₂ ≫ tl'))
    (hn : 𝟙 _ ⊗≫ (p₀ ≫ th₃) ◁ i'.hom ⊗≫ p₀ ◁ nT.hom ▷ P' ⊗≫ i₀.hom ▷ (th₂ ≫ P') ⊗≫
        𝟙 (th₂ ≫ P') = nP.hom) :
    (𝟙 _ ⊗≫ κT.hom ▷ oA ⊗≫ p₄ ◁ nb.inv ⊗≫ wR.hom ▷ bb ⊗≫ A₀ ◁ K.hom ⊗≫ nT.inv ▷ body ⊗≫
        𝟙 (th₃ ≫ A' ≫ body)) ▷ z =
      𝟙 ((th₃ ≫ chiT ≫ oA) ≫ z) ⊗≫ th₃ ◁ (chiT ◁ J.hom ≫ cT.hom) ⊗≫ th₃ ◁ i'.hom ▷ tl ⊗≫
        (th₃ ≫ A') ◁ cX.hom ⊗≫ (th₃ ≫ A') ◁ Ψ.inv ⊗≫ 𝟙 ((th₃ ≫ A' ≫ body) ≫ z) := by
  refine hp₀.whiskerLeft_injective ?_
  let Γ : p₀ ≫ (th₃ ≫ A' ≫ body) ≫ z ≅ th₂ ≫ tl' :=
    Iso.refl _ ≪⊗≫ whiskerRightIso (whiskerLeftIso p₀ nT) (body ≫ z) ≪⊗≫
      whiskerRightIso i₀ (th₂ ≫ body ≫ z) ≪⊗≫ whiskerLeftIso th₂ Ψ
  rw [← cancel_mono Γ.hom]
  simp only [Γ, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ p₀ ◁ κT.hom ▷ (oA ≫ z) ⊗≫ p₀ ◁ (p₄ ◁ nb.inv) ▷ z ⊗≫
          p₀ ◁ wR.hom ▷ (bb ≫ z) ⊗≫ (p₀ ≫ A₀) ◁ K.hom ▷ z ⊗≫
          p₀ ◁ (nT.inv ≫ nT.hom) ▷ (body ≫ z) ⊗≫ i₀.hom ▷ (th₂ ≫ body ≫ z) ⊗≫
          th₂ ◁ Ψ.hom ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ p₀ ◁ κT.hom ▷ (oA ≫ z) ⊗≫ p₀ ◁ (p₄ ◁ nb.inv) ▷ z ⊗≫
          p₀ ◁ wR.hom ▷ (bb ≫ z) ⊗≫ ((p₀ ≫ A₀) ◁ (K.hom ▷ z) ≫
          i₀.hom ▷ ((th₂ ≫ body) ≫ z)) ⊗≫ th₂ ◁ Ψ.hom ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ p₀ ◁ κT.hom ▷ (oA ≫ z) ⊗≫
          (𝟙 (p₀ ≫ p₄ ≫ bb₀ ≫ oA ≫ z) ⊗≫ p₀ ◁ (p₄ ◁ nb.inv) ▷ z ⊗≫
          p₀ ◁ wR.hom ▷ (bb ≫ z) ⊗≫ i₀.hom ▷ (qp ≫ bb ≫ z) ⊗≫ 𝟙 (qp ≫ bb ≫ z)) ⊗≫
          K.hom ▷ z ⊗≫ th₂ ◁ Ψ.hom ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ p₀ ◁ κT.hom ▷ (oA ≫ z) ⊗≫ p₀ ◁ p₄ ◁ bb₀ ◁ J.hom ⊗≫ pre.hom ⊗≫
          (𝟙 (qp ≫ bb ≫ z) ⊗≫ K.hom ▷ z ⊗≫ th₂ ◁ Ψ.hom ⊗≫ 𝟙 (th₂ ≫ tl')) ⊗≫ 𝟙 _ := by
      rw [hp]; bicategory
    _ = 𝟙 _ ⊗≫ p₀ ◁ κT.hom ▷ (oA ≫ z) ⊗≫ p₀ ◁ p₄ ◁ bb₀ ◁ J.hom ⊗≫
          (pre.hom ≫ pre.inv) ⊗≫ p₀ ◁ (κT.inv ▷ z') ⊗≫ (p₀ ≫ th₃) ◁ cT.hom ⊗≫
          nP.hom ▷ tl ⊗≫ th₂ ◁ cX.hom ⊗≫ 𝟙 _ := by
      rw [← hs]; bicategory
    _ = 𝟙 _ ⊗≫ p₀ ◁ (κT.hom ▷ (oA ≫ z) ≫ (p₄ ≫ bb₀) ◁ J.hom) ⊗≫
          p₀ ◁ (κT.inv ▷ z') ⊗≫ (p₀ ≫ th₃) ◁ cT.hom ⊗≫
          nP.hom ▷ tl ⊗≫ th₂ ◁ cX.hom ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ p₀ ◁ (th₃ ≫ chiT) ◁ J.hom ⊗≫ p₀ ◁ ((κT.hom ≫ κT.inv) ▷ z') ⊗≫
          (p₀ ≫ th₃) ◁ cT.hom ⊗≫ nP.hom ▷ tl ⊗≫ th₂ ◁ cX.hom ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (p₀ ≫ th₃) ◁ (chiT ◁ J.hom ≫ cT.hom) ⊗≫ nP.hom ▷ tl ⊗≫ th₂ ◁ cX.hom ⊗≫
          𝟙 _ := by
      rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ (p₀ ≫ th₃) ◁ (chiT ◁ J.hom ≫ cT.hom) ⊗≫ (p₀ ≫ th₃) ◁ i'.hom ▷ tl ⊗≫
          p₀ ◁ nT.hom ▷ (P' ≫ tl) ⊗≫ (i₀.hom ▷ (th₂ ≫ P' ≫ tl) ≫
          𝟙 o ◁ (th₂ ◁ cX.hom)) ⊗≫ 𝟙 _ := by
      rw [← hn]; bicategory
    _ = 𝟙 _ ⊗≫ (p₀ ≫ th₃) ◁ (chiT ◁ J.hom ≫ cT.hom) ⊗≫ (p₀ ≫ th₃) ◁ i'.hom ▷ tl ⊗≫
          p₀ ◁ (nT.hom ▷ (P' ≫ tl) ≫ (A₀ ≫ th₂) ◁ cX.hom) ⊗≫ i₀.hom ▷ (th₂ ≫ tl') ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (p₀ ≫ th₃) ◁ (chiT ◁ J.hom ≫ cT.hom) ⊗≫ (p₀ ≫ th₃) ◁ i'.hom ▷ tl ⊗≫
          p₀ ◁ (th₃ ≫ A') ◁ cX.hom ⊗≫ p₀ ◁ nT.hom ▷ tl' ⊗≫ i₀.hom ▷ (th₂ ≫ tl') ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (p₀ ≫ th₃) ◁ (chiT ◁ J.hom ≫ cT.hom) ⊗≫ (p₀ ≫ th₃) ◁ i'.hom ▷ tl ⊗≫
          p₀ ◁ (th₃ ≫ A') ◁ cX.hom ⊗≫ p₀ ◁ (th₃ ≫ A') ◁ Ψ.inv ⊗≫
          p₀ ◁ ((th₃ ≫ A') ◁ Ψ.hom ≫ nT.hom ▷ tl') ⊗≫ i₀.hom ▷ (th₂ ≫ tl') ⊗≫ 𝟙 _ := by
      symm
      calc
        _ = 𝟙 _ ⊗≫ (p₀ ≫ th₃) ◁ (chiT ◁ J.hom ≫ cT.hom) ⊗≫ (p₀ ≫ th₃) ◁ i'.hom ▷ tl ⊗≫
              p₀ ◁ (th₃ ≫ A') ◁ cX.hom ⊗≫ p₀ ◁ (th₃ ≫ A') ◁ (Ψ.inv ≫ Ψ.hom) ⊗≫
              p₀ ◁ nT.hom ▷ tl' ⊗≫ i₀.hom ▷ (th₂ ≫ tl') ⊗≫ 𝟙 _ := by bicategory
        _ = _ := by rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ (p₀ ≫ th₃) ◁ (chiT ◁ J.hom ≫ cT.hom) ⊗≫ (p₀ ≫ th₃) ◁ i'.hom ▷ tl ⊗≫
          p₀ ◁ (th₃ ≫ A') ◁ cX.hom ⊗≫ p₀ ◁ (th₃ ≫ A') ◁ Ψ.inv ⊗≫
          p₀ ◁ nT.hom ▷ (body ≫ z) ⊗≫ ((p₀ ≫ A₀) ◁ (th₂ ◁ Ψ.hom) ≫
          i₀.hom ▷ (th₂ ≫ tl')) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange nT.hom Ψ.hom]; bicategory
    _ = _ := by
      rw [whisker_exchange]; bicategory

/-- The relation between the squares of two inverse associativities. -/
theorem core_counit {o O O' t : B} {p₀ : o ⟶ O} {A₀ : O ⟶ o} {A' : O' ⟶ t} {P' : t ⟶ O'}
    {T th₃ : O ⟶ O'} {th₂ : o ⟶ t} {η₀ : 𝟙 O ≅ A₀ ≫ p₀} {η' : 𝟙 O' ≅ A' ≫ P'}
    (ε₀ : p₀ ≫ A₀ ≅ 𝟙 o) (adj : Bicategory.Adjunction A₀ p₀) (hu : adj.unit = η₀.hom)
    (hc : adj.counit = ε₀.hom) (j : th₃ ≅ T) (n : T ≫ A' ≅ A₀ ≫ th₂)
    (ni : th₂ ≫ P' ≅ p₀ ≫ T) (h : IsInverseSquare η₀ η' n ni) :
    𝟙 (p₀ ≫ th₃) ⊗≫ (p₀ ≫ th₃) ◁ η'.hom ⊗≫ p₀ ◁ (whiskerRightIso j A' ≪≫ n).hom ▷ P' ⊗≫
        ε₀.hom ▷ (th₂ ≫ P') ⊗≫ 𝟙 (th₂ ≫ P') =
      (ni ≪≫ whiskerLeftIso p₀ j.symm).symm.hom := by
  have e := congrArg (fun z => 𝟙 _ ⊗≫ z ⊗≫ 𝟙 _ : _ → (p₀ ⟶ p₀)) adj.right_triangle
  simp only [hu, hc, rightZigzag] at e
  have h' : T ◁ η'.hom ⊗≫ n.hom ▷ P' ⊗≫ 𝟙 (A₀ ≫ th₂ ≫ P') =
      𝟙 (T ≫ 𝟙 O') ⊗≫ η₀.hom ▷ T ⊗≫ A₀ ◁ ni.inv := by
    have h₁ := congrArg (· ≫ ((α_ A₀ p₀ T).hom ≫ A₀ ◁ ni.inv)) h
    simp only [pasteNat, idNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom] at h₁
    calc
      _ = 𝟙 _ ⊗≫ T ◁ η'.hom ⊗≫ n.hom ▷ P' ⊗≫ A₀ ◁ (ni.hom ≫ ni.inv) ⊗≫
            𝟙 (A₀ ≫ th₂ ≫ P') := by
        rw [Iso.hom_inv_id]; bicategory
      _ = 𝟙 _ ⊗≫ ((T ◁ η'.hom ≫ (α_ T A' P').inv ≫ n.hom ▷ P' ≫ (α_ A₀ th₂ P').hom ≫
            A₀ ◁ ni.hom ≫ (α_ A₀ p₀ T).inv) ≫ (α_ A₀ p₀ T).hom ≫ A₀ ◁ ni.inv) ⊗≫
            𝟙 (A₀ ≫ th₂ ≫ P') := by bicategory
      _ = _ := by rw [h₁]; bicategory
  simp only [Iso.symm_hom, Iso.trans_inv, Iso.trans_hom, whiskerLeftIso_inv, Iso.symm_inv,
    whiskerRightIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ p₀ ◁ (th₃ ◁ η'.hom ≫ j.hom ▷ (A' ≫ P')) ⊗≫ p₀ ◁ n.hom ▷ P' ⊗≫
          ε₀.hom ▷ (th₂ ≫ P') ⊗≫ 𝟙 (th₂ ≫ P') := by bicategory
    _ = 𝟙 _ ⊗≫ p₀ ◁ j.hom ⊗≫ p₀ ◁ (T ◁ η'.hom ⊗≫ n.hom ▷ P' ⊗≫ 𝟙 (A₀ ≫ th₂ ≫ P')) ⊗≫
          ε₀.hom ▷ (th₂ ≫ P') ⊗≫ 𝟙 (th₂ ≫ P') := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ p₀ ◁ j.hom ⊗≫ p₀ ◁ η₀.hom ▷ T ⊗≫
          ((p₀ ≫ A₀) ◁ ni.inv ≫ ε₀.hom ▷ (th₂ ≫ P')) ⊗≫ 𝟙 (th₂ ≫ P') := by
      rw [h']; bicategory
    _ = 𝟙 _ ⊗≫ p₀ ◁ j.hom ⊗≫
          (𝟙 p₀ ⊗≫ (p₀ ◁ η₀.hom ⊗≫ ε₀.hom ▷ p₀) ⊗≫ 𝟙 p₀) ▷ T ⊗≫ ni.inv ⊗≫
          𝟙 (th₂ ≫ P') := by
      rw [whisker_exchange]; bicategory
    _ = _ := by rw [e]; bicategory

section Pentagon

variable {e' : Q ⟶ W} {e : W ⟶ Q} {q₄ : Q ⟶ O} {A₀ : O ⟶ o} {p₀ : o ⟶ O} {p₄ : O ⟶ Q} {n₁ : B}
  {R₁ : W ⟶ n₁} {r₁ : n₁ ⟶ W} {R₀ : n₁ ⟶ o} {r₀ : o ⟶ n₁}
  {ηe : 𝟙 Q ≅ e' ≫ e} {η₄ : 𝟙 Q ≅ q₄ ≫ p₄} {η₀ : 𝟙 O ≅ A₀ ≫ p₀}
  {ε₀ : p₀ ≫ A₀ ≅ 𝟙 o} {ηR₁ : 𝟙 W ≅ R₁ ≫ r₁} {ηR₀ : 𝟙 n₁ ≅ R₀ ≫ r₀}
  {adje : Bicategory.Adjunction e' e} {adj₄ : Bicategory.Adjunction q₄ p₄}
  {adj₀ : Bicategory.Adjunction A₀ p₀} {adjR₁ : Bicategory.Adjunction R₁ r₁}
  {adjR₀ : Bicategory.Adjunction R₀ r₀}

/-- A cell descended from a pentagon, followed by an inverse associativity, is the conjugate of
the pentagon. -/
theorem core_conjugate (hq₄ : IsEquivalence q₄) (hA₀ : IsEquivalence A₀)
    (he : adje.unit = ηe.hom) (h₄ : adj₄.unit = η₄.hom) (h₀ : adj₀.unit = η₀.hom)
    (h₀' : adj₀.counit = ε₀.hom) (hR₁ : adjR₁.unit = ηR₁.hom) (hR₀ : adjR₀.unit = ηR₀.hom)
    (n : e' ≫ R₁ ≫ R₀ ≅ q₄ ≫ A₀) (Z : A₀ ≫ r₀ ≫ r₁ ≅ p₄ ≫ e')
    (hZ : IsInverseSquare η₄ (pasteUnit ηR₁ ηR₀) n Z) :
    𝟙 (p₀ ≫ p₄) ⊗≫ (p₀ ≫ p₄) ◁ ηe.hom ⊗≫ p₀ ◁ Z.inv ▷ e ⊗≫ ε₀.hom ▷ ((r₀ ≫ r₁) ≫ e) ⊗≫
        𝟙 ((r₀ ≫ r₁) ≫ e) =
      (conjugateIsoEquiv (adj₄.comp adj₀) (adje.comp (adjR₁.comp adjR₀)) n).hom := by
  refine (IsEquivalence.comp hq₄ hA₀).whiskerLeft_injective ?_
  let U : 𝟙 Q ≅ (q₄ ≫ A₀) ≫ p₀ ≫ p₄ :=
    η₄ ≪⊗≫ whiskerRightIso (whiskerLeftIso q₄ η₀) p₄ ≪⊗≫ Iso.refl _
  have hU : U.hom = (adj₄.comp adj₀).unit := by
    simp [U, bicategoricalIsoComp, Bicategory.Adjunction.comp, Adjunction.compUnit, h₄, h₀,
      bicategoricalComp]
  rw [← cancel_epi U.hom]
  conv_rhs => rw [hU]
  rw [show (conjugateIsoEquiv (adj₄.comp adj₀) (adje.comp (adjR₁.comp adjR₀)) n).hom =
    conjugateEquiv (adj₄.comp adj₀) (adje.comp (adjR₁.comp adjR₀)) n.hom from rfl,
    Adjunction.unit_conjugateEquiv]
  have hl := congrArg (fun z => 𝟙 _ ⊗≫ z ⊗≫ 𝟙 _ : _ → (A₀ ⟶ A₀)) adj₀.left_triangle
  simp only [h₀, h₀', leftZigzag] at hl
  have hT : η₄.hom ▷ e' ⊗≫ q₄ ◁ Z.inv ⊗≫ 𝟙 (q₄ ≫ A₀ ≫ r₀ ≫ r₁) =
      𝟙 (𝟙 Q ≫ e') ⊗≫ e' ◁ (pasteUnit ηR₁ ηR₀).hom ⊗≫ n.hom ▷ (r₀ ≫ r₁) ⊗≫
        𝟙 (q₄ ≫ A₀ ≫ r₀ ≫ r₁) := by
    have h₁ := congrArg (· ≫ ((α_ q₄ p₄ e').hom ≫ q₄ ◁ Z.inv)) hZ
    simp only [pasteNat, idNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom] at h₁
    calc
      _ = 𝟙 _ ⊗≫ ((((ρ_ e').hom ≫ (λ_ e').inv) ≫ η₄.hom ▷ e') ≫ (α_ q₄ p₄ e').hom ≫
            q₄ ◁ Z.inv) ⊗≫ 𝟙 (q₄ ≫ A₀ ≫ r₀ ≫ r₁) := by bicategory
      _ = 𝟙 _ ⊗≫ e' ◁ (pasteUnit ηR₁ ηR₀).hom ⊗≫ n.hom ▷ (r₀ ≫ r₁) ⊗≫
            q₄ ◁ (Z.hom ≫ Z.inv) ⊗≫ 𝟙 (q₄ ≫ A₀ ≫ r₀ ≫ r₁) := by
        rw [← h₁]; bicategory
      _ = _ := by rw [Iso.hom_inv_id]; bicategory
  simp only [U, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Bicategory.Adjunction.comp, Adjunction.compUnit, he, hR₁, hR₀]
  calc
    _ = 𝟙 _ ⊗≫ η₄.hom ⊗≫ q₄ ◁ (η₀.hom ▷ (p₄ ≫ 𝟙 Q) ≫ (A₀ ≫ p₀) ◁ (p₄ ◁ ηe.hom)) ⊗≫
          q₄ ◁ A₀ ◁ p₀ ◁ Z.inv ▷ e ⊗≫ (q₄ ≫ A₀) ◁ ε₀.hom ▷ ((r₀ ≫ r₁) ≫ e) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ η₄.hom ⊗≫ (q₄ ≫ p₄) ◁ ηe.hom ⊗≫
          q₄ ◁ ((η₀.hom ▷ ((p₄ ≫ e') ≫ e)) ≫ (A₀ ≫ p₀) ◁ (Z.inv ▷ e)) ⊗≫
          (q₄ ≫ A₀) ◁ ε₀.hom ▷ ((r₀ ≫ r₁) ≫ e) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ η₄.hom ⊗≫ (q₄ ≫ p₄) ◁ ηe.hom ⊗≫ q₄ ◁ Z.inv ▷ e ⊗≫
          q₄ ◁ (𝟙 A₀ ⊗≫ (η₀.hom ▷ A₀ ⊗≫ A₀ ◁ ε₀.hom) ⊗≫ 𝟙 A₀) ▷ ((r₀ ≫ r₁) ≫ e) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (η₄.hom ▷ 𝟙 Q ≫ (q₄ ≫ p₄) ◁ ηe.hom) ⊗≫ q₄ ◁ Z.inv ▷ e ⊗≫ 𝟙 _ := by
      rw [hl]; bicategory
    _ = 𝟙 _ ⊗≫ ηe.hom ⊗≫ (η₄.hom ▷ e' ⊗≫ q₄ ◁ Z.inv ⊗≫ 𝟙 (q₄ ≫ A₀ ≫ r₀ ≫ r₁)) ▷ e ⊗≫
          𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = _ := by
      rw [hT]; simp only [pasteUnit, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
        whiskerRightIso_hom]; bicategory

variable {bb₀ : Q ⟶ U'} {bb : W ⟶ U} {oA : U' ⟶ U} {ob : U ⟶ U'} {U₁ : B} {zq : U' ⟶ U₁}
  {Q₁ : U₁ ⟶ E} {Z₁ : B} {z₁ : U ⟶ Z₁} {z₂ : Z₁ ⟶ E}

/-- The source relation of the closed form. -/
theorem core_pentagon {wR : p₄ ≫ e' ≅ A₀ ≫ r₀ ≫ r₁} {cA : (r₀ ≫ r₁) ≫ e ≅ p₀ ≫ p₄}
    (hw : 𝟙 (p₀ ≫ p₄) ⊗≫ (p₀ ≫ p₄) ◁ ηe.hom ⊗≫ p₀ ◁ wR.hom ▷ e ⊗≫ ε₀.hom ▷ ((r₀ ≫ r₁) ≫ e) ⊗≫
        𝟙 ((r₀ ≫ r₁) ≫ e) = cA.inv)
    (nb : e' ≫ bb ≅ bb₀ ≫ oA) (bn : e ≫ bb₀ ≅ bb ≫ ob) {ηo : 𝟙 U' ≅ oA ≫ ob}
    (hβ : IsInverseSquare ηe ηo nb.symm bn.symm) (cX : (ob ≫ zq) ≫ Q₁ ≅ z₁ ≫ z₂) :
    𝟙 (p₀ ≫ p₄ ≫ bb₀ ≫ oA ≫ z₁ ≫ z₂) ⊗≫ p₀ ◁ (p₄ ◁ nb.inv) ▷ (z₁ ≫ z₂) ⊗≫
        p₀ ◁ wR.hom ▷ (bb ≫ z₁ ≫ z₂) ⊗≫ ε₀.hom ▷ ((r₀ ≫ r₁) ≫ bb ≫ z₁ ≫ z₂) ⊗≫
        𝟙 ((r₀ ≫ r₁) ≫ bb ≫ z₁ ≫ z₂) =
      𝟙 (p₀ ≫ p₄ ≫ bb₀ ≫ oA ≫ z₁ ≫ z₂) ≫
        p₀ ◁ p₄ ◁ bb₀ ◁ (whiskerLeftIso oA (cX.symm ≪≫ α_ ob zq Q₁) ≪≫
          (α_ _ _ _).symm ≪≫ whiskerRightIso ηo.symm (zq ≫ Q₁) ≪≫ λ_ _).hom ≫
        (Iso.refl _ ≪⊗≫ whiskerLeftIso ((r₀ ≫ r₁) ≫ bb) cX.symm ≪⊗≫
          whiskerRightIso (whiskerLeftIso (r₀ ≫ r₁) bn.symm) (zq ≫ Q₁) ≪⊗≫
          whiskerRightIso cA (bb₀ ≫ zq ≫ Q₁) ≪⊗≫ Iso.refl _).symm.hom := by
  let L : p₀ ≫ p₄ ≫ bb₀ ≫ oA ⟶ (r₀ ≫ r₁) ≫ bb :=
    𝟙 _ ⊗≫ p₀ ◁ p₄ ◁ nb.inv ⊗≫ p₀ ◁ wR.hom ▷ bb ⊗≫ ε₀.hom ▷ ((r₀ ≫ r₁) ≫ bb) ⊗≫ 𝟙 ((r₀ ≫ r₁) ≫ bb)
  have h₁ : nb.inv ▷ ob ⊗≫ e' ◁ bn.inv ⊗≫ 𝟙 (e' ≫ e ≫ bb₀) =
      𝟙 _ ⊗≫ bb₀ ◁ ηo.inv ⊗≫ ηe.hom ▷ bb₀ ⊗≫ 𝟙 (e' ≫ e ≫ bb₀) := by
    have h₂ := congrArg (bb₀ ◁ ηo.inv ≫ ·) hβ
    simp only [pasteNat, idNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom] at h₂
    symm
    calc
      _ = 𝟙 _ ⊗≫ (bb₀ ◁ ηo.inv ≫ ((ρ_ bb₀).hom ≫ (λ_ bb₀).inv) ≫ ηe.hom ▷ bb₀) ⊗≫
            𝟙 (e' ≫ e ≫ bb₀) := by bicategory
      _ = 𝟙 _ ⊗≫ bb₀ ◁ (ηo.inv ≫ ηo.hom) ⊗≫ nb.inv ▷ ob ⊗≫ e' ◁ bn.inv ⊗≫
            𝟙 (e' ≫ e ≫ bb₀) := by
        rw [← h₂]; bicategory
      _ = _ := by rw [Iso.inv_hom_id]; bicategory
  have hX : 𝟙 _ ⊗≫ (p₀ ≫ p₄ ≫ bb₀) ◁ ηo.inv ⊗≫ cA.inv ▷ bb₀ ⊗≫ (r₀ ≫ r₁) ◁ bn.hom =
      𝟙 ((p₀ ≫ p₄ ≫ bb₀) ≫ oA ≫ ob) ⊗≫ L ▷ ob ⊗≫ 𝟙 ((r₀ ≫ r₁) ≫ bb ≫ ob) := by
    rw [← hw]
    symm
    calc
      _ = 𝟙 _ ⊗≫ (p₀ ≫ p₄) ◁ nb.inv ▷ ob ⊗≫ p₀ ◁ wR.hom ▷ (bb ≫ ob) ⊗≫
            ε₀.hom ▷ ((r₀ ≫ r₁) ≫ bb ≫ ob) ⊗≫ (r₀ ≫ r₁) ◁ (bn.inv ≫ bn.hom) ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id]; simp only [L]; bicategory
      _ = 𝟙 _ ⊗≫ (p₀ ≫ p₄) ◁ nb.inv ▷ ob ⊗≫ p₀ ◁ wR.hom ▷ (bb ≫ ob) ⊗≫
            (ε₀.hom ▷ ((r₀ ≫ r₁) ≫ bb ≫ ob) ≫ 𝟙 o ◁ ((r₀ ≫ r₁) ◁ bn.inv)) ⊗≫
            (r₀ ≫ r₁) ◁ bn.hom ⊗≫ 𝟙 _ := by
        bicategory
      _ = 𝟙 _ ⊗≫ (p₀ ≫ p₄) ◁ nb.inv ▷ ob ⊗≫ p₀ ◁ (wR.hom ▷ (bb ≫ ob) ≫
            (A₀ ≫ (r₀ ≫ r₁)) ◁ bn.inv) ⊗≫ ε₀.hom ▷ ((r₀ ≫ r₁) ≫ e ≫ bb₀) ⊗≫
            (r₀ ≫ r₁) ◁ bn.hom ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ (p₀ ≫ p₄) ◁ (nb.inv ▷ ob ⊗≫ e' ◁ bn.inv ⊗≫ 𝟙 (e' ≫ e ≫ bb₀)) ⊗≫
            p₀ ◁ wR.hom ▷ (e ≫ bb₀) ⊗≫ ε₀.hom ▷ ((r₀ ≫ r₁) ≫ e ≫ bb₀) ⊗≫
            (r₀ ≫ r₁) ◁ bn.hom ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
      _ = _ := by rw [h₁]; bicategory
  simp only [Iso.symm_hom, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, bicategoricalIsoComp,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv,
    Iso.refl_inv]
  symm
  calc
    _ = 𝟙 _ ⊗≫ (p₀ ≫ p₄ ≫ bb₀ ≫ oA) ◁ cX.inv ⊗≫
          (𝟙 ((p₀ ≫ p₄ ≫ bb₀) ≫ oA ≫ ob) ⊗≫ (p₀ ≫ p₄ ≫ bb₀) ◁ ηo.inv ⊗≫ cA.inv ▷ bb₀ ⊗≫
            (r₀ ≫ r₁) ◁ bn.hom) ▷ (zq ≫ Q₁) ⊗≫
          ((r₀ ≫ r₁) ≫ bb) ◁ cX.hom ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ ((p₀ ≫ p₄ ≫ bb₀ ≫ oA) ◁ cX.inv ≫ L ▷ ((ob ≫ zq) ≫ Q₁)) ⊗≫
          ((r₀ ≫ r₁) ≫ bb) ◁ cX.hom ⊗≫ 𝟙 _ := by
      rw [hX]; bicategory
    _ = 𝟙 _ ⊗≫ L ▷ (z₁ ≫ z₂) ⊗≫ ((r₀ ≫ r₁) ≫ bb) ◁ (cX.inv ≫ cX.hom) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; simp only [L]; bicategory

end Pentagon

end FarTopology.Fusion
