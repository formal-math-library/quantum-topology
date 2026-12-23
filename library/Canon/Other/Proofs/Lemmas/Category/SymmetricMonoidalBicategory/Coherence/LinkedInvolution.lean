import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ExchangeChart
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ExchangeToEnd
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Laws

/-!
# The cancellation of opposite exchanges is linked

A pick carried back through two opposite exchanges returns to itself, and the square it leaves is
natural to the trivial one along the involution. At the two exchanged letters this is the triangle
identity of the involution, further right it is the naturality of the involution.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory

universe w v u o

section

variable {M : Type u} [Bicategory.{w, v} M] {a a' b b' : M}

/-- Transposing a square changed on its other two sides is compatible with doing nothing. -/
theorem isCompatible_changeSides_symm {u u' : a ⟶ b} {v v' : a' ⟶ b'} {f : a ⟶ a'} {g : b ⟶ b'}
    (p : u ≅ u') (q : v ≅ v') (s : BicatSquare u v f g) :
    BicatSquare.IsCompatible s
      (Iso.symm (BicatSquare.changeSides (u := f) (v := g) p q s.symm) : BicatSquare u' v' f g)
      p q := by
  simp [BicatSquare.IsCompatible]

/-- Two triangles composing to a cancellation give squares composing to a trivial one. -/
theorem isNatural_comp_triangles {c : M} {u : a ⟶ c} {v : b ⟶ c} {f : a ⟶ b} {f' : b ⟶ a}
    (φ : f ≫ v ≅ u) (ψ : f' ≫ u ≅ v) (θ : f ≫ f' ≅ 𝟙 a)
    (h : (α_ f f' u).hom ≫ f ◁ ψ.hom ≫ φ.hom = θ.hom ▷ u ≫ (λ_ u).hom) :
    BicatSquare.IsNatural
      (BicatSquare.comp (φ ≪≫ (ρ_ u).symm : BicatSquare u v f (𝟙 c))
        (ψ ≪≫ (ρ_ v).symm : BicatSquare v u f' (𝟙 c)))
      (BicatSquare.idSides u) θ.hom (λ_ (𝟙 c)).hom := by
  simp only [BicatSquare.IsNatural]
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc
    _ = (θ.hom ▷ u ≫ (λ_ u).hom) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [← h]; bicategory

end

/-- A cancellation tensored on the right, without the comparison of identities. -/
theorem compTensorRight_cancel {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
    {a b : M} {f : a ⟶ b} {g : b ⟶ a} (p : f ≫ g ≅ 𝟙 a) (c : M) :
    (compTensorRight f g c).hom ≫ tensorHom₂ p.hom (𝟙 (𝟙 c)) =
      (cancelTensorRight p c).hom ≫ (tensorId a c).inv := by
  simp

namespace SwapWord

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {O : Type o} {obj : O → M}

/-- Two squares with triangles for sides compose to the trivial square of an empty word. -/
theorem triangles_linked {x : O} {L L₂ : List O} {R : List O} {Q : Pick x L R} {P : Pick x L₂ R}
    {f : nest obj L ⟶ nest obj L₂} {f' : nest obj L₂ ⟶ nest obj L}
    (φ : f ≫ P.eval obj ≅ Q.eval obj) (ψ : f' ≫ Q.eval obj ≅ P.eval obj) (θ : f ≫ f' ≅ 𝟙 _)
    (h : (α_ f f' (Q.eval obj)).hom ≫ f ◁ ψ.hom ≫ φ.hom =
      θ.hom ▷ Q.eval obj ≫ (λ_ (Q.eval obj)).hom) :
    BicatSquare.IsNatural
      (BicatSquare.changeSides (Iso.refl _) (compTensorRight (𝟙 (nest obj R)) (𝟙 _) (obj x))
        (BicatSquare.comp
          (BicatSquare.changeSides (Iso.refl _) (tensorId _ _).symm
            (φ ≪≫ (ρ_ _).symm : BicatSquare (Q.eval obj) (P.eval obj) f (𝟙 _)))
          (BicatSquare.changeSides (Iso.refl _) (tensorId _ _).symm
            (ψ ≪≫ (ρ_ _).symm : BicatSquare (P.eval obj) (Q.eval obj) f' (𝟙 _)))))
      (BicatSquare.changeSides (Iso.refl _) (tensorId _ _).symm
        (BicatSquare.idSides (Q.eval obj)))
      θ.hom (tensorHom₂ (λ_ (𝟙 (nest obj R))).hom (𝟙 (𝟙 (obj x)))) := by
  rw [BicatSquare.comp_changeSides_left, BicatSquare.comp_changeSides_right,
    BicatSquare.changeSides_changeSides, BicatSquare.changeSides_changeSides]
  refine (isNatural_comp_triangles φ ψ θ h).changeSides (by simp) ?_
  rw [compTensorRight_leftUnitor, Iso.trans_hom, Iso.trans_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
    ← comp_whiskerRight_assoc, Iso.symm_hom, Iso.inv_hom_id]
  simp

/-- The move cancelling two opposite exchanges links. -/
theorem isLinked_involution (x y : O) (L : List O) :
    IsLinked (obj := obj) ((SwapMove.involution x y L).eval obj) := by
  intro z L' P
  cases P with
  | head =>
    simp only [pull]
    exact .mk (.leftUnit _)
      (triangles_linked (Q := Pick.head (x := x) (y :: L)) (P := Pick.tail y (Pick.head L))
        (swapHeadToEnd (obj x) (obj y) (nest obj L)) (swapHeadSndToEnd (obj y) (obj x) (nest obj L))
        (swapHeadInvolution (obj x) (obj y) (nest obj L)) (swapHeadSndToEnd_toEnd _ _ _))
  | tail _ P =>
    cases P with
    | head =>
      simp only [pull]
      exact .mk (.leftUnit _)
        (triangles_linked (Q := Pick.tail x (Pick.head (x := y) L)) (P := Pick.head (x :: L))
          (swapHeadSndToEnd (obj x) (obj y) (nest obj L))
          (swapHeadToEnd (obj y) (obj x) (nest obj L))
          (swapHeadInvolution (obj x) (obj y) (nest obj L)) (toEnd_swapHeadSndToEnd _ _ _))
    | tail _ P =>
      refine .mk (.involution x y _) ?_
      have k₁ := (swapHeadInvolution_natural (𝟙 (obj x)) (𝟙 (obj y)) (P.eval obj)).isNatural_symm
      rw [BicatSquare.paste_symm] at k₁
      have k := k₁.paste (swapHeadChart_involution (obj x) (obj y) (nest obj _) (obj z))
      have hxy := isCompatible_changeSides_symm (P.evalTailTail obj x y).symm
        (P.evalTailTail obj y x).symm
        (BicatSquare.paste (swapHeadNat (𝟙 (obj x)) (𝟙 (obj y)) (P.eval obj)).symm
          (swapHeadChart (obj x) (obj y) (nest obj _) (obj z)))
      have hyx := isCompatible_changeSides_symm (P.evalTailTail obj y x).symm
        (P.evalTailTail obj x y).symm
        (BicatSquare.paste (swapHeadNat (𝟙 (obj y)) (𝟙 (obj x)) (P.eval obj)).symm
          (swapHeadChart (obj y) (obj x) (nest obj _) (obj z)))
      rw [BicatSquare.comp_paste] at k
      have hid :
          (BicatSquare.id (tensorHom (𝟙 (obj x)) (tensorHom (𝟙 (obj y)) (P.eval obj)))).symm =
          BicatSquare.idSides _ := rfl
      erw [hid, BicatSquare.paste_idSides] at k
      have k' := k.congr (hxy.comp hyx)
        (BicatSquare.isCompatible_idSides (P.evalTailTail obj x y).symm)
      exact BicatSquare.IsNatural.changeSides (A := Iso.refl _) (A₁ := Iso.refl _) k'
        ((Category.id_comp _).trans (Category.comp_id _).symm)
        (compTensorRight_cancel (swapHeadInvolution (obj x) (obj y) (nest obj _)) (obj z))

end SwapWord

end Canon.SymmetricMonoidalBicategoryData
