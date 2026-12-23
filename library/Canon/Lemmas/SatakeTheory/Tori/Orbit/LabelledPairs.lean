import Canon.Lemmas.InfinityCat.SectionKan.SlotTransport
import Canon.Lemmas.SatakeTheory.Tori.Orbit.NewLabels

/-!
# Objects with labels

An object of a family over an operator and a set of labels under those of its module form a pair
over the operators with labels.  When the colours beside the module are forgotten, these pairs move
along the morphisms to the module alone.

## Main definitions and results

* `SatakeTheory.withLabels`: the pairs.
* `SatakeTheory.exists_withLabels_toModuleAlone`: their transport.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  LanglandsStatement

noncomputable section

namespace SatakeTheory

section Pairs

variable {L X K S : SSet.{w}} {f : X ⟶ S} {g : K ⟶ S}

/-- Two maps with the same image in the base, as a map to the pairs of simplices. -/
def matchedPair (a : L ⟶ X) (b : L ⟶ K) (h : a ≫ f = b ≫ g) : L ⟶ matchedPairs f g :=
  Subcomplex.lift (CartesianMonoidalCategory.lift a b) (by
    rintro n _ ⟨x, rfl⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h n) x)

theorem matchedPair_fst (a : L ⟶ X) (b : L ⟶ K) (h : a ≫ f = b ≫ g) :
    matchedPair a b h ≫ (matchedPairs f g).ι ≫ fst _ _ = a :=
  rfl

theorem matchedPair_snd (a : L ⟶ X) (b : L ⟶ K) (h : a ≫ f = b ≫ g) :
    matchedPair a b h ≫ (matchedPairs f g).ι ≫ snd _ _ = b :=
  rfl

theorem matchedPairs_hom_ext {φ ψ : L ⟶ matchedPairs f g}
    (h₁ : φ ≫ (matchedPairs f g).ι ≫ fst _ _ = ψ ≫ (matchedPairs f g).ι ≫ fst _ _)
    (h₂ : φ ≫ (matchedPairs f g).ι ≫ snd _ _ = ψ ≫ (matchedPairs f g).ι ≫ snd _ _) : φ = ψ :=
  (cancel_mono (matchedPairs f g).ι).1 (CartesianMonoidalCategory.hom_ext _ _
    ((Category.assoc _ _ _).trans (h₁.trans (Category.assoc _ _ _).symm))
    ((Category.assoc _ _ _).trans (h₂.trans (Category.assoc _ _ _).symm)))

end Pairs

variable {E N : SSet.{w}} {q : E ⟶ nerve PlainOperator.{w}}

/-- Objects over an operator with labels. -/
def withLabels {X : PlainOperator.{w}} {i : N ⟶ E} (hi : i ≫ q = SSet.const (nerveEquiv.symm X)) :
    nerve (NewLabels.{w} X.size) ⊗ N ⟶ matchedPairs q (nerveMap LabelledOperator.proj) :=
  matchedPair (snd _ _ ≫ i) (fst _ _ ≫ nerveMap (NewLabels.over X))
    ((Category.assoc _ _ _).trans (congrArg (snd _ _ ≫ ·) hi))

theorem withLabels_fst {X : PlainOperator.{w}} {i : N ⟶ E}
    (hi : i ≫ q = SSet.const (nerveEquiv.symm X)) :
    withLabels hi ≫ (matchedPairs _ _).ι ≫ fst _ _ = snd _ _ ≫ i :=
  matchedPair_fst _ _ _

theorem withLabels_snd {X : PlainOperator.{w}} {i : N ⟶ E}
    (hi : i ≫ q = SSet.const (nerveEquiv.symm X)) :
    withLabels hi ≫ (matchedPairs _ _).ι ≫ snd _ _ = fst _ _ ≫ nerveMap (NewLabels.over X) :=
  matchedPair_snd _ _ _

/-- Objects over an operator with labels, when the colours beside the module are forgotten. -/
theorem exists_withLabels_toModuleAlone {X : PlainOperator.{w}} {i i₀ : N ⟶ E}
    (hi : i ≫ q = SSet.const (nerveEquiv.symm X))
    (hi₀ : i₀ ≫ q = SSet.const (nerveEquiv.symm (PlainOperator.moduleObject X.size)))
    {H : N ⊗ Δ[1] ⟶ E} (hH : IsCoCartesianTransformation q (nerve.edgeMk X.toModule).edge H)
    (h₀ : ι₀ ≫ H = i) (h₁ : ι₁ ≫ H = i₀) :
    ∃ M : (nerve (NewLabels.{w} X.size) ⊗ N) ⊗ Δ[1] ⟶
        (matchedPairs q (nerveMap LabelledOperator.proj) : SSet.{w}),
      M ≫ (matchedPairs _ _).ι ≫ snd _ _ =
        fst _ _ ▷ Δ[1] ≫ nerveHomotopy (NewLabels.toModuleAlone X) ∧
      ι₀ ≫ M = withLabels hi ∧ ι₁ ≫ M = withLabels hi₀ ∧ ∀ k, IsCoCartesianEdge q
        (SSet.yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const k) (𝟙 Δ[1]) ≫ M)).1.1 := by
  have h : nerveHomotopy (NewLabels.toModuleAlone X) ≫ nerveMap LabelledOperator.proj =
      snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk X.toModule).edge :=
    (nerveHomotopy_whiskerRight _ _).trans
      (InfinityCat.nerveHomotopy_const_map (J := NewLabels.{w} X.size) X.toModule)
  have h' : (snd (nerve (NewLabels.{w} X.size)) _ ▷ Δ[1] ≫ H) ≫ q = (fst _ _ ▷ Δ[1] ≫
      nerveHomotopy (NewLabels.toModuleAlone X)) ≫ nerveMap LabelledOperator.proj := by
    rw [Category.assoc, Category.assoc, h, hH.1, whiskerRight_snd_assoc, whiskerRight_snd_assoc]
  refine ⟨matchedPair _ _ h', matchedPair_snd _ _ h', matchedPairs_hom_ext ?_ ?_,
    matchedPairs_hom_ext ?_ ?_, fun k => ?_⟩
  · rw [Category.assoc, matchedPair_fst, withLabels_fst, ι₀_comp_assoc, h₀]
  · rw [Category.assoc, matchedPair_snd, withLabels_snd, ι₀_comp_assoc, ι₀_nerveHomotopy]
  · rw [Category.assoc, matchedPair_fst, withLabels_fst, ι₁_comp_assoc, h₁]
  · rw [Category.assoc, matchedPair_snd, withLabels_snd, ι₁_comp_assoc, ι₁_nerveHomotopy]
  · have h := congrArg (fun φ => SSet.yonedaEquiv
      (CartesianMonoidalCategory.lift (SSet.const k) (𝟙 Δ[1]) ≫ φ)) (matchedPair_fst _ _ h')
    refine cast (congrArg (IsCoCartesianEdge q) (Eq.trans ?_ h.symm)) (hH.2 k.2)
    rw [lift_whiskerRight_assoc, const_comp]
    rfl

end SatakeTheory
