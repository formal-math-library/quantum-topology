import Canon.Lemmas.Tangle.ProductWords
import Canon.Lemmas.Tangle.Ribbon.Stacking
import Canon.Lemmas.Tangle.Ribbon.TwistBlock
import Canon.Lemmas.Tangle.SlabOf

/-!
# The class of a word of slabs

For stacking and juxtaposition of classes of framed tangles, `G : TangleB.FramedHom.Stacking`,
the class `G.wordClass W h` of a word of slabs is compatible with the operations on words:
concatenation is the composite (`wordClass_append`). On the side of the framed tangles, a
product of members of two classes is a member of their composite (`isClassOf_comp`), so that a
framed tangle that is a product of framed tangles with the classes of two words has the class
of the concatenated word (`isClassOf_wordClass_append`). In particular the classes of the words
of two adjacent parts of a framed tangle compose to the class of the part that they form
(`FramedTangleB.IsSlabOf.exists_isClassOf_wordClass_append`).
-/

open CategoryTheory MonoidalCategory Autonomous Autonomous.WordCat

namespace TangleB

namespace FramedHom

namespace Stacking

open RibbonCat

variable (G : Stacking)

/-- The class of a word depends only on its slabs. -/
theorem wordClass_congr {W W' : List (Slab sig)} (e : W = W') {v w : List Bool}
    (h : IsPath v W w) (h' : IsPath v W' w) : G.wordClass W h = G.wordClass W' h' :=
  G.model.path_congr e h h'

/-- The class of a concatenation of words is the composite of their classes. -/
theorem wordClass_append {W W' : List (Slab sig)} {u v w : List Bool} (h : IsPath u W v)
    (h' : IsPath v W' w) :
    G.wordClass (W ++ W') (h.append h') = G.comp (G.wordClass W h) (G.wordClass W' h') :=
  G.model.path_append h h'

/-- The class of a word of one slab is the class of the slab. -/
theorem wordClass_singleton (s : Slab sig) (h : IsPath s.src [s] s.tgt) :
    G.wordClass [s] h = G.slabClass s :=
  eq_of_heq (G.model.path_singleton s h)

/-- A product of members of two classes is a member of their composite. -/
theorem isClassOf_comp {u v w : List Bool} {f : FramedHom u v} {g : FramedHom v w}
    {a₁ c₁ a₂ c₂ a c : ℕ} {S : FramedTangleB a₁ c₁} {T : FramedTangleB a₂ c₂}
    {U : FramedTangleB a c} (hf : f.IsClassOf S) (hg : g.IsClassOf T) (hU : T.IsProduct S U) :
    (G.comp f g).IsClassOf U := by
  have hUe : U.HasEnds u w :=
    ⟨hU.1.botWord_eq.trans hf.1.1, hU.1.topWord_eq.trans hg.1.2⟩
  have hc : f.IsComp g (FramedHom.mk U hUe) :=
    ⟨a₁, c₁, a₂, c₂, a, c, S, T, U, hf, hg, FramedHom.isClassOf_mk U hUe, hU⟩
  rw [← (G.isComp_iff f g _).1 hc]
  exact FramedHom.isClassOf_mk U hUe

/-- A framed tangle that is the product of a member of the class of a word `W₂` on top of a
member of the class of a word `W₁` is a member of the class of `W₁ ++ W₂`. -/
theorem isClassOf_wordClass_append {W₁ W₂ : List (Slab sig)} {u v w : List Bool}
    {h₁ : IsPath u W₁ v} {h₂ : IsPath v W₂ w} {a₁ c₁ a₂ c₂ a c : ℕ} {T₁ : FramedTangleB a₁ c₁}
    {T₂ : FramedTangleB a₂ c₂} {T : FramedTangleB a c} (hT₁ : (G.wordClass W₁ h₁).IsClassOf T₁)
    (hT₂ : (G.wordClass W₂ h₂).IsClassOf T₂) (hT : T₂.IsProduct T₁ T) :
    (G.wordClass (W₁ ++ W₂) (h₁.append h₂)).IsClassOf T := by
  rw [G.wordClass_append h₁ h₂]
  exact G.isClassOf_comp hT₁ hT₂ hT

end Stacking

end FramedHom

end TangleB

namespace FramedTangleB

variable {a c a' c' a₁ c₁ a₂ c₂ : ℕ}

/-- The classes of the words of two adjacent parts compose to the class of the part that they
form. -/
theorem IsSlabOf.exists_isClassOf_wordClass_append (G : TangleB.FramedHom.Stacking)
    {T : FramedTangleB a c} {X₁ : FramedTangleB a₁ c₁} {X₂ : FramedTangleB a₂ c₂}
    {X : FramedTangleB a' c'} {z₀ ζ z₁ : ℝ} (h₁ : X₁.IsSlabOf T z₀ ζ)
    (h₂ : X₂.IsSlabOf T ζ z₁) (h : X.IsSlabOf T z₀ z₁) (h₀ : z₀ ≤ ζ) (hζ : ζ ≤ z₁)
    {w₁ w₂ : List (Slab TangleB.RibbonCat.sig)} {u₁ v₁ u₂ v₂ : List Bool}
    {hp₁ : IsPath u₁ w₁ v₁} {hp₂ : IsPath u₂ w₂ v₂}
    (hc₁ : (G.wordClass w₁ hp₁).IsClassOf X₁) (hc₂ : (G.wordClass w₂ hp₂).IsClassOf X₂) :
    ∃ hp : IsPath u₁ (w₁ ++ w₂) v₂, (G.wordClass (w₁ ++ w₂) hp).IsClassOf X := by
  have hprod := h₁.isProduct h₂ h h₀ hζ
  obtain rfl : v₁ = u₂ := hc₁.1.2.symm.trans (hprod.1.botWord_eq_topWord.symm.trans hc₂.1.1)
  exact ⟨hp₁.append hp₂, G.isClassOf_wordClass_append hc₁ hc₂ hprod⟩

end FramedTangleB
