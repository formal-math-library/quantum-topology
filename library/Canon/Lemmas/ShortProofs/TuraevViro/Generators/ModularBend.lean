/-
In a model of the modular presentation every word is represented through values out of the unit.
-/
import Canon.Lemmas.BordismPresentation.Generation.Cusp
import Canon.Lemmas.ShortProofs.TuraevViro.Generators.Bend

/-!
# Bending in models of the modular presentation

The circle bent by `Δ ∘ u` and `e ∘ m` has both cusps isomorphic to identities: one by the cusp
of the modular relations, the other because it is the right adjoint of the first.  So values on
sentences out of the unit represent every word, between any two models.

## Main results

* `ShortProofs.TuraevViroExtended.paragraphIsomorphic_bendCusp'`: the second cusp.
* `ShortProofs.TuraevViroExtended.SentenceValues.represented_modular`: the representation.
-/

universe w v u₁ w' v' u₁' u

open CategoryTheory Bicategory RibbonGen₁ BordismPresentation.Generation

namespace ShortProofs.TuraevViroExtended

section Model

variable {N : SymMonBicat.{w, v, u₁}} (ψ : ModularModel.modularRelations.{u}.Model N)

/-- The cusp beside a word is paragraph-isomorphic to the identity. -/
theorem paragraphIsomorphic_bendCusp (z : FreeMonoidalCategory PUnit.{u + 1}) :
    ParagraphIsomorphic N ψ.obj ψ.hom ψ.hom₂
      (bendCusp (Δ.comp RibbonGen₁.u) (e.comp RibbonGen₁.m) z) (.id (z.tensor A)) :=
  bend_paragraphIsomorphic_id (Δ.comp RibbonGen₁.u) (e.comp RibbonGen₁.m)
    (paragraphIsomorphic_cusp ψ) z

/-- The opposite cusp, as the right adjoint of the cusp, is paragraph-isomorphic to the
identity. -/
theorem paragraphIsomorphic_bendCusp' (z : FreeMonoidalCategory PUnit.{u + 1}) :
    ParagraphIsomorphic N ψ.obj ψ.hom ψ.hom₂
      (bendCusp' (Δ.comp RibbonGen₁.u) (e.comp RibbonGen₁.m) z) (.id (z.tensor A)) := by
  obtain ⟨_, hm⟩ := exists_adjunction_pants ψ
  obtain ⟨_, hu⟩ := exists_adjunction_cup ψ
  obtain ⟨_, hd⟩ := exists_adjunction_of_zigzags ψ Δ RibbonGen₁.m .epsilonDagger .etaDagger
    (.inl (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))
    (.inl (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))
  obtain ⟨_, he⟩ := exists_adjunction_of_zigzags ψ e RibbonGen₁.u .muDagger .nuDagger
    (.inl (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))
    (.inl (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))
  have sym {p q : FreeMonoidalCategory PUnit.{u + 1}}
      (s : BinaryWord₁.Symbol PUnit.{u + 1} p q) :
      ∃ adj, IsParagraphAdjunction N ψ.obj ψ.hom ψ.hom₂
        (.word (.sym s)) (.word (.symInv s)) adj := by
    obtain ⟨adj, hη, hε⟩ := exists_symbol_adjunction (N := N) (o := ψ.obj) s
    exact ⟨adj, hη ▸ IsParagraphValue.sym (.unit s), hε ▸ IsParagraphValue.sym (.counit s)⟩
  have symInv {p q : FreeMonoidalCategory PUnit.{u + 1}}
      (s : BinaryWord₁.Symbol PUnit.{u + 1} p q) :
      ∃ adj, IsParagraphAdjunction N ψ.obj ψ.hom ψ.hom₂
        (.word (.symInv s)) (.word (.sym s)) adj := by
    obtain ⟨adj, hη, hε⟩ := exists_symbol_adjunction (N := N) (o := ψ.obj) s
    obtain ⟨adj', hη', hε'⟩ := exists_reversed_adjunction _ _ adj hη hε
    exact ⟨adj', hη' ▸ IsParagraphValue.symInv (.counit _), hε' ▸ IsParagraphValue.symInv (.unit _)⟩
  obtain ⟨_, hr⟩ := sym (.rightUnitor z)
  obtain ⟨_, hαi⟩ := symInv (.assoc z A A)
  obtain ⟨_, hα⟩ := sym (.assoc (z.tensor A) A A)
  obtain ⟨_, hr'⟩ := symInv (.rightUnitor (z.tensor A))
  have hB := ((hr.comp ((IsParagraphAdjunction.id z).tensor (hu.comp hd))).comp hαi).tensor
    (IsParagraphAdjunction.id A)
  have hK := ((hB.comp hα).comp ((IsParagraphAdjunction.id (z.tensor A)).tensor
    (hm.comp he))).comp hr'
  have key := hK.rightAdjoint_paragraphIsomorphic (IsParagraphAdjunction.id (z.tensor A))
    (paragraphIsomorphic_bendCusp ψ z)
  exact (((ParagraphIsomorphic.assoc _ _ _).symm.tensor (ParagraphIsomorphic.refl _)).comp
    (ParagraphIsomorphic.refl _)).trans ((ParagraphIsomorphic.assoc _ _ _).symm.trans
      ((ParagraphIsomorphic.assoc _ _ _).symm.trans key))

end Model

variable {N : SymMonBicat.{w, v, u₁}} {M : SymMonBicat.{w', v', u₁'}}
  {ψN : ModularModel.modularRelations.{u}.Model N} {ψM : ModularModel.modularRelations.{u}.Model M}

/-- **Representability in models of the modular presentation.** -/
theorem SentenceValues.represented_modular
    (τ : SentenceValues (fun e => ψN.hom₂ e) (fun e => ψM.hom₂ e))
    (a : FreeMonoidalCategory PUnit.{u + 1}) : τ.Represented a :=
  τ.represented (fun _ z hz => hz.tensor (Δ.comp RibbonGen₁.u) (e.comp RibbonGen₁.m)
    (let ⟨i, _⟩ := paragraphIsomorphic_bendCusp ψN z; ⟨i⟩)
    (let ⟨i, _⟩ := paragraphIsomorphic_bendCusp ψM z; ⟨i⟩)
    fun b => let ⟨i, _⟩ := paragraphIsomorphic_bendCusp' ψM b; ⟨i⟩) a

end ShortProofs.TuraevViroExtended
