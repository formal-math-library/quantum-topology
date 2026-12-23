import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.AdicConstant

/-!
# Maps of constant sheaves

On a connected quotient stack, maps of constant sheaves are maps of their values.

## Main definitions

* `WebsterWilliamson.Weil.fullyFaithfulConstantSheaf`
-/

open CategoryTheory Opposite

noncomputable section

namespace WebsterWilliamson.Weil

open QuotientStack

variable {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsSeparable k F] {R : Type} [CommRing R]

/-- If all schemes over a quotient stack have maps to a connected one, then maps of constant sheaves
are maps of their values. -/
def fullyFaithfulConstantSheaf {p₀ : LisseEtale S F} [ConnectedSpace (PrimeSpectrum p₀.ring)]
    (h : ∀ p, Nonempty (p ⟶ p₀)) : (constantSheaf S F R).FullyFaithful where
  preimage {M N} f := ModuleCat.ofHom
    ((LocallyConstant.evalₗ R (Classical.arbitrary (PrimeSpectrum p₀.ring))).comp
      ((f.hom.app (op p₀)).hom.comp (LocallyConstant.constₗ R)))
  map_preimage {M N} f := by
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦ ModuleCat.hom_ext
      (LinearMap.ext fun (s : LocallyConstant (PrimeSpectrum p.unop.ring) M) ↦
        LocallyConstant.ext fun P ↦ ?_)))
    obtain ⟨q, g, -, ⟨Q, rfl⟩, h'⟩ := exists_isEtale_const s P
    obtain ⟨a⟩ := h q
    let x : LocallyConstant (PrimeSpectrum p₀.ring) M := .const _ (s (spectrumMap g Q))
    have h₁ : s.comap (spectrumMap g) = x.comap (spectrumMap a) := LocallyConstant.ext h'
    have h₂ := congr($(f.hom.naturality g.op) s)
    have h₃ := congr($(f.hom.naturality a.op) x)
    have h₄ := (h₃.symm.trans ((congrArg (f.hom.app (op q)) h₁.symm).trans h₂))
    have h₅ := DFunLike.congr_fun (F := LocallyConstant (PrimeSpectrum q.ring) N) h₄ Q
    let y : LocallyConstant (PrimeSpectrum p₀.ring) N := f.hom.app (op p₀) x
    exact (y.apply_eq_of_preconnectedSpace _ _).trans h₅
  preimage_map f := rfl

end WebsterWilliamson.Weil
