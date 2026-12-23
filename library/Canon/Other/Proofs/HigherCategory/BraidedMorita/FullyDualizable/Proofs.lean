import Canon.Other.Proofs.HigherCategory.BraidedMorita.FullyDualizable
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BraidedFusion.FullyDualizable

/-!
# Proof: braided fusion categories are fully dualizable
-/

namespace Canon

universe w

/-- In characteristic zero the braided fusion collection is closed under products and all
compositions and is fully dualizable.

Route: Theorem 1.10 of Brochier, Jordan and Snyder, proved there as Definition-Proposition 4.8 with
Theorems 5.16 and 5.21. Closure is `BraidedMoritaCells.braidedFusion_isClosed`; departure:
the facts quoted there from Douglas, Schommer-Pries and Snyder and from Etingof, Nikshych and
Ostrik are proved directly for the ind-completed categories, semisimplicity of products through
semisimple algebras and of balanced products through separable algebras, in characteristic zero.
Theorem 5.16 (1): `BraidedTensorCat.exists_fusionDuality`; (2): the opposite algebras,
`BraidedMoritaCells.exists_algebra_adjoints`; (3), through
Propositions 5.17, 5.18 and Lemma 5.19: `BraidedMoritaCells.exists_bimodule_adjoints`, with
right adjoints by reversal. Theorem 5.21: `exists_bimoduleFunctorAdjunctions`. -/
theorem braidedFusion_fullyDualizable_proved (k : Type w) [Field k] [CharZero k] :
    ∃ S : BraidedMoritaSubcategory k,
      S.toBraidedMoritaCells = BraidedMoritaCells.braidedFusion k ∧
        S.toBraidedMoritaCells.IsFullyDualizable :=
  ⟨⟨BraidedMoritaCells.braidedFusion k, BraidedMoritaCells.braidedFusion_isClosed k⟩, rfl,
    BraidedMoritaCells.braidedFusion_isFullyDualizable k⟩

end Canon
