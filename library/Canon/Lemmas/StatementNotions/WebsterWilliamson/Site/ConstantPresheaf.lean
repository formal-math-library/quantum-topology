import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.Small
import Canon.StatementNotions.WebsterWilliamson.Charts.LocallyConstant

/-!
# Constant and locally constant functions

The sheaf of the locally constant functions on a quotient stack belongs to the presheaf of the
constant functions. So its maps to a sheaf are those of the constant functions.

## Main definitions and results

* `WebsterWilliamson.QuotientStack.constantPresheaf`: the presheaf of the constant functions.
* `WebsterWilliamson.QuotientStack.bijective_constantHom`: the maps to a sheaf.
-/

open CategoryTheory

noncomputable section

namespace WebsterWilliamson.QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] (M : ℕᵒᵖ ⥤ ModuleCat.{0} R) (θ : Aut M)

instance (J : GrothendieckTopology (Chart S F)) : J.WEqualsLocallyBijective (ModuleCat.{0} R) :=
  .ofEssentiallySmall J

variable (S F) in
/-- The presheaf of the constant functions. -/
def constantPresheaf : (Chart S F)ᵒᵖ ⥤ ModuleCat.{0} R where
  obj p := M.obj (.op p.unop.level)
  map f := valueMap M θ f.unop
  map_id p := valueMap_id M θ p.unop
  map_comp f g := valueMap_comp M θ g.unop f.unop

/-- Constant functions are locally constant. -/
def constantHom : constantPresheaf S F M θ ⟶ locallyConstantPresheaf F M θ ∅ where
  app _ := ModuleCat.ofHom (LocallyConstant.constₗ R)

instance : Presheaf.IsLocallyInjective (etaleTopology S F) (constantHom (F := F) (S := S) M θ) where
  equalizerSieve_mem {p} x y h P := by
    obtain rfl : x = y := DFunLike.congr_fun (F := LocallyConstant (p.unop.locus ∅) _) h
      ⟨P, fun _ h ↦ h.elim⟩
    exact ⟨_, 𝟙 _, rfl, .id, P, rfl⟩

instance :
    Presheaf.IsLocallySurjective (etaleTopology S F) (constantHom (F := F) (S := S) M θ) where
  imageSieve_mem {p} s P := by
    let s' : LocallyConstant (p.locus ∅) (M.obj (.op p.level)) := s
    let Q : p.locus ∅ := ⟨P, fun _ h ↦ h.elim⟩
    obtain ⟨_, ⟨U, hU, rfl⟩, hPU, h⟩ :=
      (IsLocallyConstant.iff_exists_open _).1 s'.isLocallyConstant Q
    obtain ⟨_, ⟨a, rfl⟩, haP, ha⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hPU hU
    have : Algebra.Etale p.ring (Localization.Away a) := .of_isLocalizationAway a
    have e := PrimeSpectrum.localization_away_comap_range (Localization.Away a) a
    refine ⟨_, p.ofEtaleMap (Localization.Away a), ⟨valueMap M θ (p.ofEtaleMap _) (s' Q), ?_⟩,
      p.isEtale_ofEtaleMap _, e.ge haP⟩
    exact LocallyConstant.ext fun T ↦ congrArg (valueMap M θ (p.ofEtaleMap _))
      (h (Chart.locusMap ∅ (p.ofEtaleMap _) T) (ha (e.le ⟨T.1, rfl⟩))).symm

/-- The maps of the sheaf of the locally constant functions to a sheaf are those of the constant
functions. -/
theorem bijective_constantHom (E : Sheaf (etaleTopology S F) (ModuleCat.{0} R)) :
    Function.Bijective fun f : locallyConstantSheaf F M θ ∅ ⟶ E ↦ constantHom M θ ≫ f.hom :=
  ((etaleTopology S F).W_of_isLocallyBijective (constantHom M θ) E.obj E.2).comp
    (fullyFaithfulSheafToPresheaf _ _).homEquiv.bijective

end WebsterWilliamson.QuotientStack
