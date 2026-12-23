import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.SchemeSmall
import Canon.StatementNotions.WebsterWilliamson.ConstantSheaf

/-!
# Constant sheaves on a quotient stack and constant presheaves

Near every point a locally constant function is constant. So the constant sheaves on a quotient
stack are the sheafifications of the constant presheaves.

## Main definitions and results

* `WebsterWilliamson.Weil.constantFunctions`: the constant functions are locally constant.
* `WebsterWilliamson.Weil.nonempty_constantSheaf_iso`: the constant sheaves are those of Mathlib.
-/

open CategoryTheory

noncomputable section

namespace WebsterWilliamson.Weil

open QuotientStack

variable {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsSeparable k F]

/-- Near every point a section of a constant sheaf is constant. -/
theorem exists_comap_eq_const {X : Type} {p : LisseEtale S F}
    (s : LocallyConstant (PrimeSpectrum p.ring) X) (P : PrimeSpectrum p.ring) :
    ∃ (q : LisseEtale S F) (f : q ⟶ p) (Q : PrimeSpectrum q.ring), LisseEtale.IsEtale f ∧
      spectrumMap f Q = P ∧ s.comap (spectrumMap f) = .const _ (s P) := by
  obtain ⟨U, hU, hP, hs⟩ := s.isLocallyConstant.exists_open P
  obtain ⟨_, ⟨a, rfl⟩, ha, haU⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hP hU
  let B := Localization.Away a
  have : Algebra.Etale p.ring B := .of_isLocalizationAway a
  have h := PrimeSpectrum.localization_away_comap_range B a
  obtain ⟨Q, hQ⟩ := h.ge ha
  exact ⟨p.ofEtale B, p.ofEtaleMap B, Q, p.isEtale_ofEtaleMap B, hQ,
    LocallyConstant.ext fun T ↦ hs _ (haU (h.le ⟨T, rfl⟩))⟩

variable (S F) (R : Type) [CommRing R]

/-- The constant functions among the locally constant ones. -/
def constantFunctions : Functor.const (LisseEtale S F)ᵒᵖ ⟶
    constantSheaf S F R ⋙ sheafToPresheaf (lisseEtaleTopology S F) (ModuleCat.{0} R) where
  app _ := { app _ := ModuleCat.ofHom (LocallyConstant.constₗ R) }

instance (M : ModuleCat.{0} R) :
    Presheaf.IsLocallyInjective (lisseEtaleTopology S F) ((constantFunctions S F R).app M) where
  equalizerSieve_mem {p} x y h P := by
    obtain rfl : x = y :=
      DFunLike.congr_fun (F := LocallyConstant (PrimeSpectrum p.unop.ring) M) h P
    exact ⟨_, 𝟙 _, rfl, .id, P, rfl⟩

instance (M : ModuleCat.{0} R) :
    Presheaf.IsLocallySurjective (lisseEtaleTopology S F) ((constantFunctions S F R).app M) where
  imageSieve_mem {p} s P := by
    let s' : LocallyConstant (PrimeSpectrum p.ring) M := s
    obtain ⟨q, f, Q, hf, hQ, hs⟩ := exists_comap_eq_const s' P
    exact ⟨q, f, ⟨s' P, hs.symm⟩, hf, Q, hQ⟩

/-- The constant sheaves are those of Mathlib, the sheaves that belong to the constant
presheaves. -/
theorem nonempty_constantSheaf_iso : Nonempty (constantSheaf S F R ≅
    CategoryTheory.constantSheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)) := by
  have : (lisseEtaleTopology S F).WEqualsLocallyBijective (ModuleCat.{0} R) := .ofEssentiallySmall _
  let φ := Functor.whiskerRight (constantFunctions S F R)
    (presheafToSheaf (lisseEtaleTopology S F) (ModuleCat.{0} R))
  have (M : ModuleCat.{0} R) : IsIso (φ.app M) := ((lisseEtaleTopology S F).W_iff _).1
    ((lisseEtaleTopology S F).W_of_isLocallyBijective ((constantFunctions S F R).app M))
  have : IsIso φ := NatIso.isIso_of_isIso_app _
  exact ⟨(Functor.isoWhiskerLeft (constantSheaf S F R)
    (asIso (sheafificationAdjunction _ _).counit)).symm ≪≫ (asIso φ).symm⟩

end WebsterWilliamson.Weil
