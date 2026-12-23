import Canon.Lemmas.StatementNotions.EtaleCohomology.Cartan.Acyclic
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.BaseChange
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.Small
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.TorsionSheaf
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.CategoryTheory.Sites.Equivalence

/-!
# Étale covers of charts

An étale morphism of charts of a quotient stack has base changes along all morphisms, and they are
functorial. So a finite family of étale morphisms that covers a chart `p` gives covers of all charts
over `p`, and sections of a quotient of sheaves lift to such covers.

## Main definitions

* `WebsterWilliamson.QuotientStack.etaleCoverFunctor`: the base changes of a family of étale
  morphisms.
* `WebsterWilliamson.QuotientStack.etaleCovers`: the covers by finite families of étale morphisms.

## Main results

* `WebsterWilliamson.QuotientStack.exists_etale_app_eq`: sections lift to étale covers.
* `WebsterWilliamson.QuotientStack.enoughCovers_etaleCovers`: there are enough étale covers.
-/

open CategoryTheory StatementNotions.EtaleCohomology Opposite

noncomputable section

namespace WebsterWilliamson.QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F]

namespace Chart.IsEtale

variable {p q : Chart S F} {f : q ⟶ p} (hf : IsEtale f)

/-- The base change of an étale morphism to a chart over its target. -/
def baseChange (E : Over p) : Chart S F := (hf.exists_isBaseChange E.hom).choose

/-- The projection to the chart. -/
def projection (E : Over p) : hf.baseChange E ⟶ E.left :=
  (hf.exists_isBaseChange E.hom).choose_spec.choose

/-- The projection to the source of the étale morphism. -/
def toSource (E : Over p) : hf.baseChange E ⟶ q :=
  (hf.exists_isBaseChange E.hom).choose_spec.choose_spec.choose

lemma isEtale_projection (E : Over p) : IsEtale (hf.projection E) :=
  (hf.exists_isBaseChange E.hom).choose_spec.choose_spec.choose_spec.1

lemma isBaseChange (E : Over p) : IsBaseChange (hf.projection E) (hf.toSource E) E.hom f :=
  (hf.exists_isBaseChange E.hom).choose_spec.choose_spec.choose_spec.2

lemma isPullback (E : Over p) : IsPullback (hf.projection E) (hf.toSource E) E.hom f :=
  (hf.isBaseChange E).isPullback (hf.isEtale_projection E) hf

/-- The map of base changes for a morphism of charts. -/
def baseChangeMap {E E' : Over p} (g : E ⟶ E') : hf.baseChange E ⟶ hf.baseChange E' :=
  (hf.isPullback E').lift (hf.projection E ≫ g.left) (hf.toSource E) (by
    rw [Category.assoc, Over.w, (hf.isPullback E).w])

lemma baseChangeMap_projection {E E' : Over p} (g : E ⟶ E') :
    hf.baseChangeMap g ≫ hf.projection E' = hf.projection E ≫ g.left :=
  (hf.isPullback E').lift_fst _ _ _

lemma baseChangeMap_toSource {E E' : Over p} (g : E ⟶ E') :
    hf.baseChangeMap g ≫ hf.toSource E' = hf.toSource E :=
  (hf.isPullback E').lift_snd _ _ _

lemma power_baseChangeMap {E E' : Over p} (g : E ⟶ E') :
    (hf.baseChangeMap g).power = g.left.power := by
  have h := congr(($(hf.baseChangeMap_projection g)).power)
  rwa [power_comp, power_comp, (hf.isEtale_projection E').power_eq,
    (hf.isEtale_projection E).power_eq, add_zero, zero_add] at h

/-- The base change of an étale morphism as a functor. -/
def baseChangeFunctor : Over p ⥤ Chart S F where
  obj := hf.baseChange
  map := hf.baseChangeMap
  map_id E := (hf.isPullback E).hom_ext (by simp [baseChangeMap]) (by simp [baseChangeMap])
  map_comp g g' := (hf.isPullback _).hom_ext (by simp [baseChangeMap]) (by simp [baseChangeMap])

end Chart.IsEtale

variable {p : Chart S F} {ι : Type} {q : ι → Chart S F} {f : ∀ i, q i ⟶ p}
  (hf : ∀ i, Chart.IsEtale (f i))

/-- The base changes of a family of étale morphisms. -/
def etaleCoverFunctor : CoverFunctor p where
  ι := ι
  functor i := (hf i).baseChangeFunctor
  hom i :=
    { app := (hf i).projection
      naturality _ _ g := (hf i).baseChangeMap_projection g }

variable (S F) in
/-- The functorial covers of a chart by finite families of étale morphisms. -/
def etaleCovers (p : Chart S F) : Set (CoverFunctor p) :=
  {T | ∃ (ι : Type) (_ : Finite ι) (q : ι → Chart S F) (f : ∀ i, q i ⟶ p)
    (hf : ∀ i, Chart.IsEtale (f i)), (∀ P, ∃ i, P ∈ Set.range
      (PrimeSpectrum.comap (f i).algHom.toRingHom)) ∧ T = etaleCoverFunctor hf}

variable {R : Type} [Ring R]

attribute [local instance] hasSheafCompose_forget in
/-- A section of a quotient of sheaves of modules lifts to a finite étale cover. -/
theorem exists_etale_app_eq {G H : Sheaf (etaleTopology S F) (ModuleCat.{0} R)} (g : G ⟶ H) [Epi g]
    (s : H.obj.obj (op p)) : ∃ (ι : Type) (_ : Finite ι) (q : ι → Chart S F) (f : ∀ i, q i ⟶ p),
      (∀ i, Chart.IsEtale (f i)) ∧
        (∀ P, ∃ i, P ∈ Set.range (PrimeSpectrum.comap (f i).algHom.toRingHom)) ∧
          ∀ i, ∃ t, g.hom.app _ t = H.obj.map (f i).op s := by
  have : (etaleTopology S F).WEqualsLocallyBijective (ModuleCat.{0} R) :=
    GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall _
  have : Sheaf.IsLocallySurjective g := (Sheaf.isLocallySurjective_iff_epi' _ g).2 inferInstance
  obtain ⟨ι, _, q, f, hR, hf, hcov⟩ := exists_finite_etale_cover
    (Presheaf.imageSieve_mem (etaleTopology S F) g.hom s)
  exact ⟨ι, ‹_›, q, f, hf, hcov, hR⟩

variable (R) in
/-- There are enough étale covers: they cover each chart, and sections of a quotient of sheaves of
modules lift to one of them. -/
theorem enoughCovers_etaleCovers : EnoughCovers (etaleTopology S F) R (etaleCovers S F) where
  generate_mem {p T} hT E P := by
    obtain ⟨ι, _, q, f, hf, hcov, rfl⟩ := hT
    obtain ⟨i, Q, hQ⟩ := hcov (P.comap E.hom.algHom.toRingHom)
    obtain ⟨s, h', f', T, hh', e, h₁, -⟩ := (hf i).exists_pullback P Q hQ.symm
    exact ⟨s, h', ⟨_, ((hf i).isPullback E).lift h' f' e, _, .mk i,
      ((hf i).isPullback E).lift_fst _ _ _⟩, hh', T, h₁⟩
  exists_lift {G H} g _ p s := by
    obtain ⟨ι, _, q, f, hf, hcov, hs⟩ := exists_etale_app_eq g s
    refine ⟨etaleCoverFunctor hf, ⟨ι, ‹_›, q, f, hf, hcov, rfl⟩, fun i => ?_⟩
    have h := (Category.comp_id _).symm.trans ((hf i).isPullback (Over.mk (𝟙 p))).w
    change Presheaf.imageSieve g.hom s ((hf i).projection (Over.mk (𝟙 p)))
    rw [h]
    exact Sieve.downward_closed _ (hs i) _

end WebsterWilliamson.QuotientStack
