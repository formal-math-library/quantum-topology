import Canon.Lemmas.CategoryTheory.LocalizationAdjunction
import Canon.Lemmas.OblomkovRozansky.QuotientCounit
import Canon.Lemmas.OblomkovRozansky.QuotientUnit

/-!
# The derived category of the free flag Hilbert scheme

The two-periodic complexes of `B × T_sc`-equivariant modules up to quasi-isomorphism on the stable
locus are the derived category of the two-periodic complexes of `T_sc`-equivariant quasi-coherent
sheaves on the quotient of the stable locus by `B`.
-/

noncomputable section

open CategoryTheory

namespace OblomkovRozansky

variable {n : ℕ} {M N L : QuotientComplex n}

/-- The map on the homology of the sections over an intersection of charts. -/
def QuotientComplex.homologyMap (J : ChartSet n) (f : M ⟶ N) :
    EndomorphismHomology (M.differential.linear J) →
      EndomorphismHomology (N.differential.linear J) :=
  endomorphismHomologyMap (f.linear J) (f.map_differential J)

theorem QuotientComplex.homologyMap_comp (J : ChartSet n) (f : M ⟶ N) (g : N ⟶ L) :
    homologyMap J (f ≫ g) = homologyMap J g ∘ homologyMap J f := by
  funext c
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rfl

theorem QuotientComplex.homologyMap_id (J : ChartSet n) : homologyMap J (𝟙 M) = id := by
  funext c
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rfl

open QuotientComplex

theorem quotientQuasiIsos_of_isIso (f : M ⟶ N) [IsIso f] : quotientQuasiIsos n f := fun J =>
  Function.bijective_iff_has_inverse.2 ⟨homologyMap J (inv f),
    fun x => by
      have := congrFun (homologyMap_comp J f (inv f)) x
      rw [IsIso.hom_inv_id, homologyMap_id] at this
      exact this.symm,
    fun x => by
      have := congrFun (homologyMap_comp J (inv f) f) x
      rw [IsIso.inv_hom_id, homologyMap_id] at this
      exact this.symm⟩

theorem stableQuasiIsos_pullback {f : M ⟶ N} (hf : quotientQuasiIsos n f) :
    stableQuasiIsos n ((pullbackFunctor n).map f) := by
  rw [← quotientQuasiIsos_map_iff]
  intro J
  have h : f ≫ (quotientPullbackIso n).hom.app N =
      (quotientPullbackIso n).hom.app M ≫ (quotientFunctor n).map ((pullbackFunctor n).map f) :=
    (quotientPullbackIso n).hom.naturality f
  have h' := congrArg (homologyMap J) h
  rw [homologyMap_comp, homologyMap_comp] at h'
  exact (Function.Bijective.of_comp_iff _
    (quotientQuasiIsos_of_isIso ((quotientPullbackIso n).hom.app M) J)).1
      (h' ▸ (quotientQuasiIsos_of_isIso ((quotientPullbackIso n).hom.app N) J).comp (hf J))

variable (n) in
/-- The sections that `B` fixes, as a functor that carries the quasi-isomorphisms on the stable
locus to those on the quotient. -/
def quotientLocalizer : LocalizerMorphism (stableQuasiIsos n) (quotientQuasiIsos n) where
  functor := quotientFunctor n
  map _ _ f hf := (quotientQuasiIsos_map_iff f).2 hf

instance : (quotientLocalizer n).IsLocalizedEquivalence :=
  (quotientLocalizer n).isLocalizedEquivalence_of_unit_of_counit
    ⟨pullbackFunctor n, fun _ _ _ hf => stableQuasiIsos_pullback hf⟩ (pullbackUnit n)
    (quotientPullbackIso n).inv (fun P => P.stableQuasiIsos_unit) fun M =>
      quotientQuasiIsos_of_isIso ((quotientPullbackIso n).app M).inv

variable (n) in
/-- **The derived category of the free flag Hilbert scheme** is the localisation of the two-periodic
complexes of `T_sc`-equivariant quasi-coherent sheaves on the quotient of the stable locus by `B` at
the quasi-isomorphisms. -/
def DerivedCategory.quotientEquivalence : DerivedCategory n ≌ (quotientQuasiIsos n).Localization :=
  ((quotientLocalizer n).localizedFunctor (stableQuasiIsos n).Q
    (quotientQuasiIsos n).Q).asEquivalence

end OblomkovRozansky
