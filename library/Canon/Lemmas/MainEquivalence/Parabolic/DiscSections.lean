import Canon.Lemmas.AffineGroup.Torsor.Pushout
import Canon.Lemmas.LanglandsTheory.CartanPosition.Disc
import Canon.Lemmas.LanglandsTheory.CartanPosition.Section
import Canon.Lemmas.LanglandsTheory.PuncturedDiscGraphs
import Canon.Lemmas.LanglandsStatement.Hecke.DiscModel

/-!
# Torsors on the disc around a point of a curve

The functions on the disc around a point are the power series, those on the punctured disc the
Laurent series. So torsors have sections there.

## Main results

* `MainEquivalence.exists_series_discRing`: the functions on the discs.
* `MainEquivalence.exists_section_restriction`: sections on the disc.
* `MainEquivalence.exists_section_puncturedTorsor`: sections on the punctured disc.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands HopfAlgebra
open AlgebraicGeometry.SchemeTorsor (AffineRestriction)
open scoped PowerSeries LaurentSeries

namespace MainEquivalence

section Functions

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {I : Type u} [Fintype I] [Unique I]

/-- **The functions on the disc around a point** and on the punctured disc are the power series and
the Laurent series. -/
theorem exists_series_discRing (y : I → ((Spec (.of k)).asOver (Spec (.of k)) ⟶ X)) :
    ∃ (e : discRing y ≃ₐ[k] k⟦X⟧) (e' : puncturedRing y ≃ₐ[k] k⸨X⸩), ∀ s,
      e' (algebraMap (discRing y) (puncturedRing y) s) =
        LaurentSeries.ofPowerSeriesAlgHom k k (e s) := by
  obtain ⟨ϖ, e, h, he⟩ := LanglandsTheory.exists_algEquiv_powerSeries_discRing y default
  have key (D : (Spec (discRing y)).Opens) (hD : puncturedAt y Set.univ = D) :
      ∃ e' : Γ(Spec (discRing y), D) ≃+* k⸨X⸩, ∀ r : discRing y,
        e' (((Scheme.ΓSpecIso (discRing y)).inv ≫
          (Spec (discRing y)).presheaf.map (homOfLE (le_top : D ≤ ⊤)).op).hom r) =
            algebraMap k⟦X⟧ k⸨X⸩ (e r) := by
    subst hD
    exact LanglandsTheory.exists_ringEquiv_laurentSeries y default (Set.mem_univ _) e h he
  obtain ⟨e', h'⟩ := key _ (LanglandsTheory.puncturedAt_univ y)
  have h₁ (c : k) : e (algebraMap k (discRing y) c) = algebraMap k k⟦X⟧ c := e.commutes c
  have h₂ (s : discRing y) : e' (algebraMap (discRing y) (puncturedRing y) s) =
      algebraMap k⟦X⟧ k⸨X⸩ (e s) := by
    rw [← h', IsAffineOpen.algebraMap_Spec_obj]
  exact ⟨AlgEquiv.ofRingEquiv (f := e.toRingEquiv) h₁, AlgEquiv.ofRingEquiv (f := e') fun c ↦
    (h₂ (algebraMap k (discRing y) c)).trans (congrArg _ (h₁ c)), h₂⟩

end Functions

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H]

/-- The restriction of a torsor to a copy of the spectrum of the power series has a section. -/
theorem exists_section_restriction {S : Type u} [CommRing S] [Algebra k S] (e : S ≃ₐ[k] k⟦X⟧)
    {Y : Over (Spec (CommRingCat.of k))} {Q : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y}
    {j : (Spec (.of S)).asOver (Spec (.of k)) ⟶ Y} (v : AffineRestriction Q j) :
    ∃ s : v.torsor.A →ₐ[k] S, ∀ b, s (algebraMap S v.torsor.A b) = b := by
  obtain ⟨s, hs⟩ := LanglandsTheory.exists_torsor_section e (Q.pullback j)
  refine ⟨algHomEquivSpec.symm (s ≫ v.iso.hom), fun b ↦ ?_⟩
  refine DFunLike.congr_fun (f := (algHomEquivSpec.symm (s ≫ v.iso.hom)).comp
    (IsScalarTower.toAlgHom k S v.torsor.A)) (g := AlgHom.id k S) (algHomEquivSpec.injective ?_) b
  rw [algHomEquivSpec_comp, Equiv.apply_symm_apply, algHomEquivSpec_id, ← hs, Category.assoc,
    ← v.isModel.inv_proj, Iso.hom_inv_id_assoc]

variable {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {I : Type u}
  [Fintype I] {R : Type u} [CommRing R] [Algebra k R] {A : Type u} [CommRing A] [Algebra k A]
  {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)} {f : R →ₐ[k] A}

/-- The restriction of a torsor to the punctured disc around a point has a section. -/
theorem exists_section_puncturedTorsor (P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
      (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))) (e : discRing (paramTuple x f) ≃ₐ[k] k⟦X⟧) :
    ∃ t : (puncturedTorsor x P f).A →ₐ[k] puncturedRing (paramTuple x f),
      ∀ b, t (algebraMap _ _ b) = b := by
  obtain ⟨s, hs⟩ := exists_section_restriction e (discRestriction x P f)
  obtain ⟨t, ⟨-, ht⟩, -⟩ := (discToPunctured x P f).existsUnique_algHom
    ((IsScalarTower.toAlgHom k (discRing (paramTuple x f)) _).comp s) (AlgHom.id k _)
    fun b ↦ congrArg _ (hs b)
  exact ⟨t, DFunLike.congr_fun ht⟩

end MainEquivalence
