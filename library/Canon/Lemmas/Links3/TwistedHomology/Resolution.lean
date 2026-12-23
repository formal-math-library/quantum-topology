/-
The singular chains of a contractible universal cover resolve the trivial representation.
-/
import Canon.Lemmas.TwistedAlexander.LiftedAspherical

/-!
# The resolution of an aspherical space

Let `X` be a space with a contractible covering space.  The singular chains of the universal cover
of `X`, with the deck transformations, are a projective resolution of the trivial representation of
the fundamental group (`Published3.TwistedHomology.universalCoverResolution`).  Group homology is
computed by every projective resolution, and the isomorphism is induced by any map from the bar
resolution that preserves the augmentations (`Published3.TwistedHomology.groupHomologyIso_hom_eq`).
-/

universe u

open CategoryTheory AlgebraicTopology

noncomputable section

namespace Published3.TwistedHomology

/-- The singular chains of the universal cover of a space with a contractible covering space `E`, as
a projective resolution of the trivial representation of the fundamental group. -/
def universalCoverResolution {X E : Type u} [TopologicalSpace X] [TopologicalSpace E]
    [ContractibleSpace E] {p : E → X} (cov : IsCoveringMap p) {e₀ : E} {x₀ : X} (he : p e₀ = x₀)
    (k : Type u) [CommRing k] : ProjectiveResolution (Rep.trivial k (FundamentalGroup X x₀) k) :=
  ProjectiveResolution.ofExact (universalCoverChains k X x₀) (universalCoverAugmentation k x₀)
    (d_comp_universalCoverAugmentation k) (exact_universalCoverAugmentation k) fun n => by
      subst he
      exact exactAt_succ_universalCoverChains_of_isCoveringMap cov e₀ k n

open Classical in
/-- The isomorphism between group homology and the homology of a projective resolution `P` of the
trivial representation is induced by every map from the bar resolution to `P` that preserves the
augmentations. -/
theorem groupHomologyIso_hom_eq {k G : Type u} [CommRing k] [Group G] (A : Rep.{u} k G) (n : ℕ)
    (P : ProjectiveResolution (Rep.trivial k G k))
    (f : (Rep.barResolution k G).complex ⟶ P.complex)
    (hf : f.f 0 ≫ P.π.f 0 = (Rep.barResolution k G).π.f 0) :
    (groupHomologyIso A n P).hom = HomologicalComplex.homologyMap
      ((groupHomology.inhomogeneousChainsIso A).hom ≫
        (((Rep.coinvariantsTensor k G).obj A).mapHomologicalComplex _).map f) n := by
  have h := ProjectiveResolution.isoLeftDerivedObj_hom_naturality (𝟙 _) (Rep.barResolution k G) P f
    (hf.trans (Category.comp_id _).symm) ((Rep.coinvariantsTensor k G).obj A) n
  rw [CategoryTheory.Functor.map_id, Category.id_comp] at h
  have h1 : (Rep.torIso A (Rep.barResolution k G) n).inv ≫ (Rep.torIso A P n).hom =
      HomologicalComplex.homologyMap
        ((((Rep.coinvariantsTensor k G).obj A).mapHomologicalComplex _).map f) n :=
    (Iso.inv_comp_eq _).2 h
  refine Eq.trans ?_ (HomologicalComplex.homologyMap_comp _ _ n).symm
  exact congrArg (HomologicalComplex.homologyMap
    (groupHomology.inhomogeneousChainsIso A).hom n ≫ ·) h1

end Published3.TwistedHomology

end
