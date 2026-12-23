/-
The maps that a change of coefficients induces on twisted chains and homology, as the proofs have
them.
-/
import Canon.Lemmas.Links3.TwistedHomology.MapHomology
import Canon.Lemmas.TwistedAlexander.TwistedRational
import Canon.Published3.TwistedHomology.Coefficients

/-!
# Change of coefficients

The proofs write the map that a change of coefficients over two rings induces on twisted chains, and
the map that it induces on their homology, as semilinear maps.  The official maps are linear maps to
the restriction of scalars, and the simplicial set and the group may change too.  When these do not
change, the maps have the same values.

## Main results

* `Published3.Links.twistedCoefficientMap_apply`: the chains.
* `Published3.Links.twistedHomologyCoefficientMap_apply`: the homology.
-/

universe u

open CategoryTheory Opposite Simplicial Published3.TwistedHomology

namespace Published3.Links

variable {k k' G : Type u} [CommRing k] [CommRing k'] [Group G] {A : Rep.{u} k G}
  {A' : Rep.{u} k' G}

/-- The class of a cycle, as an element of the kernel modulo the image. -/
theorem moduleCatHomologyLinearEquiv_symm_mk {R : Type*} [Ring R]
    (S : ShortComplex (ModuleCat.{u} R)) (z : LinearMap.ker S.g.hom) :
    S.moduleCatHomologyLinearEquiv.symm (Submodule.Quotient.mk z) =
      S.homologyπ (S.moduleCatCyclesIso.inv z) :=
  (ConcreteCategory.congr_hom S.moduleCatCyclesIso_inv_π z).symm

/-- The official map of twisted chains of a change of coefficients is the map of the proofs. -/
theorem twistedCoefficientMap_apply (σ : k →+* k') (φ : A.V →ₛₗ[σ] A'.V)
    (hφ : ∀ g a, φ (A.ρ g a) = A'.ρ g (φ a)) (L : SimplicialObject (Action (Type u) G)) (n : ℕ)
    (x : (Published3.twistedChains A L).X n) :
    (twistedCoefficientMap (L := L) (L' := L) σ (MonoidHom.id G) (𝟙 L) φ hφ).f n x =
      Rep.twistedChainsMapₛₗ A A' φ hφ L n x := by
  let f : (Published3.twistedChains A L).X n →ₗ[k]
      (ModuleCat.restrictScalars.{u} σ).obj ((Published3.twistedChains A' L).X n) :=
    { toFun := Rep.twistedChainsMapₛₗ A A' φ hφ L n
      map_add' := (Rep.twistedChainsMapₛₗ A A' φ hφ L n).map_add'
      map_smul' := (Rep.twistedChainsMapₛₗ A A' φ hφ L n).map_smul' }
  have h : ((twistedCoefficientMap (L := L) (L' := L) σ (MonoidHom.id G) (𝟙 L) φ hφ).f n).hom = f :=
    twistedChains_lhom_ext fun s a => (twistedChainsDesc_f_twistedChain _ _ _ n s a).trans
      (Rep.twistedChainsMapₛₗ_ι A A' φ hφ L n s a).symm
  exact LinearMap.congr_fun h x

/-- The official map of twisted homology of a change of coefficients is the map of the proofs. -/
theorem twistedHomologyCoefficientMap_apply (σ : k →+* k') (φ : A.V →ₛₗ[σ] A'.V)
    (hφ : ∀ g a, φ (A.ρ g a) = A'.ρ g (φ a)) (L : SimplicialObject (Action (Type u) G)) (n : ℕ)
    (x : (Published3.twistedChains A L).homology n) :
    twistedHomologyCoefficientMap (L := L) (L' := L) σ (MonoidHom.id G) (𝟙 L) φ hφ n x =
      Rep.twistedHomologyMapₛₗ A A' φ hφ L n x := by
  let S := (Published3.twistedChains A L).sc n
  let S' := (Published3.twistedChains A' L).sc n
  obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ (S.moduleCatHomologyLinearEquiv x)
  obtain rfl : S.homologyπ (S.moduleCatCyclesIso.inv z) = x :=
    (moduleCatHomologyLinearEquiv_symm_mk S z).symm.trans
      ((congrArg S.moduleCatHomologyLinearEquiv.symm hz).trans
        (S.moduleCatHomologyLinearEquiv.symm_apply_apply x))
  let z' : LinearMap.ker S'.g.hom := ShortComplex.moduleCatCyclesMapₛₗ S S'
    (Rep.twistedChainsMapₛₗ A A' φ hφ L _) (Rep.twistedChainsMapₛₗ A A' φ hφ L _)
    (Rep.twistedChainsMapₛₗ_d A A' φ hφ L _ _) z
  have h1 : S.iCycles (S.moduleCatCyclesIso.inv z) = z.1 :=
    ConcreteCategory.congr_hom S.moduleCatCyclesIso_inv_iCycles z
  have h2 : S'.iCycles (S'.moduleCatCyclesIso.inv z') = z'.1 :=
    ConcreteCategory.congr_hom S'.moduleCatCyclesIso_inv_iCycles z'
  let F := twistedCoefficientMap (L := L) (L' := L) σ (MonoidHom.id G) (𝟙 L) φ hφ
  refine (HomologicalComplex.homologyMap_restrictScalars_homologyπ σ F n _
    (S'.moduleCatCyclesIso.inv z') ?_).trans ?_
  · exact h2.trans ((twistedCoefficientMap_apply σ φ hφ L n z.1).symm.trans
      (congrArg (F.f n) h1.symm))
  · refine (moduleCatHomologyLinearEquiv_symm_mk S' z').symm.trans
      ((ShortComplex.moduleCatHomologyMapₛₗ_symm_mk S S' (Rep.twistedChainsMapₛₗ A A' φ hφ L _) _ _
        (Rep.twistedChainsMapₛₗ_d A A' φ hφ L _ _) _ z).symm.trans ?_)
    exact congrArg (Rep.twistedHomologyMapₛₗ A A' φ hφ L n)
      (moduleCatHomologyLinearEquiv_symm_mk S z)

end Published3.Links
