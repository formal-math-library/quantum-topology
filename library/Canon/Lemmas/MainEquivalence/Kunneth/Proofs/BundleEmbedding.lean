import Canon.Lemmas.MainEquivalence.Isogeny.CurveEmbedding
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.ImageEmbedding
import Canon.Lemmas.MainEquivalence.Kunneth.LeftFactors
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.BundleLifts
import Canon.Lemmas.MainEquivalence.Kunneth.RootedBundleMaps

/-!
# Chains on the curve with a point of affine space embed into products

Let a bundle of a second group on the curve depend on a point of affine space.  The product with it
maps the chains of modifications on the curve with roots for a first group and a point of affine
space to chains for the product of the groups.  With the last parts of the chains this map is fully
faithful.

## Main results

* `MainEquivalence.CurveBundles.exists_map_eq_of_part`: a map of products comes from the first
  factors if it does so on a part with all labels.
* `MainEquivalence.bijective_toBundleLifts_map`
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
  HopfAlgebra LanglandsStatement LanglandsSpectral LanglandsTheory.Hecke SatakeTheory.Tori
open LanglandsStatement.ModuleOperation (labelMap)

namespace MainEquivalence

attribute [local instance] BorelTorus.isMonHom_algHomEquivSpec

variable {k H H₁ H₂ : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H₁]
  [HopfAlgebra k H₁] [CommRing H₂] [HopfAlgebra k H₂] {φ₁ : H₁ →ₐc[k] H} {φ₂ : H₂ →ₐc[k] H}
  [IsIso (lift (algHomEquivSpec (φ₁ : H₁ →ₐ[k] H)) (algHomEquivSpec (φ₂ : H₂ →ₐ[k] H)))]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {R : CommAlgCat.{u} k}
  {P : SchemeTorsor (hopfGroup k H₂) (X ⊗ testScheme R)}

namespace CurveBundles

variable {A B B' : GlobalChain.{u, w} X (hopfGroup k H₁)} {a : R ⟶ A.algebra} {b : R ⟶ B.algebra}
  {b' : R ⟶ B'.algebra}
  {T : CurveBundles (productTransfer (algHomEquivSpec (φ₁ : H₁ →ₐ[k] H))
    (algHomEquivSpec (φ₂ : H₂ →ₐ[k] H)) P) A a}
  {S : CurveBundles (productTransfer (algHomEquivSpec (φ₁ : H₁ →ₐ[k] H))
    (algHomEquivSpec (φ₂ : H₂ →ₐ[k] H)) P) B b}
  {S' : CurveBundles (productTransfer (algHomEquivSpec (φ₁ : H₁ →ₐ[k] H))
    (algHomEquivSpec (φ₂ : H₂ →ₐ[k] H)) P) B' b'}

/-- Maps of chains on the curve are determined by the maps of the products with a torsor. -/
theorem eq_of_map_eq {f f' : GlobalChain.Hom A B} {h : a ≫ f.map = b} {h' : a ≫ f'.map = b}
    (e : T.map S f h = T.map S f' h') : f = f' :=
  (map_leftFactor T S f h).symm.trans
    ((congrArg (T.leftFactor.map S.leftFactor) e).trans (map_leftFactor T S f' h'))

/-- **A map of products with a torsor comes from the first factors** if it does so on a part with
all labels. -/
theorem exists_map_eq_of_part [IsAlgClosed k] {t : GlobalChain.Hom B B'} [IsIso t.map]
    (hl : Function.Surjective (labelMap t.operation)) (ht : b ≫ t.map = b')
    {c : GlobalChain.Hom A B'} (hc : a ≫ c.map = b') {g : GlobalChain.Hom T.chain S.chain}
    (h : T.map S' c hc = g.comp (S.map S' t ht)) :
    ∃ (f : GlobalChain.Hom A B) (hf : a ≫ f.map = b), T.map S f hf = g := by
  let f : GlobalChain.Hom A B := T.leftFactor.map S.leftFactor g
  have hft : f.comp t = c := ((congrArg f.comp (map_leftFactor S S' t ht)).symm.trans
    (T.leftFactor.map_comp S.leftFactor S'.leftFactor g (S.map S' t ht)).symm).trans
      ((congrArg (T.leftFactor.map S'.leftFactor) h).symm.trans (map_leftFactor T S' c hc))
  have hf : a ≫ f.map = b := (cancel_mono t.map).1 ((Category.assoc _ _ _).trans
    ((congrArg (a ≫ ·) (congrArg GlobalChain.Hom.map hft)).trans (hc.trans ht.symm)))
  have : IsIso (S.map S' t ht).map := ‹IsIso t.map›
  refine ⟨f, hf, eq_of_comp_globalPart (t := S.map S' t ht) hl rfl rfl ?_⟩
  subst hft
  exact (T.map_comp S S' f t hf ht hc).symm.trans h

end CurveBundles

variable {L₁ : StackLine (bunStack X (hopfGroup k H₁))} {L : StackLine (bunStack X (hopfGroup k H))}
  {n : ℕ} (e : MvPolynomial (Fin n) k ≃ₐ[k] R)
  (ℓ : LineExtension (productTransfer (algHomEquivSpec (φ₁ : H₁ →ₐ[k] H))
    (algHomEquivSpec (φ₂ : H₂ →ₐ[k] H)) P) L₁ L)

/-- A point of affine space is determined by its map of algebras. -/
theorem affinePoint_injective {k : Type u} [Field k] {R : CommAlgCat.{u} k} {n : ℕ}
    (e : MvPolynomial (Fin n) k ≃ₐ[k] R) (A : CommAlgCat.{u} k) :
    Function.Injective (affinePoint e : (Fin n → A) → (R ⟶ A)) := fun _ _ h => funext fun i => by
  simpa [affinePoint] using congrArg (fun f : R ⟶ A => f.hom (e (MvPolynomial.X i))) h

instance faithful_curveBundleFunctor : (curveBundleFunctor (L₁ := L₁) e ℓ).Faithful where
  map_injective h := CategoryOfElements.ext _ _ _ (CurveBundles.eq_of_rootedMap_eq ℓ
    (CurveBundles.eq_of_map_eq (congrArg RootedGlobalChain.Hom.chain h)) h)

variable [IsAlgClosed k]

/-- **Chains on the curve with a point of affine space, with their last part, are fully faithful**
in chains for the product of the groups. -/
theorem bijective_toBundleLifts_map {ρ : ModuleOperation.{u + 1}}
    (a b : (coordinateCurveFibre L₁ n ρ).obj) :
    Function.Bijective ((toBundleLifts e ℓ (toLastPart ρ)).map : (a ⟶ b) → _) := by
  refine PointArrows.bijective_toImageLifts_map _
    (existsUnique_factor_elements _ (rootedCurveBase_existsUnique_factor L₁)) _
    (rootedCurveBase_existsUnique_factor L) _ _ _ a b fun c g h => ?_
  let t := transportHom (coordinateCurveBase L₁ n)
    (exists_lift_elements _ (rootedCurveBase_exists_lift L₁)) (toLastPart ρ) b
  have ht := map_transportHom (coordinateCurveBase L₁ n)
    (exists_lift_elements _ (rootedCurveBase_exists_lift L₁)) (toLastPart ρ) b
  have : IsIso (RootedGlobalChain.Hom.chain t.1).map := by
    have hs := transportObj_snd (coordinateCurveBase L₁ n)
      (exists_lift_elements _ (rootedCurveBase_exists_lift L₁)) (toLastPart ρ) b
    rw [show (RootedGlobalChain.Hom.chain t.1).map = eqToHom hs from congrArg Prod.snd ht]
    exact (eqToIso hs).isIso_hom
  have hl := surjective_labelMap_of_lastPart (o := (RootedGlobalChain.Hom.chain t.1).operation) b.2
    (transportObj _ _ _ b).2.symm (congrArg Prod.fst ht)
  obtain ⟨f, hf, hfg⟩ := CurveBundles.exists_map_eq_of_part hl (affinePoint_curveElements e t)
    (affinePoint_curveElements e c) (congrArg RootedGlobalChain.Hom.chain h)
  obtain ⟨m, hm, -, hmg⟩ := CurveBundles.exists_rootedMap_eq ℓ hfg
  exact ⟨⟨m, congrArg ULift.up (affinePoint_injective e _
    ((affinePoint_comp e a.1.2.down m.chain.map).symm.trans hm))⟩, hmg⟩

end MainEquivalence
