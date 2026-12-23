import Canon.Lemmas.MainEquivalence.Isogeny.TransportMaps
import Canon.Lemmas.MainEquivalence.Isogeny.TransportedObjects
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.BundleLifts
import Canon.Lemmas.MainEquivalence.Kunneth.RootedBundleMaps
import Canon.Lemmas.MainEquivalence.Kunneth.RootedFactors

/-!
# Chains on the curve with a lift of a part that come from chains of the first group

A chain of modifications on the curve of a second group with a lift of its part is seen by the map
to the image of the lift.  When this map factors over the bundles that belong to a chain of the
first group, over the same operation and an isomorphism of algebras, the chain of the first group is
a lift of the whole: it gets the roots of the given chain.

## Main definitions and results

* `MainEquivalence.bundleOuterMap`: the map to the image of the lift.
* `MainEquivalence.exists_iso_toBundleLifts`: chains with such a factorisation lift.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement
  LanglandsSpectral LanglandsTheory.Hecke SatakeTheory.Tori DerivedGeometry

namespace MainEquivalence

variable {k : Type u} [Field k] {H₁ H₂ : Type u} [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {R : CommAlgCat.{u} k} {𝓔 : TorsorTransfer (hopfGroup k H₁) (hopfGroup k H₂) (X ⊗ testScheme R)}
  {L₁ : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  {ℓ : LineExtension 𝓔 L₁ L₂} {n : ℕ} {e : MvPolynomial (Fin n) k ≃ₐ[k] R}
  {ρ σ : ModuleOperation.{u + 1}} {o : ρ ⟶ σ}

/-- The map from a chain to the image of the lift of its part. -/
abbrev bundleOuterMap (b : (bundleLifts e ℓ o).obj) :
    b.fst.1 ⟶ (curveBundleFunctor e ℓ).obj b.snd.1 :=
  transportHom (rootedCurveBase L₂) (rootedCurveBase_exists_lift L₂) o b.fst ≫ b.iso.hom.1

/-- The algebras under the map to the image of the lift are isomorphic. -/
theorem isIso_map_bundleOuterMap (b : (bundleLifts e ℓ o).obj) :
    IsIso (GlobalChain.Hom.map (RootedGlobalChain.Hom.chain (bundleOuterMap b))) :=
  isIso_snd_map_transportHom_comp (rootedCurveBase_exists_lift L₂) (a := b.fst) b.iso

/-- **A chain on the curve with a lift of its part lifts** if its map to the image factors over a
chain of the first group with its operation and its algebra. -/
theorem exists_iso_toBundleLifts {b : (bundleLifts e ℓ o).obj}
    {A : GlobalChain.{u, u + 1} X (hopfGroup k H₁)} (hA : A.operation = ρ) {z : Fin n → A.algebra}
    (c : A ⟶ b.snd.1.1.chain)
    (hz : (fun i => (GlobalChain.Hom.map c).hom (z i)) = b.snd.1.2.down)
    (χ : b.fst.1.chain ⟶ (curveBundles 𝓔 A (affinePoint e z)).chain)
    (ho : GlobalChain.Hom.operation χ = eqToHom (b.fst.2.trans hA.symm))
    (hm : IsIso (GlobalChain.Hom.map χ))
    (h : χ ≫ (curveBundles 𝓔 A (affinePoint e z)).map
      (curveBundles 𝓔 _ (affinePoint e b.snd.1.2.down)) c
        ((affinePoint_comp e z _).trans (congrArg (affinePoint e) hz)) =
          RootedGlobalChain.Hom.chain (bundleOuterMap b)) :
    ∃ a, Nonempty (b ≅ (toBundleLifts e ℓ o).obj a) := by
  let T := curveBundles 𝓔 A (affinePoint e z)
  let T' := curveBundles 𝓔 b.snd.1.1.chain (affinePoint e b.snd.1.2.down)
  have hc := (affinePoint_comp e z (GlobalChain.Hom.map c)).trans (congrArg (affinePoint e) hz)
  obtain ⟨N, hN, sq, hs, n₀, rfl⟩ := T.exists_rootedChain_over ℓ χ
  let a : (coordinateCurveFibre L₁ n ρ).obj := ⟨⟨⟨A, N, hN, sq, hs⟩, ⟨z⟩⟩, hA⟩
  let m : b.fst ⟶ fibreObj (curveBundleFunctor e ℓ) (𝟭 _) rfl a :=
    ⟨n₀, IsHomLift.of_fac' _ _ _ b.fst.2 hA (ho.trans ((eqToHom_trans b.fst.2
      hA.symm).symm.trans (congrArg (_ ≫ ·) (Category.id_comp _).symm)))⟩
  let w : (rootedCurveBase L₂).obj ((curveBundleFunctor e ℓ).obj a.1) ⟶
      (rootedCurveBase L₂).obj ((curveBundleFunctor e ℓ).obj b.snd.1) :=
    Prod.mkHom (GlobalChain.Hom.operation (T.map T' c hc)) (GlobalChain.Hom.map (T.map T' c hc))
  obtain ⟨g, ⟨hg, hng⟩, -⟩ := rootedCurveBase_existsUnique_factor L₂ n₀ (bundleOuterMap b) w
    (Prod.ext (congrArg GlobalChain.Hom.operation h) (congrArg GlobalChain.Hom.map h))
  have hc' : T.map T' c hc = RootedGlobalChain.Hom.chain g :=
    (LanglandsSpectral.GlobalChain.existsUnique_factor (RootedGlobalChain.Hom.chain n₀)
      (RootedGlobalChain.Hom.chain (bundleOuterMap b)) (GlobalChain.Hom.operation (T.map T' c hc))
        (GlobalChain.Hom.map (T.map T' c hc)) (congrArg GlobalChain.Hom.operation h)
          (congrArg GlobalChain.Hom.map h)).unique ⟨rfl, rfl, h⟩ ⟨congrArg Prod.fst hg,
            congrArg Prod.snd hg, congrArg RootedGlobalChain.Hom.chain hng⟩
  obtain ⟨ν, hν, hν', rfl⟩ := CurveBundles.exists_rootedMap_eq ℓ (A := ⟨A, N, hN, sq, hs⟩)
    (B := b.snd.1.1) (T := T) (S := T') hc'
  subst hν'
  let ν' : a.1 ⟶ b.snd.1 := ⟨ν, ULift.ext _ _ hz⟩
  obtain ⟨l, hl⟩ := exists_hom_to_transportObj (G := curveBundleFunctor e ℓ) (hG := rfl)
    (hlift := exists_lift_elements _ (rootedCurveBase_exists_lift L₁))
    (hfac := existsUnique_factor_elements _ (rootedCurveBase_existsUnique_factor L₁))
    (hlift' := rootedCurveBase_exists_lift L₂) (hfac' := rootedCurveBase_existsUnique_factor L₂)
    (x := b.fst) (y := b.snd) (a := a) b.iso m hm ν' hng
  let j : b ⟶ (toBundleLifts e ℓ o).obj a := ⟨m, l, hl⟩
  have : IsIso j := isIso_of_isIso_map j hm
  exact ⟨a, ⟨asIso j⟩⟩

end MainEquivalence
