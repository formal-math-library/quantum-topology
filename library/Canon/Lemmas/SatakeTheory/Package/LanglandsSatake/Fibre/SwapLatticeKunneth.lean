import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.ProductParts
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.LevelClasses
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SwapKunneth
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SwapOddProjection
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SwapTranslationSlices

/-!
# The exchange of the Künneth equivalences at opposite points of the line

At opposite points `c`, `-c` the sums of the lattices of two levels in the two orders differ by
the translation by `c` and the exchange of the factors.  So some map of the direct images of the
products of two Satake modules along these sums exchanges their Künneth equivalences without
sign, the classes moved along the translation.

## Main results

* `LanglandsSatake.sumFibre_latticeTranslation`: the square of the sums.
* `LanglandsSatake.exists_swap_lattice_kunneth`: the exchange of the Künneth equivalences.
-/

noncomputable section

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry DerivedGeometry ClassicalLanglands
  ClassicalLanglands.ProperComparison LanglandsStatement LanglandsStatement.MatrixRealisation

open scoped Polynomial TensorProduct

open Polynomial (X)

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] SheafOfModules.hasExt smooth_prod smooth_latticeAmbient

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  {N a b : ℕ} {R' : Type u} [CommRing R'] [Algebra k R'] [Algebra k[X] R']
  [IsScalarTower k k[X] R'] [IsLocalization.Away (X : k[X]) R'] (hb : N + a = b) (hb' : a + N = b)
  (hs : IsUnit (IsScalarTower.toAlgHom k k[X] R' X)) {r q r' q' : R'[X]}
  (hq : IsRootMultiplier N a (IsScalarTower.toAlgHom k k[X] R' X) r q)
  (hq' : IsRootMultiplier a N (IsScalarTower.toAlgHom k k[X] R' X) r' q')
  (ψ ψ' : R' →ₐ[k] k) {c : k} (hψ : ψ (IsScalarTower.toAlgHom k k[X] R' X) = c)
  (hψ' : ψ' (IsScalarTower.toAlgHom k k[X] R' X) = -c)

omit [Algebra k[X] R'] [IsScalarTower k k[X] R'] [IsLocalization.Away (X : k[X]) R'] in
/-- Families exchanged by a translation over the parameters are exchanged on the slices. -/
private theorem slice_exchange {ψ ψ' : R' →ₐ[k] k} {σ : R' →ₐ[k] R'} (hψσ : ψ.comp σ = ψ')
    {Y Y' Z : Over (Spec (CommRingCat.of k))} {S : Y ⨯ baseOver k R' ⟶ Z ⨯ baseOver k R'}
    (hS : S ≫ prod.snd = prod.snd) {τ : Z ⨯ baseOver k R' ⟶ Z ⨯ baseOver k R'} {t : Z ⟶ Z}
    (ht : rationalSlice ψ Z ≫ τ = t ≫ rationalSlice (ψ.comp σ) Z)
    {S' : Y' ⨯ baseOver k R' ⟶ Z ⨯ baseOver k R'} {w w' : Y ⟶ Y'} (hw : w = w')
    (h : S ≫ τ = prod.map w (baseMap k σ) ≫ S') :
    (rationalSlice ψ Y ≫ S ≫ prod.fst) ≫ t = w' ≫ rationalSlice ψ' Y' ≫ S' ≫ prod.fst := by
  subst hψσ hw
  have h₁ : rationalSlice ψ Y ≫ prod.map w (baseMap k σ) = w ≫ rationalSlice (ψ.comp σ) Y' := by
    refine Limits.prod.hom_ext ?_ ?_
    · simp only [rationalSlice, Category.assoc, prod.map_fst, prod.lift_fst, prod.lift_fst_assoc,
        Category.id_comp, Category.comp_id]
    · simp only [rationalSlice, Category.assoc, prod.map_snd, prod.lift_snd, prod.lift_snd_assoc]
      rw [← baseMap_comp_baseMap, ← Category.assoc _ (toBaseOver _), comp_toBaseOver]
  have h₂ : rationalSlice (ψ.comp σ) Z ≫ (prod.fst : Z ⨯ baseOver k R' ⟶ Z) = 𝟙 Z :=
    prod.lift_fst _ _
  have h₃ : rationalSlice ψ Y ≫ S ≫ τ ≫ prod.fst = (rationalSlice ψ Y ≫ S ≫ prod.fst) ≫ t := by
    rw [← Category.assoc (rationalSlice ψ Y) S, rationalSlice_comp_eq ψ S hS,
      Category.assoc _ (rationalSlice ψ Z), reassoc_of% ht, h₂, Category.comp_id]
  rw [← h₃, reassoc_of% h, reassoc_of% h₁]

include hψ hψ' in
/-- **The sums of lattices at `c` and `-c` are exchanged** by the translation by `c` and the
exchange of the factors. -/
theorem sumFibre_latticeTranslation :
    (rationalSlice ψ (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k) ≫
        familySumAmbient ρ (slotRootSplit ρ N a b (IsScalarTower.toAlgHom k k[X] R' X) r q)
          (fun j => (exists_inverse_slotRootSplit ρ hs hq hb j).imp fun _ e => e.1) ≫ prod.fst) ≫
        latticeTranslation ρ b c =
      (prod.braiding (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).hom ≫
        (rationalSlice ψ' (ρ.latticeAmbient a k ⨯ ρ.latticeAmbient N k) ≫
          familySumAmbient ρ (slotRootSplit ρ a N b (IsScalarTower.toAlgHom k k[X] R' X) r' q')
            (fun j => (exists_inverse_slotRootSplit ρ hs hq' hb' j).imp fun _ e => e.1) ≫
            prod.fst) := by
  obtain ⟨σ', hσ', hs'', hι⟩ := exists_involution_away (R' := R')
    lineInvolution_comp_self (X : k[X]) lineInvolution_X
  have hs' : σ' (IsScalarTower.toAlgHom k k[X] R' X) = -IsScalarTower.toAlgHom k k[X] R' X := hs''
  have hψσ : ψ.comp σ' = ψ' :=
    IsLocalization.algHom_ext (Submonoid.powers (X : k[X])) (Polynomial.algHom_ext (by
      change ψ (σ' (IsScalarTower.toAlgHom k k[X] R' X)) = ψ' (IsScalarTower.toAlgHom k k[X] R' X)
      rw [hs', map_neg, hψ, hψ']))
  subst hψ
  exact slice_exchange hψσ (familySumAmbient_snd ρ _ _)
    (rationalSlice_productTranslation ρ b hσ' hs' ψ) (prod.braiding_hom _ _).symm
    (familySumAmbient_slotRootSplit_exchange ρ hσ' hs' hs hb hq hq')

variable [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)]
  (hG : HopfAlgebra.IsReductive k H) {Λ : Type u} [AddCommGroup Λ] [_root_.Module.Free ℤ Λ]
  [_root_.Module.Finite ℤ Λ] {B : HopfAlgebra.BorelTorus k H Λ}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))
  (hγ : ∀ n, IsFundamentalClass (γ n))
  (A C : ρ.SatakeCategory B) (hA : ρ.IsSatakeModule B N (StableSystem.obj A.obj N))
  (hC : ρ.IsSatakeModule B a (StableSystem.obj C.obj a))
  (σ₀ : ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k ⟶ ρ.latticeAmbient b k)
  (hσ₀ : rationalSlice ψ (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k) ≫
    familySumAmbient ρ (slotRootSplit ρ N a b (IsScalarTower.toAlgHom k k[X] R' X) r q)
      (fun j => (exists_inverse_slotRootSplit ρ hs hq hb j).imp fun _ e => e.1) ≫ prod.fst = σ₀)
  [IsClosedImmersion σ₀.left]
  [PreservesFiniteLimits (pushforwardDModule σ₀)] [PreservesFiniteColimits (pushforwardDModule σ₀)]
  (σ₀' : ρ.latticeAmbient a k ⨯ ρ.latticeAmbient N k ⟶ ρ.latticeAmbient b k)
  (hσ₀' : rationalSlice ψ' (ρ.latticeAmbient a k ⨯ ρ.latticeAmbient N k) ≫
    familySumAmbient ρ (slotRootSplit ρ a N b (IsScalarTower.toAlgHom k k[X] R' X) r' q')
      (fun j => (exists_inverse_slotRootSplit ρ hs hq' hb' j).imp fun _ e => e.1) ≫ prod.fst = σ₀')
  [IsClosedImmersion σ₀'.left]
  [PreservesFiniteLimits (pushforwardDModule σ₀')]
  [PreservesFiniteColimits (pushforwardDModule σ₀')]
  [PreservesFiniteLimits (modulePullback (latticeTranslation ρ b c))]
  [PreservesFiniteColimits (modulePullback (latticeTranslation ρ b c))]
  (v : structureModule (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k) ≅
    ((externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).obj
      (structureModule (ρ.latticeAmbient N k))).obj (structureModule (ρ.latticeAmbient a k)))
  (v' : structureModule (ρ.latticeAmbient a k ⨯ ρ.latticeAmbient N k) ≅
    ((externalProduct (ρ.latticeAmbient a k) (ρ.latticeAmbient N k)).obj
      (structureModule (ρ.latticeAmbient a k))).obj (structureModule (ρ.latticeAmbient N k)))
  (G : ∀ m, Ext (structureModule (ρ.latticeAmbient b k))
    ((pushforwardDModule σ₀).obj (structureModule (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k))) m)
  (hGb : ∀ M, Function.Bijective fun x : ∀ l,
      Ext (structureModule (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k)) M l =>
    gradedComp G (LanglandsSatake.gradedMap (pushforwardDModule σ₀) x))
  (hdeg : ∀ m : ℕ, gradedPost G ((pushforwardDModule σ₀).map
      (dimensionProjection (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k) m)) ∈
    degreeClasses (-(m : ℤ)) (structureModule (ρ.latticeAmbient b k))
      ((pushforwardDModule σ₀).obj
        (structureModule (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k))))
  (G' : ∀ m, Ext (structureModule (ρ.latticeAmbient b k))
    ((pushforwardDModule σ₀').obj
      (structureModule (ρ.latticeAmbient a k ⨯ ρ.latticeAmbient N k))) m)
  (hdeg' : ∀ m : ℕ, gradedPost G' ((pushforwardDModule σ₀').map
      (dimensionProjection (ρ.latticeAmbient a k ⨯ ρ.latticeAmbient N k) m)) ∈
    degreeClasses (-(m : ℤ)) (structureModule (ρ.latticeAmbient b k))
      ((pushforwardDModule σ₀').obj
        (structureModule (ρ.latticeAmbient a k ⨯ ρ.latticeAmbient N k))))
  (κ : (ρ.cohomology B γ).obj A ⊗[k] (ρ.cohomology B γ).obj C ≃ₗ[k]
    ∀ n, Ext (structureModule (ρ.latticeAmbient b k)) ((pushforwardDModule σ₀).obj
      (((externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).obj
        (StableSystem.obj A.obj N)).obj (StableSystem.obj C.obj a))) n)
  (hκ : ∀ x y, κ (x ⊗ₜ y) = gradedComp G (LanglandsSatake.gradedMap (pushforwardDModule σ₀)
      (gradedPre v.hom
    (productClasses.{u, u} k (externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k))
      (structureModule (ρ.latticeAmbient N k)) (StableSystem.obj A.obj N)
      (structureModule (ρ.latticeAmbient a k)) (StableSystem.obj C.obj a)
      (cohomologyClasses ρ γ hγ A N x) (cohomologyClasses ρ γ hγ C a y)))))
  (κ' : (ρ.cohomology B γ).obj C ⊗[k] (ρ.cohomology B γ).obj A ≃ₗ[k]
    ∀ n, Ext (structureModule (ρ.latticeAmbient b k)) ((pushforwardDModule σ₀').obj
      (((externalProduct (ρ.latticeAmbient a k) (ρ.latticeAmbient N k)).obj
        (StableSystem.obj C.obj a)).obj (StableSystem.obj A.obj N))) n)
  (hκ' : ∀ y x, κ' (y ⊗ₜ x) = gradedComp G' (LanglandsSatake.gradedMap (pushforwardDModule σ₀')
      (gradedPre v'.hom
    (productClasses.{u, u} k (externalProduct (ρ.latticeAmbient a k) (ρ.latticeAmbient N k))
      (structureModule (ρ.latticeAmbient a k)) (StableSystem.obj C.obj a)
      (structureModule (ρ.latticeAmbient N k)) (StableSystem.obj A.obj N)
      (cohomologyClasses ρ γ hγ C a y) (cohomologyClasses ρ γ hγ A N x)))))
  (v₁ : structureModule (ρ.latticeAmbient b k) ⟶
    (modulePullback (latticeTranslation ρ b c)).obj (structureModule (ρ.latticeAmbient b k)))

include hψ hψ' hG hA hC hσ₀ hσ₀' hGb hdeg hdeg' hκ hκ' in
/-- **The exchange of the Künneth equivalences at opposite points**, moved by the translation. -/
theorem exists_swap_lattice_kunneth :
    ∃ w₀ : (pushforwardDModule σ₀).obj
          (((externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).obj
            (StableSystem.obj A.obj N)).obj (StableSystem.obj C.obj a)) ⟶
        (modulePullback (latticeTranslation ρ b c)).obj ((pushforwardDModule σ₀').obj
          (((externalProduct (ρ.latticeAmbient a k) (ρ.latticeAmbient N k)).obj
            (StableSystem.obj C.obj a)).obj (StableSystem.obj A.obj N))),
      ∀ z, gradedPost (κ z) w₀ = gradedPre v₁
        (LanglandsSatake.gradedMap (modulePullback (latticeTranslation ρ b c))
          (κ' (TensorProduct.comm k _ _ z))) := by
  have : QuasiCompact (ρ.latticeAmbient b k).hom := (ambientVariety ρ b).property.2.2
  have : QuasiCompact (ρ.latticeAmbient N k).hom := (ambientVariety ρ N).property.2.2
  have : QuasiCompact (ρ.latticeAmbient a k).hom := (ambientVariety ρ a).property.2.2
  have := compactSpace_prod (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)
  have := compactSpace_prod (ρ.latticeAmbient a k) (ρ.latticeAmbient N k)
  have : QuasiCompact (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k).hom :=
    (quasiCompact_iff_compactSpace _).2 inferInstance
  have : QuasiCompact (ρ.latticeAmbient a k ⨯ ρ.latticeAmbient N k).hom :=
    (quasiCompact_iff_compactSpace _).2 inferInstance
  have := isIso_latticeTranslation ρ b c
  subst hσ₀ hσ₀'
  exact exists_swap_kunneth _ _ (latticeTranslation ρ b c)
    (sumFibre_latticeTranslation ρ hb hb' hs hq hq' ψ ψ' hψ hψ') v₁
    (cohomologyClasses ρ γ hγ A N) (cohomologyClasses ρ γ hγ C a) v v'
    (exists_odd_endomorphism_satake hG ρ hA) (exists_odd_endomorphism_satake hG ρ hC)
    G hGb hdeg G' hdeg' κ hκ κ' hκ'

end SatakePackage.LanglandsSatake

end
