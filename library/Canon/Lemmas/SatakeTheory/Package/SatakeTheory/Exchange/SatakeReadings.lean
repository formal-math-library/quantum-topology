import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Canon.Lemmas.SatakeTheory.Exchange.InverseOnClasses
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.BottomInstance
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SwapLatticeKunneth
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SwapLiftTranslated
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SwapLineReadings
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SwapReadings

/-!
# The exchanged readings of a pair of the Satake category and its opposite

The family of the pair `(A, A')` on the lattices of level `b` times the line has the fibre of the
product at the origin and the Künneth image at `t`, that of `(A', A)` the same at `-t`.  As every
map of the cuts at `t` is that of a map of the families and the exchange of the Künneth
equivalences is a map of modules, some morphism `A ⊗ A' ⟶ A' ⊗ A` exchanges the readings of the
transports.

## Main results

* `SatakeTheory.Exchange.exists_exchanged_readings_satake`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian MonoidalCategory AlgebraicGeometry
  DerivedGeometry ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement
  LanglandsStatement.MatrixRealisation LanglandsSatake SatakePackage.LanglandsSatake HopfAlgebra

open scoped Polynomial TensorProduct

open Polynomial (X C)

namespace SatakePackage.SatakeTheory.Exchange

open _root_.SatakeTheory.Exchange

open SatakePackage

attribute [local instance] zariskiTopologyPoints SheafOfModules.hasExt smooth_latticeAmbient
  isProper_latticeAmbient smooth_graphAmbient smooth_line smooth_latticeAmbient_baseOver smooth_prod
  smooth_coordinates smooth_graphAmbient_baseOver quasiCompact_graphAmbient_baseOver
  smooth_smoothVariety smooth_prodObj quasiCompact_prodObj HasFiniteBiproducts.of_hasFiniteProducts
  preservesFiniteLimits_transferPullback preservesFiniteColimits_transferPullback smooth_prodVariety
  quasiCompact_prodVariety smooth_ambientPair smooth_baseOver

attribute [local instance 2000] sheafToPresheaf_isRightAdjoint

section Changed

variable {B C : Type*} [Category C] [Abelian C] [HasExt.{u} C] [Category B] [Abelian B]
  [HasExt.{u} B] (F : C ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- The class at an isomorphic source read by a changed class of a fibre is the reading by the
class followed by the change. -/
theorem comp_eq_comp_of_changes {OL L : B} {O O₀ N : C} {g : Ext.{u} OL (F.obj O) 1}
    (hg : ∀ m, Function.Bijective (gysinClass F g (N := N) (m := m) rfl)) {e : O ≅ O₀}
    {γ : Ext.{u} OL (F.obj O₀) 1} (hγ : γ = g.comp (Ext.mk₀ (F.map e.hom)) (add_zero 1))
    {c₁ cls : Ext.{u} L (F.obj N) 1} {φ : N ⟶ N}
    (hcls : cls = c₁.comp (Ext.mk₀ (F.map φ)) (add_zero 1)) {n : ℕ} {x : Ext.{u} OL L n}
    {y : Ext.{u} O₀ N n} (hy : gysinClass F γ rfl y = x.comp cls (add_comm n 1))
    {z : Ext.{u} O N n} (hz : gysinClass F g rfl z = x.comp c₁ (add_comm n 1)) :
    (Ext.mk₀ e.hom).comp y (zero_add n) = z.comp (Ext.mk₀ φ) (add_zero n) := (hg n).1 (by
  simp only [gysinClass, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, hγ, hcls,
    Ext.comp_assoc_of_second_deg_zero] at hy hz ⊢
  rw [hy, ← Ext.comp_assoc_of_third_deg_zero g, hz, Ext.comp_assoc_of_third_deg_zero])

variable {k : Type u} [Field k] [Linear k C] [Linear k B] [F.Linear k]

/-- The change of the class of a fibre reading finite-dimensional classes onto those of an
isomorphic source is inverted on classes by an endomorphism. -/
theorem exists_inverse_of_changed {OL L : B} {O O₀ N : C} {g : Ext.{u} OL (F.obj O) 1}
    (hg : ∀ m, Function.Bijective (gysinClass F g (N := N) (m := m) rfl)) {e : O ≅ O₀}
    {γ : Ext.{u} OL (F.obj O₀) 1} (hγ : γ = g.comp (Ext.mk₀ (F.map e.hom)) (add_zero 1))
    {c₁ cls : Ext.{u} L (F.obj N) 1} {φ : N ⟶ N}
    (hcls : cls = c₁.comp (Ext.mk₀ (F.map φ)) (add_zero 1))
    (hγN : ∀ m, Function.Bijective (gysinClass F γ (N := N) (m := m) rfl))
    {W : Type*} [AddCommGroup W] [_root_.Module k W] [FiniteDimensional k W]
    (f : W → ∀ n, Ext.{u} OL L n) (bottom : W →ₗ[k] ∀ n, Ext.{u} O₀ N n)
    (hb : Function.Surjective bottom) (he : ∀ x, fibreRestrict k F hγN cls (f x) = bottom x) :
    ∃ χ : N ⟶ N, ∀ z : ∀ n, Ext.{u} O N n, gradedPost (gradedPost z φ) χ = z := by
  let pre : (∀ n, Ext.{u} O₀ N n) →ₗ[k] ∀ n, Ext.{u} O N n :=
    { toFun := gradedPre e.hom
      map_add' := fun x y => funext fun n => by simp [gradedPre]
      map_smul' := fun r x => funext fun n => by simp [gradedPre] }
  have hpre : Function.Surjective (pre ∘ₗ bottom) := fun z => by
    obtain ⟨x, hx⟩ := hb (gradedPre e.inv z)
    exact ⟨x, funext fun n => by simp [pre, gradedPre, hx]⟩
  have : FiniteDimensional k (∀ n, Ext.{u} O N n) := Module.Finite.of_surjective _ hpre
  choose z hz using fun x n => (hg n).2 ((f x n).comp c₁ (add_comm n 1))
  refine exists_inverse_of_factor (k := k) φ (pre ∘ₗ bottom) z hpre fun x => funext fun n => ?_
  have h := gysinClass_fibreRestrict k F hγN cls (f x) n
  rw [he x] at h
  exact comp_eq_comp_of_changes F hg hγ hcls h (hz x n)

end Changed

set_option maxHeartbeats 1000000 in
-- the data of the pair and of its opposite stand in one statement
/-- **The exchanged readings of a pair and its opposite** in the Satake category. -/
theorem exists_exchanged_readings_satake
    {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
    [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
    (ρ : MatrixRealisation k H) {Λ : Type u} [AddCommGroup Λ] [_root_.Module.Free ℤ Λ]
    [_root_.Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
    [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
    [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
    (γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
      ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
      (d n))
    (hγ : ∀ n, IsFundamentalClass (γ n))
    [MonoidalCategory (ρ.SatakeCategory P)] {N a b : ℕ} (hb : N + a = b) (hb' : a + N = b)
    {A A' : ρ.SatakeCategory P} (hA : HasSatakeLevel ρ P A N) (hA' : HasSatakeLevel ρ P A' a)
    -- the products of the two orders at the level of the families
    (hAA : StableSystem.start (A ⊗ A').obj ≤ b) (hA'A : StableSystem.start (A' ⊗ A).obj ≤ b)
    (hM : supportedModules ρ b (StableSystem.obj (A ⊗ A').obj b))
    (hM' : supportedModules ρ b (StableSystem.obj (A' ⊗ A).obj b))
    (hhol : IsHolonomicDModule (windowObj ρ P (A ⊗ A') 0 b : (windowSpace ρ 0 b).Modules))
    (hhol' : IsHolonomicDModule (windowObj ρ P (A' ⊗ A) 0 b : (windowSpace ρ 0 b).Modules))
    -- the roots and the two points
    {R' : Type u} [CommRing R'] [Algebra k R'] [Algebra k[X] R'] [IsScalarTower k k[X] R']
    [IsLocalization.Away (X : k[X]) R'] [Algebra.Smooth k R']
    (hs : IsUnit (IsScalarTower.toAlgHom k k[X] R' X)) {r q r' q' : R'[X]}
    (hq : IsRootMultiplier N a (IsScalarTower.toAlgHom k k[X] R' X) r q)
    (hq' : IsRootMultiplier a N (IsScalarTower.toAlgHom k k[X] R' X) r' q') {t : k} (ht : t ≠ 0)
    (ψ ψ' : R' →ₐ[k] k) (hψ : ψ (IsScalarTower.toAlgHom k k[X] R' X) = t)
    (hψ' : ψ' (IsScalarTower.toAlgHom k k[X] R' X) = -t)
    (σ₀ : ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k ⟶ ρ.latticeAmbient b k)
    (hσ₀ : rationalSlice ψ (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k) ≫
      familySumAmbient ρ (slotRootSplit ρ N a b (IsScalarTower.toAlgHom k k[X] R' X) r q)
        (fun j => (exists_inverse_slotRootSplit ρ hs hq hb j).imp fun _ e => e.1) ≫ prod.fst = σ₀)
    [IsClosedImmersion σ₀.left] [PreservesFiniteLimits (pushforwardDModule σ₀)]
    [PreservesFiniteColimits (pushforwardDModule σ₀)]
    (σ₀' : ρ.latticeAmbient a k ⨯ ρ.latticeAmbient N k ⟶ ρ.latticeAmbient b k)
    (hσ₀' : rationalSlice ψ' (ρ.latticeAmbient a k ⨯ ρ.latticeAmbient N k) ≫
      familySumAmbient ρ (slotRootSplit ρ a N b (IsScalarTower.toAlgHom k k[X] R' X) r' q')
        (fun j => (exists_inverse_slotRootSplit ρ hs hq' hb' j).imp fun _ e => e.1) ≫ prod.fst =
          σ₀')
    [IsClosedImmersion σ₀'.left] [PreservesFiniteLimits (pushforwardDModule σ₀')]
    [PreservesFiniteColimits (pushforwardDModule σ₀')]
    -- the two families
    [IsOpenImmersion (parameterChange (IsScalarTower.toAlgHom k k[X] R')
      (ρ.latticeAmbient b k)).left]
    {L L' : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k ⨯ baseOver k k[X]))}
    (hL : IsHolonomicDModule L) (hL' : IsHolonomicDModule L')
    (hLe : ∀ (Q : SheafOfModules.{u} (differentialOperatorSheaf _)) (p : L ⟶ Q), Epi p →
      isQuasicoherentDModule _ Q →
        IsZero (Q.over (puncture (ambientVariety ρ b) (X : k[X]))) → IsZero Q)
    (hL'i : ∀ (Q : SheafOfModules.{u} (differentialOperatorSheaf _)) (f : Q ⟶ L'), Mono f →
      isQuasicoherentDModule _ Q →
        IsZero (Q.over (puncture (ambientVariety ρ b) (X : k[X]))) → IsZero Q)
    (e : (restrictDModules (parameterChange (IsScalarTower.toAlgHom k k[X] R')
        (ρ.latticeAmbient b k))).obj L ≅
      (pushforwardDModule (familySumAmbient ρ
          (slotRootSplit ρ N a b (IsScalarTower.toAlgHom k k[X] R' X) r q)
          fun j => (exists_inverse_slotRootSplit ρ hs hq hb j).imp fun _ e => e.1)).obj
        ((modulePullback (prod.fst : (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k) ⨯
          baseOver k R' ⟶ _)).obj
          (((externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).obj
            (StableSystem.obj A.obj N)).obj (StableSystem.obj A'.obj a))))
    (e' : (restrictDModules (parameterChange (IsScalarTower.toAlgHom k k[X] R')
        (ρ.latticeAmbient b k))).obj L' ≅
      (pushforwardDModule (familySumAmbient ρ
          (slotRootSplit ρ a N b (IsScalarTower.toAlgHom k k[X] R' X) r' q')
          fun j => (exists_inverse_slotRootSplit ρ hs hq' hb' j).imp fun _ e => e.1)).obj
        ((modulePullback (prod.fst : (ρ.latticeAmbient a k ⨯ ρ.latticeAmbient N k) ⨯
          baseOver k R' ⟶ _)).obj
          (((externalProduct (ρ.latticeAmbient a k) (ρ.latticeAmbient N k)).obj
            (StableSystem.obj A'.obj a)).obj (StableSystem.obj A.obj N))))
    -- the slices
    [(sliceImage (prod.fst ≫ inverseLattice ρ b)
        (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))).Additive]
    [(sliceImage (prod.fst ≫ inverseLattice ρ b)
        (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))).Linear k]
    [PreservesFiniteLimits (sliceImage (prod.fst ≫ inverseLattice ρ b)
        (parameterFunction (ρ.latticeAmbient b k) (X : k[X])))]
    [PreservesFiniteColimits (sliceImage (prod.fst ≫ inverseLattice ρ b)
        (parameterFunction (ρ.latticeAmbient b k) (X : k[X])))]
    [(sliceImage prod.fst (parameterFunction (ρ.latticeAmbient b k) (X - C t : k[X]))).Additive]
    [(sliceImage prod.fst (parameterFunction (ρ.latticeAmbient b k) (X - C t : k[X]))).Linear k]
    [PreservesFiniteLimits
      (sliceImage prod.fst (parameterFunction (ρ.latticeAmbient b k) (X - C t : k[X])))]
    [PreservesFiniteColimits
      (sliceImage prod.fst (parameterFunction (ρ.latticeAmbient b k) (X - C t : k[X])))]
    [(sliceImage prod.fst (parameterFunction (ρ.latticeAmbient b k) (X - C (-t) : k[X]))).Additive]
    [(sliceImage prod.fst (parameterFunction (ρ.latticeAmbient b k) (X - C (-t) : k[X]))).Linear k]
    [PreservesFiniteLimits
      (sliceImage prod.fst (parameterFunction (ρ.latticeAmbient b k) (X - C (-t) : k[X])))]
    [PreservesFiniteColimits
      (sliceImage prod.fst (parameterFunction (ρ.latticeAmbient b k) (X - C (-t) : k[X])))]
    (θ₀ : (cutTarget (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))).obj L ≅
      (sliceImage (prod.fst ≫ inverseLattice ρ b)
        (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))).obj
          (windowObj ρ P (A ⊗ A') 0 b : (windowSpace ρ 0 b).Modules))
    (θ₀' : (cutTarget (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))).obj L' ≅
      (sliceImage (prod.fst ≫ inverseLattice ρ b)
        (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))).obj
          (windowObj ρ P (A' ⊗ A) 0 b : (windowSpace ρ 0 b).Modules))
    (θ₁ : (cutTarget (parameterFunction (ρ.latticeAmbient b k) (X - C t : k[X]))).obj L ≅
      (sliceImage prod.fst (parameterFunction (ρ.latticeAmbient b k) (X - C t : k[X]))).obj
        ((pushforwardDModule σ₀).obj
          (((externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).obj
            (StableSystem.obj A.obj N)).obj (StableSystem.obj A'.obj a))))
    (θ₁' : (cutTarget (parameterFunction (ρ.latticeAmbient b k) (X - C (-t) : k[X]))).obj L' ≅
      (sliceImage prod.fst (parameterFunction (ρ.latticeAmbient b k) (X - C (-t) : k[X]))).obj
        ((pushforwardDModule σ₀').obj
          (((externalProduct (ρ.latticeAmbient a k) (ρ.latticeAmbient N k)).obj
            (StableSystem.obj A'.obj a)).obj (StableSystem.obj A.obj N))))
    -- the classes at the origin
    {Z : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ 0 b))}
    (κ₀ : Z ⟶ (modulePullback (graphLattice ρ 0 b)).obj (structureModule (ρ.latticeAmbient b k)))
    [IsIso κ₀] (e₀ : structureModule (graphAmbient ρ 0 b) ≅ Z)
    (φ : (windowObj ρ P (A ⊗ A') 0 b : (windowSpace ρ 0 b).Modules) ⟶ windowObj ρ P (A ⊗ A') 0 b)
    (φ' : (windowObj ρ P (A' ⊗ A) 0 b : (windowSpace ρ 0 b).Modules) ⟶ windowObj ρ P (A' ⊗ A) 0 b)
    {γ₀ : Ext (structureModule (ρ.latticeAmbient b k ⨯ baseOver k k[X]))
      ((sliceImage (prod.fst ≫ inverseLattice ρ b)
        (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))).obj Z) 1}
    (hγ₀ : γ₀ = (sliceClass (prod.fst ≫ inverseLattice ρ b)
      (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))).comp
        (Ext.mk₀ ((sliceImage (prod.fst ≫ inverseLattice ρ b)
          (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))).map e₀.hom)) (add_zero 1))
    {cls : Ext L ((sliceImage (prod.fst ≫ inverseLattice ρ b)
      (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))).obj
        (windowObj ρ P (A ⊗ A') 0 b : (windowSpace ρ 0 b).Modules)) 1}
    (hcls : cls = ((cut (parameterFunction (ρ.latticeAmbient b k) (X : k[X])) L).comp
        (Ext.mk₀ θ₀.hom) (add_zero 1)).comp (Ext.mk₀ ((sliceImage (prod.fst ≫ inverseLattice ρ b)
          (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))).map φ)) (add_zero 1))
    {cls' : Ext L' ((sliceImage (prod.fst ≫ inverseLattice ρ b)
      (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))).obj
        (windowObj ρ P (A' ⊗ A) 0 b : (windowSpace ρ 0 b).Modules)) 1}
    (hcls' : cls' = ((cut (parameterFunction (ρ.latticeAmbient b k) (X : k[X])) L').comp
        (Ext.mk₀ θ₀'.hom) (add_zero 1)).comp (Ext.mk₀ ((sliceImage (prod.fst ≫ inverseLattice ρ b)
          (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))).map φ')) (add_zero 1))
    (hgN : ∀ m, Function.Bijective (gysinClass (sliceImage (prod.fst ≫ inverseLattice ρ b)
      (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))) γ₀
        (N := (windowObj ρ P (A ⊗ A') 0 b : (windowSpace ρ 0 b).Modules)) (m := m) rfl))
    (hgN' : ∀ m, Function.Bijective (gysinClass (sliceImage (prod.fst ≫ inverseLattice ρ b)
      (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))) γ₀
        (N := (windowObj ρ P (A' ⊗ A) 0 b : (windowSpace ρ 0 b).Modules)) (m := m) rfl))
    (hg₁ : ∀ m, Function.Bijective (gysinClass
      (sliceImage prod.fst (parameterFunction (ρ.latticeAmbient b k) (X - C t : k[X])))
      (sliceClass prod.fst (parameterFunction (ρ.latticeAmbient b k) (X - C t : k[X])))
        (N := (pushforwardDModule σ₀).obj
          (((externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).obj
            (StableSystem.obj A.obj N)).obj (StableSystem.obj A'.obj a))) (m := m) rfl))
    (hg₁' : ∀ m, Function.Bijective (gysinClass
      (sliceImage prod.fst (parameterFunction (ρ.latticeAmbient b k) (X - C (-t) : k[X])))
      (sliceClass prod.fst (parameterFunction (ρ.latticeAmbient b k) (X - C (-t) : k[X])))
        (N := (pushforwardDModule σ₀').obj
          (((externalProduct (ρ.latticeAmbient a k) (ρ.latticeAmbient N k)).obj
            (StableSystem.obj A'.obj a)).obj (StableSystem.obj A.obj N))) (m := m) rfl))
    (hL₁' : Function.Bijective (sliceFactorFibre prod.fst
      (parameterFunction (ρ.latticeAmbient b k) (X - C (-t) : k[X])) θ₁' hg₁').restrict)
    (eF : (ρ.cohomology P γ).obj (A ⊗ A') ≃ₗ[k]
      ∀ n, Ext (structureModule (ρ.latticeAmbient b k ⨯ baseOver k k[X])) L n)
    (eF' : (ρ.cohomology P γ).obj (A' ⊗ A) ≃ₗ[k]
      ∀ n, Ext (structureModule (ρ.latticeAmbient b k ⨯ baseOver k k[X])) L' n)
    (he : ∀ x, fibreRestrict k _ hgN cls (eF x) =
      bottomClasses ρ (bottomTheta ρ) κ₀ γ hγ (A ⊗ A') x)
    (he' : ∀ x, fibreRestrict k _ hgN' cls' (eF' x) =
      bottomClasses ρ (bottomTheta ρ) κ₀ γ hγ (A' ⊗ A) x)
    -- the Künneth equivalences
    (v : structureModule (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k) ≅
      ((externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).obj
        (structureModule (ρ.latticeAmbient N k))).obj (structureModule (ρ.latticeAmbient a k)))
    (v' : structureModule (ρ.latticeAmbient a k ⨯ ρ.latticeAmbient N k) ≅
      ((externalProduct (ρ.latticeAmbient a k) (ρ.latticeAmbient N k)).obj
        (structureModule (ρ.latticeAmbient a k))).obj (structureModule (ρ.latticeAmbient N k)))
    (G : ∀ m, Ext (structureModule (ρ.latticeAmbient b k))
      ((pushforwardDModule σ₀).obj
        (structureModule (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k))) m)
    (hGb : ∀ M, Function.Bijective fun x : ∀ l,
        Ext (structureModule (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k)) M l =>
      gradedComp G (gradedMap (pushforwardDModule σ₀) x))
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
    (κ : (ρ.cohomology P γ).obj A ⊗[k] (ρ.cohomology P γ).obj A' ≃ₗ[k]
      ∀ n, Ext (structureModule (ρ.latticeAmbient b k)) ((pushforwardDModule σ₀).obj
        (((externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).obj
          (StableSystem.obj A.obj N)).obj (StableSystem.obj A'.obj a))) n)
    (hκ : ∀ x y, κ (x ⊗ₜ y) = gradedComp G (gradedMap (pushforwardDModule σ₀) (gradedPre v.hom
      (productClasses.{u, u} k (externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k))
        (structureModule (ρ.latticeAmbient N k)) (StableSystem.obj A.obj N)
        (structureModule (ρ.latticeAmbient a k)) (StableSystem.obj A'.obj a)
        (cohomologyClasses ρ γ hγ A N x) (cohomologyClasses ρ γ hγ A' a y)))))
    (κ' : (ρ.cohomology P γ).obj A' ⊗[k] (ρ.cohomology P γ).obj A ≃ₗ[k]
      ∀ n, Ext (structureModule (ρ.latticeAmbient b k)) ((pushforwardDModule σ₀').obj
        (((externalProduct (ρ.latticeAmbient a k) (ρ.latticeAmbient N k)).obj
          (StableSystem.obj A'.obj a)).obj (StableSystem.obj A.obj N))) n)
    (hκ' : ∀ y x, κ' (y ⊗ₜ x) = gradedComp G' (gradedMap (pushforwardDModule σ₀') (gradedPre v'.hom
      (productClasses.{u, u} k (externalProduct (ρ.latticeAmbient a k) (ρ.latticeAmbient N k))
        (structureModule (ρ.latticeAmbient a k)) (StableSystem.obj A'.obj a)
        (structureModule (ρ.latticeAmbient N k)) (StableSystem.obj A.obj N)
        (cohomologyClasses ρ γ hγ A' a y) (cohomologyClasses ρ γ hγ A N x)))))
    -- the transports and their readings
    {Q Q' P₂ P₂' : Type*} [AddCommGroup Q] [_root_.Module k Q] [AddCommGroup Q']
    [_root_.Module k Q'] [AddCommGroup P₂] [_root_.Module k P₂] [AddCommGroup P₂']
    [_root_.Module k P₂'] {TA : FactorTransport.{u, u} k ((ρ.cohomology P γ).obj A) Q}
    {TB : FactorTransport.{u, u} k ((ρ.cohomology P γ).obj A') Q'}
    {box : Q ⊗[k] ((ρ.cohomology P γ).obj A' : Type u) →ₗ[k] P₂}
    {box' : Q' ⊗[k] ((ρ.cohomology P γ).obj A : Type u) →ₗ[k] P₂'}
    {j : (ρ.cohomology P γ).obj (A ⊗ A') →ₗ[k] P₂}
    {j' : (ρ.cohomology P γ).obj (A' ⊗ A) →ₗ[k] P₂'}
    (S₁ : PairTransport TA box j) (S₂ : PairTransport TB box' j')
    (u₁ : (pushforwardDModule σ₀).obj
        (((externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).obj
          (StableSystem.obj A.obj N)).obj (StableSystem.obj A'.obj a)) ⟶
      (pushforwardDModule σ₀).obj
        (((externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).obj
          (StableSystem.obj A.obj N)).obj (StableSystem.obj A'.obj a)))
    (u₁' : (pushforwardDModule σ₀').obj
        (((externalProduct (ρ.latticeAmbient a k) (ρ.latticeAmbient N k)).obj
          (StableSystem.obj A'.obj a)).obj (StableSystem.obj A.obj N)) ⟶
      (pushforwardDModule σ₀').obj
        (((externalProduct (ρ.latticeAmbient a k) (ρ.latticeAmbient N k)).obj
          (StableSystem.obj A'.obj a)).obj (StableSystem.obj A.obj N)))
    (hread : ∀ x, S₁.res₁ (S₁.family x) = S₁.box₁ (TA.source.rTensor ((ρ.cohomology P γ).obj A')
      (κ.symm (gradedPost ((sliceFactorFibre prod.fst
        (parameterFunction (ρ.latticeAmbient b k) (X - C t : k[X])) θ₁ hg₁).restrict (eF x)) u₁))))
    (hread' : ∀ x, S₂.res₁ (S₂.family x) = S₂.box₁ (TB.source.rTensor ((ρ.cohomology P γ).obj A)
      (κ'.symm (gradedPost ((sliceFactorFibre prod.fst
        (parameterFunction (ρ.latticeAmbient b k) (X - C (-t) : k[X])) θ₁' hg₁').restrict (eF' x))
        u₁')))) :
    ∃ f : A ⊗ A' ⟶ A' ⊗ A, ∀ x, ∃ s,
      S₁.res₁ (S₁.family x) = S₁.box₁ (TA.source.rTensor ((ρ.cohomology P γ).obj A') s) ∧
      S₂.res₁ (S₂.family (((ρ.cohomology P γ).map f).hom x)) =
        S₂.box₁ (TB.source.rTensor ((ρ.cohomology P γ).obj A)
          (TensorProduct.comm k _ _ s)) := by
  let : ∀ T : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf T)) :=
    fun _ => HasDerivedCategory.standard _
  obtain ⟨I⟩ := nonempty_holonomicInputs (holonomicPreservation.{u + 1} (k := k))
  have := finite_cohomology hG P ρ γ hγ
  have := isIso_latticeTranslation ρ b t
  have : IsIso (lineProductTranslation ρ b).left :=
    inferInstanceAs (IsIso ((Over.forget _).map
      (productTranslation ρ b lineInvolution_comp_self lineInvolution_X).hom))
  have : IsIso (𝟙 (graphAmbient ρ 0 b) : _ ⟶ _).left :=
    inferInstanceAs (IsIso (𝟙 (graphAmbient ρ 0 b).left))
  have : IsIso (𝟙 (ρ.latticeAmbient b k) : _ ⟶ _).left :=
    inferInstanceAs (IsIso (𝟙 (ρ.latticeAmbient b k).left))
  have : (modulePullback (latticeTranslation ρ b t)).Linear k := linear_transferPullback _
  have hbot := bijective_bottomClasses ρ (bottomTheta ρ) κ₀ γ hγ (A ⊗ A') hAA hM
  have hbot' := bijective_bottomClasses ρ (bottomTheta ρ) κ₀ γ hγ (A' ⊗ A) hA'A hM'
  obtain ⟨χ, hχ⟩ := exists_inverse_of_changed _
    (fun m => bijective_gysinClass_originSlice ρ b hhol m) hγ₀ hcls hgN eF
    (bottomClasses ρ (bottomTheta ρ) κ₀ γ hγ (A ⊗ A')) hbot.2 he
  have := smoothOfRelativeDimension_fst_away (prodVariety (ambientVariety ρ N) (ambientVariety ρ a))
    (R' := R')
  have hline : PreservesFiniteLimits (lineSliceImage ρ b 0) ∧
      PreservesFiniteColimits (lineSliceImage ρ b 0) ∧ (lineSliceImage ρ b 0).Additive ∧
        (lineSliceImage ρ b 0).Linear k :=
    exact_sliceImage_parameterFunction (ambientVariety ρ b) (X - C (0 : k) : k[X])
  obtain ⟨_, _, _, _⟩ := hline
  have hX₂' : IsHolonomicDModule ((pushforwardDModule σ₀').obj
      (((externalProduct (ρ.latticeAmbient a k) (ρ.latticeAmbient N k)).obj
        (StableSystem.obj A'.obj a)).obj (StableSystem.obj A.obj N))) := by
    have : IsClosedImmersion (toSchemeHom (X := prodVariety (ambientVariety ρ a)
        (ambientVariety ρ N)) (Y := ambientVariety ρ b) (ObjectProperty.homMk σ₀')) :=
      ‹IsClosedImmersion σ₀'.left›
    exact isHolonomicDModule_pushforward (X := prodVariety (ambientVariety ρ a)
      (ambientVariety ρ N)) (Y := ambientVariety ρ b) (ObjectProperty.homMk σ₀')
      (isHolonomicDModule_externalProduct inferInstance (hA'.2 a le_rfl).1.1 (hA.2 N le_rfl).1.1)
  exact exists_exchanged_readings_line ρ I t (ρ.cohomology P γ) hhol hhol' hX₂' θ₀ θ₀' θ₁ θ₁'
    (exists_map_cutTarget_eq_translation ρ hb hs hq hq' e' I ht
      (isHolonomicDModule_externalProduct inferInstance (hA.2 N le_rfl).1.1 (hA'.2 a le_rfl).1.1)
      (isHolonomicDModule_externalProduct inferInstance (hA'.2 a le_rfl).1.1 (hA.2 N le_rfl).1.1)
      hL hL' hLe hL'i e)
    φ χ φ' hχ e₀ hγ₀ hcls hcls' hgN hgN' hg₁ hg₁' hL₁' eF eF'
    (bottomClasses ρ (bottomTheta ρ) κ₀ γ hγ (A ⊗ A'))
    (bottomClasses ρ (bottomTheta ρ) κ₀ γ hγ (A' ⊗ A)) hbot'.1 he he'
    (fun v₀ _ φ₀ => exists_hom_of_readings_level ρ (bottomTheta ρ) γ hγ hAA hA'A hM hM' κ₀
      (modulePullback (𝟙 (graphAmbient ρ 0 b))) (transferPullbackIdIso _) φ₀ v₀)
    S₁ S₂ κ κ'
    (exists_swap_lattice_kunneth ρ hb hb' hs hq hq' ψ ψ' hψ hψ' hG γ hγ A A'
      (hA.2 N le_rfl).1 (hA'.2 a le_rfl).1 σ₀ hσ₀ σ₀' hσ₀' v v' G hGb hdeg G' hdeg' κ hκ κ' hκ')
    u₁ u₁' hread hread'

end SatakePackage.SatakeTheory.Exchange

end
