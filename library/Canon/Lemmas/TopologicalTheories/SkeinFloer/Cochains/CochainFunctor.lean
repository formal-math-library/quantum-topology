/-
The cochain functor of spaces as the complex of functions on singular simplices.
-/
import Canon.TopologicalTheories.SkeinFloer.CochainSheaf
import Canon.Lemmas.SingularCohomology.Basic
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# The values of the cochain functor

The complex `cochainFunctor k` of a space is the dual of singular chains, in degrees `≥ 0` of the
integers.  Evaluation on simplices identifies it, naturally in the space, with the functions on
simplices and their coboundary; so its homology is singular cohomology, naturally.

## Main results

* `FarTopology.SkeinFloer.cochainFunctorXEquiv` with `cochainFunctorXEquiv_d` and
  `cochainFunctorXEquiv_map`: the terms, the differential, the pull-back.
* `FarTopology.SkeinFloer.isZero_cochainFunctor_X`: the negative degrees.
* `FarTopology.SkeinFloer.cochainHomologyEquiv` with `cochainHomologyEquiv_map`: the homology is
  singular cohomology, naturally.
-/

open CategoryTheory Limits Opposite AlgebraicTopology Simplicial

noncomputable section

namespace FarTopology.SkeinFloer

variable (k : Type) [Field k]

/-- The dual of the singular chains, in natural degrees. -/
def cochainNatFunctor : TopCat.{0}ᵒᵖ ⥤ CochainComplex (ModuleCat.{0} k) ℕ :=
  ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} k)).obj
      (ModuleCat.of k k)).op ⋙
    HomologicalComplex.opFunctor _ _ ⋙
    ((linearYoneda k (ModuleCat.{0} k)).obj (ModuleCat.of k k)).mapHomologicalComplex _

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

variable (X) in
/-- The dual of the singular chains of a space. -/
abbrev natCochains : CochainComplex (ModuleCat.{0} k) ℕ :=
  (cochainNatFunctor k).obj (op (TopCat.of X))

/-- The chain of one simplex. -/
abbrev simplexChain {n : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    ModuleCat.of k k ⟶
      ((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of k k)).X n :=
  (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex σ

variable (X) in
/-- Evaluation on the simplices identifies the dual of the chains with the functions on them. -/
def natCochainsEquiv (n : ℕ) : ↥((natCochains k X).X n) ≃ₗ[k] singularCochain X k n where
  toFun φ σ := (simplexChain k σ ≫ φ).hom 1
  map_add' φ ψ := funext fun σ => LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (Preadditive.comp_add _ _ _ (simplexChain k σ) φ ψ)) 1
  map_smul' r φ := funext fun σ => LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (Linear.comp_smul _ _ _ (simplexChain k σ) r φ)) 1
  invFun f := Sigma.desc fun σ => ModuleCat.ofHom (X := k) (Y := k)
    (LinearMap.toSpanSingleton k k (f σ))
  left_inv φ := by
    refine SSet.chainComplex_hom_ext fun σ => ?_
    refine (Sigma.ι_desc _ σ).trans (ModuleCat.hom_ext (LinearMap.ext_ring ?_))
    exact LinearMap.toSpanSingleton_apply_one _ _ _
  right_inv f := funext fun σ => by
    refine (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (Sigma.ι_desc _ σ)) 1).trans ?_
    exact LinearMap.toSpanSingleton_apply_one _ _ _

/-- The differential is the coboundary. -/
theorem natCochainsEquiv_d (n : ℕ) (φ : ↥((natCochains k X).X n)) :
    natCochainsEquiv k X (n + 1) ((natCochains k X).d n (n + 1) φ) =
      singularCoboundary k X k n (natCochainsEquiv k X n φ) := by
  funext σ
  show (simplexChain k σ ≫
      ((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of k k)).d (n + 1) n ≫ φ).hom 1
        = _
  have e := (Category.assoc (simplexChain k σ) _ φ).symm.trans
    ((congrArg (· ≫ (φ : _ ⟶ ModuleCat.of k k))
      (SSet.ιChainComplex_d _ (ModuleCat.of k k) σ)).trans
        (Preadditive.sum_comp _ _ _))
  refine (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e) 1).trans ?_
  rw [ModuleCat.hom_sum, LinearMap.sum_apply, singularCoboundary_apply_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (Preadditive.zsmul_comp _ _ _)) 1).trans
    rfl

/-- The pull-back is composition with the map. -/
theorem natCochainsEquiv_map (g : C(X, Y)) (n : ℕ) (φ : ↥((natCochains k Y).X n)) :
    natCochainsEquiv k X n (((cochainNatFunctor k).map (TopCat.ofHom g).op).f n φ) =
      singularCochainMap k k n g (natCochainsEquiv k Y n φ) := by
  funext σ
  show (simplexChain k σ ≫ (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom g))
    (ModuleCat.of k k)).f n ≫ φ).hom 1 = _
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((Category.assoc _ _ φ).symm.trans
    (congrArg (· ≫ (φ : _ ⟶ ModuleCat.of k k))
      (SSet.ι_chainComplexMap_f _ _ (TopCat.toSSet.map (TopCat.ofHom g)) (ModuleCat.of k k)
        σ)))) 1

variable (X) in
/-- The term of degree `n` of the cochain functor is the module of functions on simplices. -/
def cochainFunctorXEquiv (n : ℕ) :
    ↥(((cochainFunctor k).obj (op (TopCat.of X))).X (n : ℤ)) ≃ₗ[k] singularCochain X k n :=
  ((natCochains k X).extendXIso ComplexShape.embeddingUpNat
    (rfl : _ = (n : ℤ))).toLinearEquiv.trans
    (natCochainsEquiv k X n)

variable (X) in
/-- The cochain functor vanishes in negative degrees. -/
theorem isZero_cochainFunctor_X {i : ℤ} (hi : i < 0) :
    IsZero (((cochainFunctor k).obj (op (TopCat.of X))).X i) :=
  (natCochains k X).isZero_extend_X ComplexShape.embeddingUpNat i fun n h => by
    have : (n : ℤ) = i := h
    omega

/-- The differential of the cochain functor is the coboundary. -/
theorem cochainFunctorXEquiv_d (n : ℕ)
    (φ : ↥(((cochainFunctor k).obj (op (TopCat.of X))).X (n : ℤ))) :
    cochainFunctorXEquiv k X (n + 1)
        (((cochainFunctor k).obj (op (TopCat.of X))).d (n : ℤ) ((n + 1 : ℕ) : ℤ) φ) =
      singularCoboundary k X k n (cochainFunctorXEquiv k X n φ) := by
  have h := (natCochains k X).extend_d_eq ComplexShape.embeddingUpNat
    (rfl : ComplexShape.embeddingUpNat.f n = (n : ℤ))
    (rfl : ComplexShape.embeddingUpNat.f (n + 1) = ((n + 1 : ℕ) : ℤ))
  refine Eq.trans ?_ (natCochainsEquiv_d k n _)
  refine congrArg (natCochainsEquiv k X (n + 1)) ?_
  refine (congrArg _ (ConcreteCategory.congr_hom h φ)).trans ?_
  exact Iso.inv_hom_id_apply _ _

/-- The pull-back of the cochain functor is composition with the map. -/
theorem cochainFunctorXEquiv_map (g : C(X, Y)) (n : ℕ)
    (φ : ↥(((cochainFunctor k).obj (op (TopCat.of Y))).X (n : ℤ))) :
    cochainFunctorXEquiv k X n (((cochainFunctor k).map (TopCat.ofHom g).op).f (n : ℤ) φ) =
      singularCochainMap k k n g (cochainFunctorXEquiv k Y n φ) := by
  have h := HomologicalComplex.extendMap_f ((cochainNatFunctor k).map (TopCat.ofHom g).op)
    ComplexShape.embeddingUpNat (rfl : ComplexShape.embeddingUpNat.f n = (n : ℤ))
  refine Eq.trans ?_ (natCochainsEquiv_map k g n _)
  refine congrArg (natCochainsEquiv k X n) ?_
  refine (congrArg _ (ConcreteCategory.congr_hom h φ)).trans ?_
  exact Iso.inv_hom_id_apply _ _

section Homology

variable (X) in
/-- The cycle of the dual of the chains given by a cocycle of functions. -/
def natCycle (n : ℕ) : singularCocyclesB k X k n →ₗ[k] ↥((natCochains k X).cycles n) :=
  ((natCochains k X).sc n).moduleCatCyclesIso.inv.hom.comp
    (LinearMap.codRestrict (LinearMap.ker ((natCochains k X).sc n).g.hom)
      ((natCochainsEquiv k X n).symm.toLinearMap.comp (Submodule.subtype _)) fun φ => by
        rw [LinearMap.mem_ker]
        show (natCochains k X).d n ((ComplexShape.up ℕ).next n) _ = 0
        rw [CochainComplex.next]
        apply (natCochainsEquiv k X (n + 1)).injective
        refine ((natCochainsEquiv_d k n _).trans ?_).trans (map_zero _).symm
        refine (congrArg _ ((natCochainsEquiv k X n).apply_symm_apply _)).trans ?_
        exact mem_singularCocycles_iff.1 φ.2)

/-- The cycle of a cocycle is that cocycle. -/
theorem iCycles_natCycle (n : ℕ) (φ : singularCocyclesB k X k n) :
    (natCochains k X).iCycles n (natCycle k X n φ) = (natCochainsEquiv k X n).symm φ.1 :=
  ShortComplex.moduleCatCyclesIso_inv_iCycles_apply _ _

variable (X) in
/-- The class in the homology of the dual of the chains of a cocycle of functions. -/
def natClass (n : ℕ) : singularCocyclesB k X k n →ₗ[k] ↥((natCochains k X).homology n) :=
  ((natCochains k X).homologyπ n).hom.comp (natCycle k X n)

/-- Every class comes from a cocycle. -/
theorem natClass_surjective (n : ℕ) : Function.Surjective (natClass k X n) := by
  intro c
  obtain ⟨z, rfl⟩ :=
    (ModuleCat.epi_iff_surjective ((natCochains k X).homologyπ n)).1 inferInstance c
  have hz : natCochainsEquiv k X n ((natCochains k X).iCycles n z) ∈
      singularCocyclesB k X k n := by
    rw [mem_singularCocycles_iff, ← natCochainsEquiv_d, ← ModuleCat.comp_apply,
      HomologicalComplex.iCycles_d]
    exact map_zero _
  refine ⟨⟨_, hz⟩, congrArg ((natCochains k X).homologyπ n) ?_⟩
  apply (ModuleCat.mono_iff_injective ((natCochains k X).iCycles n)).1 inferInstance
  rw [iCycles_natCycle, LinearEquiv.symm_apply_apply]

/-- The cocycles with zero class are the coboundaries. -/
theorem ker_natClass (n : ℕ) :
    LinearMap.ker (natClass k X n) =
      (singularCoboundariesB k X k n).submoduleOf (singularCocyclesB k X k n) := by
  ext φ
  have hz : natClass k X n φ = 0 ↔ ∃ b, ((natCochains k X).sc n).f b =
      (natCochainsEquiv k X n).symm φ.1 := by
    let S := (natCochains k X).sc n
    have e : S.moduleCatHomologyIso.hom (natClass k X n φ) =
        S.moduleCatLeftHomologyData.π (S.moduleCatCyclesIso.hom (natCycle k X n φ)) :=
      ConcreteCategory.congr_hom S.π_moduleCatCyclesIso_hom _
    have hi : (S.moduleCatCyclesIso.hom (natCycle k X n φ)).1 =
        (natCochainsEquiv k X n).symm φ.1 :=
      (ShortComplex.moduleCatCyclesIso_hom_i_apply _ _).trans (iCycles_natCycle k n φ)
    refine (S.moduleCatHomologyIso.toLinearEquiv.map_eq_zero_iff).symm.trans ?_
    change S.moduleCatHomologyIso.hom (natClass k X n φ) = 0 ↔ _
    rw [e]
    refine (Submodule.Quotient.mk_eq_zero _).trans ⟨?_, ?_⟩
    · rintro ⟨b, hb⟩
      exact ⟨b, (congrArg Subtype.val hb).trans hi⟩
    · rintro ⟨b, hb⟩
      exact ⟨b, Subtype.ext (hb.trans hi.symm)⟩
  rw [LinearMap.mem_ker, hz, Submodule.submoduleOf, Submodule.mem_comap]
  cases n with
  | zero =>
    refine ⟨fun ⟨b, hb⟩ => ?_, fun h => ⟨0, ?_⟩⟩
    · refine mem_singularCoboundaries_zero_iff.2 ?_
      have h0 : ((natCochains k X).sc 0).f = 0 :=
        (natCochains k X).shape _ _ (by simp)
      rw [h0] at hb
      exact (natCochainsEquiv k X 0).symm.injective (hb.symm.trans (map_zero _).symm)
    · rw [map_zero]
      exact ((congrArg _ (mem_singularCoboundaries_zero_iff.1 h)).trans (map_zero _)).symm
  | succ m =>
    have hm : ∀ b, (natCochains k X).d m (m + 1) b = (natCochainsEquiv k X (m + 1)).symm φ.1 ↔
        singularCoboundary k X k m (natCochainsEquiv k X m b) = φ.1 := fun b => by
      rw [← natCochainsEquiv_d, LinearEquiv.eq_symm_apply]
    have hp : (ComplexShape.up ℕ).prev (m + 1) = m := CochainComplex.prev_nat_succ m
    show (∃ b : ↥((natCochains k X).X _), (natCochains k X).d _ (m + 1) b = _) ↔ _
    rw [hp]
    exact ⟨fun ⟨b, hb⟩ => mem_singularCoboundaries_succ_iff.2 ⟨_, (hm b).1 hb⟩,
      fun h => by
      obtain ⟨ψ, hψ⟩ := mem_singularCoboundaries_succ_iff.1 h
      exact ⟨(natCochainsEquiv k X m).symm ψ,
        (hm _).2 (by rw [LinearEquiv.apply_symm_apply]; exact hψ)⟩⟩

variable (X) in
/-- The homology of the dual of the chains is singular cohomology. -/
def natHomologyEquiv (n : ℕ) :
    singularCohomologyB k X k n ≃ₗ[k] ↥((natCochains k X).homology n) :=
  (Submodule.quotEquivOfEq _ _ (ker_natClass k n).symm).trans
    ((natClass k X n).quotKerEquivOfSurjective (natClass_surjective k n))

/-- The class of a cocycle. -/
theorem natHomologyEquiv_mk (n : ℕ) (φ : singularCocyclesB k X k n) :
    natHomologyEquiv k X n (Submodule.Quotient.mk φ) = natClass k X n φ :=
  rfl

/-- The class is natural in the space. -/
theorem homologyMap_natHomologyEquiv (g : C(X, Y)) (n : ℕ) (c : singularCohomologyB k Y k n) :
    HomologicalComplex.homologyMap ((cochainNatFunctor k).map (TopCat.ofHom g).op) n
        (natHomologyEquiv k Y n c) =
      natHomologyEquiv k X n (singularCohomologyB.map k k n g c) := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq c
  rw [singularCohomologyB.map_mk, natHomologyEquiv_mk, natHomologyEquiv_mk]
  simp only [natClass, LinearMap.comp_apply]
  rw [← ModuleCat.comp_apply, HomologicalComplex.homologyπ_naturality, ModuleCat.comp_apply]
  refine congrArg ((natCochains k X).homologyπ n) ?_
  apply (ModuleCat.mono_iff_injective ((natCochains k X).iCycles n)).1 inferInstance
  rw [iCycles_natCycle, ← ModuleCat.comp_apply, HomologicalComplex.cyclesMap_i,
    ModuleCat.comp_apply, iCycles_natCycle, LinearEquiv.eq_symm_apply, natCochainsEquiv_map,
    LinearEquiv.apply_symm_apply]
  rfl

variable (X) in
/-- **The homology of the cochain functor is singular cohomology.** -/
def cochainHomologyEquiv (n : ℕ) :
    singularCohomologyB k X k n ≃ₗ[k]
      ↥(((cochainFunctor k).obj (op (TopCat.of X))).homology (n : ℤ)) :=
  (natHomologyEquiv k X n).trans
    ((natCochains k X).extendHomologyIso ComplexShape.embeddingUpNat
      (rfl : ComplexShape.embeddingUpNat.f n = (n : ℤ))).symm.toLinearEquiv

/-- **The identification with singular cohomology is natural in the space.** -/
theorem cochainHomologyEquiv_map (g : C(X, Y)) (n : ℕ) (c : singularCohomologyB k Y k n) :
    HomologicalComplex.homologyMap ((cochainFunctor k).map (TopCat.ofHom g).op) (n : ℤ)
        (cochainHomologyEquiv k Y n c) =
      cochainHomologyEquiv k X n (singularCohomologyB.map k k n g c) := by
  let e := fun Z => ((cochainNatFunctor k).obj (op Z)).extendHomologyIso
    ComplexShape.embeddingUpNat (rfl : ComplexShape.embeddingUpNat.f n = (n : ℤ))
  apply (e (TopCat.of X)).toLinearEquiv.injective
  refine Eq.trans ?_ ((homologyMap_natHomologyEquiv k g n c).trans
    (Iso.inv_hom_id_apply (e (TopCat.of X)) _).symm)
  refine (ConcreteCategory.congr_hom (HomologicalComplex.extendHomologyIso_hom_naturality
    ((cochainNatFunctor k).map (TopCat.ofHom g).op) ComplexShape.embeddingUpNat
    (rfl : ComplexShape.embeddingUpNat.f n = (n : ℤ))) _).trans ?_
  exact congrArg _ (Iso.inv_hom_id_apply (e (TopCat.of Y)) _)

end Homology

end FarTopology.SkeinFloer
