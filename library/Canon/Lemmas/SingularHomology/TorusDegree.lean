import Canon.Lemmas.AlgebraicTopology.RelChainClass
import Canon.Lemmas.Manifold.FundamentalClassGenerator
import Canon.Lemmas.Manifold.TorusCubeCycle
import Canon.Lemmas.SingularHomology.EuclideanLocal
import Canon.Lemmas.SingularHomology.ZeroSetLocalDegree
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The fundamental class of the flat torus against a finite zero set

The class of the cube cycle of `ℝᵈ / ℤᵈ` generates the local homology at every point, with the same
value in every translate of a fixed parametrisation.  So there is an isomorphism
`ε : H_d(ℝᵈ, ℝᵈ ∖ 0; ℤ) ≅ ℤ` for which the class of a chart with finitely many zeros takes on the
torus the value `∑ (product of the signs of the coordinates)`.

## Main definitions and results

* `Manifold.FlatTorus.torusClass`: the class of the cube cycle.
* `Manifold.FlatTorus.param`: the parametrisation of the open cube around a point.
* `Manifold.FlatTorus.exists_localClass_eq_sum_signs`: the count of zeros with signs.
-/

open CategoryTheory Set Topology Module AlgebraicTopology
open scoped Manifold

noncomputable section

namespace AlgebraicTopology.ZeroSetChart

variable {X : Type} [TopologicalSpace X] [T1Space X] {ι : Type}

/-- A class that spans the local homology at the centre of a parametrisation spans the local
homology of `ℝ^ι` at zero after the class of the parametrisation. -/
theorem span_localClass_coordChart (e : C(ι → ℝ, X)) (he : IsOpenEmbedding e) (k : ℕ)
    (w : (singularChainComplexB ℤ X).homology k)
    (hw : Submodule.span ℤ {(toRelative ℤ ({e 0}ᶜ : Set X) k).hom w} = ⊤) :
    Submodule.span ℤ {((coordChart e he).localClass ℤ k).hom w} = ⊤ := by
  let c := coordChart e he
  have hc : c.zeroSetᶜ = ({e 0}ᶜ : Set X) := by rw [zeroSet_coordChart]
  have hi := c.isIso_map_incl ℤ k
  have hj : IsIso (relativeHomology.map ℤ c.toMap (subset_univ c.puncturedNhd)
      (subset_univ ({0}ᶜ : Set (ι → ℝ))) (mapsTo_univ c.toMap univ) c.mapsTo_toMap k) := by
    refine relativeHomology.isIso_map_of_isOpenEmbedding ℤ c.toMap
      he.isEmbedding.toHomeomorph.symm.isOpenEmbedding isClosed_singleton
      (fun y _ => ⟨⟨e y, mem_range_self y⟩, coordChart_toMap_apply e he y _⟩) ?_ c.mapsTo_toMap k
    ext y
    simp only [puncturedNhd, mem_compl_iff, mem_preimage, mem_singleton_iff]
    exact not_congr ⟨fun h => (c.mem_zeroSet_iff y.2).1 h, fun h => (c.mem_zeroSet_iff y.2).2 h⟩
  have hw' : Submodule.span ℤ {(toRelative ℤ c.zeroSetᶜ k).hom w} = ⊤ := by
    rw [hc]
    exact hw
  let ψ := inv (relativeHomology.map ℤ c.incl (subset_univ c.puncturedNhd)
      (subset_univ c.zeroSetᶜ) (mapsTo_univ c.incl univ) c.mapsTo_incl k) ≫
    relativeHomology.map ℤ c.toMap (subset_univ c.puncturedNhd) (subset_univ _)
      (mapsTo_univ c.toMap univ) c.mapsTo_toMap k
  have hsurj : Function.Surjective ψ.hom := (ConcreteCategory.bijective_of_isIso ψ).2
  have h := congrArg (Submodule.map ψ.hom) hw'
  rw [Submodule.map_span, image_singleton, Submodule.map_top,
    LinearMap.range_eq_top.2 hsurj] at h
  exact h

omit [T1Space X] in
/-- The class of a cycle of finite chains, seen relative to a subset, is the class of the chain
modulo the subset. -/
theorem toRelative_cycleClass (S : Set X) (j : ℕ) (z : singularChain X (j + 1))
    (hz : singularChainBoundary X (j + 1) z = 0) :
    (toRelative ℤ S (j + 1)).hom (cycleClass ℤ (singularChainComplexB ℤ X) (j + 1)
        ((singularChainLinearEquivFinsupp ℤ X (j + 1)).symm z)) = relChainClass S (j + 1) z := by
  have hcyc : IsCycle ℤ (singularChainComplexB ℤ X) (j + 1)
      ((singularChainLinearEquivFinsupp ℤ X (j + 1)).symm z) := by
    rw [isCycle_succ_iff, ← singularChainLinearEquivFinsupp_symm_singularChainBoundary, hz,
      map_zero]
  rw [toRelative, ModuleCat.hom_comp, LinearMap.comp_apply, homologyMap_cycleClass ℤ _ _ _ hcyc,
    relativeHomology.fromAbsolute_cycleClass ℤ _ _ _ _ _ (isCycle_map ℤ _ _ _ hcyc)]
  rfl

end AlgebraicTopology.ZeroSetChart

namespace Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [T2Space M]
  {o : Orientation I M}

/-- A fundamental cycle of a manifold without boundary spans the local homology at every
point. -/
theorem IsFundamentalCycle.span_relChainClass [BoundarylessManifold I M] {j : ℕ}
    {z : singularChain M (j + 1)} (hz : IsFundamentalCycle o z) (x : M) :
    Submodule.span ℤ {relChainClass ({x}ᶜ : Set M) (j + 1) z} = ⊤ := by
  have hb : singularChainBoundary M (j + 1) z ∈ singularChainsIn M ({x}ᶜ : Set M) j := by
    rw [hz.boundary_eq_zero]
    exact Submodule.zero_mem _
  have hint : I.IsInteriorPoint x := BoundarylessManifold.isInteriorPoint
  rw [eq_top_iff]
  rintro κ -
  obtain ⟨c, hc, rfl⟩ := exists_relChainClass_eq ({x}ᶜ : Set M) j κ
  obtain ⟨a, ha⟩ := IsLocalCycleAt.exists_homologousRel_zsmul hz.1 hint (hz.2.2 x hint)
    (c := c) hc
  have haz : singularChainBoundary M (j + 1) (a • z) ∈
      singularChainsIn M ({x}ᶜ : Set M) (j + 1 - 1) := by
    rw [map_zsmul]
    exact Submodule.smul_mem _ a hb
  rw [← relChainClass_eq_of_homologousRel (n := j + 1) haz ha,
    relChainClass_zsmul (n := j + 1) hb]
  exact zsmul_mem (Submodule.mem_span_singleton_self _) a

end Manifold

namespace Manifold.FlatTorus

/-- The class of the cube cycle in the homology of the torus of dimension `d`. -/
def torusClass (d : ℕ) : (singularChainComplexB ℤ (FlatTorus d)).homology d :=
  cycleClass ℤ (singularChainComplexB ℤ (FlatTorus d)) d
    ((singularChainLinearEquivFinsupp ℤ (FlatTorus d) d).symm (cubeCycle d))

/-- The torus class generates the local homology at every point. -/
theorem span_toRelative_torusClass (m : ℕ) (x : FlatTorus (m + 1)) :
    Submodule.span ℤ {(ZeroSetChart.toRelative ℤ ({x}ᶜ : Set (FlatTorus (m + 1))) (m + 1)).hom
      (torusClass (m + 1))} = ⊤ := by
  rw [torusClass, ZeroSetChart.toRelative_cycleClass _ _ _ (singularChainBoundary_cubeCycle _)]
  exact (isFundamentalCycle_cubeCycle m).span_relChainClass x

/-- The class of the point generates the local homology of the torus of dimension zero. -/
theorem span_toRelative_torusClass_zero (x : FlatTorus 0) :
    Submodule.span ℤ {(ZeroSetChart.toRelative ℤ ({x}ᶜ : Set (FlatTorus 0)) 0).hom
      (torusClass 0)} = ⊤ := by
  set S : Set (FlatTorus 0) := {x}ᶜ
  have hb : ∀ z : singularChain (FlatTorus 0) 0,
      singularChainBoundary (FlatTorus 0) 0 z ∈
        singularChainsIn (FlatTorus 0) S (0 - 1) := fun z => by
    have h0 : singularChainBoundary (FlatTorus 0) 0 z = 0 := rfl
    rw [h0]
    exact Submodule.zero_mem _
  have h1 : (ZeroSetChart.toRelative ℤ S 0).hom (torusClass 0) =
      relChainClass S 0 (cubeCycle 0) := by
    rw [torusClass, ZeroSetChart.toRelative, ModuleCat.hom_comp,
      LinearMap.comp_apply, homologyMap_cycleClass ℤ _ _ _ (isCycle_zero ℤ _),
      relativeHomology.fromAbsolute_cycleClass ℤ _ _ _ _ _ (isCycle_zero ℤ _)]
    rfl
  rw [h1, eq_top_iff]
  rintro κ -
  obtain ⟨y, -, rfl⟩ := exists_cycleClass ℤ 0 κ
  obtain ⟨z, rfl⟩ := toRelativeChain_surjective S 0 y
  obtain ⟨σ, hσ⟩ : ∃ σ, cubeCycle 0 = Finsupp.single σ 1 := by
    refine ⟨SingularSimplex.affineSimplex (projMap 0)
      (cubeVertex 1), ?_⟩
    refine (Fintype.sum_subsingleton _ (1 : Equiv.Perm (Fin 0))).trans ?_
    rw [Equiv.Perm.sign_one, Units.val_one, one_smul]
    rfl
  have hz : z = z σ • cubeCycle 0 := by
    rw [hσ, Finsupp.smul_single, smul_eq_mul, mul_one]
    refine Finsupp.ext fun τ => ?_
    obtain rfl : τ = σ := SingularSimplex.ext_toMap fun _ => funext fun i => i.elim0
    rw [Finsupp.single_eq_same]
  refine Submodule.mem_span_singleton.2 ⟨z σ, ?_⟩
  refine ((int_smul_eq_zsmul _ _ _).trans (relChainClass_zsmul (n := 0) (hb _) _).symm).trans ?_
  rw [← hz]
  rfl

/-- The map `y ↦ (arctan yᵢ / π)` of the real line onto an open arc of the circle. -/
def arc : C(ℝ, UnitAddCircle) :=
  ⟨fun y => ((Real.arctan y / Real.pi : ℝ) : UnitAddCircle),
    (AddCircle.continuous_mk' 1).comp (Real.continuous_arctan.div_const _)⟩

/-- The arc is an open embedding. -/
theorem isOpenEmbedding_arc : IsOpenEmbedding arc := by
  refine .of_continuous_injective_isOpenMap arc.continuous (fun y z h => ?_) ?_
  · have hy := Real.arctan_mem_Ioo y
    have hz := Real.arctan_mem_Ioo z
    have hp := Real.pi_pos
    obtain ⟨n, hn⟩ := AddCircle.coe_eq_zero_iff 1 |>.1
      ((AddCircle.coe_sub 1 (Real.arctan y / Real.pi) (Real.arctan z / Real.pi)).trans
        (sub_eq_zero.2 h))
    rw [zsmul_one, eq_comm, ← sub_div, div_eq_iff hp.ne'] at hn
    have hn1 : (n : ℝ) < 1 := by nlinarith [hy.1, hy.2, hz.1, hz.2]
    have hn2 : (-1 : ℝ) < n := by nlinarith [hy.1, hy.2, hz.1, hz.2]
    have hn0 : n = 0 := by
      have h1 : n < 1 := by exact_mod_cast hn1
      have h2 : -1 < n := by exact_mod_cast hn2
      omega
    rw [hn0, Int.cast_zero, zero_mul, sub_eq_zero] at hn
    exact Real.arctan_injective hn
  · have h1 : IsOpenEmbedding fun y : ℝ => Real.arctan y / Real.pi :=
      (Homeomorph.mulRight₀ (Real.pi)⁻¹ (inv_ne_zero Real.pi_ne_zero)).isOpenEmbedding.comp
        ((isOpen_Ioo.isOpenEmbedding_subtypeVal).comp
          Real.tanOrderIso.symm.toHomeomorph.isOpenEmbedding)
    exact QuotientAddGroup.isOpenMap_coe.comp h1.isOpenMap

variable {d : ℕ}

/-- The parametrisation of the open cube around `a`. -/
def param (a : FlatTorus d) : C(Fin d → ℝ, FlatTorus d) :=
  ⟨fun y => (fun i => a i + arc (y i) : Fin d → UnitAddCircle),
    continuous_pi fun i => continuous_const.add (arc.continuous.comp (continuous_apply i))⟩

/-- The parametrisation is centred at its point. -/
@[simp]
theorem param_zero (a : FlatTorus d) : param a 0 = a := by
  funext i
  show a i + ((Real.arctan 0 / Real.pi : ℝ) : UnitAddCircle) = a i
  simp

/-- The parametrisation is an open embedding. -/
theorem isOpenEmbedding_param (a : FlatTorus d) : IsOpenEmbedding (param a) :=
  (Homeomorph.addLeft a).isOpenEmbedding.comp
    ((IsOpenEmbedding.piMap fun _ => isOpenEmbedding_arc :
      IsOpenEmbedding fun y : Fin d → ℝ => (fun i => arc (y i) : FlatTorus d)))

/-- **The count of zeros with signs.**  For one isomorphism of `H_{m+1}(ℝᵐ⁺¹, ℝᵐ⁺¹ ∖ 0; ℤ)` with
`ℤ`, a chart on the torus with finitely many zeros `a i`, near which its coordinates have the
signs `s i j` times those of the parameters, takes the value `∑ i, ∏ j, s i j` on the torus
class. -/
theorem exists_localClass_eq_sum_signs (m : ℕ) :
    ∃ ε : relativeHomology ℤ (univ : Set (Fin (m + 1) → ℝ)) ({0}ᶜ : Set (Fin (m + 1) → ℝ))
        (subset_univ _) (m + 1) ≃ₗ[ℤ] ℤ,
      ∀ (c : ZeroSetChart (FlatTorus (m + 1)) (Fin (m + 1) → ℝ)) (I : Type) [Fintype I]
        [DecidableEq I] (a : I → FlatTorus (m + 1)), Function.Injective a → (∀ i, a i ∈ c.nhd) →
        (∀ x ∈ c.zeroSet, ∃ i, a i = x) → ∀ s : I → Fin (m + 1) → ℤˣ,
        (∀ i, ∀ᶠ y in 𝓝 (0 : Fin (m + 1) → ℝ), ∀ (hy : param (a i) y ∈ c.nhd) (j : Fin (m + 1)),
          y j ≠ 0 → 0 < ((s i j : ℤ) : ℝ) * y j * c.toMap ⟨param (a i) y, hy⟩ j) →
        ε ((c.localClass ℤ (m + 1)).hom (torusClass (m + 1))) =
          ∑ i, ((∏ j, s i j : ℤˣ) : ℤ) := by
  let μ := ((ZeroSetChart.coordChart (param 0) (isOpenEmbedding_param 0)).localClass ℤ (m + 1)).hom
    (torusClass (m + 1))
  have hμ : Submodule.span ℤ {μ} = ⊤ :=
    ZeroSetChart.span_localClass_coordChart _ _ _ _ (span_toRelative_torusClass m _)
  obtain ⟨L'⟩ := relativeHomology.nonempty_linearEquiv_pi_compl_zero ℤ (m + 1)
  let L := L'.symm
  have hu : IsUnit (L μ) := by
    have h := congrArg (Submodule.map L.toLinearMap) hμ
    rw [Submodule.map_span, image_singleton, Submodule.map_top,
      LinearMap.range_eq_top.2 L.surjective] at h
    exact Ideal.span_singleton_eq_top.1 h
  refine ⟨L.trans (LinearEquiv.smulOfUnit (hu.unit⁻¹ : ℤˣ)), ?_⟩
  intro c I _ _ a ha hnhd hZ s hs
  have h1 : ∀ i, ((ZeroSetChart.coordChart (param (a i))
      (isOpenEmbedding_param (a i))).localClass ℤ (m + 1)).hom (torusClass (m + 1)) = μ := by
    intro i
    have : PathConnectedSpace (FlatTorus (m + 1)) :=
      proj_surjective.pathConnectedSpace continuous_proj
    let γ := PathConnectedSpace.somePath (a i) 0
    have hh : (⟨fun x => a i + x, continuous_const_add (a i)⟩ :
        C(FlatTorus (m + 1), FlatTorus (m + 1))).Homotopic (ContinuousMap.id _) :=
      ⟨{ toFun := fun p => γ p.1 + p.2
         continuous_toFun := (γ.continuous.comp continuous_fst).add continuous_snd
         map_zero_left := fun x => by simp
         map_one_left := fun x => by simp }⟩
    rw [← ZeroSetChart.localClass_coordChart_eq_of_homotopic ℤ (param 0) (param (a i))
      (isOpenEmbedding_param 0) (isOpenEmbedding_param (a i)) _ hh (add_right_injective (a i))
      (fun y => funext fun j => ?_)]
    show a i j + (0 + arc (y j)) = a i j + arc (y j)
    rw [zero_add]
  have hone : (L.trans (LinearEquiv.smulOfUnit (hu.unit⁻¹ : ℤˣ))) μ = 1 := by
    show ((hu.unit⁻¹ : ℤˣ) : ℤ) * L μ = 1
    exact hu.val_inv_mul
  refine (c.apply_localClass_eq_sum_signs ℤ (fun i => param (a i))
    (fun i => isOpenEmbedding_param (a i)) (by simpa using ha) (by simpa using hnhd)
    (by simpa using hZ) s hs (by simp)
    (L.trans (LinearEquiv.smulOfUnit (hu.unit⁻¹ : ℤˣ))).toLinearMap
    (torusClass (m + 1)) fun i => (congrArg _ (h1 i)).trans hone).trans ?_
  simp

end Manifold.FlatTorus
