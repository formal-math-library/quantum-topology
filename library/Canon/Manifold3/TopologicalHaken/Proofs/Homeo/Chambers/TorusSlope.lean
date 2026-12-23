/-
A torus of a minimal decomposition has no class that is a fibre on both of its sides.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.PieceEdges
import Canon.Manifold3.TorusDecomposition.Proofs.BoundaryPiece
import Canon.Manifold3.TorusDecomposition.Proofs.FamilyOrientable
import Canon.Manifold3.TorusDecomposition.Proofs.ParallelTorus
import Canon.Manifold3.TorusDecomposition.Proofs.PieceOfCollar
import Canon.Manifold3.TorusDecomposition.Proofs.RemoveTorus
import Canon.Manifold3.TorusDecomposition.Proofs.SeifertTrees.FibreClass
import Canon.Manifold3.TorusDecomposition.Proofs.SeifertTrees.Torus

/-!
# Slopes beside a torus of a minimal decomposition

The pieces off a band about a decomposition of a closed manifold are toral, injective on
fundamental groups, with the ends of the band for boundary.  A class of a torus other than one
with powers that are powers of orbit classes on both sides gives both sides one slope there, so
the torus could be left out.

## Main results

* `LowDimensionalTopology.Chambers.exists_primitive_curve`
* `LowDimensionalTopology.Chambers.piece_facts`
* `LowDimensionalTopology.Chambers.false_of_common_fibre`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff unitInterval
open Canon (TwoSidedCut curveClass)
open FundamentalGroup (mapOfEq)
open NormalSurfaces.TorusUniqueness NormalSurfaces.SeifertClass

namespace LowDimensionalTopology.Chambers

/-- A class of a torus is a power of that of an injective curve. -/
theorem exists_primitive_curve {Y : Type} [TopologicalSpace Y] (e : Y ≃ₜ Circle × Circle) (y : Y)
    {a : FundamentalGroup Y y} (ha : a ≠ 1) :
    ∃ (c : C(Circle, Y)) (hc : c 1 = y) (d : ℤ), Injective c ∧ d ≠ 0 ∧
      mapOfEq c hc (Circle.positiveGenerator 1) ^ d = a := by
  let φ : Y ≃ₜ Circle × Circle := e.trans (Homeomorph.mulRight (e y)⁻¹)
  have hφ : φ y = (1, 1) := mul_inv_cancel (e y)
  have hφ' : φ.symm (1, 1) = y := by rw [← hφ, φ.symm_apply_apply]
  set a' := mapOfEq (φ : C(Y, Circle × Circle)) hφ a with ha'
  have hback : mapOfEq (φ.symm : C(Circle × Circle, Y)) hφ' a' = a := by
    rw [ha', mapOfEq_mapOfEq _ _ hφ hφ']
    exact (mapOfEq_congr (ContinuousMap.ext φ.symm_apply_apply) _ (rfl : ContinuousMap.id Y y = y)
      a).trans ((mapOfEq_rfl _ a).trans (Canon.fundamentalGroup_map_id (X := Y) a))
  let E := (FundamentalGroup.prodMulEquiv (1 : Circle) (1 : Circle)).trans
    ((Circle.fundamentalGroupEquiv 1).prodCongr (Circle.fundamentalGroupEquiv 1))
  set i₀ := (E a').1.toAdd with hi₀
  set j₀ := (E a').2.toAdd with hj₀
  have hd : 0 < Int.gcd i₀ j₀ := Int.gcd_pos_iff.2 (by
    by_contra! h
    refine ha ?_
    rw [← hback, show a' = 1 from E.injective ?_, map_one]
    rw [map_one]
    exact Prod.ext (Multiplicative.toAdd.injective h.1) (Multiplicative.toAdd.injective h.2))
  obtain ⟨i, j, hg, hi, hj⟩ := Int.exists_gcd_one hd
  obtain ⟨u, v, huv⟩ := Int.isCoprime_iff_gcd_eq_one.2 hg
  let lin : C(Circle, Circle × Circle) :=
    (⟨fun z => z ^ i, continuous_zpow i⟩ : C(Circle, Circle)).prodMk
      ⟨fun z => z ^ j, continuous_zpow j⟩
  have hlin : lin 1 = (1, 1) := Prod.ext (one_zpow i) (one_zpow j)
  have hinj : Injective lin := fun z w h => by
    have h1 : z ^ i = w ^ i := congrArg Prod.fst h
    have h2 : z ^ j = w ^ j := congrArg Prod.snd h
    calc z = z ^ (u * i + v * j) := by rw [huv, zpow_one]
      _ = w ^ (u * i + v * j) := by
        rw [zpow_add, zpow_add, mul_comm u, mul_comm v, zpow_mul, zpow_mul, zpow_mul, zpow_mul,
          h1, h2]
      _ = w := by rw [huv, zpow_one]
  have hE : E (mapOfEq lin hlin (Circle.positiveGenerator 1)) = (.ofAdd i, .ofAdd j) := by
    let π₁ : C(Circle × Circle, Circle) := ⟨Prod.fst, continuous_fst⟩
    let π₂ : C(Circle × Circle, Circle) := ⟨Prod.snd, continuous_snd⟩
    refine Prod.ext ?_ ?_
    · show Circle.fundamentalGroupEquiv 1 (FundamentalGroup.map π₁ (1, 1) _) = _
      rw [← mapOfEq_rfl, mapOfEq_mapOfEq π₁ lin hlin rfl, fundamentalGroupEquiv_mapOfEq,
        show π₁.comp lin = ⟨fun z => z ^ i, continuous_zpow i⟩ from rfl, Circle.degree_zpow]
    · show Circle.fundamentalGroupEquiv 1 (FundamentalGroup.map π₂ (1, 1) _) = _
      rw [← mapOfEq_rfl, mapOfEq_mapOfEq π₂ lin hlin rfl, fundamentalGroupEquiv_mapOfEq,
        show π₂.comp lin = ⟨fun z => z ^ j, continuous_zpow j⟩ from rfl, Circle.degree_zpow]
  have hpow : mapOfEq lin hlin (Circle.positiveGenerator 1) ^ (Int.gcd i₀ j₀ : ℤ) = a' :=
    E.injective (by
      rw [map_zpow, hE]
      refine Prod.ext (Multiplicative.toAdd.injective ?_) (Multiplicative.toAdd.injective ?_)
      · show (Int.gcd i₀ j₀ : ℤ) • i = i₀
        rw [smul_eq_mul, mul_comm]
        exact hi.symm
      · show (Int.gcd i₀ j₀ : ℤ) • j = j₀
        rw [smul_eq_mul, mul_comm]
        exact hj.symm)
  refine ⟨(φ.symm : C(Circle × Circle, Y)).comp lin, (congrArg φ.symm hlin).trans hφ',
    Int.gcd i₀ j₀, φ.symm.injective.comp hinj, by exact_mod_cast hd.ne', ?_⟩
  rw [← mapOfEq_mapOfEq (φ.symm : C(Circle × Circle, Y)) lin hlin hφ', ← map_zpow, hpow, hback]

variable {M : Type} [TopologicalSpace M]

/-- The collared set pushed to the height `s`. -/
def pushMap (C : TwoSidedCut M) (s : ℝ) : C(C.surface, M) :=
  C.collarMap.comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ s))

variable [T2Space M] [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [ConnectedSpace M]
  (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : Manifold3.IsIrreducible M)
  (hbdM : (𝓡∂ 3).boundary M = ∅) {𝒯 : Set (Set M)}
  (h : Manifold3.IsTorusDecomposition (𝓡∂ 3) 𝒯) (hne : 𝒯.Nonempty)
  {C : TwoSidedCut M} (hC : C.surface = ⋃₀ 𝒯)
include hM hirr hbdM h hne hC

/-- The pieces off the band of a decomposition of a closed manifold. -/
theorem piece_facts {x : M} (hx : x ∈ cutSet C.collar) :
    IsToralPiece ↥(piece C x) ∧ Manifold3.IsOrientableManifold ↥(piece C x) ∧
      (Nonempty (Manifold3.SeifertFibration ↥(piece C x)) ∨ IsGeomAtoroidal ↥(piece C x)) ∧
      Canon.manifoldBoundary 3 ↥(piece C x) =
        Subtype.val ⁻¹' (C.collar '' {p | p.2 = 1 ∨ p.2 = -1}) ∧
      Canon.IsPi1Injective (piece C x) := by
  obtain ⟨S, c, hcpt, hc, h0⟩ := C
  subst hC
  have hint : range c ⊆ (𝓡∂ 3).interior M := by
    rw [← ModelWithCorners.compl_boundary, hbdM, compl_empty]
    exact subset_univ _
  have hfin := NormalSurfaces.TorusFamily.finite h
  have hd := NormalSurfaces.TorusFamily.pairwiseDisjoint h
  have hinc := fun T (hT : T ∈ 𝒯) => NormalSurfaces.TorusFamily.isIncompressibleTorus_of_mem h hT
  obtain ⟨hX, hor⟩ := piece_of_collar hM hirr (fun z hz => absurd (hbdM ▸ hz) (notMem_empty z))
    h hne hc h0 hint hx
  refine ⟨hX, manifold3IsOrientable_piece_tori hM hfin hd (fun R => hinc R) hc hx,
    hor.imp_right fun hA => hX.isBorderedPiece.isGeomAtoroidal hA, ?_,
    isPi1Injective_piece hfin hd hinc hc h0 x⟩
  exact (manifoldBoundary_piece hcpt hc hx).trans (by rw [hbdM, union_empty])

/-- **No class of a torus of a minimal decomposition is a fibre on both sides**, up to
powers. -/
theorem false_of_common_fibre (hleast : ∀ 𝒮 ⊂ 𝒯, ¬ Manifold3.IsTorusDecomposition (𝓡∂ 3) 𝒮)
    {y : C.surface} {a : FundamentalGroup C.surface y} (ha : a ≠ 1)
    (hside : ∀ s : ℝ, (s = 1 ∨ s = -1) →
      ∃ S : Manifold3.SeifertFibration ↥(piece C (C.collar (y, s))),
        ∀ s' : ℝ, (s' = 1 ∨ s' = -1) →
          ∀ hm : C.collar (y, s') ∈ piece C (C.collar (y, s)),
            ∃ (u : FundamentalGroup ↥(piece C (C.collar (y, s))) ⟨C.collar (y, s'), hm⟩)
              (k j : ℤ), NormalSurfaces.TorusFamily.IsOrbitClass S u ∧ k ≠ 0 ∧ j ≠ 0 ∧
                FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ :
                    C(↥(piece C (C.collar (y, s))), M)) ⟨C.collar (y, s'), hm⟩ u ^ k =
                  FundamentalGroup.map (pushMap C s') y a ^ j) : False := by
  have hfacts := fun {z : M} (hz : z ∈ cutSet C.collar) => piece_facts hM hirr hbdM h hne hC hz
  obtain ⟨S, c, hcpt, hc, h0⟩ := C
  subst hC
  obtain ⟨y, T, hT, hyT⟩ := y
  have hfin := NormalSurfaces.TorusFamily.finite h
  have hd := NormalSurfaces.TorusFamily.pairwiseDisjoint h
  have hinc := fun T (hT : T ∈ 𝒯) => NormalSurfaces.TorusFamily.isIncompressibleTorus_of_mem h hT
  obtain ⟨e⟩ := NormalSurfaces.TorusFamily.nonempty_homeomorph (hinc T hT)
  let i : C(T, ↥(⋃₀ 𝒯)) :=
    ⟨inclusion (subset_sUnion_of_mem hT), continuous_inclusion _⟩
  obtain ⟨a', rfl⟩ := (Canon.bijective_map_inclusion_of_connectedComponentIn_subset
    (subset_sUnion_of_mem hT) hyT
    (NormalSurfaces.TorusFamily.connectedComponentIn_sUnion_tori h hT hyT).subset).2 a
  obtain ⟨c₀, hc₀, d, hinj, hd0, hcd⟩ := exists_primitive_curve e.symm ⟨y, hyT⟩
    (a := a') fun h1 => ha (by rw [h1, map_one])
  let γ : C(Circle, ↥(⋃₀ 𝒯)) := i.comp c₀
  have hγ : γ 1 = ⟨y, T, hT, hyT⟩ := by rw [ContinuousMap.comp_apply, hc₀]; rfl
  have hγinj : Injective γ := (inclusion_injective (subset_sUnion_of_mem hT)).comp hinj
  refine hleast _ (sdiff_singleton_ssubset.2 hT) (isTorusDecomposition_sdiff_of_hasSlope hM h hT
    hc h0 γ (fun z => (c₀ z).2) fun s hs => ?_)
  rw [hγ]
  obtain ⟨SF, hSF⟩ := hside s hs
  refine ⟨SF, fun s' hs' hm f hf => ?_⟩
  obtain ⟨u, k, j, hu, hk, hj, hrel⟩ := hSF s' hs' hm
  obtain ⟨hX, -, -, hbd, hPinj⟩ := hfacts (mem_cutSet_end hc ⟨y, T, hT, hyT⟩ hs)
  have : T2Space ↥(connectedComponentIn (cutSet c) (c (⟨y, T, hT, hyT⟩, s))) :=
    SF.isOrientableManifold.t2Space
  let f' : C(Circle, ↥(connectedComponentIn (cutSet c) (c (⟨y, T, hT, hyT⟩, s)))) :=
    ⟨f, IsEmbedding.subtypeVal.continuous_iff.2 (by
      rw [show Subtype.val ∘ f = fun z => c (γ z, s') from funext hf]
      exact hc.continuous.comp (γ.continuous.prodMk continuous_const))⟩
  have hfinj : Injective f' := fun z w hzw =>
    hγinj (congrArg Prod.fst (hc.injective ((hf z).symm.trans
      ((congrArg Subtype.val hzw).trans (hf w)))))
  refine hasSlope_of_isFibreLike hX SF f' hfinj (fun z => ?_) ?_
  · rw [hbd]
    exact ⟨(γ z, s'), hs', (hf z).symm⟩
  have hf1 : f' 1 = ⟨c (⟨y, T, hT, hyT⟩, s'), hm⟩ := Subtype.ext ((hf 1).trans (by rw [hγ]))
  refine isFibreLike_of_zpow_eq_orbitClass hX hu ((Path.refl _).cast hf1 rfl)
    (m := d * j) (k := k) (mul_ne_zero hd0 hj) hk ?_
  rw [map_zpow]
  let val : C(↥(connectedComponentIn (cutSet c) (c (⟨y, T, hT, hyT⟩, s))), M) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  refine (congrArg (fun g => g ^ (d * j)) (mulEquivOfPath_refl_cast_curveClass f' hf1)).trans
    (hPinj _ ?_)
  rw [map_zpow, map_zpow, zpow_mul, hrel, ← mapOfEq_rfl val, mapOfEq_mapOfEq val f' hf1 rfl]
  refine congrArg (fun g => g ^ j) ?_
  have hg : mapOfEq (val.comp f') ((congrArg val hf1).trans rfl) (Circle.positiveGenerator 1) =
      mapOfEq (pushMap ⟨_, c, hcpt, hc, h0⟩ s') rfl
        (mapOfEq i rfl (mapOfEq c₀ hc₀ (Circle.positiveGenerator 1))) := by
    rw [mapOfEq_mapOfEq i c₀ hc₀ rfl, mapOfEq_mapOfEq _ _ _ rfl]
    exact mapOfEq_congr (ContinuousMap.ext hf) _ _ _
  rw [hg, mapOfEq_rfl, mapOfEq_rfl]
  exact (map_zpow _ _ _).symm.trans (congrArg _ ((map_zpow _ _ _).symm.trans (congrArg _ hcd)))

end LowDimensionalTopology.Chambers

end
