/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Duality.CupPairingInvariance
import Canon.Lemmas.Duality.Oriented.MiddlePairing
import Canon.Lemmas.TopologicalTheories.Rho.ComplexCochain
import Canon.Lemmas.TopologicalTheories.Rho.Solution.FundamentalValue
import Canon.Lemmas.TopologicalTheories.Rho.Solution.Interior
import Canon.TopManifold.RhoInvariant

/-!
# Dual cocycles

Rational cocycles supported in the interior of an `H₁`-bordism which are detected by cycles of the
interior have duals for the cup product on a relative fundamental cycle, supported in the interior,
by Poincaré duality on the interior.

## Main results

* `FarTopology.Rho.exists_dual_family`: duals of an independent family under a nondegenerate form.
* `FarTopology.Rho.exists_dualCocycles`: the dual cocycles.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology Set Topology
open TopManifold TopManifold.IsRhoInvariant
open Finsupp (linearCombination)

noncomputable section

namespace FarTopology.Rho

/-- An independent finite family has duals under a form with trivial left kernel. -/
theorem exists_dual_family {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) (hB : B.SeparatingLeft) {k : ℕ} {v : Fin k → V}
    (hv : LinearIndependent K v) :
    ∃ w : Fin k → V, ∀ j l, B (v j) (w l) = if j = l then 1 else 0 := by
  classical
  have hsurj : Function.Surjective (LinearMap.pi fun j => B (v j)) := by
    rw [← LinearMap.range_eq_top]
    by_contra h
    obtain ⟨f, hf, hfT⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 h)
      inferInstance
    refine hf (LinearMap.pi_ext' fun j => LinearMap.ext_ring ?_)
    refine Fintype.linearIndependent_iff.1 hv (fun j => f (Pi.single j 1)) (hB _ fun x => ?_) j
    have h0 : f (fun j => B (v j) x) = 0 := by
      have := Submodule.mem_map_of_mem (f := f)
        (LinearMap.mem_range_self (LinearMap.pi fun j => B (v j)) x)
      rwa [hfT, Submodule.mem_bot] at this
    rw [map_sum, LinearMap.sum_apply]
    refine Eq.trans ?_ h0
    conv_rhs => rw [pi_eq_sum_univ' (fun j => B (v j) x), map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
  choose w hw using fun l => hsurj (Pi.single l 1)
  exact ⟨w, fun j l => (congrFun (hw l) j).trans (Pi.single_apply l (1 : K) j)⟩

/-- The value on a chain of a finite sum of cochains. -/
theorem linearCombination_sum {X : Type} [TopologicalSpace X] {A : Type} [AddCommGroup A] {q : ℕ}
    {κ : Type} (s : Finset κ) (f : κ → singularCochain X A q) (c : singularChain X q) :
    linearCombination ℤ (∑ l ∈ s, f l) c = ∑ l ∈ s, linearCombination ℤ (f l) c := by
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Finset.smul_sum]
  exact Finset.sum_comm

variable {M W : Type} [TopologicalSpace M] [TopologicalSpace W]

/-- **The dual cocycles.** -/
theorem exists_dualCocycles [ConnectedSpace M] [CompactSpace M] {i : C(M, W)}
    (hi : IsH1Bordism i) {z : singularChain W 4} (hz : IsRelativeFundamentalCycle z) {k : ℕ}
    {τ : Fin k → singularCochain W ℚ 2}
    (hτ : ∀ j, singularCoboundary ℚ W ℚ 2 (τ j) = 0 ∧
      ∃ K, IsCompact K ∧ K ⊆ manifoldInterior 4 W ∧ IsVanishingOn (τ j) Kᶜ)
    {d : Fin k → singularChain W 2}
    (hd : ∀ j, singularChainBoundary W 2 (d j) = 0 ∧
      d j ∈ singularChainsIn W (manifoldInterior 4 W) 2)
    (hoff : ∀ j l, j ≠ l → linearCombination ℤ (τ j) (d l) = 0)
    (hdiag : ∀ j, linearCombination ℤ (τ j) (d j) ≠ 0) :
    ∃ ψ : Fin k → singularCochain W ℂ 2,
      (∀ l, singularCoboundary ℂ W ℂ 2 (ψ l) = 0 ∧ IsVanishingOn (ψ l) (boundary 4 W)) ∧
      ∀ j l, linearCombination ℤ
        (cochainCupAux (LinearMap.mul ℂ ℂ) 2 2 4 (complexCochain (τ j)) (ψ l)) z =
          if j = l then 1 else 0 := by
  classical
  have hW := hi.1.1
  have := hW.t2Space
  have := pathConnectedSpace_manifoldInterior hi
  obtain ⟨O, hO⟩ := hi.1.exists_isOrientation
  set ι := interiorInclusion W
  have hι : IsOpenEmbedding ι := isOpenEmbedding_interiorInclusion hW
  have hrange : range ι = manifoldInterior 4 W := Subtype.range_coe
  have hbd : Disjoint (boundary 4 W) (range ι) := disjoint_left.2 fun y hy hyr =>
    notMem_manifoldInterior hy (by rwa [← hrange])
  obtain ⟨x⟩ := (inferInstance : Nonempty ↥(manifoldInterior 4 W))
  obtain ⟨r, hr, hval⟩ := exists_value_eq_mul hO hι hz.1 hbd x fun c hc =>
    hz.2 x.1 (fun h => notMem_manifoldInterior h x.2) c hc
  -- the classes on the interior
  choose hτc K hK hKint hτK using hτ
  let φ : Fin k → compactSupportCocycles (univ : Set ↥(manifoldInterior 4 W)) 2 := fun j =>
    ⟨singularCochainMap ℚ ℚ 2 ι (τ j),
      ⟨ι ⁻¹' K j, hι.isEmbedding.isInducing.isCompact_preimage' (hK j) (hrange.symm ▸ hKint j),
        subset_univ _, by
          have h := IsVanishingOn.singularCochainMap ℚ ι (hτK j)
          rwa [preimage_compl] at h⟩, by
      rw [SetLike.mem_coe, LinearMap.mem_ker, ← singularCochainMap_singularCoboundary, hτc,
        map_zero]⟩
  have hind : LinearIndependent ℚ fun j => supportedClass 2 (φ j) := by
    refine Fintype.linearIndependent_iff.2 fun c hc j => ?_
    simp only [← map_smul, ← map_sum] at hc
    obtain ⟨η, hη⟩ := mem_singularCoboundaries_succ_iff.1 ((supportedClass_eq_zero_iff _).1 hc)
    obtain ⟨d', hd'⟩ := exists_singularChainPush_eq_of_isEmbedding hι.isEmbedding
      (hrange.symm ▸ (hd j).2)
    have hd'0 : singularChainBoundary ↥(manifoldInterior 4 W) 2 d' = 0 := by
      refine singularChainPush_injective 1 hι.injective ?_
      refine (singularChainBoundary_singularChainPush 2 ι d').symm.trans ?_
      rw [hd', (hd j).1, map_zero]
    have h := linearCombination_coboundary_eq_zero (R := ℚ) η hd'0
    rw [hη, AddSubmonoidClass.coe_finsetSum, linearCombination_sum,
      Finset.sum_eq_single j (fun l _ hlj => ?_) (fun h => absurd (Finset.mem_univ j) h),
      SetLike.val_smul, linearCombination_smul_cochain,
      linearCombination_singularCochainMap_eq, hd', smul_eq_mul] at h
    · exact (mul_eq_zero.1 h).resolve_right (hdiag j)
    · rw [SetLike.val_smul, linearCombination_smul_cochain,
        linearCombination_singularCochainMap_eq, hd', hoff l j hlj, smul_zero]
  obtain ⟨w, hw⟩ := exists_dual_family _
    (Oriented.middlePairing_nondegenerate hO (by norm_num) (show 2 + 2 = 4 from rfl) even_two).1
    hind
  choose ψY hψY using fun l => supportedClass_surjective 2 (w l)
  have hext : ∀ l, ∃ ψ : singularCochain W ℚ 2, singularCoboundary ℚ W ℚ 2 ψ = 0 ∧
      IsVanishingOn ψ (boundary 4 W) ∧ ∀ j, linearCombination ℤ
        (cochainCupAux (LinearMap.mul ℚ ℚ) 2 2 4 (τ j) ψ) z = r * if j = l then 1 else 0 := by
    intro l
    obtain ⟨⟨L, hL, -, hψL⟩, hψ0⟩ := (ψY l).2
    obtain ⟨ψ, hψvan, hψ, η, hηL, hpull⟩ :=
      exists_isVanishingOn_compl_image_extension hι hL hψL hψ0
    have hψY' : singularCochainMap ℚ ℚ 2 ι ψ ∈
        compactSupportCocycles (univ : Set ↥(manifoldInterior 4 W)) 2 := by
      refine ⟨⟨L, hL, subset_univ _, ?_⟩, ?_⟩
      · have h := IsVanishingOn.singularCochainMap ℚ ι hψvan
        rwa [preimage_compl, preimage_image_eq _ hι.injective] at h
      · rw [SetLike.mem_coe, LinearMap.mem_ker, ← singularCochainMap_singularCoboundary, hψ,
          map_zero]
    have hclass : supportedClass 2 ⟨_, hψY'⟩ = w l := by
      rw [← hψY l, ← sub_eq_zero, ← map_sub]
      exact (supportedClass_eq_zero_iff _).2 ⟨η, (eq_sub_of_add_eq' hpull.symm)⟩
    refine ⟨ψ, hψ, hψvan.mono fun y hy hyL =>
      disjoint_left.1 hbd hy (image_subset_range _ _ hyL), fun j => ?_⟩
    obtain ⟨zL, hzL⟩ := exists_isOrientedFundamentalChain hO hL
    have hωδ : singularCoboundary ℚ W ℚ 4
        (cochainCupAux (LinearMap.mul ℚ ℚ) 2 2 4 (τ j) ψ) = 0 := by
      refine (singularCoboundary_cochainCupAux (LinearMap.mul ℚ ℚ) 2 2 (τ j) ψ).trans ?_
      rw [hτc, hψ]
      funext σ
      simp
    rw [hval L hL _ hωδ
      (hψvan.cochainCupAux_right (LinearMap.mul ℚ ℚ) 2 4 (τ j)) zL hzL,
      singularCochainMap_cochainCupAux,
      ← Oriented.cupPairing_eq hO isOpen_univ (show 2 + 2 = 4 from rfl)
        (by rw [cocyclesOn_univ]; exact (φ j).2.2) hψY'.2 hL (subset_univ _)
        (IsVanishingOn.mono (by
          have h := IsVanishingOn.singularCochainMap ℚ ι hψvan
          rwa [preimage_compl, preimage_image_eq _ hι.injective] at h) Subset.rfl)
        ((mem_singularChainsIn_iff zL).2 fun _ _ _ => mem_univ _) hzL,
      ← Oriented.middlePairing_apply hO (show 2 + 2 = 4 from rfl) even_two (φ j) ⟨_, hψY'⟩,
      hclass, hw]
  choose ψ hψ hψb hψv using hext
  refine ⟨fun l => (r⁻¹ : ℚ) • complexCochain (ψ l), fun l => ⟨?_, ?_⟩, fun j l => ?_⟩
  · rw [LinearMap.map_smul_of_tower, singularCoboundary_complexCochain, hψ]
    funext σ
    simp
  · exact (isVanishingOn_complexCochain (hψb l)).smul _
  · have hc : cochainCupAux (LinearMap.mul ℂ ℂ) 2 2 4 (complexCochain (τ j))
        ((r⁻¹ : ℚ) • complexCochain (ψ l)) =
        complexCochain (r⁻¹ • cochainCupAux (LinearMap.mul ℚ ℚ) 2 2 4 (τ j) (ψ l)) := by
      funext σ
      simp [cochainCupAux_apply, Rat.smul_def]
      ring
    rw [hc, linearCombination_comp_addMonoidHom, linearCombination_smul_cochain, hψv,
      smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hr, one_mul]
    split_ifs <;> simp

end FarTopology.Rho

end
