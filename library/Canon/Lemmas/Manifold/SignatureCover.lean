/-
The signature of a four-manifold made of two parts of spaces without second cohomology.
-/
import Canon.Lemmas.BordismPresentation.Signature.Wall.Additive
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.PinchCycle
import Canon.Lemmas.Manifold.InteriorPush
import Canon.Lemmas.Manifold.SignatureDeform
import Canon.Lemmas.NegativeDefiniteFilling.Components.FundamentalCycle

/-!
# Signature zero from two parts without second cohomology

Let a compact oriented four-manifold with boundary be the union of two parts, each of which lies in
a space without second rational cohomology.  Then the intersection form vanishes on the classes
supported in either part.  A class orthogonal to those supported in the first part is zero there.
If it can therefore be supported in the second part, the first classes are isotropic with an
isotropic orthogonal, and the signature is zero.

## Main results

* `BordismPresentation.SignatureLayer.cupForm_self_eq_zero_of_isOpenEmbedding`: the form vanishes
  on the classes supported in an open subset of a space without second cohomology.
* `Manifold.isSignature_zero_of_supported`: the signature is zero.
-/

open scoped Manifold ContDiff
open Set Function Module AlgebraicTopology TopologicalSpace Topology

noncomputable section

namespace BordismPresentation.SignatureLayer

/-- **Real cocycles and rational cohomology.**  If the rational cocycles on `D` which are
coboundaries on `A` are coboundaries on `B`, a real cocycle on `D` with value zero on the cycles of
`A` has value zero on those of `B`. -/
theorem linearCombination_eq_zero_of_rational {X : Type} [TopologicalSpace X] {A B D : Set X}
    {j : ℕ} (h : ∀ ψ ∈ cocyclesOn D j, ψ ∈ coboundariesOn A j → ψ ∈ coboundariesOn B j)
    {φ : singularCochain X ℝ j} (hφ : IsVanishingOn (singularCoboundary ℝ X ℝ j φ) D)
    (hA : ∀ c ∈ singularChainsIn X A j, singularChainBoundary X j c = 0 →
      Finsupp.linearCombination ℤ φ c = 0) {c : singularChain X j}
    (hc : c ∈ singularChainsIn X B j) (hdc : singularChainBoundary X j c = 0) :
    Finsupp.linearCombination ℤ φ c = 0 := by
  refine (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun f => ?_
  rw [← LinearMap.toAddMonoidHom_coe, ← linearCombination_comp_addMonoidHom]
  refine linearCombination_eq_zero_of_mem_coboundariesOn (h _ ?_ ?_) hc hdc
  · refine mem_cocyclesOn.2 ?_
    rw [singularCoboundary_comp_addMonoidHom_ringChange ℝ ℚ]
    exact fun σ hσ => (congrArg f (hφ σ hσ)).trans (map_zero f)
  · refine mem_coboundariesOn_of_forall_linearCombination_eq_zero fun c hc hdc => ?_
    rw [linearCombination_comp_addMonoidHom, hA c hc hdc, map_zero]

variable {X : Type} [TopologicalSpace X] [T2Space X] {S : Set X}

/-- **A class supported in an open subset of a space without second rational cohomology has square
zero.** -/
theorem cupForm_self_eq_zero_of_isOpenEmbedding {z : singularChain X (1 + 1 + (1 + 1))}
    (hz : singularChainBoundary X (1 + 1 + (1 + 1)) z ∈
      singularChainsIn X S (1 + 1 + (1 + 1) - 1)) {U : Set X} (hU : IsOpen U)
    (hUS : Disjoint U S) {N : Type} [TopologicalSpace N] [T2Space N] {f : U → N}
    (hf : IsOpenEmbedding f)
    (hN : cocyclesOn (univ : Set N) 2 ≤ coboundariesOn (univ : Set N) 2)
    {x : relativeCohomology ℝ X ℝ S (1 + 1)} (hx : x ∈ supportedClasses S U (1 + 1)) :
    cupForm hz x x = 0 := by
  obtain ⟨φ, rfl, K, hK, hKU, hφK⟩ := exists_of_mem_supportedClasses hx
  have hSK : S ⊆ Kᶜ := fun y hy hyK => disjoint_left.1 hUS (hKU hyK) hy
  -- small simplices
  have hcov : ⋃ T ∈ ({U, Kᶜ} : Set (Set X)), interior T = univ := by
    rw [biUnion_pair, hU.interior_eq, hK.isClosed.isOpen_compl.interior_eq, eq_univ_iff_forall]
    exact fun y => (em (y ∈ K)).imp (fun hy => hKU hy) id
  obtain ⟨z', hz', hsmall, v, hv, w, hw⟩ := exists_small_boundary_eq_sub_sub hcov hz
  obtain ⟨a, ha, b, hb, rfl⟩ := exists_eq_add_of_forall_mem_pair hsmall
  -- the part in `U`, as a chain of `U`
  let ι : C(U, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hι : IsEmbedding ι := IsEmbedding.subtypeVal
  have hιU : range ι = U := Subtype.range_val
  obtain ⟨a, rfl⟩ := exists_singularChainPush_eq_of_isEmbedding hι (c := a) (by rwa [hιU])
  let g : C(U, N) := ⟨f, hf.continuous⟩
  have hL : IsCompact (ι ⁻¹' K) := hι.isInducing.isCompact_preimage' hK (hKU.trans hιU.ge)
  set T : Set N := (f '' (ι ⁻¹' K))ᶜ
  have hpre : g ⁻¹' T = ι ⁻¹' Kᶜ := by
    show (f ⁻¹' (f '' (ι ⁻¹' K)))ᶜ = _
    rw [preimage_image_eq _ hf.injective, preimage_compl]
  have hda : singularChainBoundary U (1 + 1 + (1 + 1)) a ∈
      singularChainsIn U (g ⁻¹' T) (1 + 1 + (1 + 1) - 1) := by
    rw [hpre]
    refine Manifold.mem_singularChainsIn_preimage_of_push Subtype.val_injective ?_
    have h := Submodule.sub_mem _ (singularChainsIn_mono hSK _ hz')
      (singularChainBoundary_mem_singularChainsIn hb)
    rwa [map_add, add_sub_cancel_right, singularChainBoundary_singularChainPush] at h
  -- the class extended by zero
  have hcovN : interior (range g) ∪ interior T = univ := by
    rw [show interior (range g) = range g from hf.isOpen_range.interior_eq,
      (hL.image hf.continuous).isClosed.isOpen_compl.interior_eq, eq_univ_iff_forall]
    exact fun y => (em (y ∈ f '' (ι ⁻¹' K))).imp (fun hy => image_subset_range _ _ hy) id
  have hφ' : singularCochainMap ℝ ℝ (1 + 1) ι φ.1 ∈
      relativeCocycles ℝ U ℝ (g ⁻¹' T) (1 + 1) := by
    rw [hpre]
    exact (relativeCocycleMap ℝ ℝ (1 + 1) ι (mapsTo_preimage ι Kᶜ)
      ⟨φ.1, mem_relativeCochains_iff_forall.2 hφK, φ.2.2⟩).2
  obtain ⟨y, hy⟩ := (relativeCohomology.bijective_map_excision ℝ ℝ g hf.isEmbedding T hcovN
    (1 + 1) (mapsTo_preimage g T)).2 (Submodule.Quotient.mk ⟨_, hφ'⟩)
  obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  have e1 : cupForm hz (Submodule.Quotient.mk φ) (Submodule.Quotient.mk φ) =
      cupForm hda (Submodule.Quotient.mk ⟨_, hφ'⟩) (Submodule.Quotient.mk ⟨_, hφ'⟩) := by
    have h0 : singularCoboundary ℝ X ℝ (1 + 1 + (1 + 1)) (cochainCupAux (LinearMap.mul ℝ ℝ)
        (1 + 1) (1 + 1) (1 + 1 + (1 + 1)) φ.1 φ.1) = 0 :=
      mem_singularCocycles_iff.1
        (cochainCup_mem_singularCocycles (LinearMap.mul ℝ ℝ) φ.2.2 φ.2.2)
    have h1 := congrArg (Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℝ ℝ)
      (1 + 1) (1 + 1) (1 + 1 + (1 + 1)) φ.1 φ.1)) hw
    rw [Manifold.IntersectionForm.linearCombination_singularChainBoundary_real, h0,
      linearCombination_zero_cochain, map_sub, map_sub, map_add,
      (hφK.cochainCupAux_left (LinearMap.mul ℝ ℝ) (1 + 1) _ φ.1).linearCombination_eq_zero hb,
      ((hφK.mono hSK).cochainCupAux_left (LinearMap.mul ℝ ℝ) (1 + 1) _
        φ.1).linearCombination_eq_zero hv, add_zero, sub_zero, eq_comm, sub_eq_zero] at h1
    rw [cupForm_mk, cupForm_mk, h1, ← singularCochainMap_cochainCupAux,
      linearCombination_singularCochainMap_eq (R := ℝ)]
  rw [e1, ← hy]
  have hψ : ψ.1 ∈ singularCoboundariesB ℝ N ℝ (1 + 1) := by
    obtain ⟨β, hβ⟩ := exists_isVanishingOn_sub_coboundary (A := univ) (φ := ψ.1) fun c hc hdc =>
      linearCombination_eq_zero_of_rational (A := ∅) (fun ψ hψ _ => hN hψ)
        (by rw [show singularCoboundary ℝ N ℝ 2 ψ.1 = 0 from ψ.2.2]; exact isVanishingOn_zero _ _)
        (fun c hc _ => by
          rw [eq_zero_of_mem_singularChainsIn_of_disjoint disjoint_bot_left hc hc, map_zero])
        hc hdc
    exact mem_singularCoboundaries_succ.2 ⟨β, (sub_eq_zero.1 (isVanishingOn_univ_iff.1 hβ)).symm⟩
  have h := Manifold.linearCombination_cochainCup_self_eq_zero_of_coboundary (m := 1 + 1)
    (z := singularChainPush (1 + 1 + (1 + 1)) g a) (S := T) (by
      rw [singularChainBoundary_singularChainPush]
      exact singularChainPush_mem_singularChainsIn _ g (mapsTo_preimage g T) hda) ψ hψ
  rw [← linearCombination_singularCochainMap_eq (R := ℝ), singularCochainMap_cochainCup] at h
  exact h

omit [T2Space X] in
/-- In a compact space, a class of degree two relative to a subspace without first rational
cohomology that has value zero on the cycles of an open neighbourhood of the subspace is supported
in the complement of this neighbourhood. -/
theorem mem_supportedClasses_of_forall_linearCombination_eq_zero [CompactSpace X]
    (hS : cocyclesOn S 1 ≤ coboundariesOn S 1) {O A : Set X} (hO : IsOpen O) (hSO : S ⊆ O)
    (hA : Oᶜ ⊆ A) {φ : relativeCocycles ℝ X ℝ S (1 + 1)}
    (h : ∀ c ∈ singularChainsIn X O (1 + 1), singularChainBoundary X (1 + 1) c = 0 →
      Finsupp.linearCombination ℤ φ.1 c = 0) :
    Submodule.Quotient.mk φ ∈ supportedClasses S A (1 + 1) := by
  obtain ⟨α, hα⟩ := exists_isVanishingOn_sub_coboundary h
  have hαS : IsVanishingOn (singularCoboundary ℝ X ℝ 1 α) S := by
    have h1 := IsVanishingOn.sub (mem_relativeCochains_iff_forall.1 φ.2.1) (hα.mono hSO)
    rwa [sub_sub_cancel] at h1
  obtain ⟨β, hβ⟩ := exists_isVanishingOn_sub_coboundary (A := S) (φ := α) fun c hc hdc =>
    linearCombination_eq_zero_of_rational (A := ∅) (fun ψ hψ _ => hS hψ) hαS
      (fun c hc _ => by
        rw [eq_zero_of_mem_singularChainsIn_of_disjoint disjoint_bot_left hc hc, map_zero])
      hc hdc
  have hd : singularCoboundary ℝ X ℝ 1 (α - singularCoboundary ℝ X ℝ 0 β) =
      singularCoboundary ℝ X ℝ 1 α := by
    rw [map_sub, singularCoboundary_sq_apply, sub_zero]
  have hb : singularCoboundary ℝ X ℝ 1 α ∈ relativeCoboundaries ℝ X ℝ S (1 + 1) :=
    ⟨_, mem_relativeCochains_iff_forall.2 hβ, hd⟩
  have hc : φ.1 - singularCoboundary ℝ X ℝ 1 α ∈ relativeCocycles ℝ X ℝ S (1 + 1) :=
    Submodule.sub_mem _ φ.2 (relativeCoboundaries_le_relativeCocycles_of _ _ hb)
  rw [show (Submodule.Quotient.mk φ : relativeCohomology ℝ X ℝ S (1 + 1)) =
    Submodule.Quotient.mk ⟨_, hc⟩ from (Submodule.Quotient.eq _).2 (by
      show φ.1 - (φ.1 - singularCoboundary ℝ X ℝ 1 α) ∈ relativeCoboundaries ℝ X ℝ S (1 + 1)
      rwa [sub_sub_cancel])]
  exact mk_mem_supportedClasses ⟨Oᶜ, hO.isClosed_compl.isCompact, hA, by rwa [compl_compl]⟩

end BordismPresentation.SignatureLayer

namespace Manifold

open BordismPresentation.SignatureLayer

variable {W : Type} [TopologicalSpace W] [T2Space W]
  [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]

/-- A real cocycle with value zero on the cycles of the interior points of an open set has value
zero on all cycles of the open set. -/
theorem linearCombination_eq_zero_of_diff_boundary {j : ℕ} {φ : singularCochain W ℝ j}
    (hφ : singularCoboundary ℝ W ℝ j φ = 0) {U : Set W} (hU : IsOpen U)
    (h : ∀ c ∈ singularChainsIn W (U \ (𝓡∂ 4).boundary W) j, singularChainBoundary W j c = 0 →
      Finsupp.linearCombination ℤ φ c = 0) {c : singularChain W j}
    (hc : c ∈ singularChainsIn W U j) (hdc : singularChainBoundary W j c = 0) :
    Finsupp.linearCombination ℤ φ c = 0 := by
  let O : Opens W := ⟨U, hU⟩
  let ι : C(O, W) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨c, rfl⟩ := exists_singularChainPush_eq_of_isEmbedding (f := ι) IsEmbedding.subtypeVal
    (c := c) (by rwa [show range ι = U from Subtype.range_val])
  have hdc' : singularChainBoundary O j c = 0 := by
    refine singularChainPush_injective _ (f := ι) Subtype.val_injective ?_
    rw [← singularChainBoundary_singularChainPush, hdc, map_zero]
  set K : Set O := ⋃ τ ∈ c.support, range (SingularSimplex.toMap τ)
  have hK : IsCompact K := c.support.isCompact_biUnion fun τ _ =>
    isCompact_range (SingularSimplex.toMap τ).continuous
  have hcK : c ∈ singularChainsIn O K j := (mem_singularChainsIn_iff c).2 fun τ hτ t =>
    mem_biUnion hτ (mem_range_self t)
  obtain ⟨g, hg, hg0, -, -, -, hg1⟩ := exists_interiorPush_fixing (I := 𝓡∂ 4) (S := O)
    isClosed_empty (empty_subset _) hK
  let F : C(unitInterval × O, W) := ι.comp ⟨g, hg⟩
  have h0 : homotopySlice F 0 = ι := ContinuousMap.ext fun x => congrArg Subtype.val (hg0 x)
  have h1 : ∀ x ∈ K, homotopySlice F 1 x ∈ U \ (𝓡∂ 4).boundary W := fun x hx =>
    ⟨(g (1, x)).2, (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
      (ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.1 (hg1 x hx))⟩
  rw [← h0, ← linearCombination_singularChainPush_eq_of_homotopy_real F (T := univ)
    (fun _ => mem_univ _) (by rw [hφ]; exact isVanishingOn_zero _ _) hdc']
  exact h _ (singularChainPush_mem_singularChainsIn j _ h1 hcK)
    (by rw [singularChainBoundary_singularChainPush, hdc', map_zero])

/-- A class orthogonal to those supported in the interior points of an open set has value zero on
the cycles of the open set. -/
theorem linearCombination_eq_zero_of_forall_cupForm_eq_zero
    {o : Manifold.Orientation (𝓡∂ 4) W} {z : singularChain W (1 + 1 + (1 + 1))}
    (hz : IsFundamentalCycle o z) {U : Set W} (hU : IsOpen U)
    {φ : relativeCocycles ℝ W ℝ ((𝓡∂ 4).boundary W) (1 + 1)}
    (h : ∀ y ∈ supportedClasses _ (U \ (𝓡∂ 4).boundary W) (1 + 1),
      cupForm hz.2.1 (Submodule.Quotient.mk φ) y = 0) {c : singularChain W (1 + 1)}
    (hc : c ∈ singularChainsIn W U (1 + 1)) (hdc : singularChainBoundary W (1 + 1) c = 0) :
    Finsupp.linearCombination ℤ φ.1 c = 0 := by
  have hφ : singularCoboundary ℝ W ℝ (1 + 1) φ.1 = 0 := mem_singularCocycles_iff.1 φ.2.2
  have hS : IsClosed ((𝓡∂ 4).boundary W) :=
    ModelWithCorners.isClosed_boundary (I := 𝓡∂ 4) (n := ∞) (by simp)
  refine linearCombination_eq_zero_of_diff_boundary hφ hU (fun c hc hdc => ?_) hc hdc
  refine linearCombination_eq_zero_of_forall_cup_eq_zero (q := 1) hz (by decide) rfl
    ⟨U \ (𝓡∂ 4).boundary W, hU.sdiff hS⟩
    (fun x hx => (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).2 hx.2) hφ
    (fun χ hχ => ?_) hc hdc
  obtain ⟨⟨K, hK, hKU, hχK⟩, hχd⟩ := hχ
  have hv : IsVanishingOn (realCochain χ) Kᶜ := fun σ hσ => by simp [realCochain, hχK σ hσ]
  have hχS : realCochain χ ∈ relativeCocycles ℝ W ℝ ((𝓡∂ 4).boundary W) (1 + 1) :=
    ⟨mem_relativeCochains_iff_forall.2 (hv.mono fun y hy hyK => (hKU hyK).2 hy),
      mem_singularCocycles_iff.2 (singularCoboundary_realCochain_eq_zero hχd)⟩
  exact h _ (mk_mem_supportedClasses (φ := ⟨_, hχS⟩) ⟨K, hK, hKU, hv⟩)

/-- **Signature zero from two parts without second cohomology.**  Let `W` be a compact oriented
four-manifold whose boundary has no first cohomology, `U` and `U'` open subsets whose interior
points embed openly in spaces without second cohomology, and `O` an open neighbourhood of the
boundary such that `U'` and `O` cover `W`.  If each class of `W` which is zero on `U` is zero on
`O`, the signature of `W` is zero. -/
theorem isSignature_zero_of_supported [CompactSpace W] (o : Manifold.Orientation (𝓡∂ 4) W)
    (hD : cocyclesOn ((𝓡∂ 4).boundary W) 1 ≤ coboundariesOn ((𝓡∂ 4).boundary W) 1)
    {U U' O : Set W} (hU : IsOpen U) (hU' : IsOpen U') (hO : IsOpen O)
    (hOU : Oᶜ ⊆ U') (hOD : (𝓡∂ 4).boundary W ⊆ O)
    (hext : ∀ φ ∈ cocyclesOn (univ : Set W) 2, φ ∈ coboundariesOn U 2 → φ ∈ coboundariesOn O 2)
    {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] [T2Space X] [T2Space X']
    {j : ↥(U \ (𝓡∂ 4).boundary W) → X} (hj : IsOpenEmbedding j)
    {j' : ↥(U' \ (𝓡∂ 4).boundary W) → X'} (hj' : IsOpenEmbedding j')
    (hX : cocyclesOn (univ : Set X) 2 ≤ coboundariesOn (univ : Set X) 2)
    (hX' : cocyclesOn (univ : Set X') 2 ≤ coboundariesOn (univ : Set X') 2) :
    Manifold.IsSignature 1 o 0 := by
  have hS : IsClosed ((𝓡∂ 4).boundary W) :=
    ModelWithCorners.isClosed_boundary (I := 𝓡∂ 4) (n := ∞) (by simp)
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) ((𝓡∂ 4).boundary W) :=
    BoundaryChart.boundaryChartedSpace 4 W
  have : CompactSpace ((𝓡∂ 4).boundary W) := isCompact_iff_compactSpace.1 hS.isCompact
  obtain ⟨N, hN⟩ := exists_isHomologyFinite_of_compactSpace (𝓡∂ 4) W
  obtain ⟨N', hN'⟩ := exists_isHomologyFinite_of_compactSpace (𝓡 3) ((𝓡∂ 4).boundary W)
  obtain ⟨G, hfg, hG, hgen⟩ := exists_fg_relativeCycles (m := 1) hN hN'
  have := finiteDimensional_relativeCohomology_real hfg hG hgen
  obtain ⟨z, hz⟩ : ∃ z : singularChain W (1 + 1 + (1 + 1)), IsFundamentalCycle o z :=
    exists_isFundamentalCycle_halfSpace (m := 3) o
  have hsymm := cupForm_isSymm hz.2.1 (m := 1 + 1) (by decide)
  refine isSignature_of_cupForm (m := 1 + 1) rfl (z := z) hz ?_
  let I := supportedClasses ((𝓡∂ 4).boundary W) (U \ (𝓡∂ 4).boundary W) (1 + 1)
  have h1 : (cupForm hz.2.1).toQuadraticMap.restrict I = 0 := QuadraticMap.ext fun x =>
    cupForm_self_eq_zero_of_isOpenEmbedding hz.2.1 (hU.sdiff hS) disjoint_sdiff_left hj hX x.2
  have h2 : (cupForm hz.2.1).toQuadraticMap.restrict ((cupForm hz.2.1).orthogonal I) = 0 := by
    refine QuadraticMap.ext fun ⟨x, hx⟩ => ?_
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have hφ : singularCoboundary ℝ W ℝ 2 φ.1 = 0 := mem_singularCocycles_iff.1 φ.2.2
    refine cupForm_self_eq_zero_of_isOpenEmbedding hz.2.1 (hU'.sdiff hS) disjoint_sdiff_left hj' hX'
      (mem_supportedClasses_of_forall_linearCombination_eq_zero hD hO hOD ?_ fun c hc hdc => ?_)
    · exact fun y hy => ⟨hOU hy, fun h => hy (hOD h)⟩
    · exact linearCombination_eq_zero_of_rational hext (by rw [hφ]; exact isVanishingOn_zero _ _)
        (fun c hc hdc => linearCombination_eq_zero_of_forall_cupForm_eq_zero hz hU
          (fun y hy => (hsymm.eq y _).symm.trans (hx y hy)) hc hdc) hc hdc
  refine (sigPos_sub_sigNeg_add_orthogonal (cupForm hz.2.1) hsymm I).symm.trans ?_
  rw [h1, h2, QuadraticForm.sigPos_zero, QuadraticForm.sigNeg_zero, QuadraticForm.sigPos_zero,
    QuadraticForm.sigNeg_zero]
  rfl

end Manifold

end
