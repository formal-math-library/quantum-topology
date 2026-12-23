/-
Lefschetz duality relative to a part of the boundary, in degree one.
-/
import Canon.Lemmas.AlgebraicTopology.WeightChain
import Canon.Lemmas.BordismPresentation.Signature.Wall.Duality
import Canon.Lemmas.Manifold.FundamentalCycleCorners
import Canon.Lemmas.Manifold.InwardPush
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Lemmas.Manifold.RealFundamentalClass.Basic
import Canon.Lemmas.RelativeCohomology.ComplRestrict

/-!
# Duality relative to a part of the boundary, in degree one

Let `M` be a compact oriented manifold whose boundary is covered by two parts `R` and `V`.  The cap
product with the fundamental class sends `H¹(M, R; ℤ)` to `H_{n-1}(M, V; ℤ)`, and it is injective: a
class is determined by its values on the loops of `M` and on the paths between points of `R`, and
these are read off from its cap product.

## Main results

* `Manifold.eventually_homologousRel_zero`: a relative cycle is zero near the boundary points which
  its boundary misses.
* `Manifold.IsFundamentalCycle.exists_eq_coboundary`: the case in which `R` is empty.
* `Manifold.IsFundamentalCycle.homologousRel_weightChain_iff`: the values of a class whose cap
  product is a given combination of the components of `R`.
-/

open AlgebraicTopology Set Topology Module TopologicalSpace SingularSimplex
open CategoryTheory Simplicial
open scoped Manifold ContDiff
open BordismPresentation.SignatureLayer (exists_isVanishingOn_sub_of_forall_cup_eq_zero)

noncomputable section

namespace Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Orientation I M}

section Multiplicity

variable {n : ℕ} {w μ : singularChain M (n + 1)}

/-- **A relative cycle whose boundary misses a boundary point is zero near the point.** -/
theorem eventually_homologousRel_zero [CompactSpace M] {y : M} (hy : y ∈ I.boundary M)
    (hw : singularChainBoundary M (n + 1) w ∈ singularChainsIn M (I.boundary M \ {y}) n) :
    ∀ᶠ x in 𝓝 y, HomologousRel {x}ᶜ w 0 := by
  obtain ⟨φ, hφ, hφ0, -, hφi⟩ := exists_inward_push (I := I) (isCompact_univ (X := M))
  have hyi : ¬ I.IsInteriorPoint y := (I.isBoundaryPoint_iff_not_isInteriorPoint y).1 hy
  let G : C(unitInterval × M, M) := ⟨fun p => φ p.1 p.2, hφ.continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)⟩
  -- the simplices of the boundary form a compact set
  let K : Set M := ⋃ σ ∈ (singularChainBoundary M (n + 1) w).support,
    range (SingularSimplex.toMap σ)
  have hK : IsCompact K := Finset.isCompact_biUnion _ fun σ _ =>
    isCompact_range (SingularSimplex.toMap σ).continuous
  have hKb : K ⊆ I.boundary M \ {y} := iUnion₂_subset fun σ hσ => range_subset_iff.2
    ((mem_singularChainsIn_iff _).1 hw σ hσ)
  have hwK : singularChainBoundary M (n + 1) w ∈ singularChainsIn M K n :=
    (mem_singularChainsIn_iff _).2 fun σ hσ t => mem_biUnion hσ ⟨t, rfl⟩
  have h1 : IsClosed (G '' univ ×ˢ K) := ((isCompact_univ.prod hK).image G.continuous).isClosed
  have h2 : IsClosed (range (homotopySlice G 1)) :=
    (isCompact_range (homotopySlice G 1).continuous).isClosed
  have hy1 : y ∉ G '' univ ×ˢ K := by
    rintro ⟨⟨t, x⟩, ⟨-, hx⟩, rfl⟩
    rcases eq_or_lt_of_le t.2.1 with ht | ht
    · exact (hKb hx).2 (mem_singleton_iff.2 ((hφ0 x).symm.trans
        (congrArg (φ · x) ht)))
    · exact hyi (hφi t ht x (mem_univ x))
  have hy2 : y ∉ range (homotopySlice G 1) := by
    rintro ⟨x, rfl⟩
    exact hyi (hφi 1 zero_lt_one x (mem_univ x))
  filter_upwards [h1.isOpen_compl.mem_nhds hy1, h2.isOpen_compl.mem_nhds hy2] with x hx1 hx2
  refine (HomologousRel.push_homotopySlice G hφ0 (A := K) (B := {x}ᶜ)
    (fun k hk t h => hx1 ⟨(t, k), ⟨mem_univ _, hk⟩, h⟩) hwK).trans (HomologousRel.of_mem ?_)
  exact singularChainPush_mem_singularChainsIn_of_forall _ _ (T := {x}ᶜ)
    (fun z h => hx2 ⟨z, h⟩) w

/-- A relative cycle which is zero at an interior point is zero at the interior points that can be
reached inside the interior. -/
theorem IsFundamentalCycle.homologousRel_zero (hμ : IsFundamentalCycle o μ)
    (hw : singularChainBoundary M (n + 1) w ∈ singularChainsIn M (I.boundary M) n) {Ω : Set M}
    (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω) (hΩi : ∀ x ∈ Ω, I.IsInteriorPoint x) {x y : M}
    (hx : x ∈ Ω) (hy : y ∈ Ω) (h : HomologousRel {x}ᶜ w 0) : HomologousRel {y}ᶜ w 0 := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hb : I.boundary M ⊆ Ωᶜ := fun z hz hzΩ =>
    (I.isInteriorPoint_iff_not_isBoundaryPoint z).1 (hΩi z hzΩ) hz
  have h1 : IsLocalCycleAt o (μ + w) x := IsLocalCycleAt.of_homologousRel
    (hμ.2.2 x (hΩi x hx)) (by simpa using (HomologousRel.refl _ μ).add h.symm)
  have h2 := h1.of_isPreconnected hμ.1 hΩ hΩc hΩi (by
    rw [map_add]
    exact singularChainsIn_mono hb _ (add_mem hμ.2.1 hw)) hx hy
  have h3 := IsLocalCycleAt.homologousRel hμ.1 (hΩi y hy) h2 (hμ.2.2 y (hΩi y hy))
  simpa using h3.add (HomologousRel.refl _ (-μ))

/-- **The multiplicity of a relative cycle is read at the boundary**: if a chain has near two
boundary points the boundaries of two multiples of a fundamental cycle, and a path joins the
points, then the multiples are equal. -/
theorem IsFundamentalCycle.eq_of_joined [CompactSpace M] (hμ : IsFundamentalCycle o μ) {y y' : M}
    (h : Joined y y') (hy : y ∈ I.boundary M) (hy' : y' ∈ I.boundary M) {a a' : ℤ}
    (hw : singularChainBoundary M (n + 1) (w - a • μ) ∈
      singularChainsIn M (I.boundary M \ {y}) n)
    (hw' : singularChainBoundary M (n + 1) (w - a' • μ) ∈
      singularChainsIn M (I.boundary M \ {y'}) n) : a = a' := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners I M
  obtain ⟨p⟩ := h
  obtain ⟨φ, hφ, hφ0, -, hφi⟩ := exists_inward_push (I := I) (isCompact_univ (X := M))
  have hφc : ∀ z, Filter.Tendsto (fun u => φ u z) (𝓝[>] 0) (𝓝 z) := fun z => by
    have h1 : Continuous fun u => φ u z :=
      hφ.continuous.comp (continuous_id.prodMk continuous_const)
    have h2 := h1.tendsto 0
    rw [hφ0] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  obtain ⟨u, ⟨hu, hu'⟩, hu0⟩ := (((hφc y).eventually (eventually_homologousRel_zero hy hw)).and
    ((hφc y').eventually (eventually_homologousRel_zero hy' hw'))).and
      self_mem_nhdsWithin |>.exists
  have hc : IsPreconnected (range fun t => φ u (p t)) :=
    isPreconnected_range (hφ.continuous.comp (continuous_const.prodMk p.continuous))
  have hsub : (range fun t => φ u (p t)) ⊆ I.interior M :=
    range_subset_iff.2 fun t => hφi u hu0 _ (mem_univ _)
  have hy0 : φ u y ∈ range fun t => φ u (p t) := ⟨0, congrArg (φ u) p.source⟩
  have hy1 : φ u y' ∈ range fun t => φ u (p t) := ⟨1, congrArg (φ u) p.target⟩
  have hΩi := connectedComponentIn_subset (I.interior M) (φ u y)
  have h1 := hμ.homologousRel_zero (singularChainsIn_mono sdiff_subset _ hw)
    ((I.isOpen_interior (M := M) (n := 1) one_ne_zero).connectedComponentIn (x := φ u y))
    isPreconnected_connectedComponentIn (fun x hx => hΩi hx)
    (mem_connectedComponentIn (hsub hy0)) (hc.subset_connectedComponentIn hy0 hsub hy1) hu
  by_contra hne
  refine IsLocalCycleAt.zsmul_not_homologousRel_zero hμ.1 (hsub hy1) (hμ.2.2 _ (hsub hy1))
    (sub_ne_zero.2 hne) ?_
  have h2 := hu'.add h1.neg
  rw [neg_zero, add_zero] at h2
  convert h2 using 1
  module

end Multiplicity

variable {q : ℕ} {μ : singularChain M (q + 2)}

/-- **A cocycle of degree one is determined by its cap product**: if the cap product of a
fundamental cycle with an integral cocycle bounds relative to the boundary, the cocycle is the
difference of the values of a function at the ends. -/
theorem IsFundamentalCycle.exists_eq_coboundary [CompactSpace M] (hμ : IsFundamentalCycle o μ)
    {β : singularCochain M ℤ 1} (hβ : singularCoboundary ℤ M ℤ 1 β = 0)
    (h : HomologousRel (I.boundary M) (frontCapChain 1 (q + 1) (q + 2) β μ) 0) :
    ∃ e : M → ℤ, β = singularCoboundary ℤ M ℤ 0 (functionCochain ℤ e) := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨φ, hφ, hφ0, -, hφi⟩ := exists_inward_push (I := I) (isCompact_univ (X := M))
  let U : Opens M := ⟨I.interior M, I.isOpen_interior (n := 1) one_ne_zero⟩
  let βr : singularCochain M ℝ 1 := fun s => (β s : ℝ)
  have hβr : singularCoboundary ℝ M ℝ 1 βr = 0 := funext fun σ => by
    have h1 := congrArg (Int.cast : ℤ → ℝ) (congrFun hβ σ)
    rw [singularCoboundary_apply_eq_sum] at h1 ⊢
    simpa [βr] using h1
  obtain ⟨w, u, hu, hw⟩ := h
  have key : ∀ χ ∈ compactSupportCocycles (U : Set M) (q + 1), Finsupp.linearCombination ℤ
      (cochainCupAux (LinearMap.mul ℝ ℝ) 1 (q + 1) (q + 2) βr (realCochain χ)) μ = 0 := by
    intro χ hχ
    obtain ⟨⟨K, hK, hKU, hχK⟩, hχ⟩ := hχ
    have hχ' : singularCoboundary ℝ M ℝ (q + 1) (realCochain χ) = 0 := funext fun σ => by
      have h1 := congrArg (Rat.cast : ℚ → ℝ) (congrFun hχ σ)
      rw [singularCoboundary_apply_eq_sum] at h1 ⊢
      simpa using h1
    have h1 : ∀ ν : singularChain M (q + 2), Finsupp.linearCombination ℤ
        (cochainCupAux (LinearMap.mul ℝ ℝ) 1 (q + 1) (q + 2) βr (realCochain χ)) ν =
          Finsupp.linearCombination ℤ (realCochain χ) (frontCapChain 1 (q + 1) (q + 2) β ν) := by
      intro ν
      induction ν using Finsupp.induction_linear with
      | zero => simp
      | add f g hf hg => simp only [map_add, hf, hg]
      | single s k =>
        rw [frontCapChain, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
          Finsupp.smul_single, Finsupp.linearCombination_single, cochainCupAux_apply, smul_eq_mul,
          mul_smul]
        simp [βr]
    have h2 : IsVanishingOn (realCochain χ) (I.boundary M) := fun s hs => by
      rw [show realCochain χ s = ((χ s : ℚ) : ℝ) from rfl, hχK s fun t ht =>
        (I.isInteriorPoint_iff_not_isBoundaryPoint _).1 (hKU ht) (hs t), Rat.cast_zero]
    have h3 := congrArg (Finsupp.linearCombination ℤ (realCochain χ)) hw
    rw [IntersectionForm.linearCombination_singularChainBoundary_real, hχ', map_sub, map_sub,
      h2.linearCombination_eq_zero hu] at h3
    rw [h1]
    simpa using h3.symm
  obtain ⟨b, hb⟩ := exists_isVanishingOn_sub_of_forall_cup_eq_zero hμ (by omega) (m := 0) (q := q)
    (by omega) U (fun _ hx => hx) (φ := βr) hβr key (A := univ)
    ⟨fun p => ⟨φ p.1 p.2, mem_univ _⟩, (hφ.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
    (fun x => Subtype.ext (hφ0 x)) fun x => hφi 1 one_pos x (mem_univ _)
  let c (x : M) : ℝ := b (ofMap (ContinuousMap.const _ x))
  have hc (s : (TopCat.toSSet.obj (TopCat.of M)) _⦋1⦌) (i : Fin 2) :
      b ((TopCat.toSSet.obj (TopCat.of M)).δ i s) =
        c (toMap s (stdSimplex.vertex (i.succAbove 0))) := by
    refine congrArg b (ext_toMap fun t => ?_)
    rw [toMap_ofMap, ContinuousMap.const_apply, ← toMap_reindex_vertex, ← δ_eq_reindex]
    exact congrArg _ (Subsingleton.elim _ _)
  refine ⟨fun x => ⌊c x⌋, funext fun s => ?_⟩
  have h1 := hb s fun _ => mem_univ _
  rw [Pi.sub_apply, sub_eq_zero, singularCoboundary_apply_eq_sum, Fin.sum_univ_two, hc, hc] at h1
  have h2 : c (toMap s (stdSimplex.vertex 1)) = c (toMap s (stdSimplex.vertex 0)) + β s := by
    have h3 : βr s = β s := rfl
    rw [← h3, h1]
    simp
  rw [singularCoboundary_functionCochain_apply, h2, Int.floor_add_intCast]
  ring

variable {R V : Set M} {r v : singularChain M (q + 1)}

/-- **Duality relative to a part of the boundary, in degree one.**  Let the boundary of a
fundamental cycle be the sum of a chain in `R` and a chain in `V`.  The cap product with a cocycle
relative to `R` bounds relative to `V` exactly when the cocycle is a coboundary relative to `R`. -/
theorem IsFundamentalCycle.homologousRel_frontCapChain_zero_iff [CompactSpace M]
    (hμ : IsFundamentalCycle o μ) (hR : R ⊆ I.boundary M) (hV : V ⊆ I.boundary M)
    (hr : r ∈ singularChainsIn M R (q + 1)) (hv : v ∈ singularChainsIn M V (q + 1))
    (hb : singularChainBoundary M (q + 2) μ = r + v) (hRV : ∀ x ∈ R, ∃ y ∉ V, JoinedIn R x y)
    {φ : singularCochain M ℤ 1} (hφ : φ ∈ relativeCocycles ℤ M ℤ R 1) :
    HomologousRel V (frontCapChain 1 (q + 1) (q + 2) φ μ) 0 ↔
      φ ∈ relativeCoboundaries ℤ M ℤ R 1 := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := hμ.exists_eq_coboundary (mem_singularCocycles_iff.1 hφ.2) (h.mono hV)
    subst hg
    -- the function `g` is constant along the paths of `R`
    have hgR : ∀ x y, JoinedIn R x y → g x = g y := fun x y ⟨γ, hγ⟩ => by
      have h1 := mem_relativeCochains_iff_forall.1 hφ.1 (ofPath γ) fun t => by
        rw [toMap_ofPath]
        exact hγ _
      rw [singularCoboundary_functionCochain_ofPath, sub_eq_zero] at h1
      exact h1.symm
    -- the combination of the components of `R` bounds, so joined components have equal weights
    obtain ⟨w, u, hu, hw⟩ := (homologousRel_frontCapChain_functionCochain hv hb g).symm.trans h
    have h2 : ∀ y ∈ R, y ∉ V → singularChainBoundary M (q + 2) (-w - g y • μ) ∈
        singularChainsIn M (I.boundary M \ {y}) (q + 1) := fun y hy hyV => by
      have hVy : V ⊆ I.boundary M \ {y} := fun x hx => ⟨hV hx, fun h => hyV (h ▸ hx)⟩
      have h3 := singularChainsIn_mono (sdiff_subset_sdiff_left hR) _
        (weightChain_mem_sdiff (e := fun x => g x - g y)
          (fun x z h => by rw [hgR x z h]) hr (y := y) (sub_self _))
      have h4 : singularChainBoundary M (q + 2) (-w - g y • μ) =
          weightChain (fun x => g x - g y) (q + 1) r + (u - g y • v) := by
        rw [map_sub, map_neg, map_zsmul, hw, hb, weightChain_sub_const]
        module
      rw [h4]
      exact add_mem h3 (singularChainsIn_mono hVy _ (sub_mem hu (zsmul_mem hv _)))
    have h3 : ∀ x ∈ R, ∀ y ∈ R, Joined x y → g x = g y := fun x hx y hy h => by
      obtain ⟨x', hx', hxx'⟩ := hRV x hx
      obtain ⟨y', hy', hyy'⟩ := hRV y hy
      rw [hgR x x' hxx', hgR y y' hyy']
      exact hμ.eq_of_joined ((hxx'.joined.symm.trans h).trans hyy'.joined) (hR hxx'.target_mem)
        (hR hyy'.target_mem) (h2 x' hxx'.target_mem hx') (h2 y' hyy'.target_mem hy')
    exact (mem_relativeCoboundaries_one_iff hφ).2
      ⟨fun x γ => by rw [singularCoboundary_functionCochain_ofPath, sub_self],
        fun x hx y hy γ => by
          rw [singularCoboundary_functionCochain_ofPath, h3 x hx y hy ⟨γ⟩, sub_self]⟩
  · rintro ⟨η, hη, rfl⟩
    obtain ⟨e, rfl⟩ : ∃ e : M → ℤ, functionCochain ℤ e = η := ⟨fun x => η (vertexAt x), by
      funext s
      obtain ⟨x, rfl⟩ := exists_vertexAt s
      rw [functionCochain_vertexAt]⟩
    have h1 : weightChain e (q + 1) r = 0 := by
      rw [weightChain, Finsupp.linearCombination_apply]
      refine Finset.sum_eq_zero fun s hs => ?_
      have h2 := mem_relativeCochains_iff_forall.1 hη
        (vertexAt (toMap s (stdSimplex.vertex 0))) fun t => by
          rw [vertexAt, toMap_ofMap]
          exact (mem_singularChainsIn_iff _).1 hr s hs _
      rw [functionCochain_vertexAt] at h2
      simp [h2]
    exact h1 ▸ homologousRel_frontCapChain_functionCochain hv hb e

/-- **The values of a class with a given cap product.**  Let the boundary of a fundamental cycle be
the sum of a chain `r` in `R` and a chain in `V`, and let the function `e` be constant along the
paths of `R`.  The cap product with a cocycle which vanishes on `R` is, relative to `V`, the chain
`r` weighted by `e` exactly when the cocycle vanishes on loops and takes on the paths between points
of `R` the difference of `e` at the ends. -/
theorem IsFundamentalCycle.homologousRel_weightChain_iff [CompactSpace M]
    (hμ : IsFundamentalCycle o μ) (hR : R ⊆ I.boundary M) (hV : V ⊆ I.boundary M)
    (hr : r ∈ singularChainsIn M R (q + 1)) (hv : v ∈ singularChainsIn M V (q + 1))
    (hb : singularChainBoundary M (q + 2) μ = r + v) (hRV : ∀ x ∈ R, ∃ y ∉ V, JoinedIn R x y)
    {e : M → ℤ} (he : ∀ x y, JoinedIn R x y → e x = e y) {β : singularCochain M ℤ 1}
    (hβ : β ∈ relativeCocycles ℤ M ℤ R 1) :
    HomologousRel V (weightChain e (q + 1) r) (frontCapChain 1 (q + 1) (q + 2) β μ) ↔
      (∀ x (γ : Path x x), β (ofPath γ) = 0) ∧
        ∀ x ∈ R, ∀ y ∈ R, ∀ γ : Path x y, β (ofPath γ) = e y - e x := by
  -- the difference of the cocycle and the coboundary of `e` is a relative cocycle
  have hφ : β - singularCoboundary ℤ M ℤ 0 (functionCochain ℤ e) ∈ relativeCocycles ℤ M ℤ R 1 :=
    sub_mem hβ (singularCoboundary_functionCochain_mem_of_joined ℤ e fun x y ⟨γ⟩ => he x y
      ⟨γ.map continuous_subtype_val, fun t => (γ t).2⟩)
  have h1 := hμ.homologousRel_frontCapChain_zero_iff hR hV hr hv hb hRV hφ
  rw [mem_relativeCoboundaries_one_iff hφ, frontCapChain_sub] at h1
  simp only [Pi.sub_apply, singularCoboundary_functionCochain_ofPath, sub_self, sub_zero,
    sub_eq_zero (b := e _ - e _)] at h1
  rw [← h1]
  have h2 := homologousRel_frontCapChain_functionCochain hv hb e
  refine ⟨fun h => ?_, fun h => h2.symm.trans (HomologousRel.symm ?_)⟩
  · simpa [sub_eq_add_neg] using (h2.trans h).symm.add (HomologousRel.refl V
      (-frontCapChain 1 (q + 1) (q + 2) (singularCoboundary ℤ M ℤ 0 (functionCochain ℤ e)) μ))
  · simpa using h.add (HomologousRel.refl V
      (frontCapChain 1 (q + 1) (q + 2) (singularCoboundary ℤ M ℤ 0 (functionCochain ℤ e)) μ))

end Manifold
