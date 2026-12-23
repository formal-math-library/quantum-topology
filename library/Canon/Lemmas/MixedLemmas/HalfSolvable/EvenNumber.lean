/-
The square of a middle class of a spin 4-manifold.
-/
import Canon.Knot.Solvable.Statements.IntersectionNumber
import Canon.Lemmas.AlgebraicTopology.RelChainClassMap
import Canon.Lemmas.Duality.CupPairingInvariance
import Canon.Lemmas.Duality.Oriented.ConvexChartTop
import Canon.Lemmas.RelativeCohomology.CapCycle
import Canon.Lemmas.RelativeCohomology.CupComm
import Canon.Lemmas.RelativeCohomology.Excision
import Canon.Lemmas.MixedLemmas.HalfSolvable.InteriorHomology
import Canon.Lemmas.TopManifold.OrientationCriterion
import Canon.Lemmas.TopManifold.OrientationTransport
import Canon.Lemmas.TopManifold.RelativeFundamentalClassExists
import Canon.TopManifold.Spin

/-!
# Squares in spin 4-manifolds are even

The intersection number `x · x` of a class of degree 2 of a compact oriented spin 4-manifold, with
or without boundary, is an even integer.

## Main results

* `MixedLemmas.exists_relativeCycle`: a cycle modulo the boundary that represents the orientation.
* `MixedLemmas.exists_homologousRel_push`: a chain that represents the orientation along a compact
  subset of the interior agrees there with a cycle modulo the boundary.
* `MixedLemmas.IsIntersectionNumber.even`
-/

open AlgebraicTopology CategoryTheory Set Topology TopManifold

noncomputable section

namespace MixedLemmas

/-- **Relative fundamental cycles.**  A compact oriented manifold has a cycle modulo its boundary
that is homologous, modulo the complement of every compact subset of the interior, to the chains of
the interior that represent the orientation along it. -/
theorem exists_relativeCycle {n : ℕ} {W : Type} [TopologicalSpace W] [CompactSpace W]
    (hW : IsTopologicalManifold (n + 1) W) (o : Orientation (n + 1) W) :
    ∃ w : singularChain W (n + 1),
      singularChainBoundary W (n + 1) w ∈ singularChainsIn W (boundary (n + 1) W) n ∧
        ∀ K : Set ↥(manifoldInterior (n + 1) W), IsCompact K → ∀ μ,
          singularChainBoundary _ (n + 1) μ ∈ singularChainsIn _ Kᶜ n →
            (∀ p ∈ K, relChainClass {p}ᶜ (n + 1) μ = (o.toFun p).val) →
              HomologousRel (Subtype.val '' K)ᶜ w
                (singularChainPush (n + 1) ⟨Subtype.val, continuous_subtype_val⟩ μ) := by
  have := hW.t2Space
  let ρ : ROrientation ℤ (n + 1) ↥(manifoldInterior (n + 1) W) := ⟨o.toFun, fun x => by
    obtain ⟨e, hx, het, r, hr, μB, -, hμB⟩ := o.locally_consistent x
    exact ⟨e.symm '' Metric.ball (e x) r,
      e.isOpen_image_symm_of_subset_target Metric.isOpen_ball (het ▸ subset_univ _),
      ⟨e x, Metric.mem_ball_self hr, e.left_inv hx⟩, μB,
      fun y hy => by rw [hμB y hy]; exact (o.toFun y).span_eq_top, hμB⟩⟩
  suffices h : ∃ w : singularChain W (n + 1),
      singularChainBoundary W (n + 1) w ∈ singularChainsIn W (boundary (n + 1) W) n ∧
        ∀ K : Set ↥(manifoldInterior (n + 1) W), IsCompact K → ∀ μ,
          singularChainBoundary _ (n + 1) μ ∈ singularChainsIn _ Kᶜ n →
            (∀ p ∈ K, relChainClass {p}ᶜ (n + 1) μ = (ρ.toFun p).val) →
              HomologousRel (Subtype.val '' K)ᶜ w
                (singularChainPush (n + 1) ⟨Subtype.val, continuous_subtype_val⟩ μ) from h
  clear_value ρ
  clear o
  have hS : manifoldInterior (n + 1) W = (manifoldBoundary (n + 1) W)ᶜ :=
    Set.ext fun x => ⟨fun h => h, fun h _ => h⟩
  generalize manifoldInterior (n + 1) W = S at *
  subst hS
  obtain ⟨z, hz⟩ := exists_isRelativeFundamentalClass hW ρ
  obtain ⟨w, hw, rfl⟩ := exists_relChainClass_eq (manifoldBoundary (n + 1) W) n z
  refine ⟨w, hw, fun K hK μ hμ hμo => ?_⟩
  let ι : C(↥(manifoldBoundary (n + 1) W)ᶜ, W) := ⟨Subtype.val, continuous_subtype_val⟩
  have hw' : singularChainBoundary W (n + 1) w ∈ singularChainsIn W (ι '' K)ᶜ n := by
    refine singularChainsIn_mono ?_ n hw
    rintro _ hx ⟨p, -, rfl⟩
    exact p.2 hx
  have hμ' : singularChainBoundary W (n + 1) (singularChainPush (n + 1) ι μ) ∈
      singularChainsIn W (ι '' K)ᶜ n := by
    rw [singularChainBoundary_singularChainPush]
    refine singularChainPush_mem_singularChainsIn n ι ?_ hμ
    rintro p hp ⟨q, hq, h⟩
    exact hp (Subtype.val_injective h ▸ hq)
  refine homologousRel_of_relChainClass_eq hw' hμ' (sub_eq_zero.1
    ((vanishesAlongAbove_and_isDetectedAlong_of_isCompact_of_charts ℤ (fun x => by
      obtain ⟨Φ, hΦ⟩ := hW.exists_halfSpace_chart x
      exact ⟨Φ.source, fun z => Φ z, Φ.open_source, hΦ, Φ.isOpenEmbedding_restrict⟩)
      (hK.image ι.continuous)).2 _ ?_))
  intro x hx
  have h5 := restrict_relChainClass (n := n + 1) (singleton_subset_iff.2 hx) hw'
  have h6 := restrict_relChainClass (n := n + 1) (singleton_subset_iff.2 hx) hμ'
  rw [map_sub, sub_eq_zero]
  refine h5.trans (Eq.trans ?_ h6.symm)
  obtain ⟨p, hp, rfl⟩ := hx
  have h2 := map_relChainClass (n := n + 1) (ContinuousMap.id W)
    (mapsTo_id_compl_singleton_val p) hw
  have h3 := map_relChainClass (n := n + 1) ι (mapsTo_val_compl_singleton p)
    (singularChainsIn_mono (compl_subset_compl.2 (singleton_subset_iff.2 hp)) n hμ)
  rw [hμo p hp] at h3
  have h4 : singularChainPush (n + 1) (ContinuousMap.id W) w = w :=
    Finsupp.mapDomain_id (M := ℤ) (v := w)
  rw [h4] at h2
  exact h2.symm.trans ((hz p).trans h3)

/-- On a compact oriented manifold, a chain of the interior that represents the orientation along a
compact set `K` is homologous, modulo the complement of `K`, to a cycle modulo the boundary. -/
theorem exists_homologousRel_push {n : ℕ} {W : Type} [TopologicalSpace W] [CompactSpace W]
    (hW : IsTopologicalManifold (n + 1) W) (o : Orientation (n + 1) W)
    {K : Set ↥(manifoldInterior (n + 1) W)} (hK : IsCompact K)
    {μ : singularChain ↥(manifoldInterior (n + 1) W) (n + 1)}
    (hμ : singularChainBoundary _ (n + 1) μ ∈ singularChainsIn _ Kᶜ n)
    (hμo : ∀ p ∈ K, relChainClass {p}ᶜ (n + 1) μ = (o.toFun p).val) :
    ∃ w : singularChain W (n + 1),
      singularChainBoundary W (n + 1) w ∈ singularChainsIn W (boundary (n + 1) W) n ∧
        HomologousRel (Subtype.val '' K)ᶜ w
          (singularChainPush (n + 1) ⟨Subtype.val, continuous_subtype_val⟩ μ) :=
  (exists_relativeCycle hW o).imp fun _ h => ⟨h.1, h.2 K hK μ hμ hμo⟩

/-- The cup square of an integral 2-cocycle of a spin manifold modulo its boundary takes an even
value on every cycle modulo the boundary. -/
private theorem even_linearCombination_cochainCup {W : Type} [TopologicalSpace W]
    (hW : IsSpinFourManifold W) {β : singularCochain W ℤ 2}
    (hβ : β ∈ relativeCocycles ℤ W ℤ (boundary 4 W) 2) {w : singularChain W 4}
    (hw : singularChainBoundary W 4 w ∈ singularChainsIn W (boundary 4 W) 3) :
    Even (Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 2 2 β β) w) := by
  let γ : singularCochain W (ZMod 2) 2 := fun σ => (β σ : ZMod 2)
  have hγ : γ ∈ relativeCocycles (ZMod 2) W (ZMod 2) (boundary 4 W) 2 := by
    refine ⟨mem_relativeCochains_iff_forall.2 fun σ hσ => ?_, mem_singularCocycles_iff.2 ?_⟩
    · exact (congrArg Int.cast (mem_relativeCochains_iff_forall.1 hβ.1 σ hσ)).trans Int.cast_zero
    · funext σ
      have h := congrFun (mem_singularCocycles_iff.1 hβ.2) σ
      simp only [singularCoboundary_apply_eq_sum, zsmul_eq_mul, Pi.zero_apply] at h ⊢
      simpa [γ] using congrArg (Int.cast : ℤ → ZMod 2) h
  obtain ⟨η, hη, he⟩ := mem_relativeCoboundaries_succ_iff.1 (hW.2.2.2 γ hγ)
  have h0 : Finsupp.linearCombination ℤ
      (cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) 2 2 γ γ) w = 0 := by
    rw [← he, linearCombination_singularCoboundary_eq (R := ZMod 2)]
    exact linearCombination_eq_zero_of_mem_relativeCochains hη hw
  rw [← ZMod.intCast_eq_zero_iff_even, ← h0]
  simp [Finsupp.linearCombination_apply, Finsupp.sum, cochainCup, γ]

/-- **Squares in spin 4-manifolds are even.**  The intersection number of a class of degree 2 of a
compact spin 4-manifold with itself is even. -/
theorem IsIntersectionNumber.even {W : Type} [TopologicalSpace W] (hW : IsSpinFourManifold W)
    {o : Orientation (2 + 2) W} {x} {m : ℤ} (h : IsIntersectionNumber o x x m) : Even m := by
  have := hW.2.1
  have := hW.1.2.1
  obtain ⟨x', y', K, μ, α, hx, hy, hK, hμ, hμo, ⟨c, rfl, hc⟩, rfl⟩ := h
  obtain rfl := (bijective_homologyMap_manifoldInterior (n := 2 + 2) hW.1 2).1 (hy.trans hx.symm)
  rw [singularCocycleEval_homologyπ, hc]
  obtain ⟨w, hw, hwμ⟩ := exists_homologousRel_push (n := 3) hW.1 o hK hμ hμo
  let ι : C(↥(manifoldInterior (2 + 2) W), W) := ⟨Subtype.val, continuous_subtype_val⟩
  have hι : IsOpenEmbedding ι :=
    (IsTopologicalManifold.isOpen_manifoldInterior hW.1).isOpenEmbedding_subtypeVal
  have hpre : ι ⁻¹' (ι '' K)ᶜ = Kᶜ := by rw [preimage_compl, preimage_image_eq _ hι.injective]
  have hUV : interior (range ι) ∪ interior (ι '' K)ᶜ = univ := by
    rw [hι.isOpen_range.interior_eq, (hK.image ι.continuous).isClosed.isOpen_compl.interior_eq,
      eq_univ_iff_forall]
    exact fun x => (em (x ∈ ι '' K)).imp (fun h => image_subset_range _ _ h) id
  obtain ⟨b, hb⟩ := (relativeCohomology.bijective_map_excision ℤ ℤ ι hι.isEmbedding (ι '' K)ᶜ hUV
    2 (mapsTo_preimage ι _)).2 (Submodule.Quotient.mk ⟨α.1, hpre.symm ▸ α.2⟩)
  obtain ⟨⟨β, hβ⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  rw [relativeCohomology.map_mk, relativeCohomology.mk_eq_mk_iff] at hb
  have hsub : boundary 4 W ⊆ (ι '' K)ᶜ := by
    rintro _ hx ⟨p, -, rfl⟩
    exact p.2 hx
  have hcup : cochainCup (LinearMap.mul ℤ ℤ) 2 2 β β ∈ relativeCocycles ℤ W ℤ (ι '' K)ᶜ 4 :=
    ⟨cochainCup_mem_relativeCochains_left _ 2 hβ.1 β, cochainCup_mem_singularCocycles _ hβ.2 hβ.2⟩
  have hpush (θ : singularCochain W ℤ 4) :
      Finsupp.linearCombination ℤ (singularCochainMap ℤ ℤ 4 ι θ) μ =
        Finsupp.linearCombination ℤ θ (singularChainPush 4 ι μ) := by
    rw [singularChainPush, Finsupp.lmapDomain_apply, Finsupp.linearCombination_mapDomain]
    rfl
  have hpull : Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 2 2 α.1 α.1) μ =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 2 2 β β)
        (singularChainPush 4 ι μ) := by
    refine Eq.trans ?_ (hpush (cochainCup (LinearMap.mul ℤ ℤ) 2 2 β β))
    change singularCochainMap ℤ ℤ 2 ι β - α.1 ∈ _ at hb
    rw [hpre] at hb
    have hβ' : singularCochainMap ℤ ℤ 2 ι β ∈ relativeCocycles ℤ _ ℤ Kᶜ 2 :=
      (relativeCocycleMap ℤ ℤ 2 ι (S := Kᶜ) (fun _ hp => hpre.ge hp) ⟨β, hβ⟩).2
    have h := linearCombination_eq_zero_of_mem_relativeCoboundaries (Submodule.add_mem _
      (cochainCupAux_mem_relativeCoboundaries_left (LinearMap.mul ℤ ℤ) hb hβ' (2 + 2) rfl)
      (cochainCupAux_mem_relativeCoboundaries_right (LinearMap.mul ℤ ℤ) α.2 hb (2 + 2) rfl)) hμ
    rw [map_sub, map_sub, LinearMap.sub_apply, sub_add_sub_cancel, linearCombination_sub_cochain,
      sub_eq_zero] at h
    exact h.symm
  rw [hpull, ← hwμ.linearCombination_eq (R := ℤ)
    (mem_relativeCochains_iff_isVanishingOn.1 hcup.1) hcup.2]
  exact even_linearCombination_cochainCup hW
    ⟨relativeCochains_le_of_subset hsub 2 hβ.1, hβ.2⟩ hw

end MixedLemmas
