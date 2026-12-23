/-
The connecting map of a gluing is the exterior derivative of a continuation.
-/
import Canon.Lemmas.Manifold.CutAlongBoundary
import Canon.Lemmas.Manifold.CutAlongTwoPiece
import Canon.Lemmas.Manifold.DeRhamPeriods.Boundary
import Canon.Lemmas.Manifold.DeRhamPeriods.Pieces

/-!
# Periods of the connecting map of a gluing

Let `M` be glued from the two pieces `P` and `Pᶜ` of a manifold `M'` cut along a hypersurface.
When a class on the piece `P` relative to `R₁` has the periods within of a form `μ` on `M'` with
equal restrictions to the two copies of the hypersurface, its image under the connecting map of
the gluing has the periods within `Pᶜ` of `dμ`.

## Main results

* `Manifold.DeRhamPeriods.mem_smoothMaps_of_comp_boundary_embedding`: smoothness of a simplex in
  an embedded boundary part.
* `Manifold.DeRhamPeriods.evalChain_map_connecting`: the values of a pulled back connecting class.
* `Manifold.IsCutAlong.hasPeriodsWithin_connecting`
-/

open Set Function Finsupp SingularSubdivision AlgebraicTopology
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

universe u

noncomputable section

namespace Manifold.DeRhamPeriods

/-- A simplex whose composite with an embedding into the boundary is smooth is smooth. -/
theorem mem_smoothMaps_of_comp_boundary_embedding {m q : ℕ} {Y : Type u} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) Y] [IsManifold (𝓡 m) ∞ Y] [CompactSpace Y]
    {W : Type u} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (m + 1)) W]
    [IsManifold (𝓡∂ (m + 1)) ∞ W] [T2Space W] [CompactSpace W] {j : C(Y, W)}
    (hj : ContMDiff (𝓡 m) (𝓡∂ (m + 1)) ∞ j) (hji : Injective j)
    (hjb : ∀ y, (𝓡∂ (m + 1)).IsBoundaryPoint (j y))
    (hjd : ∀ y, Injective (mfderiv (𝓡 m) (𝓡∂ (m + 1)) j y)) {τ : C(Splx q, Y)}
    (hτ : j.comp τ ∈ smoothMaps (𝓡∂ (m + 1)) W q) : τ ∈ smoothMaps (𝓡 m) Y q := by
  obtain ⟨c, hc, hci, hc0⟩ := exists_collar_of_embedding (W := W) hj hji hjb hjd
  have : Nonempty (EuclideanHalfSpace 1 × Y) := ⟨(halfLineMk 0, τ (stdSimplex.vertex 0))⟩
  have hinv : ContMDiffOn (𝓡∂ (m + 1)) ((𝓡∂ 1).prod (𝓡 m)) ∞ (invFun c) (range c) := by
    rintro _ ⟨p, rfl⟩
    have hp := (hc p).localInverse.open_source.mem_nhds (hc p).localInverse_mem_source
    refine (((hc p).localInverse_contMDiffOn.contMDiffAt hp).congr_of_eventuallyEq
      ?_).contMDiffWithinAt
    filter_upwards [(hc p).localInverse.open_source.mem_nhds (hc p).localInverse_mem_source]
      with y hy
    apply hci
    rw [(hc p).localInverse_right_inv hy]
    exact invFun_eq ⟨_, (hc p).localInverse_right_inv hy⟩
  obtain ⟨U, g, hU, hsub, hg, hgτ⟩ := hτ
  have hgτ' : ∀ t : Splx q, g t = c (halfLineMk 0, τ t) := fun t => (hgτ t).trans (hc0 _).symm
  refine ⟨U ∩ g ⁻¹' range c, fun t => (invFun c (g t)).2,
    hg.continuousOn.isOpen_inter_preimage hU (IsLocalDiffeomorph.isOpenMap hc).isOpen_range,
    fun t ht => ⟨hsub ht, _, (hgτ' ⟨t, ht⟩).symm⟩,
    contMDiff_snd.comp_contMDiffOn
      (hinv.comp (hg.mono inter_subset_left) fun t ht => ht.2), fun t => ?_⟩
  show (invFun c (g t)).2 = τ t
  rw [hgτ' t, leftInverse_invFun hci _]

/-- A smooth chain in the image of an embedding into the boundary is the image of a smooth chain. -/
theorem exists_smoothChains_push_eq {m q : ℕ} {Y : Type u} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) Y] [IsManifold (𝓡 m) ∞ Y] [CompactSpace Y]
    {W : Type u} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (m + 1)) W]
    [IsManifold (𝓡∂ (m + 1)) ∞ W] [T2Space W] [CompactSpace W] {j : C(Y, W)}
    (hj : ContMDiff (𝓡 m) (𝓡∂ (m + 1)) ∞ j) (hje : Topology.IsEmbedding j)
    (hjb : ∀ y, (𝓡∂ (m + 1)).IsBoundaryPoint (j y))
    (hjd : ∀ y, Injective (mfderiv (𝓡 m) (𝓡∂ (m + 1)) j y)) {b : SChain W q}
    (hb : b ∈ chainsIn (range j) q) (hbs : b ∈ smoothChains (𝓡∂ (m + 1)) W q) :
    ∃ v ∈ smoothChains (𝓡 m) Y q, push j q v = b := by
  classical
  obtain ⟨d, hd⟩ := exists_push_val_eq (S := range j) hb
  set v := push (hje.toHomeomorph.symm : C(↥(range j), Y)) q d
  have hv : push j q v = b := by
    rw [push_push, ← hd]
    exact congrArg (fun φ : C(↥(range j), W) => push φ q d) (ContinuousMap.ext fun x =>
      congrArg Subtype.val (hje.toHomeomorph.apply_symm_apply x))
  refine ⟨v, fun τ hτ => mem_smoothMaps_of_comp_boundary_embedding hj hje.injective hjb hjd
    (hbs ?_), hv⟩
  rw [← hv, push, Finset.mem_coe, lmapDomain_apply, mapDomain_support_of_injective
    (fun σ σ' e => ContinuousMap.ext fun t => hje.injective (DFunLike.congr_fun e t))]
  exact Finset.mem_image_of_mem _ hτ

/-- A boundary in the union of two disjoint closed sets is the sum of a cycle in each. -/
theorem exists_add_eq_sbdry {X : Type u} [TopologicalSpace X] {A B : Set X} {q : ℕ}
    (hA : IsClosed A) (hB : IsClosed B) (hAB : A ∩ B = ∅) {c : SChain X (q + 1)}
    (hc : sbdry X q c ∈ chainsIn (A ∪ B) q) :
    ∃ a b : SChain X q, a ∈ chainsIn A q ∧ b ∈ chainsIn B q ∧ a + b = sbdry X q c ∧
      a.support ⊆ (sbdry X q c).support ∧ b.support ⊆ (sbdry X q c).support ∧
      IsRelCycle ∅ q b := by
  classical
  set e := sbdry X q c with he
  have hm : ∀ σ : C(Splx q, X), σ ∈ e.support → range σ ⊆ A ∨ range σ ⊆ B := fun σ hσ =>
    isPreconnected_iff_subset_of_disjoint_closed.1 (isPreconnected_range σ.continuous) A B hA hB
      (hc hσ) (by rw [hAB, inter_empty])
  have ha : (e.filter fun σ : C(Splx q, X) => ¬ range σ ⊆ B) ∈ chainsIn A q := fun σ hσ => by
    rw [Finset.mem_coe, support_filter, Finset.mem_filter] at hσ
    exact (hm σ hσ.1).resolve_right hσ.2
  have hb : (e.filter fun σ : C(Splx q, X) => range σ ⊆ B) ∈ chainsIn B q := fun σ hσ => by
    rw [Finset.mem_coe, support_filter, Finset.mem_filter] at hσ
    exact hσ.2
  have hs := filter_add_filter_not e (p := fun σ : C(Splx q, X) => range σ ⊆ B)
  refine ⟨_, _, ha, hb, (add_comm _ _).trans hs,
    (support_filter _ e).trans_subset (Finset.filter_subset _ _),
    (support_filter _ e).trans_subset (Finset.filter_subset _ _), ?_⟩
  cases q with
  | zero => exact trivial
  | succ q =>
    show sbdry X q _ ∈ chainsIn ∅ q
    rw [← hAB, chainsIn_inter]
    refine ⟨?_, sbdry_mem_chainsIn hb⟩
    rw [eq_neg_of_add_eq_zero_left (show sbdry X q _ + sbdry X q _ = 0 by
      rw [← map_add, hs, he, sbdry_sbdry])]
    exact Submodule.neg_mem _ (sbdry_mem_chainsIn ha)

/-- A pulled back relative cocycle as a cochain. -/
private theorem coe_relativeCocycleMap {W X : Type u} [TopologicalSpace W] [TopologicalSpace X]
    {U : Set W} {T : Set X} (n : ℕ) (f : C(W, X)) (hf : MapsTo f U T)
    (x : relativeCocycles ℝ X ℝ T n) :
    (relativeCocycleMap ℝ ℝ n f hf x).1 = singularCochainMap ℝ ℝ n f x.1 := rfl

/-- **The values of a pulled back connecting class**: if the boundary of the image of `z` is the
image of `w` up to a chain of `T`, the value on `z` is the value of the class pulled back to `w`. -/
theorem evalChain_map_connecting {q : ℕ} {X : Type u} [TopologicalSpace X] {S : Set X}
    {T : Set ↥S} {W : Type u} [TopologicalSpace W] {U : Set W} {A : C(W, X)} (hA : MapsTo A U S)
    {V : Type u} [TopologicalSpace V] {T' : Set V} {g : C(V, ↥S)} (hg : MapsTo g T' T)
    (c : relativeCohomology ℝ ↥S ℝ T q) {z : SChain W (q + 1)}
    (hz : ((chainEquiv (TopCat.of W) (q + 1)).symm z : singularChain W (q + 1)) ∈
      relativeCycles W U (q + 1))
    {w : SChain V q}
    (hw : ((chainEquiv (TopCat.of V) q).symm w : singularChain V q) ∈ relativeCycles V T' q)
    {r : SChain ↥S q} (hr : r ∈ chainsIn T q)
    (hd : push (inclusion S) q (push g q w + r) = sbdry X q (push A (q + 1) z)) :
    relativeCohomology.evalChain ℝ ℝ ((chainEquiv (TopCat.of W) (q + 1)).symm z) hz
        (relativeCohomology.map ℝ ℝ (q + 1) A hA (relativeCohomology.connecting ℝ ℝ S T q c)) =
      relativeCohomology.evalChain ℝ ℝ ((chainEquiv (TopCat.of V) q).symm w) hw
        (relativeCohomology.map ℝ ℝ q g hg c) := by
  obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [relativeCohomology.connecting_mk, relativeCohomology.map_mk, relativeCohomology.map_mk]
  refine (relativeCohomology.evalChain_mk (R := ℝ) (A := ℝ) _ _ _).trans
    (Eq.trans ?_ (relativeCohomology.evalChain_mk (R := ℝ) (A := ℝ) _ _ _).symm)
  set φ := singularCochainExtend ℝ ℝ q (inclusion S) ψ.1 with hφ
  have hψ : (relativeCocycleConnecting ℝ ℝ S T q ψ).1 = singularCoboundary ℝ X ℝ q φ := by
    rw [relativeCocycleConnecting, hφ]
    rfl
  rw [coe_relativeCocycleMap, coe_relativeCocycleMap, hψ, linearCombination_singularCochainMap_eq,
    linearCombination_singularCochainMap_eq, singularChainPush_symm, singularChainPush_symm]
  refine (linearCombination_singularCoboundaryTo (R := ℝ) (A := ℝ) (n := q + 1) (η := φ) _).trans ?_
  have hb : singularChainBoundary X (q + 1)
      ((chainEquiv (TopCat.of X) (q + 1)).symm (push A (q + 1) z)) =
      singularChainPush q (inclusion S) ((chainEquiv (TopCat.of ↥S) q).symm (push g q w + r)) := by
    rw [singularChainPush_symm, hd]
    refine (chainEquiv (TopCat.of X) q).injective ?_
    rw [chainEquiv_singularChainBoundary, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
  have hr' : (chainEquiv (TopCat.of ↥S) q).symm r ∈ singularChainsIn ↥S T q :=
    mem_singularChainsIn_iff_chainsIn.2 (by rwa [LinearEquiv.apply_symm_apply])
  have hr₀ := linearCombination_eq_zero_of_mem_relativeCochains
    (mem_relativeCocycles_iff.1 ψ.2).1 hr'
  rw [hb, ← linearCombination_singularCochainMap_eq (R := ℝ) q (inclusion S) φ,
    singularCochainMap_singularCochainExtend q (inclusion S) Subtype.val_injective, map_add,
    map_add, hr₀, add_zero]

end Manifold.DeRhamPeriods

namespace Manifold.IsCutAlong

open LocalCohomology DeRhamPeriods IsTwoPieceGluing

variable {k : ℕ} {Y : Type u} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin k)) Y]
  [IsManifold (𝓡 k) ∞ Y] [CompactSpace Y]
  {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (k + 1)) M]
  {M' : Type u} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace (k + 1)) M']
  [IsManifold (𝓡∂ (k + 1)) ∞ M'] [CompactSpace M'] [T2Space M']
  {e : Y → M} {jp jm : Y → M'} {R₁ : Set M} {P : Set M'} {π : C(M', M)} {q : ℕ}

/-- **The connecting map of a gluing on periods.**  A class of `R₁ ∪ π P` relative to `R₁` which
has on `P` the periods within of a form `μ` with equal restrictions to the copies is mapped by the
connecting map of the gluing to a class with the periods within `Pᶜ` of `dμ`. -/
theorem hasPeriodsWithin_connecting (h : IsCutAlong (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) (𝓡 k) e π jp jm)
    (hR₁ : IsClosed R₁) (hb : R₁ ⊆ (𝓡∂ (k + 1)).boundary M) (hjP : range jp ⊆ P)
    {μ : (x : M') → TangentSpace (𝓡∂ (k + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    (hμ : μ ∈ smoothFormsOn (I := 𝓡∂ (k + 1)) (tangentialZero (π ⁻¹' R₁)) univ q)
    (heq : pullback (𝓡 k) (𝓡∂ (k + 1)) jp μ = pullback (𝓡 k) (𝓡∂ (k + 1)) jm μ)
    (hm : MapsTo (π.restrict Pᶜ) (Subtype.val ⁻¹' (π ⁻¹' R₁ ∪ range jm)) (R₁ ∪ π '' P))
    {c : relativeCohomology ℝ ↥(R₁ ∪ π '' P) ℝ (Subtype.val ⁻¹' R₁) q}
    (hc : HasPeriodsWithin P (pieceMap π P R₁ ⁻¹' (Subtype.val ⁻¹' R₁)) μ
      (relativeCohomology.map ℝ ℝ q (pieceMap π P R₁) (mapsTo_preimage _ _) c)) :
    HasPeriodsWithin Pᶜ (Subtype.val ⁻¹' (π ⁻¹' R₁ ∪ range jm))
      (Manifold.extDeriv (𝓡∂ (k + 1)) μ)
      (relativeCohomology.map ℝ ℝ (q + 1) (π.restrict Pᶜ) hm
        (relativeCohomology.connecting ℝ ℝ (R₁ ∪ π '' P) (Subtype.val ⁻¹' R₁) q c)) := by
  classical
  have hnot : ∀ x, π x ∈ R₁ → x ∉ range jp ∪ range jm := fun x hx =>
    h.notMem_copies (hb hx)
  obtain ⟨-, -, ⟨hjp, -, -⟩, ⟨hjm, hjme, hjmd⟩, -, -, ⟨hπp, hπm, -, -⟩, hbd⟩ := h
  have hRb : π ⁻¹' R₁ ⊆ (𝓡∂ (k + 1)).boundary M' := fun x hx => hbd ▸ Or.inl (hb hx)
  have hvan := integralVanishesOn_tangentialZero hRb
  intro z hz hsm
  have hdisj : π ⁻¹' R₁ ∩ range jm = ∅ :=
    eq_empty_of_forall_notMem fun x hx => hnot x hx.1 (Or.inr hx.2)
  have hbU : sbdry M' q (push (inclusion Pᶜ) (q + 1) z) ∈
      chainsIn (π ⁻¹' R₁ ∪ range jm) q := by
    rw [← push_sbdry]
    exact push_mem_chainsIn (mapsTo_preimage (inclusion Pᶜ) _)
      (symm_mem_relativeCycles_iff.1 hz)
  obtain ⟨bT, bZ, hbT, hbZ, hbsum, hTsub, hZsub, hbZc⟩ := exists_add_eq_sbdry
    (hR₁.preimage π.continuous) (isCompact_range hjm.continuous).isClosed hdisj hbU
  have hbs := sbdry_mem_smoothChains hsm
  -- the part in the copy comes from a smooth cycle of the hypersurface
  obtain ⟨v, hvs, hv⟩ := exists_smoothChains_push_eq (j := ⟨jm, hjm.continuous⟩) hjm hjme
    (fun y => hbd.symm.subset (.inr (.inr ⟨y, rfl⟩))) hjmd hbZ fun σ hσ => hbs (hZsub hσ)
  let Jp : C(Y, ↥P) := ⟨fun y => ⟨jp y, hjP ⟨y, rfl⟩⟩, hjp.continuous.subtype_mk _⟩
  have hwc : IsRelCycle (pieceMap π P R₁ ⁻¹' (Subtype.val ⁻¹' R₁)) q (push Jp q v) := by
    cases q with
    | zero => exact trivial
    | succ q =>
      have hz0 : sbdry M' q bZ = 0 := support_eq_empty.1 (Finset.eq_empty_of_forall_notMem
        fun σ hσ => (hbZc hσ ⟨stdSimplex.vertex 0, rfl⟩ : _))
      have hv0 : sbdry Y q v = 0 := push_injective (φ := ⟨jm, hjm.continuous⟩) hjme.injective (by
        rw [push_sbdry, hv, hz0, map_zero])
      show sbdry ↥P q (push Jp (q + 1) v) ∈ chainsIn _ q
      rw [← push_sbdry, hv0, map_zero]
      exact Submodule.zero_mem _
  have hws : push (inclusion P) q (push Jp q v) = push ⟨jp, hjp.continuous⟩ q v := by
    rw [push_push]
    rfl
  have hwsm : push (inclusion P) q (push Jp q v) ∈ smoothChains (𝓡∂ (k + 1)) M' q := by
    rw [hws]
    intro σ hσ
    obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 (mapDomain_support hσ)
    exact (SmoothSimplex.map hjp (⟨τ, hvs hτ⟩ : SmoothSimplex (𝓡 k) Y q)).2
  -- the part over `R₁` contributes nothing
  have hμT : schainIntegral (𝓡∂ (k + 1)) μ bT = 0 :=
    hvan q univ isOpen_univ μ hμ bT ⟨fun σ hσ => hbs (hTsub hσ), by rwa [univ_inter]⟩
  have hright : schainIntegral (𝓡∂ (k + 1)) (Manifold.extDeriv (𝓡∂ (k + 1)) μ)
      (push (inclusion Pᶜ) (q + 1) z) =
        schainIntegral (𝓡∂ (k + 1)) μ (push (inclusion P) q (push Jp q v)) := by
    rw [schainIntegral_extDeriv isOpen_univ hμ hsm fun _ _ => subset_univ _, ← hbsum, map_add,
      hμT, zero_add, hws, ← hv, schainIntegral_push hjm μ hvs, schainIntegral_push hjp μ hvs, heq]
  rw [hright, ← hc _ (symm_mem_relativeCycles_iff.2 hwc) hwsm]
  have hπT : push π q bT ∈ chainsIn R₁ q := push_mem_chainsIn (mapsTo_preimage π R₁) hbT
  refine evalChain_map_connecting hm (mapsTo_preimage _ _) c hz
    (symm_mem_relativeCycles_iff.2 hwc) (r := chainRestrict (R₁ ∪ π '' P) q (push π q bT))
    (chainRestrict_mem_chainsIn hπT) ?_
  have e₁ : push (π.restrict Pᶜ) (q + 1) z = push π (q + 1) (push (inclusion Pᶜ) (q + 1) z) := by
    rw [push_push]
    rfl
  have e₂ : push (inclusion (R₁ ∪ π '' P)) q (chainRestrict (R₁ ∪ π '' P) q (push π q bT)) =
      push π q bT := by
    rw [push_chainRestrict, filter_eq_self_iff]
    exact fun σ hσ => (hπT (Finsupp.mem_support_iff.2 hσ)).trans subset_union_left
  rw [e₁, ← push_sbdry, ← hbsum, map_add, map_add, e₂, ← hv, push_push, push_push, push_push,
    add_comm (push π q bT)]
  exact congrArg (fun φ : C(Y, M) => push φ q v + push π q bT) (ContinuousMap.ext fun y =>
    (congrFun hπp y).trans (congrFun hπm y).symm)

end Manifold.IsCutAlong
