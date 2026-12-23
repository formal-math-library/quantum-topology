/-
The rho invariant through connected bounding manifolds with their fundamental groups.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Linking.LoopCocycle
import Canon.Lemmas.FurtherTheory.RhoInvariant.Filling
import Canon.Lemmas.FurtherTheory.RhoInvariant.OrdinarySignature
import Canon.Lemmas.Manifold.SignatureExistsUnique
import Canon.Lemmas.TopManifold.LocalConnectivity

/-!
# The rho invariant and bounding manifolds over a group

A closed connected 3-manifold `M` with `φ : π₁(M) → Γ` is the boundary over `Γ` of a compact
connected oriented 4-manifold `W` with `ψ : π₁(W) → Γ` if `ψ` restricts to `φ`.  The rho invariant
is then the `L²`-signature of `W` over `Γ` minus the signature of `W`.

## Main results

* `TopManifold.isRhoInvariant_iff_sub_signature`: the rho invariant in these terms.
-/

open AlgebraicTopology Set Topology
open TopManifold.IsEquivariantL2Signature TopManifold.IsRhoInvariant
open scoped Manifold ContDiff

noncomputable section

namespace TopManifold

/-- A retraction onto an open subspace that sends nothing else to the interior of the subspace
carries relative fundamental cycles to relative fundamental cycles. -/
theorem IsRhoInvariant.IsRelativeFundamentalCycle.push {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] {z : singularChain X 4} (hz : IsRelativeFundamentalCycle z) {j : C(Y, X)}
    {r : C(X, Y)} (hrj : r.comp j = ContinuousMap.id Y)
    (hr : ∀ x ∈ boundary 4 X, r x ∈ boundary 4 Y)
    (hj : ∀ y ∉ boundary 4 Y, j y ∉ boundary 4 X ∧ ∀ x, r x = y → x = j y) :
    IsRelativeFundamentalCycle (singularChainPush 4 r z) := by
  refine ⟨?_, fun y hy c hc => ?_⟩
  · rw [singularChainBoundary_singularChainPush]
    exact singularChainPush_mem_singularChainsIn 3 r hr hz.1
  · have hinj : ∀ y' ∈ ({y}ᶜ : Set Y), j y' ∈ ({j y}ᶜ : Set X) := fun y' hy' h => hy' <| by
      have := congrArg r h
      rwa [← ContinuousMap.comp_apply, ← ContinuousMap.comp_apply, hrj] at this
    obtain ⟨m, w, u, hu, hw⟩ := hz.2 (j y) (hj y hy).1 (singularChainPush 4 j c) (by
      rw [singularChainBoundary_singularChainPush]
      exact singularChainPush_mem_singularChainsIn 3 j hinj hc)
    refine ⟨m, singularChainPush 5 r w, singularChainPush 4 r u,
      singularChainPush_mem_singularChainsIn 4 r (S := {j y}ᶜ) (T := {y}ᶜ)
        (fun x hx h => hx ((hj y hy).2 x h)) hu, ?_⟩
    rw [singularChainBoundary_singularChainPush]
    show singularChainPush 4 r _ = _
    rw [hw, map_sub, map_sub, map_zsmul, ← singularChainPush_comp, hrj]
    refine congrArg (fun d => d - _ - _) ?_
    exact Finsupp.mapDomain_id

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {x : M}
  {Γ : Type} [Group Γ]

/-- The signature defect of a compact oriented 4-manifold over `Γ` is the rho invariant of its
boundary with the restricted homomorphism. -/
theorem isRhoInvariant_sub_signature {W : Type} [TopologicalSpace W] [CompactSpace W]
    (hW : IsTopologicalManifold 4 W) {i : C(M, W)} (hi : IsEmbedding i)
    (hr : range i = boundary 4 W) {ψ : FundamentalGroup W (i x) →* Γ} {zM : singularChain M 3}
    (hzM : Manifold.IsFundamentalCycle o zM) {z : singularChain W 4}
    (hz : IsRelativeFundamentalCycle z)
    (hd : singularChainBoundary W 4 z = singularChainPush 3 i zM) {a : singularCochain W Γ 1}
    (ha : IsGroupCocycle a) (hψ : InducesHom a (i x) ψ) {s : ℝ}
    (hs : IsEquivariantL2Signature a z s)
    {Q : QuadraticForm ℝ (relativeCohomology ℝ W ℝ (boundary 4 W) 2)}
    (hQ : ∀ α : relativeCocycles ℝ W ℝ (boundary 4 W) 2, Q (Submodule.Quotient.mk α) =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 α.1 α.1) z) :
    IsRhoInvariant o (ψ.comp (FundamentalGroup.map i x)) (s - (sigPos Q - sigNeg Q)) := by
  refine ⟨‹_›, W, inferInstance, i, zM, z, 0, a, hW, ‹_›, hi, hr, hzM, hz, zero_mem _, ?_, ha,
    fun γ => ?_, s, _, hs, FurtherTheory.Rho.isEquivariantL2Signature_unit hW rfl hz.1 hQ, rfl⟩
  · rw [map_zero, add_zero]
    exact hd
  · exact hψ (γ.map i.continuous)

variable {φ : FundamentalGroup M x →* Γ} {ρ : ℝ}

/-- **The rho invariant as a signature defect**: a real number is the rho invariant of `(M, φ)` if
and only if `(M, φ)` is the boundary of some `(W, ψ)`, for a compact connected oriented 4-manifold
`W` and `ψ : π₁(W) → Γ`, and the number is `σ⁽²⁾(W, ψ) - σ(W)`. -/
theorem isRhoInvariant_iff_sub_signature :
    IsRhoInvariant o φ ρ ↔
      ∃ (W : Type) (_ : TopologicalSpace W) (i : C(M, W)) (ψ : FundamentalGroup W (i x) →* Γ)
        (zM : singularChain M 3) (z : singularChain W 4) (a : singularCochain W Γ 1)
        (Q : QuadraticForm ℝ (relativeCohomology ℝ W ℝ (boundary 4 W) 2)) (s : ℝ),
        IsTopologicalManifold 4 W ∧ CompactSpace W ∧ ConnectedSpace W ∧
        IsEmbedding i ∧ range i = boundary 4 W ∧ ψ.comp (FundamentalGroup.map i x) = φ ∧
        Manifold.IsFundamentalCycle o zM ∧ IsRelativeFundamentalCycle z ∧
        singularChainBoundary W 4 z = singularChainPush 3 i zM ∧
        IsGroupCocycle a ∧ InducesHom a (i x) ψ ∧ IsEquivariantL2Signature a z s ∧
        (∀ α : relativeCocycles ℝ W ℝ (boundary 4 W) 2, Q (Submodule.Quotient.mk α) =
          Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 α.1 α.1) z) ∧
        ρ = s - (sigPos Q - sigNeg Q) := by
  constructor
  · intro h
    obtain ⟨-, -, -, -, zM, -, -, -, -, -, -, -, hzM, -⟩ := id h
    obtain ⟨V, _, i, a, _, _, hΓ, hV, _, hi, hr, ha, hx, -, hfill⟩ :=
      FurtherTheory.Rho.exists_filling h
    obtain ⟨z, hz, hd, -, -⟩ := hfill zM hzM
    have := hV.locallyPathConnectedSpace
    let U := connectedComponent (i x)
    have hU : IsClopen U := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
    have hiU : ∀ m, i m ∈ U := fun m =>
      (isPreconnected_range i.continuous).subset_connectedComponent (mem_range_self x)
        (mem_range_self m)
    let j : C(U, V) := ⟨Subtype.val, continuous_subtype_val⟩
    let i' : C(M, U) := ⟨codRestrict i U hiU, i.continuous.codRestrict hiU⟩
    classical
    let f : V → V := U.piecewise id fun _ => i x
    have hf : Continuous f := Continuous.piecewise (by simp [hU.frontier_eq]) continuous_id
      continuous_const
    have hf1 : ∀ v ∈ U, f v = v := fun v hv => piecewise_eq_of_mem _ _ _ hv
    have hf2 : ∀ v ∉ U, f v = i x := fun v hv => piecewise_eq_of_notMem _ _ _ hv
    have hfU : ∀ v, f v ∈ U := fun v => by
      by_cases hv : v ∈ U
      · rwa [hf1 v hv]
      · rw [hf2 v hv]
        exact hiU x
    let r : C(V, U) := ⟨codRestrict f U hfU, hf.codRestrict hfU⟩
    have hb : boundary 4 U = Subtype.val ⁻¹' boundary 4 V := boundary_subtype_of_isOpen hU.isOpen
    have hix : i x ∈ boundary 4 V := hr ▸ mem_range_self x
    have hW : IsTopologicalManifold 4 U :=
      hV.of_isOpenEmbedding hU.isOpen.isOpenEmbedding_subtypeVal
    have hc : CompactSpace U := isCompact_iff_compactSpace.1 hU.isClosed.isCompact
    have hrz : IsRelativeFundamentalCycle (singularChainPush 4 r z) := by
      refine hz.push (j := j) (ContinuousMap.ext fun u => Subtype.ext (hf1 u u.2)) (fun v hv => ?_)
        fun u hu => ⟨by rwa [hb] at hu, fun v hv => ?_⟩
      · rw [hb]
        show f v ∈ boundary 4 V
        by_cases h : v ∈ U
        · rwa [hf1 v h]
        · rwa [hf2 v h]
      · have hv' : f v = u := congrArg Subtype.val hv
        by_cases h : v ∈ U
        · rwa [hf1 v h] at hv'
        · rw [hf2 v h] at hv'
          rw [hb] at hu
          exact (hu (show (u : V) ∈ _ from hv' ▸ hix)).elim
    have hrd : singularChainBoundary U 4 (singularChainPush 4 r z) = singularChainPush 3 i' zM := by
      rw [singularChainBoundary_singularChainPush]
      show singularChainPush 3 r _ = _
      rw [hd, ← singularChainPush_comp]
      exact congrArg (fun g => singularChainPush 3 g zM)
        (ContinuousMap.ext fun m => Subtype.ext (hf1 _ (hiU m)))
    have ha' := FarTopology.Rho.isGroupCocycle_pullCochain ha j
    have hψ := FarTopology.Rank.Linking.inducesHom_cocycleHom ha' (i' x)
    obtain ⟨s, hs⟩ := FurtherTheory.Rho.exists_isEquivariantL2Signature hW hΓ ha' hrz.1
    obtain ⟨Q, hQ⟩ := Manifold.IntersectionForm.exists_quadraticForm_of_boundary_mem (m := 2) hrz.1
    have hi' : IsEmbedding i' := hi.codRestrict U hiU
    have hr' : range i' = boundary 4 U := by
      rw [hb, ← hr]
      ext u
      exact ⟨fun ⟨m, hm⟩ => ⟨m, congrArg Subtype.val hm⟩, fun ⟨m, hm⟩ => ⟨m, Subtype.ext hm⟩⟩
    have hφ : (FarTopology.Rank.Linking.cocycleHom ha' (i' x)).comp (FundamentalGroup.map i' x) =
        φ := by
      ext g
      obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g)
      exact inv_injective ((hψ (γ.map i'.continuous)).symm.trans (hx γ))
    refine ⟨U, inferInstance, i', _, zM, _, _, Q, s, hW, hc,
      isConnected_iff_connectedSpace.1 isConnected_connectedComponent, hi', hr', hφ, hzM, hrz, hrd,
      ha', hψ, hs, hQ, ?_⟩
    refine FurtherTheory.Rho.isRhoInvariant_unique h ?_
    rw [← hφ]
    exact isRhoInvariant_sub_signature hW hi' hr' hzM hrz hrd ha' hψ hs hQ
  · rintro ⟨W, _, i, ψ, zM, z, a, Q, s, hW, _, -, hi, hr, rfl, hzM, hz, hd, ha, hψ, hs, hQ, rfl⟩
    exact isRhoInvariant_sub_signature hW hi hr hzM hz hd ha hψ hs hQ

end TopManifold

end
