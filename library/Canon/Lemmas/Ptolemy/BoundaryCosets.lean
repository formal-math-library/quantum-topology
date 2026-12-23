/-
The cosets of a decoration at boundary points of the universal cover.
-/
import Canon.Lemmas.Ptolemy.CuspCosets
import Canon.Lemmas.TopManifold.Double

/-!
# The cosets of a decoration at the boundary of the cover

At a boundary point of the universal cover a decoration has at most one coset that the nearby
interior points near corners all have, because the interior is dense and the coset near a corner is
unique. At a boundary point next to a ball it is the coset of the ball's ideal point, whatever the
system of balls.

## Main results

* `Ptolemy.DecoratedRepresentation.IsBoundaryCoset`: the coset at a boundary point.
* `Ptolemy.DecoratedRepresentation.isBoundaryCoset_of_ball`: it is that of the ball beside it.
* `Ptolemy.DecoratedRepresentation.exists_boundaryCoset`: the cosets as one equivariant function,
  constant along boundary paths.
-/

noncomputable section

open Set Topology Filter CuspChains TetrahedralGluing
open scoped Manifold

universe u v w w'

namespace Ptolemy.DecoratedRepresentation

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [PathConnectedSpace M] [LocallyPathConnectedSpace M] {x₀ : M} {τ : Type v}
  {g : TetrahedralGluing τ} {h : g.space ≃ₜ BoundaryCollapse M}
  {hcone : BoundaryCollapse.conePoints M ⊆ h '' g.idealVertices} {n : ℕ}
  (d : DecoratedRepresentation g (g.complementMap h hcone) x₀ n)

/-- All interior points of the cover near `w` are near corners with the coset `c`. -/
def IsBoundaryCoset (w : UniversalCover M x₀)
    (c : Matrix.SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n) : Prop :=
  ∀ᶠ z in 𝓝[{z | z.proj ∉ (𝓡∂ 3).boundary M}] w, d.HasCoset z c

omit g h hcone n in
/-- The part over the interior is dense in the universal cover. -/
lemma neBot_nhdsWithin_interior (w : UniversalCover M x₀) :
    (𝓝[{z | z.proj ∉ (𝓡∂ 3).boundary M}] w).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, mem_closure_iff]
  intro U hU hw
  have hd : Dense ((𝓡∂ 3).boundary M)ᶜ := by
    rw [← TopManifold.boundary_eq_modelBoundary]
    exact TopManifold.dense_compl_boundary_of_forall_exists_chart fun x =>
      ⟨chartAt (EuclideanHalfSpace 3) x, mem_chart_source _ x⟩
  obtain ⟨_, ⟨z, hz, rfl⟩, hzB⟩ := hd.inter_open_nonempty _
    ((isCoveringMap_universalCover (x₀ := x₀)).isOpenMap U hU) ⟨_, w, hw, rfl⟩
  exact ⟨z, hz, hzB⟩

/-- **A boundary point has one coset at most.** -/
theorem IsBoundaryCoset.unique {d : DecoratedRepresentation g (g.complementMap h hcone) x₀ n}
    {w : UniversalCover M x₀} {c c' : Matrix.SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n}
    (hc : d.IsBoundaryCoset w c) (hc' : d.IsBoundaryCoset w c') : c = c' := by
  have := neBot_nhdsWithin_interior w
  obtain ⟨z, hz, hz'⟩ := (hc.and hc').exists
  exact hz.unique hz'

/-- Translation translates the coset. -/
theorem IsBoundaryCoset.smul {d : DecoratedRepresentation g (g.complementMap h hcone) x₀ n}
    {w : UniversalCover M x₀} {c : Matrix.SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n}
    (hc : d.IsBoundaryCoset w c) (p : FundamentalGroup M x₀) :
    d.IsBoundaryCoset (UniversalCover.loopTrans (MulOpposite.op p⁻¹) w) (d.rep p • c) := by
  let _ := UniversalCover.mulAction x₀
  have : ContinuousConstSMul (FundamentalGroup.Concat M x₀) (UniversalCover M x₀) :=
    ⟨continuous_loopTrans⟩
  let a : FundamentalGroup.Concat M x₀ := MulOpposite.op p⁻¹
  have ht : Tendsto (fun z : UniversalCover M x₀ => a⁻¹ • z)
      (𝓝[{z | z.proj ∉ (𝓡∂ 3).boundary M}] (a • w))
      (𝓝[{z | z.proj ∉ (𝓡∂ 3).boundary M}] w) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun z hz => hz⟩
    exact ((continuous_const_smul a⁻¹).tendsto' (a • w) w (inv_smul_smul a w)).mono_left
      nhdsWithin_le_nhds
  filter_upwards [ht.eventually hc] with z hz
  have hz' := hz.smul p
  rwa [show UniversalCover.loopTrans (MulOpposite.op p⁻¹) (a⁻¹ • z) = z from smul_inv_smul a z]
    at hz'

variable {H : Type w} {P : Type w'} [TopologicalSpace H] [MulAction (FundamentalGroup M x₀) H]
  [MulAction (FundamentalGroup M x₀) P] {S : BallSystem (FundamentalGroup M x₀) H P}
  {j : H → UniversalCover M x₀} {cone : P → BoundaryCollapse M}

/-- **Beside a ball the coset is that of its ideal point.** -/
theorem isBoundaryCoset_of_ball (hS : IsCollarSystem S j cone)
    {v : P → Matrix.SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n}
    (hv : ∀ q, ∀ᶠ z in deepFilter S j cone q, d.HasCoset (j z) (v q))
    {w : UniversalCover M x₀} {q : P} (hq : (Quot.mk _ w.proj : BoundaryCollapse M) = cone q)
    (hball : ∀ᶠ z in comap j (𝓝 w), z ∈ S.ball q) : d.IsBoundaryCoset w (v q) := by
  have hle : comap j (𝓝 w) ≤ deepFilter S j cone q := by
    refine le_inf (map_le_iff_le_comap.1 ?_) (le_principal_iff.2 hball)
    refine Tendsto.comp ?_ tendsto_comap (g := fun z : UniversalCover M x₀ =>
      (Quot.mk _ z.proj : BoundaryCollapse M))
    exact (continuous_quot_mk.comp
      (isCoveringMap_universalCover (x₀ := x₀)).continuous).tendsto' _ _ hq
  have h' : ∀ᶠ z in map j (comap j (𝓝 w)), d.HasCoset z (v q) := hle (hv q)
  rw [Filter.map_comap, hS.range_eq] at h'
  exact h'

/-- **A decoration gives an equivariant coset on the boundary of the cover**, constant along paths
in the boundary, once every boundary point is beside a ball. -/
theorem exists_boundaryCoset (hS : IsCollarSystem S j cone)
    (hside : ∀ w : UniversalCover M x₀, w.proj ∈ (𝓡∂ 3).boundary M →
      ∃ q, (Quot.mk _ w.proj : BoundaryCollapse M) = cone q ∧
        ∀ᶠ z in comap j (𝓝 w), z ∈ S.ball q) :
    ∃ D : UniversalCover M x₀ → Matrix.SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n,
      (∀ w, w.proj ∈ (𝓡∂ 3).boundary M → d.IsBoundaryCoset w (D w)) ∧
      (∀ (p : FundamentalGroup M x₀) w, w.proj ∈ (𝓡∂ 3).boundary M →
        D (UniversalCover.loopTrans (MulOpposite.op p⁻¹) w) = d.rep p • D w) ∧
      ∀ (a b : M) (γ : Path a b) (c : Path.Homotopic.Quotient x₀ a),
        range γ ⊆ (𝓡∂ 3).boundary M →
        D ⟨b, c.trans (Path.Homotopic.Quotient.mk γ)⟩ = D ⟨a, c⟩ := by
  obtain ⟨v, -, hv, -⟩ := d.exists_ballCoset hS
  have hex : ∀ w : UniversalCover M x₀, ∃ c, w.proj ∈ (𝓡∂ 3).boundary M → d.IsBoundaryCoset w c :=
    fun w => by
      by_cases hw : w.proj ∈ (𝓡∂ 3).boundary M
      · obtain ⟨q, hq, hb⟩ := hside w hw
        exact ⟨v q, fun _ => d.isBoundaryCoset_of_ball hS hv hq hb⟩
      · exact ⟨((1 : Matrix.SpecialLinearGroup (Fin n) ℂ) : _ ⧸ unipotentSubgroup n),
          fun h => absurd h hw⟩
  choose D hD using hex
  refine ⟨D, hD, fun p w hw =>
    (hD (UniversalCover.loopTrans (MulOpposite.op p⁻¹) w) hw).unique ((hD w hw).smul p), fun a b γ c hγ => ?_⟩
  have cov := isCoveringMap_universalCover (x₀ := x₀) (M := M)
  let w₀ : UniversalCover M x₀ := ⟨a, c⟩
  have h0 : (γ : C(unitInterval, M)) 0 = w₀.proj := γ.source
  set Γ := cov.liftPath γ w₀ h0
  have hp : ∀ s, (Γ s).proj = γ s := fun s => congrFun (cov.liftPath_lifts γ w₀ h0) s
  have hloc : IsLocallyConstant fun s => D (Γ s) := (IsLocallyConstant.iff_eventually_eq _).2
    fun s => by
      have hB : ∀ r, (Γ r).proj ∈ (𝓡∂ 3).boundary M := fun r => hp r ▸ hγ (mem_range_self r)
      filter_upwards [Γ.continuous.continuousAt.preimage_mem_nhds
        (eventually_nhds_nhdsWithin.2 (hD _ (hB s)))] with r hr
      exact (hD _ (hB r)).unique hr
  have h1 : Γ 1 = ⟨b, c.trans (Path.Homotopic.Quotient.mk γ)⟩ :=
    (cov.monodromy_mk_eq_of_lift γ ⟨⟨a, c⟩, rfl⟩ Γ.continuous hp
      (cov.liftPath_zero γ w₀ h0)).symm.trans (UniversalCover.monodromy_proj
        (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡∂ 3) M) c _)
  rw [← h1, hloc.apply_eq_of_preconnectedSpace 1 0, cov.liftPath_zero γ w₀ h0]

end Ptolemy.DecoratedRepresentation

end
