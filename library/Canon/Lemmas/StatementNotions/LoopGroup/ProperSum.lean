/-
Equivariant proper maps to the connections, and sums of loop group spaces.
-/
import Canon.Geometry.Manifold.LoopGroup.Correspondence
import Canon.Lemmas.Geometry.Manifold.LoopGroup.CorrespondenceQuotient
import Canon.Lemmas.Geometry.Manifold.LoopGroup.IntrinsicAction
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Proper moment maps on sums

A compact set of connections meets every orbit of the based loops.  A space with a proper
equivariant map to the connections therefore has a compact quotient, and a disjoint sum of loop
group spaces has a proper moment map exactly when each has one and finitely many are nonempty.

## Main results

* `StatementNotions.LoopGroup.compactSpace_holonomyQuotient`.
* `StatementNotions.LoopGroup.properSMul_basedSubgroup`.
* `StatementNotions.LoopGroup.isProperMap_sigma_momentMap_iff`.
-/

noncomputable section

open Set Function LieGroup Filter Topology
open scoped Manifold ContDiff

universe v

namespace StatementNotions.LoopGroup

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] [CompactSpace G]
  [T2Space G] [ConnectedSpace G] {s : ℝ} [Fact (1 / 2 < s)]

/-- A compact set of connections meets every orbit of the based loops. -/
theorem exists_isCompact_forall_exists_gaugeAction_mem :
    ∃ C : Set (LoopConnection E s), IsCompact C ∧ ∀ a : LoopConnection E s,
      ∃ γ ∈ SobolevLoop.basedSubgroup E G s, γ.gaugeAction a ∈ C := by
  let := SobolevLoop.gaugeMulAction (E := E) (G := G) (s := s)
  obtain ⟨U, σ, g, hc⟩ := SobolevLoop.exists_gaugeCover (E := E) (G := G) (s := s)
  choose i hi using hc.exists_mem
  choose K hK hKi hKU using fun k : G => exists_compact_subset (hc.isOpen (i k)) (hi k)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun k => interior (K k))
    (fun k => isOpen_interior) fun k _ => mem_iUnion.2 ⟨k, hKi k⟩
  refine ⟨⋃ k ∈ t, σ (i k) '' K k, t.isCompact_biUnion fun k _ =>
    (hK k).image_of_continuousOn ((hc.contMDiffOn_section (i k)).continuousOn.mono (hKU k)),
    fun a => ?_⟩
  obtain ⟨k, hk, hak⟩ := mem_iUnion₂.1 (ht (mem_univ (loopHolonomy a 1 : G)))
  have haU := hKU k (interior_subset hak)
  refine ⟨(g (i k) a)⁻¹, inv_mem (hc.gauge_mem _ _ haU), mem_iUnion₂.2 ⟨k, hk, ?_⟩⟩
  exact ⟨_, interior_subset hak, (inv_smul_eq_iff.2 (hc.gauge_smul _ _ haU).symm).symm⟩

variable {N : Type v} [TopologicalSpace N] [MulAction (SobolevLoop E G s) N]
  {Ψ : N → LoopConnection E s}

/-- The quotient by the based loops of a space with a proper equivariant map to the connections
is compact. -/
theorem compactSpace_holonomyQuotient (hp : IsProperMap Ψ)
    (heq : ∀ (γ : SobolevLoop E G s) x, Ψ (γ • x) = γ.gaugeAction (Ψ x)) :
    CompactSpace (HolonomyQuotient E G s N) := by
  obtain ⟨C, hC, hmeet⟩ := exists_isCompact_forall_exists_gaugeAction_mem (E := E) (G := G) (s := s)
  refine ⟨?_⟩
  rw [show (univ : Set (HolonomyQuotient E G s N)) =
    (Quotient.mk _ : N → HolonomyQuotient E G s N) '' (Ψ ⁻¹' C) from
    (eq_univ_of_forall fun p => ?_).symm]
  · exact (hp.isCompact_preimage hC).image continuous_quotient_mk'
  induction p using Quotient.ind with
  | _ x =>
    obtain ⟨γ, hγ, hmem⟩ := hmeet (Ψ x)
    refine ⟨γ • x, ?_, Quotient.sound ⟨⟨γ, hγ⟩, rfl⟩⟩
    show Ψ (γ • x) ∈ C
    rwa [heq]

omit [TopologicalSpace N] in
/-- The based loops act freely on a space with an equivariant map to the connections. -/
theorem eq_one_of_smul_eq (heq : ∀ (γ : SobolevLoop E G s) x, Ψ (γ • x) = γ.gaugeAction (Ψ x))
    {γ : SobolevLoop E G s} (hγ : γ ∈ SobolevLoop.basedSubgroup E G s) {x : N}
    (hx : γ • x = x) : γ = 1 := by
  let := SobolevLoop.gaugeMulAction (E := E) (G := G) (s := s)
  obtain ⟨U, σ, g, hc⟩ := SobolevLoop.exists_gaugeCover (E := E) (G := G) (s := s)
  exact hc.eq_one_of_smul γ hγ (Ψ x) ((heq γ x).symm.trans (congrArg Ψ hx))

omit [ConnectedSpace G] in
/-- The based loops act properly on a space with a continuous equivariant map to the
connections. -/
theorem properSMul_basedSubgroup [T2Space N]
    (hact : Continuous fun p : SobolevLoop E G s × N => p.1 • p.2) (hΨ : Continuous Ψ)
    (heq : ∀ (γ : SobolevLoop E G s) x, Ψ (γ • x) = γ.gaugeAction (Ψ x)) :
    ProperSMul (SobolevLoop.basedSubgroup E G s) N := by
  let := SobolevLoop.gaugeMulAction (E := E) (G := G) (s := s)
  exact ⟨isProperMap_smul_of_equivariant
    (fun (u : SobolevLoop.basedSubgroup E G s) z => (u : SobolevLoop E G s) • z)
    (fun (u : SobolevLoop.basedSubgroup E G s) a => (u : SobolevLoop E G s) • a) Ψ
    (hact.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)) hΨ
    (fun u z => heq u z) SobolevLoop.isProperMap_gaugeAction⟩

variable {ι : Type*} {m : OrthogonalStructure 𝓘(ℝ, E) G}

omit [ConnectedSpace G] in
/-- The loops act continuously on a sum of loop group spaces. -/
theorem continuous_smul_sigma (N : ι → HamiltonianLoopSpace.{v} m s) :
    Continuous fun p : SobolevLoop E G s × Σ j, (N j).carrier =>
      (⟨p.2.1, p.1 • p.2.2⟩ : Σ j, (N j).carrier) := by
  refine continuous_iff_continuousAt.2 ?_
  rintro ⟨γ, j, x⟩
  have := (N j).isHamiltonian.contMDiffSMul
  have hoe : IsOpenEmbedding fun q : SobolevLoop E G s × (N j).carrier =>
      ((q.1, ⟨j, q.2⟩) : SobolevLoop E G s × Σ j, (N j).carrier) :=
    IsOpenEmbedding.id.prodMap IsOpenEmbedding.sigmaMk
  refine (hoe.continuousAt_iff (x := (γ, x))).1 ?_
  exact (continuous_sigmaMk.comp (ContMDiffSMul.contMDiff_smul (I := 𝓘(ℝ, LoopAlgebra E s))
    (I' := 𝓘(ℝ, (N j).Model)) (n := ∞)).continuous).continuousAt

/-- A sum of loop group spaces has a proper moment map exactly when each summand has one and
finitely many are nonempty. -/
theorem isProperMap_sigma_momentMap_iff (N : ι → HamiltonianLoopSpace.{v} m s) :
    IsProperMap (fun p : Σ j, (N j).carrier => (N p.1).momentMap p.2) ↔
      (∀ j, IsProperMap (N j).momentMap) ∧ {j | Nonempty (N j).carrier}.Finite := by
  refine ⟨fun hp => ⟨fun j => hp.comp IsClosedEmbedding.sigmaMk.isProperMap, ?_⟩,
    fun ⟨hp, hfin⟩ => ?_⟩
  · obtain ⟨C, hC, hmeet⟩ :=
      exists_isCompact_forall_exists_gaugeAction_mem (E := E) (G := G) (s := s)
    let R : ι → Set (Σ j, (N j).carrier) := fun j => range (@Sigma.mk ι (fun i => (N i).carrier) j)
    obtain ⟨t, ht⟩ := (hp.isCompact_preimage hC).elim_finite_subcover R
      (fun j => isOpen_range_sigmaMk) fun p _ => mem_iUnion.2 ⟨p.1, p.2, Sigma.eta p⟩
    refine t.finite_toSet.subset fun j ⟨x⟩ => ?_
    obtain ⟨γ, -, hmem⟩ := hmeet ((N j).momentMap x)
    have hx : (⟨j, γ • x⟩ : Σ j, (N j).carrier) ∈
        (fun p : Σ j, (N j).carrier => (N p.1).momentMap p.2) ⁻¹' C := by
      show (N j).momentMap (γ • x) ∈ C
      rwa [(N j).isHamiltonian.momentMap_smul]
    obtain ⟨k, hk, y, hy⟩ := mem_iUnion₂.1 (ht hx)
    obtain rfl : k = j := congrArg Sigma.fst hy
    exact hk
  · refine isProperMap_iff_ultrafilter.2 ⟨continuous_sigma fun j =>
      (N j).isHamiltonian.contMDiff_momentMap.continuous, fun {𝒰 y} hy => ?_⟩
    let R : ι → Set (Σ j, (N j).carrier) := fun j => range (@Sigma.mk ι (fun i => (N i).carrier) j)
    have hR : (⋃ j ∈ {j | Nonempty (N j).carrier}, R j) ∈ 𝒰 :=
      mem_of_superset univ_mem fun p _ => mem_iUnion₂.2 ⟨p.1, ⟨p.2⟩, p.2, Sigma.eta p⟩
    obtain ⟨j, -, hj⟩ := (Ultrafilter.finite_biUnion_mem_iff hfin).1 hR
    let 𝒱 := 𝒰.comap sigma_mk_injective hj
    have h𝒱 : Ultrafilter.map (@Sigma.mk ι (fun i => (N i).carrier) j) 𝒱 = 𝒰 :=
      Ultrafilter.coe_injective (Filter.map_comap_of_mem hj)
    obtain ⟨x, hx, hle⟩ := (isProperMap_iff_ultrafilter.1 (hp j)).2 (𝒰 := 𝒱) (y := y)
      (hy.comp (map_le_iff_le_comap.2 le_rfl))
    refine ⟨⟨j, x⟩, hx, ?_⟩
    rw [← h𝒱]
    exact (Filter.map_mono hle).trans continuous_sigmaMk.continuousAt

end StatementNotions.LoopGroup

end
