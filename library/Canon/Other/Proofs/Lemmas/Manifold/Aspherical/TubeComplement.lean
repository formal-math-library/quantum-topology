import Canon.Other.Proofs.Knot.Sphere.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Aspherical.OfUniversalCover
import Canon.Other.Proofs.Lemmas.Topology.BallExhaustion.UniversalCover
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Asphericity of a knot complement from the balls in the covers of thin exteriors

A compact set of the complement of a tube's core misses a thinner tube. So if the preimage of the
exterior of each concentric tube in a universal cover is exhausted by balls, the complement is
universally covered by space and is aspherical.

## Main results

* `Canon.knot_complement_aspherical_of_isBallExhausted`
-/

noncomputable section

open Set Metric Topology

namespace Canon

/-- The complement of the core of a tube in a connected space is connected. -/
theorem isConnected_compl_tube_core {X : Type*} [TopologicalSpace X] [T2Space X]
    [PreconnectedSpace X] {f : Circle × ℂ → X} (hf : IsOpenEmbedding f) :
    IsConnected (range fun z => f (z, 0))ᶜ := by
  set K := range fun z => f (z, 0)
  have hK : IsOpen Kᶜ := (isCompact_range (hf.continuous.comp
    (continuous_id.prodMk continuous_const))).isClosed.isOpen_compl
  set P := f '' (univ ×ˢ {0}ᶜ) with hPdef
  have hP : IsConnected P := (isConnected_univ.prod
    (isConnected_compl_singleton_of_one_lt_rank (by simp) 0)).image f hf.continuous.continuousOn
  have hPK : P ⊆ Kᶜ := by
    rintro _ ⟨p, hp, rfl⟩ ⟨z, hz⟩
    exact hp.2 (congrArg Prod.snd (hf.injective hz)).symm
  have hrange : range f ∩ Kᶜ ⊆ P := by
    rintro _ ⟨⟨⟨z, w⟩, rfl⟩, hp⟩
    exact ⟨(z, w), ⟨mem_univ z, fun h : w = 0 => hp ⟨z, by rw [h]⟩⟩, rfl⟩
  refine ⟨hP.nonempty.mono hPK, fun U V hU hV hcov hUne hVne => ?_⟩
  by_contra hdis
  rw [not_nonempty_iff_eq_empty] at hdis
  wlog hPU : P ⊆ U generalizing U V
  · refine this V U hV hU (union_comm U V ▸ hcov) hVne hUne (inter_comm U V ▸ hdis) ?_
    have hd : Disjoint (U ∩ Kᶜ) (V ∩ Kᶜ) := Set.disjoint_left.2 fun x hx hx' =>
      (eq_empty_iff_forall_notMem.1 hdis) x ⟨hx.2, hx.1, hx'.1⟩
    rcases hP.isPreconnected.subset_or_subset (hU.inter hK) (hV.inter hK) hd
      (fun x hx => (hcov (hPK hx)).imp (fun h => ⟨h, hPK hx⟩) fun h => ⟨h, hPK hx⟩) with h | h
    · exact absurd (h.trans inter_subset_left) hPU
    · exact h.trans inter_subset_left
  have hV' : (V ∩ Kᶜ) ∩ range f = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx => ?_
    exact (eq_empty_iff_forall_notMem.1 hdis) x
      ⟨hx.1.2, hPU (hrange ⟨hx.2, hx.1.2⟩), hx.1.1⟩
  have hcov' : univ ⊆ (U ∩ Kᶜ ∪ range f) ∪ V ∩ Kᶜ := fun x _ => by
    by_cases hx : x ∈ Kᶜ
    · rcases hcov hx with h | h
      · exact Or.inl (Or.inl ⟨h, hx⟩)
      · exact Or.inr ⟨h, hx⟩
    · obtain ⟨z, rfl⟩ := not_not.1 hx
      exact Or.inl (Or.inr (mem_range_self _))
  obtain ⟨x, -, hx, hxV⟩ := isPreconnected_univ _ _ ((hU.inter hK).union hf.isOpen_range)
    (hV.inter hK) hcov'
    (hUne.mono fun x hx => ⟨mem_univ x, Or.inl ⟨hx.2, hx.1⟩⟩)
    (hVne.mono fun x hx => ⟨mem_univ x, hx.2, hx.1⟩)
  rcases hx with hx | hx
  · exact (eq_empty_iff_forall_notMem.1 hdis) x ⟨hxV.2, hx.1, hxV.1⟩
  · exact (eq_empty_iff_forall_notMem.1 hV') x ⟨hxV, hx⟩

/-- If in every universal cover of the complement of the core of a tube the preimage of the
exterior of each concentric tube is exhausted by balls, then the complement is universally
covered by space and is aspherical. -/
theorem knot_complement_aspherical_of_isBallExhausted {K : Set SphereThree}
    {f : Circle × ℂ → SphereThree} (hf : IsOpenEmbedding f) (hfK : (range fun z => f (z, 0)) = K)
    (h : ∀ r : ℝ, 0 < r → ∀ (W : Type) [TopologicalSpace W] (q : W → ↥Kᶜ),
      IsUniversalCover q →
        IsBallExhausted 3 (q ⁻¹' (Subtype.val ⁻¹' (f '' (univ ×ˢ ball (0 : ℂ) r))ᶜ))) :
    (∀ x : ↥Kᶜ, IsEilenbergMacLaneSpaceOne (FundamentalGroup ↥Kᶜ x) ↥Kᶜ) ∧
      ∃ p : EuclideanSpace ℝ (Fin 3) → ↥Kᶜ, IsUniversalCover p := by
  subst hfK
  set K := range fun z => f (z, 0)
  have hopen : IsOpen Kᶜ := (isCompact_range (hf.continuous.comp
    (continuous_id.prodMk continuous_const))).isClosed.isOpen_compl
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have : ConnectedSpace SphereThree := Subtype.connectedSpace
    (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  have : ConnectedSpace ↥Kᶜ := Subtype.connectedSpace (isConnected_compl_tube_core hf)
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) ↥Kᶜ :=
    inferInstanceAs (ChartedSpace _ (⟨Kᶜ, hopen⟩ : TopologicalSpace.Opens SphereThree))
  obtain ⟨p, hp⟩ := exists_isUniversalCover_of_forall_isBallExhausted (X := ↥Kᶜ) fun C hC => by
    have hcl : IsClosed (Subtype.val '' C) := (hC.image continuous_subtype_val).isClosed
    obtain ⟨u, v, -, hv, hu', hv', huv⟩ := generalized_tube_lemma (s := (univ : Set Circle))
      isCompact_univ (t := {(0 : ℂ)}) isCompact_singleton
      (hcl.isOpen_compl.preimage hf.continuous) fun p hp ⟨x, _, hx⟩ =>
        x.2 ⟨p.1, by rw [hx]; exact congrArg f (Prod.ext rfl hp.2.symm)⟩
    obtain ⟨r, hr, hrv⟩ := Metric.isOpen_iff.1 hv 0 (hv' rfl)
    refine ⟨_, ?_, h r hr⟩
    rintro x hx ⟨p, hp, hpx⟩
    exact huv ⟨hu' (mem_univ p.1), hrv hp.2⟩ ⟨x, hx, hpx.symm⟩
  exact ⟨hp.isEilenbergMacLaneSpaceOne, p, hp⟩

end Canon
