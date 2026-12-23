/-
Directions off a totally disconnected compact set of the sphere.
-/
import Canon.Lemmas.Jordan.Eilenberg
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Separation.Profinite

/-!
# The complement of a totally disconnected compact set of the sphere

A nowhere vanishing continuous function on a totally disconnected compact set has a continuous
logarithm, so by the criterion of Eilenberg such a set separates neither the plane nor, after a
stereographic projection, the sphere.

## Main results

* `LowDimensionalTopology.Polyhedron.isPreconnected_compl_of_isTotallyDisconnected`
* `LowDimensionalTopology.Polyhedron.isPreconnected_directions_compl`
-/

open Set Metric Topology ContinuousLog

noncomputable section

namespace LowDimensionalTopology.Polyhedron

/-- On a totally disconnected compact set every nowhere vanishing function has a logarithm. -/
theorem hasLogOn_of_isTotallyDisconnected {X : Type*} [TopologicalSpace X] [T2Space X] {K : Set X}
    (hK : IsCompact K) (hd : IsTotallyDisconnected K) {f : X → ℂ} (hf : ContinuousOn f K)
    (h0 : ∀ x ∈ K, f x ≠ 0) : HasLogOn f K := by
  classical
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have : TotallyDisconnectedSpace K := totallyDisconnectedSpace_subtype_iff.2 hd
  have hg : Continuous fun x : K => f x := continuousOn_iff_continuous_domRestrict.1 hf
  have hU : ∀ x : K, ∃ U : Set K, IsClopen U ∧ x ∈ U ∧ ∀ y ∈ U, f y / f x ∈ Complex.slitPlane :=
    fun x => compact_exists_isClopen_in_isOpen (Complex.isOpen_slitPlane.preimage (hg.div_const _))
      (by
        show f x / f x ∈ Complex.slitPlane
        rw [div_self (h0 x x.2)]
        exact Complex.one_mem_slitPlane)
  choose U hUc hxU hUs using hU
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U (fun x => (hUc x).2)
    fun x _ => mem_iUnion.2 ⟨x, hxU x⟩
  have hmem : ∀ y, ∃ i : Fin t.toList.length, y ∈ U (t.toList.get i) := fun y => by
    obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 (ht (mem_univ y))
    obtain ⟨i, hi⟩ := List.get_of_mem (Finset.mem_toList.2 hx)
    exact ⟨i, by rwa [hi]⟩
  let idx : K → Fin t.toList.length := fun y => Fin.find _ (hmem y)
  have hidx : IsLocallyConstant idx := by
    refine IsLocallyConstant.iff_exists_open _ |>.2 fun y => ?_
    refine ⟨U (t.toList.get (idx y)) ∩ ⋂ i ∈ Finset.univ.filter (· < idx y), (U (t.toList.get i))ᶜ,
      (hUc _).2.inter (isOpen_biInter_finset fun i _ => (hUc _).1.isOpen_compl),
      ⟨Fin.find_spec (hmem y), mem_iInter₂.2 fun i hi =>
        Fin.find_min (hmem y) (Finset.mem_filter.1 hi).2⟩, fun z hz => ?_⟩
    refine (Fin.find_eq_iff (hmem z)).2 ⟨hz.1, fun i hi => ?_⟩
    exact mem_iInter₂.1 hz.2 i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)
  let c : K → ℂ := fun y => f (t.toList.get (idx y) : X)
  have hc : IsLocallyConstant c := hidx.comp fun i => f (t.toList.get i : X)
  have hc0 : ∀ y, c y ≠ 0 := fun y => h0 _ (Subtype.coe_prop _)
  let ψ : K → ℂ := fun y => Complex.log (f y / c y) + Complex.log (c y)
  have hψc : Continuous ψ :=
    ((hg.div₀ hc.continuous hc0).clog fun y => hUs _ y (Fin.find_spec (hmem y))).add
      (hc.comp Complex.log).continuous
  refine ⟨fun x => if h : x ∈ K then ψ ⟨x, h⟩ else 0, ?_, fun x hx => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine hψc.congr fun y => ?_
    simp
  · simp only [dif_pos hx, ψ]
    rw [Complex.exp_add, Complex.exp_log (hc0 _),
      Complex.exp_log (div_ne_zero (h0 x hx) (hc0 _)), div_mul_cancel₀ _ (hc0 _)]

/-- A totally disconnected compact set does not separate the plane. -/
theorem isPreconnected_compl_of_isTotallyDisconnected {K : Set ℂ} (hK : IsCompact K)
    (hd : IsTotallyDisconnected K) : IsPreconnected Kᶜ :=
  Jordan.isPreconnected_compl_of_forall_hasLogOn hK fun _ hf h0 =>
    hasLogOn_of_isTotallyDisconnected hK hd hf h0

/-- The vectors whose direction avoids a totally disconnected compact subset of the sphere form a
preconnected set. -/
theorem isPreconnected_directions_compl {L : Set (EuclideanSpace ℝ (Fin 3))} (hc : IsCompact L)
    (hd : IsTotallyDisconnected L) :
    IsPreconnected {u : EuclideanSpace ℝ (Fin 3) | u ≠ 0 ∧ ‖u‖⁻¹ • u ∉ L} := by
  classical
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  -- a pole off the set
  obtain ⟨N, hN, hNL⟩ : ∃ N ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, N ∉ L := by
    by_contra hcon
    push Not at hcon
    have hs := hd _ hcon (isPreconnected_sphere hrank 0 1)
    obtain ⟨x, hx⟩ := (isConnected_sphere hrank (0 : EuclideanSpace ℝ (Fin 3)) zero_le_one).nonempty
    have hneg : -x ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by simpa using hx
    have h2 : x = -x := hs hx hneg
    have h3 : ‖x‖ = 1 := by simpa using hx
    rw [eq_neg_iff_add_eq_zero, ← two_smul ℝ, smul_eq_zero] at h2
    rcases h2 with h2 | h2
    · norm_num at h2
    · simp [h2] at h3
  set S := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  set v : S := ⟨N, hN⟩
  let e := stereographic' 2 v
  have hesrc : e.source = {v}ᶜ := stereographic'_source v
  have hetgt : e.target = univ := stereographic'_target v
  let j : EuclideanSpace ℝ (Fin 2) ≃ₜ ℂ :=
    Complex.orthonormalBasisOneI.repr.symm.toHomeomorph
  let back : ℂ → S := fun z => e.symm (j.symm z)
  have hback : Continuous back := by
    refine Continuous.comp ?_ j.symm.continuous
    rw [continuous_iff_continuousAt]
    exact fun y => e.continuousAt_symm (hetgt ▸ mem_univ y)
  have hbinj : Function.Injective back := fun a b h => j.symm.injective
    (e.symm.injOn (by rw [e.symm_source, hetgt]; trivial) (by rw [e.symm_source, hetgt]; trivial) h)
  have hrange : range back = {v}ᶜ := by
    ext p
    constructor
    · rintro ⟨z, rfl⟩
      exact hesrc ▸ e.map_target (hetgt ▸ mem_univ _)
    · intro hp
      refine ⟨j (e p), ?_⟩
      simp only [back, j.symm_apply_apply]
      exact e.left_inv (hesrc ▸ hp)
  set L' : Set S := Subtype.val ⁻¹' L
  set K := back ⁻¹' L'
  have hL' : IsCompact L' := (hc.isClosed.preimage continuous_subtype_val).isCompact
  have hKc : IsCompact K := by
    have : K = j '' (e '' L') := by
      ext z
      constructor
      · intro hz
        refine ⟨e (back z), ⟨_, hz, rfl⟩, ?_⟩
        simp only [back, e.right_inv (hetgt ▸ mem_univ (j.symm z)), j.apply_symm_apply]
      · rintro ⟨y, ⟨p, hp, rfl⟩, rfl⟩
        have hps : p ∈ e.source := hesrc ▸ fun h : p = v => hNL (h ▸ hp : v.1 ∈ L)
        simpa [K, back, e.left_inv hps] using hp
    rw [this]
    refine (hL'.image_of_continuousOn (e.continuousOn.mono fun p hp => ?_)).image j.continuous
    exact hesrc ▸ fun h : p = v => hNL (h ▸ hp : v.1 ∈ L)
  have hKd : IsTotallyDisconnected K := fun t ht htc x hx y hy =>
    hbinj (Subtype.val_injective (hd _ (by rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ht hz)
      ((htc.image back hback.continuousOn).image _ continuous_subtype_val.continuousOn)
      ⟨_, ⟨x, hx, rfl⟩, rfl⟩ ⟨_, ⟨y, hy, rfl⟩, rfl⟩))
  have himg : IsPreconnected (back '' Kᶜ) :=
    (isPreconnected_compl_of_isTotallyDisconnected hKc hKd).image back hback.continuousOn
  have hsphere : IsPreconnected (L'ᶜ : Set S) := by
    refine himg.subset_closure ?_ fun p hp => ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact hz
    · by_cases hpv : p = v
      · subst hpv
        refine mem_closure_iff.2 fun o ho hvo => ?_
        have hS : PreconnectedSpace S :=
          isPreconnected_iff_preconnectedSpace.1 (isPreconnected_sphere hrank 0 1)
        obtain ⟨p, hpo, hpne⟩ : ∃ p ∈ o ∩ L'ᶜ, p ≠ v := by
          by_contra hcon
          push Not at hcon
          have hsing : ({v} : Set S) = o ∩ L'ᶜ :=
            Subset.antisymm (singleton_subset_iff.2 ⟨hvo, hp⟩) fun p hp => hcon p hp
          have hclopen : IsClopen ({v} : Set S) :=
            ⟨isClosed_singleton, hsing ▸ ho.inter hL'.isClosed.isOpen_compl⟩
          have huniv := hclopen.eq_univ (singleton_nonempty v)
          have hmem : (⟨-N, by simpa [S] using hN⟩ : S) ∈ ({v} : Set S) := huniv ▸ mem_univ _
          have h2 : -N = N := congrArg Subtype.val (mem_singleton_iff.1 hmem)
          have h3 : ‖N‖ = 1 := by simpa [S] using hN
          have h4 : (2 : ℝ) • N = 0 := by
            rw [two_smul]
            nth_rewrite 1 [← h2]
            exact neg_add_cancel N
          rcases smul_eq_zero.1 h4 with h4 | h4
          · norm_num at h4
          · simp [h4] at h3
        obtain ⟨z, rfl⟩ : p ∈ range back := hrange ▸ hpne
        exact ⟨back z, hpo.1, z, hpo.2, rfl⟩
      · obtain ⟨z, rfl⟩ : p ∈ range back := hrange ▸ hpv
        exact subset_closure ⟨z, hp, rfl⟩
  have heq : {u : EuclideanSpace ℝ (Fin 3) | u ≠ 0 ∧ ‖u‖⁻¹ • u ∉ L} =
      (fun q : S × ℝ => q.2 • (q.1 : EuclideanSpace ℝ (Fin 3))) '' (L'ᶜ ×ˢ Ioi 0) := by
    ext u
    constructor
    · rintro ⟨hu0, huL⟩
      refine ⟨(⟨‖u‖⁻¹ • u, by simp [S, norm_smul, hu0]⟩, ‖u‖), ⟨huL, norm_pos_iff.2 hu0⟩, ?_⟩
      simp [smul_smul, hu0]
    · rintro ⟨⟨p, r⟩, ⟨hp, hr⟩, rfl⟩
      have hp1 : ‖(p : EuclideanSpace ℝ (Fin 3))‖ = 1 := norm_eq_of_mem_sphere p
      have hr' : (0 : ℝ) < r := hr
      refine ⟨smul_ne_zero hr'.ne' (ne_zero_of_mem_unit_sphere p), ?_⟩
      rw [norm_smul, Real.norm_of_nonneg hr'.le, hp1, mul_one, smul_smul,
        inv_mul_cancel₀ hr'.ne', one_smul]
      exact hp
  rw [heq]
  exact (hsphere.prod isPreconnected_Ioi).image _ (by fun_prop)

end LowDimensionalTopology.Polyhedron
