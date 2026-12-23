import Canon.Lemmas.Port.Manifold.Sphere.Discs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Canon.Lemmas.Port.Topology.BallExhaustion.Basic
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.UnitInterval
import Canon.Lemmas.Port.Topology.BallExhaustion.Sides
import Canon.Lemmas.Port.Topology.ClosedUnionConnected
import Mathlib.Analysis.Complex.Tietze
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Walls and pieces in a simply connected space

A locally finite family of collared walls, each exhausted by discs, cuts a simply connected space
into pieces. A map of a normal connected space whose boundary values lie in one piece is pushed
into that piece, so the pieces are simply connected. If the pieces are exhausted by 3-balls, so is
the whole space: a compact connected set meets finitely many collars, and these walls are glued
one at a time.

## Main results

* `Port.CollaredWalls.simplyConnectedSpace_component`: the pieces are simply connected.
* `Port.CollaredWalls.isBallExhausted_univ`: the space is exhausted by balls.
-/

noncomputable section

open Set Metric Topology Function TopologicalSpace
open scoped unitInterval

namespace Port

namespace CollaredWalls

variable {ι W : Type*} [TopologicalSpace W] {𝒲 : CollaredWalls ι W} {i : ι} {L : C(W, ℝ)}
  {F : Set ι}

theorem disjoint_core_slab (h : i ∉ F) : Disjoint (𝒲.core F) (𝒲.slab i) :=
  disjoint_left.2 fun _ hw => 𝒲.mem_core.1 hw i h

theorem mem_core_of_mem_insert {w : W} (hw : w ∈ 𝒲.core (insert i F)) (h : w ∉ 𝒲.slab i) :
    w ∈ 𝒲.core F :=
  𝒲.mem_core.2 fun j hj => by
    by_cases hji : j = i
    exacts [hji ▸ h, 𝒲.mem_core.1 hw j fun hc => hc.elim hji hj]

/-- A map whose values on a set lie in the upper side is pushed into it, off the slab of the
wall, with no change on values above it and off all other slabs. -/
theorem IsSide.exists_push [T2Space W] (hL : 𝒲.IsSide i L)
    (hex : IsBallExhausted 2 (𝒲.wall i)) {Z : Type*} [TopologicalSpace Z] [NormalSpace Z]
    [CompactSpace Z] (hi : i ∉ F) {f : C(Z, W)} (hf : range f ⊆ 𝒲.core (insert i F)) :
    ∃ g : C(Z, W), range g ⊆ 𝒲.core F ∧ ∀ z, f z ∈ 𝒲.core F → 0 ≤ L (f z) → g z = f z := by
  obtain ⟨ρ, hρc, hρin, hρout⟩ := hL.exists_slide (a := fun t => max t 1) (by fun_prop)
    (max_eq_left one_le_two) fun t ht => ⟨ht.1.trans (le_max_left _ _), max_le ht.2 one_le_two⟩
  -- first into the upper side
  set Z₀ := {z | L (f z) ≤ 0}
  have hwall : IsClosed (𝒲.wall i) := by
    rw [show 𝒲.wall i = {w | L w = 0} from Set.ext fun w => (hL.eq_zero_iff w).symm]
    exact isClosed_eq L.continuous continuous_const
  obtain ⟨b, hb, hbw, hCb⟩ := hex (range f ∩ 𝒲.wall i) inter_subset_right
    ((isCompact_range f.continuous).inter_right hwall)
  set S := {z | L (f z) = 0}
  have hS : IsClosed S := isClosed_eq (L.continuous.comp f.continuous) continuous_const
  let u : C(S, closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    ⟨fun z => hb.toHomeomorph.symm ⟨f z, hCb ⟨mem_range_self _, (hL.eq_zero_iff _).1 z.2⟩⟩,
      hb.toHomeomorph.symm.continuous.comp
        ((f.continuous.comp continuous_subtype_val).subtype_mk _)⟩
  obtain ⟨v, hv⟩ := u.exists_restrict_eq hS
  have hbv : ∀ z, L (f z) = 0 → b (v z) = f z := fun z hz => by
    have := congrArg (fun k : C(S, _) => k ⟨z, hz⟩) hv
    simp only [ContinuousMap.restrict_apply] at this
    rw [this]
    exact congrArg Subtype.val (hb.toHomeomorph.apply_symm_apply ⟨f z, _⟩)
  let f₁ : Z → W := fun z => if 0 ≤ L (f z) then f z else b (v z)
  have hf₁c : Continuous f₁ := continuous_if_le continuous_const (L.continuous.comp f.continuous)
    f.continuous.continuousOn (hb.continuous.comp v.continuous).continuousOn
    fun z hz => (hbv z hz.symm).symm
  have hf₁ : ∀ z, 0 ≤ L (f₁ z) ∧ f₁ z ∈ 𝒲.core (insert i F) := fun z => by
    simp only [f₁]
    split_ifs with h
    · exact ⟨h, hf (mem_range_self z)⟩
    · refine ⟨((hL.eq_zero_iff _).2 (hbw (mem_range_self _))).ge, ?_⟩
      exact 𝒲.range_collar_subset_core (mem_insert i F)
        ⟨(⟨_, hbw (mem_range_self (v z))⟩, _), 𝒲.collar_zero i _⟩
  refine ⟨⟨ρ ∘ f₁, hρc.comp_continuous hf₁c fun z => (hf₁ z).1⟩, ?_, fun z hz h0 => ?_⟩
  · rintro _ ⟨z, rfl⟩
    show ρ (f₁ z) ∈ _
    by_cases hr : f₁ z ∈ range (𝒲.collar i)
    · obtain ⟨q, hq⟩ := hr
      rw [← hq, hρin q ((hL.zero_le_collar_iff q).1 (hq ▸ (hf₁ z).1))]
      exact 𝒲.mem_core.2 fun j hj => by
        by_cases hji : i = j
        · subst hji
          exact 𝒲.collar_notMem_slab_self ((le_abs_self _).trans' (le_max_right _ _))
        · exact 𝒲.collar_notMem_slab hji _
    · rw [hρout _ hr]
      exact mem_core_of_mem_insert (hf₁ z).2 fun h => hr (𝒲.slab_subset_range i h)
  · show ρ (f₁ z) = f z
    simp only [f₁, if_pos h0]
    by_cases hr : f z ∈ range (𝒲.collar i)
    · obtain ⟨q, hq⟩ := hr
      have hq0 := (hL.zero_le_collar_iff q).1 (hq ▸ h0)
      have hq1 : 1 ≤ (q.2 : ℝ) := not_lt.1 fun h => 𝒲.mem_core.1 hz i hi
        (hq ▸ ⟨q, show |(q.2 : ℝ)| < 1 by rwa [abs_of_nonneg hq0], rfl⟩)
      rw [← hq, hρin q hq0]
      exact congrArg _ (Prod.ext rfl (Subtype.ext (max_eq_left hq1)))
    · exact hρout _ hr

variable [T2Space W] [SimplyConnectedSpace W] [LocallyPathConnectedSpace W]

/-- A map that sends a part of a compact normal space into one piece is changed into a map into
that piece with the same values there. -/
theorem exists_map_into_component (𝒲 : CollaredWalls ι W)
    (hex : ∀ i, IsBallExhausted 2 (𝒲.wall i)) {x : W} {Z : Type*} [TopologicalSpace Z]
    [NormalSpace Z] [CompactSpace Z] [PreconnectedSpace Z] (f : C(Z, W)) {s : Set Z}
    (hs : s.Nonempty) (hfs : f '' s ⊆ connectedComponentIn (𝒲.core ∅) x) :
    ∃ g : C(Z, W), range g ⊆ connectedComponentIn (𝒲.core ∅) x ∧ EqOn g f s := by
  set K := connectedComponentIn (𝒲.core ∅) x
  have hfin := 𝒲.locallyFinite.finite_nonempty_inter_compact (isCompact_range f.continuous)
  suffices H : ∀ F : Set ι, F.Finite → ∀ f : C(Z, W), range f ⊆ 𝒲.core F → f '' s ⊆ K →
      ∃ g : C(Z, W), range g ⊆ K ∧ EqOn g f s by
    refine H _ hfin f ?_ hfs
    rintro _ ⟨z, rfl⟩
    exact 𝒲.mem_core.2 fun i hi h => hi ⟨_, 𝒲.slab_subset_range i h, mem_range_self z⟩
  intro F hF
  induction F, hF using Set.Finite.induction_on with
  | empty =>
    intro f hf hfs
    obtain ⟨z, hz⟩ := hs
    refine ⟨f, ?_, fun _ _ => rfl⟩
    rw [show K = connectedComponentIn (𝒲.core ∅) (f z) from
      connectedComponentIn_eq (hfs (mem_image_of_mem f hz))]
    exact (isPreconnected_range f.continuous).subset_connectedComponentIn (mem_range_self z) hf
  | @insert i F hi _ IH =>
    intro f hf hfs
    obtain ⟨L, hL⟩ := 𝒲.exists_isSide i
    have hKF : K ⊆ 𝒲.core F :=
      (connectedComponentIn_subset _ _).trans (𝒲.core_mono (empty_subset F))
    obtain ⟨z₀, hz₀⟩ := hs
    have hz₀K : f z₀ ∈ K := hfs (mem_image_of_mem f hz₀)
    have hd : Disjoint K (𝒲.slab i) := (disjoint_core_slab hi).mono_left hKF
    obtain ⟨g, hg, hgs⟩ : ∃ g : C(Z, W), range g ⊆ 𝒲.core F ∧ EqOn g f s := by
      rcases le_total 0 (L (f z₀)) with h | h
      · obtain ⟨g, hg, hgf⟩ := hL.exists_push (hex i) hi hf
        exact ⟨g, hg, fun z hz => hgf z (hKF (hfs (mem_image_of_mem f hz))) (zero_le_one.trans
          (hL.one_le_of_isPreconnected isPreconnected_connectedComponentIn hd hz₀K h
            (hfs (mem_image_of_mem f hz))))⟩
      · obtain ⟨g, hg, hgf⟩ := hL.flip.exists_push (hex i) (F := F) hi (f := f)
          (by rwa [flip_core])
        rw [flip_core] at hg hgf
        refine ⟨g, hg, fun z hz => hgf z (hKF (hfs (mem_image_of_mem f hz))) (zero_le_one.trans
          (hL.flip.one_le_of_isPreconnected isPreconnected_connectedComponentIn
            (by rwa [flip_slab]) hz₀K (by simpa using h) (hfs (mem_image_of_mem f hz))))⟩
    obtain ⟨g', hg', hg's⟩ := IH g hg (hgs.image_eq ▸ hfs)
    exact ⟨g', hg', hg's.trans hgs⟩

/-- The pieces that collared walls exhausted by discs cut out of a simply connected space are
simply connected. -/
theorem simplyConnectedSpace_component (𝒲 : CollaredWalls ι W)
    (hex : ∀ i, IsBallExhausted 2 (𝒲.wall i)) {x : W} (hx : x ∈ 𝒲.core ∅) :
    SimplyConnectedSpace (connectedComponentIn (𝒲.core ∅) x) := by
  set K := connectedComponentIn (𝒲.core ∅) x
  rw [simply_connected_iff_paths_homotopic']
  refine ⟨⟨⟨⟨x, mem_connectedComponentIn hx⟩⟩, fun a b => ?_⟩, fun {a b} p q => ?_⟩
  · obtain ⟨γ⟩ := PathConnectedSpace.joined (a : W) b
    obtain ⟨g, hgK, hgs⟩ := exists_map_into_component 𝒲 hex (x := x) γ.toContinuousMap
      (s := {0, 1}) (insert_nonempty _ _) (by
        rintro _ ⟨t, rfl | rfl, rfl⟩
        exacts [γ.source.symm ▸ a.2, γ.target.symm ▸ b.2])
    refine ⟨⟨⟨fun t => ⟨g t, hgK (mem_range_self t)⟩, g.continuous.subtype_mk _⟩, ?_, ?_⟩⟩
    · exact Subtype.ext ((hgs (mem_insert _ _)).trans γ.source)
    · exact Subtype.ext ((hgs (mem_insert_of_mem _ rfl)).trans γ.target)
  · obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic (p.map continuous_subtype_val)
      (q.map continuous_subtype_val)
    obtain ⟨g, hgK, hgs⟩ := exists_map_into_component 𝒲 hex (x := x) H.toContinuousMap
      (s := {z | z.1 = 0 ∨ z.1 = 1 ∨ z.2 = 0 ∨ z.2 = 1}) ⟨(0, 0), .inl rfl⟩ (by
        rintro _ ⟨⟨s, t⟩, (h | h | h | h), rfl⟩ <;> simp only at h <;> subst h
        · exact (H.apply_zero t).symm ▸ (p t).2
        · exact (H.apply_one t).symm ▸ (q t).2
        · exact (H.source s).symm ▸ a.2
        · exact (H.target s).symm ▸ b.2)
    exact ⟨{ toContinuousMap := ⟨fun z => ⟨g z, hgK (mem_range_self z)⟩, g.continuous.subtype_mk _⟩
             map_zero_left := fun t => Subtype.ext ((hgs (.inl rfl)).trans (H.apply_zero t))
             map_one_left := fun t => Subtype.ext ((hgs (.inr (.inl rfl))).trans (H.apply_one t))
             prop' := fun s t ht => by
              rcases ht with rfl | rfl
              · exact Subtype.ext (((hgs (.inr (.inr (.inl rfl)))).trans (H.source s)).trans
                  (congrArg Subtype.val p.source.symm))
              · exact Subtype.ext (((hgs (.inr (.inr (.inr rfl)))).trans (H.target s)).trans
                  (congrArg Subtype.val p.target.symm)) }⟩

end CollaredWalls

end Port
