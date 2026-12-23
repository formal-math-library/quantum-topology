/-
The manifold glued from three pieces round a corner.
-/
import Canon.Lemmas.Trisection.Proofs.Existence.Glue

/-!
# The manifold glued from three pieces round a corner

## Main definition

* `Trisection.CornerSystem.IsGluing`: an oriented 4-manifold is glued from the three pieces.

## Main result

* `Trisection.CornerSystem.exists_isGluing`: there is such a manifold.
-/

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Real

noncomputable section

namespace Trisection.CornerSystem

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev o₂ := Manifold.Orientation.euclidean 2

variable {S : Type} [TopologicalSpace S] [ChartedSpace E2 S] [IsManifold (𝓡 2) ∞ S]
  {oS : Manifold.Orientation (𝓡 2) S}

/-- The manifold `X` is glued from the three pieces by the maps `F`, and `Φ` is the opened
thickened surface. -/
structure IsGluing (G : CornerSystem oS) (X : Manifold.OrientedManifold.{0} (𝓡 4))
    (F : Fin 3 → E4 → X.carrier) (Φ : S × E2 → X.carrier) : Prop where
  /-- The opened thickened surface is embedded. -/
  injective : Injective Φ
  /-- The opened thickened surface is smooth. -/
  isLocalDiffeomorph : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) (𝓡 4) ∞ Φ
  /-- The opened thickened surface is positive. -/
  preserves : (oS.prod o₂).Preserves X.orientation Φ
  /-- The pieces are smooth outside the corner. -/
  isLocalDiffeomorphAt : ∀ c, ∀ q ∈ G.U c, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ (F c) q
  /-- The pieces are put in continuously. -/
  continuousOn : ∀ c, ContinuousOn (F c) (G.P c)
  /-- The pieces cover the manifold. -/
  iUnion_eq : ⋃ c, F c '' G.P c = univ
  /-- Near the surface the pieces are opened to sectors. -/
  map_E : ∀ c x v, v ∈ slit ∨ v = 0 → F c (G.E c (x, v)) = Φ (x, fan c v)
  /-- Two points have one place exactly when they are glued. -/
  eq_iff : ∀ c c', ∀ q ∈ G.P c, ∀ q' ∈ G.P c', F c q = F c' q' ↔ G.Glued (c, q) (c', q')

variable {G : CornerSystem oS}

/-- A point of a piece is outside the corner or on the surface. -/
theorem mem_U_or {c : Fin 3} {q : E4} (hq : q ∈ G.P c) : q ∈ G.U c ∨ ∃ x, G.E c (x, 0) = q := by
  by_cases h : q ∈ interior (G.P c)
  · exact .inl (.inl (.inl h))
  · obtain (h1 | h1) | h1 := G.frontier_subset c ⟨subset_closure hq, h⟩
    · exact .inl (.inl (.inr h1))
    · exact .inl (.inr h1)
    · exact .inr h1

/-- Every class is one of a point of the parts which are glued. -/
theorem exists_partName_eq {c : Fin 3} {q : E4} (hq : q ∈ G.P c) :
    ∃ i, ∃ a ∈ G.part i, G.partName i a = G.name c q := by
  obtain h | ⟨x, rfl⟩ := mem_U_or hq
  · exact ⟨some c, q, h, rfl⟩
  · refine ⟨none, G.E 0 (x, 0), mem_range_self _, (partName_none _).trans ?_⟩
    conv_lhs => rw [← fan_zero c, tube_fan (.inr rfl)]

/-- Every class is one of a point of the three pieces. -/
theorem exists_name_eq (i : Option (Fin 3)) {a : E4} (ha : a ∈ G.part i) :
    ∃ c, ∃ q ∈ G.P c, G.name c q = G.partName i a := by
  obtain _ | c := i
  · obtain ⟨⟨x, w⟩, rfl⟩ := ha
    obtain ⟨c, v, hv, rfl⟩ := exists_fan_eq w
    exact ⟨c, G.E c (x, v), (G.E_mem ..).2 hv,
      ((partName_none _).trans (tube_fan (mem_slit_or_eq_zero hv))).symm⟩
  · by_cases h : a ∈ G.P c
    · exact ⟨c, a, h, rfl⟩
    obtain (h1 | h1) | h1 := ha
    · exact absurd (interior_subset h1) h
    · obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, (sub_add_cancel c 1).symm⟩
      rw [← G.image_eq] at h1
      obtain ⟨z, hz, rfl⟩ := h1
      rw [G.mem_iff d z hz, not_not] at h
      exact ⟨d, z, interior_subset h, name_eq.2 (.inr (.inl ⟨hz, rfl⟩))⟩
    · exact ⟨c + 1, G.f c a, (G.mem_iff c a h1).2 fun h2 => h (interior_subset h2),
        name_eq.2 (.inr (.inr (.inl ⟨h1, rfl⟩)))⟩

/-- **The glued manifold.** -/
theorem exists_isGluing [CompactSpace S] [T2Space S] [Nonempty S] (G : CornerSystem oS) :
    ∃ X F Φ, G.IsGluing X F Φ := by
  obtain ⟨X, tX, hX, cX, mX, oX, p, h1, h2, h3⟩ := Manifold.exists_openPartGluing
    (Manifold.Orientation.euclidean 4) (U := G.part) (j := G.partName)
    ⟨none, range_nonempty _⟩ injOn_partName (fun i k hik x hx y hy => isPartChange hik hx hy)
    (fun i k hik x hx y hy => eventually_partName_ne hik hx hy)
  let F (c : Fin 3) (q : E4) : X := p (G.name c q)
  let Φ (a : S × E2) : X := p (G.tube a)
  have hΦ : Φ = (fun a => p (G.partName none a)) ∘ G.E 0 :=
    funext fun a => congrArg p (partName_none a).symm
  have hl (a : S × E2) : IsLocalDiffeomorphAt ((𝓡 2).prod (𝓡 2)) (𝓡 4) ∞ Φ a :=
    hΦ ▸ IsLocalDiffeomorphAt.comp (𝓡 4) X (G.isLocalDiffeomorph 0 a)
      (h3 none _ (mem_range_self a)).1
  have hE (c : Fin 3) (x : S) (v : E2) (hv : v ∈ slit ∨ v = 0) :
      F c (G.E c (x, v)) = Φ (x, fan c v) := congrArg p (tube_fan hv).symm
  have hF (c : Fin 3) (q : E4) (hq : q ∈ G.U c) : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ (F c) q :=
    (h3 (some c) q hq).1
  have hc (c : Fin 3) : ContinuousOn (F c) (G.P c) := by
    intro q hq
    obtain h | ⟨x, rfl⟩ := mem_U_or hq
    · exact (hF c q h).contMDiffAt.continuousAt.continuousWithinAt
    · have h4 : ContinuousAt (fun a : S × E2 => Φ (a.1, fan c a.2)) (x, 0) :=
        ContinuousAt.comp (x := (x, 0)) (g := Φ) (f := fun a : S × E2 => (a.1, fan c a.2))
          (hl _).contMDiffAt.continuousAt (continuousAt_fst.prodMk <|
            ContinuousAt.comp (x := (x, 0)) (g := fan c) (continuousAt_fan c le_rfl)
              continuousAt_snd)
      rw [ContinuousWithinAt, ← (isOpenEmbedding_E c).map_nhdsWithin_preimage_eq, tendsto_map'_iff]
      exact h4.continuousWithinAt.congr
        (fun a ha => hE c a.1 a.2 (mem_slit_or_eq_zero ((G.E_mem ..).1 ha))) (hE c x 0 (.inr rfl))
  have hu : ⋃ c, F c '' G.P c = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨i, a, ha, rfl⟩ := h1 x
    obtain ⟨c, q, hq, h4⟩ := exists_name_eq i ha
    exact mem_iUnion.2 ⟨c, q, hq, congrArg p h4⟩
  have hX' : CompactSpace X :=
    ⟨hu ▸ isCompact_iUnion fun c => (G.isCompact c).image_of_continuousOn (hc c)⟩
  have : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact E4 X
  refine ⟨{ carrier := X, orientation := oX }, F, Φ, ⟨?_, hl, ?_, hF, hc, hu, hE, ?_⟩⟩
  · intro a b hab
    have h4 := (h2 none none (G.E 0 a) (mem_range_self a) (G.E 0 b) (mem_range_self b)).1
    rw [partName_none, partName_none] at h4
    exact tube_injective (h4 hab)
  · intro a
    have h4 := h3 none _ (mem_range_self a)
    change (oS.prod o₂).PreservesAt oX Φ a
    rw [hΦ]
    exact h4.2.comp (G.preserves 0 a) (h4.1.mdifferentiableAt (by simp))
      ((G.isLocalDiffeomorph 0 a).mdifferentiableAt (by simp))
  · intro c c' q hq q' hq'
    obtain ⟨i, a, ha, h4⟩ := exists_partName_eq hq
    obtain ⟨k, b, hb, h5⟩ := exists_partName_eq hq'
    have h6 := h2 i k a ha b hb
    rw [h4, h5, name_eq] at h6
    exact h6

end Trisection.CornerSystem
