/-
The changes between three pieces glued round a corner.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Trisection.Proofs.Existence.Corner

/-!
# The changes between three pieces glued round a corner

The manifold glued from three pieces round a corner is covered by the thickened pieces outside the
corner and the thickened surface.  The changes between these parts are orientation preserving local
diffeomorphisms, and points which are not glued have neighbourhoods which are not.

## Main results

* `Trisection.CornerSystem.isPartChange`: the changes.
* `Trisection.CornerSystem.eventually_partName_ne`: the neighbourhoods.
-/

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Real

noncomputable section

namespace Trisection.CornerSystem

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {S : Type} [TopologicalSpace S] [ChartedSpace E2 S] [IsManifold (𝓡 2) ∞ S]
  {oS : Manifold.Orientation (𝓡 2) S} {G : CornerSystem oS}

/-- The opened thickened surface is not glued to itself. -/
theorem tube_injective : Injective G.tube := by
  have h1 (x x' : S) (w w' : E2) (hw : w ≠ 0) (h : G.tube (x, w) = G.tube (x', w')) :
      (x, w) = (x', w') := by
    obtain ⟨c, v, hv, rfl⟩ := exists_fan_eq w
    obtain hv | rfl := mem_slit_or_eq_zero hv
    · rw [tube_fan (.inl hv), name_eq_tube (E_mem_U.2 hv)] at h
      obtain ⟨v', -, h2, rfl⟩ := h
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (G.injective c h2)
      rfl
    · exact absurd (fan_zero c) hw
  rintro ⟨x, w⟩ ⟨x', w'⟩ h
  by_cases hw : w = 0
  · by_cases hw' : w' = 0
    · subst hw hw'
      rw [← fan_zero 0, tube_fan (.inr rfl), tube_fan (.inr rfl), name_eq] at h
      obtain h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨y, h, h'⟩ := h
      · exact G.injective 0 (Prod.ext_iff.1 h).2
      · exact absurd h notMem_K'
      · exact absurd h notMem_K'
      · obtain ⟨rfl, -⟩ := Prod.ext_iff.1 (G.injective 0 h)
        exact (G.injective 0 h').symm
    · exact (h1 x' x w' w hw' h.symm).symm
  · exact h1 x x' w w' hw h

/-- The part outside the corner is open. -/
theorem isOpen_U (c : Fin 3) : IsOpen (G.U c) :=
  (isOpen_interior.union (G.isOpen_K c)).union (G.isOpen_K' c)

variable (G) in
/-- The open subsets of `ℝ⁴` which are glued: the three thickened pieces outside the corner and the
thickened surface, which is put into `ℝ⁴` as it lies in the first piece. -/
def part : Option (Fin 3) → Opens E4
  | some c => ⟨G.U c, isOpen_U c⟩
  | none => ⟨range (G.E 0), (G.isLocalDiffeomorph 0).isOpen_range⟩

variable (G) in
/-- The classes of the points of the parts. -/
def partName : Option (Fin 3) → E4 → Quotient G.setoid
  | some c => G.name c
  | none => extend (G.E 0) G.tube (G.name 0)

/-- The classes of the points of the thickened surface. -/
theorem partName_none (a : S × E2) : G.partName none (G.E 0 a) = G.tube a :=
  (G.injective 0).extend_apply _ _ a

/-- A piece is not glued to itself outside the corner. -/
theorem name_eq_name {c : Fin 3} {q q' : E4} (hq : q ∈ G.U c) :
    G.name c q = G.name c q' ↔ q = q' := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  obtain h | ⟨-, h⟩ | ⟨-, h⟩ | ⟨x, h, -⟩ := name_eq.1 h
  · exact (Prod.ext_iff.1 h).2
  · exact absurd (Prod.ext_iff.1 h).1 (by simp)
  · exact absurd (Prod.ext_iff.1 h).1 (by simp)
  · have h1 : q = G.E c (x, 0) := h
    have h2 := E_mem_U.1 (h1 ▸ hq)
    simp [slit] at h2

/-- Outside the corner a piece is glued to the next one by the gluing map. -/
theorem name_eq_name_succ {c : Fin 3} {q q' : E4} (hq : q ∈ G.U c) :
    G.name c q = G.name (c + 1) q' ↔ q ∈ G.K' c ∧ q' = G.f c q := by
  constructor
  · intro h
    obtain h | ⟨h, h'⟩ | ⟨-, h⟩ | ⟨x, h, -⟩ := name_eq.1 h
    · exact absurd (Prod.ext_iff.1 h).1 (by simp)
    · exact ⟨h, (Prod.ext_iff.1 h').2⟩
    · have h1 : c = c + 1 + 1 := (Prod.ext_iff.1 h).1
      exact absurd h1 ((by decide : ∀ c : Fin 3, c ≠ c + 1 + 1) c)
    · have h1 : q = G.E c (x, 0) := h
      have h2 := E_mem_U.1 (h1 ▸ hq)
      simp [slit] at h2
  · rintro ⟨h, rfl⟩
    exact name_eq.2 (.inr (.inl ⟨h, rfl⟩))

/-- The points of a part have different classes. -/
theorem injOn_partName (i : Option (Fin 3)) : InjOn (G.partName i) (G.part i) := by
  obtain _ | c := i
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ h
    rw [partName_none, partName_none] at h
    rw [tube_injective h]
  · exact fun q hq q' _ h => (name_eq_name hq).1 h

private abbrev o₂ := Manifold.Orientation.euclidean 2
private abbrev o₄ := Manifold.Orientation.euclidean 4

/-- The change from a piece to the next one. -/
theorem isPartChange_succ {c : Fin 3} {q : E4} (hq : q ∈ G.K' c) :
    Manifold.IsPartChange o₄ (G.name c) (G.name (c + 1)) q (G.f c q) := by
  refine ⟨G.f c, rfl, G.isLocalDiffeomorphAt c q hq, G.preservesAt c q hq, ?_⟩
  filter_upwards [(G.isOpen_K' c).mem_nhds hq] with z hz
  exact (name_eq.2 (.inr (.inl ⟨hz, rfl⟩))).symm

/-- The thickened surface is open. -/
theorem isOpenEmbedding_E (c : Fin 3) : IsOpenEmbedding (G.E c) :=
  (G.isLocalDiffeomorph c).isLocalHomeomorph.isOpenEmbedding_of_injective (G.injective c)

/-- The change from a piece to the opened thickened surface. -/
theorem isPartChange_none {c : Fin 3} {x : S} {v : E2} (hv : v ∈ slit) :
    Manifold.IsPartChange o₄ (G.name c) (G.partName none) (G.E c (x, v)) (G.E 0 (x, fan c v)) := by
  let g : S × E2 → S × E2 := Prod.map id (fan c)
  have hg : IsLocalDiffeomorphAt ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) ∞ g (x, v) :=
    ((Diffeomorph.refl (𝓡 2) S ∞).isLocalDiffeomorph x).prodMap (isLocalDiffeomorphAt_fan c hv)
  have hg' : (oS.prod o₂).PreservesAt (oS.prod o₂) g (x, v) :=
    (oS.preservesAt_id x).prodMap (preservesAt_fan c hv) mdifferentiableAt_id
      ((isLocalDiffeomorphAt_fan c hv).mdifferentiableAt (by simp))
  let φ : E4 → E4 := extend (G.E c) (G.E 0 ∘ g) id
  have hφ : φ ∘ G.E c = G.E 0 ∘ g := funext ((G.injective c).extend_apply _ _)
  have h0 := G.isLocalDiffeomorph 0 (g (x, v))
  have hc := G.isLocalDiffeomorph c (x, v)
  have hl : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ φ (G.E c (x, v)) :=
    Manifold.isLocalDiffeomorphAt_of_comp_right hc (hφ ▸ IsLocalDiffeomorphAt.comp (𝓡 4) E4 hg h0)
  refine ⟨φ, congrFun hφ (x, v), hl, ?_, ?_⟩
  · refine (G.preserves c (x, v)).of_comp_right ?_ (hl.mdifferentiableAt (by simp))
      (hc.mdifferentiableAt (by simp))
    rw [hφ]
    exact (G.preserves 0 _).comp hg' (h0.mdifferentiableAt (by simp))
      (hg.mdifferentiableAt (by simp))
  · rw [← (isOpenEmbedding_E c).map_nhds_eq, eventually_map]
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      ((fanDiffeo 0).open_source.mem_nhds hv)] with a ha
    exact (congrArg (G.partName none) (congrFun hφ a)).trans
      ((partName_none _).trans (tube_fan (.inl ha)))

/-- The changes between the parts are orientation preserving local diffeomorphisms. -/
theorem isPartChange {i k : Option (Fin 3)} (hik : i ≠ k) {q q' : E4} (hq : q ∈ G.part i)
    (hq' : q' ∈ G.part k) (h : G.partName i q = G.partName k q') :
    Manifold.IsPartChange o₄ (G.partName i) (G.partName k) q q' := by
  have h1 (c : Fin 3) {q q' : E4} (hq : q ∈ G.part (some c)) (hq' : q' ∈ G.part none)
      (h : G.partName (some c) q = G.partName none q') :
      Manifold.IsPartChange o₄ (G.partName (some c)) (G.partName none) q q' := by
    obtain ⟨⟨x, w⟩, rfl⟩ := hq'
    rw [partName_none] at h
    obtain ⟨v, hv, rfl, rfl⟩ := (name_eq_tube hq).1 h
    exact isPartChange_none hv
  have h2 (c : Fin 3) {q q' : E4} (hq : q ∈ G.part (some c))
      (h : G.partName (some c) q = G.partName (some (c + 1)) q') :
      Manifold.IsPartChange o₄ (G.partName (some c)) (G.partName (some (c + 1))) q q' := by
    obtain ⟨h1, rfl⟩ := (name_eq_name_succ hq).1 h
    exact isPartChange_succ h1
  obtain _ | c := i <;> obtain _ | c' := k
  · exact absurd rfl hik
  · exact (h1 c' hq' hq h.symm).symm
  · exact h1 c hq hq' h
  · obtain rfl | rfl | rfl := eq_or_eq_succ c c'
    · exact absurd rfl hik
    · exact h2 c hq h
    · exact (h2 c' hq' h.symm).symm

/-- Points of successive pieces which are not glued have neighbourhoods which are not. -/
theorem eventually_name_ne_succ {c : Fin 3} {q q' : E4} (hq : q ∈ G.U c) (hq' : q' ∈ G.U (c + 1))
    (h : G.name c q ≠ G.name (c + 1) q') :
    ∀ᶠ p in 𝓝 (q, q'), p.1 ∈ G.U c → G.name c p.1 ≠ G.name (c + 1) p.2 := by
  suffices h : ∀ᶠ p in 𝓝 (q, q'), ¬ (p.1 ∈ G.K' c ∧ p.2 = G.f c p.1) by
    filter_upwards [h] with p hp h1
    rwa [ne_eq, name_eq_name_succ h1]
  by_cases h1 : q ∈ G.K' c
  · have h2 : q' ≠ G.f c q := fun h3 => h ((name_eq_name_succ hq).2 ⟨h1, h3⟩)
    have h3 : ContinuousAt (fun p : E4 × E4 => (p.2, G.f c p.1)) (q, q') :=
      continuousAt_snd.prodMk ((G.isLocalDiffeomorphAt c q h1).contMDiffAt.continuousAt.comp
        continuousAt_fst)
    filter_upwards [h3.preimage_mem_nhds (isClosed_diagonal.isOpen_compl.mem_nhds h2)] with p hp hp'
    exact hp hp'.2
  by_cases h2 : q' ∈ G.K (c + 1)
  · rw [← G.image_eq c] at h2
    obtain ⟨z, hz, rfl⟩ := h2
    have h3 : z ≠ q := fun h3 => h1 (h3 ▸ hz)
    obtain ⟨A, B, hA, hB, hAB⟩ := t2_separation_nhds h3
    have h4 : G.f c '' (A ∩ G.K' c) ∈ 𝓝 (G.f c z) := by
      rw [← IsLocalDiffeomorphAt.map_nhds_eq' (G.isLocalDiffeomorphAt c z hz)]
      exact image_mem_map (inter_mem hA ((G.isOpen_K' c).mem_nhds hz))
    filter_upwards [prod_mem_nhds hB h4]
    rintro ⟨p, -⟩ ⟨hp, y, ⟨hy, hy'⟩, rfl⟩ ⟨h5, h6⟩
    exact disjoint_left.1 hAB hy (G.injOn c hy' h5 h6 ▸ hp)
  obtain (hq | hq) | hq := hq
  · obtain (hq' | hq') | hq' := hq'
    · filter_upwards [prod_mem_nhds (isOpen_interior.mem_nhds hq) (isOpen_interior.mem_nhds hq')]
        with p hp hp'
      exact (G.mem_iff c p.1 hp'.1).1 (hp'.2 ▸ interior_subset hp.2) hp.1
    · exact absurd hq' h2
    · filter_upwards [continuousAt_snd.preimage_mem_nhds ((G.isOpen_K' (c + 1)).mem_nhds hq')]
        with p hp hp'
      exact disjoint_left.1 (G.disjoint _) (f_mem c hp'.1) (hp'.2 ▸ hp)
  · filter_upwards [continuousAt_fst.preimage_mem_nhds ((G.isOpen_K c).mem_nhds hq)] with p hp hp'
    exact disjoint_left.1 (G.disjoint c) hp hp'.1
  · exact absurd hq h1

/-- Points of a piece and of the opened thickened surface which are not glued have neighbourhoods
which are not. -/
theorem eventually_name_ne_tube [CompactSpace S] [T2Space S] {c : Fin 3} {q : E4} (hq : q ∈ G.U c)
    {a : S × E2} (h : G.name c q ≠ G.tube a) :
    ∀ᶠ p in 𝓝 (q, a), p.1 ∈ G.U c → G.name c p.1 ≠ G.tube p.2 := by
  by_cases h1 : q ∈ range (G.E c)
  · obtain ⟨⟨x, v⟩, rfl⟩ := h1
    have hv := E_mem_U.1 hq
    have h2 : (x, fan c v) ≠ a := by
      rintro rfl
      exact h (tube_fan (.inl hv)).symm
    have h3 : ContinuousAt (fun p : (S × E2) × S × E2 => ((p.1.1, fan c p.1.2), p.2))
        ((x, v), a) :=
      (continuousAt_fst.fst.prodMk (ContinuousAt.comp (x := ((x, v), a)) (g := fan c)
        (f := fun p : (S × E2) × S × E2 => p.1.2)
        (isLocalDiffeomorphAt_fan c hv).contMDiffAt.continuousAt (by fun_prop))).prodMk
          continuousAt_snd
    have h4 := (isOpenEmbedding_E (G := G) c).prodMap (.id : IsOpenEmbedding (id : S × E2 → S × E2))
    have h5 := h4.map_nhds_eq ((x, v), a)
    rw [Prod.map_apply, id] at h5
    rw [← h5, eventually_map]
    filter_upwards [h3.preimage_mem_nhds (isClosed_diagonal.isOpen_compl.mem_nhds h2)]
    rintro ⟨⟨x', v'⟩, x'', w⟩ hp h6 h7
    obtain ⟨v'', -, h8, h9⟩ := (name_eq_tube h6).1 h7
    have h9 : fan c v'' = w := h9
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (G.injective c h8)
    exact hp (Prod.ext rfl h9)
  · have h2 : IsCompact (G.E c '' (univ ×ˢ Metric.closedBall 0 (‖a.2‖ + 1))) :=
      (isCompact_univ.prod (isCompact_closedBall _ _)).image (isOpenEmbedding_E c).continuous
    have h3 : ContinuousAt (fun p : E4 × S × E2 => ‖p.2.2‖) (q, a) := by fun_prop
    filter_upwards [continuousAt_fst.preimage_mem_nhds (h2.isClosed.isOpen_compl.mem_nhds
      fun h3 => h1 (image_subset_range _ _ h3)), h3.preimage_mem_nhds (Iio_mem_nhds (lt_add_one _))]
    rintro ⟨p, x, w⟩ hp hp' h4 h5
    obtain ⟨v, -, rfl, rfl⟩ := (name_eq_tube h4).1 h5
    refine hp ⟨(x, v), ⟨mem_univ _, ?_⟩, rfl⟩
    rw [mem_closedBall_zero_iff, ← norm_fan c]
    exact le_of_lt hp'

/-- Points of different parts which are not glued have neighbourhoods which are not. -/
theorem eventually_partName_ne [CompactSpace S] [T2Space S] {i k : Option (Fin 3)} (hik : i ≠ k)
    {q q' : E4} (hq : q ∈ G.part i) (hq' : q' ∈ G.part k) (h : G.partName i q ≠ G.partName k q') :
    ∀ᶠ p in 𝓝 (q, q'), p.1 ∈ G.part i → p.2 ∈ G.part k →
      G.partName i p.1 ≠ G.partName k p.2 := by
  have h1 (c : Fin 3) {q q' : E4} (hq : q ∈ G.part (some c)) (hq' : q' ∈ G.part none)
      (h : G.partName (some c) q ≠ G.partName none q') :
      ∀ᶠ p in 𝓝 (q, q'), p.1 ∈ G.part (some c) → p.2 ∈ G.part none →
        G.partName (some c) p.1 ≠ G.partName none p.2 := by
    obtain ⟨a, rfl⟩ := hq'
    rw [partName_none] at h
    have h4 := (IsOpenEmbedding.id : IsOpenEmbedding (id : E4 → E4)).prodMap
      (isOpenEmbedding_E (G := G) 0)
    have h5 := h4.map_nhds_eq (q, a)
    rw [Prod.map_apply, id] at h5
    rw [← h5, eventually_map]
    filter_upwards [eventually_name_ne_tube hq h] with p hp hp' _
    rw [Prod.map_snd, partName_none]
    exact hp hp'
  obtain _ | c := i <;> obtain _ | c' := k
  · exact absurd rfl hik
  · filter_upwards [continuous_swap.continuousAt.eventually (h1 c' hq' hq h.symm)]
      with p hp hp1 hp2 using (hp hp2 hp1).symm
  · exact h1 c hq hq' h
  · obtain rfl | rfl | rfl := eq_or_eq_succ c c'
    · exact absurd rfl hik
    · filter_upwards [eventually_name_ne_succ hq hq' h] with p hp hp1 _ using hp hp1
    · filter_upwards [continuous_swap.continuousAt.eventually
        (eventually_name_ne_succ hq' hq h.symm)] with p hp _ hp2 using (hp hp2).symm

end Trisection.CornerSystem
