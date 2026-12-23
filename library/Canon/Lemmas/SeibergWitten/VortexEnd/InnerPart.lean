/-
The part of a surface where the zeros of its section are simple.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.SolutionMean
import Canon.Lemmas.SeibergWitten.VortexEnd.SurfaceAtRest
import Canon.Lemmas.SeibergWitten.VortexSurface.PositiveZeros
import Canon.Lemmas.SeibergWitten.VortexSurface.SimpleBorders

/-!
# The inner part of a surface

A surface beside a still set, in linear tubes, consists of the zeros of a section and of the cores
of some of the tubes. On a part of the cylinder the zeros of the section, divided by suitable
functions, are simple. We take away the still set and the cores.

## Main definition

* `SeibergWitten.VortexEnd.StillSet.innerPart`: the inner points that are left.

## Main results

* `SeibergWitten.VortexEnd.StillSet.HasSurface.isSurfacePart`: there the surface is the curve of
  the zeros of the section.
* `SeibergWitten.VortexEnd.StillSet.exists_subset_innerPart`: the compact sets off the still set and
  the cores are there, if the part is large.
* `SeibergWitten.VortexEnd.StillSet.HasSurface.mem_innerPart`: points off the tubes.
-/

open Complex Filter Manifold MeasureTheory Metric MonopoleFloer Set Topology
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.MovingPath
open SeibergWitten.VortexLine SeibergWitten.VortexPosition SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {J ι : Type*} {N : StillSet he u J} {v : ℝ → Y → Fin 3 → ℝ}
  {μ : ℝ → Y → ℝ} {T : ι → LinearTube e} {k m m' : ι → ℕ} {ν : ι → ℝ} {V : Set Y}
  {Z : Set (ℝ × Y)} {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ}
  {σ : ℝ → Y → ℍ[ℝ]}

/-- On the core the section is not zero. -/
theorem StillSet.IsContinued.notMem_core (h : N.IsContinued V v μ σ) {t : ℝ} {y : Y} (hV : y ∉ V)
    (h0 : σ t y = 0) : y ∉ N.core := fun hy => by
  obtain ⟨c, hc, h1⟩ := h.exists_vacuum_eq
  have h2 := (h1.self_of_nhdsSet y ⟨hy, hV⟩ t).1
  rw [h0, norm_zero] at h2
  exact hc.not_ge h2

section

variable (h : N.HasSurface v μ T k m m' ν V Z a a' σ)
include h

/-- Off the set `V` the field is not zero. -/
theorem StillSet.HasSurface.field_ne_zero {y : Y} (hy : y ∈ N.domain) (hV : y ∉ V) :
    N.field y ≠ 0 := by
  obtain ⟨c, hc, hμ⟩ := h.exists_pos
  rw [h.toIsContinued.field_eq (fun t y => hc.trans_le (hμ t y)) h.imQ_mul hy hV 0]
  refine smul_ne_zero (hc.trans_le (hμ 0 y)).ne' fun h1 => ?_
  have h2 := h.dotProduct_self 0 y
  rw [h1, zero_dotProduct] at h2
  exact zero_ne_one h2

variable {p : ℝ × Y} (hV : p.2 ∉ V)
include hV

/-- Off the set `V` and the cores of the tubes the surface is the set of zeros of the section. -/
theorem StillSet.HasSurface.mem_surface_iff_eq_zero (hk : ∀ i t, k i ≠ 0 → p.2 ≠ T i (t, 0)) :
    p ∈ N.surface V Z ↔ σ p.1 p.2 = 0 := by
  obtain ⟨c, hc, hμ⟩ := h.exists_pos
  have h1 := (h.isMovingSectionAt p hV).eventually_eq_zero_iff.self_of_nhds
  rw [h1, or_iff_left fun ⟨i, t, h2, h3⟩ => hk i t h2 h3]
  refine ⟨fun h2 => h2.elim And.left fun ⟨j, s, hs, hl, h3⟩ => ?_, fun h2 => .inl ⟨h2, hV⟩⟩
  refine (h1.1 (h3 ▸ h.toIsContinued.eq_zero_of_length_pos (fun t y => hc.trans_le (hμ t y))
    h.dotProduct_self hs hl (h3 ▸ hV) p.1)).resolve_right fun ⟨i, t, h2, h3⟩ => hk i t h2 h3

/-- The field is not zero at the zeros of the section. -/
theorem StillSet.HasSurface.mem_offZeros (hZ : ∀ p ∈ Z, ∀ i t, T i (t, 0) ≠ p.2)
    (hk : ∀ i t, k i ≠ 0 → p.2 ≠ T i (t, 0)) (h0 : σ p.1 p.2 = 0) : p.2 ∈ N.offZeros T :=
  ⟨fun h1 => h.field_ne_zero h1 hV, hZ p
    (((h.isMovingSectionAt p hV).eventually_eq_zero_iff.self_of_nhds.1 h0).resolve_right
      fun ⟨i, t, h2, h3⟩ => hk i t h2 h3)⟩

/-- Near the cores of the tubes the section has no other zeros. -/
theorem StillSet.HasSurface.eventually_mem_core {i : ι} {t : ℝ} (hi : k i ≠ 0)
    (hp : p.2 = T i (t, 0)) : ∀ᶠ q in 𝓝 p, σ q.1 q.2 = 0 → ∃ s, q.2 = T i (s, 0) := by
  obtain ⟨f, hf, h1⟩ := (h.isMovingSectionAt p hV).exists_eq i t hi hp
  have h2 := h1.self_of_nhds.1.continuousAt.eventually_ne hf
  have h3 : 𝓝 p = map (Prod.map id (T i)) (𝓝 (p.1, t, (0 : ℂ))) := by
    rw [← Prod.mk.eta (p := p), hp, nhds_prod_eq, nhds_prod_eq (y := (t, (0 : ℂ))),
      ← prod_map_right, ((T i).isLocalDiffeomorphAt he (p := (t, 0))
        (by simpa using (T i).radius_pos)).map_nhds_eq']
  rw [h3, eventually_map]
  filter_upwards [h1, h2] with q h1 h2 h4
  refine ⟨q.2.1, congrArg (T i) (Prod.ext rfl ?_)⟩
  have h5 := congrArg norm (h1.2.symm.trans h4)
  rw [norm_orbitSpinor, norm_zero, norm_eq_zero, mul_eq_zero, or_iff_right h2] at h5
  exact pow_eq_zero_iff hi |>.1 h5

end

variable (N) in
/-- The inner points of a part where the zeros of a section are simple, off the set of `N` and the
cores of the tubes. -/
def StillSet.innerPart (T : ι → LinearTube e) (k m m' : ι → ℕ) (S r : ℝ) : Set (ℝ × Y) :=
  {p ∈ interior (simpleRegion T k m m' S r (1 / 2) \ {p | p.2 ∈ interior N.carrier}) |
    ∀ i t, k i ≠ 0 → p.2 ≠ T i (t, 0)}

variable [T2Space Y] [Finite ι] {S r ε : ℝ}

/-- In this part the surface is the curve of the zeros of a section. -/
theorem StillSet.HasSurface.isSurfacePart (h : N.HasSurface v μ T k m m' ν V Z a a' σ)
    (hZ : ∀ p ∈ Z, ∀ i t, T i (t, 0) ≠ p.2) {σ' : ℝ → Y → ℍ[ℝ]} (hσ : IsPositiveMultiple
      (simpleRegion T k m m' S r (1 / 2) \ {p | p.2 ∈ interior N.carrier}) ε σ σ') :
    IsSurfacePart v (N.unitField v)
      (simpleRegion T k m m' S r (1 / 2) \ {p | p.2 ∈ interior N.carrier}) σ' (N.surface V Z)
      (N.offZeros T) (N.innerPart T k m m' S r) := by
  set Ω := simpleRegion T k m m' S r (1 / 2) \ {p | p.2 ∈ interior N.carrier}
  have hV {p : ℝ × Y} (hp : p ∈ interior Ω) : p.2 ∉ V := fun h1 =>
    (interior_subset hp).2 (h.subset_interior h1)
  have h0 {p : ℝ × Y} (hp : p ∈ interior Ω) : σ' p.1 p.2 = 0 ↔ σ p.1 p.2 = 0 :=
    hσ.eq_zero_iff (interior_subset hp)
  obtain ⟨c, hc, hμ⟩ := h.exists_pos
  refine ⟨?_, fun p hp => hp.1, fun p hp => ?_, fun p hp => ?_, fun p hp hp0 => ?_,
    fun p hp h1 => ?_⟩
  · exact isOpen_iff_mem_nhds.2 fun p hp =>
      inter_mem (isOpen_interior.mem_nhds hp.1) (eventually_notMem_core hp.2)
  · exact (h.toIsContinued.unitField_eq (fun t y => hc.trans_le (hμ t y)) h.imQ_mul
      h.dotProduct_self (hV hp.1) p.1).symm
  · exact (h.mem_surface_iff_eq_zero (hV hp.1) hp.2).trans (h0 hp.1).symm
  · exact h.mem_offZeros (hV hp.1) hZ hp.2 ((h0 hp.1).1 hp0)
  · have h2 : ∃ i t, k i ≠ 0 ∧ p.2 = T i (t, 0) := by
      by_contra! h2
      exact h1 ⟨hp, h2⟩
    obtain ⟨i, t, hi, hpi⟩ := h2
    filter_upwards [h.eventually_mem_core (hV hp) hi hpi, isOpen_interior.mem_nhds hp]
      with q h3 h4 h5 h6
    obtain ⟨s, hs⟩ := h3 ((h0 h4).1 h5)
    exact h6.2 i s hi hs

variable (N T) in
/-- The points off the set of `N` and the cores of the tubes are an open set. -/
theorem StillSet.isOpen_offCores :
    IsOpen {p : ℝ × Y | p.2 ∉ N.carrier ∧ ∀ i t, T i (t, 0) ≠ p.2} :=
  isOpen_iff_mem_nhds.2 fun _ hp => inter_mem
    ((N.isClosed_carrier.isOpen_compl.preimage continuous_snd).mem_nhds hp.1)
      ((eventually_notMem_core (T := T) (k := fun _ => 1) fun i t _ => (hp.2 i t).symm).mono
        fun _ hq i t => (hq i t one_ne_zero).symm)

/-- Compact sets off the set of `N` and the cores are in this part if it is large. -/
theorem StillSet.exists_subset_innerPart [CompactSpace Y] {Q : Set (ℝ × Y)} (hQ : IsCompact Q)
    (hQN : ∀ p ∈ Q, p.2 ∉ N.carrier ∧ ∀ i t, T i (t, 0) ≠ p.2) : ∃ S₁ r₁ : ℝ, 0 < r₁ ∧
      ∀ S r, S₁ ≤ S → r ≤ r₁ → Q ⊆ N.innerPart T k m m' S r := by
  obtain ⟨Q', hQ', hQQ', hQ'N⟩ := exists_compact_between hQ (N.isOpen_offCores T) hQN
  obtain ⟨S₁, r₁, hr₁, h2⟩ := exists_forall_subset_simpleRegion (T := T) (k := k) (m := m)
    (m' := m') hQ' fun p hp => mem_iInter₂.2 fun i _ h2 => by
      obtain ⟨-, q, hq, hqp⟩ := h2
      exact (hQ'N hp).2 i q.1 (by rw [← hqp, ← show q.2 = 0 from hq])
  refine ⟨S₁, r₁, hr₁, fun S r hS hr p hp => ⟨?_, fun i t _ => ((hQN p hp).2 i t).symm⟩⟩
  have h3 : Q' ⊆ simpleRegion T k m m' S r (1 / 2) \ {p | p.2 ∈ interior N.carrier} := fun q hq =>
    ⟨h2 S r _ hS hr hq, fun h3 => (hQ'N hq).1 (interior_subset h3)⟩
  exact interior_mono h3 (hQQ' hp)

/-- The points of the flat coordinates and the core that are not in the set of `N`. -/
theorem StillSet.HasSurface.mem_innerPart (h : N.HasSurface v μ T k m m' ν V Z a a' σ) {y : Y}
    (hy : y ∈ N.domain) (hN : y ∉ N.carrier) (hr : ∀ i, r < (T i).radius) (t : ℝ) :
    (t, y) ∈ N.innerPart T k m m' S r := by
  have h1 (i : ι) : y ∉ (T i).image (T i).radius := fun h1 =>
    disjoint_left.1 (h.disjoint_domain i) (.inr hy) h1
  refine ⟨mem_interior_iff_mem_nhds.2 (inter_mem ?_ ?_), fun i s _ hs =>
    h1 i ⟨(s, 0), by simpa using (T i).radius_pos, hs.symm⟩⟩
  · refine eventually_all.2 fun i => ?_
    have h2 {c : ℝ} (hc : c < (T i).radius) : ∀ᶠ q : ℝ × Y in 𝓝 (t, y), q.2 ∉ (T i).image c := by
      filter_upwards [continuousAt_snd.eventually_mem (((T i).isClosed_image_le
        hc).isOpen_compl.mem_nhds fun ⟨q, hq, hqp⟩ => h1 i ⟨q, lt_of_le_of_lt hq hc, hqp⟩)]
          with x hx
      exact fun ⟨q, (hq : ‖q.2‖ < c), hqx⟩ => hx ⟨q, hq.le, hqx⟩
    filter_upwards [h2 (hr i), h2 (c := 1 / 2 * (T i).radius) (by linarith [(T i).radius_pos])]
      with q h3 h4
    exact ⟨fun _ => h3, fun _ _ => h4, fun _ _ => h4⟩
  · filter_upwards [(N.isClosed_carrier.isOpen_compl.preimage continuous_snd).mem_nhds hN]
      with q hq h2
    exact hq (interior_subset h2)

end SeibergWitten.VortexEnd
