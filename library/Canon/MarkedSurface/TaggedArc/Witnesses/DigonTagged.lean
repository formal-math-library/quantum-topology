/-
The four tagged triangulations of the once-punctured digon.
-/
import Canon.MarkedSurface.TaggedArc.Complex
import Canon.Lemmas.MarkedSurface.TaggedArc.TaggedDictionary
import Canon.MarkedSurface.TaggedArc.Witnesses.Digon
import Canon.Lemmas.Cluster.SemifieldSeed.FlipSystemFourCycle
import Canon.Lemmas.Cluster.SemifieldSeed.FlipSystemTransfer
import Canon.Lemmas.FareySet.TaggedExchanges
import Canon.Lemmas.MarkedSurface.TaggedArc.HalfPlaneExample
import Canon.Lemmas.MarkedSurface.TaggedArc.RealisationUnique

/-!
# The tagged flips of the once-punctured digon

The segment from the puncture to `(1, 0)` is a second arc to the puncture. With the segment from
`(-1, 0)` it gives, plain and notched, four tagged arcs; the four pairs of compatible ones are all
tagged triangulations of the digon and their flips form a cycle of length four.

* `MarkedSurface.DigonModel.eastArc`: the second arc.
* `MarkedSurface.DigonModel.exists_taggedFlipGraph_cycle`.
-/

open Set Metric Manifold Module Function
open scoped Manifold Topology

noncomputable section

namespace MarkedSurface.DigonModel

open SquareModel

/-- The segment from the puncture to `(1, 0)`. -/
def eastPath (t : unitInterval) : Disc :=
  point (-1 / 4 + 5 / 4 * t) 0 (by nlinarith [t.2.1, t.2.2])

/-- The points of the segment to `(1, 0)`. -/
theorem mem_range_eastPath (y : Disc) :
    y ∈ range eastPath ↔ y.val 1 = 0 ∧ -1 / 4 ≤ y.val 0 := by
  constructor
  · rintro ⟨t, rfl⟩
    simp [eastPath]
    linarith [t.2.1]
  · rintro ⟨h1, h0⟩
    have hs := sq_add_sq_le y
    refine ⟨⟨4 / 5 * (y.val 0 + 1 / 4), by linarith, by nlinarith⟩, ext_coords ?_ ?_⟩
    · simp [eastPath]; ring
    · simp [eastPath, h1]

/-- The open disc slit along the segment to `(1, 0)`. -/
def eastSlit : Set (EuclideanSpace ℝ (Fin 2)) := {v | ‖v‖ < 1 ∧ ¬ (v 1 = 0 ∧ -1 / 4 ≤ v 0)}

/-- The slit disc is connected. -/
theorem isPreconnected_eastSlit : IsPreconnected eastSlit := by
  let c : EuclideanSpace ℝ (Fin 2) := !₂[-(1 / 2), 0]
  have hc : ‖c‖ < 1 := by
    refine (sq_lt_sq₀ (norm_nonneg _) zero_le_one).1 ?_
    rw [norm_sq_coords]
    norm_num [c]
  have hne : c ∈ eastSlit := ⟨hc, by norm_num [c]⟩
  have h : StarConvex ℝ c eastSlit := ?_
  · exact (h.isPathConnected hne).isConnected.isPreconnected
  intro v ⟨hv, hn⟩ a b ha hb hab
  refine ⟨?_, fun ⟨h1, h0⟩ => ?_⟩
  · exact mem_ball_zero_iff.1 ((convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (mem_ball_zero_iff.2 hc) (mem_ball_zero_iff.2 hv) ha hb hab)
  · simp [c] at h1 h0
    rcases h1 with rfl | h1
    · linarith
    · have hv0 : v 0 < -1 / 4 := lt_of_not_ge fun h => hn ⟨h1, h⟩
      rcases hb.eq_or_lt with rfl | hb'
      · linarith
      · nlinarith [mul_lt_mul_of_pos_left hv0 hb']

/-- The segment to `(1, 0)` represents an arc. -/
theorem isSimpleArcCurve_east : IsSimpleArcCurve (𝓡∂ 2) marked (range eastPath) := by
  refine ⟨⟨eastPath, ?_, rfl, ?_, ?_, fun s t h => Or.inl ?_, fun t n0 n1 => ?_⟩, ?_⟩
  · refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i <;> simp <;> fun_prop
  · rw [mem_marked_iff']; simp [eastPath]
  · rw [mem_marked_iff']; simp [eastPath]; norm_num
  · have := congrArg (fun y : Disc => y.val 0) h
    simp [eastPath] at this
    exact Subtype.ext this
  · have h0 : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 fun h => n0 (Subtype.ext h.symm)
    have h1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun h => n1 (Subtype.ext h)
    rw [mem_marked_iff', mem_boundary_iff]
    simp only [eastPath, point_val_zero, point_val_one]
    refine ⟨?_, fun h => by nlinarith⟩
    rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩) <;> linarith
  · refine DiscModel.not_cutsOut_of_cover marked (κ := Unit) (fun _ => eastSlit) ?_ (fun _ => ?_)
      (fun _ => isPreconnected_eastSlit) ?_
      fun _ => ⟨west, mem_marked_iff'.2 (Or.inr (Or.inl ⟨rfl, rfl⟩)), ?_, ?_⟩
    · refine interior_image_eq_empty (v := EuclideanSpace.single 1 1) (K := {u | u 1 = 0})
        ?_ fun u hu => ?_
      · rintro _ ⟨y, hy, rfl⟩
        exact ((mem_range_eastPath y).1 hy).1
      · filter_upwards [self_mem_nhdsWithin] with r hr h
        simp [show u 1 = 0 from hu] at h
        exact hr h
    · rintro u ⟨hu, hn⟩
      refine ⟨mem_ball_zero_iff.2 hu, ?_⟩
      rintro ⟨y, hy, rfl⟩
      exact hn ((mem_range_eastPath y).1 hy)
    · rintro u ⟨hu, hn⟩
      refine mem_iUnion.2 ⟨(), mem_ball_zero_iff.1 hu, fun h => hn ?_⟩
      exact ⟨ClosedBall.mk u (mem_ball_zero_iff.1 hu).le, (mem_range_eastPath _).2 h, rfl⟩
    · rw [mem_range_eastPath]
      norm_num [west]
    · refine mem_closure_of_tendsto (f := fun r : ℝ => r • west.val) (b := 𝓝[<] (1 : ℝ)) ?_ ?_
      · have hc : Continuous fun r : ℝ => r • west.val := by fun_prop
        simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num)] with r hr
        refine ⟨?_, fun h => ?_⟩
        · refine (sq_lt_sq₀ (norm_nonneg _) zero_le_one).1 ?_
          rw [norm_sq_coords]
          simp [west]
          exact abs_lt.2 ⟨by linarith [hr.1], hr.2⟩
        · simp [west] at h
          linarith [hr.1]

/-- The arc from the puncture to `(1, 0)`. -/
def eastArc : Arc (𝓡∂ 2) marked := Arc.mk (range eastPath) isSimpleArcCurve_east

/-- The ends of the arc to `(1, 0)`. -/
theorem ends_eastArc : eastArc.ends = {centre, east} := by
  change range eastPath ∩ ↑marked = _
  ext y
  rw [mem_inter_iff, Finset.mem_coe, mem_marked_iff', mem_range_eastPath]
  constructor
  · rintro ⟨⟨-, h0⟩, ⟨e0, e1⟩ | ⟨e0, -⟩ | ⟨e0, e1⟩⟩
    · exact Or.inl (ext_coords e0 e1)
    · linarith
    · exact Or.inr (ext_coords e0 e1)
  · rintro (rfl | rfl) <;> norm_num [east, centre]

/-- Compatibility of the tagged arcs of the digon is a system of exchanges of rank two. -/
theorem hasExchanges_taggedArc :
    Cluster.FlipSystem.HasExchanges
      (TaggedArc.Compatible (I := 𝓡∂ 2) (M := marked)) (Fin 2) := by
  classical
  obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, T, -, hinj, hA⟩ := realisation.exists_isPositiveLift
  have := T.isFareyAction
  have hι : T.HasEnoughEdges := fun _ _ _ _ => by simp [Nat.card_eq_fintype_card, realisation]
  have h2 : ∀ b : C, FareySet.IsPunctureCusp G b → ∃ d, ∀ k : G, k • b ≠ d := fun b _ => by
    obtain ⟨q, hq⟩ := exists_markedPoint_eq T centre_mem
    obtain ⟨q', hq'⟩ := exists_markedPoint_eq T east_mem
    have hne : q ≠ q' := fun e => by
      have := congrArg (fun y : Disc => y.val 0) (hq.symm.trans (e ▸ hq'))
      norm_num [centre, east] at this
    by_contra h
    push Not at h
    refine hne (Quotient.inductionOn₂ q q' fun c c' => ?_)
    obtain ⟨k, hk⟩ := h c
    obtain ⟨k', hk'⟩ := h c'
    exact (FareySet.CuspOrbit.mk_eq_mk_iff (c := c) (d := c')).2 ⟨k * k'⁻¹, by
      rw [← hk', mul_smul, inv_smul_smul, hk]⟩
  obtain ⟨lab, hlab, hrange⟩ := T.exists_labelling_arcs hι
    (X := range fun i => arcOrbit T (arcs i)) (by
      have h := (isTriangulation_arcOrbit_iff T hι _).2 hA
      rwa [← range_comp] at h)
  refine ((T.hasExchanges_tagged hι h2).congr ((Equiv.ofInjective lab hlab).trans
    ((Equiv.setCongr hrange).trans
      (Equiv.ofInjective _ ((arcOrbit_injective T).comp hinj)).symm))).comap
    (Equiv.ofBijective _ (taggedOrbit_bijective T hι))
    fun α β => (compatible_taggedOrbit_iff T hι α β).symm

/-- The tagged flip graph of the once-punctured digon is a cycle of length four: the two versions
of each of the two arcs to the puncture give exactly four tagged triangulations. -/
theorem exists_taggedFlipGraph_cycle :
    ∃ (p n γ γ' : TaggedArc (𝓡∂ 2) marked)
      (V : Fin 4 → {T : Set (TaggedArc (𝓡∂ 2) marked) // IsTaggedTriangulation T}),
      p.arc = n.arc ∧ γ.arc = γ'.arc ∧ γ.arc ≠ p.arc ∧
      p.notched = ∅ ∧ γ.notched = ∅ ∧ n.notched = {centre} ∧ γ'.notched = {centre} ∧
      Bijective V ∧ (V 0).1 = {p, n} ∧ (V 1).1 = {p, γ} ∧ (V 2).1 = {γ, γ'} ∧
      (V 3).1 = {n, γ'} ∧
      ∀ i j, (taggedFlipGraph (𝓡∂ 2) marked).Adj (V i) (V j) ↔ j = i + 1 ∨ i = j + 1 := by
  classical
  have hsp : (arcs 0).ends = {west, centre} := by
    change range spokePath ∩ ↑marked = _
    ext y
    rw [mem_inter_iff, Finset.mem_coe, mem_marked_iff', mem_range_spokePath]
    constructor
    · rintro ⟨⟨-, h0⟩, ⟨e0, e1⟩ | ⟨e0, e1⟩ | ⟨e0, -⟩⟩
      · exact Or.inr (ext_coords e0 e1)
      · exact Or.inl (ext_coords e0 e1)
      · linarith
    · rintro (rfl | rfl) <;> norm_num [west, centre]
  have hwc : west ≠ centre := fun h => by
    have := congrArg (fun y : Disc => y.val 0) h
    norm_num [west, centre] at this
  have hwe : west ≠ east := fun h => by
    have := congrArg (fun y : Disc => y.val 0) h
    norm_num [west, east] at this
  have hce : centre ≠ east := fun h => by
    have := congrArg (fun y : Disc => y.val 0) h
    norm_num [centre, east] at this
  have hpct : IsPuncture (𝓡∂ 2) marked centre := by
    refine ⟨centre_mem, ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun h => ?_⟩
    have := (mem_boundary_iff centre).1 h
    norm_num [centre] at this
  have hm0 : ¬ (arcs 0).CutsOutOncePuncturedMonogon := fun ⟨_, hC, _, he, hcirc, _⟩ =>
    HalfPlaneExample.no_embedded_circle hwc hsp hC he hcirc
  have hm1 : ¬ eastArc.CutsOutOncePuncturedMonogon := fun ⟨_, hC, _, he, hcirc, _⟩ =>
    HalfPlaneExample.no_embedded_circle hce ends_eastArc hC he hcirc
  have hne : eastArc ≠ arcs 0 := fun e => by
    have h : east ∈ (arcs 0).ends := by rw [← e, ends_eastArc]; simp
    rw [hsp] at h
    exact h.elim (fun h => hwe h.symm) fun h => hce (mem_singleton_iff.1 h).symm
  have hcomp : (arcs 0).Compatible eastArc := Or.inr ⟨range spokePath, range eastPath,
    ⟨_, rfl⟩, ⟨_, rfl⟩, fun y hy => by
      obtain ⟨h1, h0⟩ := (mem_range_spokePath y).1 hy.1
      obtain ⟨-, h0'⟩ := (mem_range_eastPath y).1 hy.2
      exact Finset.mem_coe.2 (mem_marked_iff'.2 (Or.inl ⟨by linarith, h1⟩))⟩
  let f : Fin 4 → TaggedArc (𝓡∂ 2) marked :=
    ![⟨arcs 0, {centre}, singleton_subset_iff.2 ⟨by simp [hsp], hpct⟩, hm0⟩,
      ⟨arcs 0, ∅, empty_subset _, hm0⟩,
      ⟨eastArc, ∅, empty_subset _, hm1⟩,
      ⟨eastArc, {centre}, singleton_subset_iff.2 ⟨by simp [ends_eastArc], hpct⟩, hm1⟩]
  have hf : Injective f := fun i j h => by
    have ha := congrArg TaggedArc.arc h
    have hn := congrArg TaggedArc.notched h
    fin_cases i <;> fin_cases j <;>
      simp [f, hne, hne.symm, eq_comm (a := (∅ : Set Disc))] at ha hn ⊢
  have hr := hasExchanges_taggedArc
  have hc : ∀ i : Fin 4, (f i).Compatible (f (i + 1)) := fun i => by
    fin_cases i <;> simp [f]
    · exact ⟨Or.inl rfl, fun h => absurd rfl h, fun _ => ⟨west, by simp [hsp], by simp [hwc]⟩⟩
    · exact ⟨hcomp, fun _ x _ _ => Iff.rfl, fun e => absurd e.symm hne⟩
    · exact ⟨Or.inl rfl, fun h => absurd rfl h,
        fun _ => ⟨east, by simp [ends_eastArc], by simp [hce.symm]⟩⟩
    · exact hr.symm ⟨hcomp, fun _ x _ _ => Iff.rfl, fun e => absurd e.symm hne⟩
  have hmax : ∀ i : Fin 4, Cluster.FlipSystem.IsMaxCompatible
      (TaggedArc.Compatible (I := 𝓡∂ 2) (M := marked)) {f i, f (i + 1)} := fun i =>
    hr.isMaxCompatible_pair (hf.ne (by revert i; decide)) (hc i)
  let V : Fin 4 → {T : Set (TaggedArc (𝓡∂ 2) marked) // IsTaggedTriangulation T} :=
    fun i => ⟨{f i, f (i + 1)}, hmax i⟩
  have himg : ∀ i, (V i).1 = f '' (({i, i + 1} : Finset (Fin 4)) : Set (Fin 4)) := fun i => by
    simp [V, image_pair]
  refine ⟨f 1, f 0, f 2, f 3, V, rfl, rfl, hne, rfl, rfl, rfl, rfl, ⟨fun i j h => ?_, ?_⟩,
    pair_comm _ _, rfl, rfl, pair_comm _ _, fun i j => ?_⟩
  · have h' := congrArg Subtype.val h
    rw [himg, himg, (image_injective.2 hf).eq_iff, Finset.coe_inj] at h'
    clear h
    revert i j
    decide
  · rintro ⟨X, hX⟩
    obtain ⟨i, rfl⟩ := hr.eq_pair_of_cycle hf hmax hX
    exact ⟨i, rfl⟩
  · change ((V i).1 \ (V j).1).ncard = 1 ∧ ((V j).1 \ (V i).1).ncard = 1 ↔ _
    simp only [himg, ← image_sdiff hf, ncard_image_of_injective _ hf, ← Finset.coe_sdiff,
      ncard_coe_finset]
    revert i j
    decide

end MarkedSurface.DigonModel
