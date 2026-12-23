import Canon.Other.Proofs.Lemmas.Manifold.SurfaceGluing.LiftExtension
import Canon.Other.Proofs.Lemmas.Manifold.OpensDifferential
import Mathlib.Analysis.Convex.Topology

/-!
# Arcs off the cuts lift to arcs of the pieces

An interior ideal arc of a cut surface that does not meet the cuts is the image of one ideal arc of
one piece: the lift of the open arc tends to marked points at its ends, as the surface is compact
and its marked points are finitely many.

## Main results

* `Canon.SurfaceGluing.exists_lift_idealArc`: the arc.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon.SurfaceGluing

variable {S : MarkedSurface} (G : SurfaceGluing S)

/-- A lift of a map that tends to a marked point tends to a marked point of the piece, if the
domain is connected around the limit. -/
lemma exists_tendsto_marked {X : Type*} [TopologicalSpace X] {k : Fin G.numPieces} {D : Set X}
    {x : X} (hx : x ∈ closure D)
    (hloc : ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsPreconnected (V ∩ D))
    {g : X → (G.piece k).punctured} (hg : ContinuousOn g D) {m : S.carrier} (hm : m ∈ S.marked)
    (hlim : Tendsto (fun y => (G.proj k (g y) : S.carrier)) (𝓝[D] x) (𝓝 m)) :
    ∃ p ∈ (G.piece k).marked, Tendsto (fun y => (g y : (G.piece k).carrier)) (𝓝[D] x) (𝓝 p) := by
  have : (𝓝[D] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx
  set M := (G.piece k).marked
  have key : ∀ W : Set (G.piece k).carrier, IsOpen W → (M : Set _) ⊆ W →
      ∀ᶠ y in 𝓝[D] x, (g y : (G.piece k).carrier) ∈ W := by
    intro W hW hMW
    have hK : IsCompact ((Subtype.val : (G.piece k).punctured → _) ⁻¹' Wᶜ) := by
      rw [Subtype.isCompact_iff]
      convert hW.isClosed_compl.isCompact
      exact image_preimage_eq_of_subset fun y hy => ⟨⟨y, fun h => hy (hMW h)⟩, rfl⟩
    have hK' := (hK.image (continuous_subtype_val.comp (G.proj_contMDiff k).continuous)).isClosed
    filter_upwards [hlim (hK'.isOpen_compl.mem_nhds fun ⟨y, _, e⟩ => (G.proj k y).2 (by
      rw [show (G.proj k y : S.carrier) = m from e]; exact hm))]
      with y hy
    exact by_contra fun h => hy ⟨g y, h, rfl⟩
  obtain ⟨V, hV, hd⟩ := M.finite_toSet.t2_separation
  obtain ⟨O, hO, hOs⟩ := (Filter.eventually_inf_principal.1
    (key _ (isOpen_biUnion (s := (M : Set _)) fun p _ => (hV p).2)
      fun p hp => mem_biUnion hp (hV p).1)).exists_mem
  obtain ⟨N, hN, hNO, hNc⟩ := hloc O hO
  have hND : N ∩ D ∈ 𝓝[D] x := inter_mem (mem_nhdsWithin_of_mem_nhds hN) self_mem_nhdsWithin
  obtain ⟨v, hv⟩ := Filter.nonempty_of_mem hND
  obtain ⟨p, hp, hvp⟩ := mem_iUnion₂.1 (hOs v (hNO hv.1) hv.2)
  have hdis : Disjoint (V p) (⋃ q ∈ (M : Set _) \ {p}, V q) :=
    disjoint_iUnion₂_right.2 fun q hq => hd hp hq.1 (Ne.symm hq.2)
  have hin : (fun y => (g y : (G.piece k).carrier)) '' (N ∩ D) ⊆ V p := by
    refine (hNc.image _ (continuous_subtype_val.comp_continuousOn
      (hg.mono inter_subset_right))).subset_left_of_subset_union (hV p).2
      (isOpen_biUnion fun q _ => (hV q).2) hdis ?_ ⟨_, mem_image_of_mem _ hv, hvp⟩
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨q, hq, hyq⟩ := mem_iUnion₂.1 (hOs y (hNO hy.1) hy.2)
    rcases eq_or_ne q p with rfl | h
    exacts [.inl hyq, .inr (mem_biUnion (show q ∈ (M : Set _) \ {p} from ⟨hq, h⟩) hyq)]
  refine ⟨p, hp, tendsto_nhds.2 fun W hW hpW => ?_⟩
  filter_upwards [hND, key _
    (hW.union (isOpen_biUnion (s := (M : Set _) \ {p}) fun q _ => (hV q).2))
    fun q hq => (eq_or_ne q p).elim (fun h => .inl (h ▸ hpW))
      fun h => .inr (mem_biUnion (show q ∈ (M : Set _) \ {p} from ⟨hq, h⟩) (hV q).1)] with y hy hy'
  exact hy'.resolve_right (hdis.notMem_of_mem_left (hin (mem_image_of_mem _ hy)))

/-- **Lift of an arc**: an interior ideal arc off the cuts is the image of an interior ideal arc of
one piece, and only its points lie over it. -/
theorem exists_lift_idealArc (a : IdealArc S) (ha : a.IsInterior)
    (hoff : ∀ c, Disjoint a.inner (G.cutArc c).inner) :
    ∃ (k : Fin G.numPieces) (b : IdealArc (G.piece k)), b.IsInterior ∧
      G.projImage k b.inner = a.inner ∧
      ∀ x : Σ j, (G.piece j).punctured, (G.proj x.1 x.2 : S.carrier) ∈ a.inner →
        ∃ w : (G.piece k).punctured, (w : (G.piece k).carrier) ∈ b.inner ∧ x = ⟨k, w⟩ := by
  classical
  have hne : a (1 / 2) ∈ S.punctured := a.notMem_marked _ ⟨by norm_num, by norm_num⟩
  let f : ℝ → S.punctured := fun t => if h : a t ∈ S.punctured then ⟨a t, h⟩ else ⟨_, hne⟩
  have hf : ∀ t ∈ Ioo (0 : ℝ) 1, (f t : S.carrier) = a t := fun t ht => by
    simp [f, show a t ∈ S.punctured from a.notMem_marked t ht]
  have hfoff : ∀ t ∈ Ioo (0 : ℝ) 1, f t ∈ G.offCut := fun t ht c hc =>
    disjoint_left.1 (hoff c) ⟨t, ht, rfl⟩ (hf t ht ▸ hc)
  have hfs : ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ f (Ioo 0 1) := fun t ht => by
    rw [← ContMDiffWithinAt.subtypeVal_comp_iff]
    exact (a.contMDiffOn t ht).congr (fun s hs => hf s hs) (hf t ht)
  have : PreconnectedSpace (Ioo (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Ioo
  have : Nonempty (Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  obtain ⟨k, f', hf'c, hf'⟩ := G.exists_lift (X := Ioo (0 : ℝ) 1) (f := fun t => f t)
    (continuousOn_iff_continuous_domRestrict.1 hfs.continuousOn) fun t => hfoff t t.2
  let g : ℝ → (G.piece k).punctured := fun t =>
    if h : t ∈ Ioo (0 : ℝ) 1 then f' ⟨t, h⟩ else f' ⟨1 / 2, by norm_num, by norm_num⟩
  have hgp : ∀ t ∈ Ioo (0 : ℝ) 1, G.proj k (g t) = f t :=
    fun t ht => by simp only [g, dif_pos ht, hf']
  have hgc : ContinuousOn g (Ioo 0 1) := continuousOn_iff_continuous_domRestrict.2
    (hf'c.congr fun x => by simp only [g, Set.domRestrict_apply, dif_pos x.2])
  have hgs := G.contMDiffOn_lift isOpen_Ioo.uniqueDiffOn hfs hgc hgp
  -- limits at the two ends
  have hval : ∀ t ∈ Ioo (0 : ℝ) 1, (G.proj k (g t) : S.carrier) = a t := fun t ht => by
    rw [hgp t ht, hf t ht]
  have hcl : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo (zero_ne_one' ℝ)]; exact left_mem_Icc.2 zero_le_one
  have hloc : ∀ U ∈ 𝓝 (0 : ℝ), ∃ V ∈ 𝓝 (0 : ℝ), V ⊆ U ∧ IsPreconnected (V ∩ Ioo 0 1) :=
    fun U hU => by
    obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
    exact ⟨_, Metric.ball_mem_nhds _ hr, hrU,
      ((convex_ball _ r).inter (convex_Ioo 0 1)).isPreconnected⟩
  obtain ⟨q₀, hq₀, ht₀⟩ := G.exists_tendsto_marked hcl hloc hgc a.zero_mem
    (((a.continuousOn 0 (left_mem_Icc.2 zero_le_one)).mono Ioo_subset_Icc_self).tendsto.congr'
      (eventually_of_mem self_mem_nhdsWithin fun t ht => (hval t ht).symm))
  rw [nhdsWithin_Ioo_eq_nhdsGT one_pos] at ht₀
  have hflip : MapsTo (fun s : ℝ => 1 - s) (Ioo 0 1) (Ioo 0 1) := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have htend : Tendsto (fun s : ℝ => 1 - s) (𝓝[>] 0) (𝓝[Ioo 0 1] 1) := by
    rw [← nhdsWithin_Ioo_eq_nhdsGT one_pos]
    refine ContinuousWithinAt.tendsto_nhdsWithin (x := (0 : ℝ)) (by fun_prop) hflip |>.trans ?_
    simp
  obtain ⟨q₁, hq₁, ht₁⟩ := G.exists_tendsto_marked hcl hloc (g := g ∘ fun s => 1 - s)
    (hgc.comp (by fun_prop) hflip) a.one_mem
    ((((((a.continuousOn 1 (right_mem_Icc.2 zero_le_one)).mono Ioo_subset_Icc_self).tendsto).comp
      htend).mono_left (nhdsWithin_Ioo_eq_nhdsGT one_pos).le).congr'
        (eventually_of_mem self_mem_nhdsWithin fun t ht => (hval _ (hflip ht)).symm))
  rw [nhdsWithin_Ioo_eq_nhdsGT one_pos] at ht₁
  let b : ℝ → (G.piece k).carrier := fun t =>
    if t ≤ 0 then q₀ else if 1 ≤ t then q₁ else g t
  have hb : EqOn b (fun t => (g t : (G.piece k).carrier)) (Ioo 0 1) := fun s hs => by
    simp [b, hs.1.not_ge, hs.2.not_ge]
  have hb0 : b 0 = q₀ := by simp [b]
  have hb1 : b 1 = q₁ := by simp [b]
  have hbs : ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ b (Ioo 0 1) :=
    ((contMDiff_subtype_val (n := ∞)).comp_contMDiffOn hgs).congr hb
  have hbint : MapsTo b (Ioo 0 1) (G.piece k).interior := fun t ht => by
    rw [hb ht]
    refine (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hbd => ?_)
    have hi : (𝓡∂ 2).IsInteriorPoint (G.proj k (g t)) :=
      ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.2 (hval t ht ▸ ha ⟨t, ht, rfl⟩)
    exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 hi
      (isBoundaryPoint_proj (ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val.2 hbd)
        (hgp t ht ▸ hfoff t ht))
  refine ⟨k,
    { toFun := b
      continuousOn := ?_
      zero_mem := hb0 ▸ hq₀
      one_mem := hb1 ▸ hq₁
      injOn := fun s hs t ht e => a.injOn hs ht (by
        rw [hb hs, hb ht] at e
        rw [← hval s hs, ← hval t ht, Subtype.ext e])
      notMem_marked := fun t ht => hb ht ▸ (g t).2
      contMDiffOn := hbs
      immersion := fun t ht h0 => a.immersion t ht ?_
      interior_or_boundary := Or.inl hbint }, hbint.image_subset, ?_, ?_⟩
  · intro t ht
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht'
    · refine (continuousWithinAt_Ioi_iff_Ici.1 ?_).mono Icc_subset_Ici_self
      rw [ContinuousWithinAt, hb0]
      refine ht₀.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs using (hb hs).symm
    · refine (continuousWithinAt_Iio_iff_Iic.1 ?_).mono Icc_subset_Iic_self
      rw [ContinuousWithinAt, hb1]
      have h : Tendsto (fun s : ℝ => 1 - s) (𝓝[<] 1) (𝓝[>] 0) := by
        refine (ContinuousWithinAt.tendsto_nhdsWithin (x := (1 : ℝ)) (by fun_prop)
          (s := Iio 1) (t := Ioi 0) fun s (hs : s < 1) => show (0 : ℝ) < 1 - s by linarith).trans ?_
        simp
      refine (ht₁.comp h).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
      simp only [comp_apply, sub_sub_cancel]
      exact (hb hs).symm
    · exact ((hbs.continuousOn t ht').continuousAt (isOpen_Ioo.mem_nhds ht')).continuousWithinAt
  · -- the differential of the arc factors through that of the lift
    have hnh := isOpen_Ioo.mem_nhds ht
    have hgd : MDifferentiableAt 𝓘(ℝ) (𝓡∂ 2) g t :=
      (hgs.contMDiffAt hnh).mdifferentiableAt (by simp)
    have he : a.toFun =ᶠ[𝓝 t] fun s => (G.proj k (g s) : S.carrier) :=
      eventually_of_mem hnh fun s hs => (hval s hs).symm
    have he' : b =ᶠ[𝓝 t] fun s => (g s : (G.piece k).carrier) := eventually_of_mem hnh hb
    rw [he'.mfderiv_eq, show (fun s => (g s : (G.piece k).carrier)) = Subtype.val ∘ g from rfl,
      mfderiv_comp t (contMDiff_subtype_val.mdifferentiable (n := ∞) (by simp) _) hgd,
      mfderiv_subtypeVal_opens] at h0
    rw [he.mfderiv_eq,
      show (fun s => (G.proj k (g s) : S.carrier)) = (fun x => (G.proj k x : S.carrier)) ∘ g from rfl,
      mfderiv_comp t (g := fun x => (G.proj k x : S.carrier))
      ((contMDiff_subtype_val.comp (G.proj_contMDiff k)).mdifferentiable (n := ∞) (by simp) _)
      hgd]
    set L := mfderiv (𝓡∂ 2) (𝓡∂ 2) (fun x => (G.proj k x : S.carrier)) (g t)
    exact (congrArg L (h0 : mfderiv 𝓘(ℝ) (𝓡∂ 2) g t (1 : ℝ) = 0)).trans (map_zero L)
  · ext y
    constructor
    · rintro ⟨z, ⟨t, ht, e⟩, rfl⟩
      obtain rfl : g t = z := Subtype.ext ((hb ht).symm.trans e)
      exact ⟨t, ht, (hval t ht).symm⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨g t, ⟨t, ht, hb ht⟩, hval t ht⟩
  · rintro x ⟨t, ht, hx⟩
    exact ⟨g t, ⟨t, ht, hb ht⟩,
      G.eq_of_proj_eq (y := ⟨k, g t⟩) (Subtype.ext (hx.symm.trans (hval t ht).symm))
        (show G.proj x.1 x.2 ∈ G.offCut from fun c hc => disjoint_left.1 (hoff c) ⟨t, ht, hx⟩ hc)⟩

end Canon.SurfaceGluing

end
