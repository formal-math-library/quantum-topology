/-
Diffeomorphisms of a capped surface that keep the arcs of a cut system.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Alexander.AnnulusMotion
import Canon.Lemmas.StatementNotions.OpenModuli.Alexander.DiscMotion
import Canon.Lemmas.StatementNotions.OpenModuli.Alexander.Proofs.ArcMotion
import Canon.Lemmas.StatementNotions.OpenModuli.Capped.SimplyConnected
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.Proofs.Connected

/-!
# Diffeomorphisms that keep the arcs of a cut system

The arcs of a cut system of a surface without its half discs, and the half circles around the half
discs, are a filling system of the closed surface. So an orientation-preserving diffeomorphism that
keeps their classes ends a motion of the boundary.

## Main definitions

* `StatementNotions.OpenModuli.CappedSurface.cutClasses`: the classes of these arcs.

## Main results

* `StatementNotions.OpenModuli.CappedSurface.hasMotion_of_isCutSystem`: the motion.
-/

open Set Filter Topology Function Manifold Metric FareySet OpenClosedTFT
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace StatementNotions.OpenModuli.CappedSurface

variable {ι : Type} [Finite ι] (M : CappedSurface ι)

/-- The complement of the free boundary has an ideal triangulation. -/
theorem exists_idealTriangulation [ConnectedSpace M.carrier]
    (hb : ((𝓡∂ 2).boundary M.carrier).Nonempty)
    (hdisc : IsEmpty (M.carrier ≃ₜ closedBall (0 : ℂ) 1))
    (hann : Nonempty ι ∨ IsEmpty (M.carrier ≃ₜ Circle × I)) :
    ∃ (G C : Type) (_ : Group G) (_ : CircularOrder C) (_ : MulAction G C) (E : Type)
      (_ : TopologicalSpace E) (_ : MulAction G E) (_ : SimplyConnectedSpace E)
      (p : E → {x : M.carrier // x ∉ M.free}) (cusp : C → Filter E) (κ : Type),
      Nonempty (IdealTriangulation G p cusp κ) := by
  have := M.finite_connectedComponents_free
  obtain ⟨b, hb'⟩ := hb
  have hsc : ¬ SimplyConnectedSpace M.carrier := fun hsc => by
    obtain ⟨h1, h2⟩ := card_boundary_of_simplyConnectedSpace M.orientation ⟨b, hb'⟩
    obtain ⟨g, hg⟩ := FarFloer.Contact.exists_isOfType_of_orientation M.orientation
    rw [h1] at hg
    rw [hg.eulerCharacteristic_eq_of_compact.2] at h2
    obtain rfl : g = 0 := by
      push_cast at h2
      omega
    exact hdisc.false
      (Surface.nonempty_homeomorph_of_isOfType hg Surface.isOfType_closedBall_complex).some
  have hM : ¬ (Surface.IsOfType M.carrier 0 2 0 ∧ M.free = (𝓡∂ 2).boundary M.carrier) := by
    rintro ⟨h1, h2⟩
    rcases hann with ⟨⟨i⟩⟩ | hann
    · have h3 : M.cap i (edgePoint 0) ∈ M.free := by
        rw [h2, ← mem_preimage, (M.isLocalDiffeomorph_cap i).preimage_boundary (by simp),
          HalfSpace.mem_boundary_iff]
        rfl
      have h4 := (M.cap_mem_free.1 h3).2
      rw [norm_edgePoint, abs_zero] at h4
      exact h4.not_gt zero_lt_one
    · exact hann.false (Surface.nonempty_homeomorph_of_isOfType h1 Surface.isOfType_cylinder).some
  obtain ⟨n, κ, ⟨T₀⟩⟩ := exists_idealTriangulation_compl M.orientation M.isClosed_free
    (fun x hx => hx.1) ((M.nonempty_inter_free hb').mono inter_subset_right)
    (fun y hy => M.nonempty_inter_free hy) (fun h => (hsc h).elim) hM
  have := M.connectedSpace_compl_free
  obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, T, -⟩ :=
    FareySet.IdealTriangulation.exists_lift_of_surface T₀
  exact ⟨G, C, _, _, _, E, _, _, _, p, cusp, κ, ⟨T⟩⟩

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {j : C(S, M.carrier)} {κ' : Type} {κ : κ' → Strip S}

/-- The classes of the arcs of a cut system and of the half circles around the half discs. -/
def cutClasses (hj : MapsTo j ((𝓡∂ 2).boundary S) M.free) (κ : κ' → Strip S) :
    Set (ArcClass M.free) :=
  range (fun i => ArcClass.map j hj (.mk (κ i).arc)) ∪
    range fun i => .mk (M.capArc i ⟨1, self_mem_Ici⟩)

/-- The pairs of cusps of the arcs of a cut system and of the half circles around the half discs. -/
theorem cuspPairs_cutClasses {hjf : MapsTo j ((𝓡∂ 2).boundary S) M.free} {E G C X κ₀ : Type*}
    [TopologicalSpace E] [TopologicalSpace X]
    [SimplyConnectedSpace E] [SimplyConnectedSpace X] [Group G] [CircularOrder C] [MulAction G C]
    [MulAction G E] [MulAction G X] {p : E → {x : M.carrier // x ∉ M.free}} {q : X → M.carrier}
    {e : E → X} {cusp : C → Filter E} {k : X → C}
    (h : IsCuspedCover (G := G) p q e j cusp k) (T : IdealTriangulation G p cusp κ₀) :
    cuspPairs p cusp (M.cutClasses hjf κ) = chords q j k (arcClasses κ) ∪ sides C := by
  let r₀ : Ici (1 : ℝ) := ⟨5 / 4, by norm_num⟩
  have hγ : ∀ i (t : I) (x : EuclideanHalfSpace 2), x.1 = !₂[5 / 4 * Real.sin (Real.pi * t),
      5 / 4 * Real.cos (Real.pi * t)] → (M.capArc i r₀).1 t = M.cap i x := fun i t x hx =>
    congrArg (M.cap i) (Subtype.ext hx.symm)
  have hoff : ∀ i t, (M.capArc i r₀).1 (toUnitInterval t) ∉ M.free := fun i t ht => by
    have h1 : 5 / 4 * Real.sin (Real.pi * t) = 0 := (M.cap_mem_free.1 ht).1
    have h2 : 0 < Real.sin (Real.pi * t) := Real.sin_pos_of_pos_of_lt_pi
      (mul_pos Real.pi_pos t.2.1) (mul_lt_of_lt_one_right Real.pi_pos t.2.2)
    exact (mul_pos (by norm_num) h2).ne' h1
  have hκ : ∀ i (t : Ioo (0 : ℝ) 1), (h.arcMap (κ i).arc).1 (toUnitInterval t) ∉ M.free :=
    fun i t => by
      have h1 := h.strip_notMem (κ := κ) (δ := 0) i (z := (0, (t : ℝ))) ⟨by norm_num, t.2⟩
      rwa [StripLift.arc_projIcc, projIcc_of_mem _ (Ioo_subset_Icc_self t.2)] at h1
  ext s
  induction s using Sym2.ind with
  | _ x y =>
    constructor
    · rintro ⟨γ, u, x', y', hu, hγ', hxy, hs⟩
      have hoff' : ∀ t, γ.1 (toUnitInterval t) ∉ M.free := fun t => hu.proj_eq t ▸ (p (u t)).2
      rw [hs]
      rcases hγ' with ⟨i, hi⟩ | ⟨i, hi⟩
      · exact .inl (mem_chords_arcClasses.2
          ⟨hxy, i, .inl ((h.joins_iff_exists_isLiftedArc T hoff' hi).2 ⟨u, hu⟩)⟩)
      · obtain ⟨a, ha⟩ := h.bijective_map.2 (.mk γ)
        have h1 := (h.joins_iff_exists_isLiftedArc T hoff' ha).2 ⟨u, hu⟩
        obtain ⟨u', hu'⟩ := (h.joins_iff_exists_isLiftedArc T (hoff i) (ha.trans
          (hi.symm.trans (M.mk_capArc i _ r₀)))).1 h1
        exact .inr (mem_sides_iff.2 ((neighbours_iff_end M T x' y').2 ⟨i, _, hγ i, u', .inl hu'⟩))
    · rintro (hs | hs)
      · obtain ⟨hxy, i, h1 | h1⟩ := mem_chords_arcClasses.1 hs
        · obtain ⟨u, hu⟩ := (h.joins_iff_exists_isLiftedArc T (hκ i) (hj := j.continuous)
            (hjP := hjf) rfl).1 h1
          exact ⟨_, u, x, y, hu, Or.inl ⟨i, rfl⟩, hxy, rfl⟩
        · obtain ⟨u, hu⟩ := (h.joins_iff_exists_isLiftedArc T (hκ i) (hj := j.continuous)
            (hjP := hjf) rfl).1 h1
          exact ⟨_, u, y, x, hu, Or.inl ⟨i, rfl⟩, hxy.symm, Sym2.eq_swap⟩
      · obtain ⟨i, γ, hγ', u, hu⟩ := (neighbours_iff_end M T x y).1 (mem_sides_iff.1 hs)
        obtain rfl : γ = (M.capArc i r₀).1 := funext fun t => hγ' t _ rfl
        have h1 : (.mk (M.capArc i r₀) : ArcClass M.free) ∈ M.cutClasses hjf κ :=
          Or.inr ⟨i, M.mk_capArc i _ _⟩
        have hxy := (mem_sides_iff.1 hs).1
        rcases hu with hu | hu
        · exact ⟨_, u, x, y, hu, h1, hxy, rfl⟩
        · exact ⟨_, u, y, x, hu, h1, hxy.symm, Sym2.eq_swap⟩

/-- **Diffeomorphisms that keep the arcs of a cut system** end motions of the boundary. -/
theorem hasMotion_of_isCutSystem [ConnectedSpace M.carrier] [T2Space S]
    [SecondCountableTopology S] [IsManifold (𝓡∂ 2) ∞ S] [Finite κ']
    (hb : ((𝓡∂ 2).boundary M.carrier).Nonempty) (hj : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ j)
    (hji : Injective j) (hjr : range j = M.opened) (hκ : IsCutSystem κ) {r : ℝ} (hr : 1 ≤ r)
    {φ : M.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M.carrier} (hφ : M.orientation.Preserves M.orientation φ)
    (hcap : ∀ i y, ‖y.1‖ ≤ r → φ.toHomeomorph (M.cap i y) = M.cap i y)
    (hφb : ∀ x ∈ (𝓡∂ 2).boundary M.carrier,
      φ x ∈ connectedComponentIn ((𝓡∂ 2).boundary M.carrier) x)
    (hφκ : ∀ i, ArcClass.map (φ.toHomeomorph : C(M.carrier, M.carrier))
      (M.mapsTo_free_of_fixed hr hcap) (ArcClass.map j (M.mapsTo_free hj hjr.le) (.mk (κ i).arc)) =
        ArcClass.map j (M.mapsTo_free hj hjr.le) (.mk (κ i).arc)) :
    HasMotion (⋃ i, M.cap i '' {y | ‖y.1‖ ≤ r}) φ := by
  by_cases hdisc : Nonempty (M.carrier ≃ₜ closedBall (0 : ℂ) 1)
  · refine hasMotion_of_disc hdisc.some hφ fun x hx => ?_
    obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 hx
    exact hcap i y hy
  rw [not_nonempty_iff] at hdisc
  by_cases hann : IsEmpty ι ∧ Nonempty (M.carrier ≃ₜ Circle × I)
  · obtain ⟨_, ⟨e⟩⟩ := hann
    rw [iUnion_of_empty]
    exact hasMotion_of_annulus e hφ hφb
  obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, κ₀, ⟨T⟩⟩ := M.exists_idealTriangulation hb hdisc
    ((not_and_or.1 hann).imp not_isEmpty_iff.1 not_nonempty_iff.1)
  obtain ⟨X, _, _, _, q, e, k, h⟩ := M.exists_isCuspedCover T hj hji hjr
  have : LocallyPathConnectedSpace M.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2) M.carrier
  have : LocallyPathConnectedSpace {x : M.carrier // x ∉ M.free} :=
    M.isClosed_free.isOpen_compl.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace E :=
    T.isQuotientCoveringMap.isCoveringMap.isLocalHomeomorph.locallyPathConnectedSpace
  have hA : IsFilling G (cuspPairs p cusp (M.cutClasses (M.mapsTo_free hj hjr.le) κ)) := by
    rw [M.cuspPairs_cutClasses h T]
    exact h.isFilling_chords T hκ
  have hfix : ∀ c ∈ M.cutClasses (M.mapsTo_free hj hjr.le) κ, ArcClass.map
      (φ.toHomeomorph : C(M.carrier, M.carrier)) (M.mapsTo_free_of_fixed hr hcap) c = c := by
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact hφκ i
    · exact congrArg ZerothHomotopy.mk (Subtype.ext (ContinuousMap.ext fun t => hcap i _
        ((norm_point (p := (t, 1)) t.2 one_pos).trans_le hr)))
  obtain ⟨c, -⟩ := T.exists_three
  obtain ⟨c', γ, u, x, y, hu, hγ, hxy, -⟩ := hA.exists_mem c
  refine M.hasMotion_of_map_eq hr hdisc T (φ := φ.toHomeomorph)
    (Manifold.Orientation.homeomorphPreserves_of_forall_preservesAt
      (fun x _ => φ.mdifferentiable (by simp) x) fun x _ => hφ x) hcap hA (fun c => ⟨fun hc => ?_,
      fun hc => (hfix c hc).symm ▸ hc⟩) hu hγ hxy (hfix _ hγ)
  have h1 : Injective (ArcClass.map (φ.toHomeomorph : C(M.carrier, M.carrier))
      (M.mapsTo_free_of_fixed hr hcap)) := by
    refine LeftInverse.injective (g := ArcClass.map (φ.toHomeomorph.symm : C(M.carrier, M.carrier))
      (M.mapsTo_free_of_fixed hr fun i y hy =>
        φ.toHomeomorph.symm_apply_eq.2 (hcap i y hy).symm)) fun c => ?_
    have h2 : (φ.toHomeomorph.symm : C(M.carrier, M.carrier)).comp φ.toHomeomorph = .id _ :=
      ContinuousMap.ext φ.toHomeomorph.symm_apply_apply
    simp only [ArcClass.map_map, h2, ArcClass.map_id]
  exact h1 (hfix _ hc) ▸ hc

end StatementNotions.OpenModuli.CappedSurface
