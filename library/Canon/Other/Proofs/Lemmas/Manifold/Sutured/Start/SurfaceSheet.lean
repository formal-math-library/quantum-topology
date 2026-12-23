import Canon.Other.Proofs.Lemmas.Knot.SeifertCollar.Complement
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Start.SurfaceExterior
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Radial

/-!
# The sheet in the exterior of a knot

The edge of the exterior of an adapted tube is a torus, the sheet is a copy of the Seifert surface,
obtained by pushing the surface out of the tube along its rays, and the interior less the sheet is
connected as the complement of the surface is.

## Main results

* `Canon.Sutured.IsSurfaceExterior.edge_eq`, `Canon.Sutured.IsSurfaceExterior.isConnected_edge`
* `Canon.Sutured.IsSurfaceExterior.isPreconnected_compl_sheet`
* `Canon.Sutured.IsSurfaceExterior.nonempty_homeomorph_sheet`
* `Canon.Sutured.IsSurfaceExterior.meetsEdge`
-/

noncomputable section

open Set Metric Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.IsSurfaceExterior

open SphereThree

variable {K : Knot} {F : SeifertSurface K.1} {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)}
  {E : Piece SphereThree} {φ : SphereThree → ℂ}

/-- The exterior is positive exactly outside the closed unit tube. -/
theorem height_pos_iff (hX : IsSurfaceExterior F τ E φ) (x : SphereThree) :
    0 < E.height x ↔ x ∉ (toSphereThree ∘ τ) '' (univ ×ˢ closedBall 0 1) := by
  by_cases h : x ∈ (toSphereThree ∘ τ) '' (univ ×ˢ ball 0 2)
  · obtain ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩ := h
    rw [(toSphereThree_injective.comp hX.isOpenEmbedding.injective).mem_set_image]
    show 0 < E.height (toSphereThree (τ (z, w))) ↔ ¬((z, w) ∈ univ ×ˢ closedBall 0 1)
    rw [hX.height_tube z w (mem_ball_zero_iff.1 hw)]
    simp only [mem_prod, mem_univ, true_and, mem_closedBall_zero_iff, not_le]
    constructor <;> intro <;> nlinarith [norm_nonneg w]
  · exact iff_of_true (zero_lt_one.trans_le (hX.one_le_height x h)) fun h' => h <| image_mono
      (prod_mono_right (closedBall_subset_ball one_lt_two)) h'

/-- The edge is the boundary torus of the tube. -/
theorem edge_eq (hX : IsSurfaceExterior F τ E φ) :
    E.edge = (toSphereThree ∘ τ) '' (univ ×ˢ sphere 0 1) := by
  refine Set.ext fun x => ⟨fun hx => ?_, ?_⟩
  · obtain ⟨p, ⟨-, hp⟩, rfl⟩ := not_not.1 fun h => ((hX.height_pos_iff x).2 h).ne' hx
    refine ⟨p, ⟨trivial, mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 hp)
      (not_lt.1 fun h => hX.side_eq.le (ge_of_eq hx) ⟨p, ⟨trivial, ?_⟩, rfl⟩))⟩, rfl⟩
    exact mem_ball_zero_iff.2 h
  · rintro ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩
    show E.height (toSphereThree (τ (z, w))) = 0
    rw [mem_sphere_zero_iff_norm] at hw
    rw [hX.height_tube z w (by linarith), hw]
    norm_num

/-- The edge is connected. -/
theorem isConnected_edge (hX : IsSurfaceExterior F τ E φ) : IsConnected E.edge := by
  rw [hX.edge_eq]
  exact (isConnected_univ.prod (isConnected_sphere (by simp) 0 zero_le_one)).image _
    (continuous_toSphereThree.comp hX.isOpenEmbedding.continuous).continuousOn

/-- The complement of the surface in the sphere is connected. -/
theorem isPreconnected_compl_surface (F : SeifertSurface K.1) :
    IsPreconnected (toSphereThree '' F.carrier)ᶜ := by
  have hc := (F.isPathConnected_compl.isConnected.image _
    continuous_toSphereThree.continuousOn).isPreconnected
  refine hc.subset_closure (image_compl_subset toSphereThree_injective) fun x hx => ?_
  by_cases hp : x ∈ range toSphereThree
  · obtain ⟨p, rfl⟩ := hp
    exact subset_closure ⟨p, fun h => hx ⟨p, h, rfl⟩, rfl⟩
  obtain rfl : x = northPole := not_not.1 fun h => hp (range_toSphereThree ▸ h)
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have : ConnectedSpace SphereThree := Subtype.connectedSpace (isConnected_sphere
    (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  have hN := (F.isCompact.image continuous_toSphereThree).isClosed.isOpen_compl.mem_nhds hx
  refine mem_closure_iff_nhds.2 fun U hU => ?_
  obtain ⟨y, ⟨hyU, hyF⟩, hy⟩ := mem_closure_iff_nhds.1
    (show northPole ∈ closure ({northPole}ᶜ : Set SphereThree) by
      by_contra h
      have ho : IsOpen ({northPole} : Set SphereThree) := by
        rw [show ({northPole} : Set SphereThree) = (closure {northPole}ᶜ)ᶜ from
          subset_antisymm (singleton_subset_iff.2 h)
            (compl_subset_comm.1 subset_closure)]
        exact isClosed_closure.isOpen_compl
      rcases isClopen_iff.1 ⟨isClosed_singleton, ho⟩ with he | he
      · exact singleton_ne_empty _ he
      · exact toSphereThree_ne_northPole 0 (he.ge (mem_univ _))) _ (inter_mem hU hN)
  obtain ⟨p, rfl⟩ : y ∈ range toSphereThree := range_toSphereThree ▸ hy
  exact ⟨_, hyU, p, fun h => hyF ⟨p, h, rfl⟩, rfl⟩

/-- The interior of the exterior less the sheet is connected. -/
theorem isPreconnected_compl_sheet (hX : IsSurfaceExterior F τ E φ) :
    IsPreconnected ({x | 0 < E.height x} \ E.sheet φ) := by
  set f := toSphereThree ∘ τ
  have hf : IsOpenEmbedding f := isOpenEmbedding_toSphereThree.comp hX.isOpenEmbedding
  set S := (toSphereThree '' F.carrier)ᶜ
  have hS : ∀ z w, f (z, w) ∈ S ↔ ¬(w.im = 0 ∧ 0 ≤ w.re) := fun z w => by
    rw [← hX.mem_carrier_iff z w]
    exact not_congr toSphereThree_injective.mem_set_image
  have hS0 : ∀ p, f p ∈ S → p.2 ≠ 0 := fun p hp h0 =>
    (hS p.1 p.2).1 hp (by simp [h0])
  let m : ℝ → ℝ := fun t => max t (1 + t / 2)
  let g : Circle × ℂ → Circle × ℂ := fun p => (p.1, (m ‖p.2‖ / ‖p.2‖) • p.2)
  have hm1 : ∀ t, 0 < t → 1 < m t := fun t ht =>
    lt_max_of_lt_right (by linarith)
  have hgn : ∀ p : Circle × ℂ, p.2 ≠ 0 → ‖(g p).2‖ = m ‖p.2‖ := fun p hp => by
    have h : 0 < ‖p.2‖ := norm_pos_iff.2 hp
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (zero_le_one.trans (hm1 _ h).le) h.le),
      div_mul_cancel₀ _ h.ne']
  have hid : ∀ p ∉ (univ ×ˢ closedBall (0 : ℂ) 2 : Set (Circle × ℂ)), g p = p := fun p hp => by
    have h : 2 < ‖p.2‖ := by simpa using hp
    refine Prod.ext rfl ?_
    show (m ‖p.2‖ / ‖p.2‖) • p.2 = p.2
    rw [show m ‖p.2‖ = ‖p.2‖ from max_eq_left (by linarith), div_self (by linarith), one_smul]
  have hray : ∀ (w : ℂ) (c : ℝ), 0 < c →
      (((c • w).im = 0 ∧ 0 ≤ (c • w).re) ↔ (w.im = 0 ∧ 0 ≤ w.re)) := fun w c hc => by
    simp [hc.ne', mul_nonneg_iff_of_pos_left hc]
  have hg : ContinuousOn g (f ⁻¹' S) := by
    have hn : ContinuousOn (fun p : Circle × ℂ => ‖p.2‖) (f ⁻¹' S) :=
      continuous_snd.norm.continuousOn
    have hs : ContinuousOn (fun p : Circle × ℂ => m ‖p.2‖ / ‖p.2‖) (f ⁻¹' S) :=
      (hn.sup (continuousOn_const.add (hn.div_const 2))).div hn
        fun p hp => norm_ne_zero_iff.2 (hS0 p hp)
    exact continuous_fst.continuousOn.prodMk (hs.smul continuous_snd.continuousOn)
  convert (isPreconnected_compl_surface F).image _ (continuousOn_extend_id hf
    (isCompact_univ.prod (isCompact_closedBall _ _)) hid hg) using 1
  rw [image_extend_id hf.injective]
  have hmem : ∀ x, x ∈ {x | 0 < E.height x} \ E.sheet φ ↔
      x ∉ f '' (univ ×ˢ closedBall 0 1) ∧ x ∈ S := fun x => by
    rw [Set.mem_sdiff, mem_ofPred, hX.height_pos_iff, hX.sheet_eq]
    refine and_congr_right fun h => not_congr ⟨fun hx => image_mono sdiff_subset hx, ?_⟩
    rintro ⟨p, hp, rfl⟩
    exact ⟨p, ⟨hp, fun ⟨q, hq, hqp⟩ => h ⟨q, prod_mono_right ball_subset_closedBall hq,
      congrArg toSphereThree hqp⟩⟩, rfl⟩
  refine Set.ext fun x => (hmem x).trans ⟨fun ⟨hx1, hxS⟩ => ?_, ?_⟩
  · by_cases h : x ∈ range f
    · obtain ⟨⟨z, v⟩, rfl⟩ := h
      have hv : 1 < ‖v‖ := not_le.1 fun h =>
        hx1 ⟨(z, v), ⟨trivial, mem_closedBall_zero_iff.2 h⟩, rfl⟩
      obtain ⟨s, hs, hms⟩ : ∃ s, 0 < s ∧ m s = ‖v‖ := by
        rcases le_or_gt 2 ‖v‖ with h2 | h2
        · exact ⟨‖v‖, by linarith, max_eq_left (by linarith)⟩
        · exact ⟨2 * (‖v‖ - 1), by linarith, by
            rw [show m _ = _ from max_eq_right (by linarith)]; ring⟩
      have hc : 0 < s / ‖v‖ := div_pos hs (by linarith)
      refine Or.inr ⟨(z, v), ⟨(z, (s / ‖v‖) • v), ?_, ?_⟩, rfl⟩
      · show f _ ∈ S
        rw [hS, hray v _ hc, ← hS z]
        exact hxS
      · have hn : ‖(s / ‖v‖) • v‖ = s := by
          rw [norm_smul, Real.norm_of_nonneg hc.le, div_mul_cancel₀ _ (by linarith)]
        simp only [g, hn, hms, smul_smul]
        rw [show ‖v‖ / s * (s / ‖v‖) = 1 by field_simp, one_smul]
    · exact Or.inl ⟨hxS, h⟩
  · rintro (⟨hxS, h⟩ | ⟨_, ⟨⟨z, w⟩, hw, rfl⟩, rfl⟩)
    · exact ⟨fun h' => h (image_subset_range _ _ h'), hxS⟩
    have hw0 : w ≠ 0 := hS0 (z, w) hw
    refine ⟨fun ⟨q, ⟨_, hq⟩, e⟩ => ?_, ?_⟩
    · rw [hf.injective e, mem_closedBall_zero_iff, hgn (z, w) hw0] at hq
      exact hq.not_gt (hm1 _ (norm_pos_iff.2 hw0))
    · show f (z, _) ∈ S
      rw [hS, hray w _ (div_pos (zero_lt_one.trans (hm1 _ (norm_pos_iff.2 hw0)))
        (norm_pos_iff.2 hw0)), ← hS z]
      exact hw

/-- The sheet is homeomorphic to the surface. -/
theorem nonempty_homeomorph_sheet (hX : IsSurfaceExterior F τ E φ) :
    Nonempty (E.sheet φ ≃ₜ F.carrier) := by
  set f := toSphereThree ∘ τ
  have hf : IsOpenEmbedding f := isOpenEmbedding_toSphereThree.comp hX.isOpenEmbedding
  set S := toSphereThree '' F.carrier
  have hS : ∀ z w, f (z, w) ∈ S ↔ w.im = 0 ∧ 0 ≤ w.re := fun z w => by
    rw [← hX.mem_carrier_iff z w]
    exact toSphereThree_injective.mem_set_image
  let g : Circle × ℂ → Circle × ℂ := fun p => (p.1, p.2 + (max 0 (1 - ‖p.2‖ / 2) : ℝ))
  have hgc : Continuous g := by fun_prop
  have hid : ∀ p ∉ (univ ×ˢ closedBall (0 : ℂ) 2 : Set (Circle × ℂ)), g p = p := fun p hp => by
    have h : 2 < ‖p.2‖ := by simpa using hp
    simp [g, max_eq_left (show 1 - ‖p.2‖ / 2 ≤ 0 by linarith)]
  have hval : ∀ z (t : ℝ), 0 ≤ t → g (z, (t : ℂ)) = (z, ((max t (1 + t / 2) : ℝ) : ℂ)) :=
    fun z t ht => by
      refine Prod.ext rfl ?_
      show (t : ℂ) + (max 0 (1 - ‖(t : ℂ)‖ / 2) : ℝ) = _
      rw [Complex.norm_real, Real.norm_of_nonneg ht, ← Complex.ofReal_add, Complex.ofReal_inj]
      rcases le_or_gt t 2 with h | h
      · rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring
      · rw [max_eq_left (by linarith), max_eq_left (by linarith)]; ring
  have hreal : ∀ p ∈ f ⁻¹' S, ∃ (z : Circle) (t : ℝ), 0 ≤ t ∧ p = (z, (t : ℂ)) := fun ⟨z, w⟩ hp =>
    ⟨z, w.re, ((hS z w).1 hp).2, Prod.ext rfl (Complex.ext rfl ((hS z w).1 hp).1)⟩
  have hinj : InjOn g (f ⁻¹' S) := fun p hp q hq e => by
    obtain ⟨z, t, ht, rfl⟩ := hreal p hp
    obtain ⟨z', t', ht', rfl⟩ := hreal q hq
    rw [hval z t ht, hval z' t' ht', Prod.ext_iff] at e
    have hmono : StrictMono fun t : ℝ => max t (1 + t / 2) := fun a b hab =>
      max_lt_max hab (by linarith)
    rw [show z = z' from e.1, hmono.injective (Complex.ofReal_inj.1 e.2)]
  have himage : extend f (f ∘ g) id '' S = E.sheet φ := by
    have hsh : E.sheet φ = S \ f '' (univ ×ˢ ball 0 1) := by
      rw [hX.sheet_eq, image_sdiff toSphereThree_injective]
      exact congrArg (S \ ·) (image_comp toSphereThree τ _).symm
    rw [image_extend_id hf.injective, hsh]
    refine Set.ext fun x => ⟨?_, fun ⟨hxS, hx⟩ => ?_⟩
    · rintro (⟨hxS, h⟩ | ⟨_, ⟨p, hp, rfl⟩, rfl⟩)
      · exact ⟨hxS, fun h' => h (image_subset_range _ _ h')⟩
      obtain ⟨z, t, ht, rfl⟩ := hreal p hp
      rw [hval z t ht]
      refine ⟨(hS _ _).2 ⟨Complex.ofReal_im _, ?_⟩, fun ⟨q, ⟨_, hq⟩, e⟩ => ?_⟩
      · simp [ht]
      · rw [hf.injective e, mem_ball_zero_iff, Complex.norm_real,
          Real.norm_of_nonneg (ht.trans (le_max_left _ _))] at hq
        linarith [le_max_right t (1 + t / 2)]
    · by_cases h : x ∈ range f
      · obtain ⟨⟨z, v⟩, rfl⟩ := h
        obtain ⟨hv0, hv⟩ := (hS z v).1 hxS
        have hvr : v = (v.re : ℂ) := Complex.ext rfl hv0
        have hv1 : 1 ≤ v.re := not_lt.1 fun h => hx ⟨(z, v), ⟨trivial, by
          rw [mem_ball_zero_iff, hvr, Complex.norm_real, Real.norm_of_nonneg hv]; exact h⟩, rfl⟩
        obtain ⟨t, ht, hm⟩ : ∃ t, 0 ≤ t ∧ max t (1 + t / 2) = v.re := by
          rcases le_or_gt 2 v.re with h2 | h2
          · exact ⟨v.re, hv, max_eq_left (by linarith)⟩
          · exact ⟨2 * (v.re - 1), by linarith, by rw [max_eq_right (by linarith)]; ring⟩
        exact Or.inr ⟨(z, v), ⟨(z, (t : ℂ)), (hS z _).2 ⟨Complex.ofReal_im _, by simpa using ht⟩,
          by rw [hval z t ht, hm, ← hvr]⟩, rfl⟩
      · exact Or.inl ⟨hxS, h⟩
  have hSc : IsCompact S := F.isCompact.image continuous_toSphereThree
  have : CompactSpace F.carrier := isCompact_iff_compactSpace.1 F.isCompact
  have hmaps : ∀ p : F.carrier, extend f (f ∘ g) id (toSphereThree p) ∈ E.sheet φ :=
    fun p => himage.le ⟨_, ⟨p, p.2, rfl⟩, rfl⟩
  let e : F.carrier → E.sheet φ := fun p => ⟨_, hmaps p⟩
  have he : Continuous e :=
    ((continuousOn_extend_id hf (S := S) (isCompact_univ.prod (isCompact_closedBall _ _)) hid
      hgc.continuousOn).comp_continuous (continuous_toSphereThree.comp continuous_subtype_val)
        fun p => ⟨p, p.2, rfl⟩).subtype_mk hmaps
  have hebij : Bijective e := by
    refine ⟨fun p q h => Subtype.ext (toSphereThree_injective
      (injOn_extend_id hf.injective hinj ⟨p, p.2, rfl⟩ ⟨q, q.2, rfl⟩ (congrArg Subtype.val h))),
      fun ⟨x, hx⟩ => ?_⟩
    obtain ⟨_, ⟨p, hp, rfl⟩, hpx⟩ := himage.ge hx
    exact ⟨⟨p, hp⟩, Subtype.ext hpx⟩
  exact ⟨(he.homeoOfEquivCompactToT2 (f := Equiv.ofBijective e hebij)).symm⟩

/-- The sheet is connected. -/
theorem isConnected_sheet (hX : IsSurfaceExterior F τ E φ) : IsConnected (E.sheet φ) := by
  obtain ⟨e⟩ := hX.nonempty_homeomorph_sheet
  have : ConnectedSpace F.carrier := isConnected_iff_connectedSpace.1 F.isConnected
  exact isConnected_iff_connectedSpace.2 (e.symm.surjective.connectedSpace e.symm.continuous)

/-- The sheet meets the edge in each of its components, of which it has one. -/
theorem meetsEdge (hX : IsSurfaceExterior F τ E φ) : E.MeetsEdge φ := fun x hx => by
  have h1 : toSphereThree (τ (1, 1)) ∈ E.edge :=
    hX.edge_eq.ge ⟨(1, 1), ⟨trivial, by simp⟩, rfl⟩
  have h2 : toSphereThree (τ (1, 1)) ∈ E.sheet φ := by
    refine ⟨h1.ge, ?_⟩
    rw [hX.angle_tube 1 1 (by norm_num) (by norm_num)]
    simp
  exact ⟨_, hX.isConnected_sheet.isPreconnected.subset_connectedComponentIn hx subset_rfl h2, h1⟩

end Canon.Sutured.IsSurfaceExterior

end
