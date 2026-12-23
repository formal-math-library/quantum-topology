import Canon.Other.Proofs.Lemmas.Manifold.PL.Facets
import Canon.Other.Proofs.Lemmas.Manifold.PL.TransversalFaces
import Canon.Other.Proofs.Lemmas.Manifold.PL.TriangleCoords
import Canon.Other.Proofs.Lemmas.Manifold.PLDisc.Complex
import Canon.Other.Proofs.Lemmas.Manifold.PLDisc.SegmentChain

/-!
# A subsurface that reaches the boundary covers the surface there

Let embedded triangles lie in an embedded surface. Near a point of theirs where their boundary
edges are on the boundary of the surface, they cover it: in a refinement of the surface by their
faces, the triangles inside them are closed under crossing inner edges at the point, and the
triangles at a point are joined through such edges.

## Main results

* `Canon.PLDisc.IsEmbedded.eventually_mem_iff_of_subset`: the germs of the two spaces agree.
-/

noncomputable section

namespace Canon.PLDisc

open Finset TriangleSurface Filter
open scoped Topology

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable [DecidableEq E] {R : Finset (Finset E)}

/-- Three affinely independent points are not all on the line through two points. -/
private theorem exists_notMem_affineSpan {t e : Finset E}
    (ht : AffineIndependent ℝ fun v : t => (v : E)) (ht3 : t.card = 3) (he : e.card = 2) :
    ∃ v ∈ t, v ∉ affineSpan ℝ (e : Set E) := by
  by_contra! h
  obtain ⟨p, q, -, rfl⟩ := card_eq_two.1 he
  have hle : vectorSpan ℝ (t : Set E) ≤ vectorSpan ℝ ({p, q} : Set E) := by
    rw [← direction_affineSpan ℝ ({p, q} : Set E)]
    exact vectorSpan_mono ℝ fun v hv => by simpa using h v hv
  have h2 := ht.finrank_vectorSpan (n := 2) (by simpa using ht3)
  rw [show Set.range (fun v : t => (v : E)) = (t : Set E) by ext v; simp] at h2
  have := Submodule.finrank_mono hle
  have := collinear_iff_finrank_le_one.1 (collinear_pair ℝ p q)
  omega

omit [DecidableEq E] in
/-- A point leaves an affine subspace along a direction to a point outside it. -/
private theorem add_smul_notMem {A : AffineSubspace ℝ E} {m v : E} (hm : m ∈ A) (hv : v ∉ A)
    {c : ℝ} (hc : c ≠ 0) : m + c • (v - m) ∉ A := fun h => hv <| by
  have := A.smul_vsub_vadd_mem c⁻¹ h hm hm
  rwa [vsub_eq_sub, vadd_eq_add, add_sub_cancel_left, inv_smul_smul₀ hc, sub_add_cancel] at this

/-- A triangle of a cut surface at an edge towards a direction that stays in a convex set off the
line of the edge lies in that set. -/
private theorem exists_triangle_towards (hR : IsEmbedded R id) {C : Set E}
    (hC : C ⊆ ⋃ s ∈ R, convexHull ℝ (s : Set E))
    (hcut : ∀ s ∈ R, ∀ g ⊆ s, ∀ z ∈ openFace g, z ∈ C → (g : Set E) ⊆ C) {e : Finset E}
    (he : e ∈ edges R) {m : E} (hm : m ∈ openFace e) {d : E}
    (hd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), m + ε • d ∈ C ∧ m + ε • d ∉ affineSpan ℝ (e : Set E)) :
    ∃ (s : Finset E) (ε : ℝ), s ∈ R ∧ e ⊆ s ∧ (s : Set E) ⊆ C ∧ 0 < ε ∧ m + ε • d ∈ openFace s ∧
      m + ε • d ∈ C ∧ m + ε • d ∉ affineSpan ℝ (e : Set E) := by
  obtain ⟨he2, s₀, hs₀, hes₀⟩ := mem_edges.1 he
  have hef : e ∈ hR.complex.faces := ⟨card_pos.1 (by omega), s₀, hs₀, hes₀⟩
  obtain ⟨U, hU, hmU, hstar⟩ := exists_star_nhds hR.finite_complex hef hm
  obtain ⟨ε, ⟨⟨hεC, hεe⟩, hεU⟩, (hε : (0 : ℝ) < ε)⟩ := ((hd.and
    (eventually_nhdsGT_add_smul (hU.mem_nhds hmU) d)).and self_mem_nhdsWithin).exists
  obtain ⟨g, ⟨-, s, hs, hgs⟩, heg, hg⟩ := hstar _ ⟨hR.complex_space.symm ▸ hC hεC, hεU⟩
  obtain rfl : g = s := eq_of_subset_of_card_le hgs <| by
    rw [hR.card_eq s hs]
    rcases (card_le_card heg).eq_or_lt with h | h
    · exact absurd (eq_of_subset_of_card_le heg h.ge ▸
        convexHull_subset_affineSpan _ (openFace_subset_convexHull g hg)) hεe
    · omega
  exact ⟨g, ε, hs, heg, hcut g hs g subset_rfl _ hg hεC, hε, hg, hεC, hεe⟩

/-- **A subsurface that reaches the boundary covers the surface there.** If embedded triangles
`T₁` lie in an embedded surface `T` and near a point of theirs their boundary edges lie on the
boundary of `T`, then near that point they cover the same set as `T`. -/
theorem IsEmbedded.eventually_mem_iff_of_subset {T T₁ : Finset (Finset E)}
    (hT : IsEmbedded T id) (hsurf : IsSurface T) (hT₁ : IsEmbedded T₁ id)
    (hsub : ∀ t ∈ T₁, convexHull ℝ (t : Set E) ⊆ ⋃ s ∈ T, convexHull ℝ (s : Set E))
    {x : E} (hx : x ∈ ⋃ t ∈ T₁, convexHull ℝ (t : Set E))
    (hbd : ∀ᶠ y in 𝓝 x, y ∈ (⋃ e ∈ boundary T₁, convexHull ℝ (e : Set E)) →
      y ∈ ⋃ e ∈ boundary T, convexHull ℝ (e : Set E)) :
    ∀ᶠ y in 𝓝 x, (y ∈ ⋃ t ∈ T, convexHull ℝ (t : Set E)) ↔
      y ∈ ⋃ t ∈ T₁, convexHull ℝ (t : Set E) := by
  classical
  -- cut the surface by the faces of the triangles and by the point
  obtain ⟨R, hRef, -, hcarry⟩ := exists_isSurfaceRefinement_convexHull_inter hT hsurf ∅
    (U := ↑(insert {x} (T₁.biUnion powerset))) (Finset.finite_toSet _)
  have hR := hRef.isEmbedded
  have hcut : ∀ u ∈ insert ({x} : Finset E) (T₁.biUnion powerset), ∀ s ∈ R, ∀ g ⊆ s,
      ∀ z ∈ openFace g, z ∈ convexHull ℝ (u : Set E) →
      (g : Set E) ⊆ convexHull ℝ (u : Set E) := by
    intro u hu s hs g hgs z hzg hzu v hv
    obtain ⟨w, hw, hw₁, rfl⟩ := hzg
    refine hcarry s hs u (mem_coe.2 hu) (fun y => if y ∈ g then w y else 0)
      ⟨fun y => ?_, fun y hy => if_neg fun h => hy (hgs h), ?_⟩ ?_ v
      (by simpa [mem_coe.1 hv] using hw v hv)
    · split_ifs with hy; exacts [(hw y hy).le, le_rfl]
    · simp [Finset.sum_ite_mem, Finset.inter_eq_right.2 hgs, hw₁]
    · simpa [ite_smul, Finset.sum_ite_mem, Finset.inter_eq_right.2 hgs] using hzu
  have hface : ∀ t ∈ T₁, ∀ f ⊆ t, f ∈ insert ({x} : Finset E) (T₁.biUnion powerset) :=
    fun t ht f hf => mem_insert_of_mem (mem_biUnion.2 ⟨t, ht, mem_powerset.2 hf⟩)
  have hspace : ∀ {t}, t ∈ T₁ → convexHull ℝ (t : Set E) ⊆ ⋃ s ∈ R, convexHull ℝ (s : Set E) :=
    fun ht => (hsub _ ht).trans (Set.iUnion₂_subset hRef.subset_space)
  -- the point is a vertex, and a face that comes near it holds it
  obtain ⟨t₀, ht₀, hxt₀⟩ := Set.mem_iUnion₂.1 hx
  obtain ⟨s₀, hs₀, hxs₀⟩ := Set.mem_iUnion₂.1 (hspace ht₀ hxt₀)
  have hxR : ({x} : Finset E) ∈ hR.complex.faces := by
    obtain ⟨g, hgs, hg0, hxg⟩ := exists_mem_openFace hxs₀
    have hgx : g ⊆ {x} := fun v hv => by
      simpa using hcut {x} (mem_insert_self _ _) s₀ hs₀ g hgs x hxg (by simp) (mem_coe.2 hv)
    exact ⟨singleton_nonempty x, s₀, hs₀,
      (Finset.subset_singleton_iff.1 hgx).elim (fun h => absurd h hg0.ne_empty)
        fun h => h ▸ hgs⟩
  obtain ⟨U, hU, hxU, hstar⟩ :=
    exists_star_nhds hR.finite_complex hxR (x := x) (by rw [openFace_singleton]; rfl)
  let A : Finset E → Prop := fun s => ∃ t ∈ T₁, (s : Set E) ⊆ convexHull ℝ (t : Set E)
  -- at an edge near the point with an inner point in the triangles both sides are in them
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hbd
  have hedge : ∀ e ∈ edges R, ∀ m ∈ openFace e, m ∈ Metric.ball x r → ∀ t ∈ T₁,
      m ∈ convexHull ℝ (t : Set E) →
      (∃ s ∈ R, e ⊆ s ∧ A s) ∧ (e ∉ boundary R → ∀ s ∈ R, e ⊆ s → A s) := by
    intro e he m hm hmb t ht hmt
    obtain ⟨he2, se, hse, hese⟩ := mem_edges.1 he
    obtain ⟨f, hft, -, hmf⟩ := exists_mem_openFace hmt
    have hef : (e : Set E) ⊆ convexHull ℝ (f : Set E) :=
      hcut f (hface t ht f hft) se hse e hese m hm (openFace_subset_convexHull f hmf)
    have hmA : m ∈ affineSpan ℝ (e : Set E) :=
      convexHull_subset_affineSpan _ (openFace_subset_convexHull e hm)
    have hf2 : 2 ≤ f.card := by
      by_contra! h1
      have hf0 : 0 < f.card := by
        obtain ⟨w, -, hw, -⟩ := hmf
        exact (nonempty_of_sum_ne_zero (hw.trans_ne one_ne_zero)).card_pos
      obtain ⟨p, rfl⟩ := card_eq_one.1 (show f.card = 1 by omega)
      rw [coe_singleton, convexHull_singleton] at hef
      exact absurd he2 (Nat.ne_of_lt (Nat.lt_succ_of_le (card_le_one.2 fun a ha b hb =>
        (hef (mem_coe.2 ha)).trans (hef (mem_coe.2 hb)).symm)))
    -- the side towards a corner off the line
    have hside : ∀ t' ∈ T₁, f ⊆ t' → ∀ v ∈ t', v ∉ affineSpan ℝ (e : Set E) →
        ∃ (s : Finset E) (ε : ℝ), s ∈ R ∧ e ⊆ s ∧ (s : Set E) ⊆ convexHull ℝ (t' : Set E) ∧ 0 < ε ∧
          m + ε • (v - m) ∈ openFace s ∧ m + ε • (v - m) ∈ convexHull ℝ (t' : Set E) ∧
          m + ε • (v - m) ∉ affineSpan ℝ (e : Set E) := by
      intro t' ht' hft' v hv hve
      refine exists_triangle_towards hR (hspace ht') (hcut t' (hface t' ht' t' subset_rfl)) he hm ?_
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
      refine ⟨?_, add_smul_notMem hmA hve hε.1.ne'⟩
      exact (convex_convexHull ℝ _).add_smul_sub_mem
        (convexHull_mono (coe_subset.2 hft') (openFace_subset_convexHull f hmf))
        (subset_convexHull ℝ _ (mem_coe.2 hv)) ⟨hε.1.le, hε.2.le⟩
    obtain ⟨v, hv, hve⟩ := exists_notMem_affineSpan (hT₁.affineIndependent t ht)
      (hT₁.card_eq t ht) he2
    obtain ⟨s, ε, hs, hes, hst, hε, hεs, -, -⟩ := hside t ht hft v hv hve
    refine ⟨⟨s, hs, hes, t, ht, hst⟩, fun hb => ?_⟩
    -- a second triangle in them
    suffices h : ∃ s' ∈ R, e ⊆ s' ∧ A s' ∧ ∃ s'' ∈ R, e ⊆ s'' ∧ A s'' ∧ s' ≠ s'' by
      obtain ⟨s', hs', hes', hA', s'', hs'', hes'', hA'', hne⟩ := h
      intro u hu heu
      rcases eq_or_eq_of_subset hRef.isSurface.degree_le hs' hs'' hu hes' hes'' heu
        hne he2 with
        rfl | rfl
      exacts [hA', hA'']
    rcases (hT₁.card_eq t ht ▸ card_le_card hft : f.card ≤ 3).eq_or_lt with hf3 | hf3
    · -- inside a triangle: the opposite side
      obtain rfl : f = t := eq_of_subset_of_card_le hft (by rw [hT₁.card_eq t ht, hf3])
      obtain ⟨w, hw, hw₁, hwm⟩ := id hmf
      obtain ⟨s', ε', hs', hes', hst', hε', hεs', -, -⟩ := exists_triangle_towards hR
        (hspace ht) (hcut f (hface f ht f subset_rfl)) he hm (d := m - v) <| by
        have := eventually_add_smul_mem_convexHull hmf subset_rfl
          (d := fun z => w z - if z = v then 1 else 0)
          (by simp [Finset.sum_sub_distrib, hv, hw₁]) fun z hz hz' => absurd hz hz'
        filter_upwards [this.filter_mono (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self),
          self_mem_nhdsWithin] with ε hε (hε0 : 0 < ε)
        refine ⟨?_, ?_⟩
        · simpa [sub_smul, Finset.sum_sub_distrib, ite_smul, hv, hwm] using hε
        · rw [show m + ε • (m - v) = m + (-ε) • (v - m) by module]
          exact add_smul_notMem hmA hve (neg_ne_zero.2 hε0.ne')
      refine ⟨s, hs, hes, ⟨f, ht, hst⟩, s', hs', hes', ⟨f, ht, hst'⟩, fun hss => ?_⟩
      subst hss
      have hcomb : m ∈ openFace s := by
        have h := combo_mem_openFace (openFace_subset_convexHull s hεs') hεs
          (l := ε' / (ε + ε')) (by positivity) (by rw [div_le_one (by positivity)]; linarith)
        convert h using 1
        have : ε + ε' ≠ 0 := by positivity
        match_scalars <;> field_simp <;> ring
      have := card_le_card (Canon.subset_of_mem_openFace (hR.affineIndependent s hs) subset_rfl hes
        hcomb (openFace_subset_convexHull e hm))
      rw [hR.card_eq s hs, he2] at this
      omega
    · -- on an inner edge: the other triangle
      have hfe : f ∈ edges T₁ := mem_edges.2 ⟨by omega, t, ht, hft⟩
      obtain ⟨t', ht', hft', hne⟩ : ∃ t' ∈ T₁, f ⊆ t' ∧ t' ≠ t := by
        by_contra! hall
        have h1 : f ∈ boundary T₁ := TriangleSurface.mem_boundary.2 ⟨hfe, card_eq_one.2
          ⟨t, eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨ht, hft⟩, fun u hu =>
            hall u (mem_filter.1 hu).1 (mem_filter.1 hu).2⟩⟩⟩
        obtain ⟨g, hg, hmg⟩ := Set.mem_iUnion₂.1 (hball m hmb (Set.mem_iUnion₂.2
          ⟨f, h1, openFace_subset_convexHull f hmf⟩))
        obtain ⟨b, hbR, hmb'⟩ := Set.mem_iUnion₂.1 (hRef.boundary_subset_space g hg hmg)
        obtain ⟨hb2, sb, hsb, hbsb⟩ := mem_edges.1 (boundary_subset_edges hbR)
        exact hb (eq_of_subset_of_card_le (face_subset_of_mem (K := hR.complex)
          ⟨card_pos.1 (by omega), se, hse, hese⟩ ⟨card_pos.1 (by omega), sb, hsb, hbsb⟩ hm hmb')
          (by omega) ▸ hbR)
      have hAe : affineSpan ℝ (e : Set E) ≤ affineSpan ℝ (f : Set E) :=
        affineSpan_le.2 (hef.trans (convexHull_subset_affineSpan _))
      have hcorner : ∀ u ∈ T₁, f ⊆ u → ∃ w ∈ u, w ∉ affineSpan ℝ (f : Set E) := fun u hu _ =>
        exists_notMem_affineSpan (hT₁.affineIndependent u hu) (hT₁.card_eq u hu) (by omega)
      obtain ⟨w, hw, hwf⟩ := hcorner t ht hft
      obtain ⟨w', hw', hwf'⟩ := hcorner t' ht' hft'
      obtain ⟨s₁, ε₁, hs₁, hes₁, hst₁, hε₁, hεs₁, hεt, -⟩ :=
        hside t ht hft w hw fun h => hwf (hAe h)
      obtain ⟨s₂, ε₂, hs₂, hes₂, hst₂, -, hεs₂, -, -⟩ :=
        hside t' ht' hft' w' hw' fun h => hwf' (hAe h)
      refine ⟨s₁, hs₁, hes₁, ⟨t, ht, hst₁⟩, s₂, hs₂, hes₂, ⟨t', ht', hst₂⟩, fun hss => ?_⟩
      subst hss
      -- a triangle in both would lie in their common edge
      have hint : convexHull ℝ (t : Set E) ∩ convexHull ℝ (t' : Set E) ⊆
          affineSpan ℝ (f : Set E) := fun z hz => by
        have hz' : z ∈ convexHull ℝ ((t ∩ t' : Finset E) : Set E) := by
          simpa using hT₁.convexHull_inter t ht t' ht'
            ⟨by simpa using hz.1, by simpa using hz.2⟩
        have hle : (t ∩ t').card ≤ f.card := by
          by_contra! hlt
          have h3 : (t ∩ t').card = 3 := le_antisymm
            ((card_le_card inter_subset_left).trans (hT₁.card_eq t ht).le) (by omega)
          exact hne ((eq_of_subset_of_card_le inter_subset_right
            (by rw [hT₁.card_eq t' ht', h3])).symm.trans
            (eq_of_subset_of_card_le inter_subset_left (by rw [hT₁.card_eq t ht, h3])))
        rw [← eq_of_subset_of_card_le (subset_inter hft hft') hle] at hz'
        exact convexHull_subset_affineSpan _ hz'
      exact add_smul_notMem (convexHull_subset_affineSpan _ (openFace_subset_convexHull f hmf)) hwf
        hε₁.ne' (hint ⟨hεt, convexHull_min hst₂ (convex_convexHull ℝ _)
          (openFace_subset_convexHull _ hεs₁)⟩)
  -- a first triangle at the point
  obtain ⟨s₁, hs₁, hxs₁, hA₁⟩ : ∃ s ∈ R, x ∈ s ∧ A s := by
    obtain ⟨c, hc, hcx⟩ : ∃ c ∈ openFace t₀, c ≠ x := by
      obtain ⟨v, hv, hvx⟩ := exists_mem_ne (by rw [hT₁.card_eq t₀ ht₀]; norm_num : 1 < t₀.card) x
      obtain ⟨c, hc, hcV⟩ := exists_mem_openFace_inter (subset_convexHull ℝ _ (mem_coe.2 hv))
        isOpen_compl_singleton hvx
      exact ⟨c, hc, hcV⟩
    obtain ⟨ε, ⟨hεU, hεb⟩, hε0, hε1⟩ := (((eventually_nhdsGT_add_smul (hU.mem_nhds hxU) (c - x)).and
      (eventually_nhdsGT_add_smul (Metric.ball_mem_nhds x hr) (c - x))).and
      (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
    have hy : x + ε • (c - x) ∈ openFace t₀ := by
      convert combo_mem_openFace hxt₀ hc hε0 hε1.le using 1
      module
    obtain ⟨g, ⟨hg0, s, hs, hgs⟩, hxg, hyg⟩ :=
      hstar _ ⟨hR.complex_space.symm ▸ hspace ht₀ (openFace_subset_convexHull _ hy), hεU⟩
    have hxmem := singleton_subset_iff.1 hxg
    have hcard := card_le_card hgs
    rw [hR.card_eq s hs] at hcard
    rcases (show g.card = 1 ∨ g.card = 2 ∨ g.card = 3 by have := hg0.card_pos; omega) with
      h | h | h
    · obtain ⟨p, rfl⟩ := card_eq_one.1 h
      rw [openFace_singleton, ← mem_singleton.1 hxmem, Set.mem_singleton_iff,
        add_eq_left, smul_eq_zero, sub_eq_zero] at hyg
      exact absurd (hyg.resolve_left hε0.ne') hcx
    · obtain ⟨⟨u, hu, hgu, hA⟩, -⟩ := hedge g (mem_edges.2 ⟨h, s, hs, hgs⟩) _ hyg hεb t₀ ht₀
        (openFace_subset_convexHull _ hy)
      exact ⟨u, hu, hgu hxmem, hA⟩
    · obtain rfl := eq_of_subset_of_card_le hgs (by rw [hR.card_eq s hs, h])
      exact ⟨g, hs, hxmem, t₀, ht₀, hcut t₀ (hface t₀ ht₀ t₀ subset_rfl) g hs g subset_rfl _ hyg
        (openFace_subset_convexHull _ hy)⟩
  -- round the star
  have hall : ∀ s ∈ R, x ∈ s → A s := by
    intro s hs hxs
    have hpath := hRef.isSurface.star_connected x s₁ hs₁ hxs₁ s hs hxs
    clear hxs hs
    induction hpath with
    | refl => exact hA₁
    | @tail a b _ hab ih =>
      obtain ⟨ha, hb, e, he, hxe, hea, heb⟩ := hab
      rcases eq_or_ne a b with rfl | hne
      · exact ih
      obtain ⟨t, ht, hat⟩ := ih
      obtain ⟨m, hm, hmb⟩ := exists_mem_openFace_inter (t := e)
        (subset_convexHull ℝ _ (mem_coe.2 hxe)) Metric.isOpen_ball (Metric.mem_ball_self hr)
      refine (hedge e he m hm hmb t ht (convexHull_min ((coe_subset.2 hea).trans hat)
        (convex_convexHull ℝ _) (openFace_subset_convexHull e hm))).2 (fun hbd' => hne ?_) b hb heb
      exact card_le_one.1 (TriangleSurface.mem_boundary.1 hbd').2.le a (mem_filter.2 ⟨ha, hea⟩) b
        (mem_filter.2 ⟨hb, heb⟩)
  filter_upwards [hU.mem_nhds hxU] with y hyU
  refine ⟨fun hy => ?_, fun hy => ?_⟩
  · have hyR : y ∈ hR.complex.space := by
      rw [IsSurfaceRefinement.complex_space hRef hT, hT.complex_space]
      exact hy
    obtain ⟨g, ⟨-, s, hs, hgs⟩, hxg, hyg⟩ := hstar y ⟨hyR, hyU⟩
    obtain ⟨t, ht, hst⟩ := hall s hs (hgs (singleton_subset_iff.1 hxg))
    exact Set.mem_iUnion₂.2 ⟨t, ht, convexHull_min hst (convex_convexHull ℝ _)
      (convexHull_mono (coe_subset.2 hgs) (openFace_subset_convexHull g hyg))⟩
  · obtain ⟨t, ht, hyt⟩ := Set.mem_iUnion₂.1 hy
    exact hsub t ht hyt

end Canon.PLDisc
