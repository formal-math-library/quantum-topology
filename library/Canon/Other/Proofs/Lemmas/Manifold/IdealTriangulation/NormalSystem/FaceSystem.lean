import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.NormalSystem.DiscArc

/-!
# A normal curve system in a straightened face

A face is straightened along the charts of its three edges. There the arcs of a normal curve
system lift to disjoint arcs across the disc which make up all of its points in the closed disc:
at each point of the system on a side exactly one arc ends, the system being a graph there.

## Main results

* `Canon.IdealTriangulation.exists_straightDisc_charts`
* `Canon.IdealTriangulation.StraightDisc.exists_discArcs`
-/

noncomputable section

open Set Filter Metric Function Topology
open scoped Manifold ContDiff

namespace Canon.IdealTriangulation

open PlaneCurves

variable {S : MarkedSurface} {T : IdealTriangulation S} {f : Fin T.numFaces}

/-- A face is straightened along charts of the edges of its three sides. -/
theorem exists_straightDisc_charts (E : ∀ m, T.EdgeChart (T.side f m)) :
    ∃ D : T.StraightDisc f, ∀ m s ζ, ‖ζ‖ = 1 →
      D.toFun ζ = ((E m).halfBand (f, m) rfl).lift (s, 0) →
      ∃ G : ℂ → ℝ × ℝ, (∀ᶠ w in 𝓝 ζ, ContDiffAt ℝ ∞ G w) ∧ G ζ = (s, 0) ∧
        Bijective (fderiv ℝ G ζ) ∧ ∀ᶠ w in 𝓝[closedBall 0 1] ζ,
          0 ≤ (G w).2 ∧ ((E m).halfBand (f, m) rfl).lift (G w) = D.toFun w := by
  obtain ⟨F, hc, hi, him, hcl, hd, hdF, hG⟩ :=
    T.exists_straightFace f fun m => (E m).halfBand (f, m) rfl
  refine ⟨⟨F, hc, hi, him, hcl, hd, fun z hz => (hdF z hz).1, fun m hm => ?_⟩, hG⟩
  obtain ⟨B, hB⟩ := (E m).exists_sideBand (f, m) rfl hm
  have hlift : ∀ z : ℝ × ℝ, 0 ≤ z.2 →
      B.toHalfBand.lift z = ((E m).halfBand (f, m) rfl).lift z := fun z hz =>
    ((E m).halfBand (f, m) rfl).eq_lift hz (B.toHalfBand.lift_mem_closedSector hz) <| by
      rw [B.toHalfBand.face_lift hz, (E m).halfBand_eq (f, m) rfl z hz]
      exact hB z
  refine ⟨B, fun s ζ hζ he => ?_⟩
  obtain ⟨G, h1, h2, h3, h4⟩ := hG m s ζ hζ (he.trans (hlift (s, 0) le_rfl))
  exact ⟨G, h1, h2, h3, h4.mono fun w hw => ⟨hw.1, (hlift _ hw.1).trans hw.2⟩⟩

/-- An arc coming to an edge along a graph covers the graph over all small heights on its side. -/
lemma IsCrossingArc.eventually_graph_mem {γ : ℝ → S.punctured} (hγ : T.IsCrossingArc f γ)
    {X : Set S.punctured} (hγX : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ X) {k : Fin 3}
    (E : T.EdgeChart (T.side f k)) {t₀ s : ℝ} (ht₀ : t₀ = 0 ∨ t₀ = 1)
    (hs : E.toFun (s, 0) = γ t₀)
    (hsec : ∀ᶠ t in 𝓝[Ioo 0 1] t₀, (γ t : S.carrier) ∈ T.face f '' stdTriangleSector k)
    {g : ℝ → ℝ}
    (hg : ∀ᶠ z in 𝓝[univ ×ˢ E.heights] (s, 0), (E.toFun z ∈ X ↔ z.1 = g z.2)) :
    ∀ᶠ y in 𝓝[>] (0 : ℝ),
      E.toFun (g (E.sign (f, k) * y), E.sign (f, k) * y) ∈ γ '' Ioo 0 1 := by
  set σ := E.sign (f, k)
  have hσ2 : σ * σ = 1 := by rcases E.sign_eq (f, k) with h | h <;> simp [σ, h]
  have ht₀I : t₀ ∈ Icc (0 : ℝ) 1 := by rcases ht₀ with rfl | rfl <;> simp
  set c : ℝ → ℝ × ℝ := fun t => E.coord (γ t)
  have hev : ∀ᶠ t in 𝓝[Icc 0 1] t₀, E.toFun (c t) = γ t ∧ c t ∈ univ ×ˢ E.heights ∧
      ContinuousWithinAt c (Icc 0 1) t ∧ (c t).1 = g (c t).2 ∧
      (t ∈ Ioo (0 : ℝ) 1 → 0 < σ * (c t).2) := by
    have h1 := (E.eventually_nhds_iff (P := fun y => E.toFun (E.coord y) = y ∧
        E.coord y ∈ univ ×ˢ E.heights ∧ ContinuousAt E.coord y ∧
        (y ∈ X → (E.coord y).1 = g (E.coord y).2)) (E.axis_mem s)).2 <| by
      filter_upwards [hg, self_mem_nhdsWithin] with w hw hwd
      rw [E.coord_toFun hwd]
      exact ⟨rfl, hwd, (E.contMDiffAt_coord w hwd).continuousAt, hw.1⟩
    rw [hs] at h1
    filter_upwards [(hγ.contMDiffOn.continuousOn t₀ ht₀I).tendsto.eventually h1,
      nhdsWithin_le_nhds (eventually_nhdsWithin_iff.1 hsec), self_mem_nhdsWithin]
      with t ⟨htc, htd, htcont, htg⟩ hts htI
    exact ⟨htc, htd, htcont.comp_continuousWithinAt (hγ.contMDiffOn.continuousOn t htI),
      htg (hγX t htI), fun ht => (E.side_of_mem_sector (q := (f, k)) htd (htc.symm ▸ hts ht)).2⟩
  obtain ⟨η, hη, hηc⟩ := (nhdsWithin_hasBasis nhds_basis_closedBall _).eventually_iff.1 hev
  obtain ⟨t₁, ht₁, hseg, hopen⟩ : ∃ t₁, t₁ ∈ Ioo (0 : ℝ) 1 ∧
      uIcc t₀ t₁ ⊆ closedBall t₀ η ∩ Icc 0 1 ∧ ∀ t ∈ uIcc t₀ t₁, t ≠ t₀ → t ∈ Ioo (0 : ℝ) 1 := by
    rcases ht₀ with rfl | rfl
    · have h0 : 0 < min η (1 / 2) := lt_min hη (by norm_num)
      have hle := min_le_left η (1 / 2)
      have hhalf := min_le_right η (1 / 2)
      refine ⟨min η (1 / 2), ⟨h0, by linarith⟩, fun t ht => ?_, fun t ht hne => ?_⟩ <;>
        rw [uIcc_of_le h0.le] at ht
      · exact ⟨by rw [mem_closedBall, Real.dist_eq, abs_le]; constructor <;> linarith [ht.1, ht.2],
          ⟨ht.1, by linarith [ht.2]⟩⟩
      · exact ⟨ht.1.lt_of_ne' hne, by linarith [ht.2]⟩
    · have h0 : 0 < min η (1 / 2) := lt_min hη (by norm_num)
      have hle := min_le_left η (1 / 2)
      have hhalf := min_le_right η (1 / 2)
      refine ⟨1 - min η (1 / 2), ⟨by linarith, by linarith⟩, fun t ht => ?_, fun t ht hne => ?_⟩ <;>
        rw [uIcc_of_ge (by linarith)] at ht
      · exact ⟨by rw [mem_closedBall, Real.dist_eq, abs_le]; constructor <;> linarith [ht.1, ht.2],
          ⟨by linarith [ht.1], ht.2⟩⟩
      · exact ⟨by linarith [ht.1], ht.2.lt_of_ne hne⟩
  set ν : ℝ → ℝ := fun t => σ * (c t).2
  have hν0 : ν t₀ = 0 := by simp [ν, c, ← hs, E.coord_toFun (E.axis_mem s)]
  have hν1 : 0 < ν t₁ := (hηc (hseg right_mem_uIcc)).2.2.2.2 ht₁
  have hνc : ContinuousOn ν (uIcc t₀ t₁) := fun t ht =>
    continuousWithinAt_const.mul (((hηc (hseg ht)).2.2.1.mono
      fun u hu => (hseg hu).2).snd)
  filter_upwards [Ioo_mem_nhdsGT hν1] with y hy
  obtain ⟨t, ht, hty⟩ := intermediate_value_uIcc hνc
    (show y ∈ uIcc (ν t₀) (ν t₁) by rw [hν0, uIcc_of_le hν1.le]; exact Ioo_subset_Icc_self hy)
  obtain ⟨htc, -, -, htg, -⟩ := hηc (hseg ht)
  refine ⟨t, hopen t ht fun he => hy.1.ne' (by rw [← hty, he, hν0]), ?_⟩
  rw [← htc, ← hty, show σ * ν t = (c t).2 by rw [← mul_assoc, hσ2, one_mul]]
  exact congrArg E.toFun (Prod.ext htg rfl)

namespace StraightDisc

variable (D : T.StraightDisc f) (E : ∀ m, T.EdgeChart (T.side f m))

/-- In a face straightened along charts, disjoint crossing arcs that make up a closed set in the
open face, which is a graph across each edge, lift to disjoint arcs across the disc that make up
that set in the closed disc. -/
theorem exists_discArcs
    (hband : ∀ m s ζ, ‖ζ‖ = 1 → D.toFun ζ = ((E m).halfBand (f, m) rfl).lift (s, 0) →
      ∃ G : ℂ → ℝ × ℝ, (∀ᶠ w in 𝓝 ζ, ContDiffAt ℝ ∞ G w) ∧ G ζ = (s, 0) ∧
        Bijective (fderiv ℝ G ζ) ∧ ∀ᶠ w in 𝓝[closedBall 0 1] ζ,
          0 ≤ (G w).2 ∧ ((E m).halfBand (f, m) rfl).lift (G w) = D.toFun w)
    {X : Set S.punctured} (hX : IsClosed X)
    (hgraph : ∀ m (x : ℝ), (E m).toFun (x, 0) ∈ X → ∃ (g : ℝ → ℝ) (W : Set ℝ), IsOpen W ∧
      (0 : ℝ) ∈ W ∧ ContDiffOn ℝ ∞ g W ∧ g 0 = x ∧
      ∀ᶠ z in 𝓝[univ ×ˢ (E m).heights] (x, 0), ((E m).toFun z ∈ X ↔ z.1 = g z.2))
    {n : ℕ} {γ : Fin n → ℝ → S.punctured} (hγ : ∀ i, T.IsCrossingArc f (γ i))
    (hd : Pairwise (Disjoint on fun i => γ i '' Ioo 0 1))
    (hcov : ⋃ i, γ i '' Ioo 0 1 = X ∩ {x : S.punctured | (x : S.carrier) ∈ T.openFace f}) :
    ∃ u : Fin n → ℝ → ℂ, (∀ i, IsInteriorSmoothDiscArc (u i)) ∧
      Pairwise (Disjoint on fun i => u i '' Icc 0 1) ∧
      (∀ i, ∃ k l, k ≠ l ∧ D.toFun (u i 0) ∈ stdTriangleSide k ∧
        D.toFun (u i 1) ∈ stdTriangleSide l) ∧
      ⋃ i, u i '' Icc 0 1 = closedBall 0 1 ∩ D.disc ⁻¹' (Subtype.val '' X) := by
  classical
  have hγX : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, γ i t ∈ X := fun i t ht => by
    refine hX.closure_subset_iff.2 (?_ : γ i '' Ioo 0 1 ⊆ X)
      (((hγ i).contMDiffOn.continuousOn t ht).mono Ioo_subset_Icc_self |>.mem_closure_image ?_)
    · exact fun y hy => (hcov.subset (mem_iUnion.2 ⟨i, hy⟩)).1
    · rwa [closure_Ioo zero_ne_one]
  choose u hu hus hud using fun i => D.exists_interiorDiscArc E hband hgraph (hγ i) (hγX i)
  have hball : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, u i t ∈ closedBall (0 : ℂ) 1 := fun i t ht => by
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h
    · simp [(hu i).norm_zero]
    · simp [(hu i).norm_one]
    · exact ball_subset_closedBall ((hu i).mapsTo h)
  have hinner : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, u i t ∈ ball (0 : ℂ) 1 → t ∈ Ioo (0 : ℝ) 1 :=
    fun i t ht h => by
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h'
      · simp [(hu i).norm_zero] at h
      · simp [(hu i).norm_one] at h
      · exact h'
  refine ⟨u, hu, fun i j hij => disjoint_left.2 ?_, hus, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩ ⟨r, hr, he⟩
    have hpt : γ j r = γ i t := Subtype.ext (by rw [← hud j r hr, he, hud i t ht])
    by_cases hin : u i t ∈ ball (0 : ℂ) 1
    · exact (hd hij).ne_of_mem (mem_image_of_mem _ (hinner i t ht hin))
        (mem_image_of_mem _ (hinner j r hr (he.symm ▸ hin))) hpt.symm
    -- two arcs ending at one point of a side would share the graph near it
    have hend : ∀ {l x}, x ∈ Icc (0 : ℝ) 1 → u l x ∉ ball (0 : ℂ) 1 → x = 0 ∨ x = 1 :=
      fun {l x} hx hn => by
        rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hx with h | h | h
        exacts [.inl h, .inr h, absurd ((hu l).mapsTo h) hn]
    have hside : ∀ {l x}, (x = 0 ∨ x = 1) → ∃ k, D.toFun (u l x) ∈ stdTriangleSide k ∧
        ∀ᶠ t in 𝓝[Ioo 0 1] x, (γ l t : S.carrier) ∈ T.face f '' stdTriangleSector k := by
      intro l x hx
      have hx' : x ∈ Icc (0 : ℝ) 1 := by rcases hx with rfl | rfl <;> simp
      obtain ⟨a, b, -, ha, hb, hsa, hsb⟩ := (hγ l).exists_sides
      have key : ∀ {a : Fin 3}, (∀ᶠ t in 𝓝[Ioo 0 1] x,
          (γ l t : S.carrier) ∈ T.face f '' stdTriangleSector a) →
          D.toFun (u l x) ∈ stdTriangleSide a := fun {a} hsa => by
        have : (𝓝[Ioo (0 : ℝ) 1] x).NeBot := by
          rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo zero_ne_one]
          exact hx'
        have hlim : Tendsto (fun t => D.toFun (u l t)) (𝓝[Ioo 0 1] x) (𝓝 (D.toFun (u l x))) :=
          ((D.continuousOn (u l x) (hball l x hx')).tendsto.comp (tendsto_nhdsWithin_iff.2
            ⟨((hu l).continuousOn x hx').tendsto.mono_left (nhdsWithin_mono x Ioo_subset_Icc_self),
              eventually_nhdsWithin_of_forall fun t ht => hball l t (Ioo_subset_Icc_self ht)⟩))
        have hmem : D.toFun (u l x) ∈ stdTriangleClosedSector a := by
          refine (isCompact_stdTriangleClosedSector a).isClosed.mem_of_tendsto hlim ?_
          filter_upwards [hsa, self_mem_nhdsWithin] with t ht htI
          obtain ⟨w, hw, hwe⟩ := ht
          rw [← hud l t (Ioo_subset_Icc_self htI)] at hwe
          rw [← T.face_injOn f hw.1
            (D.image_ball ▸ mem_image_of_mem _ ((hu l).mapsTo htI)) hwe]
          exact stdTriangleSector_subset_closedSector a hw
        obtain ⟨m, hm⟩ := exists_mem_stdTriangleSide (D.toFun_sphere (z := u l x) (by
          rcases hx with rfl | rfl
          exacts [mem_sphere_zero_iff_norm.2 (hu l).norm_zero,
            mem_sphere_zero_iff_norm.2 (hu l).norm_one])) fun v hv =>
          (γ l x).2 (by
            rw [← hud l x hx', StraightDisc.disc, hv]
            exact T.face_vertex_mem_marked f v)
        rwa [eq_of_mem_side_of_mem_closedSector hm hmem] at hm
      rcases hx with rfl | rfl
      · rw [← nhdsWithin_Ioo_eq_nhdsGT zero_lt_one] at hsa
        exact ⟨a, key hsa, hsa⟩
      · rw [← nhdsWithin_Ioo_eq_nhdsLT zero_lt_one] at hsb
        exact ⟨b, key hsb, hsb⟩
    obtain ⟨k, hk, hks⟩ := hside (l := i) (hend ht hin)
    obtain ⟨k', hk', hks'⟩ := hside (l := j) (hend hr (he.symm ▸ hin))
    rw [he] at hk'
    obtain rfl : k' = k := by_contra fun hne =>
      (disjoint_stdTriangleSide hne).notMem_of_mem_left hk' hk
    obtain ⟨s, hs⟩ := (E k').exists_axis (x := γ i t)
      (hud i t ht ▸ (T.face_side f k').mapsTo hk)
    obtain ⟨g, W, -, -, -, -, hg⟩ := hgraph k' s (hs.symm ▸ hγX i t ht)
    obtain ⟨y, hy, hy'⟩ := (((hγ i).eventually_graph_mem (hγX i) (E k') (hend ht hin) hs hks hg).and
      ((hγ j).eventually_graph_mem (hγX j) (E k') (hend hr (he.symm ▸ hin))
        (hs.trans hpt.symm) hks' hg)).exists
    exact (hd hij).ne_of_mem hy hy' rfl
  · refine Subset.antisymm (iUnion_subset fun i => ?_) ?_
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨hball i t ht, γ i t, hγX i t ht, (hud i t ht).symm⟩
    rintro z ⟨hz, x, hx, hxz⟩
    set Z := ⋃ i, u i '' Icc 0 1
    have hopen : ∀ v ∈ ball (0 : ℂ) 1, D.disc v ∈ Subtype.val '' X → v ∈ Z := by
      rintro v hv ⟨y, hy, hyv⟩
      obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 (hcov.superset
        ⟨hy, show (y : S.carrier) ∈ T.openFace f from hyv ▸ D.disc_mem_openFace hv⟩)
      rw [← hud i t (Ioo_subset_Icc_self ht)] at hyv
      exact mem_iUnion.2 ⟨i, t, Ioo_subset_Icc_self ht, D.injOn_disc ((hu i).mapsTo ht) hv hyv⟩
    by_cases hzb : z ∈ ball (0 : ℂ) 1
    · exact hopen z hzb ⟨x, hx, hxz⟩
    -- a point on a side is a limit of points over the graph in the face
    have hzs : ‖z‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 hz)
      (not_lt.1 fun h => hzb (mem_ball_zero_iff.2 h))
    obtain ⟨m, hm⟩ := exists_mem_stdTriangleSide
      (D.toFun_sphere (z := z) (mem_sphere_zero_iff_norm.2 hzs))
      fun v hv => x.2 (by
        rw [hxz, StraightDisc.disc, hv]
        exact T.face_vertex_mem_marked f v)
    obtain ⟨s, hs⟩ := (E m).exists_axis (x := x) (hxz ▸ (T.face_side f m).mapsTo hm)
    obtain ⟨g, W, hW, hW0, hg, hg0, hgev⟩ := hgraph m s (hs.symm ▸ hx)
    set σ := (E m).sign (f, m)
    have hσ2 : σ * σ = 1 := by rcases (E m).sign_eq (f, m) with h | h <;> simp [σ, h]
    set B := (E m).halfBand (f, m) rfl
    set p : ℝ → ℝ × ℝ := fun y => (g (σ * y), σ * y)
    have hpc : ContinuousAt p 0 := by
      refine ContinuousAt.prodMk ?_ (continuousAt_const.mul continuousAt_id)
      have := (hg 0 hW0).continuousWithinAt.continuousAt (hW.mem_nhds hW0)
      exact ContinuousAt.comp (g := g) (by rwa [mul_zero]) (continuousAt_const.mul continuousAt_id)
    have hp0 : p 0 = (s, 0) := by simp [p, hg0]
    have hpd : ∀ y, 0 < y → p y ∈ univ ×ˢ (E m).heights ∧ 0 < (σ • p y).2 := fun y hy => by
      have h : σ * (σ * y) = y := by rw [← mul_assoc, hσ2, one_mul]
      exact ⟨⟨trivial, (E m).mem_heights _ rfl _ (h.symm ▸ hy.le)⟩, by simpa [p, h] using hy⟩
    have hpt : Tendsto p (𝓝[>] 0) (𝓝[univ ×ˢ (E m).heights] (s, 0)) :=
      tendsto_nhdsWithin_iff.2 ⟨hp0 ▸ hpc.continuousWithinAt.tendsto,
        eventually_nhdsWithin_of_forall fun y hy => (hpd y hy).1⟩
    set F : ℂ → ℂ := fun v => planeToComplex (D.toFun v)
    have hFi : InjOn F (closedBall 0 1) := planeToComplex.injective.comp_injOn D.injOn
    set v : ℝ → ℂ := fun y => invFunOn F (closedBall 0 1) (planeToComplex (B.lift (σ • p y)))
    have hv : ∀ y, 0 < y → v y ∈ ball (0 : ℂ) 1 ∧ D.disc (v y) = ((E m).toFun (p y) : S.carrier) :=
      fun y hy => by
        obtain ⟨a, ha, hae⟩ := D.image_ball.superset (B.lift_mem_sector (hpd y hy).2).1
        have hva : v y = a := by
          show invFunOn F (closedBall 0 1) (planeToComplex (B.lift (σ • p y))) = a
          rw [show planeToComplex (B.lift (σ • p y)) = F a from congrArg planeToComplex hae.symm]
          exact hFi.leftInvOn_invFunOn (ball_subset_closedBall ha)
        refine ⟨hva.symm ▸ ha, ?_⟩
        rw [hva, StraightDisc.disc, hae, B.face_lift (hpd y hy).2.le,
          (E m).halfBand_eq (f, m) rfl _ (hpd y hy).2.le, smul_smul, hσ2, one_smul]
    have hzlift : D.toFun z = B.lift (σ • p 0) := by
      refine (T.face_side f m).injOn hm (hp0 ▸ by simpa using B.lift_mem_side (σ * s)) ?_
      rw [B.face_lift (by simp [hp0]), (E m).halfBand_eq (f, m) rfl _ (by simp [hp0]), smul_smul,
        hσ2, one_smul, hp0, hs, hxz]
      rfl
    have hvt : Tendsto v (𝓝[>] 0) (𝓝 z) := by
      have hinv := continuousOn_invFunOn_of_isCompact (isCompact_closedBall (0 : ℂ) 1)
        (planeToComplex.continuous.comp_continuousOn D.continuousOn) hFi
      have hl : Tendsto (fun y => planeToComplex (B.lift (σ • p y))) (𝓝[>] 0) (𝓝 (F z)) := by
        show Tendsto _ _ (𝓝 (planeToComplex (D.toFun z)))
        rw [hzlift]
        exact (planeToComplex.continuous.tendsto _).comp
          ((B.continuousOn_lift (σ • p 0) (by simp [hp0])).tendsto.comp (tendsto_nhdsWithin_iff.2
            ⟨(hpc.const_smul σ).continuousWithinAt.tendsto,
              eventually_nhdsWithin_of_forall fun y hy => (hpd y hy).2.le⟩))
      have hmem : ∀ᶠ y in 𝓝[>] (0 : ℝ),
          planeToComplex (B.lift (σ • p y)) ∈ F '' closedBall 0 1 := by
        filter_upwards [self_mem_nhdsWithin] with y hy
        obtain ⟨a, ha, hae⟩ := D.image_closedBall.superset
          (stdTriangleInterior_subset (B.lift_mem_sector (hpd y hy).2).1)
        exact ⟨a, ha, congrArg planeToComplex hae⟩
      have h := (hinv (F z) ⟨z, hz, rfl⟩).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hl, hmem⟩)
      rwa [show invFunOn (planeToComplex ∘ D.toFun) (closedBall 0 1) (F z) = z from
        hFi.leftInvOn_invFunOn hz] at h
    have hZ : IsClosed Z :=
      isClosed_iUnion_of_finite fun i =>
        (isCompact_Icc.image_of_continuousOn (hu i).continuousOn).isClosed
    refine hZ.mem_of_tendsto hvt ?_
    filter_upwards [hpt.eventually hgev, self_mem_nhdsWithin] with y hy hy0
    obtain ⟨hvb, hvd⟩ := hv y hy0
    exact hopen _ hvb ⟨_, hy.2 rfl, hvd.symm⟩

end StraightDisc

end Canon.IdealTriangulation

end
