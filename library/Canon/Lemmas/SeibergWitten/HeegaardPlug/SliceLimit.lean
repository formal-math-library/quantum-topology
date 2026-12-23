/-
The limits of the slices of the surface of a disc.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SurfaceMotion

/-!
# The limits of the slices of the surface of a disc

At its ends a holomorphic disc tends to tuples of points on the curves of the diagram. So the slices
of its surface tend to closed sets there, except near the short orbit. Off the handles these sets
are the lines of the points.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.exists_limit_slice`
-/

open Complex Filter FloerAnalysis HeegaardFloer Manifold Metric Set SymmetricProductSpace Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug.AlignedField.IsGuided

variable {M S : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M}
  {ι : S → M} {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)}
  {T L w d : ℝ} {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {K κ ℓ η ς : ℝ} {G : ℝ → ExactField o}
  {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ} {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ}
  {f : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {x y z : SymmetricProductSpace S g}

/-- **The slices of the surface of a disc** tend to the arcs over each end, off the short orbit. Off
the handles these arcs are the lines of the points of the end. -/
theorem exists_limit_slice (hD : IsPlugDiagram a b c T)
    (hG : N.IsGuided K κ ℓ η (fun ζ => stripForm f (ζ.re, ζ.im)) G ξ V) (hκ : 0 < κ) (hℓ : 0 < ℓ)
    (hμ : 0 < μ) (hd : 0 ≤ d) (hε : ε ∈ Ioo 0 (1 / 2)) (hB : H.radius 1 < B) (hA : IsClosed A)
    (hFA : ∀ q ∈ F.page.source, q.2 ∈ Ioo (1 + ε) (2 - ε) → F.page q ∉ A)
    (hf : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y f)
    (hfe : HasExponentialEnds 𝓘(ℝ, Fin g → ℂ) f x y) (hς : ς = 1 ∧ z = y ∨ ς = -1 ∧ z = x) :
    let X := N.surface (fun ζ => stripForm f (ζ.re, ζ.im)) ξ
    ∃ L : Fin g ⊕ Fin g → ℝ → ℂ,
      (∀ j, ∀ t ∈ Ico 0 (N.delay j), Tendsto (fun s => ξ j (ς * s, t)) atTop (𝓝 (L j t))) ∧
      let Z := N.arcs (fun _ => z) L
      IsClosed Z ∧ Disjoint Z (F.short.image F.short.radius) ∧
      (∀ p ∈ points z, ∀ t ∈ Icc (1 + ε) (2 - ε), F.page (p, t) ∈ Z) ∧
      (∀ y ∈ Z \ A, ∃ p ∈ points z, ∃ t ∈ Icc (1 + ε) (2 - ε), F.page (p, t) = y) ∧
      ∀ r > 0, ∀ O ∈ 𝓝ˢ (diagonal M), ∀ᶠ t in atTop,
        (∀ y ∉ F.short.image r, (ς * t, y) ∈ X → ∃ y' ∈ Z, (y, y') ∈ O) ∧
          ∀ y' ∈ Z, ∃ y, (ς * t, y) ∈ X ∧ (y, y') ∈ O := by
  intro X
  have hς1 : ς = 1 ∨ ς = -1 := hς.imp And.left And.left
  have hB0 : H.radius 0 < B := (H.strictMono_radius zero_lt_one).trans hB
  have hz : z ∈ torus (range ∘ a) := by
    rcases hς with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact hf.2.1 ⟨I, by simp⟩ rfl ▸ hf.2.2.1 ⟨I, by simp⟩ (by simp) (by simp)
    · exact hf.1 ⟨-I, by simp⟩ rfl ▸ hf.2.2.1 ⟨-I, by simp⟩ (by simp) (by simp)
  have hzc {p : S} (hp : p ∈ points z) : p ∉ c.symm '' closedBall 0 1 := by
    obtain ⟨q, hq, rfl⟩ := hz
    obtain ⟨i, rfl⟩ := mem_points_mk.1 hp
    exact fun h => disjoint_left.1 (hD.disjoint_lower i) (hq i)
      (image_mono (closedBall_subset_closedBall one_le_two) h)
  have hz0 {p : S} (hp : p ∈ points z) : p ≠ c.symm 0 :=
    fun h => hzc hp (h ▸ mem_image_of_mem _ (mem_closedBall_self zero_le_one))
  have ht' {t : ℝ} (ht : t ∈ Icc (1 + ε) (2 - ε)) : t ∈ Ioo (1 : ℝ) 2 :=
    ⟨by linarith [ht.1, hε.1], by linarith [ht.2, hε.1]⟩
  -- the limits of the lines behind the pages
  choose L hL using fun j => (hG.isGuide j).exists_hasExpLimit hκ hς1
  have hLt (j : Fin g ⊕ Fin g) {t : ℝ} (ht : t ∈ Ico 0 (N.delay j)) :
      Tendsto (fun s => ξ j (ς * s, t)) atTop (𝓝 (L j t)) :=
    (hL j _ subset_rfl).tendsto hκ hς1 ⟨by linarith [ht.1], ht.2⟩
  have hLc (j : Fin g ⊕ Fin g) : ContinuousOn (L j) (Ico 0 (N.delay j)) :=
    (hL j _ subset_rfl).contDiffOn_limit.continuousOn.comp
      (f := fun t : ℝ => ((0 : ℝ), t)) (by fun_prop) fun t ht => ⟨trivial, by linarith [ht.1], ht.2⟩
  have hLD (j : Fin g ⊕ Fin g) {t : ℝ} (ht : t ∈ Ico 0 (N.delay j)) :
      (L j t, t) ∈ lineDomain δ μ (-δ) (N.delay j) :=
    hG.mem_lineDomain_of_lt j hμ ht (hG.abs_im_limit_lt hμ ht (hLt j ht))
  have hL0 (j : Fin g ⊕ Fin g) {t : ℝ} (ht : t ∈ Ico (N.delay j - μ) (N.delay j)) : L j t = 0 := by
    have hj : μ < N.delay j := by nlinarith [N.lt_delay j]
    refine tendsto_nhds_unique (hLt j ⟨by linarith [ht.1], ht.2⟩) ?_
    simp only [(hG.isGuide j).curve_eq_zero _ t ht, tendsto_const_nhds]
  have hZF : Disjoint (N.arcs (fun _ => z) L) (F.short.image F.short.radius) := by
    rw [disjoint_left]
    rintro _ ((⟨t, ht, p, hp, rfl⟩ | ⟨j, t, ht, rfl⟩) | ⟨j, r, hr, rfl⟩)
    · rintro ⟨q, hq, h⟩
      exact PlugField.page_ne_short hD.lt hD.irrational ((closedBall_subset_closedBall
        one_le_two).trans hD.closedBall_subset) (hzc hp) (ht' ht) hq h.symm
    · exact N.line_notMem_short hD.lt hD.irrational hμ hd j (hLD j ht)
    · have hδ : 0 < δ * Real.exp (-2 * max 0 0 / μ) :=
        (abs_nonneg _).trans_lt (hLD j ⟨le_rfl, N.delay_pos hμ hd j⟩).2
      exact N.axis_notMem_short hD.lt hD.irrational hμ hd (by simpa using hδ) j
        ⟨hr.1, hr.2.trans_lt hB0⟩
  refine ⟨L, fun j t ht => hLt j ht, ?_, hZF, fun p hp t ht => .inl (.inl ⟨t, ht, p, hp, rfl⟩), ?_,
    fun r hr O hO => ?_⟩
  · -- the arcs are closed
    have h1 : IsClosed {y | ∃ t ∈ Icc (1 + ε) (2 - ε), ∃ p ∈ points z, F.page (p, t) = y} := by
      obtain ⟨q, -, rfl⟩ := hz
      have h1 : IsClosed (⋃ i, (fun t => F.page (q i, t)) '' Icc (1 + ε) (2 - ε)) :=
        isClosed_iUnion_of_finite fun i => (isCompact_Icc.image_of_continuousOn fun t ht =>
          (ContinuousAt.comp (g := F.page) (f := fun t : ℝ => (q i, t)) (F.page.continuousAt
            (PlugField.mem_page_source_of_mem_Ioo (hz0 (mem_points_mk.2 ⟨i, rfl⟩)) (ht' ht)))
              (by fun_prop)).continuousWithinAt).isClosed
      convert h1 using 1
      ext y
      simp only [mem_ofPred_eq, mem_iUnion, mem_image, mem_points_mk]
      exact ⟨fun ⟨t, ht, _, ⟨i, rfl⟩, h⟩ => ⟨i, t, ht, h⟩,
        fun ⟨i, t, ht, h⟩ => ⟨t, ht, _, ⟨i, rfl⟩, h⟩⟩
    have h2 (j : Fin g ⊕ Fin g) := (N.isClosed_lines j (ξ := fun p => L j p.2) hμ hB
      ((hLc j).comp continuousOn_snd fun p hp => hp.2) (fun _ t ht => hLD j ht)
      (fun _ t ht => hL0 j ht)).preimage (f := fun y : M => ((0 : ℝ), y)) (by fun_prop)
    convert h1.union (isClosed_iUnion_of_finite h2) using 1
    ext y
    simp only [arcs, mem_union, mem_iUnion, mem_preimage, mem_ofPred_eq, exists_or, or_assoc]
  · -- off the handles
    rintro y ⟨(⟨t, ht, p, hp, rfl⟩ | ⟨j, t, ht, rfl⟩) | ⟨j, r, hr, rfl⟩, hyA⟩
    · exact ⟨p, hp, t, ht, rfl⟩
    · refine absurd ?_ hyA
      have h1 : ContinuousWithinAt (fun t => N.line j (L j t, t)) (Ico 0 (N.delay j)) t :=
        ((N.isLineStrip j).contMDiffAt _ (hLD j ht)).continuousAt.comp_continuousWithinAt
          (f := fun t => (L j t, t)) ((hLc j t ht).prodMk continuousWithinAt_id)
      refine hA.mem_of_frequently_of_tendsto (b := 𝓝[Ioo 0 (N.delay j)] t) ?_
        (h1.mono Ioo_subset_Ico_self)
      have h2 : (𝓝[Ioo 0 (N.delay j)] t).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo (ht.1.trans_lt ht.2).ne]
        exact Ico_subset_Icc_self ht
      exact (eventually_mem_nhdsWithin.mono fun t ht =>
        N.line_mem j _ (hLD j (Ioo_subset_Ico_self ht)) ht.1).frequently
    · exact absurd (N.handle_subset j ((N.handle j).map_source (N.axis_mem_source j
        (by rw [abs_of_nonneg hr.1]; exact hr.2.trans_lt hB0)))) hyA
  · -- the slices
    let E : Set M := F.short.image (min r F.short.radius)
    have hmono {r r' : ℝ} (h : r ≤ r') : F.short.image r ⊆ F.short.image r' :=
      image_mono fun p hp => lt_of_lt_of_le (b := r) hp h
    obtain ⟨C, hC⟩ := PlugField.exists_le_height (F := F) (by linarith [hD.lt])
      (lt_min hr F.short.radius_pos) (min_le_right r _)
    obtain ⟨C', hC', -⟩ := F.exists_height_le (by linarith [hD.lt])
    obtain ⟨L', hL', h1⟩ := hG.exists_isSmallMotion_end hD hκ hℓ hμ hd hε hB0 hFA (V := ∅) (by simp)
      (by simp) hO one_pos hς1 hz (by
        rcases hς with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [by simpa only [one_mul] using hfe.2, by simpa only [neg_one_mul] using hfe.1])
      (fun W hW => by
        rcases hς with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simpa only [one_mul] using StripDisc.exists_mapsTo_halfStrip_top hf hW
        · simpa only [neg_one_mul] using StripDisc.exists_mapsTo_halfStrip_bot hf hW)
      (E := E) (C := |C| + |C'|) (fun q hq hqE => by
        have h1 := hC q hq hqE
        have h2 := hC' q hq
        rcases hς1 with rfl | rfl
        · linarith [neg_abs_le C, abs_nonneg C']
        · linarith [le_abs_self C', abs_nonneg C]) (hmono (min_le_right _ _))
    have h2 : N.arcs (fun _ => z) L' = N.arcs (fun _ => z) L := by
      have h2 (j : Fin g ⊕ Fin g) {t : ℝ} (ht : t ∈ Ico 0 (N.delay j)) : L' j t = L j t :=
        tendsto_nhds_unique (hL' j t ht) (hLt j ht)
      ext y
      refine or_congr (or_congr .rfl (exists_congr fun j => exists_congr fun t =>
        and_congr_right fun ht => by rw [h2 j ht])) .rfl
    filter_upwards [h1] with t ht
    obtain ⟨φ, -, hφb, hφO, hφE, hφX⟩ := ht _ (.inr rfl)
    rw [h2] at hφX
    have h3 : t ≤ ς * (ς * t) := le_of_eq (by rcases hς1 with rfl | rfl <;> ring)
    refine ⟨fun y hy hyX => ⟨_, (hφX _ h3 y fun h => hy (hmono (min_le_left _ _) h)).1 hyX,
      hφO _ _⟩, fun y' hy' => ?_⟩
    obtain ⟨y, rfl⟩ := (hφb (ς * t)).2 y'
    refine ⟨y, (hφX _ h3 y fun h => ?_).2 hy', hφO _ _⟩
    have h4 := hmono (min_le_right _ _) h
    exact disjoint_left.1 hZF hy' (by rwa [hφE _ y (.inr h4)])

end SeibergWitten.HeegaardPlug.AlignedField.IsGuided
