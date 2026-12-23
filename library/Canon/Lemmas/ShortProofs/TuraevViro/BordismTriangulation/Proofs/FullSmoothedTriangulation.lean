/-
A triangulation of a collapsed cobordism extending the two ends, with a full boundary.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.Proofs.FullBoundary
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.Proofs.SmoothedTriangulation

/-!
# Triangulations of a collapsed cobordism with a full boundary

A triangulation of the collapsed cobordism that extends the two ends can be taken with the boundary
a full subcomplex: a simplex all of whose vertices lie on the two ends is a simplex of one of
them.  In particular no edge joins two boundary vertices without lying in the boundary.

Route: star the simplices that spoil fullness and smooth the open tetrahedra again.

## Main results

* `ShortProofs.TuraevViroExtended.exists_fullSmoothedTriangulation`
-/

open Set Function Topology BordismB TuraevViro Manifold
open scoped Manifold

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {N : ClosedOrientedManifold 1} {reversed : Bool} {ι : Type} {p : ι → N.carrier}
  {S S' : BordismB (ClosedOrientedManifold.empty 1) N} (W : BordismB.TwoBordism S S')
  {T : SurfaceTriangulation reversed S p} {T' : SurfaceTriangulation reversed S' p}

/-- **A triangulation of the collapsed cobordism with a full boundary extending the two ends.** -/
theorem exists_fullSmoothedTriangulation (hagree : T.AgreeOnCircles T')
    (hno : T.HaveNoCommonChord T') :
    ∃ (U : TriangulationB W.Collapsed)
      (src : Fin T.triangulation.numVertices → Fin U.numVertices)
      (tgt : Fin T'.triangulation.numVertices → Fin U.numVertices),
      StrictMono src ∧ StrictMono tgt ∧
      U.IsSmoothlyOrientable (orientBy reversed W.orientation) (Quot.mk _) 3 ∧
      (∀ t ∈ T.triangulation.faces, t.image src ∈ U.faces) ∧
      (∀ t ∈ T'.triangulation.faces, t.image tgt ∈ U.faces) ∧
      (∀ t ∈ T.triangulation.faces, ∀ t' ∈ T'.triangulation.faces,
        t.image src = t'.image tgt → T.OnCircles t) ∧
      (∀ s ∈ U.faces, (∀ v ∈ s, v ∈ range src ∨ v ∈ range tgt) →
        (∃ t ∈ T.triangulation.faces, t.image src = s) ∨
          ∃ t ∈ T'.triangulation.faces, t.image tgt = s) ∧
      (∀ (s : Finset (Fin U.numVertices)) (z : U.complex.stdRealization),
        (∀ v, 0 < (z : Fin U.numVertices → ℝ) v ↔ v ∈ s) →
          (U.toHomeomorph z ∈ TopManifold.boundary 3 W.Collapsed ↔
            (∃ t ∈ T.triangulation.faces, t.image src = s) ∨
              ∃ t ∈ T'.triangulation.faces, t.image tgt = s)) ∧
      (∀ (x : stdSimplex ℝ (Fin T.triangulation.numVertices))
        (hx : (x : Fin T.triangulation.numVertices → ℝ) ∈ T.triangulation.complex.stdRealization)
        (hy : (stdSimplex.map src x : Fin U.numVertices → ℝ) ∈ U.complex.stdRealization),
        U.toHomeomorph ⟨_, hy⟩ =
          Quot.mk _ (W.sourceCollar (⟨0, le_rfl⟩, T.triangulation.toHomeomorph ⟨_, hx⟩))) ∧
      ∀ (x : stdSimplex ℝ (Fin T'.triangulation.numVertices))
        (hx : (x : Fin T'.triangulation.numVertices → ℝ) ∈ T'.triangulation.complex.stdRealization)
        (hy : (stdSimplex.map tgt x : Fin U.numVertices → ℝ) ∈ U.complex.stdRealization),
        U.toHomeomorph ⟨_, hy⟩ =
          Quot.mk _ (W.targetCollar (⟨0, le_rfl⟩, T'.triangulation.toHomeomorph ⟨_, hx⟩)) := by
  classical
  obtain ⟨U, src, tgt, hsrc, htgt, -, hfs, hft, hcom, hbd, hps, hpt⟩ :=
    exists_smoothedTriangulation W hagree hno
  set Bd : Set (Finset (Fin U.numVertices)) :=
    {s | (∃ t ∈ T.triangulation.faces, t.image src = s) ∨
      ∃ t ∈ T'.triangulation.faces, t.image tgt = s}
  have hsub : Bd ⊆ U.faces := by
    rintro s (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    exacts [hfs t ht, hft t ht]
  have hcard : ∀ s ∈ Bd, s.card ≤ 3 := by
    rintro s (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    exacts [Finset.card_image_le.trans (T.smooth t ht).1,
      Finset.card_image_le.trans (T'.smooth t ht).1]
  have hdown : ∀ s ∈ Bd, ∀ u ⊆ s, u.Nonempty → u ∈ Bd := by
    rintro s (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) u hu hne <;>
      obtain ⟨u, hu', rfl⟩ := Finset.subset_image_iff.1 hu
    · exact Or.inl ⟨u, T.triangulation.down_closed t ht u hu' (Finset.image_nonempty.1 hne), rfl⟩
    · exact Or.inr ⟨u, T'.triangulation.down_closed t ht u hu' (Finset.image_nonempty.1 hne), rfl⟩
  have hpos : ∀ {n : ℕ} {K : AbstractSimplicialComplex (Fin n)} (z : K.stdRealization) (v : Fin n),
      0 < (z : Fin n → ℝ) v ↔ (z : Fin n → ℝ) v ≠ 0 := fun z v => by
    obtain ⟨r, -, hzr⟩ := mem_iUnion₂.1 z.2
    exact ⟨fun h => h.ne', fun h => (hzr.1.1 v).lt_of_ne' h⟩
  obtain ⟨U', e, he, hfaces, hfull, hP, hpts⟩ := exists_fullSubcomplex U Bd hsub hdown
    (TopManifold.boundary 3 W.Collapsed)
    fun z => hbd _ z fun v => by simpa using hpos z v
  obtain ⟨h, hkeep, hor⟩ := exists_smoothing_tetrahedra W U'
    (fun a ha => card_le_four_of_isTopologicalManifold (isTopologicalManifold_collapsed W) U' ha)
    (orientBy reversed W.orientation)
  have hface : ∀ (z : U'.complex.stdRealization),
      U'.toHomeomorph z ∈ TopManifold.boundary 3 W.Collapsed → h z = U'.toHomeomorph z := by
    intro z hz
    obtain ⟨b, hb, hbe⟩ := (hP z).1 hz
    obtain ⟨r, -, hzr⟩ := mem_iUnion₂.1 z.2
    exact hkeep z (b.image e) (Finset.card_image_le.trans (hcard b hb))
      ⟨hzr.1, fun v hv => by_contra fun hne => hv (hbe.symm ▸
        Finset.mem_filter.2 ⟨Finset.mem_univ v, hne⟩)⟩
  have hiff : ∀ z : U'.complex.stdRealization,
      h z ∈ TopManifold.boundary 3 W.Collapsed ↔
        U'.toHomeomorph z ∈ TopManifold.boundary 3 W.Collapsed := by
    refine fun z => ⟨fun hz => ?_, fun hz => by rwa [hface z hz]⟩
    obtain ⟨z₀, hz₀⟩ := U'.toHomeomorph.surjective (h z)
    obtain rfl : z₀ = z := h.injective ((hface z₀ (by rwa [hz₀])).trans hz₀)
    rwa [hz₀]
  have key : ∀ {m : ℕ} {K : AbstractSimplicialComplex (Fin m)} (σ : Fin m → Fin U.numVertices),
      Injective σ → (∀ t ∈ K.faces, t.image σ ∈ Bd) → ∀ x : stdSimplex ℝ (Fin m),
      (x : Fin m → ℝ) ∈ K.stdRealization → ∀
        (hy : (stdSimplex.map (e ∘ σ) x : Fin U'.numVertices → ℝ) ∈ U'.complex.stdRealization),
      ∃ hm : (stdSimplex.map σ x : Fin U.numVertices → ℝ) ∈ U.complex.stdRealization,
        h ⟨_, hy⟩ = U.toHomeomorph ⟨_, hm⟩ := by
    intro m K σ hσ hK x hx hy
    have hm := map_mem_stdRealization (L := U.complex) hσ (fun t ht => hsub (hK t ht)) hx
    have hcar : Finset.univ.filter (fun i => (stdSimplex.map σ x : Fin U.numVertices → ℝ) i ≠ 0) =
        (carrier x).image σ := by
      rw [← carrier_map hσ]
      ext v
      rw [Finset.mem_filter, mem_carrier]
      exact and_iff_right (Finset.mem_univ v)
    have hB : Finset.univ.filter
        (fun i => (stdSimplex.map σ x : Fin U.numVertices → ℝ) i ≠ 0) ∈ Bd := by
      rw [hcar]
      exact hK _ ((mem_stdRealization_iff K x).1 hx)
    have heq : U'.toHomeomorph ⟨_, hy⟩ = U.toHomeomorph ⟨_, hm⟩ :=
      hpts ⟨_, hm⟩ ⟨_, hy⟩ hB fun a => by
        show (stdSimplex.map (e ∘ σ) x : Fin U'.numVertices → ℝ) (e a) = _
        rw [← stdSimplex.map_comp_apply]
        exact map_apply_injective he.injective _ a
    refine ⟨hm, (hface _ ?_).trans heq⟩
    rw [heq]
    exact (hbd _ ⟨_, hm⟩ fun v =>
      (hpos ⟨_, hm⟩ v).trans ⟨fun h' => Finset.mem_filter.2 ⟨Finset.mem_univ v, h'⟩,
        fun h' => (Finset.mem_filter.1 h').2⟩).2 hB
  refine ⟨TriangulationB.ofHomeomorph U'.complex h, e ∘ src, e ∘ tgt, he.comp hsrc, he.comp htgt,
    hor, fun t ht => ?_, fun t ht => ?_, fun t ht t' ht' heq => ?_, fun s hs hv => ?_,
    fun s z hz => ?_, fun x hx hy => ?_, fun x hx hy => ?_⟩
  · rw [← Finset.image_image]
    exact hfaces _ (Or.inl ⟨t, ht, rfl⟩)
  · rw [← Finset.image_image]
    exact hfaces _ (Or.inr ⟨t, ht, rfl⟩)
  · rw [← Finset.image_image, ← Finset.image_image] at heq
    exact hcom t ht t' ht' (Finset.image_injective he.injective heq)
  · obtain ⟨u, hu, rfl⟩ := hfull s hs fun a ha => by
      rcases hv a ha with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact ⟨src i, Or.inl ⟨{i}, T.triangulation.complex.singleton_mem i,
          Finset.image_singleton ..⟩, rfl⟩
      · exact ⟨tgt i, Or.inr ⟨{i}, T'.triangulation.complex.singleton_mem i,
          Finset.image_singleton ..⟩, rfl⟩
    rcases hu with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    exacts [Or.inl ⟨t, ht, Finset.image_image.symm⟩, Or.inr ⟨t, ht, Finset.image_image.symm⟩]
  · have hsupp : Finset.univ.filter
        (fun i => (z : Fin U'.numVertices → ℝ) i ≠ 0) = s := Finset.ext fun v => by
      rw [Finset.mem_filter]
      exact ⟨fun h' => (hz v).1 ((hpos z v).2 h'.2),
        fun h' => ⟨Finset.mem_univ v, (hpos z v).1 ((hz v).2 h')⟩⟩
    refine ((hiff z).trans (hP z)).trans ?_
    rw [hsupp]
    constructor
    · rintro ⟨u, ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩, rfl⟩
      exacts [Or.inl ⟨t, ht, Finset.image_image.symm⟩, Or.inr ⟨t, ht, Finset.image_image.symm⟩]
    · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      exacts [⟨_, Or.inl ⟨t, ht, rfl⟩, Finset.image_image⟩,
        ⟨_, Or.inr ⟨t, ht, rfl⟩, Finset.image_image⟩]
  · obtain ⟨hm, heq⟩ := key src hsrc.injective (fun t ht => Or.inl ⟨t, ht, rfl⟩) x hx hy
    exact heq.trans (hps x hx hm)
  · obtain ⟨hm, heq⟩ := key tgt htgt.injective (fun t ht => Or.inr ⟨t, ht, rfl⟩) x hx hy
    exact heq.trans (hpt x hx hm)

end ShortProofs.TuraevViroExtended

end
