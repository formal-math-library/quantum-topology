/-
A triangulation of a collapsed cobordism extending the two ends, smooth on the open tetrahedra.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.BoundaryUnion
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.Proofs.Extension
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.Proofs.Smoothing
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.Proofs.SmoothingCard

/-!
# Triangulations of a collapsed cobordism extending the two ends

When the triangulations of the two ends agree on the circles and have no common chord they extend
to a triangulation of the collapsed cobordism that is smooth on the open tetrahedra, keeps the
orders of the vertices and has the two ends as its boundary.

## Main results

* `ShortProofs.TuraevViroExtended.exists_smoothedTriangulation`
-/

open Set Function Topology BordismB TuraevViro Manifold
open scoped Manifold

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {N : ClosedOrientedManifold 1} {reversed : Bool} {ι : Type} {p : ι → N.carrier}
  {S S' : BordismB (ClosedOrientedManifold.empty 1) N} (W : BordismB.TwoBordism S S')
  {T : SurfaceTriangulation reversed S p} {T' : SurfaceTriangulation reversed S' p}

/-- **A triangulation of the collapsed cobordism extending the two ends.** -/
theorem exists_smoothedTriangulation (hagree : T.AgreeOnCircles T')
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
  have hW := isTopologicalManifold_collapsed W
  obtain ⟨B, σ, τ, hσ, hτ, hfaces, hcom, hsrc, htgt⟩ := exists_boundaryTriangulation W hagree hno
  obtain ⟨cs, hcs, U₀, e, -, he, hfull, hpts⟩ :=
    exists_triangulation_extending hW B IsEmbedding.subtypeVal Subtype.range_coe
  have hmono : StrictMono e := fun a b h => he a b h
  obtain ⟨h, hkeep, hor⟩ := exists_smoothing_tetrahedra W U₀
    (fun a ha => card_le_four_of_isTopologicalManifold hW U₀ ha)
    (orientBy reversed W.orientation)
  have himg : ∀ s ∈ B.faces, s.image e ∈ U₀.faces := fun s hs => by
    rw [← Finset.map_eq_image]
    exact (hfull s).2 hs
  have hcard : ∀ s ∈ B.faces, s.card ≤ 3 := fun s hs => by
    rcases (hfaces s).1 hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · exact Finset.card_image_le.trans (T.smooth t ht).1
    · exact Finset.card_image_le.trans (T'.smooth t ht).1
  -- the two triangulations of the collapsed space agree on the boundary complex
  have hpush : ∀ (y : stdSimplex ℝ (Fin B.numVertices))
      (hy : (y : Fin B.numVertices → ℝ) ∈ B.complex.stdRealization)
      (hz : (stdSimplex.map e y : Fin U₀.numVertices → ℝ) ∈ U₀.complex.stdRealization),
      h ⟨_, hz⟩ = B.toHomeomorph ⟨_, hy⟩ := by
    intro y hy hz
    rw [hkeep ⟨_, hz⟩ ((carrier y).image e) (Finset.card_image_le.trans
      (hcard _ ((mem_stdRealization_iff B.complex y).1 hy))) ⟨(stdSimplex.map e y).2, fun v hv =>
        by_contra fun hne => hv (by rw [← carrier_map e.injective]; exact mem_carrier.2 hne)⟩]
    exact hpts ⟨_, hy⟩ _ fun v => map_apply_injective e.injective y v
  refine ⟨TriangulationB.ofHomeomorph U₀.complex h, e ∘ σ, e ∘ τ, hmono.comp hσ, hmono.comp hτ,
    hor, fun t ht => ?_, fun t ht => ?_, fun t ht t' ht' heq => ?_, fun s z hz => ?_,
    fun x hx hy => ?_, fun x hx hy => ?_⟩
  · rw [← Finset.image_image]
    exact himg _ ((hfaces _).2 (Or.inl ⟨t, ht, rfl⟩))
  · rw [← Finset.image_image]
    exact himg _ ((hfaces _).2 (Or.inr ⟨t, ht, rfl⟩))
  · rw [← Finset.image_image, ← Finset.image_image] at heq
    exact hcom t ht t' ht' (Finset.image_injective e.injective heq)
  · obtain ⟨r, hr, hzr⟩ := mem_iUnion₂.1 z.2
    set zs : stdSimplex ℝ (Fin U₀.numVertices) := ⟨z.1, hzr.1⟩
    have hzs : carrier zs = s := Finset.ext fun v => by
      rw [mem_carrier, ← hz v]
      exact ⟨fun h0 => (hzr.1.1 v).lt_of_ne' h0, fun h0 => h0.ne'⟩
    have key : (∃ t ∈ T.triangulation.faces, t.image (e ∘ σ) = s) ∨
        (∃ t ∈ T'.triangulation.faces, t.image (e ∘ τ) = s) ↔ ∃ b ∈ B.faces, b.image e = s := by
      constructor
      · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
        · exact ⟨_, (hfaces _).2 (Or.inl ⟨t, ht, rfl⟩), Finset.image_image⟩
        · exact ⟨_, (hfaces _).2 (Or.inr ⟨t, ht, rfl⟩), Finset.image_image⟩
      · rintro ⟨b, hb, rfl⟩
        rcases (hfaces b).1 hb with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
        · exact Or.inl ⟨t, ht, Finset.image_image.symm⟩
        · exact Or.inr ⟨t, ht, Finset.image_image.symm⟩
    refine Iff.trans ?_ key.symm
    constructor
    · intro hzb
      obtain ⟨⟨y, hy⟩, hyz⟩ := B.toHomeomorph.surjective ⟨_, hzb⟩
      obtain ⟨b, hb, hyb⟩ := mem_iUnion₂.1 hy
      set ys : stdSimplex ℝ (Fin B.numVertices) := ⟨y, hyb.1⟩
      have hzm := map_mem_stdRealization (K := B.complex) (L := U₀.complex) e.injective himg
        (x := ys) hy
      have heq : (⟨_, hzm⟩ : U₀.complex.stdRealization) = z := h.injective
        ((hpush ys hy hzm).trans (congrArg Subtype.val hyz))
      refine ⟨carrier ys, (mem_stdRealization_iff B.complex ys).1 hy, ?_⟩
      rw [← carrier_map e.injective, ← hzs]
      exact congrArg carrier (Subtype.ext (congrArg Subtype.val heq :))
    · rintro ⟨b, hb, rfl⟩
      have hsupp : ∀ v, (z : Fin U₀.numVertices → ℝ) v ≠ 0 → v ∈ range e := fun v hv => by
        obtain ⟨w, -, hw⟩ := Finset.mem_image.1 (hzs.le (mem_carrier.2 hv))
        exact ⟨w, hw⟩
      have hy : (fun i => (z : Fin U₀.numVertices → ℝ) (e i)) ∈ stdSimplex ℝ (Fin B.numVertices) :=
        ⟨fun i => hzr.1.1 _, (Fintype.sum_of_injective e e.injective _ _
          (fun v hv => by_contra fun h0 => hv (hsupp v h0)) fun i => rfl).trans hzr.1.2⟩
      have hmap : stdSimplex.map e ⟨_, hy⟩ = zs := by
        refine Subtype.ext (funext fun v => ?_)
        by_cases hv : v ∈ range e
        · obtain ⟨i, rfl⟩ := hv
          exact map_apply_injective e.injective ⟨_, hy⟩ i
        · refine Eq.trans ?_ (by_contra fun h0 => hv (hsupp v (Ne.symm h0)) :
            (0 : ℝ) = (z : Fin U₀.numVertices → ℝ) v)
          exact by_contra fun h0 => hv ((exists_of_map_ne_zero h0).imp fun i hi => hi.1)
      have hyB : (fun i => (z : Fin U₀.numVertices → ℝ) (e i)) ∈ B.complex.stdRealization := by
        refine (mem_stdRealization_iff B.complex ⟨_, hy⟩).2 ?_
        have hcar : (carrier (⟨_, hy⟩ : stdSimplex ℝ (Fin B.numVertices))).image e = b.image e := by
          rw [← carrier_map e.injective, hmap, hzs]
        rw [Finset.image_injective e.injective hcar]
        exact hb
      have hzm := map_mem_stdRealization (L := U₀.complex) e.injective himg
        (x := ⟨_, hy⟩) hyB
      have heq : (⟨_, hzm⟩ : U₀.complex.stdRealization) = z :=
        Subtype.ext (congrArg DFunLike.coe hmap)
      show h z ∈ TopManifold.boundary 3 W.Collapsed
      rw [← heq, hpush _ hyB hzm]
      exact (B.toHomeomorph ⟨_, hyB⟩).2
  all_goals
    rw [zero_eq_halfLineMk]
  · have hm := map_mem_stdRealization (L := B.complex) hσ.injective
      (fun t ht => (hfaces _).2 (Or.inl ⟨t, ht, rfl⟩)) hx
    have hz := map_mem_stdRealization (L := U₀.complex) e.injective himg hm
    refine Eq.trans ?_ ((hpush _ hm hz).trans (hsrc x hx hm))
    exact congrArg h (Subtype.ext (congrArg DFunLike.coe (stdSimplex.map_comp_apply σ e x).symm))
  · have hm := map_mem_stdRealization (L := B.complex) hτ.injective
      (fun t ht => (hfaces _).2 (Or.inr ⟨t, ht, rfl⟩)) hx
    have hz := map_mem_stdRealization (L := U₀.complex) e.injective himg hm
    refine Eq.trans ?_ ((hpush _ hm hz).trans (htgt x hx hm))
    exact congrArg h (Subtype.ext (congrArg DFunLike.coe (stdSimplex.map_comp_apply τ e x).symm))

end ShortProofs.TuraevViroExtended
