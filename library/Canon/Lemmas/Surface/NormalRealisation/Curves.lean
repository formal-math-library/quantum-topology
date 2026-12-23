/-
The closed curves of an arc system.
-/
import Canon.Lemmas.Surface.NormalRealisation.Defs
import Canon.Lemmas.Surface.NormalRealisation.NoReturn
import Canon.Lemmas.Surface.NormalRealisation.MatedArcs

/-!
# The closed curves of an arc system

The arcs of an arc system (`Surface.IdealTriangulation.IsArcSystem`) of an ideal triangulation
continue each other at their mated ends, so they are joined to finitely many closed curves.
These curves form a normal curve system of the triangulation, which sweeps out the arcs.

The gluing is not done here: it is that of arcs with mated ends
(`Surface.IsMatedArcs.exists_isCurveSystem`).

## Main statements

* `Surface.IdealTriangulation.IsArcSystem.side_eq_and_ne`: two mated ends of the arcs lie on two
  different sides of the faces, on the same edge.
* `Surface.IdealTriangulation.IsArcSystem.exists_eq_of_faceMap_mem`: the trace of the arcs
  in a face is swept out by the lifts of the arcs of this face.
* `Surface.IdealTriangulation.IsArcSystem.exists_isNormalSystem`: the arcs are swept out by a
  normal curve system.
-/

open scoped Manifold ContDiff Topology
open Set

/-- Transversality of a crossing is kept by a reparametrisation at constant speed: if near the
time `s` the curve `γ'` is the curve `γ` run through at the constant speed `w ≠ 0`, starting from
the time `x`, and `γ` crosses the subset `c` transversally at the time `x`, then `γ'` crosses it
transversally at the time `s`. -/
theorem Skein.IsTransverseAtB.of_eventuallyEq_comp_affine {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {I : ModelWithCorners ℝ E' H'}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] {c : Set M} {γ γ' : ℝ → M} {s x w : ℝ}
    (h : Skein.IsTransverseAtB I c γ x) (hw : w ≠ 0)
    (heq : ∀ᶠ s' in 𝓝 s, γ' s' = γ (x + w * (s' - s))) : Skein.IsTransverseAtB I c γ' s := by
  obtain ⟨U, hU, φ, hφ, hc, d, hd, hder⟩ := h
  have hs : γ' s = γ x := by
    have := heq.self_of_nhds
    simpa using this
  refine ⟨U, hs ▸ hU, φ, hφ, hc, d * w, mul_ne_zero hd hw, ?_⟩
  have h1 : HasDerivAt (fun s' : ℝ => x + w * (s' - s)) w s := by
    simpa using (((hasDerivAt_id s).sub_const s).const_mul w).const_add x
  have h2 : HasDerivAt (φ ∘ γ) d (x + w * (s - s)) := by
    simpa using hder
  refine (h2.comp s h1).congr_of_eventuallyEq ?_
  filter_upwards [heq] with s' hs'
  simp [Function.comp, hs']

namespace Surface

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {F E : Type*} {P : Type*} {lam : IdealTriangulation S F E}
  {α : P → ℝ → S} {face : P → F} {y : P → ℝ → Fin 3 → ℝ} {a b : P → Fin 3}
  {mate : P × Bool → P × Bool} {ρ : ℝ}

/-- A curve which crosses the edges transversally still does so when it is run through at a
constant nonzero speed. -/
theorem IsEdgeTransverse.comp_affine {γ : ℝ → S} (h : lam.IsEdgeTransverse γ) (x₀ : ℝ) {w : ℝ}
    (hw : w ≠ 0) : lam.IsEdgeTransverse fun s => γ (x₀ + w * s) := by
  intro t e he
  refine (h (x₀ + w * t) e he).of_eventuallyEq_comp_affine hw (Filter.Eventually.of_forall ?_)
  intro s'
  show γ (x₀ + w * s') = γ (x₀ + w * t + w * (s' - t))
  congr 1
  ring

/-- The parameter of an arc at the distance `x ∈ [0, 1]` from one of its ends lies in
`[0, 1]`. -/
theorem endParam_mem_Icc (β : Bool) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ((if β then 1 else 0) + (if β then -1 else 1) * x : ℝ) ∈ Icc (0 : ℝ) 1 := by
  cases β
  · simpa using hx
  · simp only [if_true, mem_Icc]
    exact ⟨by linarith [hx.2], by linarith [hx.1]⟩

/-- The parameter of an arc at the distance `x ∈ (0, 1)` from one of its ends lies in
`(0, 1)`. -/
theorem endParam_mem_Ioo (β : Bool) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ((if β then 1 else 0) + (if β then -1 else 1) * x : ℝ) ∈ Ioo (0 : ℝ) 1 := by
  cases β
  · simpa using hx
  · simp only [if_true, mem_Ioo]
    exact ⟨by linarith [hx.2], by linarith [hx.1]⟩

namespace IsArcSystem

/-- The lift of an arc is, at an end of the arc, on the side of this end. -/
theorem end_zero (hα : lam.IsArcSystem α face y a b mate ρ) (q : P × Bool) :
    y q.1 (if q.2 then 1 else 0) ((chordSide face a b q).2 + 2) = 0 := by
  obtain ⟨p, β⟩ := q
  cases β
  · simpa [chordSide] using hα.start p
  · simpa [chordSide] using hα.finish p

/-- A point of the lift of an arc which lies on a side of the triangle is an end of the arc, and
the side is the side of this end. -/
theorem exists_eq_end_of_zero (hα : lam.IsArcSystem α face y a b mate ρ) {p : P} {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) {j : Fin 3} (h0 : y p x (j + 2) = 0) :
    ∃ β : Bool, x = (if β then 1 else 0) ∧ j = (chordSide face a b (p, β)).2 := by
  have hend : ∃ β : Bool, x = if β then 1 else 0 := by
    by_contra hne'
    push Not at hne'
    have h0' : x ≠ 0 := by simpa using hne' false
    have h1' : x ≠ 1 := by simpa using hne' true
    exact (hα.pos p x ⟨lt_of_le_of_ne hx.1 (Ne.symm h0'), lt_of_le_of_ne hx.2 h1'⟩ (j + 2)).ne' h0
  obtain ⟨β, rfl⟩ := hend
  exact ⟨β, rfl, side_unique (hα.lift p _ hx).1 h0 (hα.end_zero (p, β))⟩

/-- **Mated ends lie on the two sides of an edge.**  Two mated ends of an arc system lie on two
sides of faces which are the same edge, and these are two different sides of faces: an arc
crosses the edge at its end, and continues on the other side as the mated arc. -/
theorem side_eq_and_ne (hα : lam.IsArcSystem α face y a b mate ρ) (q : P × Bool) :
    lam.side (chordSide face a b q).1 (chordSide face a b q).2 =
        lam.side (chordSide face a b (mate q)).1 (chordSide face a b (mate q)).2 ∧
      chordSide face a b q ≠ chordSide face a b (mate q) := by
  have hρ := hα.rho_pos
  have hρ1 := hα.rho_lt
  -- the arc of the end `q`, run through towards this end and beyond
  set x₀ : P × Bool → ℝ := fun q => if q.2 then 1 else 0 with hx₀
  set w : P × Bool → ℝ := fun q => if q.2 then -1 else 1 with hw
  have hw0 : w q ≠ 0 := by
    simp only [hw]
    split_ifs <;> norm_num
  have hδ : lam.IsEdgeTransverse fun s => α q.1 (x₀ q + -w q * s) :=
    (hα.isEdgeTransverse q.1).comp_affine (x₀ q) (neg_ne_zero.2 hw0)
  have hmem : ∀ (q' : P × Bool) (x : ℝ), x ∈ Icc (0 : ℝ) 1 → x₀ q' + w q' * x ∈ Icc (0 : ℝ) 1 :=
    fun q' x hx => endParam_mem_Icc q'.2 hx
  have hmemo : ∀ (q' : P × Bool) (x : ℝ), x ∈ Ioo (0 : ℝ) 1 →
      x₀ q' + w q' * x ∈ Ioo (0 : ℝ) 1 := fun q' x hx => endParam_mem_Ioo q'.2 hx
  have hcont : ∀ q' : P × Bool, ContinuousOn (fun x => y q'.1 (x₀ q' + w q' * x)) (Icc 0 1) :=
    fun q' => (hα.continuousOn q'.1).comp (by fun_prop) fun x hx => hmem q' x hx
  have key := hδ.side_eq_and_ne (u := -ρ) (τ := 0) (v := ρ / 2) (by linarith) (by linarith)
    (f := face q.1) (g := face (mate q).1) (y := fun s => y q.1 (x₀ q + w q * -s))
    (z := fun s => y (mate q).1 (x₀ (mate q) + w (mate q) * s))
    (k := (chordSide face a b q).2) (l := (chordSide face a b (mate q)).2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact key
  · exact (hcont q).comp (by fun_prop) fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  · intro s hs
    obtain ⟨h1, h2⟩ := hα.lift q.1 _ (hmem q (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩)
    refine ⟨h1, h2.trans ?_⟩
    show α q.1 (x₀ q + w q * -s) = α q.1 (x₀ q + -w q * s)
    congr 1
    ring
  · intro s hs
    exact hα.pos q.1 _ (hmemo q (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩)
  · exact (hcont (mate q)).mono fun s hs => ⟨hs.1, by linarith [hs.2]⟩
  · intro s hs
    obtain ⟨h1, h2⟩ := hα.lift (mate q).1 _ (hmem (mate q) s ⟨hs.1, by linarith [hs.2]⟩)
    refine ⟨h1, h2.trans ?_⟩
    have hj := hα.join q s (by rw [abs_of_nonneg hs.1]; linarith [hs.2])
    rw [arcEnd_eq, arcEnd_eq] at hj
    rw [hj]
    show α q.1 (x₀ q + w q * -s) = α q.1 (x₀ q + -w q * s)
    congr 1
    ring
  · intro s hs
    exact hα.pos (mate q).1 _ (hmemo (mate q) s ⟨hs.1, by linarith [hs.2]⟩)
  · have := hα.end_zero q
    simpa [hx₀] using this
  · have := hα.end_zero (mate q)
    simpa [hx₀] using this

/-- **The trace of the arcs in a face.**  A point of the triangle of a face which the face map
sends to a point of the arcs lies on the lift of an arc of this face. -/
theorem exists_eq_of_faceMap_mem (hα : lam.IsArcSystem α face y a b mate ρ) {f : F}
    {Y : idealTriangle} (hY : lam.faceMap f Y ∈ ⋃ p, α p '' Icc 0 1) :
    ∃ p, face p = f ∧ ∃ x ∈ Icc (0 : ℝ) 1, y p x = Y := by
  obtain ⟨p, x, hx, hpx⟩ := mem_iUnion.1 hY
  obtain ⟨h1, h2⟩ := hα.lift p x hx
  rcases lam.faceMap_eq_faceMap_iff.1 (h2.trans hpx) with ⟨hf, hxy⟩ | ⟨k, l, hne, hs, hk, hl, -, -⟩
  · exact ⟨p, hf, x, hx, congrArg Subtype.val hxy⟩
  -- the point is on an edge, so it is an end of the arc; the mated end lies in the face `f`
  obtain ⟨β, rfl, hkq⟩ := hα.exists_eq_end_of_zero hx hk
  obtain ⟨hse, hsn⟩ := hα.side_eq_and_ne (p, β)
  have hfl : lam.side f l = lam.side (face p) (chordSide face a b (p, β)).2 := by
    rw [← hkq]
    exact hs.symm
  rcases lam.side_le_two (f, l) (chordSide face a b (p, β)) (chordSide face a b (mate (p, β)))
    hfl hse with h | h | h
  · exact absurd (by rw [h, hkq]; rfl) hne
  · exact absurd h hsn
  · have hm0 := hα.end_zero (mate (p, β))
    have hmem : (if (mate (p, β)).2 then (1 : ℝ) else 0) ∈ Icc (0 : ℝ) 1 := by
      split_ifs <;> simp
    obtain ⟨h3, h4⟩ := hα.lift (mate (p, β)).1 _ hmem
    have hj := hα.join (p, β) 0 (by simpa using hα.rho_pos)
    rw [arcEnd_eq, arcEnd_eq] at hj
    simp only [neg_zero, mul_zero, add_zero] at hj
    have hfm : lam.faceMap (face (mate (p, β)).1) ⟨_, h3⟩ = lam.faceMap f Y :=
      h4.trans (hj.trans hpx)
    have hf' : face (mate (p, β)).1 = f := (congrArg Prod.fst h).symm
    have hl' : (chordSide face a b (mate (p, β))).2 = l := (congrArg Prod.snd h).symm
    refine ⟨(mate (p, β)).1, hf', _, hmem, ?_⟩
    rcases lam.faceMap_eq_faceMap_iff.1 hfm with ⟨-, hxy⟩ | ⟨k', l', hne', -, hk', hl'', -, -⟩
    · exact congrArg Subtype.val hxy
    · exfalso
      have e1 : k' = l := (side_unique h3 hk' hm0).trans hl'
      have e2 : l' = l := side_unique Y.2 hl'' hl
      exact hne' (by rw [e1, e2, hf'])

section Gluing

variable [IsManifold (𝓡∂ 2) ∞ S] [BoundarylessManifold (𝓡∂ 2) S]

omit [IsManifold (𝓡∂ 2) ∞ S] [BoundarylessManifold (𝓡∂ 2) S] in
/-- The arcs of an arc system are arcs with mated ends. -/
theorem isMatedArcs (hα : lam.IsArcSystem α face y a b mate ρ) : IsMatedArcs α mate ρ :=
  ⟨hα.rho_pos, hα.rho_lt, hα.contMDiff, hα.mfderiv_ne_zero, hα.mate_ne, hα.mate_mate, hα.join,
    hα.inj⟩

/-- **The closed curves of an arc system.**  The arcs of a finite arc system of an ideal
triangulation of a surface without boundary are swept out by a normal curve system: the arcs
are joined at their mated ends to closed curves, which are smooth, pairwise disjoint and simple,
cross the edges transversally, and have no returning piece, because an arc joins two different
sides of its face. -/
theorem exists_isNormalSystem [Finite P] (hα : lam.IsArcSystem α face y a b mate ρ) :
    ∃ (n : ℕ) (γ : Fin n → ℝ → S), lam.IsNormalSystem γ ∧
      ⋃ i, range (γ i) = ⋃ p, α p '' Icc 0 1 := by
  have hρ := hα.rho_pos
  obtain ⟨n, γ, hγ, htrace, LF'⟩ := hα.isMatedArcs.exists_isCurveSystem
  refine ⟨n, γ, ⟨hγ, fun i => ?_, fun i t e he => ?_, ?_⟩, htrace⟩
  · -- each curve contains an end of an arc
    obtain ⟨p, x, w, hx, -, h1, -⟩ := LF' i 0
    refine ⟨0 + w * (0 - x), lam.side (face p) (a p), ?_⟩
    rw [h1 0 ⟨by linarith, by linarith⟩]
    obtain ⟨h3, h4⟩ := hα.lift p 0 (by simp)
    rw [← h4]
    exact lam.faceMap_mem_edgeSet (hα.start p)
  · -- transversality is that of the arcs
    obtain ⟨p, x, w, hx, hw0, h1, h2⟩ := LF' i t
    have hpx : γ i t = α p x := by
      have h3 := h1 x ⟨by linarith [hx.1], by linarith [hx.2]⟩
      simpa using h3
    exact (hα.isEdgeTransverse p x e (hpx ▸ he)).of_eventuallyEq_comp_affine (inv_ne_zero hw0) h2
  · -- no returning piece: the lifts of the arcs of a face are disjoint closed arcs
    refine hasNoReturn_of_arcs hγ (fun i t e he => ?_) (ι := fun f => {p // face p = f})
      (c := fun f p => y p.1 '' Icc 0 1) (fun f p => ?_) (fun f p p' hne => ?_)
      (fun f p j Y Y' hY hY' h0 h0' => ?_) (fun f Y hY => ?_)
    · obtain ⟨p, x, w, hx, hw0, h1, h2⟩ := LF' i t
      have hpx : γ i t = α p x := by
        have h3 := h1 x ⟨by linarith [hx.1], by linarith [hx.2]⟩
        simpa using h3
      exact (hα.isEdgeTransverse p x e (hpx ▸ he)).of_eventuallyEq_comp_affine (inv_ne_zero hw0)
        h2
    · exact (isCompact_Icc.image_of_continuousOn (hα.continuousOn p.1)).isClosed
    · rw [disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', hxx⟩
      obtain ⟨h1, h2⟩ := hα.lift p.1 x hx
      obtain ⟨h3, h4⟩ := hα.lift p'.1 x' hx'
      have heq : α p.1 x = α p'.1 x' := by
        rw [← h2, ← h4]
        have e1 : face p.1 = face p'.1 := p.2.trans p'.2.symm
        rw [e1]
        congr 1
        exact Subtype.ext hxx.symm
      rcases hα.inj p.1 p'.1 x hx x' hx' heq with ⟨h5, -⟩ | ⟨β, β', hmt, rfl, rfl⟩
      · exact hne (Subtype.ext h5)
      · refine (hα.side_eq_and_ne (p.1, β)).2 ?_
        rw [hmt]
        refine Prod.ext (p.2.trans p'.2.symm) ?_
        have e2 := hα.end_zero (p.1, β)
        have e3 := hα.end_zero (p'.1, β')
        simp only at e2 e3
        rw [hxx] at e3
        exact side_unique h1 e2 e3
    · obtain ⟨x, hx, rfl⟩ := hY
      obtain ⟨x', hx', rfl⟩ := hY'
      obtain ⟨β, rfl, hj⟩ := hα.exists_eq_end_of_zero hx h0
      obtain ⟨β', rfl, hj'⟩ := hα.exists_eq_end_of_zero hx' h0'
      have hββ : β = β' := by
        by_contra hne
        refine hα.side_ne p.1 ?_
        cases β <;> cases β'
        · exact absurd rfl hne
        · exact hj.symm.trans hj'
        · exact hj'.symm.trans hj
        · exact absurd rfl hne
      rw [hββ]
    · rw [htrace] at hY
      obtain ⟨p, hpf, x, hx, hxy⟩ := hα.exists_eq_of_faceMap_mem hY
      exact ⟨⟨p, hpf⟩, x, hx, hxy⟩

end Gluing

end IsArcSystem

end IdealTriangulation

end Surface
