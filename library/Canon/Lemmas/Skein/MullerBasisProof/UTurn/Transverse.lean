/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Closure.PlusNormalClosure
import Canon.Lemmas.QuantumTrace.Reindex.SkeinTrivial
import Canon.Lemmas.Skein.MullerBasisProof.UTurn.Closure
import Canon.Lemmas.Skein.SplittingPushLift
import Canon.Lemmas.Surface.NormalCurve.Transverse

/-!
# Transversality to the interior edges by moves in the surface

A curve system of the closure of a glued space `S` which crosses the edges of the fans
transversally is moved, within `S` and relative to the fans, to one which crosses all edges
transversally: the isotopy which makes it transverse to the interior edges of `S` is supported
off the fans.

## Main statements

* `Surface.ClosurePattern.exists_isEdgeTransverse_within`: the transverse curve system.
* `Surface.ClosurePattern.exists_normal_or_returning_arc_of_fan`: U-turn moves for a curve system
  which is only transverse at the times in the fans.
-/

universe u t

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Surface.ClosurePattern

open IdealRealization

variable {F : Type u} {E : Type t} {side₀ : F → Fin 3 → E} (P : ClosurePattern side₀)
  [Finite F] [hs₀ : Fact (SideLeTwo side₀)] (hsurj : ∀ e, ∃ f k, side₀ f k = e)

/-- The part of the closure covered by the fans is closed. -/
theorem isClosed_fanFaces : IsClosed (P.fanFaces hsurj) := by
  have := (P.triangulation hsurj).finite_faces
  exact (Set.toFinite _).isClosed_biUnion fun g _ =>
    ((P.triangulation hsurj).isClosedMap_faceMap g).isClosed_range

/-- An edge of the closure which is not a side of a triangle of a fan does not meet the fans. -/
theorem edgeSet_subset_compl_fanFaces {e : P.Label} (he : ∀ y k, P.side (Sum.inr y) k ≠ e) :
    (P.triangulation hsurj).edgeSet e ⊆ (P.fanFaces hsurj)ᶜ := by
  intro z hz h
  obtain ⟨g, hg, x, rfl⟩ := mem_iUnion₂.1 h
  rcases g with g | y
  · exact hg ⟨g, rfl⟩
  by_cases hx : ∀ i, 0 < (x : Fin 3 → ℝ) i
  · exact (P.triangulation hsurj).faceMap_notMem_edgeSet_of_pos hx e hz
  obtain ⟨i, hi⟩ := not_forall.1 hx
  have hi' : (x : Fin 3 → ℝ) (i + 1 + 2) = 0 := by
    have e3 : i + 1 + 2 = i := by
      fin_cases i <;> rfl
    rw [e3]
    exact le_antisymm (not_lt.1 hi) (idealTriangle_nonneg x.2 i)
  exact Set.disjoint_left.1 ((P.triangulation hsurj).edgeSet_disjoint (he y (i + 1)))
    ((P.triangulation hsurj).faceMap_mem_edgeSet (f := Sum.inr y) hi') hz

/-- A diffeomorphism which fixes a curve pointwise keeps the crossings with it transverse. -/
theorem _root_.Skein.IsTransverseAtB.comp_diffeomorph_of_fix {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {c : Set S} {γ : ℝ → S}
    {s : ℝ} (h : Skein.IsTransverseAtB (𝓡∂ 2) c γ s) (φ : S ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ S)
    (hfix : ∀ z ∈ c, φ z = z) (hs : γ s ∈ c) :
    Skein.IsTransverseAtB (𝓡∂ 2) c (φ ∘ γ) s := by
  refine h.comp_of_leftInverse (g := φ.symm) φ.symm_apply_apply isOpen_univ
    φ.symm.contMDiff.contMDiffOn (subset_univ c) (fun z _ => ⟨fun hz => ?_, fun hz => ?_⟩) ?_
  · have e : φ.symm z = z :=
      (congrArg φ.symm (hfix z hz)).symm.trans (φ.symm_apply_apply z)
    rwa [e]
  · have e := hfix _ hz
    rw [φ.apply_symm_apply] at e
    rwa [← e] at hz
  · rwa [hfix _ hs]

/-- **Transversality by a move within the surface.**  A curve system of the closure which crosses
the edges transversally at the times in the fans is moved, each curve within the surface relative
to the fans, to a curve system which crosses all the edges transversally. -/
theorem exists_isEdgeTransverse_within {n : ℕ} {γ : Fin n → ℝ → IdealRealization P.side}
    (hγ : IsCurveSystem γ)
    (ht : ∀ i s e, γ i s ∈ P.fanFaces hsurj → γ i s ∈ (P.triangulation hsurj).edgeSet e →
      Skein.IsTransverseAtB (𝓡∂ 2) ((P.triangulation hsurj).edgeSet e) (γ i) s) :
    ∃ γ' : Fin n → ℝ → IdealRealization P.side, IsCurveSystem γ' ∧
      (∀ i, (P.triangulation hsurj).IsEdgeTransverse (γ' i)) ∧
      ∀ i, LoopHomotopicWithin (P.oldFaces hsurj) (P.fanFaces hsurj) (γ i) (γ' i) := by
  set lam := P.triangulation hsurj
  have : T2Space (IdealRealization P.side) := lam.t2Space
  have : BoundarylessManifold (𝓡∂ 2) (IdealRealization P.side) :=
    ModelWithCorners.Boundaryless.iff_boundary_eq_empty.1 P.boundary_eq_empty
  have := lam.finite_edges
  have hsm := IdealTriangulation.isSmooth_ofSide (side := P.side) (P.side_surjective hsurj)
  set W : Set (IdealRealization P.side) :=
    ⋃ e : {e : P.Label // ∀ y k, P.side (Sum.inr y) k ≠ e}, lam.edgeSet e.1 with hWdef
  have hW : Skein.IsWallCurve (𝓡∂ 2) W :=
    Skein.IsWallCurve.iUnion
      (fun e => hsm.isWallCurve_edgeSet (P.not_isBoundaryEdge_triangulation hsurj e.1))
      fun e e' hee => lam.edgeSet_disjoint fun hval => hee (Subtype.ext hval)
  set O : Set (IdealRealization P.side) := (P.fanFaces hsurj)ᶜ with hOdef
  have hOo : IsOpen O := (P.isClosed_fanFaces hsurj).isOpen_compl
  have hWO : W ⊆ O := iUnion_subset fun e => P.edgeSet_subset_compl_fanFaces hsurj e.2
  obtain ⟨φ, Ψ, hΨ, hΨ0, hΨ1, hΨf, hΨO, -, -, -, htr⟩ :=
    hW.exists_diffeomorph_isTransverseAtB_of_subset hOo hWO hγ.contMDiff hγ.periodic
      (V := fun _ => univ) (fun _ => isOpen_univ) fun _ _ => mem_univ _
  have hfix : ∀ p ∈ P.fanFaces hsurj, φ p = p := fun p hp => by
    rw [← hΨ1 p, hΨf 1 p (fun h => h hp)]
  refine ⟨fun i => φ ∘ γ i, hγ.comp_diffeomorph φ, fun i s e hse => ?_, fun i => ?_⟩
  · change φ (γ i s) ∈ lam.edgeSet e at hse
    by_cases he : ∀ y k, P.side (Sum.inr y) k ≠ e
    · -- an interior edge of the surface
      obtain ⟨U, hU, ψ, hψ, hWU, d, hd, hder⟩ :=
        htr i s (mem_iUnion.2 ⟨⟨e, he⟩, hse⟩)
      set Z : Set (IdealRealization P.side) := ⋃ e' : {e' : P.Label // e' ≠ e}, lam.edgeSet e'.1
      have hZc : IsClosed Z := isClosed_iUnion_of_finite fun e' => lam.isClosed_edgeSet e'.1
      have hnZ : φ (γ i s) ∉ Z := fun hz => by
        obtain ⟨e', he'⟩ := mem_iUnion.1 hz
        exact Set.disjoint_left.1 (lam.edgeSet_disjoint e'.2) he' hse
      refine ⟨U ∩ Zᶜ, Filter.inter_mem hU (hZc.isOpen_compl.mem_nhds hnZ), ψ,
        hψ.mono inter_subset_left, ?_, d, hd, hder⟩
      ext y
      constructor
      · rintro ⟨hye, hyU, hyZ⟩
        exact ⟨⟨hyU, hyZ⟩, (hWU.subset ⟨mem_iUnion.2 ⟨⟨e, he⟩, hye⟩, hyU⟩).2⟩
      · rintro ⟨⟨hyU, hyZ⟩, hy0⟩
        obtain ⟨⟨⟨e', he'⟩, hye'⟩, -⟩ :
            (∃ e' : {e' : P.Label // ∀ y k, P.side (Sum.inr y) k ≠ e'}, y ∈ lam.edgeSet e'.1) ∧
              y ∈ U := by
          have h := hWU.symm.subset ⟨hyU, hy0⟩
          exact ⟨mem_iUnion.1 h.1, h.2⟩
        obtain rfl : e' = e := by
          by_contra hne
          exact hyZ (mem_iUnion.2 ⟨⟨e', hne⟩, hye'⟩)
        exact ⟨hye', hyU, hyZ⟩
    · -- an edge of the fans: the curve is not moved there
      push Not at he
      obtain ⟨y, k, rfl⟩ := he
      have hside : lam.edgeSet (P.side (Sum.inr y) k) ⊆ P.fanFaces hsurj := by
        intro z hz
        have hz' : z ∈ lam.faceMap (Sum.inr y) ''
            {x : idealTriangle | (x : Fin 3 → ℝ) (k + 2) = 0} :=
          IdealTriangulation.edgeSet_side lam (Sum.inr y) k ▸ hz
        obtain ⟨x, -, hx⟩ := hz'
        exact mem_iUnion₂.2 ⟨Sum.inr y, by simp, x, hx⟩
      have hL : φ (γ i s) ∈ P.fanFaces hsurj := hside hse
      have hL₀ : γ i s ∈ P.fanFaces hsurj := by
        by_contra h
        have := hΨO 1 (γ i s) h
        rw [hΨ1] at this
        exact this hL
      have he0 : φ (γ i s) = γ i s := hfix _ hL₀
      rw [he0] at hse
      exact (ht i s _ hL₀ hse).comp_diffeomorph_of_fix φ (fun z hz => hfix z (hside hz)) hse
  · refine ⟨fun q => Ψ (q.1, γ i q.2),
      hΨ.comp (continuous_fst.prodMk ((hγ.contMDiff i).continuous.comp continuous_snd)),
      fun s => hΨ0 _, fun s => hΨ1 _, fun u s => ?_, fun u s hs => hΨf u _ fun h => h hs,
      fun u s hs => ?_, fun s hs => ?_⟩
    · show Ψ (u, γ i (s + 1)) = Ψ (u, γ i s)
      rw [hγ.periodic i s]
    · by_cases h : γ i s ∈ P.fanFaces hsurj
      · show Ψ (u, γ i s) ∈ P.oldFaces hsurj
        rwa [hΨf u _ fun h' => h' h]
      · exact (P.mem_oldFaces_or_mem_fanFaces hsurj _).resolve_right (hΨO u _ h)
    · by_contra h
      have := hΨO 1 (γ i s) h
      rw [hΨ1] at this
      exact this hs

/-- An arc of the moved curve which is homotopic with fixed ends into a boundary side gives one of
the old curve. -/
theorem exists_homotopy_sideSet_trans {γ γ₁ : ℝ → IdealRealization P.side}
    (hH : LoopHomotopicWithin (P.oldFaces hsurj) (P.fanFaces hsurj) γ γ₁) {t₁ t₂ : ℝ}
    {b : BoundarySide side₀} {G : ℝ × ℝ → IdealRealization side₀} (h12 : t₁ < t₂)
    (hlt : t₂ < t₁ + 1) (he₁ : γ₁ t₁ ∈ P.fanFaces hsurj) (he₂ : γ₁ t₂ ∈ P.fanFaces hsurj)
    (hint : ∀ s ∈ Ioo t₁ t₂, γ₁ s ∉ P.fanFaces hsurj)
    (hG : ContinuousOn G (Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂))
    (hG0 : ∀ s ∈ Icc t₁ t₂, P.incl (G (0, s)) = γ₁ s)
    (hG1 : ∀ s ∈ Icc t₁ t₂, G (1, s) ∈ sideSet b)
    (hGe : ∀ u ∈ Icc (0 : ℝ) 1, P.incl (G (u, t₁)) = γ₁ t₁ ∧ P.incl (G (u, t₂)) = γ₁ t₂) :
    ∃ (t₁ t₂ : ℝ) (b : BoundarySide side₀) (G : ℝ × ℝ → IdealRealization side₀),
      t₁ < t₂ ∧ t₂ < t₁ + 1 ∧ γ t₁ ∈ P.fanFaces hsurj ∧ γ t₂ ∈ P.fanFaces hsurj ∧
      (∀ s ∈ Ioo t₁ t₂, γ s ∉ P.fanFaces hsurj) ∧
      ContinuousOn G (Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂) ∧
      (∀ s ∈ Icc t₁ t₂, P.incl (G (0, s)) = γ s) ∧
      (∀ s ∈ Icc t₁ t₂, G (1, s) ∈ sideSet b) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, P.incl (G (u, t₁)) = γ t₁ ∧ P.incl (G (u, t₂)) = γ t₂ := by
  have h₁ : γ t₁ ∈ P.fanFaces hsurj := hH.mem_iff.1 he₁
  have h₂ : γ t₂ ∈ P.fanFaces hsurj := hH.mem_iff.1 he₂
  have e₁ : γ₁ t₁ = γ t₁ := hH.eq_of_mem h₁
  have e₂ : γ₁ t₂ = γ t₂ := hH.eq_of_mem h₂
  have hint' : ∀ s ∈ Ioo t₁ t₂, γ s ∉ P.fanFaces hsurj := fun s hs h =>
    hint s hs (hH.mem_iff.2 h)
  have hK : ∀ s ∈ Icc t₁ t₂, γ s ∈ P.oldFaces hsurj := fun s hs => by
    rcases hs.1.eq_or_lt with rfl | h1
    · rw [← e₁, ← hG0 _ hs, P.oldFaces_eq hsurj]
      exact mem_range_self _
    rcases hs.2.eq_or_lt with rfl | h2
    · rw [← e₂, ← hG0 _ hs, P.oldFaces_eq hsurj]
      exact mem_range_self _
    exact (P.mem_oldFaces_or_mem_fanFaces hsurj _).resolve_right (hint' s ⟨h1, h2⟩)
  obtain ⟨G₁, hG₁, hG₁0, hG₁1, hG₁e⟩ := P.exists_homotopy_incl hsurj hH h12.le hK h₁ h₂
  refine ⟨t₁, t₂, b, fun q => if q.1 ≤ 1 / 2 then G₁ (2 * q.1, q.2) else G (2 * q.1 - 1, q.2),
    h12, hlt, h₁, h₂, hint', ?_, fun s hs => ?_, fun s hs => ?_, fun u hu => ?_⟩
  · refine ContinuousOn.if (fun q hq => ?_) ?_ ?_
    · have hq2 : q.1 = 1 / 2 := frontier_le_subset_eq continuous_fst continuous_const hq.2
      rw [hq2, show (2 : ℝ) * (1 / 2) = 1 by norm_num, sub_self]
      exact P.incl_injective ((hG₁1 _ hq.1.2).trans (hG0 _ hq.1.2).symm)
    · exact hG₁.comp (by fun_prop) fun q hq => ⟨trivial, hq.1.2⟩
    · refine hG.comp (by fun_prop) fun q hq => ?_
      have hge : (1 : ℝ) / 2 ≤ q.1 := by
        have : q ∈ closure {q : ℝ × ℝ | (1 : ℝ) / 2 < q.1} := by simpa [not_le] using hq.2
        exact closure_lt_subset_le continuous_const continuous_fst this
      exact ⟨⟨by linarith, by linarith [hq.1.1.2]⟩, hq.1.2⟩
  · simp only [show (0 : ℝ) ≤ 1 / 2 by norm_num, if_true, mul_zero]
    exact hG₁0 s hs
  · simp only [show ¬ (1 : ℝ) ≤ 1 / 2 by norm_num, if_false]
    norm_num
    exact hG1 s hs
  · by_cases h : u ≤ 1 / 2
    · simp only [h, if_true]
      exact hG₁e _
    · simp only [h, if_false]
      have hge := not_le.1 h
      rw [← e₁, ← e₂]
      exact hGe _ ⟨by linarith, by linarith [hu.2]⟩

/-- A moved curve which lies in the surface and is null-homotopic there gives one for the old
curve. -/
theorem exists_nullHomotopy_trans {γ γ₁ : ℝ → IdealRealization P.side}
    (hH : LoopHomotopicWithin (P.oldFaces hsurj) (P.fanFaces hsurj) γ γ₁)
    {σ : ℝ → IdealRealization side₀} {x : IdealRealization side₀}
    (hσ : ∀ s, P.incl (σ s) = γ₁ s) (hnot : ∀ s, γ₁ s ∉ P.fanFaces hsurj)
    (hnull : LoopHomotopic σ fun _ => x) :
    ∃ (σ : ℝ → IdealRealization side₀) (x : IdealRealization side₀),
      (∀ s, P.incl (σ s) = γ s) ∧ (∀ s, γ s ∉ P.fanFaces hsurj) ∧
      LoopHomotopic σ fun _ => x := by
  obtain ⟨H, hH', h0, h1, hper, -, hKH, -⟩ := id hH
  have hnot' : ∀ s, γ s ∉ P.fanFaces hsurj := fun s h => hnot s (hH.mem_iff.2 h)
  have : Nonempty (IdealRealization side₀) := ⟨x⟩
  have hK : ∀ q : ℝ × ℝ, H q ∈ range P.incl := fun q => by
    rw [← P.oldFaces_eq hsurj]
    exact hKH q.1 q.2 ((P.mem_oldFaces_or_mem_fanFaces hsurj _).resolve_right (hnot' q.2))
  have hinv : ∀ q, P.incl (Function.invFun P.incl (H q)) = H q := fun q =>
    Function.invFun_eq (hK q)
  refine ⟨fun t => Function.invFun P.incl (H (0, t)), x, fun s => by rw [hinv, h0], hnot',
    LoopHomotopic.trans ⟨fun q => Function.invFun P.incl (H q),
      (P.isClosedEmbedding_incl hsurj).isEmbedding.isInducing.continuous_iff.2
        (hH'.congr fun q => (hinv q).symm), fun _ => rfl,
      fun t => P.incl_injective (by rw [hinv, h1, hσ]),
      fun u t => congrArg (Function.invFun P.incl) (hper u t)⟩ hnull⟩

/-- **U-turn moves for a system transverse in the fans.**  A curve system of the closure which
crosses the edges transversally at the times in the fans, each curve of which meets the surface
and none of which has a returning piece in a triangle of a fan, can be moved within the surface,
relative to the fans, to a normal curve system, unless one of its arcs in the surface is homotopic
with fixed ends in the surface to an arc of a boundary side, or one of its curves lies in the
surface and is null-homotopic there. -/
theorem exists_normal_or_returning_arc_of_fan {n : ℕ}
    {γ : Fin n → ℝ → IdealRealization P.side} (hγ : IsCurveSystem γ)
    (ht : ∀ i s e, γ i s ∈ P.fanFaces hsurj → γ i s ∈ (P.triangulation hsurj).edgeSet e →
      Skein.IsTransverseAtB (𝓡∂ 2) ((P.triangulation hsurj).edgeSet e) (γ i) s)
    (hA : ∀ i, (P.triangulation hsurj).HasNoReturnOutside (range Sum.inl) (γ i))
    (hold : ∀ i, ∃ t, γ i t ∈ range P.incl) :
    (∃ γ' : Fin n → ℝ → IdealRealization P.side, (P.triangulation hsurj).IsNormalSystem γ' ∧
      (∀ i, LoopHomotopicWithin (P.oldFaces hsurj) (P.fanFaces hsurj) (γ i) (γ' i)) ∧
      (⋃ i, range (γ' i)) ∩ P.fanFaces hsurj = (⋃ i, range (γ i)) ∩ P.fanFaces hsurj) ∨
    (∃ (i : Fin n) (t₁ t₂ : ℝ) (b : BoundarySide side₀)
        (G : ℝ × ℝ → IdealRealization side₀),
      t₁ < t₂ ∧ t₂ < t₁ + 1 ∧ γ i t₁ ∈ P.fanFaces hsurj ∧ γ i t₂ ∈ P.fanFaces hsurj ∧
      (∀ s ∈ Ioo t₁ t₂, γ i s ∉ P.fanFaces hsurj) ∧
      ContinuousOn G (Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂) ∧
      (∀ s ∈ Icc t₁ t₂, P.incl (G (0, s)) = γ i s) ∧
      (∀ s ∈ Icc t₁ t₂, G (1, s) ∈ sideSet b) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, P.incl (G (u, t₁)) = γ i t₁ ∧ P.incl (G (u, t₂)) = γ i t₂) ∨
    ∃ (i : Fin n) (σ : ℝ → IdealRealization side₀) (x : IdealRealization side₀),
      (∀ s, P.incl (σ s) = γ i s) ∧ (∀ s, γ i s ∉ P.fanFaces hsurj) ∧
      LoopHomotopic σ fun _ => x := by
  obtain ⟨γ₁, hγ₁, ht₁, hH₁⟩ := P.exists_isEdgeTransverse_within hsurj hγ ht
  have hA₁ : ∀ i, (P.triangulation hsurj).HasNoReturnOutside (range Sum.inl) (γ₁ i) := by
    intro i g hg l z t₁ t₂ h12 hz hlift hpos
    refine hA i g hg l z t₁ t₂ h12 hz (fun s hs => ?_) hpos
    obtain ⟨hm, e⟩ := hlift s hs
    have hs₁ : γ₁ i s ∈ P.fanFaces hsurj := mem_iUnion₂.2 ⟨g, hg, _, e⟩
    exact ⟨hm, e.trans ((hH₁ i).eq_of_mem ((hH₁ i).mem_iff.1 hs₁))⟩
  have hold₁ : ∀ i, ∃ t, γ₁ i t ∈ range P.incl := fun i => by
    obtain ⟨t, ht'⟩ := hold i
    rw [← P.oldFaces_eq hsurj] at ht' ⊢
    exact ⟨t, (hH₁ i).mem_of_mem ht'⟩
  rcases P.exists_normal_or_returning_arc hsurj hγ₁ ht₁ hA₁ hold₁ with
    ⟨γ', hn, hH, hfan⟩ | ⟨i, t₁, t₂, b, G, h12, hlt, he₁, he₂, hint, hG, hG0, hG1, hGe⟩ |
    ⟨i, σ, x, hσ, hnot, hnull⟩
  · refine Or.inl ⟨γ', hn, fun i => (hH₁ i).trans (hH i), hfan.trans ?_⟩
    ext z
    simp only [mem_inter_iff, mem_iUnion, mem_range, and_congr_left_iff]
    intro hz
    refine exists_congr fun i => exists_congr fun s => ⟨fun h => ?_, fun h => ?_⟩
    · rw [← h] at hz
      rw [← (hH₁ i).eq_of_mem ((hH₁ i).mem_iff.1 hz), h]
    · rw [← h] at hz
      rw [(hH₁ i).eq_of_mem hz, h]
  · refine Or.inr (Or.inl ⟨i, P.exists_homotopy_sideSet_trans hsurj (hH₁ i) h12 hlt he₁ he₂ hint
      hG hG0 hG1 hGe⟩)
  · exact Or.inr (Or.inr ⟨i, P.exists_nullHomotopy_trans hsurj (hH₁ i) hσ hnot hnull⟩)

end Surface.ClosurePattern
