/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.MullerBasisProof.Fans.Inclusion
import Canon.Lemmas.Skein.MullerBasisProof.UTurn.Within
import Canon.Lemmas.QuantumTrace.TriangleCurve
import Canon.Lemmas.Surface.NormalCurvePieces.Lift
import Canon.Lemmas.Surface.IdealRealization.Separated

/-!
# U-turn moves in a closed-up surface

Let `P` be a closure pattern of a labelling `side₀` with glued space `S`, and `γ` an
edge-transverse curve system of the closure each curve of which meets `S`, without returning
pieces in the triangles of the fans.  By U-turn moves in `S` it becomes a curve system `γ'` which
is the same in the fans and whose arcs in `S` are homotopic to those of `γ` with fixed ends in
`S`, such that `γ'` is normal, unless one of the arcs of `γ` in `S` is homotopic with fixed ends
into a boundary side, or one of the curves lies in `S` and is null-homotopic there.

## Main statements

* `Surface.ClosurePattern.isClosedEmbedding_incl`, `Surface.ClosurePattern.incl_mem_fanFaces_iff`:
  the inclusion of the surface; its boundary is where the fans are glued.
* `Surface.ClosurePattern.exists_homotopy_incl`: the arcs in `S` of curves which are homotopic
  within `S` are homotopic in `S` with fixed ends.
* `Surface.ClosurePattern.exists_normal_or_returning_arc`: the normalisation.
-/

universe u t

open scoped Manifold ContDiff
open Set Topology

noncomputable section

namespace Surface.ClosurePattern

open IdealRealization

variable {F : Type u} {E : Type t} {side₀ : F → Fin 3 → E} (P : ClosurePattern side₀)
  [Finite F] [hs₀ : Fact (SideLeTwo side₀)] (hsurj : ∀ e, ∃ f k, side₀ f k = e)

/-- The part of the closure covered by the triangles of the surface. -/
def oldFaces : Set (IdealRealization P.side) :=
  ⋃ g ∈ range (Sum.inl : F → P.Face), (P.triangulation hsurj).faceSet g

/-- The part of the closure covered by the triangles of the fans. -/
def fanFaces : Set (IdealRealization P.side) :=
  ⋃ g ∈ (range (Sum.inl : F → P.Face))ᶜ, (P.triangulation hsurj).faceSet g

/-- The part of the closure covered by the triangles of the surface is the surface. -/
theorem oldFaces_eq : P.oldFaces hsurj = range P.incl := by
  ext z
  simp only [oldFaces, mem_iUnion₂, mem_range]
  constructor
  · rintro ⟨_, ⟨f, rfl⟩, x, rfl⟩
    exact ⟨IdealRealization.mk side₀ f x, rfl⟩
  · rintro ⟨w, rfl⟩
    obtain ⟨f, x, rfl⟩ := exists_rep w
    exact ⟨Sum.inl f, ⟨f, rfl⟩, x, rfl⟩

/-- The triangles of the surface and those of the fans cover the closure. -/
theorem mem_oldFaces_or_mem_fanFaces (z : IdealRealization P.side) :
    z ∈ P.oldFaces hsurj ∨ z ∈ P.fanFaces hsurj := by
  obtain ⟨g, x, hx⟩ := (P.triangulation hsurj).exists_faceMap_eq z
  by_cases hg : g ∈ range (Sum.inl : F → P.Face)
  · exact Or.inl (mem_iUnion₂.2 ⟨g, hg, x, hx⟩)
  · exact Or.inr (mem_iUnion₂.2 ⟨g, hg, x, hx⟩)

include hsurj in
/-- The inclusion of the surface in its closure is a closed embedding. -/
theorem isClosedEmbedding_incl : IsClosedEmbedding P.incl := by
  refine .of_continuous_injective_isClosedMap (continuous_map _ Sum.inl_injective _ _)
    P.incl_injective fun C hC => ?_
  have e : P.incl '' C = ⋃ f : F, (P.triangulation hsurj).faceMap (Sum.inl f) ''
      ((IdealRealization.mk side₀ f) ⁻¹' C) := by
    ext z
    simp only [mem_image, mem_iUnion, mem_preimage]
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨f, x, rfl⟩ := exists_rep w
      exact ⟨f, x, hw, rfl⟩
    · rintro ⟨f, x, hx, rfl⟩
      exact ⟨_, hx, rfl⟩
  rw [e]
  exact isClosed_iUnion_of_finite fun f => (P.triangulation hsurj).isClosedMap_faceMap _ _
    (hC.preimage (continuous_mk side₀ f))

omit [Finite F] hs₀ in
/-- A side of a triangle of a fan with the label of a side of the surface is glued to a boundary
side. -/
theorem isBoundarySide_of_side_inr_eq {y : P.Ear} {l : Fin 3} {f : F} {k : Fin 3}
    (h : P.side (Sum.inr y) l = P.side (Sum.inl f) k) : IsBoundarySide side₀ f k := by
  rcases (P.side_eq_old_iff (p := (Sum.inr y, l))).1 h with ⟨g, k', h', -⟩ | ⟨b, -, hb⟩
  · simp at h'
  · obtain ⟨⟨g, k'⟩, hb'⟩ := b
    have e := hb' (f, k) hb.symm
    simp only [Prod.mk.injEq] at e
    rw [e.1, e.2]
    exact hb'

/-- The fans are glued to the surface exactly along its boundary. -/
theorem incl_mem_fanFaces_iff (z : IdealRealization side₀) :
    P.incl z ∈ P.fanFaces hsurj ↔ z ∈ (𝓡∂ 2).boundary (IdealRealization side₀) := by
  obtain ⟨f, x, rfl⟩ := exists_rep z
  rw [mk_mem_boundary_iff, incl_mk]
  simp only [fanFaces, mem_iUnion₂]
  constructor
  · rintro ⟨g, hg, x', hx'⟩
    rcases g with g | y
    · exact absurd ⟨g, rfl⟩ hg
    rcases (mk_eq_mk_iff (P.sideLeTwo_side hs₀.out)).1
      (show IdealRealization.mk P.side (Sum.inr y) x' = _ from hx') with ⟨e, -⟩ |
      ⟨k, l, -, hkl, -, hl, -, -⟩
    · simp at e
    · exact ⟨l, hl, P.isBoundarySide_of_side_inr_eq hkl⟩
  · rintro ⟨j, hj, hb⟩
    have hmem : (P.triangulation hsurj).faceMap (Sum.inl f) x ∈
        (P.triangulation hsurj).edgeSet (P.side (Sum.inl f) j) :=
      (P.triangulation hsurj).faceMap_mem_edgeSet (f := Sum.inl f) hj
    have e : P.side (Sum.inl f) j = P.side (Sum.inr ⟨⟨(f, j), hb⟩, 0⟩) 2 := by simp
    rw [e] at hmem
    have hmem' : IdealRealization.mk P.side (Sum.inl f) x ∈
        (P.triangulation hsurj).faceMap (Sum.inr ⟨⟨(f, j), hb⟩, 0⟩) ''
          {x : idealTriangle | (x : Fin 3 → ℝ) (2 + 2) = 0} :=
      IdealTriangulation.edgeSet_side (P.triangulation hsurj) _ _ ▸ hmem
    obtain ⟨x', -, hx'⟩ := hmem'
    exact ⟨Sum.inr ⟨⟨(f, j), hb⟩, 0⟩, by simp, x', hx'⟩

include hsurj in
/-- A homotopy within the surface, read in the surface.  Let the closed curve `γ` of the closure
be homotopic to `γ'` within the surface relative to the fans, let `γ` be in the surface on
`[t₁, t₂]` and, at `t₁` and `t₂`, in the fans.  Then there is a homotopy with fixed ends in the
surface from the arc of `γ` on `[t₁, t₂]` to that of `γ'`. -/
theorem exists_homotopy_incl {γ γ' : ℝ → IdealRealization P.side}
    (hH : LoopHomotopicWithin (P.oldFaces hsurj) (P.fanFaces hsurj) γ γ') {t₁ t₂ : ℝ}
    (ht : t₁ ≤ t₂) (hK : ∀ s ∈ Icc t₁ t₂, γ s ∈ P.oldFaces hsurj) (h₁ : γ t₁ ∈ P.fanFaces hsurj)
    (h₂ : γ t₂ ∈ P.fanFaces hsurj) :
    ∃ G : ℝ × ℝ → IdealRealization side₀, ContinuousOn G (univ ×ˢ Icc t₁ t₂) ∧
      (∀ s ∈ Icc t₁ t₂, P.incl (G (0, s)) = γ s) ∧ (∀ s ∈ Icc t₁ t₂, P.incl (G (1, s)) = γ' s) ∧
      ∀ u, P.incl (G (u, t₁)) = γ t₁ ∧ P.incl (G (u, t₂)) = γ t₂ := by
  obtain ⟨H, hH, h0, h1, -, hL, hKH, -⟩ := hH
  obtain ⟨z₀, hz₀⟩ : γ t₁ ∈ range P.incl := by
    rw [← P.oldFaces_eq hsurj]
    exact hK t₁ ⟨le_rfl, ht⟩
  have : Nonempty (IdealRealization side₀) := ⟨z₀⟩
  have hmem : ∀ q ∈ (univ : Set ℝ) ×ˢ Icc t₁ t₂, H q ∈ range P.incl := fun q hq => by
    rw [← P.oldFaces_eq hsurj]
    exact hKH q.1 q.2 (hK q.2 hq.2)
  have hinv : ∀ z ∈ range P.incl, P.incl (Function.invFun P.incl z) = z := fun z hz =>
    Function.invFun_eq hz
  refine ⟨fun q => Function.invFun P.incl (H q), ?_, fun s hs => ?_, fun s hs => ?_,
    fun u => ⟨?_, ?_⟩⟩
  · refine (P.isClosedEmbedding_incl hsurj).isEmbedding.isInducing.continuousOn_iff.2 ?_
    exact hH.continuousOn.congr fun q hq => hinv _ (hmem q hq)
  · rw [hinv _ (hmem (0, s) ⟨trivial, hs⟩), h0]
  · rw [hinv _ (hmem (1, s) ⟨trivial, hs⟩), h1]
  · rw [hinv _ (hmem (u, t₁) ⟨trivial, le_rfl, ht⟩), hL u t₁ h₁]
  · rw [hinv _ (hmem (u, t₂) ⟨trivial, ht, le_rfl⟩), hL u t₂ h₂]

/-- A curve which after the moves lies in an open face of the surface lies in the surface and is
null-homotopic there. -/
theorem exists_nullHomotopy_incl {γ γ' : ℝ → IdealRealization P.side}
    (hH : LoopHomotopicWithin (P.oldFaces hsurj) (P.fanFaces hsurj) γ γ')
    (hi : ∀ t e, γ' t ∉ (P.triangulation hsurj).edgeSet e) (hold : ∃ t, γ t ∈ range P.incl) :
    ∃ (σ : ℝ → IdealRealization side₀) (x : IdealRealization side₀),
      (∀ s, P.incl (σ s) = γ s) ∧ (∀ s, γ s ∉ P.fanFaces hsurj) ∧
        LoopHomotopic σ fun _ => x := by
  obtain ⟨H, hH', h0, h1, hper, hL, hKH, hL'⟩ := id hH
  set lam := P.triangulation hsurj
  -- the moved curve stays in one open face, a face of the surface
  have hface : ∀ t, ∃ (f : P.Face) (x : idealTriangle), (∀ i, 0 < (x : Fin 3 → ℝ) i) ∧
      lam.faceMap f x = γ' t := fun t =>
    (lam.exists_mem_edgeSet_or_exists_mem_image (γ' t)).elim
      (fun ⟨e, he⟩ => absurd he (hi t e)) fun ⟨f, x, hx, hxt⟩ => ⟨f, x, hx, hxt⟩
  choose f y hy hfy using hface
  have hc' : Continuous γ' := by
    rw [show γ' = fun t => H (1, t) from funext fun t => (h1 t).symm]
    exact hH'.comp (by fun_prop)
  have hloc : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_isOpen_fiber_apply]
    intro t
    have he : f ⁻¹' {f t} =
        γ' ⁻¹' (lam.faceMap (f t) '' {x : idealTriangle | ∀ i, 0 < (x : Fin 3 → ℝ) i}) := by
      ext t'
      constructor
      · intro h
        have h' : f t' = f t := h
        exact ⟨y t', hy t', by rw [← h', hfy t']⟩
      · rintro ⟨x, hx, hxt⟩
        exact ((lam.eq_of_faceMap_eq_of_pos hx (hxt.trans (hfy t').symm)).1).symm
    rw [he]
    exact (lam.isOpen_image_faceMap_setOf_forall_pos (f t)).preimage hc'
  obtain ⟨t₀, ht₀⟩ := hold
  have hf₀ : f t₀ ∈ range (Sum.inl : F → P.Face) := by
    rw [← P.oldFaces_eq hsurj] at ht₀
    have h := hH.mem_of_mem ht₀
    obtain ⟨g, hg, x, hx⟩ := mem_iUnion₂.1 h
    exact (lam.eq_of_faceMap_eq_of_pos (hy t₀) ((hfy t₀).trans hx.symm)).1 ▸ hg
  have hf : ∀ t, f t = f t₀ := fun t => hloc.apply_eq_of_preconnectedSpace t t₀
  -- so the old curve never meets the fans, and both curves and the homotopy lie in the surface
  have hnot : ∀ t, γ t ∉ P.fanFaces hsurj := fun t h => by
    have h' : γ' t ∈ P.fanFaces hsurj := (hH.mem_iff).2 h
    rw [← hfy t, hf t] at h'
    exact IdealTriangulation.faceMap_notMem_iUnion_of_pos hf₀ (hy t) h'
  have hK : ∀ q : ℝ × ℝ, H q ∈ range P.incl := fun q => by
    rw [← P.oldFaces_eq hsurj]
    exact hKH q.1 q.2 ((P.mem_oldFaces_or_mem_fanFaces hsurj _).resolve_right (hnot q.2))
  have : Nonempty (IdealRealization side₀) := ⟨(hK (0, 0)).choose⟩
  set G : ℝ × ℝ → IdealRealization side₀ := fun q => Function.invFun P.incl (H q) with hG
  have hinv : ∀ q, P.incl (G q) = H q := fun q => Function.invFun_eq (hK q)
  have hGc : Continuous G :=
    (P.isClosedEmbedding_incl hsurj).isEmbedding.isInducing.continuous_iff.2
      (hH'.congr fun q => (hinv q).symm)
  have hGp : ∀ u t, G (u, t + 1) = G (u, t) := fun u t =>
    congrArg (Function.invFun P.incl) (hper u t)
  -- the moved curve meets no edge of the surface
  obtain ⟨x, hx⟩ := IdealTriangulation.exists_nullHomotopy_of_forall_notMem_edgeSet
    (lam := IdealTriangulation.ofSide side₀ hsurj hs₀.out) (γ := fun t => G (1, t))
    (hGc.comp (by fun_prop)) (fun t => hGp 1 t) (by
      rintro t e ⟨g, k, z, he, hz, hzt⟩
      refine hi t (Label.old e) ⟨Sum.inl g, k, z, ?_, hz, ?_⟩
      · exact congrArg Label.old he
      · rw [← h1 t, ← hinv (1, t), ← hzt]
        rfl)
  refine ⟨fun t => G (0, t), x, fun s => by rw [hinv, h0], hnot, LoopHomotopic.trans ?_ hx⟩
  exact ⟨G, hGc, fun _ => rfl, fun _ => rfl, hGp⟩

/-- A piece which after the moves returns to the wall is an arc of the surface which is homotopic
with fixed ends into a boundary side. -/
theorem exists_homotopy_sideSet {γ γ' : ℝ → IdealRealization P.side}
    (hH : LoopHomotopicWithin (P.oldFaces hsurj) (P.fanFaces hsurj) γ γ')
    (hw : (P.triangulation hsurj).HasReturnToWall (range Sum.inl) γ') :
    ∃ (t₁ t₂ : ℝ) (b : BoundarySide side₀) (G : ℝ × ℝ → IdealRealization side₀),
      t₁ < t₂ ∧ t₂ < t₁ + 1 ∧ γ t₁ ∈ P.fanFaces hsurj ∧ γ t₂ ∈ P.fanFaces hsurj ∧
      (∀ s ∈ Ioo t₁ t₂, γ s ∉ P.fanFaces hsurj) ∧
      ContinuousOn G (Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂) ∧
      (∀ s ∈ Icc t₁ t₂, P.incl (G (0, s)) = γ s) ∧
      (∀ s ∈ Icc t₁ t₂, G (1, s) ∈ sideSet b) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, P.incl (G (u, t₁)) = γ t₁ ∧ P.incl (G (u, t₂)) = γ t₂ := by
  obtain ⟨_, ⟨f, rfl⟩, k, y, t₁, t₂, h12, hlt, hy, hlift, hpos, hy₁, hy₂, g, hg, l, hgl⟩ := hw
  rcases g with g | e
  · exact absurd ⟨g, rfl⟩ hg
  have hb : IsBoundarySide side₀ f k := P.isBoundarySide_of_side_inr_eq hgl
  set b : BoundarySide side₀ := ⟨(f, k), hb⟩
  -- the piece, in the surface
  classical
  have hy' : ∀ s ∈ Icc t₁ t₂, y s ∈ idealTriangle := fun s hs => (hlift s hs).1
  let Y : ℝ → idealTriangle := fun s =>
    if h : y s ∈ idealTriangle then ⟨y s, h⟩ else IdealRealization.centre
  have hY : ∀ s ∈ Icc t₁ t₂, (Y s : Fin 3 → ℝ) = y s := fun s hs => by
    simp only [Y, dif_pos (hy' s hs)]
  have hγ' : ∀ s ∈ Icc t₁ t₂, P.incl (IdealRealization.mk side₀ f (Y s)) = γ' s := fun s hs => by
    obtain ⟨h, e⟩ := hlift s hs
    rw [incl_mk, ← e]
    exact congrArg _ (Subtype.ext (hY s hs))
  have hbd : ∀ s ∈ Icc t₁ t₂, y s (k + 2) = 0 →
      IdealRealization.mk side₀ f (Y s) ∈ (𝓡∂ 2).boundary (IdealRealization side₀) :=
    fun s hs h => (mk_mem_boundary_iff f _).2 ⟨k, by rw [hY s hs]; exact h, hb⟩
  have hend : ∀ s ∈ Icc t₁ t₂, y s (k + 2) = 0 → γ s ∈ P.fanFaces hsurj ∧ γ s = γ' s := by
    intro s hs h
    have h' : γ' s ∈ P.fanFaces hsurj := by
      rw [← hγ' s hs, P.incl_mem_fanFaces_iff hsurj]
      exact hbd s hs h
    exact ⟨hH.mem_iff.1 h', (hH.eq_of_mem (hH.mem_iff.1 h')).symm⟩
  have e₁ := hend t₁ ⟨le_rfl, h12.le⟩ hy₁
  have e₂ := hend t₂ ⟨h12.le, le_rfl⟩ hy₂
  have hint : ∀ s ∈ Ioo t₁ t₂, γ s ∉ P.fanFaces hsurj := fun s hs h => by
    obtain ⟨hm, e⟩ := hlift s (Ioo_subset_Icc_self hs)
    have h' : γ' s ∈ P.fanFaces hsurj := hH.mem_iff.2 h
    rw [← e] at h'
    exact IdealTriangulation.faceMap_notMem_iUnion_of_pos (A := range Sum.inl) ⟨f, rfl⟩
      (hpos s hs) h'
  have hK : ∀ s ∈ Icc t₁ t₂, γ s ∈ P.oldFaces hsurj := fun s hs => by
    rcases hs.1.eq_or_lt with rfl | h1
    · rw [e₁.2, ← hγ' _ hs, P.oldFaces_eq hsurj]
      exact mem_range_self _
    rcases hs.2.eq_or_lt with rfl | h2
    · rw [e₂.2, ← hγ' _ hs, P.oldFaces_eq hsurj]
      exact mem_range_self _
    exact (P.mem_oldFaces_or_mem_fanFaces hsurj _).resolve_right (hint s ⟨h1, h2⟩)
  obtain ⟨G₁, hG₁, hG₁0, hG₁1, hG₁e⟩ := P.exists_homotopy_incl hsurj hH h12.le hK e₁.1 e₂.1
  -- flattening the piece onto its side
  have hp₁ : y t₁ (k + 1) ∈ Ioo (0 : ℝ) 1 :=
    ⟨(idealTriangle_pos_of_side (hy' t₁ ⟨le_rfl, h12.le⟩) hy₁).2,
      idealTriangle_lt_one (hy' t₁ ⟨le_rfl, h12.le⟩) _⟩
  have hp₂ : y t₂ (k + 1) ∈ Ioo (0 : ℝ) 1 :=
    ⟨(idealTriangle_pos_of_side (hy' t₂ ⟨h12.le, le_rfl⟩) hy₂).2,
      idealTriangle_lt_one (hy' t₂ ⟨h12.le, le_rfl⟩) _⟩
  set τ : ℝ → ℝ := fun s =>
    y t₁ (k + 1) + (s - t₁) / (t₂ - t₁) * (y t₂ (k + 1) - y t₁ (k + 1)) with hτ
  have hτm : ∀ s ∈ Icc t₁ t₂, τ s ∈ Ioo (0 : ℝ) 1 := fun s hs =>
    (convex_Ioo (0 : ℝ) 1).add_smul_sub_mem hp₁ hp₂
      ⟨div_nonneg (sub_nonneg.2 hs.1) (sub_pos.2 h12).le,
        (div_le_one (sub_pos.2 h12)).2 (sub_le_sub_right hs.2 _)⟩
  set c : ℝ × ℝ → Fin 3 → ℝ := fun q => (2 - 2 * q.1) • y q.2 + (2 * q.1 - 1) • sideAt k (τ q.2)
    with hc
  have hcm : MapsTo c (Icc (1 / 2 : ℝ) 1 ×ˢ Icc t₁ t₂) idealTriangle := fun q hq =>
    convex_idealTriangle (hy' q.2 hq.2) (sideAt_mem k (hτm q.2 hq.2).1 (hτm q.2 hq.2).2)
      (by linarith [hq.1.2]) (by linarith [hq.1.1]) (by ring)
  have hcc : ContinuousOn c (Icc (1 / 2 : ℝ) 1 ×ˢ Icc t₁ t₂) :=
    ((continuous_const.sub (continuous_const.mul continuous_fst)).continuousOn.smul
      (hy.comp continuous_snd.continuousOn fun q hq => hq.2)).add
      (((continuous_const.mul continuous_fst).sub continuous_const).smul
        ((continuous_sideAt k).comp (by fun_prop))).continuousOn
  let G₂ : ℝ × ℝ → IdealRealization side₀ := fun q =>
    if h : c q ∈ idealTriangle then IdealRealization.mk side₀ f ⟨c q, h⟩
    else IdealRealization.mk side₀ f IdealRealization.centre
  have hG₂ : ContinuousOn G₂ (Icc (1 / 2 : ℝ) 1 ×ˢ Icc t₁ t₂) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine ((continuous_mk side₀ f).comp
      ((continuousOn_iff_continuous_domRestrict.1 hcc).subtype_mk fun q => hcm q.2)).congr
      fun q => ?_
    simp [G₂, Set.domRestrict, hcm q.2]
  have hmid : ∀ s ∈ Icc t₁ t₂, G₁ (1, s) = G₂ (1 / 2, s) := fun s hs => by
    apply P.incl_injective
    have e : c (1 / 2, s) = y s := by
      simp only [hc]
      norm_num
    simp only [G₂, dif_pos (show c (1 / 2, s) ∈ idealTriangle from e ▸ hy' s hs), hG₁1 s hs,
      ← hγ' s hs]
    exact congrArg (fun z => P.incl (IdealRealization.mk side₀ f z))
      (Subtype.ext ((hY s hs).trans e.symm))
  refine ⟨t₁, t₂, b, fun q => if q.1 ≤ 1 / 2 then G₁ (2 * q.1, q.2) else G₂ q, h12, hlt, e₁.1,
    e₂.1, hint, ?_, fun s hs => ?_, fun s hs => ?_, fun u hu => ?_⟩
  · refine ContinuousOn.if (fun q hq => ?_) ?_ (hG₂.mono ?_)
    · have hq2 : q.1 = 1 / 2 := frontier_le_subset_eq continuous_fst continuous_const hq.2
      obtain ⟨u, s⟩ := q
      subst hq2
      rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num]
      exact hmid s hq.1.2
    · exact hG₁.comp (by fun_prop) fun q hq => ⟨trivial, hq.1.2⟩
    · rintro q ⟨hq, hq'⟩
      have hge : (1 : ℝ) / 2 ≤ q.1 := by
        have : q ∈ closure {q : ℝ × ℝ | (1 : ℝ) / 2 < q.1} := by simpa [not_le] using hq'
        exact closure_lt_subset_le continuous_const continuous_fst this
      exact ⟨⟨hge, hq.1.2⟩, hq.2⟩
  · simp only [show (0 : ℝ) ≤ 1 / 2 by norm_num, if_true, mul_zero]
    exact hG₁0 s hs
  · simp only [show ¬ (1 : ℝ) ≤ 1 / 2 by norm_num, if_false, G₂]
    have e : c (1, s) = sideAt k (τ s) := by
      simp only [hc]
      norm_num
    rw [dif_pos (hcm (x := (1, s)) ⟨⟨by norm_num, le_rfl⟩, hs⟩)]
    exact ⟨_, by simp only [e]; exact sideAt_add_two k _, rfl⟩
  · by_cases h : u ≤ 1 / 2
    · simp only [h, if_true]
      exact hG₁e _
    simp only [h, if_false]
    have hu' : (u, t₁) ∈ Icc (1 / 2 : ℝ) 1 ×ˢ Icc t₁ t₂ :=
      ⟨⟨(not_le.1 h).le, hu.2⟩, le_rfl, h12.le⟩
    have hu'' : (u, t₂) ∈ Icc (1 / 2 : ℝ) 1 ×ˢ Icc t₁ t₂ :=
      ⟨⟨(not_le.1 h).le, hu.2⟩, h12.le, le_rfl⟩
    have c₁ : c (u, t₁) = y t₁ := by
      simp only [hc, hτ, sub_self, zero_div, zero_mul, add_zero]
      rw [← eq_sideAt (hy' t₁ ⟨le_rfl, h12.le⟩) hy₁, ← add_smul]
      ring_nf
      exact one_smul _ _
    have c₂ : c (u, t₂) = y t₂ := by
      simp only [hc, hτ, div_self (sub_pos.2 h12).ne', one_mul, add_sub_cancel]
      rw [← eq_sideAt (hy' t₂ ⟨h12.le, le_rfl⟩) hy₂, ← add_smul]
      ring_nf
      exact one_smul _ _
    simp only [G₂, dif_pos (hcm hu'), dif_pos (hcm hu''), e₁.2, e₂.2, ← hγ' t₁ ⟨le_rfl, h12.le⟩,
      ← hγ' t₂ ⟨h12.le, le_rfl⟩]
    exact ⟨congrArg (fun z => P.incl (IdealRealization.mk side₀ f z))
        (Subtype.ext (c₁.trans (hY t₁ ⟨le_rfl, h12.le⟩).symm)),
      congrArg (fun z => P.incl (IdealRealization.mk side₀ f z))
        (Subtype.ext (c₂.trans (hY t₂ ⟨h12.le, le_rfl⟩).symm))⟩

/-- **U-turn moves in a closed-up surface.**  An edge-transverse curve system of the closure,
each curve of which meets the surface and none of which has a returning piece in a triangle of a
fan, can be moved within the surface, relative to the fans, to an edge-transverse curve system
which is normal, unless one of its arcs in the surface, between two times in the fans and with
none between them, is homotopic with fixed ends in the surface to an arc of a boundary side, or
one of its curves lies in the surface and is null-homotopic there. -/
theorem exists_normal_or_returning_arc {n : ℕ} {γ : Fin n → ℝ → IdealRealization P.side}
    (hγ : IsCurveSystem γ) (ht : ∀ i, (P.triangulation hsurj).IsEdgeTransverse (γ i))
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
  have : T2Space (IdealRealization P.side) := (P.triangulation hsurj).t2Space
  have : BoundarylessManifold (𝓡∂ 2) (IdealRealization P.side) :=
    ModelWithCorners.Boundaryless.iff_boundary_eq_empty.1 P.boundary_eq_empty
  obtain ⟨γ', hγ', ht', hH, -, hfin⟩ :=
    IdealTriangulation.exists_hasNoReturn_or_hasReturnToWall
      (IdealTriangulation.isSmooth_ofSide (side := P.side) (P.side_surjective hsurj)) hγ ht hA
  replace hH : ∀ i, LoopHomotopicWithin (P.oldFaces hsurj) (P.fanFaces hsurj) (γ i) (γ' i) := hH
  rcases hfin with hnr | ⟨i, hw⟩
  · by_cases hedge : ∀ i, ∃ t e, γ' i t ∈ (P.triangulation hsurj).edgeSet e
    · refine Or.inl ⟨γ', ⟨hγ', hedge, ht', hnr⟩, hH, ?_⟩
      ext z
      simp only [mem_inter_iff, mem_iUnion, mem_range, and_congr_left_iff]
      intro hz
      refine exists_congr fun i => exists_congr fun s => ⟨fun h => ?_, fun h => ?_⟩
      · rw [← h] at hz
        rw [← (hH i).eq_of_mem ((hH i).mem_iff.1 hz), h]
      · rw [← h] at hz
        rw [(hH i).eq_of_mem hz, h]
    · -- a curve in an open face of the surface
      push Not at hedge
      obtain ⟨i, hi⟩ := hedge
      obtain ⟨σ, x, h⟩ := P.exists_nullHomotopy_incl hsurj (hH i) hi (hold i)
      exact Or.inr (Or.inr ⟨i, σ, x, h⟩)
  · -- a piece which returns to a boundary side
    exact Or.inr (Or.inl ⟨i, P.exists_homotopy_sideSet hsurj (hH i) hw⟩)

end Surface.ClosurePattern
