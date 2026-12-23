/-
From a truncated cut of a two-dimensional bordism to a cut system of its interior.
-/
import Canon.Lemmas.Skein.FiniteGeneration.BlockUnion
import Canon.Lemmas.Skein.FiniteGeneration.TruncCutCells

/-!
# From a truncated cut to a cut system

A truncated cut of a two-dimensional bordism covers the bordism minus the open collars of some
depths of its two ends.  The collars are products of a half line with the end circles: the
points of a collar at positive depth are cut into the products of the open interval of depths
with the arcs of the end circle, the edges being the rays over the feet.  A ray runs out to the
boundary of the bordism, so that it is closed in the interior.  Together with the truncated cut
this is a cut system of the interior of the bordism.

## Main results

* `BordismB.exists_end_collar`: a piece which ends at the depth `D` of a collar is extended by
  rays to all positive depths.
* `BordismB.TruncCut.nonempty_cutSystem`: a two-dimensional bordism with a truncated cut has a
  cut system.
-/

open scoped Manifold ContDiff
open Set Function Manifold

noncomputable section

namespace BordismB

open Skein

section Collar

variable {X L : Type*} {κ : EuclideanHalfSpace 1 × L → X}

/-- **A ray of a collar is closed up to the boundary.**  The limit points of the ray of a
collar over a point `q` of the end, between the depths `0` and `D`, lie on the ray or at the
depth `0`. -/
theorem closure_collar_ray_subset [TopologicalSpace X] [T2Space X] [TopologicalSpace L]
    (hκ : Continuous κ) (D : ℝ) (q : L) :
    closure (κ '' {p | p.1.1 0 ∈ Ioc 0 D ∧ p.2 ∈ ({q} : Set L)}) ⊆
      κ '' {p | p.1.1 0 ∈ Ioc 0 D ∧ p.2 ∈ ({q} : Set L)} ∪ κ '' {p | p.1.1 0 = 0} := by
  have hK : IsCompact (κ '' ((fun t : ℝ => (halfLineMk t, q)) '' Icc 0 D)) :=
    (isCompact_Icc.image (continuous_halfLineMk.prodMk continuous_const)).image hκ
  refine (closure_minimal ?_ hK.isClosed).trans ?_
  · rintro _ ⟨p, ⟨hp, hq⟩, rfl⟩
    rw [mem_singleton_iff] at hq
    refine ⟨p, ⟨p.1.1 0, ⟨hp.1.le, hp.2⟩, ?_⟩, rfl⟩
    exact Prod.ext (halfLineMk_coord p.1) hq.symm
  · rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    rcases ht.1.eq_or_lt with rfl | h0
    · exact Or.inr ⟨(halfLineMk 0, q), halfLineCoord_mk_of_nonneg le_rfl, rfl⟩
    · refine Or.inl ⟨(halfLineMk t, q), ⟨?_, rfl⟩, rfl⟩
      change halfLineCoord (halfLineMk t) ∈ Ioc 0 D
      rw [halfLineCoord_mk_of_nonneg h0.le]
      exact ⟨h0, ht.2⟩

end Collar

/-- **Extending a piece to the end of a collar.**  Let `κ` be a collar of an end of a surface,
cut into arcs at the feet `Q`, and let a piece of a cut system cover no point of the collar of
depth less than `D`, cover the circle at the depth `D`, and have the points of this circle over
the feet as vertices.  Then there is a piece which covers in addition the points of the collar
at the depths in `(0, D)`; the vertices of the given piece outside the collar remain vertices,
and every edge of the new piece is an edge of the given piece or the ray of the collar over a
point of the end, between the depths `0` and `D`. -/
theorem exists_end_collar {X L : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] [TopologicalSpace L]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) L] {κ : EuclideanHalfSpace 1 × L → X}
    (hκ : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ κ) (hi : Injective κ) {Q : Set L}
    (A : ArcSystem L Q) (P : CutPiece (𝓡∂ 2) X) {D : ℝ} (hD0 : 0 < D)
    (hP : Disjoint P.carrier (κ '' {p | p.1.1 0 < D}))
    (hD : κ '' {p | p.1.1 0 = D} ⊆ P.carrier)
    (hV : ∀ q ∈ Q, P.IsVertex (κ (halfLineMk D, q))) :
    ∃ P' : CutPiece (𝓡∂ 2) X,
      P'.carrier = P.carrier ∪ κ '' {p | p.1.1 0 ∈ Ioo 0 D} ∧
      (∀ z, P.IsVertex z → z ∉ range κ → P'.IsVertex z) ∧
      ∀ a : P'.Edge, (∃ b : P.Edge, P'.edgeSet a = P.edgeSet b) ∨
        ∃ q, P'.edgeSet a = κ '' {p | p.1.1 0 ∈ Ioc 0 D ∧ p.2 ∈ ({q} : Set L)} := by
  have hc : IsBand (𝓡∂ 2) (collarBand κ) (Ioi 0) := isBand_collarBand hκ hi
  have hIoo : Ioo 0 D ⊆ Ici (0 : ℝ) := fun s hs => hs.1.le
  have hIoc : Ioc 0 D ⊆ Ici (0 : ℝ) := fun s hs => hs.1.le
  have hdepth : ∀ {s : ℝ} (y : L), 0 < s → (halfLineMk s, y).1.1 0 = s := fun {s} y hs =>
    halfLineCoord_mk_of_nonneg hs.le
  obtain ⟨P', hcar, hvert, hedge⟩ := hc.exists_union_endBlock A P hD0 (fun s hs => hs.1)
    (by
      rintro z ⟨hzP, ⟨s, y⟩, ⟨hs, -⟩, rfl⟩
      rcases hs.2.eq_or_lt with rfl | hlt
      · exact ⟨(s, y), ⟨rfl, mem_univ _⟩, rfl⟩
      · exfalso
        refine disjoint_left.1 hP hzP ⟨(halfLineMk s, y), ?_, rfl⟩
        change (halfLineMk s, y).1.1 0 < D
        rw [hdepth y hs.1]
        exact hlt)
    hV
  refine ⟨P', ?_, fun z hz hnot => hvert z hz ?_, fun a => ?_⟩
  · have himg : collarBand κ '' (Ioo 0 D ×ˢ univ) = κ '' {p | p.1.1 0 ∈ Ioo 0 D} := by
      rw [image_collarBand κ hIoo]
      simp
    rw [hcar, himg]
    refine union_eq_left.2 (subset_union_of_subset_left ?_ _)
    rintro _ ⟨⟨s, q⟩, ⟨hs, -⟩, rfl⟩
    rw [mem_singleton_iff] at hs
    subst hs
    exact hD ⟨(halfLineMk s, q), hdepth q hD0, rfl⟩
  · rintro ⟨p, -, rfl⟩
    exact hnot (mem_range_self _)
  · rcases hedge a with h | ⟨q, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨q, h.trans (image_collarBand κ hIoc {q})⟩

variable {M N : ClosedOrientedManifold 1}

/-- **From a truncated cut to a cut system.**  A two-dimensional bordism with a truncated cut
has a cut system: the cells and the edges of the truncated cut, together with the products of
the open intervals of depths with the arcs of the two end circles, as cells, and the rays of
the two collars over the feet, as edges. -/
theorem TruncCut.nonempty_cutSystem {W : BordismB M N} (T : TruncCut W) :
    Nonempty (CutSystem (𝓡∂ 2) W.carrier) := by
  have hdisj : ∀ (p : EuclideanHalfSpace 1 × M.carrier) (p' : EuclideanHalfSpace 1 × N.carrier),
      W.inCollar p ≠ W.outCollar p' := fun p p' h =>
    disjoint_left.1 W.disjoint_range (mem_range_self p) ⟨p', h.symm⟩
  -- the incoming collar
  have hP₀ : Disjoint T.piece.carrier (W.inCollar '' {p | p.1.1 0 < T.depthIn}) := by
    rw [T.carrier_eq]
    exact disjoint_left.2 fun z hz hz' => hz (Or.inl hz')
  have hD₀ : W.inCollar '' {p | p.1.1 0 = T.depthIn} ⊆ T.piece.carrier := by
    rintro _ ⟨p, hp, rfl⟩
    rw [T.carrier_eq]
    rintro (⟨p', hp', heq⟩ | ⟨p', -, heq⟩)
    · rw [W.injective_inCollar heq] at hp'
      exact absurd (hp : p.1.1 0 = T.depthIn) (ne_of_lt hp')
    · exact hdisj p p' heq.symm
  obtain ⟨P₁, hcar₁, hvert₁, hedge₁⟩ := exists_end_collar W.isLocalDiffeomorph_inCollar
    W.injective_inCollar T.arcsIn T.piece T.depthIn_pos hP₀ hD₀ T.isVertex_inCollar
  -- the outgoing collar
  have hP₁ : Disjoint P₁.carrier (W.outCollar '' {p | p.1.1 0 < T.depthOut}) := by
    rw [hcar₁, T.carrier_eq]
    refine disjoint_left.2 fun z hz hz' => ?_
    rcases hz with hz | ⟨p, -, rfl⟩
    · exact hz (Or.inr hz')
    · obtain ⟨p', -, heq⟩ := hz'
      exact hdisj p p' heq.symm
  have hD₁ : W.outCollar '' {p | p.1.1 0 = T.depthOut} ⊆ P₁.carrier := by
    rintro _ ⟨p, hp, rfl⟩
    rw [hcar₁, T.carrier_eq]
    refine Or.inl ?_
    rintro (⟨p', -, heq⟩ | ⟨p', hp', heq⟩)
    · exact hdisj p' p heq
    · rw [W.injective_outCollar heq] at hp'
      exact absurd (hp : p.1.1 0 = T.depthOut) (ne_of_lt hp')
  obtain ⟨P₂, hcar₂, -, hedge₂⟩ := exists_end_collar W.isLocalDiffeomorph_outCollar
    W.injective_outCollar T.arcsOut P₁ T.depthOut_pos hP₁ hD₁ fun q hq =>
      hvert₁ _ (T.isVertex_outCollar q hq) fun ⟨p, hp⟩ => hdisj p _ hp
  refine ⟨{ toCutPiece := P₂, carrier_eq := ?_, closure_edgeSet_subset := fun a => ?_ }⟩
  · rw [hcar₂, hcar₁, T.carrier_eq, ← ModelWithCorners.compl_boundary, W.boundary_eq]
    ext z
    constructor
    · rintro ((hz | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩)
      · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
        · exact hz (Or.inl ⟨p, lt_of_eq_of_lt (show p.1.1 0 = 0 from hp) T.depthIn_pos, rfl⟩)
        · exact hz (Or.inr ⟨p, lt_of_eq_of_lt (show p.1.1 0 = 0 from hp) T.depthOut_pos, rfl⟩)
      · rintro (⟨p', hp', heq⟩ | ⟨p', -, heq⟩)
        · rw [W.injective_inCollar heq] at hp'
          exact absurd (hp' : p.1.1 0 = 0) hp.1.ne'
        · exact hdisj p p' heq.symm
      · rintro (⟨p', -, heq⟩ | ⟨p', hp', heq⟩)
        · exact hdisj p' p heq
        · rw [W.injective_outCollar heq] at hp'
          exact absurd (hp' : p.1.1 0 = 0) hp.1.ne'
    · intro hz
      by_cases h1 : z ∈ W.inCollar '' {p | p.1.1 0 < T.depthIn}
      · obtain ⟨p, hp, rfl⟩ := h1
        refine Or.inl (Or.inr ⟨p, ⟨lt_of_le_of_ne p.1.2 fun h0 => ?_, hp⟩, rfl⟩)
        exact hz (Or.inl ⟨p, h0.symm, rfl⟩)
      · by_cases h2 : z ∈ W.outCollar '' {p | p.1.1 0 < T.depthOut}
        · obtain ⟨p, hp, rfl⟩ := h2
          refine Or.inr ⟨p, ⟨lt_of_le_of_ne p.1.2 fun h0 => ?_, hp⟩, rfl⟩
          exact hz (Or.inr ⟨p, h0.symm, rfl⟩)
        · exact Or.inl (Or.inl fun h => h.elim h1 h2)
  · -- every edge is a segment of the truncated cut or a ray of one of the two collars
    rcases hedge₂ a with ⟨b, hb⟩ | ⟨q, hq⟩
    · rcases hedge₁ b with ⟨b', hb'⟩ | ⟨q, hq⟩
      · rw [hb, hb', (T.piece.isCompact_edgeSet (T.ray_eq_false b')).isClosed.closure_eq]
        exact subset_union_left
      · rw [hb, hq, W.boundary_eq]
        exact (closure_collar_ray_subset W.isLocalDiffeomorph_inCollar.contMDiff.continuous
          T.depthIn q).trans (union_subset_union_right _ subset_union_left)
    · rw [hq, W.boundary_eq]
      exact (closure_collar_ray_subset W.isLocalDiffeomorph_outCollar.contMDiff.continuous
        T.depthOut q).trans (union_subset_union_right _ subset_union_right)

end BordismB
