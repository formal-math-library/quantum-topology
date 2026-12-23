/-
Ideal triangulations which differ by an arc in the square of two faces are isotopic.
-/
import Canon.Lemmas.Surface.IdealRealization.SquareChart
import Canon.Lemmas.Surface.GenusReduction
import Canon.Lemmas.Topology.ClosedLift
import Canon.Lemmas.Topology.AlexanderTrick
import Canon.Lemmas.Topology.SphereCone

/-!
# Arcs in the square of two faces

Let `f₁ ≠ f₂` be two faces of an ideal triangulation `T` glued along an edge `i`, and let `T₁` be
an ideal triangulation of the same surface which has the edges of `T` except that its edge `i`
is another arc inside the square of `f₁` and `f₂`, between two different faces of `T₁`
(`Surface.SquareChart.InSquare`).  Then the two faces of `T₁` along `i` fill the same square, and
the parametrisation of the square by `T₁` is the parametrisation by `T` composed with a
homeomorphism of the plane square.  The ends of the arc go to two corners of the square, and two
such triangulations whose arcs go to the same two corners are isotopic: coning off the boundary
values of the two homeomorphisms of the plane square gives a homeomorphism of the square which
fixes its boundary and moves one arc to the other, and the Alexander trick makes it an isotopy,
which is carried to the surface.

## Main statements

* `Surface.SquareChart.InSquare.image_inner_eq`, `Surface.SquareChart.InSquare.range_eq`: the
  two faces of `T₁` along the arc fill the square.
* `Surface.SquareChart.InSquare.exists_homeomorph_square`: the two parametrisations of the square
  differ by a homeomorphism of the closed plane square.
* `Surface.SquareChart.exists_isotopic_push`: a homeomorphism of the plane square which fixes
  its boundary is carried to a homeomorphism of the surface isotopic to the identity.
* `Surface.SquareChart.exists_fix_boundary`: straightening along the boundary.
* `Surface.SquareChart.isIsotopic_of_inSquare`: arcs in the square with the same two ends give
  isotopic triangulations.
-/

open Topology Metric Set

namespace Surface

namespace SquareChart

open IdealTriangulation

variable {F F' F'' E : Type*} {S : Type*} [TopologicalSpace S]

/-! ### Triangulations that differ inside a square -/

/-- The ideal triangulation `T₁` has the edges of `T`, except that the edge `i` of `T` between
the faces `f₁` and `f₂` is replaced by an arc inside the square of these two faces, which in
`T₁` is the side `l₁` of the face `g₁` and the side `l₂` of another face `g₂`. -/
def InSquare (T : IdealTriangulation S F E) (f₁ : F) (k₁ : Fin 3) (f₂ : F) (k₂ : Fin 3)
    (T₁ : IdealTriangulation S F' E) (g₁ : F') (l₁ : Fin 3) (g₂ : F') (l₂ : Fin 3) : Prop :=
  g₁ ≠ g₂ ∧ T₁.side g₁ l₁ = T₁.side g₂ l₂ ∧ T₁.side g₁ l₁ = T.side f₁ k₁ ∧
    (∀ e, e ≠ T.side f₁ k₁ → T₁.edgeSet e = T.edgeSet e) ∧
    T₁.edgeSet (T.side f₁ k₁) ⊆ range (chart T f₁ k₁ f₂ k₂)

/-- The open square is preconnected. -/
theorem isPreconnected_inner : IsPreconnected inner := by
  have hind : IsInducing (fun w : Punctured => ((w : Square) : ℝ × ℝ)) :=
    IsInducing.subtypeVal.comp IsInducing.subtypeVal
  rw [← hind.isPreconnected_image]
  have h : (fun w : Punctured => ((w : Square) : ℝ × ℝ)) '' inner = ball 0 1 := by
    ext p
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact mem_ball_zero_iff.2 (mem_inner_iff_norm_lt.1 hw)
    · intro hp
      obtain ⟨w, hw, rfl⟩ := exists_mem_inner_of_norm_lt (mem_ball_zero_iff.1 hp)
      exact ⟨w, hw, rfl⟩
  rw [h]
  exact (convex_ball _ _).isPreconnected

section Compare

variable {T : IdealTriangulation S F E} {f₁ : F} {k₁ : Fin 3} {f₂ : F} {k₂ : Fin 3}
  {T₁ : IdealTriangulation S F' E} {g₁ : F'} {l₁ : Fin 3} {g₂ : F'} {l₂ : Fin 3}

/-- The new arc lies in the image of the open square. -/
theorem InSquare.edgeSet_subset (hf : f₁ ≠ f₂) (hd : T.side f₁ k₁ = T.side f₂ k₂)
    (h : InSquare T f₁ k₁ f₂ k₂ T₁ g₁ l₁ g₂ l₂) :
    T₁.edgeSet (T.side f₁ k₁) ⊆ chart T f₁ k₁ f₂ k₂ '' inner := by
  intro s hs
  obtain ⟨z, rfl⟩ := h.2.2.2.2 hs
  by_cases hz : z ∈ inner
  · exact ⟨z, hz, rfl⟩
  · obtain ⟨e, he, hze⟩ := exists_mem_edgeSet_of_notMem_inner hf hd hz
    rw [← h.2.2.2.1 e he] at hze
    exact absurd hs (Set.disjoint_left.1 (T₁.edgeSet_disjoint he) hze)

/-- The two faces of `T₁` along the new arc fill the open square of `f₁` and `f₂`: the two
parametrisations have the same image of the open square. -/
theorem InSquare.image_inner_eq (hf : f₁ ≠ f₂) (hd : T.side f₁ k₁ = T.side f₂ k₂)
    (h : InSquare T f₁ k₁ f₂ k₂ T₁ g₁ l₁ g₂ l₂) :
    chart T₁ g₁ l₁ g₂ l₂ '' inner = chart T f₁ k₁ f₂ k₂ '' inner := by
  obtain ⟨hg, hd₁, hi, he, hsub⟩ := h
  have hh : InSquare T f₁ k₁ f₂ k₂ T₁ g₁ l₁ g₂ l₂ := ⟨hg, hd₁, hi, he, hsub⟩
  -- a point of the new arc lies in both images
  obtain ⟨s, hs⟩ := T₁.edgeSet_nonempty (T.side f₁ k₁)
  have hsQ : s ∈ chart T f₁ k₁ f₂ k₂ '' inner := hh.edgeSet_subset hf hd hs
  have hsQ₁ : s ∈ chart T₁ g₁ l₁ g₂ l₂ '' inner := by
    rw [← hi, edgeSet_eq_image hg hd₁] at hs
    obtain ⟨z, hz, rfl⟩ := hs
    exact ⟨z, hz.1, rfl⟩
  have hc : Continuous (chart T f₁ k₁ f₂ k₂) := continuous_chart hf hd
  have hc₁ : Continuous (chart T₁ g₁ l₁ g₂ l₂) := continuous_chart hg hd₁
  refine Subset.antisymm ?_ ?_
  · refine IsPreconnected.subset_left_of_subset_union (isOpen_image_inner hf hd)
      (isClosedMap_chart hf hd).isClosed_range.isOpen_compl ?_ ?_ ⟨s, hsQ₁, hsQ⟩
      (isPreconnected_inner.image _ hc₁.continuousOn)
    · exact Set.disjoint_left.2 fun x hx hx' => hx' (image_subset_range _ _ hx)
    · rintro _ ⟨z₁, hz₁, rfl⟩
      by_cases hr : chart T₁ g₁ l₁ g₂ l₂ z₁ ∈ range (chart T f₁ k₁ f₂ k₂)
      · obtain ⟨z, hz⟩ := hr
        by_cases hzi : z ∈ inner
        · exact Or.inl ⟨z, hzi, hz⟩
        · obtain ⟨e, hee, hze⟩ := exists_mem_edgeSet_of_notMem_inner hf hd hzi
          rw [hz, ← he e hee] at hze
          exact absurd hze (Set.disjoint_left.1
            (disjoint_image_inner_edgeSet hg hd₁ (hi ▸ hee)) ⟨z₁, hz₁, rfl⟩)
      · exact Or.inr hr
  · refine IsPreconnected.subset_left_of_subset_union (isOpen_image_inner hg hd₁)
      (isClosedMap_chart hg hd₁).isClosed_range.isOpen_compl ?_ ?_ ⟨s, hsQ, hsQ₁⟩
      (isPreconnected_inner.image _ hc.continuousOn)
    · exact Set.disjoint_left.2 fun x hx hx' => hx' (image_subset_range _ _ hx)
    · rintro _ ⟨z, hz, rfl⟩
      by_cases hr : chart T f₁ k₁ f₂ k₂ z ∈ range (chart T₁ g₁ l₁ g₂ l₂)
      · obtain ⟨z₁, hz₁⟩ := hr
        by_cases hzi : z₁ ∈ inner
        · exact Or.inl ⟨z₁, hzi, hz₁⟩
        · obtain ⟨e, hee, hze⟩ := exists_mem_edgeSet_of_notMem_inner hg hd₁ hzi
          rw [hi] at hee
          rw [hz₁, he e hee] at hze
          exact absurd hze (Set.disjoint_left.1
            (disjoint_image_inner_edgeSet hf hd hee) ⟨z, hz, rfl⟩)
      · exact Or.inr hr

/-- The parametrisation of the square by `T₁` is the parametrisation by `T` composed with a
homeomorphism of the closed plane square, which permutes the corners and preserves the open
square. -/
theorem InSquare.exists_homeomorph_square (hf : f₁ ≠ f₂) (hd : T.side f₁ k₁ = T.side f₂ k₂)
    (h : InSquare T f₁ k₁ f₂ k₂ T₁ g₁ l₁ g₂ l₂) :
    ∃ G : Square ≃ₜ Square, G '' corners = corners ∧
      (∀ w : Square, ‖((G w : Square) : ℝ × ℝ)‖ < 1 ↔ ‖(w : ℝ × ℝ)‖ < 1) ∧
      ∀ z z' : Punctured, (z' : Square) = G z →
        chart T f₁ k₁ f₂ k₂ z' = chart T₁ g₁ l₁ g₂ l₂ z := by
  have himg := h.image_inner_eq hf hd
  obtain ⟨hg, hd₁, -⟩ := h
  obtain ⟨G₀, hG₀⟩ := IsClosedMap.exists_homeomorph_lift (isClosedMap_chart hf hd)
    (continuous_chart hf hd) (finite_preimage_chart hf hd) (isClosedMap_chart hg hd₁)
    (continuous_chart hg hd₁) (finite_preimage_chart hg hd₁) dense_inner
    (chart_injOn_inner hf hd) (preimage_image_chart_inner hf hd) (chart_injOn_inner hg hd₁)
    (preimage_image_chart_inner hg hd₁) himg.symm
    (fun z V hV => exists_isPreconnected_inter_inner z hV)
  obtain ⟨G, hG, hGc⟩ := PunctureExtension.exists_homeomorph_extending finite_corners
    finite_corners dense_compl_corners dense_compl_corners
    (fun b hb V hV => exists_isPreconnected_diff_corners hb hV)
    (fun b hb V hV => exists_isPreconnected_diff_corners hb hV) G₀
  have hkey : ∀ z : Punctured, z ∈ inner ↔ G₀ z ∈ inner := by
    intro z
    constructor
    · intro hz
      have h1 : chart T f₁ k₁ f₂ k₂ (G₀ z) ∈ chart T f₁ k₁ f₂ k₂ '' inner := by
        rw [hG₀, ← himg]
        exact mem_image_of_mem _ hz
      rw [← preimage_image_chart_inner hf hd]
      exact h1
    · intro hz
      have h1 : chart T₁ g₁ l₁ g₂ l₂ z ∈ chart T₁ g₁ l₁ g₂ l₂ '' inner := by
        rw [← hG₀, himg]
        exact mem_image_of_mem _ hz
      rw [← preimage_image_chart_inner hg hd₁]
      exact h1
  refine ⟨G, hGc, fun w => ?_, fun z z' hz => ?_⟩
  · by_cases hw : w ∈ corners
    · have hw' : G w ∈ corners := hGc ▸ mem_image_of_mem G hw
      have n1 : ¬ ‖(w : ℝ × ℝ)‖ < 1 := by
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, hw.1, hw.2, max_self]
        exact lt_irrefl 1
      have n2 : ¬ ‖((G w : Square) : ℝ × ℝ)‖ < 1 := by
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, hw'.1, hw'.2, max_self]
        exact lt_irrefl 1
      exact ⟨fun h => absurd h n2, fun h => absurd h n1⟩
    · have h1 := hG ⟨w, hw⟩
      have h2 := hkey ⟨w, hw⟩
      rw [mem_inner_iff_norm_lt, mem_inner_iff_norm_lt, ← h1] at h2
      exact h2.symm
  · have h1 : z' = G₀ z := Subtype.ext (hz.trans (hG z))
    rw [h1, hG₀]

end Compare

/-! ### Carrying a homeomorphism of the plane square to the surface -/

/-- A corner of the square has norm `1`. -/
theorem norm_of_mem_corners {w : Square} (hw : w ∈ corners) : ‖(w : ℝ × ℝ)‖ = 1 := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, hw.1, hw.2, max_self]

/-- A point of the square without corners outside the open square has norm `1`. -/
theorem norm_of_notMem_inner {z : Punctured} (hz : z ∉ inner) : ‖((z : Square) : ℝ × ℝ)‖ = 1 :=
  le_antisymm (mem_closedBall_zero_iff.1 (z : Square).2)
    (not_lt.1 fun h => hz (mem_inner_iff_norm_lt.2 h))

/-- The restriction to the square without corners of a homeomorphism of the closed square
which fixes the boundary pointwise. -/
def fixRestrict (e : Square ≃ₜ Square) (he : ∀ w : Square, ‖(w : ℝ × ℝ)‖ = 1 → e w = w) :
    Punctured ≃ₜ Punctured :=
  e.subtype fun w => by
    constructor
    · intro hw hew
      have h1 := he _ (norm_of_mem_corners hew)
      exact hw (e.injective h1 ▸ hew)
    · intro hew hw
      exact hew ((he w (norm_of_mem_corners hw)).symm ▸ hw)

/-- The restriction fixes the points outside the open square. -/
theorem fixRestrict_of_notMem_inner (e : Square ≃ₜ Square)
    (he : ∀ w : Square, ‖(w : ℝ × ℝ)‖ = 1 → e w = w) {z : Punctured} (hz : z ∉ inner) :
    fixRestrict e he z = z :=
  Subtype.ext (he _ (norm_of_notMem_inner hz))

section Push

variable (T : IdealTriangulation S F E) (f₁ : F) (k₁ : Fin 3) (f₂ : F) (k₂ : Fin 3)

/-- The self-map of the surface which is the self-map `φ` of the plane square inside the square
of the faces `f₁` and `f₂`, and the identity outside. -/
noncomputable def push (φ : Punctured → Punctured) (s : S) : S :=
  open Classical in
  if h : s ∈ range (chart T f₁ k₁ f₂ k₂) then chart T f₁ k₁ f₂ k₂ (φ h.choose) else s

variable {T f₁ k₁ f₂ k₂}

/-- The carried map on the square, for a map which fixes the boundary of the plane square. -/
theorem push_chart (hf : f₁ ≠ f₂) (hd : T.side f₁ k₁ = T.side f₂ k₂) {φ : Punctured → Punctured}
    (hφ : ∀ z, z ∉ inner → φ z = z) (z : Punctured) :
    push T f₁ k₁ f₂ k₂ φ (chart T f₁ k₁ f₂ k₂ z) = chart T f₁ k₁ f₂ k₂ (φ z) := by
  have h : chart T f₁ k₁ f₂ k₂ z ∈ range (chart T f₁ k₁ f₂ k₂) := mem_range_self z
  rw [push, dif_pos h]
  have hz' : chart T f₁ k₁ f₂ k₂ h.choose = chart T f₁ k₁ f₂ k₂ z := h.choose_spec
  by_cases hz : z ∈ inner
  · have heq : h.choose = z := (eq_of_chart_eq hf hd hz hz'.symm).symm
    exact congrArg (fun w => chart T f₁ k₁ f₂ k₂ (φ w)) heq
  · have hz'' : h.choose ∉ inner := fun h' => hz (eq_of_chart_eq hf hd h' hz' ▸ h')
    rw [hφ _ hz'', hφ _ hz, hz']

/-- The carried map fixes the points outside the image of the open square. -/
theorem push_of_notMem (hf : f₁ ≠ f₂) (hd : T.side f₁ k₁ = T.side f₂ k₂)
    {φ : Punctured → Punctured} (hφ : ∀ z, z ∉ inner → φ z = z) {s : S}
    (hs : s ∉ chart T f₁ k₁ f₂ k₂ '' inner) : push T f₁ k₁ f₂ k₂ φ s = s := by
  by_cases h : s ∈ range (chart T f₁ k₁ f₂ k₂)
  · obtain ⟨z, rfl⟩ := h
    rw [push_chart hf hd hφ, hφ z fun hz => hs ⟨z, hz, rfl⟩]
  · rw [push, dif_neg h]

/-- A continuous family of self-maps of the plane square fixing its boundary is carried to a
continuous family of self-maps of the surface. -/
theorem continuous_push {Y : Type*} [TopologicalSpace Y] [LocallyCompactSpace Y] (hf : f₁ ≠ f₂)
    (hd : T.side f₁ k₁ = T.side f₂ k₂) {Φ : Y × Punctured → Punctured} (hΦ : Continuous Φ)
    (hfix : ∀ y z, z ∉ inner → Φ (y, z) = z) :
    Continuous fun p : Y × S => push T f₁ k₁ f₂ k₂ (fun z => Φ (p.1, z)) p.2 := by
  have hcc : Continuous (chart T f₁ k₁ f₂ k₂) := continuous_chart hf hd
  have hR : IsClosed (range (chart T f₁ k₁ f₂ k₂)) := (isClosedMap_chart hf hd).isClosed_range
  have hQ : IsOpen (chart T f₁ k₁ f₂ k₂ '' inner) := isOpen_image_inner hf hd
  -- the parametrisation is a quotient map onto its image
  let cR : Punctured → range (chart T f₁ k₁ f₂ k₂) := fun z => ⟨_, mem_range_self z⟩
  have hcR : IsQuotientMap cR := by
    refine IsClosedMap.isQuotientMap ?_ (hcc.subtype_mk _) ?_
    · intro C hC
      have h : cR '' C = Subtype.val ⁻¹' (chart T f₁ k₁ f₂ k₂ '' C) := by
        ext x
        constructor
        · rintro ⟨z, hz, rfl⟩
          exact ⟨z, hz, rfl⟩
        · rintro ⟨z, hz, hzx⟩
          exact ⟨z, hz, Subtype.ext hzx⟩
      rw [h]
      exact (isClosedMap_chart hf hd C hC).preimage continuous_subtype_val
    · rintro ⟨_, z, rfl⟩
      exact ⟨z, rfl⟩
  let g' : Y × range (chart T f₁ k₁ f₂ k₂) → S :=
    fun p => push T f₁ k₁ f₂ k₂ (fun z => Φ (p.1, z)) p.2.1
  have hg' : Continuous g' := by
    refine hcR.continuous_lift_prod_right ?_
    have h : (fun p : Y × Punctured => g' (p.1, cR p.2)) =
        fun p => chart T f₁ k₁ f₂ k₂ (Φ p) := by
      funext p
      exact push_chart hf hd (fun z hz => hfix p.1 z hz) p.2
    rw [h]
    exact hcc.comp hΦ
  rw [← continuousOn_univ]
  have hcover : (univ : Set (Y × S)) = Prod.snd ⁻¹' range (chart T f₁ k₁ f₂ k₂) ∪
      Prod.snd ⁻¹' (chart T f₁ k₁ f₂ k₂ '' inner)ᶜ := by
    refine (eq_univ_of_forall fun p => ?_).symm
    by_cases hp : p.2 ∈ chart T f₁ k₁ f₂ k₂ '' inner
    · exact Or.inl (image_subset_range _ _ hp)
    · exact Or.inr hp
  rw [hcover]
  refine ContinuousOn.union_of_isClosed ?_ ?_ (hR.preimage continuous_snd)
    (hQ.isClosed_compl.preimage continuous_snd)
  · rw [continuousOn_iff_continuous_domRestrict]
    have h : (Prod.snd ⁻¹' range (chart T f₁ k₁ f₂ k₂)).domRestrict
        (fun p : Y × S => push T f₁ k₁ f₂ k₂ (fun z => Φ (p.1, z)) p.2) =
        g' ∘ fun p => (p.1.1, ⟨p.1.2, p.2⟩) := rfl
    rw [h]
    exact hg'.comp ((continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _))
  · refine continuous_snd.continuousOn.congr fun p hp => ?_
    exact push_of_notMem hf hd (fun z hz => hfix p.1 z hz) hp

/-- A homeomorphism of the plane square without corners which fixes the boundary, carried to a
homeomorphism of the surface. -/
noncomputable def pushHomeomorph (hf : f₁ ≠ f₂) (hd : T.side f₁ k₁ = T.side f₂ k₂)
    (φ : Punctured ≃ₜ Punctured) (hφ : ∀ z, z ∉ inner → φ z = z) : S ≃ₜ S where
  toFun := push T f₁ k₁ f₂ k₂ φ
  invFun := push T f₁ k₁ f₂ k₂ φ.symm
  left_inv s := by
    have hφ' : ∀ z, z ∉ inner → φ.symm z = z := fun z hz => by
      rw [Homeomorph.symm_apply_eq, hφ z hz]
    by_cases h : s ∈ range (chart T f₁ k₁ f₂ k₂)
    · obtain ⟨z, rfl⟩ := h
      rw [push_chart hf hd hφ, push_chart hf hd hφ', Homeomorph.symm_apply_apply]
    · have h' : s ∉ chart T f₁ k₁ f₂ k₂ '' inner := fun h' => h (image_subset_range _ _ h')
      rw [push_of_notMem hf hd hφ h', push_of_notMem hf hd hφ' h']
  right_inv s := by
    have hφ' : ∀ z, z ∉ inner → φ.symm z = z := fun z hz => by
      rw [Homeomorph.symm_apply_eq, hφ z hz]
    by_cases h : s ∈ range (chart T f₁ k₁ f₂ k₂)
    · obtain ⟨z, rfl⟩ := h
      rw [push_chart hf hd hφ', push_chart hf hd hφ, Homeomorph.apply_symm_apply]
    · have h' : s ∉ chart T f₁ k₁ f₂ k₂ '' inner := fun h' => h (image_subset_range _ _ h')
      rw [push_of_notMem hf hd hφ' h', push_of_notMem hf hd hφ h']
  continuous_toFun := by
    have h := continuous_push (Y := Unit) hf hd (Φ := fun p => φ p.2)
      (φ.continuous.comp continuous_snd) fun _ z hz => hφ z hz
    exact h.comp (Continuous.prodMk (continuous_const (y := ())) continuous_id)
  continuous_invFun := by
    have hφ' : ∀ z, z ∉ inner → φ.symm z = z := fun z hz => by
      rw [Homeomorph.symm_apply_eq, hφ z hz]
    have h := continuous_push (Y := Unit) hf hd (Φ := fun p => φ.symm p.2)
      (φ.symm.continuous.comp continuous_snd) fun _ z hz => hφ' z hz
    exact h.comp (Continuous.prodMk (continuous_const (y := ())) continuous_id)

/-- **The Alexander trick in the square of two faces.**  A homeomorphism `H` of the closed plane
square which fixes its boundary pointwise is carried to a homeomorphism of the surface which is
isotopic to the identity, acts as `H` in the square of the faces `f₁` and `f₂`, and fixes every
point outside the image of the open square. -/
theorem exists_isotopic_push (hf : f₁ ≠ f₂) (hd : T.side f₁ k₁ = T.side f₂ k₂)
    (H : Square ≃ₜ Square) (hH : ∀ w : Square, ‖(w : ℝ × ℝ)‖ = 1 → H w = w) :
    ∃ h : S ≃ₜ S, (Homeomorph.refl S).IsotopicB h ∧
      (∀ z z' : Punctured, (z' : Square) = H z →
        h (chart T f₁ k₁ f₂ k₂ z) = chart T f₁ k₁ f₂ k₂ z') ∧
      ∀ s, s ∉ chart T f₁ k₁ f₂ k₂ '' inner → h s = s := by
  obtain ⟨Fm, h0, h1, hFh, hFfix⟩ := Homeomorph.exists_isotopy_of_forall_norm_eq_one H hH
  -- the stages, as homeomorphisms of the square without corners
  let e : unitInterval → Square ≃ₜ Square := fun t => (hFh t).homeomorph
  have he : ∀ t, ∀ w : Square, ‖(w : ℝ × ℝ)‖ = 1 → e t w = w := fun t w hw => hFfix t w hw
  have hmem : ∀ p : unitInterval × Punctured, Fm (p.1, (p.2 : Square)) ∈ (cornersᶜ : Set Square) :=
    fun p => (fixRestrict (e p.1) (he p.1) p.2).2
  let Φ : unitInterval × Punctured → Punctured := fun p => ⟨Fm (p.1, (p.2 : Square)), hmem p⟩
  have hΦ : Continuous Φ :=
    (Fm.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  have hΦe : ∀ t z, Φ (t, z) = fixRestrict (e t) (he t) z := fun t z => rfl
  have hΦfix : ∀ t z, z ∉ inner → Φ (t, z) = z := fun t z hz => by
    rw [hΦe, fixRestrict_of_notMem_inner _ _ hz]
  have hpush : ∀ (t : unitInterval) (φ : Punctured ≃ₜ Punctured), (∀ z, Φ (t, z) = φ z) →
      ∀ s, push T f₁ k₁ f₂ k₂ (fun z => Φ (t, z)) s = push T f₁ k₁ f₂ k₂ φ s := by
    intro t φ hφ s
    have : (fun z => Φ (t, z)) = φ := funext hφ
    rw [this]
  refine ⟨pushHomeomorph hf hd (fixRestrict H hH) fun z hz => fixRestrict_of_notMem_inner _ _ hz,
    Homeomorph.isotopic_iff.2 ⟨⟨fun p => push T f₁ k₁ f₂ k₂ (fun z => Φ (p.1, z)) p.2,
      continuous_push hf hd hΦ hΦfix⟩, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro s
    show push T f₁ k₁ f₂ k₂ (fun z => Φ (0, z)) s = s
    have hid : ∀ z, Φ (0, z) = z := fun z => Subtype.ext (h0 _)
    by_cases h : s ∈ range (chart T f₁ k₁ f₂ k₂)
    · obtain ⟨z, rfl⟩ := h
      rw [push_chart hf hd (fun z hz => hΦfix 0 z hz), hid]
    · rw [push, dif_neg h]
  · intro s
    exact hpush 1 (fixRestrict H hH) (fun z => Subtype.ext (h1 _)) s
  · intro t
    have h : (fun s => push T f₁ k₁ f₂ k₂ (fun z => Φ (t, z)) s) =
        pushHomeomorph hf hd (fixRestrict (e t) (he t))
          fun z hz => fixRestrict_of_notMem_inner _ _ hz :=
      funext fun s => hpush t _ (fun z => hΦe t z) s
    show IsHomeomorph fun s => push T f₁ k₁ f₂ k₂ (fun z => Φ (t, z)) s
    rw [h]
    exact Homeomorph.isHomeomorph _
  · intro z z' hz
    show push T f₁ k₁ f₂ k₂ (fixRestrict H hH) (chart T f₁ k₁ f₂ k₂ z) = _
    rw [push_chart hf hd fun z hz => fixRestrict_of_notMem_inner _ _ hz]
    congr 1
    exact Subtype.ext hz.symm
  · intro s hs
    exact push_of_notMem hf hd (fun z hz => fixRestrict_of_notMem_inner _ _ hz) hs

end Push

/-! ### Straightening a homeomorphism of the plane square along its boundary -/

section Cone

open Homeomorph.SphereCone

/-- The radial extension of a self-map of the unit sphere is homogeneous along each radius. -/
theorem cone_smul (k : sphere (0 : ℝ × ℝ) 1 → sphere (0 : ℝ × ℝ) 1) {a : ℝ × ℝ} (ha : ‖a‖ = 1)
    {t : ℝ} (ht : 0 ≤ t) :
    cone k (t • a) = t • (k ⟨a, mem_sphere_zero_iff_norm.2 ha⟩ : ℝ × ℝ) := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [zero_smul, zero_smul, cone_zero]
  · have hn : ‖t • a‖ = t := by rw [norm_smul, ha, mul_one, Real.norm_of_nonneg ht.le]
    have h0 : t • a ≠ 0 := by
      rw [← norm_ne_zero_iff, hn]
      exact ht.ne'
    have hd : dir (t • a) h0 = ⟨a, mem_sphere_zero_iff_norm.2 ha⟩ := by
      apply Subtype.ext
      show ‖t • a‖⁻¹ • t • a = a
      rw [hn, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
    rw [cone_of_ne_zero k h0, hn, hd]

/-- The corner `(-1, -1)` of the plane square. -/
def cornerP : Square :=
  ⟨(-1, -1), by rw [mem_closedBall_zero_iff, Prod.norm_def]; simp⟩

/-- The corner `(1, 1)` of the plane square. -/
def cornerR : Square :=
  ⟨(1, 1), by rw [mem_closedBall_zero_iff, Prod.norm_def]; simp⟩

/-- The corner `(-1, 1)` of the plane square. -/
def cornerA : Square :=
  ⟨(-1, 1), by rw [mem_closedBall_zero_iff, Prod.norm_def]; simp⟩

/-- The corner `(1, -1)` of the plane square. -/
def cornerB : Square :=
  ⟨(1, -1), by rw [mem_closedBall_zero_iff, Prod.norm_def]; simp⟩

theorem cornerP_mem : cornerP ∈ corners := ⟨by simp [cornerP], by simp [cornerP]⟩

theorem cornerR_mem : cornerR ∈ corners := ⟨by simp [cornerR], by simp [cornerR]⟩

theorem cornerA_mem : cornerA ∈ corners := ⟨by simp [cornerA], by simp [cornerA]⟩

theorem cornerB_mem : cornerB ∈ corners := ⟨by simp [cornerB], by simp [cornerB]⟩

/-- The closed diagonal `x = y` of the plane square. -/
def closedDiag : Set Square := {w | (w : ℝ × ℝ).1 = (w : ℝ × ℝ).2}

/-- The two radii of the plane square which end at the points `u` and `v`. -/
def radii (u v : Square) : Set Square :=
  {w | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ((w : ℝ × ℝ) = t • (u : ℝ × ℝ) ∨ (w : ℝ × ℝ) = t • (v : ℝ × ℝ))}

/-- The two radii do not depend on the order of their ends. -/
theorem radii_comm (u v : Square) : radii u v = radii v u := by
  ext w
  constructor <;>
  · rintro ⟨t, h0, h1, h | h⟩
    · exact ⟨t, h0, h1, Or.inr h⟩
    · exact ⟨t, h0, h1, Or.inl h⟩

variable (G : Square ≃ₜ Square)
  (hG : ∀ w : Square, ‖((G w : Square) : ℝ × ℝ)‖ < 1 ↔ ‖(w : ℝ × ℝ)‖ < 1)

/-- A homeomorphism of the closed square which preserves the open square maps the boundary to
the boundary. -/
theorem norm_map_eq_one {G : Square ≃ₜ Square}
    (hG : ∀ w : Square, ‖((G w : Square) : ℝ × ℝ)‖ < 1 ↔ ‖(w : ℝ × ℝ)‖ < 1) {w : Square}
    (hw : ‖(w : ℝ × ℝ)‖ = 1) : ‖((G w : Square) : ℝ × ℝ)‖ = 1 :=
  le_antisymm (mem_closedBall_zero_iff.1 (G w).2)
    (not_lt.1 fun h => absurd ((hG w).1 h) (by rw [hw]; exact lt_irrefl 1))

/-- The inverse of a homeomorphism of the closed square which preserves the open square
preserves the open square. -/
theorem norm_symm_lt_one_iff {G : Square ≃ₜ Square}
    (hG : ∀ w : Square, ‖((G w : Square) : ℝ × ℝ)‖ < 1 ↔ ‖(w : ℝ × ℝ)‖ < 1) (w : Square) :
    ‖((G.symm w : Square) : ℝ × ℝ)‖ < 1 ↔ ‖(w : ℝ × ℝ)‖ < 1 := by
  have h := hG (G.symm w)
  rw [G.apply_symm_apply] at h
  exact h.symm

/-- The restriction to the boundary of a homeomorphism of the closed square which preserves the
open square. -/
noncomputable def boundaryHomeomorph : sphere (0 : ℝ × ℝ) 1 ≃ₜ sphere (0 : ℝ × ℝ) 1 where
  toFun x := ⟨(G ⟨x, sphere_subset_closedBall x.2⟩ : Square), mem_sphere_zero_iff_norm.2
    (norm_map_eq_one hG (mem_sphere_zero_iff_norm.1 x.2))⟩
  invFun x := ⟨(G.symm ⟨x, sphere_subset_closedBall x.2⟩ : Square), mem_sphere_zero_iff_norm.2
    (norm_map_eq_one (norm_symm_lt_one_iff hG) (mem_sphere_zero_iff_norm.1 x.2))⟩
  left_inv x := by
    apply Subtype.ext
    simp
  right_inv x := by
    apply Subtype.ext
    simp
  continuous_toFun := Continuous.subtype_mk (continuous_subtype_val.comp
    (G.continuous.comp (Continuous.subtype_mk continuous_subtype_val _))) _
  continuous_invFun := Continuous.subtype_mk (continuous_subtype_val.comp
    (G.symm.continuous.comp (Continuous.subtype_mk continuous_subtype_val _))) _

/-- The homeomorphism of the closed square obtained from `G` by undoing the radial extension of
its boundary values: it fixes the boundary pointwise. -/
noncomputable def straighten : Square ≃ₜ Square :=
  (coneHomeomorph (boundaryHomeomorph G hG)).symm.trans G

/-- The straightened homeomorphism fixes the boundary of the square pointwise. -/
theorem straighten_of_norm_eq_one {w : Square} (hw : ‖(w : ℝ × ℝ)‖ = 1) :
    straighten G hG w = w := by
  have h : (coneHomeomorph (boundaryHomeomorph G hG)).symm w = G.symm w := by
    apply Subtype.ext
    show cone (boundaryHomeomorph G hG).symm (w : ℝ × ℝ) = _
    rw [cone_of_norm_eq_one _ hw]
    rfl
  show G ((coneHomeomorph (boundaryHomeomorph G hG)).symm w) = w
  rw [h, G.apply_symm_apply]

/-- The radial extension of the boundary values of `G` maps the diagonal onto the two radii
which end at the images of its two ends. -/
theorem image_coneHomeomorph_closedDiag :
    coneHomeomorph (boundaryHomeomorph G hG) '' closedDiag = radii (G cornerP) (G cornerR) := by
  have hP : ‖(cornerP : ℝ × ℝ)‖ = 1 := norm_of_mem_corners cornerP_mem
  have hR : ‖(cornerR : ℝ × ℝ)‖ = 1 := norm_of_mem_corners cornerR_mem
  have hkP : ((boundaryHomeomorph G hG ⟨(cornerP : ℝ × ℝ), mem_sphere_zero_iff_norm.2 hP⟩ :
      sphere (0 : ℝ × ℝ) 1) : ℝ × ℝ) = (G cornerP : Square) := rfl
  have hkR : ((boundaryHomeomorph G hG ⟨(cornerR : ℝ × ℝ), mem_sphere_zero_iff_norm.2 hR⟩ :
      sphere (0 : ℝ × ℝ) 1) : ℝ × ℝ) = (G cornerR : Square) := rfl
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    have hv' : (v : ℝ × ℝ).1 = (v : ℝ × ℝ).2 := hv
    obtain ⟨h1, -⟩ := abs_le_of_mem v
    rw [abs_le] at h1
    rcases le_total 0 (v : ℝ × ℝ).1 with h0 | h0
    · refine ⟨(v : ℝ × ℝ).1, h0, h1.2, Or.inr ?_⟩
      have hvR : (v : ℝ × ℝ) = (v : ℝ × ℝ).1 • (cornerR : ℝ × ℝ) := by
        refine Prod.ext ?_ ?_
        · simp [cornerR]
        · simp [cornerR, hv']
      rw [coneHomeomorph_apply]
      conv_lhs => rw [hvR]
      rw [cone_smul _ hR h0, hkR]
    · refine ⟨-(v : ℝ × ℝ).1, by linarith, by linarith, Or.inl ?_⟩
      have hvP : (v : ℝ × ℝ) = (-(v : ℝ × ℝ).1) • (cornerP : ℝ × ℝ) := by
        refine Prod.ext ?_ ?_
        · simp [cornerP]
        · simp [cornerP, hv']
      rw [coneHomeomorph_apply]
      conv_lhs => rw [hvP]
      rw [cone_smul _ hP (by linarith), hkP]
  · rintro ⟨t, h0, h1, h | h⟩
    · have hm : t • (cornerP : ℝ × ℝ) ∈ closedBall (0 : ℝ × ℝ) 1 := by
        rw [mem_closedBall_zero_iff, norm_smul, hP, mul_one, Real.norm_of_nonneg h0]
        exact h1
      refine ⟨⟨t • (cornerP : ℝ × ℝ), hm⟩, ?_, Subtype.ext ?_⟩
      · show (t • (cornerP : ℝ × ℝ)).1 = (t • (cornerP : ℝ × ℝ)).2
        simp [cornerP]
      · rw [coneHomeomorph_apply, h]
        show cone _ (t • (cornerP : ℝ × ℝ)) = _
        rw [cone_smul _ hP h0, hkP]
    · have hm : t • (cornerR : ℝ × ℝ) ∈ closedBall (0 : ℝ × ℝ) 1 := by
        rw [mem_closedBall_zero_iff, norm_smul, hR, mul_one, Real.norm_of_nonneg h0]
        exact h1
      refine ⟨⟨t • (cornerR : ℝ × ℝ), hm⟩, ?_, Subtype.ext ?_⟩
      · show (t • (cornerR : ℝ × ℝ)).1 = (t • (cornerR : ℝ × ℝ)).2
        simp [cornerR]
      · rw [coneHomeomorph_apply, h]
        show cone _ (t • (cornerR : ℝ × ℝ)) = _
        rw [cone_smul _ hR h0, hkR]

/-- The straightened homeomorphism maps the two radii ending at the images of the ends of the
diagonal onto the image of the diagonal. -/
theorem image_straighten_radii :
    straighten G hG '' radii (G cornerP) (G cornerR) = G '' closedDiag := by
  rw [← image_coneHomeomorph_closedDiag G hG, image_image]
  refine image_congr fun w _ => ?_
  show G ((coneHomeomorph (boundaryHomeomorph G hG)).symm
    (coneHomeomorph (boundaryHomeomorph G hG) w)) = G w
  rw [Homeomorph.symm_apply_apply]

end Cone

/-- Two homeomorphisms of the closed plane square which preserve the open square and send the
two ends of the diagonal to the same two points differ, on the images of the diagonal, by a
homeomorphism of the square which fixes the boundary pointwise. -/
theorem exists_fix_boundary (G₁ G₂ : Square ≃ₜ Square)
    (hG₁ : ∀ w : Square, ‖((G₁ w : Square) : ℝ × ℝ)‖ < 1 ↔ ‖(w : ℝ × ℝ)‖ < 1)
    (hG₂ : ∀ w : Square, ‖((G₂ w : Square) : ℝ × ℝ)‖ < 1 ↔ ‖(w : ℝ × ℝ)‖ < 1)
    (hc : (G₁ cornerP = G₂ cornerP ∧ G₁ cornerR = G₂ cornerR) ∨
      (G₁ cornerP = G₂ cornerR ∧ G₁ cornerR = G₂ cornerP)) :
    ∃ H : Square ≃ₜ Square, (∀ w : Square, ‖(w : ℝ × ℝ)‖ = 1 → H w = w) ∧
      H '' (G₁ '' closedDiag) = G₂ '' closedDiag := by
  have hrad : radii (G₁ cornerP) (G₁ cornerR) = radii (G₂ cornerP) (G₂ cornerR) := by
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, radii_comm]
  refine ⟨(straighten G₁ hG₁).symm.trans (straighten G₂ hG₂), fun w hw => ?_, ?_⟩
  · show straighten G₂ hG₂ ((straighten G₁ hG₁).symm w) = w
    have h1 : (straighten G₁ hG₁).symm w = w := by
      rw [Homeomorph.symm_apply_eq, straighten_of_norm_eq_one G₁ hG₁ hw]
    rw [h1, straighten_of_norm_eq_one G₂ hG₂ hw]
  · rw [← image_straighten_radii G₁ hG₁, ← image_straighten_radii G₂ hG₂, hrad, image_image]
    refine image_congr fun w _ => ?_
    show straighten G₂ hG₂ ((straighten G₁ hG₁).symm (straighten G₁ hG₁ w)) = _
    rw [Homeomorph.symm_apply_apply]

/-! ### The corners at which an arc ends, and the isotopy -/

/-- A point of the diagonal of the square without corners lies in the open square. -/
theorem mem_inner_of_px_eq_py {z : Punctured} (h : px z = py z) : z ∈ inner := by
  have hx := abs_le.2 (px_mem z)
  have hc := not_corner z
  have h1 : |px z| < 1 := lt_of_le_of_ne hx fun h' => hc ⟨h', h ▸ h'⟩
  exact ⟨h1, h ▸ h1⟩

/-- A homeomorphism of the closed square which permutes the corners maps the other points to
points which are not corners. -/
theorem map_notMem_corners {G : Square ≃ₜ Square} (hG : G '' corners = corners) {w : Square}
    (hw : w ∉ corners) : G w ∉ corners := by
  intro h
  rw [← hG] at h
  obtain ⟨c, hc, hcw⟩ := h
  exact hw (G.injective hcw ▸ hc)

/-- The corners on the diagonal are its two ends. -/
theorem eq_cornerP_or_cornerR {w : Square} (hw : w ∈ corners) (hd : w ∈ closedDiag) :
    w = cornerP ∨ w = cornerR := by
  have hd' : (w : ℝ × ℝ).1 = (w : ℝ × ℝ).2 := hd
  rcases (abs_eq (zero_le_one' ℝ)).1 hw.1 with h | h
  · exact Or.inr (Subtype.ext (Prod.ext h (hd' ▸ h)))
  · exact Or.inl (Subtype.ext (Prod.ext h (hd' ▸ h)))

/-- The square has the four corners `(-1, -1)`, `(1, 1)`, `(-1, 1)` and `(1, -1)`. -/
theorem eq_corner_of_mem {w : Square} (hw : w ∈ corners) :
    w = cornerP ∨ w = cornerR ∨ w = cornerA ∨ w = cornerB := by
  rcases (abs_eq (zero_le_one' ℝ)).1 hw.1 with h | h <;>
    rcases (abs_eq (zero_le_one' ℝ)).1 hw.2 with h' | h'
  · exact Or.inr (Or.inl (Subtype.ext (Prod.ext h h')))
  · exact Or.inr (Or.inr (Or.inr (Subtype.ext (Prod.ext h h'))))
  · exact Or.inr (Or.inr (Or.inl (Subtype.ext (Prod.ext h h'))))
  · exact Or.inl (Subtype.ext (Prod.ext h h'))

section Isotopy

variable {T : IdealTriangulation S F E} {f₁ : F} {k₁ : Fin 3} {f₂ : F} {k₂ : Fin 3}

/-- The subset `A` of the surface has points in the square of the faces `f₁` and `f₂` whose
parameters in the plane square are as close to the point `b` as one wishes. -/
def Accumulates (T : IdealTriangulation S F E) (f₁ : F) (k₁ : Fin 3) (f₂ : F) (k₂ : Fin 3)
    (A : Set S) (b : Square) : Prop :=
  ∀ ε > 0, ∃ z : Punctured, dist (z : Square) b < ε ∧ chart T f₁ k₁ f₂ k₂ z ∈ A

variable {T₁ : IdealTriangulation S F' E} {g₁ : F'} {l₁ : Fin 3} {g₂ : F'} {l₂ : Fin 3}

/-- A corner of the plane square at which the new arc accumulates is the image of an end of the
diagonal under the homeomorphism which compares the two parametrisations of the square. -/
theorem InSquare.eq_or_eq_of_accumulates (hf : f₁ ≠ f₂) (hd : T.side f₁ k₁ = T.side f₂ k₂)
    (h : InSquare T f₁ k₁ f₂ k₂ T₁ g₁ l₁ g₂ l₂) {G : Square ≃ₜ Square}
    (hGc : G '' corners = corners)
    (hG : ∀ w : Square, ‖((G w : Square) : ℝ × ℝ)‖ < 1 ↔ ‖(w : ℝ × ℝ)‖ < 1)
    (hGchart : ∀ z z' : Punctured, (z' : Square) = G z →
      chart T f₁ k₁ f₂ k₂ z' = chart T₁ g₁ l₁ g₂ l₂ z)
    {b : Square} (hb : b ∈ corners)
    (hacc : Accumulates T f₁ k₁ f₂ k₂ (T₁.edgeSet (T.side f₁ k₁)) b) :
    b = G cornerP ∨ b = G cornerR := by
  obtain ⟨hg, hd₁, hi, -, -⟩ := h
  have hcl : IsClosed (G '' closedDiag) := by
    have h1 : IsClosed closedDiag :=
      isClosed_eq (continuous_fst.comp continuous_subtype_val)
        (continuous_snd.comp continuous_subtype_val)
    exact (h1.isCompact.image G.continuous).isClosed
  have hmem : b ∈ G '' closedDiag := by
    rw [← hcl.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨z, hzb, hz⟩ := hacc ε hε
    rw [← hi, edgeSet_eq_image hg hd₁] at hz
    obtain ⟨z₀, ⟨hz₀, hz₀d⟩, hz₀z⟩ := hz
    have hnc : G z₀ ∉ corners := map_notMem_corners hGc z₀.2
    have h1 : chart T f₁ k₁ f₂ k₂ ⟨G z₀, hnc⟩ = chart T₁ g₁ l₁ g₂ l₂ z₀ :=
      hGchart z₀ ⟨G z₀, hnc⟩ rfl
    have h2 : (⟨G z₀, hnc⟩ : Punctured) ∈ inner :=
      mem_inner_iff_norm_lt.2 ((hG z₀).2 (mem_inner_iff_norm_lt.1 hz₀))
    have h3 : (⟨G z₀, hnc⟩ : Punctured) = z := eq_of_chart_eq hf hd h2 (h1.trans hz₀z)
    refine ⟨G z₀, ⟨z₀, hz₀d, rfl⟩, ?_⟩
    rw [dist_comm]
    have h4 : (z : Square) = G z₀ := (congrArg Subtype.val h3).symm
    rw [← h4]
    exact hzb
  obtain ⟨w, hw, rfl⟩ := hmem
  have hwc : w ∈ corners := by
    by_contra hwc
    exact map_notMem_corners hGc hwc hb
  rcases eq_cornerP_or_cornerR hwc hw with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The image of the parametrisation of the square is the closure of the image of the open
square. -/
theorem closure_image_inner (hf : f₁ ≠ f₂) (hd : T.side f₁ k₁ = T.side f₂ k₂) :
    closure (chart T f₁ k₁ f₂ k₂ '' inner) = range (chart T f₁ k₁ f₂ k₂) := by
  refine Subset.antisymm
    (closure_minimal (image_subset_range _ _) (isClosedMap_chart hf hd).isClosed_range) ?_
  rw [← image_univ, ← dense_inner.closure_eq]
  exact image_closure_subset_closure_image (continuous_chart hf hd)

/-- The two faces of `T₁` along the new arc fill the square of `f₁` and `f₂`: the two
parametrisations have the same image. -/
theorem InSquare.range_eq (hf : f₁ ≠ f₂) (hd : T.side f₁ k₁ = T.side f₂ k₂)
    (h : InSquare T f₁ k₁ f₂ k₂ T₁ g₁ l₁ g₂ l₂) :
    range (chart T₁ g₁ l₁ g₂ l₂) = range (chart T f₁ k₁ f₂ k₂) := by
  rw [← closure_image_inner hf hd, ← closure_image_inner h.1 h.2.1, h.image_inner_eq hf hd]

/-- A set which accumulates at a point of the plane square in the parametrisation by `T₁`
accumulates, in the parametrisation by `T`, at the image of that point under the homeomorphism
which compares the two parametrisations. -/
theorem Accumulates.map {G : Square ≃ₜ Square} (hGc : G '' corners = corners)
    (hGchart : ∀ z z' : Punctured, (z' : Square) = G z →
      chart T f₁ k₁ f₂ k₂ z' = chart T₁ g₁ l₁ g₂ l₂ z)
    {A : Set S} {b : Square} (hacc : Accumulates T₁ g₁ l₁ g₂ l₂ A b) :
    Accumulates T f₁ k₁ f₂ k₂ A (G b) := by
  intro ε hε
  obtain ⟨δ, hδ, hδG⟩ := Metric.continuousAt_iff.1 G.continuous.continuousAt ε hε
  obtain ⟨z, hz, hzA⟩ := hacc δ hδ
  have hnc : G z ∉ corners := map_notMem_corners hGc z.2
  exact ⟨⟨G z, hnc⟩, hδG hz, (hGchart z ⟨G z, hnc⟩ rfl).symm ▸ hzA⟩

variable {T₂ : IdealTriangulation S F'' E} {g₁' : F''} {l₁' : Fin 3} {g₂' : F''} {l₂' : Fin 3}

/-- **Arcs in the square with the same ends are isotopic.**  Let `T₁` and `T₂` be two ideal
triangulations which have the edges of `T`, except that the edge between the faces `f₁` and
`f₂` of `T` is replaced in each by an arc inside the square of these two faces.  If both arcs
accumulate at the same two corners of the square, then `T₁` and `T₂` are isotopic, for the
identity bijection of labels. -/
theorem isIsotopic_of_inSquare (hf : f₁ ≠ f₂) (hd : T.side f₁ k₁ = T.side f₂ k₂)
    (h₁ : InSquare T f₁ k₁ f₂ k₂ T₁ g₁ l₁ g₂ l₂) (h₂ : InSquare T f₁ k₁ f₂ k₂ T₂ g₁' l₁' g₂' l₂')
    {b b' : Square} (hb : b ∈ corners) (hb' : b' ∈ corners) (hne : b ≠ b')
    (a₁ : Accumulates T f₁ k₁ f₂ k₂ (T₁.edgeSet (T.side f₁ k₁)) b)
    (a₁' : Accumulates T f₁ k₁ f₂ k₂ (T₁.edgeSet (T.side f₁ k₁)) b')
    (a₂ : Accumulates T f₁ k₁ f₂ k₂ (T₂.edgeSet (T.side f₁ k₁)) b)
    (a₂' : Accumulates T f₁ k₁ f₂ k₂ (T₂.edgeSet (T.side f₁ k₁)) b') :
    T₁.IsIsotopic T₂ (Equiv.refl E) := by
  obtain ⟨G₁, hG₁c, hG₁, hG₁chart⟩ := h₁.exists_homeomorph_square hf hd
  obtain ⟨G₂, hG₂c, hG₂, hG₂chart⟩ := h₂.exists_homeomorph_square hf hd
  have e₁ := h₁.eq_or_eq_of_accumulates hf hd hG₁c hG₁ hG₁chart hb a₁
  have e₁' := h₁.eq_or_eq_of_accumulates hf hd hG₁c hG₁ hG₁chart hb' a₁'
  have e₂ := h₂.eq_or_eq_of_accumulates hf hd hG₂c hG₂ hG₂chart hb a₂
  have e₂' := h₂.eq_or_eq_of_accumulates hf hd hG₂c hG₂ hG₂chart hb' a₂'
  have hc : (G₁ cornerP = G₂ cornerP ∧ G₁ cornerR = G₂ cornerR) ∨
      (G₁ cornerP = G₂ cornerR ∧ G₁ cornerR = G₂ cornerP) := by
    rcases e₁ with e₁ | e₁ <;> rcases e₁' with e₁' | e₁' <;> rcases e₂ with e₂ | e₂ <;>
      rcases e₂' with e₂' | e₂'
    all_goals first
      | exact absurd (e₁.trans e₁'.symm) hne
      | exact absurd (e₂.trans e₂'.symm) hne
      | exact Or.inl ⟨e₁.symm.trans e₂, e₁'.symm.trans e₂'⟩
      | exact Or.inl ⟨e₁'.symm.trans e₂', e₁.symm.trans e₂⟩
      | exact Or.inr ⟨e₁.symm.trans e₂, e₁'.symm.trans e₂'⟩
      | exact Or.inr ⟨e₁'.symm.trans e₂', e₁.symm.trans e₂⟩
  obtain ⟨H, hH, hHimg⟩ := exists_fix_boundary G₁ G₂ hG₁ hG₂ hc
  obtain ⟨h, hiso, hchart, hfix⟩ := exists_isotopic_push hf hd H hH
  have hHc : ∀ w : Square, w ∉ corners → H w ∉ corners := fun w hw =>
    (fixRestrict H hH ⟨w, hw⟩).2
  obtain ⟨hg, hd₁, hi₁, he₁, -⟩ := h₁
  obtain ⟨hg', hd₂, hi₂, he₂, -⟩ := h₂
  refine ⟨h, hiso, fun e => ?_⟩
  rw [Equiv.refl_apply]
  by_cases he : e = T.side f₁ k₁
  · subst he
    have hE₁ := edgeSet_eq_image hg hd₁
    have hE₂ := edgeSet_eq_image hg' hd₂
    rw [hi₁] at hE₁
    rw [hi₂] at hE₂
    rw [hE₁, hE₂]
    ext s
    constructor
    · rintro ⟨_, ⟨z₀, ⟨-, hz₀d⟩, rfl⟩, rfl⟩
      have hnc : G₁ z₀ ∉ corners := map_notMem_corners hG₁c z₀.2
      have hnc' : H (G₁ z₀) ∉ corners := hHc _ hnc
      have h1 : chart T f₁ k₁ f₂ k₂ ⟨G₁ z₀, hnc⟩ = chart T₁ g₁ l₁ g₂ l₂ z₀ :=
        hG₁chart z₀ ⟨G₁ z₀, hnc⟩ rfl
      have h2 : h (chart T f₁ k₁ f₂ k₂ ⟨G₁ z₀, hnc⟩) =
          chart T f₁ k₁ f₂ k₂ ⟨H (G₁ z₀), hnc'⟩ := hchart ⟨G₁ z₀, hnc⟩ ⟨H (G₁ z₀), hnc'⟩ rfl
      have h3 : H (G₁ z₀) ∈ G₂ '' closedDiag := by
        rw [← hHimg]
        exact ⟨G₁ z₀, ⟨z₀, hz₀d, rfl⟩, rfl⟩
      obtain ⟨w₂, hw₂, hw₂e⟩ := h3
      have hw₂c : w₂ ∉ corners := by
        intro hw₂c
        have : G₂ w₂ ∈ corners := hG₂c ▸ mem_image_of_mem G₂ hw₂c
        exact hnc' (hw₂e ▸ this)
      have h4 : chart T f₁ k₁ f₂ k₂ ⟨H (G₁ z₀), hnc'⟩ = chart T₂ g₁' l₁' g₂' l₂' ⟨w₂, hw₂c⟩ :=
        hG₂chart ⟨w₂, hw₂c⟩ ⟨H (G₁ z₀), hnc'⟩ hw₂e.symm
      refine ⟨⟨w₂, hw₂c⟩, ⟨mem_inner_of_px_eq_py hw₂, hw₂⟩, ?_⟩
      rw [← h4, ← h2, h1]
    · rintro ⟨z₂, ⟨-, hz₂d⟩, rfl⟩
      have hnc₂ : G₂ z₂ ∉ corners := map_notMem_corners hG₂c z₂.2
      have h3 : G₂ z₂ ∈ H '' (G₁ '' closedDiag) := by
        rw [hHimg]
        exact ⟨z₂, hz₂d, rfl⟩
      obtain ⟨_, ⟨w₁, hw₁, rfl⟩, hw₁e⟩ := h3
      have hw₁c : w₁ ∉ corners := by
        intro hw₁c
        have h5 : G₁ w₁ ∈ corners := hG₁c ▸ mem_image_of_mem G₁ hw₁c
        have h6 : H (G₁ w₁) = G₁ w₁ := hH _ (norm_of_mem_corners h5)
        rw [hw₁e] at h6
        exact hnc₂ (h6 ▸ h5)
      have hnc : G₁ w₁ ∉ corners := map_notMem_corners hG₁c hw₁c
      have h1 : chart T f₁ k₁ f₂ k₂ ⟨G₁ w₁, hnc⟩ = chart T₁ g₁ l₁ g₂ l₂ ⟨w₁, hw₁c⟩ :=
        hG₁chart ⟨w₁, hw₁c⟩ ⟨G₁ w₁, hnc⟩ rfl
      have h2 : h (chart T f₁ k₁ f₂ k₂ ⟨G₁ w₁, hnc⟩) = chart T f₁ k₁ f₂ k₂ ⟨G₂ z₂, hnc₂⟩ :=
        hchart ⟨G₁ w₁, hnc⟩ ⟨G₂ z₂, hnc₂⟩ hw₁e.symm
      have h4 : chart T f₁ k₁ f₂ k₂ ⟨G₂ z₂, hnc₂⟩ = chart T₂ g₁' l₁' g₂' l₂' z₂ :=
        hG₂chart z₂ ⟨G₂ z₂, hnc₂⟩ rfl
      refine ⟨chart T₁ g₁ l₁ g₂ l₂ ⟨w₁, hw₁c⟩,
        ⟨⟨w₁, hw₁c⟩, ⟨mem_inner_of_px_eq_py hw₁, hw₁⟩, rfl⟩, ?_⟩
      rw [← h1, h2, h4]
  · rw [he₁ e he, he₂ e he]
    have h1 : ∀ s ∈ T.edgeSet e, h s = s := fun s hs =>
      hfix s fun hs' => Set.disjoint_left.1 (disjoint_image_inner_edgeSet hf hd he) hs' hs
    rw [image_congr h1, image_id']

end Isotopy

end SquareChart

end Surface
