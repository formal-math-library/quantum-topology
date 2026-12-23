/-
Products with an interval: their ends, the cube and its middle square.
-/
import Canon.Lemmas.TopManifold.Closed
import Canon.Manifold3.CharacteristicSubmanifold
import Canon.Lemmas.Manifold3.ProductDiscExamples.Pants
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Products with an interval

The two ends of `F × [0, 1]`, the whole as an interval bundle piece, the pieces of the cut pants
as prisms, and the middle square of the cube, parallel into the top.

## Main results

* `Manifold3.ProductDiscWitness.isIntervalBundlePiece_univ`.
* `Manifold3.ProductDiscWitness.exists_prism_piece`.
* `Manifold3.ProductDiscWitness.lid_parallel`.
-/

namespace Manifold3.ProductDiscWitness

open Set TopManifold

/-- The two ends of `F × [0, 1]`. -/
def ends (F : Type*) : Set (F × unitInterval) := {p | p.2 = 0 ∨ p.2 = 1}

theorem isClosed_ends (F : Type*) [TopologicalSpace F] : IsClosed (ends F) :=
  (isClosed_eq continuous_snd continuous_const).union (isClosed_eq continuous_snd continuous_const)

theorem ends_subset_rim : ends ↥rectangleLessDiamonds ⊆ rim :=
  fun _ h => h.elim Or.inl fun h => Or.inr (Or.inl h)

theorem mem_Icc_mid (e t : unitInterval) :
    (1 + (2 * (e : ℝ) - 1) * t) / 2 ∈ Icc (0 : ℝ) 1 := by
  have := e.2.1; have := e.2.2; have := t.2.1; have := t.2.2
  constructor <;> nlinarith

/-- A compact product with the interval is an interval bundle piece over its two ends. -/
theorem isIntervalBundlePiece_univ (F : Type*) [TopologicalSpace F] [T2Space F] [CompactSpace F] :
    IsIntervalBundlePiece (ends F) (univ : Set (F × unitInterval)) := by
  have : CompactSpace ↥((univ : Set (F × unitInterval)) ∩ ends F) :=
    isCompact_iff_compactSpace.1 ((isClosed_univ.inter (isClosed_ends F)).isCompact)
  have hend : ∀ x : ↥((univ : Set (F × unitInterval)) ∩ ends F),
      ((x.1.2 : unitInterval) : ℝ) = 0 ∨ ((x.1.2 : unitInterval) : ℝ) = 1 :=
    fun x => x.2.2.imp (by simp +contextual) (by simp +contextual)
  let τ : ↥((univ : Set (F × unitInterval)) ∩ ends F) →
      ↥((univ : Set (F × unitInterval)) ∩ ends F) := fun x =>
    ⟨(x.1.1, unitInterval.symm x.1.2), trivial, x.2.2.symm.imp (fun h => by simp [h])
      (fun h => by simp [h])⟩
  let h : ↥((univ : Set (F × unitInterval)) ∩ ends F) × unitInterval → F × unitInterval := fun p =>
    (p.1.1.1, ⟨_, mem_Icc_mid p.1.1.2 p.2⟩)
  have hτ : Continuous τ :=
    Continuous.subtype_mk ((continuous_fst.comp continuous_subtype_val).prodMk
      (unitInterval.continuous_symm.comp (continuous_snd.comp continuous_subtype_val))) _
  have hh : Continuous h :=
    (continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk
      (Continuous.subtype_mk (by fun_prop) _)
  refine ⟨τ, h, hτ, fun x hx => ?_, hh, hh.isClosedMap, fun x => ?_, fun x y s t => ?_, ?_⟩
  · have := congrArg (fun z : ↥((univ : Set (F × unitInterval)) ∩ ends F) =>
      ((z.1.2 : unitInterval) : ℝ)) hx
    simp [τ] at this
    rcases hend x with e | e <;> rw [e] at this <;> norm_num at this
  · refine Prod.ext rfl (Subtype.ext ?_)
    show (1 + (2 * (x.1.2 : ℝ) - 1) * ((1 : unitInterval) : ℝ)) / 2 = x.1.2
    simp
  · constructor
    · intro e
      have e₁ : x.1.1 = y.1.1 := show (h (x, s)).1 = (h (y, t)).1 from congrArg Prod.fst e
      have e₂ : (1 + (2 * (x.1.2 : ℝ) - 1) * s) / 2 = (1 + (2 * (y.1.2 : ℝ) - 1) * t) / 2 :=
        congrArg (fun z : F × unitInterval => (z.2 : ℝ)) e
      have := s.2.1; have := t.2.1
      rcases hend x with a | a <;> rcases hend y with b | b <;> rw [a, b] at e₂
      all_goals have hst : s = t := Subtype.ext (by linarith)
      · exact ⟨hst, Or.inl (Subtype.ext (Prod.ext e₁ (Subtype.ext (a.trans b.symm))))⟩
      · exact ⟨hst, Or.inr ⟨Subtype.ext (by show (s : ℝ) = 0; linarith),
          Subtype.ext (Prod.ext e₁.symm (Subtype.ext (by simp [τ, a, b])))⟩⟩
      · exact ⟨hst, Or.inr ⟨Subtype.ext (by show (s : ℝ) = 0; linarith),
          Subtype.ext (Prod.ext e₁.symm (Subtype.ext (by simp [τ, a, b])))⟩⟩
      · exact ⟨hst, Or.inl (Subtype.ext (Prod.ext e₁ (Subtype.ext (a.trans b.symm))))⟩
    · rintro ⟨rfl, rfl | ⟨rfl, rfl⟩⟩
      · rfl
      · exact Prod.ext rfl (Subtype.ext (by simp [h]))
  · refine eq_univ_of_forall fun p => ?_
    have := p.2.2.1; have := p.2.2.2
    rcases le_total (p.2 : ℝ) (1 / 2) with e | e
    · exact ⟨(⟨(p.1, 0), trivial, Or.inl rfl⟩, ⟨1 - 2 * p.2, by constructor <;> linarith⟩),
        Prod.ext rfl (Subtype.ext (by simp [h]))⟩
    · exact ⟨(⟨(p.1, 1), trivial, Or.inr rfl⟩, ⟨2 * p.2 - 1, by constructor <;> linarith⟩),
        Prod.ext rfl (Subtype.ext (by simp [h]; ring))⟩

/-- The pants times an interval are connected. -/
theorem isPreconnected_pants : IsPreconnected (univ : Set Pants) := by
  -- every point is joined to a piece, and the pieces to one another, inside columns
  have hF : IsPreconnected (univ : Set ↥rectangleLessDiamonds) := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, image_univ, Subtype.range_coe]
    let top : Set (ℝ × ℝ) := Icc 0 5 ×ˢ {3}
    have htop : IsPreconnected top := isPreconnected_Icc.prod isPreconnected_singleton
    refine isPreconnected_of_forall (0, 3) fun p hp => ?_
    obtain ⟨h0, h5, h0', h3, ha, hb⟩ := hp
    have hsub : top ⊆ rectangleLessDiamonds := by
      rintro ⟨x, y⟩ ⟨⟨hx0, hx5⟩, rfl : y = 3⟩
      refine ⟨hx0, hx5, by norm_num, le_rfl, ?_, ?_⟩ <;> norm_num <;>
        linarith [abs_nonneg (x - 3 / 2), abs_nonneg (x - 7 / 2)]
    rcases le_total (3 / 2) p.2 with hy | hy
    · refine ⟨top ∪ ({p.1} ×ˢ Icc p.2 3), union_subset hsub ?_,
        Or.inl ⟨⟨le_rfl, by norm_num⟩, rfl⟩, Or.inr ⟨rfl, le_rfl, h3⟩,
        htop.union (p.1, 3) ⟨⟨h0, h5⟩, rfl⟩ ⟨rfl, h3, le_rfl⟩
          (isPreconnected_singleton.prod isPreconnected_Icc)⟩
      rintro ⟨x, y⟩ ⟨rfl : x = p.1, hy1, hy2⟩
      rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ p.2 - 3 / 2)] at ha hb
      exact ⟨h0, h5, by linarith, hy2, by linarith [le_abs_self (y - 3 / 2)],
        by linarith [le_abs_self (y - 3 / 2)]⟩
    · let side : Set (ℝ × ℝ) := {(0 : ℝ)} ×ˢ Icc 0 3
      let bottom : Set (ℝ × ℝ) := Icc 0 5 ×ˢ {(0 : ℝ)}
      let column : Set (ℝ × ℝ) := {p.1} ×ˢ Icc 0 p.2
      have t1 : ((0, 3) : ℝ × ℝ) ∈ top := ⟨⟨le_rfl, by norm_num⟩, rfl⟩
      have t2 : ((0, 3) : ℝ × ℝ) ∈ side := ⟨rfl, by norm_num, le_rfl⟩
      have t3 : ((0, 0) : ℝ × ℝ) ∈ top ∪ side := Or.inr ⟨rfl, le_rfl, by norm_num⟩
      have t4 : ((0, 0) : ℝ × ℝ) ∈ bottom := ⟨⟨le_rfl, by norm_num⟩, rfl⟩
      have t5 : ((p.1, 0) : ℝ × ℝ) ∈ top ∪ side ∪ bottom := Or.inr ⟨⟨h0, h5⟩, rfl⟩
      have t6 : ((p.1, 0) : ℝ × ℝ) ∈ column := ⟨rfl, le_rfl, h0'⟩
      refine ⟨top ∪ side ∪ bottom ∪ column,
        union_subset (union_subset (union_subset hsub ?_) ?_) ?_,
        Or.inl (Or.inl (Or.inl t1)), Or.inr ⟨rfl, h0', le_rfl⟩,
        ((htop.union (0, 3) t1 t2 (isPreconnected_singleton.prod isPreconnected_Icc)).union
          (0, 0) t3 t4 (isPreconnected_Icc.prod isPreconnected_singleton)).union (p.1, 0)
          t5 t6 (isPreconnected_singleton.prod isPreconnected_Icc)⟩
      · rintro ⟨x, y⟩ ⟨rfl : x = 0, hy1, hy2⟩
        refine ⟨le_rfl, by norm_num, hy1, hy2, ?_, ?_⟩ <;> norm_num <;>
          linarith [abs_nonneg (y - 3 / 2)]
      · rintro ⟨x, y⟩ ⟨⟨hx0, hx5⟩, rfl : y = 0⟩
        refine ⟨hx0, hx5, le_rfl, by norm_num, ?_, ?_⟩ <;> norm_num <;>
          linarith [abs_nonneg (x - 3 / 2), abs_nonneg (x - 7 / 2)]
      · rintro ⟨x, y⟩ ⟨rfl : x = p.1, hy1, hy2⟩
        rw [abs_of_nonpos (by linarith : p.2 - 3 / 2 ≤ 0)] at ha hb
        exact ⟨h0, h5, hy1, by linarith, by linarith [neg_abs_le (y - 3 / 2)],
          by linarith [neg_abs_le (y - 3 / 2)]⟩
  simpa using hF.prod (isPreconnected_univ : IsPreconnected (univ : Set unitInterval))

/-- Each piece of the cut pants is a prism. -/
theorem exists_prism_piece (j : Fin 3) :
    ∃ g : Metric.closedBall (0 : ℂ) 1 × unitInterval → Pants, Topology.IsEmbedding g ∧
      range g = piece j ∧ ∀ p, g p ∈ ends ↥rectangleLessDiamonds ↔ p.2 = 0 ∨ p.2 = 1 := by
  obtain ⟨e⟩ := exists_homeomorph_square
  refine ⟨pieceMap j ∘ (e.prodCongr (Homeomorph.refl unitInterval)),
    ((continuous_pieceMap j).isClosedEmbedding (injective_pieceMap j)).isEmbedding.comp
      (e.prodCongr (Homeomorph.refl _)).isEmbedding, ?_, fun p => Iff.rfl⟩
  rw [Set.range_comp, (e.prodCongr (Homeomorph.refl _)).surjective.range_eq, image_univ,
    range_pieceMap]

/-- The cube. -/
abbrev Cube : Type := (unitInterval × unitInterval) × unitInterval

/-- The two horizontal sides of the cube. -/
def sides : Set Cube := {q | q.1.2 = 0 ∨ q.1.2 = 1}

/-- The middle square of the cube. -/
def lid : Set Cube := {q | (q.2 : ℝ) = 1 / 2}

theorem boundary_cube : boundary 3 Cube =
    {q | q.1.1 = 0 ∨ q.1.1 = 1 ∨ q.1.2 = 0 ∨ q.1.2 = 1 ∨ q.2 = 0 ∨ q.2 = 1} := by
  have h2 : boundary 2 (unitInterval × unitInterval) =
      {p | p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1} := by
    rw [isTopologicalManifold_unitInterval.boundary_prod_unitInterval, boundary_unitInterval]
    ext p
    simp [or_assoc]
  rw [isTopologicalManifold_square.boundary_prod_unitInterval, h2]
  ext q
  simp [or_assoc]

/-- The middle square of the cube is parallel to the top. -/
theorem lid_parallel (c : (unitInterval × unitInterval) × ℝ → Cube)
    (hc : Topology.IsOpenEmbedding c) (hrange : range (fun p => c (p, 0)) = lid)
    (hP : ∀ p, c (p, 0) ∈ sides ↔ p.2 = 0 ∨ p.2 = 1) :
    ∃ g : (unitInterval × unitInterval) × unitInterval → Cube, Topology.IsEmbedding g ∧
      (∀ p, g (p, 0) = c (p, 0)) ∧ (∀ p s, (p.2 = 0 ∨ p.2 = 1) → g (p, s) ∈ sides) ∧
      (∀ p s, (p.1 = 0 ∨ p.1 = 1) → g (p, s) ∈ closure (boundary 3 Cube \ sides)) ∧
      ∀ p, g (p, 1) ∈ boundary 3 Cube := by
  have hlid : ∀ p, ((c (p, 0)).2 : ℝ) = 1 / 2 := fun p => hrange.le ⟨p, rfl⟩
  have hcc : Continuous fun p => c (p, 0) := hc.continuous.comp (by fun_prop)
  let g : (unitInterval × unitInterval) × unitInterval → Cube := fun q =>
    ((c (q.1, 0)).1, ⟨(1 + q.2) / 2, by constructor <;> linarith [q.2.2.1, q.2.2.2]⟩)
  have hg : Continuous g :=
    ((continuous_fst.comp hcc).comp continuous_fst).prodMk (Continuous.subtype_mk (by fun_prop) _)
  have hinj : Function.Injective g := by
    rintro ⟨p, u⟩ ⟨p', u'⟩ e
    have e2 : (1 + (u : ℝ)) / 2 = (1 + u') / 2 := congrArg (fun q : Cube => (q.2 : ℝ)) e
    have hp : c (p, 0) = c (p', 0) :=
      Prod.ext (show (g (p, u)).1 = (g (p', u')).1 from congrArg Prod.fst e)
        (Subtype.ext ((hlid p).trans (hlid p').symm))
    exact Prod.ext (Prod.mk.inj (hc.injective hp)).1 (Subtype.ext (by linarith))
  -- the vertical edges of the square go to the vertical sides of the cube
  have hσ : Topology.IsOpenEmbedding unitInterval.sigmoid :=
    ⟨Topology.isEmbedding_sigmoid, by rw [unitInterval.range_sigmoid]; exact isOpen_Ioo⟩
  have hedge : ∀ p : unitInterval × unitInterval, (p.1 = 0 ∨ p.1 = 1) →
      (c (p, 0)).1.1 = 0 ∨ (c (p, 0)).1.1 = 1 := by
    intro p hp
    have hin : ∀ t : unitInterval, t ≠ 0 ∧ t ≠ 1 →
        (c ((p.1, t), 0)).1.1 = 0 ∨ (c ((p.1, t), 0)).1.1 = 1 := by
      intro t ht
      have hb : (((p.1, t), (0 : ℝ)) : (unitInterval × unitInterval) × ℝ) ∈
          boundary 3 ((unitInterval × unitInterval) × ℝ) := by
        rw [← mem_boundary_iff_of_isOpenEmbedding
          (Topology.IsOpenEmbedding.id.prodMap hσ), boundary_cube]
        exact hp.imp id Or.inl
      have hb' := (mem_boundary_iff_of_isOpenEmbedding hc _).2 hb
      rw [boundary_cube] at hb'
      have hns : c ((p.1, t), 0) ∉ sides := fun h => by
        rcases (hP _).1 h with h | h
        exacts [ht.1 h, ht.2 h]
      rcases hb' with e | e | e | e | e | e
      · exact Or.inl e
      · exact Or.inr e
      · exact absurd (Or.inl e) hns
      · exact absurd (Or.inr e) hns
      · have := hlid (p.1, t); rw [e] at this; norm_num at this
      · have := hlid (p.1, t); rw [e] at this; norm_num at this
    have hcl : IsClosed {t : unitInterval | (c ((p.1, t), 0)).1.1 = 0 ∨ (c ((p.1, t), 0)).1.1 = 1} :=
      by
        have : Continuous fun t : unitInterval => (c ((p.1, t), 0)).1.1 :=
          (continuous_fst.comp continuous_fst).comp (hc.continuous.comp (by fun_prop))
        exact (isClosed_eq this continuous_const).union (isClosed_eq this continuous_const)
    have hsub : Ioo (0 : unitInterval) 1 ⊆
        {t : unitInterval | (c ((p.1, t), 0)).1.1 = 0 ∨ (c ((p.1, t), 0)).1.1 = 1} :=
      fun t ht => hin t ⟨ht.1.ne', ht.2.ne⟩
    have := closure_minimal hsub hcl
    rw [closure_Ioo zero_ne_one] at this
    exact this ⟨p.2.2.1, p.2.2.2⟩
  refine ⟨g, (hg.isClosedEmbedding hinj).isEmbedding, fun p => ?_, fun p s hp => ?_,
    fun p s hp => ?_, fun p => ?_⟩
  · exact Prod.ext rfl (Subtype.ext (by rw [hlid]; simp [g]))
  · exact (hP p).2 hp
  · have hsub : {q : Cube | (q.1.1 = 0 ∨ q.1.1 = 1) ∧ q.1.2 ∈ Ioo 0 1} ⊆
        boundary 3 Cube \ sides := by
      rintro q ⟨h1, h2⟩
      rw [boundary_cube]
      exact ⟨h1.imp id Or.inl, fun h => h.elim (fun h => h2.1.ne' h) fun h => h2.2.ne h⟩
    refine closure_mono hsub ?_
    have e : {q : Cube | (q.1.1 = 0 ∨ q.1.1 = 1) ∧ q.1.2 ∈ Ioo 0 1} =
        (({0, 1} : Set unitInterval) ×ˢ Ioo (0 : unitInterval) 1) ×ˢ univ := by
      ext; simp
    rw [e, closure_prod_eq, closure_prod_eq, closure_Ioo zero_ne_one, closure_univ]
    exact ⟨⟨subset_closure (hedge p hp), (g (p, s)).1.2.2.1, (g (p, s)).1.2.2.2⟩, mem_univ _⟩
  · rw [boundary_cube]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Subtype.ext (by simp [g]))))))

end Manifold3.ProductDiscWitness
