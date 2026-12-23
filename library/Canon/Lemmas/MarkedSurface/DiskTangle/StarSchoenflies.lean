/-
The Schoenflies theorem for a star of arcs in a closed Jordan domain.
-/
import Canon.Lemmas.MarkedSurface.DiskTangle.Crosscut
import Canon.Lemmas.Jordan.ArcAccess
import Canon.Lemmas.Jordan.Ladder

/-!
# The Schoenflies theorem for a star

A *star* in the closed Jordan domain of a Jordan curve `J` consists of finitely many arcs (legs)
from one point `p` inside `J` to points of `J`, which otherwise run inside `J` and meet only in
`p`.  A homeomorphism between two Jordan curves that matches the end points of the legs of two
stars with the same number of legs, at least two, extends to a homeomorphism between the closed
Jordan domains that maps each leg of the first star onto the corresponding leg of the second.

The proof cuts the domain along two legs, which together form a crosscut through `p`, and then
along one leg after the other: on either side of the crosscut the remaining legs form a *fan*
at the boundary point `p`, and a fan is carried over by induction on the number of its legs, a
leg of a fan being a crosscut of its cell.  Each piece is a closed Jordan domain, to which the
Schoenflies theorem applies, and the maps of the pieces are glued along the cuts.

For the closed unit disc a star with any number of legs can be made radial: a star with fewer
than two legs is first extended to one with two legs.  The extension needs an arc from `p` to
the unit circle that avoids a given leg; it exists since the complement of an arc is uniformly
locally connected at an end point of the arc
(`Jordan.IsArc.exists_forall_mem_connectedComponentIn_compl_inter_ball`), so that the end point
is accessible from the disc slit along the leg.

## Main results

* `Jordan.IsJordanCurve.exists_homeomorph_cell_of_star`: the Schoenflies theorem for two stars
  with at least two legs.
* `MarkedSurface.exists_isArc_inter_eq_singleton`: a second leg from the end point of a leg in
  the unit disc.
* `MarkedSurface.exists_homeomorph_closedBall_radial`: a homeomorphism of the closed unit disc
  that fixes the unit circle and maps the radii to given directions onto the legs of a star.
-/

open Set Topology Metric Jordan

namespace MarkedSurface

/-! ### Arcs across a crosscut -/

/-- An arc from a point `p` to a point `w` of a Jordan curve with a crosscut that otherwise runs
inside the curve and off the crosscut lies in one of the two cells of the crosscut, with `w` on
the boundary curve of that cell. -/
theorem _root_.Jordan.IsCut.arc_subset_left_or_right {J J₁ J₂ L A : Set ℂ} {x y p w : ℂ}
    (h : IsCut J J₁ J₂ L x y) (hA : IsArc A p w) (hAJ : A \ {p, w} ⊆ inside J)
    (hAL : Disjoint (A \ {p, w}) L) (hw : w ∈ J) :
    (A ⊆ inside (J₁ ∪ L) ∪ {p, w} ∧ w ∈ J₁ ∪ L) ∨
      (A ⊆ inside (J₂ ∪ L) ∪ {p, w} ∧ w ∈ J₂ ∪ L) := by
  have hsub : A \ {p, w} ⊆ inside (J₁ ∪ L) ∪ inside (J₂ ∪ L) := by
    intro z hz
    have hzJ := hAJ hz
    rw [h.inside_eq] at hzJ
    rcases hzJ with hzJ | hzJ
    · exact hzJ
    · exact absurd hzJ.1 (disjoint_left.1 hAL hz)
  have key : ∀ K : Set ℂ, IsJordanCurve K → inside K ⊆ inside J → A \ {p, w} ⊆ inside K →
      A ⊆ inside K ∪ {p, w} ∧ w ∈ K := by
    intro K hK hKJ hAK
    refine ⟨fun z hz => ?_, ?_⟩
    · by_cases hzpw : z ∈ ({p, w} : Set ℂ)
      · exact Or.inr hzpw
      · exact Or.inl (hAK ⟨hz, hzpw⟩)
    · have hcl : w ∈ closure (inside K) := closure_mono hAK hA.right_mem_closure_diff
      rw [hK.closure_inside] at hcl
      rcases hcl with hcl | hcl
      · exact absurd hw (disjoint_left.1 (Jordan.disjoint_inside J) (hKJ hcl))
      · exact hcl
  rcases hA.isPreconnected_diff_endpoints.subset_or_subset h.isJordanCurve_left.isOpen_inside
    h.isJordanCurve_right.isOpen_inside h.disjoint_inside hsub with h1 | h2
  · exact Or.inl (key _ h.isJordanCurve_left h.inside_left_subset h1)
  · exact Or.inr (key _ h.isJordanCurve_right h.inside_right_subset h2)

/-- An arc from a point `p` to a point `w` of the first arc of a Jordan curve with a crosscut,
`w` off the crosscut, that otherwise runs inside the curve and off the crosscut lies in the first
cell of the crosscut. -/
theorem _root_.Jordan.IsCut.arc_subset_left {J J₁ J₂ L A : Set ℂ} {x y p w : ℂ}
    (h : IsCut J J₁ J₂ L x y) (hA : IsArc A p w) (hAJ : A \ {p, w} ⊆ inside J)
    (hAL : Disjoint (A \ {p, w}) L) (hw : w ∈ J₁) (hwL : w ∉ L) :
    A ⊆ inside (J₁ ∪ L) ∪ {p, w} := by
  rcases h.arc_subset_left_or_right hA hAJ hAL (h.left_subset hw) with h1 | h2
  · exact h1.1
  · exfalso
    rcases h2.2 with hw2 | hw2
    · have hxy : w ∈ ({x, y} : Set ℂ) := h.inter_eq ▸ (⟨hw, hw2⟩ : w ∈ J₁ ∩ J₂)
      rcases hxy with rfl | rfl
      · exact hwL h.arc.left_mem
      · exact hwL h.arc.right_mem
    · exact hwL hw2

/-! ### Fans at a boundary point and stars -/

/-- The fan property of a finite set `s` of indices: a homeomorphism `h₀` between Jordan curves
extends to a homeomorphism of their cells that carries the arcs `b i`, `i ∈ s`, from a point `p`
of the first curve across its cell to points of the curve, disjoint except at `p`, to the
corresponding arcs `b' i` across the second cell. -/
private def FanProp {ι : Type*} (b b' : ι → Set ℂ) (w w' : ι → ℂ) (s : Finset ι) : Prop :=
  ∀ (K K' : Set ℂ) (h₀ : ℂ → ℂ) (p p' : ℂ), IsJordanCurve K → IsJordanCurve K' →
    ContinuousOn h₀ K → InjOn h₀ K → h₀ '' K = K' → p ∈ K → h₀ p = p' →
    (∀ i ∈ s, IsArc (b i) p (w i) ∧ b i ⊆ inside K ∪ {p, w i} ∧ w i ∈ K) →
    (∀ i ∈ s, IsArc (b' i) p' (w' i) ∧ b' i ⊆ inside K' ∪ {p', w' i} ∧ h₀ (w i) = w' i) →
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j → b i ∩ b j = {p}) →
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j → b' i ∩ b' j = {p'}) →
    ∃ H : ℂ → ℂ, ContinuousOn H (cell K) ∧ InjOn H (cell K) ∧ H '' cell K = cell K' ∧
      EqOn H h₀ K ∧ ∀ i ∈ s, H '' b i = b' i

/-- **One step of the fan construction.**  Let `L` be a crosscut of the Jordan curve `J` and `p`
a point of `L` from which arcs `b i` run to points of `J`, otherwise inside `J` and off `L`; let
`L'`, `p'` and `b' i` be a second such configuration, `h₀` a homeomorphism between the curves and
`g` one between the crosscuts that match.  If fans at boundary points can be carried over for
the index sets inside `t`, then `h₀` and `g` extend to a homeomorphism between the cells that
maps every `b i` onto `b' i`. -/
private theorem exists_homeomorph_cell_of_fanProp {ι : Type*} {b b' : ι → Set ℂ} {w w' : ι → ℂ}
    {t : Finset ι} (hfan : ∀ t₁ ⊆ t, FanProp b b' w w' t₁)
    {J J₁ J₂ L J' J₁' J₂' L' : Set ℂ} {x y x' y' p p' : ℂ}
    (h : IsCut J J₁ J₂ L x y) (h' : IsCut J' J₁' J₂' L' x' y') {h₀ g : ℂ → ℂ}
    (hc : ContinuousOn h₀ J) (hinj : InjOn h₀ J) (h₁ : h₀ '' J₁ = J₁') (h₂ : h₀ '' J₂ = J₂')
    (hx : h₀ x = x') (hy : h₀ y = y') (hg : ContinuousOn g L) (hginj : InjOn g L)
    (hgimg : g '' L = L') (hgx : g x = x') (hgy : g y = y') (hp : p ∈ L) (hgp : g p = p')
    (hb : ∀ i ∈ t, IsArc (b i) p (w i) ∧ b i ⊆ inside J ∪ {p, w i} ∧ w i ∈ J ∧ b i ∩ L = {p})
    (hb' : ∀ i ∈ t, IsArc (b' i) p' (w' i) ∧ b' i ⊆ inside J' ∪ {p', w' i} ∧ h₀ (w i) = w' i ∧
      b' i ∩ L' = {p'})
    (hdisj : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → b i ∩ b j = {p})
    (hdisj' : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → b' i ∩ b' j = {p'}) :
    ∃ H : ℂ → ℂ, ContinuousOn H (cell J) ∧ InjOn H (cell J) ∧ H '' cell J = cell J' ∧
      EqOn H h₀ J ∧ EqOn H g L ∧ ∀ i ∈ t, H '' b i = b' i := by
  classical
  obtain ⟨k₁, hk₁c, hk₁inj, hk₁img, hk₁h, hk₁g⟩ := h.exists_glue_left h' (hc.mono h.left_subset)
    (hinj.mono h.left_subset) h₁ hx hy hg hginj hgimg hgx hgy
  obtain ⟨k₂, hk₂c, hk₂inj, hk₂img, hk₂h, hk₂g⟩ := h.symm.exists_glue_left h'.symm
    (hc.mono h.right_subset) (hinj.mono h.right_subset) h₂ hx hy hg hginj hgimg hgx hgy
  -- the legs end off the crosscuts and run off them
  have hwL : ∀ i ∈ t, w i ∉ L := by
    intro i hi hwi
    have hmem : w i ∈ b i ∩ L := ⟨(hb i hi).1.right_mem, hwi⟩
    rw [(hb i hi).2.2.2] at hmem
    exact (hb i hi).1.ne hmem.symm
  have hwL' : ∀ i ∈ t, w' i ∉ L' := by
    intro i hi hwi
    have hmem : w' i ∈ b' i ∩ L' := ⟨(hb' i hi).1.right_mem, hwi⟩
    rw [(hb' i hi).2.2.2] at hmem
    exact (hb' i hi).1.ne hmem.symm
  have hdL : ∀ i ∈ t, Disjoint (b i \ {p, w i}) L := by
    intro i hi
    rw [disjoint_left]
    rintro z ⟨hz, hzpw⟩ hzL
    have hmem : z ∈ b i ∩ L := ⟨hz, hzL⟩
    rw [(hb i hi).2.2.2] at hmem
    exact hzpw (Or.inl hmem)
  have hdL' : ∀ i ∈ t, Disjoint (b' i \ {p', w' i}) L' := by
    intro i hi
    rw [disjoint_left]
    rintro z ⟨hz, hzpw⟩ hzL
    have hmem : z ∈ b' i ∩ L' := ⟨hz, hzL⟩
    rw [(hb' i hi).2.2.2] at hmem
    exact hzpw (Or.inl hmem)
  have hbJ : ∀ i ∈ t, b i \ {p, w i} ⊆ inside J := by
    rintro i hi z ⟨hz, hzpw⟩
    rcases (hb i hi).2.1 hz with hz | hz
    · exact hz
    · exact absurd hz hzpw
  have hbJ' : ∀ i ∈ t, b' i \ {p', w' i} ⊆ inside J' := by
    rintro i hi z ⟨hz, hzpw⟩
    rcases (hb' i hi).2.1 hz with hz | hz
    · exact hz
    · exact absurd hz hzpw
  -- the legs in one cell are carried over by the fan property
  have side : ∀ (J₁ J₂ J₁' J₂' : Set ℂ) (k : ℂ → ℂ) (s : Finset ι), s ⊆ t →
      IsCut J J₁ J₂ L x y → IsCut J' J₁' J₂' L' x' y' → h₀ '' J₁ = J₁' →
      ContinuousOn k (J₁ ∪ L) → InjOn k (J₁ ∪ L) → k '' (J₁ ∪ L) = J₁' ∪ L' → EqOn k h₀ J₁ →
      EqOn k g L → (∀ i ∈ s, b i ⊆ inside (J₁ ∪ L) ∪ {p, w i} ∧ w i ∈ J₁ ∪ L) →
      ∃ H : ℂ → ℂ, ContinuousOn H (cell (J₁ ∪ L)) ∧ InjOn H (cell (J₁ ∪ L)) ∧
        H '' cell (J₁ ∪ L) = cell (J₁' ∪ L') ∧ EqOn H k (J₁ ∪ L) ∧ ∀ i ∈ s, H '' b i = b' i := by
    intro J₁ J₂ J₁' J₂' k s hs hcut hcut' hJ₁ hkc hkinj hkimg hkh hkg hbs
    refine hfan s hs (J₁ ∪ L) (J₁' ∪ L') k p p' hcut.isJordanCurve_left hcut'.isJordanCurve_left
      hkc hkinj hkimg (Or.inr hp) ((hkg hp).trans hgp)
      (fun i hi => ⟨(hb i (hs hi)).1, (hbs i hi).1, (hbs i hi).2⟩) (fun i hi => ?_)
      (fun i hi j hj hij => hdisj i (hs hi) j (hs hj) hij)
      (fun i hi j hj hij => hdisj' i (hs hi) j (hs hj) hij)
    have hit := hs hi
    have hw₁ : w i ∈ J₁ := (hbs i hi).2.resolve_right (hwL i hit)
    have hw₁' : w' i ∈ J₁' := by
      rw [← hJ₁, ← (hb' i hit).2.2.1]
      exact mem_image_of_mem h₀ hw₁
    refine ⟨(hb' i hit).1, hcut'.arc_subset_left (hb' i hit).1 (hbJ' i hit) (hdL' i hit) hw₁'
      (hwL' i hit), ?_⟩
    rw [hkh hw₁]
    exact (hb' i hit).2.2.1
  have ht₂ : ∀ i ∈ t.filter fun i => ¬ (b i ⊆ inside (J₁ ∪ L) ∪ {p, w i} ∧ w i ∈ J₁ ∪ L),
      b i ⊆ inside (J₂ ∪ L) ∪ {p, w i} ∧ w i ∈ J₂ ∪ L := by
    intro i hi
    rw [Finset.mem_filter] at hi
    rcases h.arc_subset_left_or_right (hb i hi.1).1 (hbJ i hi.1) (hdL i hi.1)
      (hb i hi.1).2.2.1 with h1 | h2
    · exact absurd h1 hi.2
    · exact h2
  obtain ⟨H₁, hH₁c, hH₁inj, hH₁img, hH₁k, hH₁b⟩ := side J₁ J₂ J₁' J₂' k₁
    (t.filter fun i => b i ⊆ inside (J₁ ∪ L) ∪ {p, w i} ∧ w i ∈ J₁ ∪ L)
    (Finset.filter_subset _ _) h h' h₁ hk₁c hk₁inj hk₁img hk₁h hk₁g
    fun i hi => (Finset.mem_filter.1 hi).2
  obtain ⟨H₂, hH₂c, hH₂inj, hH₂img, hH₂k, hH₂b⟩ := side J₂ J₁ J₂' J₁' k₂
    (t.filter fun i => ¬ (b i ⊆ inside (J₁ ∪ L) ∪ {p, w i} ∧ w i ∈ J₁ ∪ L))
    (Finset.filter_subset _ _) h.symm h'.symm h₂ hk₂c hk₂inj hk₂img hk₂h hk₂g ht₂
  -- the two maps glue along the crosscut
  have hH₁g : EqOn H₁ g L := fun z hz => (hH₁k (Or.inr hz)).trans (hk₁g hz)
  have hH₂g : EqOn H₂ g L := fun z hz => (hH₂k (Or.inr hz)).trans (hk₂g hz)
  have heq : EqOn H₁ H₂ (cell (J₁ ∪ L) ∩ cell (J₂ ∪ L)) := by
    rw [h.cell_inter_cell]
    exact fun z hz => (hH₁g hz).trans (hH₂g hz).symm
  have himg : H₁ '' cell (J₁ ∪ L) ∩ H₂ '' cell (J₂ ∪ L) ⊆
      H₁ '' (cell (J₁ ∪ L) ∩ cell (J₂ ∪ L)) := by
    rw [hH₁img, hH₂img, h'.cell_inter_cell, h.cell_inter_cell, hH₁g.image_eq, hgimg]
  obtain ⟨H, hHc, hHinj, hHH₁, hHH₂⟩ := exists_glue_of_isClosed
    h.isJordanCurve_left.isCompact_cell.isClosed h.isJordanCurve_right.isCompact_cell.isClosed
    hH₁c hH₂c hH₁inj hH₂inj heq himg
  rw [h.cell_union] at hHc hHinj
  refine ⟨H, hHc, hHinj, ?_, ?_, ?_, ?_⟩
  · rw [← h.cell_union, image_union, hHH₁.image_eq, hHH₂.image_eq, hH₁img, hH₂img, h'.cell_union]
  · intro z hz
    rw [← h.union_eq] at hz
    rcases hz with hz | hz
    · exact (hHH₁ (Or.inr (Or.inl hz))).trans ((hH₁k (Or.inl hz)).trans (hk₁h hz))
    · exact (hHH₂ (Or.inr (Or.inl hz))).trans ((hH₂k (Or.inl hz)).trans (hk₂h hz))
  · exact fun z hz => (hHH₁ (Or.inr (Or.inr hz))).trans (hH₁g hz)
  · intro i hi
    by_cases hi₁ : b i ⊆ inside (J₁ ∪ L) ∪ {p, w i} ∧ w i ∈ J₁ ∪ L
    · have hsub : b i ⊆ cell (J₁ ∪ L) := by
        intro z hz
        rcases hi₁.1 hz with hz | rfl | rfl
        · exact Or.inl hz
        · exact Or.inr (Or.inr hp)
        · exact Or.inr hi₁.2
      rw [(hHH₁.mono hsub).image_eq]
      exact hH₁b i (Finset.mem_filter.2 ⟨hi, hi₁⟩)
    · have hi₂ := ht₂ i (Finset.mem_filter.2 ⟨hi, hi₁⟩)
      have hsub : b i ⊆ cell (J₂ ∪ L) := by
        intro z hz
        rcases hi₂.1 hz with hz | rfl | rfl
        · exact Or.inl hz
        · exact Or.inr (Or.inr hp)
        · exact Or.inr hi₂.2
      rw [(hHH₂.mono hsub).image_eq]
      exact hH₂b i (Finset.mem_filter.2 ⟨hi, hi₁⟩)

/-- **Fans at a boundary point.**  A homeomorphism between two Jordan curves extends to a
homeomorphism between their cells that carries finitely many arcs from a point of the first curve
across its cell, disjoint except at that point, to given such arcs across the second cell with
matching ends. -/
private theorem fanProp {ι : Type*} (b b' : ι → Set ℂ) (w w' : ι → ℂ) (s : Finset ι) :
    FanProp b b' w w' s := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
    intro K K' h₀ p p' hK hK' hc hinj himg hp hp' hb hb' hdisj hdisj'
    rcases s.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
    · obtain ⟨H, hHc, hHinj, hHimg, hHeq⟩ := exists_homeomorph_cell hK hK' hc hinj himg
      exact ⟨H, hHc, hHinj, hHimg, hHeq, by simp⟩
    -- cut both cells along the legs of index `i₀`
    obtain ⟨hL, hLsub, hwK⟩ := hb i₀ hi₀
    obtain ⟨hL', hLsub', hw'⟩ := hb' i₀ hi₀
    obtain ⟨K₁, K₂, hK₁, hK₂, hun, hint⟩ := hK.exists_arcs hp hwK hL.ne
    have hcut : IsCut K K₁ K₂ (b i₀) p (w i₀) := ⟨hK, hK₁, hK₂, hun, hint, hL, hLsub⟩
    have hK₁' : IsArc (h₀ '' K₁) p' (w' i₀) := by
      have := hK₁.image (hc.mono hcut.left_subset) (hinj.mono hcut.left_subset)
      rwa [hp', hw'] at this
    have hK₂' : IsArc (h₀ '' K₂) p' (w' i₀) := by
      have := hK₂.image (hc.mono hcut.right_subset) (hinj.mono hcut.right_subset)
      rwa [hp', hw'] at this
    have hcut' : IsCut K' (h₀ '' K₁) (h₀ '' K₂) (b' i₀) p' (w' i₀) := by
      refine ⟨hK', hK₁', hK₂', by rw [← image_union, hun, himg], ?_, hL', hLsub'⟩
      rw [← hinj.image_inter hcut.left_subset hcut.right_subset, hint, image_pair, hp', hw']
    obtain ⟨g, hg, hginj, hgimg, hgp, hgw⟩ := hL.exists_map hL'
    obtain ⟨H, hHc, hHinj, hHimg, hHeq, hHg, hHb⟩ := exists_homeomorph_cell_of_fanProp
      (t := s.erase i₀) (fun t₁ ht₁ => ih t₁ (lt_of_le_of_lt ht₁ (Finset.erase_ssubset hi₀)))
      hcut hcut' hc hinj rfl rfl hp' hw' hg hginj hgimg hgp hgw hL.left_mem hgp
      (fun i hi => ⟨(hb i (Finset.mem_of_mem_erase hi)).1, (hb i (Finset.mem_of_mem_erase hi)).2.1,
        (hb i (Finset.mem_of_mem_erase hi)).2.2,
        hdisj i (Finset.mem_of_mem_erase hi) i₀ hi₀ (Finset.ne_of_mem_erase hi)⟩)
      (fun i hi => ⟨(hb' i (Finset.mem_of_mem_erase hi)).1,
        (hb' i (Finset.mem_of_mem_erase hi)).2.1, (hb' i (Finset.mem_of_mem_erase hi)).2.2,
        hdisj' i (Finset.mem_of_mem_erase hi) i₀ hi₀ (Finset.ne_of_mem_erase hi)⟩)
      (fun i hi j hj hij => hdisj i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj) hij)
      (fun i hi j hj hij =>
        hdisj' i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj) hij)
    refine ⟨H, hHc, hHinj, hHimg, hHeq, fun i hi => ?_⟩
    by_cases hii : i = i₀
    · subst hii
      rw [hHg.image_eq, hgimg]
    · exact hHb i (Finset.mem_erase.2 ⟨hii, hi⟩)

/-- **The Schoenflies theorem for a star.**  Let `a i`, `i ∈ s`, be at least two arcs from a
point `p` to points `w i` of a Jordan curve `J` that otherwise run inside `J` and are disjoint
except at `p`, and let `a' i` be such arcs from `p'` to a Jordan curve `J'`.  A homeomorphism
`h₀` from `J` onto `J'` with `h₀ (w i) = w' i` extends to a homeomorphism between the closed
Jordan domains that maps `p` to `p'` and every `a i` onto `a' i`. -/
theorem _root_.Jordan.IsJordanCurve.exists_homeomorph_cell_of_star {ι : Type*}
    {a a' : ι → Set ℂ} {w w' : ι → ℂ} {s : Finset ι} {i₀ i₁ : ι} (hi₀ : i₀ ∈ s) (hi₁ : i₁ ∈ s)
    (h01 : i₀ ≠ i₁) {J J' : Set ℂ} {h₀ : ℂ → ℂ} {p p' : ℂ} (hJ : IsJordanCurve J)
    (hJ' : IsJordanCurve J') (hc : ContinuousOn h₀ J) (hinj : InjOn h₀ J) (himg : h₀ '' J = J')
    (ha : ∀ i ∈ s, IsArc (a i) p (w i) ∧ a i ⊆ inside J ∪ {w i} ∧ w i ∈ J)
    (ha' : ∀ i ∈ s, IsArc (a' i) p' (w' i) ∧ a' i ⊆ inside J' ∪ {w' i} ∧ h₀ (w i) = w' i)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → a i ∩ a j = {p})
    (hdisj' : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → a' i ∩ a' j = {p'}) :
    ∃ H : ℂ → ℂ, ContinuousOn H (cell J) ∧ InjOn H (cell J) ∧ H '' cell J = cell J' ∧
      EqOn H h₀ J ∧ H p = p' ∧ ∀ i ∈ s, H '' a i = a' i := by
  classical
  -- the two legs `i₀`, `i₁` form crosscuts
  have hL : IsArc (a i₀ ∪ a i₁) (w i₀) (w i₁) :=
    (ha i₀ hi₀).1.symm.union (ha i₁ hi₁).1 (hdisj i₀ hi₀ i₁ hi₁ h01)
  have hL' : IsArc (a' i₀ ∪ a' i₁) (w' i₀) (w' i₁) :=
    (ha' i₀ hi₀).1.symm.union (ha' i₁ hi₁).1 (hdisj' i₀ hi₀ i₁ hi₁ h01)
  have hsub : ∀ i ∈ s, ∀ z : ℂ, a i ⊆ inside J ∪ {z, w i} := fun i hi z x hx =>
    ((ha i hi).2.1 hx).imp_right fun h => Or.inr h
  have hsub' : ∀ i ∈ s, ∀ z : ℂ, a' i ⊆ inside J' ∪ {z, w' i} := fun i hi z x hx =>
    ((ha' i hi).2.1 hx).imp_right fun h => Or.inr h
  obtain ⟨J₁, J₂, hJ₁, hJ₂, hun, hint⟩ := hJ.exists_arcs (ha i₀ hi₀).2.2 (ha i₁ hi₁).2.2 hL.ne
  have hcut : IsCut J J₁ J₂ (a i₀ ∪ a i₁) (w i₀) (w i₁) := by
    refine ⟨hJ, hJ₁, hJ₂, hun, hint, hL, union_subset ?_ (hsub i₁ hi₁ _)⟩
    rw [pair_comm]
    exact hsub i₀ hi₀ _
  have hw₀ := (ha' i₀ hi₀).2.2
  have hw₁ := (ha' i₁ hi₁).2.2
  have hJ₁' : IsArc (h₀ '' J₁) (w' i₀) (w' i₁) := by
    have := hJ₁.image (hc.mono hcut.left_subset) (hinj.mono hcut.left_subset)
    rwa [hw₀, hw₁] at this
  have hJ₂' : IsArc (h₀ '' J₂) (w' i₀) (w' i₁) := by
    have := hJ₂.image (hc.mono hcut.right_subset) (hinj.mono hcut.right_subset)
    rwa [hw₀, hw₁] at this
  have hcut' : IsCut J' (h₀ '' J₁) (h₀ '' J₂) (a' i₀ ∪ a' i₁) (w' i₀) (w' i₁) := by
    refine ⟨hJ', hJ₁', hJ₂', by rw [← image_union, hun, himg], ?_, hL', union_subset ?_
      (hsub' i₁ hi₁ _)⟩
    · rw [← hinj.image_inter hcut.left_subset hcut.right_subset, hint, image_pair, hw₀, hw₁]
    · rw [pair_comm]
      exact hsub' i₀ hi₀ _
  -- the map between the crosscuts
  obtain ⟨g₀, hg₀, hg₀inj, hg₀img, hg₀p, hg₀w⟩ := (ha i₀ hi₀).1.exists_map (ha' i₀ hi₀).1
  obtain ⟨g₁, hg₁, hg₁inj, hg₁img, hg₁p, hg₁w⟩ := (ha i₁ hi₁).1.exists_map (ha' i₁ hi₁).1
  have heq : EqOn g₀ g₁ (a i₀ ∩ a i₁) := by
    rw [hdisj i₀ hi₀ i₁ hi₁ h01]
    rintro z rfl
    exact hg₀p.trans hg₁p.symm
  have himg' : g₀ '' a i₀ ∩ g₁ '' a i₁ ⊆ g₀ '' (a i₀ ∩ a i₁) := by
    rw [hg₀img, hg₁img, hdisj' i₀ hi₀ i₁ hi₁ h01, hdisj i₀ hi₀ i₁ hi₁ h01, image_singleton, hg₀p]
  obtain ⟨g, hg, hginj, hgg₀, hgg₁⟩ := exists_glue_of_isClosed (ha i₀ hi₀).1.isClosed
    (ha i₁ hi₁).1.isClosed hg₀ hg₁ hg₀inj hg₁inj heq himg'
  have hgimg : g '' (a i₀ ∪ a i₁) = a' i₀ ∪ a' i₁ := by
    rw [image_union, hgg₀.image_eq, hgg₁.image_eq, hg₀img, hg₁img]
  have hgp : g p = p' := (hgg₀ (ha i₀ hi₀).1.left_mem).trans hg₀p
  have hinter : ∀ i ∈ (s.erase i₀).erase i₁, a i ∩ (a i₀ ∪ a i₁) = {p} := by
    intro i hi
    have hi' := Finset.mem_of_mem_erase hi
    rw [inter_union_distrib_left,
      hdisj i (Finset.mem_of_mem_erase hi') i₀ hi₀ (Finset.ne_of_mem_erase hi'),
      hdisj i (Finset.mem_of_mem_erase hi') i₁ hi₁ (Finset.ne_of_mem_erase hi), union_self]
  have hinter' : ∀ i ∈ (s.erase i₀).erase i₁, a' i ∩ (a' i₀ ∪ a' i₁) = {p'} := by
    intro i hi
    have hi' := Finset.mem_of_mem_erase hi
    rw [inter_union_distrib_left,
      hdisj' i (Finset.mem_of_mem_erase hi') i₀ hi₀ (Finset.ne_of_mem_erase hi'),
      hdisj' i (Finset.mem_of_mem_erase hi') i₁ hi₁ (Finset.ne_of_mem_erase hi), union_self]
  have hmem : ∀ i ∈ (s.erase i₀).erase i₁, i ∈ s := fun i hi =>
    Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi)
  obtain ⟨H, hHc, hHinj, hHimg, hHeq, hHg, hHb⟩ := exists_homeomorph_cell_of_fanProp
    (t := (s.erase i₀).erase i₁) (fun t₁ _ => fanProp a a' w w' t₁) hcut hcut' hc hinj rfl rfl
    hw₀ hw₁ hg hginj hgimg ((hgg₀ (ha i₀ hi₀).1.right_mem).trans hg₀w)
    ((hgg₁ (ha i₁ hi₁).1.right_mem).trans hg₁w) (Or.inl (ha i₀ hi₀).1.left_mem) hgp
    (fun i hi => ⟨(ha i (hmem i hi)).1, hsub i (hmem i hi) p, (ha i (hmem i hi)).2.2,
      hinter i hi⟩)
    (fun i hi => ⟨(ha' i (hmem i hi)).1, hsub' i (hmem i hi) p', (ha' i (hmem i hi)).2.2,
      hinter' i hi⟩)
    (fun i hi j hj hij => hdisj i (hmem i hi) j (hmem j hj) hij)
    (fun i hi j hj hij => hdisj' i (hmem i hi) j (hmem j hj) hij)
  refine ⟨H, hHc, hHinj, hHimg, hHeq, (hHg (Or.inl (ha i₀ hi₀).1.left_mem)).trans hgp,
    fun i hi => ?_⟩
  by_cases hii₀ : i = i₀
  · subst hii₀
    rw [(hHg.mono subset_union_left).image_eq, hgg₀.image_eq, hg₀img]
  by_cases hii₁ : i = i₁
  · subst hii₁
    rw [(hHg.mono subset_union_right).image_eq, hgg₁.image_eq, hg₁img]
  exact hHb i (Finset.mem_erase.2 ⟨hii₁, Finset.mem_erase.2 ⟨hii₀, hi⟩⟩)


/-! ### A second leg -/

/-- **A second leg.**  An arc from a point of the open unit disc to a point of the unit circle
that otherwise runs in the open disc leaves room for another such arc from the same point, which
meets the first only there. -/
theorem exists_isArc_inter_eq_singleton {a : Set ℂ} {p w : ℂ} (ha : IsArc a p w)
    (hw : w ∈ sphere (0 : ℂ) 1) (hsub : a ⊆ ball 0 1 ∪ {w}) :
    ∃ (b : Set ℂ) (z : ℂ), IsArc b p z ∧ b ⊆ ball 0 1 ∪ {z} ∧ z ∈ sphere (0 : ℂ) 1 ∧
      a ∩ b = {p} := by
  have hw1 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 hw
  have hp : p ∈ ball (0 : ℂ) 1 := (hsub ha.left_mem).resolve_right ha.ne
  have hp1 : ‖p‖ < 1 := mem_ball_zero_iff.1 hp
  -- the slit disc is open and connected
  have hW : IsOpen (ball (0 : ℂ) 1 ∩ aᶜ) := isOpen_ball.inter ha.isClosed.isOpen_compl
  have hint : sphere (0 : ℂ) 1 ∩ a = {w} := by
    ext z
    constructor
    · rintro ⟨hzS, hza⟩
      rcases hsub hza with hz | hz
      · exact absurd (mem_sphere_zero_iff_norm.1 hzS) (mem_ball_zero_iff.1 hz).ne
      · exact hz
    · rintro rfl
      exact ⟨hw, ha.right_mem⟩
  have hconn : IsPreconnected (ball (0 : ℂ) 1 ∩ aᶜ) :=
    ha.isPreconnected_ball_diff (by rw [inter_comm, hint]; exact subsingleton_singleton)
  -- access to `p`
  have hpW : p ∉ ball (0 : ℂ) 1 ∩ aᶜ := fun h => h.2 ha.left_mem
  have hpcl : p ∈ closure (ball (0 : ℂ) 1 ∩ aᶜ) :=
    isOpen_ball.inter_closure ⟨hp, ha.mem_closure_compl⟩
  have hloc : ∀ ε > 0, ∃ δ > 0, ∀ x ∈ ball (0 : ℂ) 1 ∩ aᶜ ∩ ball p δ,
      ∀ y ∈ ball (0 : ℂ) 1 ∩ aᶜ ∩ ball p δ,
        y ∈ connectedComponentIn (ball (0 : ℂ) 1 ∩ aᶜ ∩ ball p ε) x := by
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := ha.exists_forall_mem_connectedComponentIn_compl_inter_ball
      (lt_min hε (sub_pos.2 hp1))
    refine ⟨δ, hδ, fun x hx y hy =>
      connectedComponentIn_mono x ?_ (h x ⟨hx.1.2, hx.2⟩ y ⟨hy.1.2, hy.2⟩)⟩
    rintro z ⟨hza, hz⟩
    refine ⟨⟨?_, hza⟩, ball_subset_ball (min_le_left _ _) hz⟩
    have h1 : dist z p < 1 - ‖p‖ := (mem_ball.1 hz).trans_le (min_le_right _ _)
    have h2 : ‖z‖ ≤ ‖z - p‖ + ‖p‖ := by
      simpa using norm_add_le (z - p) p
    rw [dist_eq_norm] at h1
    exact mem_ball_zero_iff.2 (by linarith)
  obtain ⟨x, hx, A, hA, hAW⟩ :=
    exists_isArc_of_forall_mem_connectedComponentIn hW hpW hpcl hloc one_pos
  -- access to the point `-w` of the circle
  have hw0 : w ≠ 0 := fun h => by simp [h] at hw1
  have hzw : -w ≠ w := fun h => hw0 (self_eq_neg.1 h.symm)
  have hz1 : ‖-w‖ = 1 := by rw [norm_neg, hw1]
  have hza : -w ∉ a := fun h => by
    rcases hsub h with h | h
    · exact (mem_ball_zero_iff.1 h).ne hz1
    · exact hzw h
  obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.1 ha.isClosed.isOpen_compl (-w) hza
  have ht₁ : max (1 - r / 2) (1 / 2) < 1 := max_lt (by linarith) (by norm_num)
  have hB := isArc_radial ht₁ (neg_ne_zero.2 hw0)
  rw [Complex.ofReal_one, one_mul] at hB
  have hBW : ∀ t ∈ Icc (max (1 - r / 2) (1 / 2)) 1, t < 1 →
      (t : ℂ) * -w ∈ ball (0 : ℂ) 1 ∩ aᶜ := by
    intro t ht ht1
    have ht0 : 0 ≤ t := le_trans (by norm_num) ((le_max_right _ _).trans ht.1)
    refine ⟨?_, hrsub ?_⟩
    · rw [mem_ball_zero_iff, norm_mul, hz1, mul_one, Complex.norm_real, Real.norm_of_nonneg ht0]
      exact ht1
    · have h1 : (t : ℂ) * -w - -w = ((t - 1 : ℝ) : ℂ) * -w := by
        push_cast
        ring
      rw [mem_ball, dist_eq_norm, h1, norm_mul, hz1, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos (by linarith)]
      linarith [(le_max_left (1 - r / 2) (1 / 2)).trans ht.1]
  have hpz : p ≠ -w := fun h => hza (h ▸ ha.left_mem)
  obtain ⟨L, hL, hLsub⟩ := exists_isArc_subset_union_pair hW hconn hpz hpW
    ⟨x, hx, A, hA, fun y hy => (hAW hy).1⟩
    ⟨_, hBW _ (left_mem_Icc.2 ht₁.le) ht₁, _, hB, by
      rintro _ ⟨t, ht, rfl⟩
      rcases ht.2.eq_or_lt with rfl | ht1
      · right
        simp
      · exact Or.inl (hBW t ht ht1)⟩
  refine ⟨L, -w, hL, fun y hy => ?_, mem_sphere_zero_iff_norm.2 hz1, ?_⟩
  · rcases hLsub hy with hy | rfl | rfl
    · exact Or.inl hy.1
    · exact Or.inl hp
    · exact Or.inr rfl
  · ext y
    constructor
    · rintro ⟨hya, hyL⟩
      rcases hLsub hyL with hy | hy | hy
      · exact absurd hya hy.2
      · exact hy
      · rw [mem_singleton_iff] at hy
        exact absurd (hy ▸ hya) hza
    · rintro rfl
      exact ⟨ha.left_mem, hL.left_mem⟩


/-! ### Stars in the unit disc -/

/-- **Radial form of a star, with at least two legs.**  Arcs `a i`, `i ∈ s`, at least two, from
a point `p` of the open unit disc to points `w i` of the unit circle, otherwise in the open disc
and disjoint except at `p`, are the images of the radii towards the `w i` under a homeomorphism
of the closed unit disc that fixes the unit circle pointwise and maps `0` to `p`. -/
theorem exists_homeomorph_closedBall_of_star {ι : Type*} {a : ι → Set ℂ} {w : ι → ℂ}
    {s : Finset ι} {i₀ i₁ : ι} (hi₀ : i₀ ∈ s) (hi₁ : i₁ ∈ s) (h01 : i₀ ≠ i₁) {p : ℂ}
    (ha : ∀ i ∈ s, IsArc (a i) p (w i) ∧ a i ⊆ ball 0 1 ∪ {w i} ∧ w i ∈ sphere (0 : ℂ) 1)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → a i ∩ a j = {p}) :
    ∃ H : ℂ → ℂ, ContinuousOn H (closedBall 0 1) ∧ InjOn H (closedBall 0 1) ∧
      H '' closedBall 0 1 = closedBall 0 1 ∧ EqOn H id (sphere 0 1) ∧ H 0 = p ∧
      ∀ i ∈ s, H '' ((fun t : ℝ => (t : ℂ) * w i) '' Icc 0 1) = a i := by
  have hw1 : ∀ i ∈ s, ‖w i‖ = 1 := fun i hi => mem_sphere_zero_iff_norm.1 (ha i hi).2.2
  have hw0 : ∀ i ∈ s, w i ≠ 0 := fun i hi h => by
    have := hw1 i hi
    rw [h, norm_zero] at this
    exact zero_ne_one this
  have hwne : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → w i ≠ w j := by
    intro i hi j hj hij h
    have hmem : w i ∈ a i ∩ a j := ⟨(ha i hi).1.right_mem, h ▸ (ha j hj).1.right_mem⟩
    rw [hdisj i hi j hj hij] at hmem
    exact (ha i hi).1.ne hmem.symm
  have hrad : ∀ i ∈ s, IsArc ((fun t : ℝ => (t : ℂ) * w i) '' Icc 0 1) 0 (w i) ∧
      (fun t : ℝ => (t : ℂ) * w i) '' Icc 0 1 ⊆ inside (sphere (0 : ℂ) 1) ∪ {w i} ∧
      w i ∈ sphere (0 : ℂ) 1 := by
    intro i hi
    have h := isArc_radial zero_lt_one (hw0 i hi)
    rw [Complex.ofReal_zero, zero_mul, Complex.ofReal_one, one_mul] at h
    refine ⟨h, ?_, (ha i hi).2.2⟩
    rintro _ ⟨t, ht, rfl⟩
    rcases ht.2.eq_or_lt with rfl | ht1
    · right
      simp
    · left
      rw [inside_sphere one_pos, mem_ball_zero_iff, norm_mul, hw1 i hi, mul_one,
        Complex.norm_real, Real.norm_of_nonneg ht.1]
      exact ht1
  have hraddisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (fun t : ℝ => (t : ℂ) * w i) '' Icc 0 1 ∩
      (fun t : ℝ => (t : ℂ) * w j) '' Icc 0 1 = {0} := by
    intro i hi j hj hij
    ext z
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, ⟨t', ht', h⟩⟩
      have htt : t' = t := by
        have h' := congrArg norm h
        simpa [norm_mul, hw1 i hi, hw1 j hj, Complex.norm_real, Real.norm_of_nonneg ht.1,
          Real.norm_of_nonneg ht'.1] using h'
      subst htt
      by_cases ht0 : t' = 0
      · simp [ht0]
      · exact absurd (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 ht0) h).symm (hwne i hi j hj hij)
    · rintro rfl
      exact ⟨⟨0, left_mem_Icc.2 zero_le_one, by simp⟩, ⟨0, left_mem_Icc.2 zero_le_one, by simp⟩⟩
  have hJ := isJordanCurve_sphere one_pos
  obtain ⟨H, hHc, hHinj, hHimg, hHeq, hHp, hHa⟩ := hJ.exists_homeomorph_cell_of_star hi₀ hi₁ h01
    hJ continuousOn_id (injOn_id _) (image_id _) hrad
    (fun i hi => ⟨(ha i hi).1, by rw [inside_sphere one_pos]; exact (ha i hi).2.1, rfl⟩)
    hraddisj hdisj
  rw [cell_sphere] at hHc hHinj hHimg
  exact ⟨H, hHc, hHinj, hHimg, hHeq, hHp, hHa⟩

/-- **Radial form of a star in the unit disc.**  Finitely many arcs `a i` from a point `p` of
the open unit disc to the unit circle, each meeting the circle exactly in its end point `w i`,
and disjoint except at `p`, are the images of the radii towards the `w i` under a homeomorphism
of the closed unit disc that fixes the unit circle pointwise and maps `0` to `p`. -/
theorem exists_homeomorph_closedBall_radial {n : ℕ} {a : Fin n → Set ℂ} {w : Fin n → ℂ} {p : ℂ}
    (hp : p ∈ ball (0 : ℂ) 1) (ha : ∀ i, IsArc (a i) p (w i))
    (haC : ∀ i, a i ∩ sphere 0 1 = {w i}) (haB : ∀ i, a i ⊆ closedBall 0 1)
    (hdisj : ∀ i j, i ≠ j → a i ∩ a j = {p}) :
    ∃ H : ℂ → ℂ, ContinuousOn H (closedBall 0 1) ∧ InjOn H (closedBall 0 1) ∧
      H '' closedBall 0 1 = closedBall 0 1 ∧ EqOn H id (sphere 0 1) ∧ H 0 = p ∧
      ∀ i, H '' ((fun t : ℝ => (t : ℂ) * w i) '' Icc 0 1) = a i := by
  have hleg : ∀ i, a i ⊆ ball 0 1 ∪ {w i} ∧ w i ∈ sphere (0 : ℂ) 1 := by
    intro i
    refine ⟨fun z hz => ?_, ((haC i).symm ▸ mem_singleton (w i) : w i ∈ a i ∩ sphere 0 1).2⟩
    rcases (mem_closedBall_zero_iff.1 (haB i hz)).lt_or_eq with h | h
    · exact Or.inl (mem_ball_zero_iff.2 h)
    · exact Or.inr ((haC i).subset ⟨hz, mem_sphere_zero_iff_norm.2 h⟩)
  rcases le_or_gt 2 n with hn | hn
  · -- at least two legs
    obtain ⟨H, hHc, hHinj, hHimg, hHeq, hHp, hHa⟩ := exists_homeomorph_closedBall_of_star
      (s := Finset.univ) (i₀ := (⟨0, by omega⟩ : Fin n)) (i₁ := ⟨1, by omega⟩) (Finset.mem_univ _)
      (Finset.mem_univ _) (by simp [Fin.ext_iff]) (fun i _ => ⟨ha i, hleg i⟩)
      (fun i _ j _ hij => hdisj i j hij)
    exact ⟨H, hHc, hHinj, hHimg, hHeq, hHp, fun i => hHa i (Finset.mem_univ _)⟩
  -- at most one leg: add a second one, or two
  obtain ⟨c₀, z₀, hc₀, hc₀sub, hz₀, hc₀a⟩ : ∃ (c₀ : Set ℂ) (z₀ : ℂ), IsArc c₀ p z₀ ∧
      c₀ ⊆ ball 0 1 ∪ {z₀} ∧ z₀ ∈ sphere (0 : ℂ) 1 ∧ ∀ i, a i = c₀ ∧ w i = z₀ := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · have hp1 : p ≠ 1 := fun h => by
        rw [h, mem_ball_zero_iff, norm_one] at hp
        exact lt_irrefl _ hp
      refine ⟨segment ℝ p 1, 1, isArc_segment hp1, ?_, by simp, fun i => i.elim0⟩
      rintro z ⟨α, β, hα, hβ, hαβ, rfl⟩
      rcases hα.eq_or_lt with rfl | hα0
      · right
        have : β = 1 := by linarith
        simp [this]
      · left
        rw [mem_ball_zero_iff]
        have hp' : ‖p‖ < 1 := mem_ball_zero_iff.1 hp
        calc ‖α • p + β • (1 : ℂ)‖ ≤ ‖α • p‖ + ‖β • (1 : ℂ)‖ := norm_add_le _ _
          _ = α * ‖p‖ + β := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ, norm_one,
              mul_one]
          _ < α * 1 + β := by
            have := mul_lt_mul_of_pos_left hp' hα0
            linarith
          _ = 1 := by linarith
    · obtain rfl : n = 1 := by omega
      exact ⟨a 0, w 0, ha 0, (hleg 0).1, (hleg 0).2, fun i => by
        rw [Subsingleton.elim i 0]
        exact ⟨rfl, rfl⟩⟩
  obtain ⟨c₁, z₁, hc₁, hc₁sub, hz₁, hc₀₁⟩ := exists_isArc_inter_eq_singleton hc₀ hz₀ hc₀sub
  obtain ⟨H, hHc, hHinj, hHimg, hHeq, hHp, hHa⟩ := exists_homeomorph_closedBall_of_star
    (a := fun b : Bool => bif b then c₀ else c₁) (w := fun b : Bool => bif b then z₀ else z₁)
    (s := Finset.univ) (i₀ := true) (i₁ := false) (Finset.mem_univ _) (Finset.mem_univ _)
    (by simp) (p := p)
    (fun b _ => by
      cases b
      · exact ⟨hc₁, hc₁sub, hz₁⟩
      · exact ⟨hc₀, hc₀sub, hz₀⟩)
    (fun b _ b' _ hbb' => by
      cases b <;> cases b'
      · exact absurd rfl hbb'
      · rw [inter_comm]
        exact hc₀₁
      · exact hc₀₁
      · exact absurd rfl hbb')
  refine ⟨H, hHc, hHinj, hHimg, hHeq, hHp, fun i => ?_⟩
  have h := hHa true (Finset.mem_univ _)
  rw [(hc₀a i).1, (hc₀a i).2]
  exact h

end MarkedSurface
