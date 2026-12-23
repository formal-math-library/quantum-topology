/-
The swap: an arc of a simple diagram inside a planar chart is replaced by a transverse arc.
-/
import Canon.Lemmas.MarkedSurface.Moves.ArcChart
import Canon.Lemmas.MarkedSurface.Moves.Chain
import Canon.Lemmas.MarkedSurface.Moves.PlanarSwap
import Canon.Lemmas.MarkedSurface.Moves.Straighten

/-!
# The swap

Let `γ` be an arc of a simple diagram `K` on a marked surface, inside an open set `V` without
marked points which lies in a planar chart.  The *swap* replaces `γ`, by a crosscut move of `K`
in a disc `B ⊆ V` with `K ∩ B = γ`, by an arc which is in general position with the members of a
finite family of simple diagrams outside a neighbourhood of its end points.

The move is made in a chart which straightens `K` along `γ`
(`MarkedSurface.exists_chart_segment_of`): there the planar swap gives a Jordan curve around
the segment and a crosscut of it, which are carried back to the surface.

## Main results

* `MarkedSurface.PlanarAt.of_openPartialHomeomorph`,
  `MarkedSurface.CrossesAt.of_openPartialHomeomorph`: the local shape of a set, and the crossing
  of two sets, are read through an open partial homeomorphism.
* `MarkedSurface.inter_cell_eq_segment`: a Jordan curve which meets the real axis in the two end
  points of a segment inside its closed domain cuts exactly this segment out of the axis.
* `MarkedSurface.exists_isCrosscutMove_isGeneralAt_of`: the swap, from the straightening of
  arcs, the planar swap and the facts on crosscut moves as hypotheses.
* `MarkedSurface.exists_isCrosscutMove_isGeneralAt`: the swap.
-/

open Set Topology

universe u

namespace MarkedSurface

/-! ### Reading local shapes through a chart -/

section Transfer

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The image of a subset of the target of an open partial homeomorphism under its inverse. -/
theorem mem_symm_image_iff (f : OpenPartialHomeomorph X Y) {E : Set Y} (hE : E ⊆ f.target)
    {x : X} : x ∈ f.symm '' E ↔ x ∈ f.source ∧ f x ∈ E := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨f.map_target (hE hw), by rwa [f.right_inv (hE hw)]⟩
  · rintro ⟨hx, hxE⟩
    exact ⟨f x, hxE, f.left_inv hx⟩

/-- The local shape of a set is read through an open partial homeomorphism: if on an open set
`W` membership in `K` is membership of the image point in `K'`, a planar chart of `K'` at `f p`
gives one of `K` at the point `p` of `W`. -/
theorem PlanarAt.of_openPartialHomeomorph (f : OpenPartialHomeomorph X Y) {K : Set X}
    {K' : Set Y} {W : Set X} (hW : IsOpen W)
    (hK : ∀ x ∈ f.source, x ∈ W → (x ∈ K ↔ f x ∈ K')) {p : X} (hp : p ∈ f.source) (hpW : p ∈ W)
    {A : Set ℂ} (h : PlanarAt K' (f p) A) : PlanarAt K p A := by
  obtain ⟨e, hpe, hp0, hKe⟩ := h
  rw [image_inter_source_eq_iff] at hKe
  refine ⟨(f.restrOpen W hW).trans e, ⟨⟨hp, hpW⟩, hpe⟩, hp0, ?_⟩
  rw [image_inter_source_eq_iff]
  rintro x ⟨⟨hxf, hxW⟩, hxe⟩
  exact (hK x hxf hxW).trans (hKe _ hxe)

/-- The crossing of two sets is read through an open partial homeomorphism. -/
theorem CrossesAt.of_openPartialHomeomorph (f : OpenPartialHomeomorph X Y) {K A : Set X}
    {K' A' : Set Y} {W : Set X} (hW : IsOpen W)
    (hK : ∀ x ∈ f.source, x ∈ W → (x ∈ K ↔ f x ∈ K'))
    (hA : ∀ x ∈ f.source, x ∈ W → (x ∈ A ↔ f x ∈ A')) {p : X} (hp : p ∈ f.source)
    (hpW : p ∈ W) (h : CrossesAt K' A' (f p)) : CrossesAt K A p := by
  obtain ⟨e, hpe, hp0, hKe, hAe⟩ := h
  rw [image_inter_source_eq_iff] at hKe hAe
  refine ⟨(f.restrOpen W hW).trans e, ⟨⟨hp, hpW⟩, hpe⟩, hp0, ?_, ?_⟩
  · rw [image_inter_source_eq_iff]
    rintro x ⟨⟨hxf, hxW⟩, hxe⟩
    exact (hK x hxf hxW).trans (hKe _ hxe)
  · rw [image_inter_source_eq_iff]
    rintro x ⟨⟨hxf, hxW⟩, hxe⟩
    exact (hA x hxf hxW).trans (hAe _ hxe)

/-- Crossing is symmetric: a quarter turn of the chart exchanges the two axes. -/
theorem CrossesAt.symm {K A : Set X} {x : X} (h : CrossesAt K A x) : CrossesAt A K x := by
  obtain ⟨e, hxe, hx0, hK, hA⟩ := h
  rw [image_inter_source_eq_iff] at hK hA
  obtain ⟨e', hxe', hx0', hA', hK'⟩ := exists_chart_of_forall_of_isOpen e hxe isOpen_univ
    (mem_univ x) (Homeomorph.mulLeft₀ Complex.I Complex.I_ne_zero)
    (K₁ := A) (K₂ := K) (A₁ := {z | z.im = 0}) (A₂ := {z | z.re = 0})
    (fun y hy _ => (hA y hy).trans (by simp))
    (fun y hy _ => (hK y hy).trans (by simp))
  exact ⟨e', hxe', by rw [hx0', hx0]; simp, hA', hK'⟩

end Transfer

/-! ### The plane -/

section Plane

open Jordan

/-- A connected part of the real axis which misses a Jordan curve and has a point off a disc
around the curve lies outside the curve. -/
theorem ofReal_image_subset_outside {J : Set ℂ} {R : Set ℝ} (hR : IsPreconnected R)
    (hRJ : ∀ r ∈ R, (r : ℂ) ∉ J) {ρ : ℝ} (hJρ : J ⊆ Metric.closedBall 0 ρ) {r₀ : ℝ}
    (hr₀ : r₀ ∈ R) (hr₀ρ : ρ < |r₀|) : (fun r : ℝ => (r : ℂ)) '' R ⊆ outside J := by
  refine subset_outside_of_isPreconnected
    (hR.image _ Complex.continuous_ofReal.continuousOn) ?_ (mem_image_of_mem _ hr₀)
    (compl_closedBall_subset_outside hJρ ?_)
  · rw [Set.disjoint_left]
    rintro _ ⟨r, hr, rfl⟩ hJ
    exact hRJ r hr hJ
  · rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, Complex.norm_real,
      Real.norm_eq_abs]
    exact not_le.2 hr₀ρ

/-- A Jordan curve which meets the real axis exactly in the two end points of a segment lying
in its closed domain cuts this segment out of the axis. -/
theorem inter_cell_eq_segment {J : Set ℂ} (hJ : IsJordanCurve J) {a b : ℝ} (hab : a < b)
    (hJline : J ∩ {z | z.im = 0} = {(a : ℂ), (b : ℂ)})
    (hseg : segment ℝ (a : ℂ) b ⊆ cell J) :
    {z : ℂ | z.im = 0} ∩ cell J = segment ℝ (a : ℂ) b := by
  obtain ⟨ρ, hρ⟩ := hJ.isCompact.isBounded.subset_closedBall 0
  have hoff : ∀ r : ℝ, r ≠ a → r ≠ b → (r : ℂ) ∉ J := by
    intro r hra hrb hrJ
    have : (r : ℂ) ∈ J ∩ {z | z.im = 0} := ⟨hrJ, Complex.ofReal_im r⟩
    rw [hJline] at this
    rcases this with h | h
    · exact hra (Complex.ofReal_injective h)
    · exact hrb (Complex.ofReal_injective h)
  have hright : ∀ r : ℝ, b < r → (r : ℂ) ∈ outside J := by
    intro r hr
    refine ofReal_image_subset_outside (R := Ioi b) isPreconnected_Ioi
      (fun t ht => hoff t (by linarith [mem_Ioi.1 ht]) (mem_Ioi.1 ht).ne') hρ
      (r₀ := max b ρ + 1 + |ρ|) ?_ ?_ (mem_image_of_mem _ hr)
    · exact mem_Ioi.2 (by linarith [le_max_left b ρ, abs_nonneg ρ])
    · rw [abs_of_pos (by linarith [le_max_right b ρ, neg_abs_le ρ, abs_nonneg ρ])]
      linarith [le_max_right b ρ, abs_nonneg ρ]
  have hleft : ∀ r : ℝ, r < a → (r : ℂ) ∈ outside J := by
    intro r hr
    refine ofReal_image_subset_outside (R := Iio a) isPreconnected_Iio
      (fun t ht => hoff t (mem_Iio.1 ht).ne (by linarith [mem_Iio.1 ht])) hρ
      (r₀ := min a (-ρ) - 1 - |ρ|) ?_ ?_ (mem_image_of_mem _ hr)
    · exact mem_Iio.2 (by linarith [min_le_left a (-ρ), abs_nonneg ρ])
    · rw [abs_of_neg (by linarith [min_le_right a (-ρ), neg_le_abs ρ, abs_nonneg ρ])]
      linarith [min_le_right a (-ρ), abs_nonneg ρ]
  refine Subset.antisymm ?_ (subset_inter (fun z hz => ?_) hseg)
  · rintro z ⟨hz0, hzJ⟩
    have hz : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by simpa using hz0)
    rw [segment_ofReal_eq hab.le]
    refine ⟨hz0, ?_, ?_⟩
    · by_contra hlt
      exact (disjoint_cell_outside J).le_bot ⟨hzJ, hz ▸ hleft z.re (not_le.1 hlt)⟩
    · by_contra hlt
      exact (disjoint_cell_outside J).le_bot ⟨hzJ, hz ▸ hright z.re (not_le.1 hlt)⟩
  · rw [segment_ofReal_eq hab.le] at hz
    exact hz.1

/-- A set which near a point of the real axis is the vertical line through it crosses the axis
there. -/
theorem crossesAt_axis_of_inter_ball {J : Set ℂ} {a r : ℝ} (hr : 0 < r)
    (hJ : J ∩ Metric.ball (a : ℂ) r = {z | z.re = a} ∩ Metric.ball (a : ℂ) r) :
    CrossesAt {z : ℂ | z.im = 0} J (a : ℂ) := by
  obtain ⟨e, hae, ha0, h1, h2⟩ := exists_chart_of_forall_of_isOpen (OpenPartialHomeomorph.refl ℂ)
    (mem_univ (a : ℂ)) Metric.isOpen_ball (Metric.mem_ball_self hr)
    (Homeomorph.addRight (-(a : ℂ))) (K₁ := {z : ℂ | z.im = 0}) (K₂ := J)
    (A₁ := {z | z.im = 0}) (A₂ := {z | z.re = 0})
    (fun x _ _ => by simp)
    (fun x _ hx => by
      have h3 : x ∈ J ↔ x ∈ J ∩ Metric.ball (a : ℂ) r := ⟨fun h => ⟨h, hx⟩, fun h => h.1⟩
      rw [h3, hJ]
      simp only [mem_inter_iff, mem_ofPred_eq, hx, and_true, OpenPartialHomeomorph.refl_apply,
        id_eq, Homeomorph.coe_addRight, Complex.add_re, Complex.neg_re, Complex.ofReal_re]
      constructor <;> intro h <;> linarith)
  exact ⟨e, hae, by simpa using ha0, h1, h2⟩

end Plane

/-! ### The swap -/

section Swap

open Jordan

variable {S : Type u} [TopologicalSpace S] {M : Set S}

/-- **The swap**, from the straightening of arcs (`hSTR`), the planar swap (`hP3a`) and the
facts that the boundary circle of a disc in a planar chart and the result of a crosscut move of
a simple diagram are simple diagrams (`hD0d`, `hD0e`).

Let `γ` be an arc of the simple diagram `K` inside an open set `V` without marked points that
lies in a planar chart, its end points `c`, `d` off the members of `Ps`, and `O` an open set
around `c` and `d`.  Then a crosscut move of `K` in a disc `B ⊆ V` with `K ∩ B = γ`, whose
boundary circle is in general position with the members of `Ps`, replaces `γ` by an arc which is
in general position with every member of `Xs` at its points outside `O`, misses `F` outside `O`,
and has a point off all members and off `F`; the new diagram is again in general position with
the members of `Ps`. -/
theorem exists_isCrosscutMove_isGeneralAt_of [T2Space S]
    (hSTR : ∀ {γ γ' : Set ℂ} {c d c' d' : ℂ}, IsArc γ c d → IsArc γ' c' d' →
      γ ⊆ γ' \ {c', d'} → ∃ h : ℂ ≃ₜ ℂ, h c = -1 ∧ h d = 1 ∧ h '' γ = segment ℝ (-1 : ℂ) 1)
    (hP3a : ∀ {ι : Type u} [Finite ι] {A : ι → Set ℂ} {P : Set ι} {V F O : Set ℂ}, IsOpen V →
      (∀ i, IsClosed (A i)) →
      (∀ i, ∀ z ∈ A i, z ∈ V → PlanarAt (A i) z {w | w.im = 0} ∨ PlanarAt (A i) z cross) →
      F.Finite → ∀ {a b : ℝ}, a < b → segment ℝ (a : ℂ) b ⊆ V →
      (∀ i ∈ P, (a : ℂ) ∉ A i) → (∀ i ∈ P, (b : ℂ) ∉ A i) → IsOpen O → (a : ℂ) ∈ O →
      (b : ℂ) ∈ O →
      ∃ J Γ : Set ℂ, IsJordanCurve J ∧ cell J ⊆ V ∧
        J ∩ {z | z.im = 0} = {(a : ℂ), (b : ℂ)} ∧ segment ℝ (a : ℂ) b ⊆ cell J ∧
        IsArc Γ a b ∧ Γ ⊆ inside J ∪ {(a : ℂ), (b : ℂ)} ∧
        (∃ r > 0, J ∩ Metric.ball (a : ℂ) r = {z | z.re = a} ∩ Metric.ball (a : ℂ) r ∧
          J ∩ Metric.ball (b : ℂ) r = {z | z.re = b} ∩ Metric.ball (b : ℂ) r ∧
          Γ ∩ Metric.ball (a : ℂ) r = {z | z.im = 0 ∧ a ≤ z.re} ∩ Metric.ball (a : ℂ) r ∧
          Γ ∩ Metric.ball (b : ℂ) r = {z | z.im = 0 ∧ z.re ≤ b} ∩ Metric.ball (b : ℂ) r) ∧
        (∀ i ∈ P, (J ∩ A i).Finite ∧ ∀ z ∈ J ∩ A i, CrossesAt J (A i) z) ∧
        (∀ i ∈ P, ∀ z ∈ Γ ∩ A i, CrossesAt Γ (A i) z) ∧
        (∀ i, ∀ z ∈ Γ ∩ A i, z ∉ O → CrossesAt Γ (A i) z) ∧ Γ ∩ F ⊆ O ∧
        ∃ s ∈ Γ ∩ inside J, (∀ i, s ∉ A i) ∧ s ∉ F)
    (hD0d : ∀ {B C : Set S}, IsDisk B C → (∃ e : OpenPartialHomeomorph S ℂ, B ⊆ e.source) →
      Disjoint B M → IsSimpleDiagram M C)
    (hD0e : ∀ {B C L L' : Set S}, IsCrosscutMove M B C L L' → IsSimpleDiagram M L →
      IsSimpleDiagram M L')
    {K : Set S} (hK : IsSimpleDiagram M K) {Xs Ps : Set (Set S)} (hXs : Xs.Finite)
    (hXss : ∀ X ∈ Xs, IsSimpleDiagram M X) (hPs : Ps ⊆ Xs)
    (hP : ∀ X ∈ Ps, InGeneralPosition M K X) {F V O γ : Set S} (hF : F.Finite) (hV : IsOpen V)
    (hVM : Disjoint V M) (hchart : ∃ e : OpenPartialHomeomorph S ℂ, V ⊆ e.source)
    {c d : S} (hγ : IsArc γ c d) (hγK : γ ⊆ K) (hγV : γ ⊆ V)
    (hc : ∀ X ∈ Ps, c ∉ X) (hd : ∀ X ∈ Ps, d ∉ X) (hO : IsOpen O) (hcO : c ∈ O) (hdO : d ∈ O) :
    ∃ B C K', IsCrosscutMove M B C K K' ∧ B ⊆ V ∧ K ∩ B = γ ∧ K ∩ C = {c, d} ∧
      (∀ X ∈ Ps, InGeneralPosition M X C) ∧ (∀ X ∈ Ps, InGeneralPosition M K' X) ∧
      (∀ X ∈ Xs, ∀ x ∈ K' ∩ B, x ∉ O → IsGeneralAt M K' X x) ∧ K' ∩ B ∩ F ⊆ O ∧
      ∃ s ∈ K' ∩ (B \ C), (∀ X ∈ Xs, s ∉ X) ∧ s ∉ F := by
  -- simple diagrams are lines at their points in `V`
  have hVnM : ∀ x ∈ V, x ∉ M := fun x hxV h => hVM.le_bot ⟨hxV, h⟩
  have hlineX : ∀ X, IsSimpleDiagram M X → ∀ x ∈ X, x ∈ V → PlanarAt X x {z | z.im = 0} := by
    intro X hX x hx hxV
    rcases hX.1.unmarked x hx (hVnM x hxV) with h | h
    · exact h
    · exact absurd ⟨hx, hVnM x hxV, h⟩ (hX.2 x)
  -- the chart which straightens `K` along `γ`
  obtain ⟨φ, a, b, hab, hφV, hγφ, hφc, hφd, hφγ, hφK⟩ := exists_chart_segment_of hSTR hV hchart
    hγ hγK hγV fun x hx => hlineX K hK x (hγK hx) (hγV hx)
  rw [image_inter_source_eq_iff] at hφK
  have hcφ : c ∈ φ.source := hγφ hγ.left_mem
  have hdφ : d ∈ φ.source := hγφ hγ.right_mem
  have hγmem : ∀ x ∈ φ.source, (x ∈ γ ↔ φ x ∈ segment ℝ (a : ℂ) b) := by
    intro x hx
    rw [← hφγ]
    constructor
    · exact fun hxγ => mem_image_of_mem _ hxγ
    · rintro ⟨y, hy, hyx⟩
      rwa [← φ.injOn (hγφ hy) hx hyx]
  -- a compact neighbourhood of the segment in the chart
  have hsegc : IsCompact (segment ℝ (a : ℂ) b) :=
    hφγ ▸ hγ.isCompact.image_of_continuousOn (φ.continuousOn.mono hγφ)
  have hsegT : segment ℝ (a : ℂ) b ⊆ φ.target := by
    rw [← hφγ]
    rintro _ ⟨x, hx, rfl⟩
    exact φ.map_source (hγφ hx)
  obtain ⟨δ, hδ, hδT⟩ := hsegc.exists_cthickening_subset_open φ.open_target hsegT
  obtain ⟨N, hNdef⟩ : ∃ N : Set ℂ, N = Metric.cthickening δ (segment ℝ (a : ℂ) b) := ⟨_, rfl⟩
  obtain ⟨V₂, hV₂def⟩ : ∃ V₂ : Set ℂ, V₂ = Metric.thickening δ (segment ℝ (a : ℂ) b) :=
    ⟨_, rfl⟩
  have hNc : IsCompact N := hNdef ▸ hsegc.cthickening
  have hNT : N ⊆ φ.target := hNdef ▸ hδT
  have hV₂N : V₂ ⊆ N := by
    rw [hV₂def, hNdef]
    exact Metric.thickening_subset_cthickening _ _
  have hV₂T : V₂ ⊆ φ.target := hV₂N.trans hNT
  have hV₂o : IsOpen V₂ := hV₂def ▸ Metric.isOpen_thickening
  have hsegV₂ : segment ℝ (a : ℂ) b ⊆ V₂ := hV₂def ▸ Metric.self_subset_thickening hδ _
  -- the members of the family in the chart
  have hfin : Finite ↥Xs := hXs.to_subtype
  obtain ⟨A, hAdef⟩ : ∃ A : ↥Xs → Set ℂ, ∀ X, A X = φ '' (X.1 ∩ φ.symm '' N) :=
    ⟨_, fun _ => rfl⟩
  have hAmem : ∀ (X : ↥Xs) (w : ℂ), w ∈ V₂ → (w ∈ A X ↔ φ.symm w ∈ X.1) := by
    intro X w hw
    rw [hAdef X]
    constructor
    · rintro ⟨x, ⟨hxX, hxN⟩, rfl⟩
      rwa [φ.left_inv ((mem_symm_image_iff φ hNT).1 hxN).1]
    · intro hx
      exact ⟨φ.symm w, ⟨hx, mem_image_of_mem _ (hV₂N hw)⟩, φ.right_inv (hV₂T hw)⟩
  have hAcl : ∀ X : ↥Xs, IsClosed (A X) := by
    intro X
    rw [hAdef X]
    have h1 : IsCompact (φ.symm '' N) :=
      hNc.image_of_continuousOn (φ.symm.continuousOn.mono hNT)
    have h2 : IsCompact (X.1 ∩ φ.symm '' N) :=
      h1.inter_left (hXss X.1 X.2).1.isCompact.isClosed
    exact (h2.image_of_continuousOn (φ.continuousOn.mono fun x hx =>
      ((mem_symm_image_iff φ hNT).1 hx.2).1)).isClosed
  have hAloc : ∀ X : ↥Xs, ∀ z ∈ A X, z ∈ V₂ →
      PlanarAt (A X) z {w | w.im = 0} ∨ PlanarAt (A X) z cross := by
    intro X z hz hzV
    have hp : φ.symm z ∈ X.1 := (hAmem X z hzV).1 hz
    have hpV : φ.symm z ∈ V := hφV (φ.map_target (hV₂T hzV))
    exact Or.inl (PlanarAt.of_openPartialHomeomorph φ.symm hV₂o (fun w _ hw => hAmem X w hw)
      (hV₂T hzV) hzV (hlineX X.1 (hXss X.1 X.2) _ hp hpV))
  -- the finite set and the neighbourhood of the end points in the chart
  have hF' : (φ '' (φ.source ∩ F)).Finite := (hF.subset inter_subset_right).image _
  have hO' : IsOpen (φ '' (φ.source ∩ O)) := φ.isOpen_image_source_inter hO
  have haO' : (a : ℂ) ∈ φ '' (φ.source ∩ O) := ⟨c, ⟨hcφ, hcO⟩, hφc⟩
  have hbO' : (b : ℂ) ∈ φ '' (φ.source ∩ O) := ⟨d, ⟨hdφ, hdO⟩, hφd⟩
  have haP : ∀ X ∈ {X : ↥Xs | X.1 ∈ Ps}, (a : ℂ) ∉ A X := by
    intro X hX haA
    have := (hAmem X a (hsegV₂ (left_mem_segment ℝ _ _))).1 haA
    rw [← hφc, φ.left_inv hcφ] at this
    exact hc X.1 hX this
  have hbP : ∀ X ∈ {X : ↥Xs | X.1 ∈ Ps}, (b : ℂ) ∉ A X := by
    intro X hX hbA
    have := (hAmem X b (hsegV₂ (right_mem_segment ℝ _ _))).1 hbA
    rw [← hφd, φ.left_inv hdφ] at this
    exact hd X.1 hX this
  -- the planar swap
  obtain ⟨J, Γ, hJ, hcell, hJline, hsegJ, hΓ, hΓin, ⟨r, hr, hJa, hJb, hΓa, hΓb⟩, hJP, hΓP, hΓO,
    hΓF, s₀, hs₀, hs₀A, hs₀F⟩ := hP3a (P := {X : ↥Xs | X.1 ∈ Ps}) hV₂o hAcl hAloc hF' hab
      hsegV₂ haP hbP hO' haO' hbO'
  -- the dictionary between the surface and the chart
  have hcellT : cell J ⊆ φ.target := hcell.trans hV₂T
  have hJT : J ⊆ φ.target := (subset_cell J).trans hcellT
  have hΓcell : Γ ⊆ cell J := by
    intro w hw
    rcases hΓin hw with h | h | h
    · exact inside_subset_cell J h
    · exact hsegJ (h ▸ left_mem_segment ℝ _ _)
    · exact hsegJ (h ▸ right_mem_segment ℝ _ _)
  have hΓT : Γ ⊆ φ.target := hΓcell.trans hcellT
  have hline_cell := inter_cell_eq_segment hJ hab hJline hsegJ
  have hreal_seg : ∀ w : ℂ, w.im = 0 → w ∈ cell J → w ∈ segment ℝ (a : ℂ) b := fun w h1 h2 =>
    hline_cell ▸ (⟨h1, h2⟩ : w ∈ {z : ℂ | z.im = 0} ∩ cell J)
  have hseg_real : ∀ w ∈ segment ℝ (a : ℂ) b, w.im = 0 := fun w hw =>
    ((segment_ofReal_eq hab.le ▸ hw : w ∈ {z : ℂ | z.im = 0 ∧ a ≤ z.re ∧ z.re ≤ b})).1
  obtain ⟨B, hBdef⟩ : ∃ B : Set S, B = φ.symm '' cell J := ⟨_, rfl⟩
  obtain ⟨C, hCdef⟩ : ∃ C : Set S, C = φ.symm '' J := ⟨_, rfl⟩
  obtain ⟨K', hK'def⟩ : ∃ K' : Set S, K' = (K \ B) ∪ φ.symm '' Γ := ⟨_, rfl⟩
  have hBmem : ∀ x, x ∈ B ↔ x ∈ φ.source ∧ φ x ∈ cell J := fun x =>
    hBdef ▸ mem_symm_image_iff φ hcellT
  have hCmem : ∀ x, x ∈ C ↔ x ∈ φ.source ∧ φ x ∈ J := fun x =>
    hCdef ▸ mem_symm_image_iff φ hJT
  have hΓmem : ∀ x, x ∈ φ.symm '' Γ ↔ x ∈ φ.source ∧ φ x ∈ Γ := fun x =>
    mem_symm_image_iff φ hΓT
  have hK'mem : ∀ x, x ∈ K' ↔ (x ∈ K ∧ x ∉ B) ∨ (x ∈ φ.source ∧ φ x ∈ Γ) := fun x => by
    rw [hK'def, mem_union, hΓmem x, mem_sdiff]
  have hBV : B ⊆ V := fun x hx => hφV ((hBmem x).1 hx).1
  have hCB : C ⊆ B := fun x hx => (hBmem x).2 ⟨((hCmem x).1 hx).1, subset_cell J ((hCmem x).1 hx).2⟩
  have hXmem : ∀ (X : ↥Xs) (x : S), x ∈ φ.source → φ x ∈ cell J → (x ∈ X.1 ↔ φ x ∈ A X) :=
    fun X x hx hxc => by rw [hAmem X (φ x) (hcell hxc), φ.left_inv hx]
  -- the old diagram in the disc
  have hKB : K ∩ B = γ := by
    ext x
    constructor
    · rintro ⟨hxK, hxB⟩
      obtain ⟨hxs, hxc⟩ := (hBmem x).1 hxB
      exact (hγmem x hxs).2 (hreal_seg _ ((hφK x hxs).1 hxK) hxc)
    · intro hxγ
      have hxs := hγφ hxγ
      exact ⟨hγK hxγ, (hBmem x).2 ⟨hxs, hsegJ ((hγmem x hxs).1 hxγ)⟩⟩
  have haJ : (a : ℂ) ∈ J := by
    have : (a : ℂ) ∈ J ∩ {z | z.im = 0} := by
      rw [hJline]
      exact Or.inl rfl
    exact this.1
  have hbJ : (b : ℂ) ∈ J := by
    have : (b : ℂ) ∈ J ∩ {z | z.im = 0} := by
      rw [hJline]
      exact Or.inr rfl
    exact this.1
  have hKC : K ∩ C = {c, d} := by
    ext x
    constructor
    · rintro ⟨hxK, hxC⟩
      obtain ⟨hxs, hxJ⟩ := (hCmem x).1 hxC
      have : φ x ∈ J ∩ {z | z.im = 0} := ⟨hxJ, (hφK x hxs).1 hxK⟩
      rw [hJline] at this
      rcases this with h | h
      · exact Or.inl (φ.injOn hxs hcφ (h.trans hφc.symm))
      · exact Or.inr (φ.injOn hxs hdφ (h.trans hφd.symm))
    · rintro (rfl | rfl)
      · exact ⟨hγK hγ.left_mem, (hCmem _).2 ⟨hcφ, hφc ▸ haJ⟩⟩
      · exact ⟨hγK hγ.right_mem, (hCmem _).2 ⟨hdφ, hφd ▸ hbJ⟩⟩
  -- the new diagram in the disc
  have hK'B : K' ∩ B = φ.symm '' Γ := by
    ext x
    constructor
    · rintro ⟨hx, hxB⟩
      rcases (hK'mem x).1 hx with h | h
      · exact absurd hxB h.2
      · exact (hΓmem x).2 h
    · intro hx
      have h := (hΓmem x).1 hx
      exact ⟨(hK'mem x).2 (Or.inr h), (hBmem x).2 ⟨h.1, hΓcell h.2⟩⟩
  -- the disc
  have hdisk : IsDisk B C := by
    rw [hBdef, hCdef]
    exact (isDisk_cell hJ).image_of_injOn (φ.symm.continuousOn.mono hcellT)
      (φ.symm.injOn.mono hcellT)
  have hBM : Disjoint B M := hVM.mono_left hBV
  have hBchart : ∃ e : OpenPartialHomeomorph S ℂ, B ⊆ e.source :=
    ⟨φ, fun x hx => ((hBmem x).1 hx).1⟩
  -- the old diagram crosses the boundary circle
  have hKCcross : ∀ x ∈ K ∩ C, CrossesAt K C x := by
    have key : ∀ (p : S) (t : ℝ), p ∈ φ.source → φ p = t →
        J ∩ Metric.ball (t : ℂ) r = {z | z.re = t} ∩ Metric.ball (t : ℂ) r →
        CrossesAt K C p := by
      intro p t hp hpt hJt
      refine CrossesAt.of_openPartialHomeomorph φ isOpen_univ (fun y hy _ => hφK y hy)
        (fun y hy _ => ?_) hp (mem_univ p) (hpt ▸ crossesAt_axis_of_inter_ball hr hJt)
      rw [hCmem y]
      exact ⟨fun h => h.2, fun h => ⟨hy, h⟩⟩
    intro x hx
    rw [hKC] at hx
    rcases hx with rfl | rfl
    · exact key _ a hcφ hφc hJa
    · exact key _ b hdφ hφd hJb
  -- the part of the disc where the two diagrams differ
  obtain ⟨Z, hZdef⟩ : ∃ Z : Set ℂ, Z = (segment ℝ (a : ℂ) b ∪ Γ) \
      (Metric.ball (a : ℂ) r ∪ Metric.ball (b : ℂ) r) := ⟨_, rfl⟩
  have hZc : IsCompact Z :=
    hZdef ▸ (hsegc.union hΓ.isCompact).diff (Metric.isOpen_ball.union Metric.isOpen_ball)
  have hZmem' : ∀ w, w ∈ Z ↔ (w ∈ segment ℝ (a : ℂ) b ∨ w ∈ Γ) ∧
      w ∉ Metric.ball (a : ℂ) r ∪ Metric.ball (b : ℂ) r := fun w => by
    rw [hZdef, mem_sdiff, mem_union]
  have hZin : Z ⊆ inside J := by
    intro w hwZ
    obtain ⟨hw, hwball⟩ := (hZmem' w).1 hwZ
    have hwa : w ≠ a := fun h => hwball (Or.inl (h ▸ Metric.mem_ball_self hr))
    have hwb : w ≠ b := fun h => hwball (Or.inr (h ▸ Metric.mem_ball_self hr))
    rcases hw with hw | hw
    · rcases hsegJ hw with h | h
      · exact h
      · have : w ∈ J ∩ {z | z.im = 0} := ⟨h, hseg_real w hw⟩
        rw [hJline] at this
        rcases this with h' | h'
        · exact absurd h' hwa
        · exact absurd h' hwb
    · rcases hΓin hw with h | h | h
      · exact h
      · exact absurd h hwa
      · exact absurd h hwb
  have hZT : Z ⊆ φ.target := hZin.trans ((inside_subset_cell J).trans hcellT)
  have hZcl : IsClosed (φ.symm '' Z) :=
    (hZc.image_of_continuousOn (φ.symm.continuousOn.mono hZT)).isClosed
  have hZmem : ∀ x, x ∈ φ.symm '' Z ↔ x ∈ φ.source ∧ φ x ∈ Z := fun x =>
    mem_symm_image_iff φ hZT
  have hΓ_seg : ∀ w ∈ Γ, w ∈ Metric.ball (a : ℂ) r ∪ Metric.ball (b : ℂ) r →
      w ∈ segment ℝ (a : ℂ) b := by
    intro w hw hball
    refine hreal_seg w ?_ (hΓcell hw)
    rcases hball with h | h
    · have : w ∈ Γ ∩ Metric.ball (a : ℂ) r := ⟨hw, h⟩
      rw [hΓa] at this
      exact this.1.1
    · have : w ∈ Γ ∩ Metric.ball (b : ℂ) r := ⟨hw, h⟩
      rw [hΓb] at this
      exact this.1.1
  have hseg_Γ : ∀ w ∈ segment ℝ (a : ℂ) b, w ∈ Metric.ball (a : ℂ) r ∪ Metric.ball (b : ℂ) r →
      w ∈ Γ := by
    intro w hw hball
    rw [segment_ofReal_eq hab.le] at hw
    rcases hball with h | h
    · have : w ∈ {z | z.im = 0 ∧ a ≤ z.re} ∩ Metric.ball (a : ℂ) r := ⟨⟨hw.1, hw.2.1⟩, h⟩
      rw [← hΓa] at this
      exact this.1
    · have : w ∈ {z | z.im = 0 ∧ z.re ≤ b} ∩ Metric.ball (b : ℂ) r := ⟨⟨hw.1, hw.2.2⟩, h⟩
      rw [← hΓb] at this
      exact this.1
  have heq : K ∩ (φ.symm '' Z)ᶜ = K' ∩ (φ.symm '' Z)ᶜ := by
    ext x
    constructor
    · rintro ⟨hxK, hxZ⟩
      refine ⟨(hK'mem x).2 ?_, hxZ⟩
      by_cases hxB : x ∈ B
      · right
        obtain ⟨hxs, hxc⟩ := (hBmem x).1 hxB
        have hxseg : φ x ∈ segment ℝ (a : ℂ) b := hreal_seg _ ((hφK x hxs).1 hxK) hxc
        have hball : φ x ∈ Metric.ball (a : ℂ) r ∪ Metric.ball (b : ℂ) r := by
          by_contra hnb
          exact hxZ ((hZmem x).2 ⟨hxs, (hZmem' _).2 ⟨Or.inl hxseg, hnb⟩⟩)
        exact ⟨hxs, hseg_Γ _ hxseg hball⟩
      · exact Or.inl ⟨hxK, hxB⟩
    · rintro ⟨hx, hxZ⟩
      refine ⟨?_, hxZ⟩
      rcases (hK'mem x).1 hx with h | ⟨hxs, hxΓ⟩
      · exact h.1
      · have hball : φ x ∈ Metric.ball (a : ℂ) r ∪ Metric.ball (b : ℂ) r := by
          by_contra hnb
          exact hxZ ((hZmem x).2 ⟨hxs, (hZmem' _).2 ⟨Or.inr hxΓ, hnb⟩⟩)
        exact hγK ((hγmem x hxs).2 (hΓ_seg _ hxΓ hball))
  -- the crosscut move
  have hmove : IsCrosscutMove M B C K K' := by
    refine ⟨hdisk, hBchart, hBM, ⟨(φ.symm '' Z)ᶜ, hZcl.isOpen_compl, ?_, heq⟩,
      ⟨c, d, hγ.ne, hKC, hKB ▸ hγ, ?_⟩, ⟨fun p hp _ => hKCcross p hp, fun p hp hpM => ?_⟩⟩
    · rintro x (hx | hx) hxZ
      · obtain ⟨-, hxz⟩ := (hZmem x).1 hxZ
        exact (disjoint_inside J).le_bot ⟨hZin hxz, ((hCmem x).1 hx).2⟩
      · obtain ⟨hxs, hxz⟩ := (hZmem x).1 hxZ
        exact hx ((hBmem x).2 ⟨hxs, inside_subset_cell J (hZin hxz)⟩)
    · rw [hK'B]
      have := hΓ.image (φ.symm.continuousOn.mono hΓT) (φ.symm.injOn.mono hΓT)
      rwa [← hφc, ← hφd, φ.left_inv hcφ, φ.left_inv hdφ] at this
    · exact absurd hpM (hVnM p (hBV (hCB hp.2)))
  have hCdiag : IsSimpleDiagram M C := hD0d hdisk hBchart hBM
  have hK'diag : IsSimpleDiagram M K' := hD0e hmove hK
  -- crossings inside the disc, read in the chart
  have hin_open : IsOpen (φ.source ∩ φ ⁻¹' inside J) := φ.isOpen_inter_preimage hJ.isOpen_inside
  have hK'in : ∀ y ∈ φ.source, y ∈ φ.source ∩ φ ⁻¹' inside J → (y ∈ K' ↔ φ y ∈ Γ) := by
    intro y hy hyW
    rw [hK'mem y]
    constructor
    · rintro (h | h)
      · exact absurd ((hBmem y).2 ⟨hy, inside_subset_cell J hyW.2⟩) h.2
      · exact h.2
    · exact fun h => Or.inr ⟨hy, h⟩
  have hcross_in : ∀ (X : ↥Xs) (x : S), x ∈ φ.source → φ x ∈ inside J →
      CrossesAt Γ (A X) (φ x) → CrossesAt K' X.1 x := fun X x hxs hxin hcr =>
    CrossesAt.of_openPartialHomeomorph φ hin_open hK'in
      (fun y hy hyW => hXmem X y hy (inside_subset_cell J hyW.2)) hxs ⟨hxs, hxin⟩ hcr
  refine ⟨B, C, K', hmove, hBV, hKB, hKC, fun X hX => ?_, fun X hX => ?_, fun X hX x hx hxO => ?_,
    ?_, ?_⟩
  · -- the members of `Ps` against the boundary circle
    refine inGeneralPosition_of_forall_isGeneralAt (hXss X (hPs hX)).1 hCdiag.1 fun x hxX => ?_
    by_cases hxC : x ∈ C
    · obtain ⟨hxs, hxJ⟩ := (hCmem x).1 hxC
      have hxA := (hXmem ⟨X, hPs hX⟩ x hxs (subset_cell J hxJ)).1 hxX
      have hcr := ((hJP ⟨X, hPs hX⟩ hX).2 (φ x) ⟨hxJ, hxA⟩).symm
      have hcr' : CrossesAt X C x :=
        CrossesAt.of_openPartialHomeomorph φ (φ.isOpen_inter_preimage hV₂o)
          (fun y hy hyW => by rw [hAmem ⟨X, hPs hX⟩ (φ y) hyW.2, φ.left_inv hy])
          (fun y hy _ => by
            rw [hCmem y]
            exact ⟨fun h => h.2, fun h => ⟨hy, h⟩⟩)
          hxs ⟨hxs, hcell (subset_cell J hxJ)⟩ hcr
      exact Or.inr (Or.inl ⟨hVnM x (hφV hxs), hcr'⟩)
    · exact Or.inl hxC
  · -- the new diagram against the members of `Ps`
    refine inGeneralPosition_of_forall_isGeneralAt hK'diag.1 (hXss X (hPs hX)).1 fun x hxK' => ?_
    by_cases hxX : x ∈ X
    · by_cases hxin : x ∈ φ.source ∧ φ x ∈ inside J
      · have hxΓ : φ x ∈ Γ := (hK'in x hxin.1 hxin).1 hxK'
        have hxA := (hXmem ⟨X, hPs hX⟩ x hxin.1 (inside_subset_cell J hxin.2)).1 hxX
        exact Or.inr (Or.inl ⟨hVnM x (hφV hxin.1), hcross_in ⟨X, hPs hX⟩ x hxin.1 hxin.2
          (hΓP ⟨X, hPs hX⟩ hX (φ x) ⟨hxΓ, hxA⟩)⟩)
      · have hxU : x ∈ (φ.symm '' Z)ᶜ := fun hxZ =>
          hxin ⟨((hZmem x).1 hxZ).1, hZin ((hZmem x).1 hxZ).2⟩
        have hxK : x ∈ K := by
          have : x ∈ K' ∩ (φ.symm '' Z)ᶜ := ⟨hxK', hxU⟩
          rw [← heq] at this
          exact this.1
        exact ((hP X hX).isGeneralAt hxK).of_inter_eq_left hZcl.isOpen_compl hxU heq
    · exact Or.inl hxX
  · -- the new arc against all members, off `O`
    by_cases hxX : x ∈ X
    · have hxΓ' : x ∈ φ.symm '' Γ := by
        rw [← hK'B]
        exact hx
      obtain ⟨hxs, hxΓ⟩ := (hΓmem x).1 hxΓ'
      have hxA := (hXmem ⟨X, hX⟩ x hxs (hΓcell hxΓ)).1 hxX
      have hxO' : φ x ∉ φ '' (φ.source ∩ O) := by
        rintro ⟨y, ⟨hys, hyO⟩, hyx⟩
        exact hxO (φ.injOn hys hxs hyx ▸ hyO)
      have hxin : φ x ∈ inside J := by
        rcases hΓin hxΓ with h | h | h
        · exact h
        · exact absurd (h ▸ haO') hxO'
        · exact absurd (h ▸ hbO') hxO'
      exact Or.inr (Or.inl ⟨hVnM x (hφV hxs), hcross_in ⟨X, hX⟩ x hxs hxin
        (hΓO ⟨X, hX⟩ (φ x) ⟨hxΓ, hxA⟩ hxO')⟩)
    · exact Or.inl hxX
  · -- the new arc misses `F` off `O`
    rintro x ⟨hx, hxF⟩
    have hxΓ' : x ∈ φ.symm '' Γ := by
      rw [← hK'B]
      exact hx
    obtain ⟨hxs, hxΓ⟩ := (hΓmem x).1 hxΓ'
    obtain ⟨y, ⟨hys, hyO⟩, hyx⟩ := hΓF ⟨hxΓ, ⟨x, ⟨hxs, hxF⟩, rfl⟩⟩
    exact φ.injOn hys hxs hyx ▸ hyO
  · -- a clean point of the new arc
    have hs₀T : s₀ ∈ φ.target := hΓT hs₀.1
    have hss : φ.symm s₀ ∈ φ.source := φ.map_target hs₀T
    have hφs : φ (φ.symm s₀) = s₀ := φ.right_inv hs₀T
    have hsin : φ (φ.symm s₀) ∈ inside J := hφs.symm ▸ hs₀.2
    have hsΓ : φ (φ.symm s₀) ∈ Γ := hφs.symm ▸ hs₀.1
    refine ⟨φ.symm s₀, ⟨(hK'mem _).2 (Or.inr ⟨hss, hsΓ⟩),
      (hBmem _).2 ⟨hss, inside_subset_cell J hsin⟩, fun hC => ?_⟩, fun X hX hsX => ?_,
      fun hsF => ?_⟩
    · exact (disjoint_inside J).le_bot ⟨hsin, ((hCmem _).1 hC).2⟩
    · exact hs₀A ⟨X, hX⟩ (hφs ▸ (hXmem ⟨X, hX⟩ _ hss (inside_subset_cell J hsin)).1 hsX)
    · exact hs₀F ⟨φ.symm s₀, ⟨hss, hsF⟩, hφs⟩

/-- **The swap.**  Let `γ` be an arc of the simple diagram `K` inside an open set `V` without
marked points that lies in a planar chart, its end points `c`, `d` off the members of `Ps`, and
`O` an open set around `c` and `d`.  Then a crosscut move of `K` in a disc `B ⊆ V` with
`K ∩ B = γ`, whose boundary circle is in general position with the members of `Ps`, replaces `γ`
by an arc which is in general position with every member of `Xs` at its points outside `O`,
misses `F` outside `O`, and has a point off all members and off `F`; the new diagram is again in
general position with the members of `Ps`. -/
theorem exists_isCrosscutMove_isGeneralAt [T2Space S] {K : Set S}
    (hK : IsSimpleDiagram M K) {Xs Ps : Set (Set S)} (hXs : Xs.Finite)
    (hXss : ∀ X ∈ Xs, IsSimpleDiagram M X) (hPs : Ps ⊆ Xs)
    (hP : ∀ X ∈ Ps, InGeneralPosition M K X) {F V O γ : Set S} (hF : F.Finite) (hV : IsOpen V)
    (hVM : Disjoint V M) (hchart : ∃ e : OpenPartialHomeomorph S ℂ, V ⊆ e.source)
    {c d : S} (hγ : IsArc γ c d) (hγK : γ ⊆ K) (hγV : γ ⊆ V)
    (hc : ∀ X ∈ Ps, c ∉ X) (hd : ∀ X ∈ Ps, d ∉ X) (hO : IsOpen O) (hcO : c ∈ O) (hdO : d ∈ O) :
    ∃ B C K', IsCrosscutMove M B C K K' ∧ B ⊆ V ∧ K ∩ B = γ ∧ K ∩ C = {c, d} ∧
      (∀ X ∈ Ps, InGeneralPosition M X C) ∧ (∀ X ∈ Ps, InGeneralPosition M K' X) ∧
      (∀ X ∈ Xs, ∀ x ∈ K' ∩ B, x ∉ O → IsGeneralAt M K' X x) ∧ K' ∩ B ∩ F ⊆ O ∧
      ∃ s ∈ K' ∩ (B \ C), (∀ X ∈ Xs, s ∉ X) ∧ s ∉ F :=
  exists_isCrosscutMove_isGeneralAt_of exists_homeomorph_image_eq_segment
    exists_isJordanCurve_isArc_transverse_family IsDisk.isSimpleDiagram
    IsCrosscutMove.isSimpleDiagram hK hXs hXss hPs hP hF hV hVM hchart hγ hγK hγV hc hd hO hcO hdO

end Swap

end MarkedSurface
