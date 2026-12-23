/-
Presentations of a ribbon diagram by diagrams without annular ribbons.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.ErasureDiamond
import Canon.Lemmas.RibbonGraph.EvalLaws.InsertCouponExists

/-!
# Presentations of a diagram with closed ribbons

A diagram `W` without annular ribbons presents a diagram `D` when `D` is obtained from `W` by
erasing marks one after the other. Since a mark can be put through every interior point of
every ribbon inside every neighbourhood of the point, every diagram has a presentation, and a
quantity of the diagrams without annular ribbons that does not change when a mark is erased
has the same value on all presentations of one diagram.

* `RibbonGraphB.Diagram.Presents`: a diagram without annular ribbons presents a diagram.
* `RibbonGraphB.Diagram.exists_strand_notMem_of_erases`: along a chain of erasures, every
  annulus of the last diagram has a point off the coupons of the first and off a given finite
  set.
* `RibbonGraphB.Diagram.exists_presents_of_isClosed`: a presentation whose marks avoid a closed
  set that contains no annulus.
* `RibbonGraphB.Diagram.Presents.apply_eq`: independence of the presentation.
-/

open CategoryTheory MonoidalCategory Set Relation
open scoped Topology ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C}

/-- The points of an annulus are its points with parameters in `[0, 1]`. -/
theorem range_strand (D : Diagram A B) {r : Fin D.graph.ribbons}
    (hr : D.graph.annular r = true) : range (D.strand r) = D.strand r '' Icc 0 1 := by
  refine Subset.antisymm ?_ (image_subset_range _ _)
  rintro _ ⟨s, rfl⟩
  obtain ⟨n, hn⟩ := exists_fract_eq s
  exact ⟨s + n, ⟨hn.1, hn.2.le⟩, D.strand_add_intCast hr s n⟩

/-! ### The chords of the marks erased along a chain -/

/-- Along a chain of erasures from `W` to `Y`, the points of the ribbons of `Y` are points of
ribbons of `W` or points of the chords of the erased marks: finitely many pairwise disjoint
arcs without double points inside the coupons of `W`. -/
theorem exists_arcs_of_erases {K : Set (ℝ × ℝ × ℝ)} {W Y : Diagram A B}
    (h : ReflTransGen (ErasesIn K) W Y) :
    ∃ S : Set (Set (ℝ × ℝ × ℝ)), S.Finite ∧
      (∀ a ∈ S, ∃ c : ℝ → ℝ × ℝ × ℝ, ContinuousOn c (Icc 0 1) ∧ InjOn c (Icc 0 1) ∧
        a = c '' Icc 0 1) ∧
      (∀ a ∈ S, a ⊆ W.squares) ∧ S.PairwiseDisjoint id ∧
      (fun z => z.1) '' Y.figure.1 ⊆ (fun z => z.1) '' W.figure.1 ∪ ⋃₀ S := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact ⟨∅, finite_empty, by simp, by simp, by simp, subset_union_left⟩
  | @head W₀ W₁ hac _ ih =>
    obtain ⟨c, x₀, x₁, her, -⟩ := hac
    obtain ⟨S, hfin, harc, hsq, hdis, hsub⟩ := ih
    have hm₀ := her.mark.mem₀
    have hm₁ := her.mark.mem₁
    set a₀ : Set (ℝ × ℝ × ℝ) := (fun q => W₀.plaque c (chord x₀ x₁ q)) '' Icc 0 1 with ha₀
    have ha₀sq : a₀ ⊆ W₀.plaque c '' unitSquare := by
      rintro _ ⟨u, hu, rfl⟩
      exact ⟨_, Cut.chord_mem_unitSquare hm₀ hm₁ hu, rfl⟩
    refine ⟨insert a₀ S, hfin.insert _, ?_, ?_, ?_, ?_⟩
    · rintro a (rfl | ha)
      · refine ⟨fun q => W₀.plaque c (chord x₀ x₁ q),
          ((W₀.plaque_contDiff c).continuous.comp (continuous_chord x₀ x₁)).continuousOn, ?_, rfl⟩
        intro u hu u' hu' e
        exact chord_injective x₀ x₁ (W₀.plaque_injective c c _ _
          (Cut.chord_mem_unitSquare hm₀ hm₁ hu) (Cut.chord_mem_unitSquare hm₀ hm₁ hu') e).2
      · exact harc a ha
    · rintro a (rfl | ha)
      · exact ha₀sq.trans (subset_iUnion (fun c => W₀.plaque c '' unitSquare) c)
      · exact (hsq a ha).trans her.squares_subset
    · exact hdis.insert fun a ha _ => her.disjoint_squares.mono ha₀sq (hsq a ha)
    · refine hsub.trans ?_
      rw [sUnion_insert]
      refine union_subset (her.image_fst_subset.trans ?_)
        (subset_union_of_subset_right subset_union_right _)
      exact union_subset_union_right _ subset_union_left

/-- **Annuli are not covered by marks.** Along a chain of erasures from `W` to `Y`, every
annulus of `Y` has a point off the coupons of `W` and off a given finite set. -/
theorem exists_strand_notMem_of_erases {K : Set (ℝ × ℝ × ℝ)} {W Y : Diagram A B}
    (h : ReflTransGen (ErasesIn K) W Y) {F : Set (ℝ × ℝ × ℝ)} (hF : F.Finite)
    {ρ : Fin Y.graph.ribbons} (hρ : Y.graph.annular ρ = true) :
    ∃ s, Y.strand ρ s ∉ W.squares ∪ F := by
  by_contra hcon
  push Not at hcon
  obtain ⟨S, hfin, harc, hsq, hdis, hsub⟩ := exists_arcs_of_erases h
  -- the ends of the ribbons of `W`
  set E : Set (ℝ × ℝ × ℝ) :=
    range fun b : Fin W.graph.ribbons × Bool => W.strand b.1 (level b.2) with hE
  have hPfin : (E ∪ F).Finite := (finite_range _).union hF
  have hγ : Continuous (Y.strand ρ) := (Y.strand_contDiff ρ).continuous
  have hper := (Y.annular_periodic ρ hρ).1
  have hinj : ∀ s s', Y.strand ρ s = Y.strand ρ s' → ∃ n : ℤ, s' = s + n := fun s s' e =>
    Y.exists_int_of_strand_eq hρ e
  -- every point of the annulus is on a chord or is one of finitely many points
  have hpt : ∀ s, Y.strand ρ s ∈ ⋃₀ S ∪ (E ∪ F) := by
    intro s
    obtain ⟨n, hn⟩ := exists_fract_eq s
    have hmem : Y.strand ρ s ∈ (fun z => z.1) '' Y.figure.1 := by
      rw [← Y.strand_add_intCast hρ s n]
      exact ⟨_, Y.mem_figure_fst ρ ⟨hn.1, hn.2.le⟩ 0, rfl⟩
    rcases hsub hmem with h1 | h1
    · right
      obtain ⟨z, ⟨r, t, ht, a, -, b, -, c', rfl⟩, e⟩ := h1
      rcases hcon s with h2 | h2
      · left
        obtain ⟨c, q, hq, e'⟩ := mem_iUnion.1 h2
        obtain ⟨e₀, top, -, rfl, -⟩ := W.strand_plaque r c t q ht hq (e.trans e'.symm)
        exact ⟨(r, e₀), e⟩
      · exact Or.inr h2
    · exact Or.inl h1
  -- the chords and the remaining points, as a finite family of disjoint closed sets
  set S' : Set (Set (ℝ × ℝ × ℝ)) :=
    S ∪ (fun p => ({p} : Set (ℝ × ℝ × ℝ))) '' ((E ∪ F) \ ⋃₀ S) with hS'
  have hS'fin : S'.Finite := hfin.union ((hPfin.subset sdiff_subset).image _)
  have : Finite S' := hS'fin.to_subtype
  have hclosed : ∀ i : S', IsClosed (i : Set (ℝ × ℝ × ℝ)) := by
    rintro ⟨a, ha | ⟨p, -, rfl⟩⟩
    · obtain ⟨c, hc, -, rfl⟩ := harc a ha
      exact (isCompact_Icc.image_of_continuousOn hc).isClosed
    · exact isClosed_singleton
  have hdisj : ∀ i j : S', i ≠ j →
      Disjoint (i : Set (ℝ × ℝ × ℝ)) (j : Set (ℝ × ℝ × ℝ)) := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hij
    have hab : a ≠ b := fun e => hij (Subtype.ext e)
    rcases ha with ha | ⟨p, hp, rfl⟩ <;> rcases hb with hb | ⟨p', hp', rfl⟩
    · exact hdis ha hb hab
    · exact disjoint_singleton_right.2 fun hpa => hp'.2 ⟨a, ha, hpa⟩
    · exact disjoint_singleton_left.2 fun hpb => hp.2 ⟨b, hb, hpb⟩
    · exact disjoint_singleton.2 fun e => hab (by rw [e])
  have hsub' : range (Y.strand ρ) ⊆ ⋃ i : S', (i : Set (ℝ × ℝ × ℝ)) := by
    rintro _ ⟨s, rfl⟩
    by_cases hs : Y.strand ρ s ∈ ⋃₀ S
    · obtain ⟨a, ha, hpa⟩ := hs
      exact mem_iUnion.2 ⟨⟨a, Or.inl ha⟩, hpa⟩
    · have hp : Y.strand ρ s ∈ E ∪ F := (hpt s).resolve_left hs
      exact mem_iUnion.2 ⟨⟨{Y.strand ρ s}, Or.inr ⟨_, ⟨hp, hs⟩, rfl⟩⟩, rfl⟩
  obtain ⟨⟨a, ha⟩, hi⟩ := exists_range_subset_of_pairwise_disjoint hclosed hdisj hγ hsub'
  replace hi : range (Y.strand ρ) ⊆ a := hi
  rcases ha with ha | ⟨p, -, rfl⟩
  · obtain ⟨c, hc, hci, rfl⟩ := harc a ha
    exact not_range_subset_image_Icc hc hci hγ hper hinj hi
  · have h0 : Y.strand ρ 0 = p := hi (mem_range_self 0)
    have h1 : Y.strand ρ (1 / 2) = p := hi (mem_range_self _)
    obtain ⟨n, hn⟩ := hinj 0 (1 / 2) (h0.trans h1.symm)
    have h2 : (2 : ℝ) * n = 1 := by linarith
    have h3 : (2 * n : ℤ) = 1 := by exact_mod_cast h2
    omega

/-- The squares of the marks erased along a chain are squares of coupons of its first
diagram. -/
theorem erases_squares {K : Set (ℝ × ℝ × ℝ)} {W Y : Diagram A B}
    (h : ReflTransGen (ErasesIn K) W Y) : ReflTransGen (ErasesIn W.squares) W Y := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact ReflTransGen.refl
  | @head W₀ W₁ hac _ ih =>
    obtain ⟨c, x₀, x₁, her, -⟩ := hac
    exact ReflTransGen.head
      ⟨c, x₀, x₁, her, subset_iUnion (fun c => W₀.plaque c '' unitSquare) c⟩
      (ReflTransGen.mono (fun _ _ h => ErasesIn.mono her.squares_subset h) _ _ ih)

/-! ### The annuli of a diagram with a mark -/

namespace IsErasure

variable {W Y : Diagram A B} {c : Fin W.graph.coupons} {x₀ x₁ : ℝ}

/-- An annulus of a diagram with a mark is an annulus of the diagram without the mark, with the
same points, none of which is an interior point of the chord. -/
theorem exists_annular_range_eq (h : W.IsErasure c x₀ x₁ Y) {r : Fin W.graph.ribbons}
    (hr : W.graph.annular r = true) :
    ∃ r', Y.graph.annular r' = true ∧ range (W.strand r) = range (Y.strand r') ∧
      ∀ s, Y.strand r' s ∉ (fun q => W.plaque c (chord x₀ x₁ q)) '' Ioo 0 1 := by
  obtain ⟨r', hr', hsub⟩ := Y.exists_annular_of_points_subset W (image_mono h.figure_subset) hr
  have heq : range (W.strand r) = range (Y.strand r') := by
    refine range_eq_of_range_subset (W.strand_contDiff r).continuous (W.annular_periodic r hr).1
      (fun s s' e => W.exists_int_of_strand_eq hr e) (Y.strand_contDiff r').continuous
      (Y.annular_periodic r' hr').1 (fun s s' e => Y.exists_int_of_strand_eq hr' e) ?_
    rw [W.range_strand hr, Y.range_strand hr']
    exact hsub
  refine ⟨r', hr', heq, fun s hs => ?_⟩
  have h1 : Y.strand r' s ∈ range (W.strand r) := heq ▸ mem_range_self s
  rw [W.range_strand hr] at h1
  obtain ⟨t, ht, e⟩ := h1
  have h2 := W.mem_figure_fst r ht 0
  rw [h.ribbons] at h2
  refine h2.2 ?_
  show W.strand r t ∈ _
  rw [e]
  exact hs

/-- A mark on an annulus leaves fewer annuli. -/
theorem card_annular_lt (h : W.IsErasure c x₀ x₁ Y) {ρ : Fin Y.graph.ribbons}
    (hρ : Y.graph.annular ρ = true) {s : ℝ}
    (hs : Y.strand ρ s ∈ (fun q => W.plaque c (chord x₀ x₁ q)) '' Ioo 0 1) :
    Fintype.card {r : Fin W.graph.ribbons // W.graph.annular r = true} <
      Fintype.card {r : Fin Y.graph.ribbons // Y.graph.annular r = true} := by
  classical
  let f : {r : Fin W.graph.ribbons // W.graph.annular r = true} →
      {r : Fin Y.graph.ribbons // Y.graph.annular r = true} := fun r =>
    ⟨(h.exists_annular_range_eq r.2).choose, (h.exists_annular_range_eq r.2).choose_spec.1⟩
  have hf : ∀ r, range (W.strand r.1) = range (Y.strand (f r).1) := fun r =>
    (h.exists_annular_range_eq r.2).choose_spec.2.1
  have hf' : ∀ r s, Y.strand (f r).1 s ∉ (fun q => W.plaque c (chord x₀ x₁ q)) '' Ioo 0 1 :=
    fun r => (h.exists_annular_range_eq r.2).choose_spec.2.2
  have hinj : Function.Injective f := by
    intro r₁ r₂ e
    have h1 : W.strand r₁.1 0 ∈ range (W.strand r₂.1) := by
      rw [hf r₂, ← e, ← hf r₁]
      exact mem_range_self 0
    rw [W.range_strand r₂.2] at h1
    obtain ⟨t, ht, e'⟩ := h1
    exact Subtype.ext
      (W.strand_injective r₂.1 r₁.1 t 0 ht (left_mem_Icc.2 zero_le_one) e').1.symm
  refine Fintype.card_lt_of_injective_of_notMem f hinj (b := ⟨ρ, hρ⟩) ?_
  rintro ⟨r, hr⟩
  have hr' : (f r).1 = ρ := congrArg Subtype.val hr
  exact hf' r s (by rw [hr']; exact hs)

end IsErasure

/-! ### Presentations -/

/-- The diagram `W` presents the diagram `D`: it has no annular ribbon, and `D` is obtained from
it by erasing marks one after the other. -/
def Presents (W D : Diagram A B) : Prop :=
  (∀ r, W.graph.annular r = false) ∧ ReflTransGen (ErasesIn univ) W D

/-- A diagram without annular ribbons presents itself. -/
theorem Presents.refl {D : Diagram A B} (hD : ∀ r, D.graph.annular r = false) : D.Presents D :=
  ⟨hD, ReflTransGen.refl⟩

/-- A presentation of a diagram with a mark presents the diagram without the mark. -/
theorem Presents.of_isErasure {W Y' Y : Diagram A B} (h : W.Presents Y')
    {c : Fin Y'.graph.coupons} {x₀ x₁ : ℝ} (her : Y'.IsErasure c x₀ x₁ Y) : W.Presents Y :=
  ⟨h.1, h.2.tail ⟨c, x₀, x₁, her, subset_univ _⟩⟩

/-- The erasure of a mark determines the diagram without the mark up to its figure. -/
theorem IsErasure.of_figure_eq {W Y Y' : Diagram A B} {c : Fin W.graph.coupons} {x₀ x₁ : ℝ}
    (h : W.IsErasure c x₀ x₁ Y) (hfig : Y'.figure = Y.figure) : W.IsErasure c x₀ x₁ Y' where
  mark := h.mark
  coupons := by rw [hfig]; exact h.coupons
  ribbons := by rw [hfig]; exact h.ribbons
  chord_mem := by rw [hfig]; exact h.chord_mem
  front := by rw [hfig]; exact h.front

/-- A presentation of a diagram presents every diagram with the same figure, unless no mark is
erased. -/
theorem Presents.of_figure_eq {W D D' : Diagram A B} (h : W.Presents D)
    (hfig : D'.figure = D.figure) : D = W ∨ W.Presents D' := by
  rcases ReflTransGen.cases_tail h.2 with h1 | ⟨Z, hZ, c, x₀, x₁, her, -⟩
  · exact Or.inl h1
  · exact Or.inr ⟨h.1, hZ.tail ⟨c, x₀, x₁, her.of_figure_eq hfig, subset_univ _⟩⟩

/-- A quantity that does not change when a mark is erased between diagrams without annular
ribbons has the same value on two such diagrams from which one diagram is obtained by erasing
marks inside two disjoint sets. -/
theorem apply_eq_of_erases_of_disjoint {X : Type*} {val : Diagram A B → X}
    (hval : ∀ W Y : Diagram A B, ErasesIn univ W Y → (∀ r, W.graph.annular r = false) →
      (∀ r, Y.graph.annular r = false) → val W = val Y)
    {K K' : Set (ℝ × ℝ × ℝ)} (hKK' : Disjoint K K') {W W' D : Diagram A B}
    (hW : ∀ r, W.graph.annular r = false) (hW' : ∀ r, W'.graph.annular r = false)
    (h : ReflTransGen (ErasesIn K) W D) (h' : ReflTransGen (ErasesIn K') W' D) :
    val W = val W' := by
  obtain ⟨Z, hZW, hZW'⟩ := exists_lift_of_square_chain
    (fun w y y' hR hS => exists_erasesIn_of_disjoint hKK' hR hS) h h'
  exact (eq_of_erases hval hZW hW).symm.trans (eq_of_erases hval hZW' hW')

/-- **Marks off a closed set.** If no annulus of the diagram `D` lies in the closed set `K`, then
`D` is obtained from a diagram without annular ribbons by erasing marks whose squares lie in a
closed set disjoint from `K`. -/
theorem exists_presents_of_isClosed (D : Diagram A B) {K : Set (ℝ × ℝ × ℝ)} (hK : IsClosed K)
    (hD : ∀ r, D.graph.annular r = true → ∃ s, D.strand r s ∉ K) :
    ∃ (W : Diagram A B) (K₁ : Set (ℝ × ℝ × ℝ)), IsClosed K₁ ∧ Disjoint K₁ K ∧
      (∀ r, W.graph.annular r = false) ∧ ReflTransGen (ErasesIn K₁) W D := by
  induction hn : Fintype.card {r : Fin D.graph.ribbons // D.graph.annular r = true}
    using Nat.strong_induction_on generalizing D K with
  | _ n ih =>
    by_cases hann : ∀ r, D.graph.annular r = false
    · exact ⟨D, ∅, isClosed_empty, empty_disjoint K, hann, ReflTransGen.refl⟩
    push Not at hann
    obtain ⟨ρ, hρ'⟩ := hann
    have hρ : D.graph.annular ρ = true := by simpa using hρ'
    -- a point of the annulus off `K`, with its parameter inside `(0, 1)`
    obtain ⟨s₀, hs₀, hp⟩ : ∃ s₀ ∈ Ioo (0 : ℝ) 1, D.strand ρ s₀ ∉ K := by
      obtain ⟨s, hs⟩ := hD ρ hρ
      obtain ⟨n, hn'⟩ := exists_fract_eq s
      have hs' : D.strand ρ (s + n) ∉ K := by rwa [D.strand_add_intCast hρ]
      have hopen : ∀ᶠ t in 𝓝 (s + n), D.strand ρ t ∉ K :=
        (D.strand_contDiff ρ).continuous.continuousAt.eventually
          (hK.isOpen_compl.mem_nhds hs')
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hopen
      have h1 : 0 < min (ε / 2) ((1 - (s + n)) / 2) := lt_min (by linarith) (by linarith [hn'.2])
      have h2 := min_le_left (ε / 2) ((1 - (s + n)) / 2)
      have h3 := min_le_right (ε / 2) ((1 - (s + n)) / 2)
      refine ⟨s + n + min (ε / 2) ((1 - (s + n)) / 2), ⟨by linarith [hn'.1], by linarith⟩,
        hball ?_⟩
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos h1]
      linarith
    -- points of the other annuli off `K`
    choose! σ hσ using hD
    set Q : Set (ℝ × ℝ × ℝ) :=
      (fun r => D.strand r (σ r)) '' {r | D.graph.annular r = true ∧ r ≠ ρ} with hQ
    have hQfin : Q.Finite := (Set.toFinite _).image _
    have hpQ : D.strand ρ s₀ ∉ Q := by
      rintro ⟨r, ⟨hr, hrρ⟩, e⟩
      obtain ⟨n, hn'⟩ := exists_fract_eq (σ r)
      replace e : D.strand r (σ r) = D.strand ρ s₀ := e
      rw [← D.strand_add_intCast hr (σ r) n] at e
      exact hrρ (D.strand_injective r ρ _ _ ⟨hn'.1, hn'.2.le⟩ ⟨hs₀.1.le, hs₀.2.le⟩ e).1
    have hKQ : IsClosed (K ∪ Q) := hK.union hQfin.isClosed
    have hpKQ : D.strand ρ s₀ ∈ (K ∪ Q)ᶜ := fun h => h.elim hp hpQ
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.nhds_basis_closedBall.mem_iff.1 (hKQ.isOpen_compl.mem_nhds hpKQ)
    obtain ⟨D', d, x₀, x₁, her, hsq, hmem⟩ :=
      D.exists_isErasure_of_mem_nhds ρ hs₀ (Metric.closedBall_mem_nhds _ hδ)
    have hcard := her.card_annular_lt hρ hmem
    have hK' : IsClosed (K ∪ Metric.closedBall (D.strand ρ s₀) δ) :=
      hK.union Metric.isClosed_closedBall
    obtain ⟨W, K₁, hK₁, hdis, hW, hchain⟩ := ih _ (hn ▸ hcard) D' hK' (by
      -- every annulus of `D'` has a point off `K` and off the ball
      intro r hr
      obtain ⟨r', hr', heq, hoff⟩ := her.exists_annular_range_eq hr
      have hr'ρ : r' ≠ ρ := by
        rintro rfl
        exact hoff s₀ hmem
      have h1 : D.strand r' (σ r') ∈ range (D'.strand r) := heq ▸ mem_range_self _
      obtain ⟨s, hs⟩ := h1
      refine ⟨s, ?_⟩
      rw [hs]
      rintro (h2 | h2)
      · exact hσ r' hr' h2
      · exact hball h2 (Or.inr ⟨r', ⟨hr', hr'ρ⟩, rfl⟩)) rfl
    refine ⟨W, K₁ ∪ Metric.closedBall (D.strand ρ s₀) δ, hK₁.union Metric.isClosed_closedBall,
      ?_, hW, ?_⟩
    · rw [disjoint_union_left]
      refine ⟨hdis.mono_right subset_union_left, ?_⟩
      rw [Set.disjoint_left]
      intro p hp1 hp2
      exact hball hp1 (Or.inl hp2)
    · exact (ReflTransGen.mono (fun _ _ h => ErasesIn.mono subset_union_left h) _ _ hchain).tail
        ⟨d, x₀, x₁, her, hsq.trans subset_union_right⟩

/-- Every diagram has a presentation. -/
theorem exists_presents (D : Diagram A B) : ∃ W : Diagram A B, W.Presents D := by
  obtain ⟨W, K₁, -, -, hW, hch⟩ := D.exists_presents_of_isClosed isClosed_empty
    (fun r _ => ⟨0, notMem_empty _⟩)
  exact ⟨W, hW, ReflTransGen.mono (fun _ _ h => ErasesIn.mono (subset_univ _) h) _ _ hch⟩

/-- **Independence of the presentation.** A quantity of diagrams that does not change when a
mark is erased between diagrams without annular ribbons has the same value on any two
presentations of one diagram. -/
theorem Presents.apply_eq {X : Type*} {val : Diagram A B → X}
    (hval : ∀ W Y : Diagram A B, ErasesIn univ W Y → (∀ r, W.graph.annular r = false) →
      (∀ r, Y.graph.annular r = false) → val W = val Y)
    {W W' D : Diagram A B} (h : W.Presents D) (h' : W'.Presents D) : val W = val W' := by
  obtain ⟨hW, hch⟩ := h
  obtain ⟨hW', hch'⟩ := h'
  -- points of the annuli of `D` off the coupons of `W'`
  have h1 : ∀ r, D.graph.annular r = true → ∃ s, D.strand r s ∉ W'.squares := by
    intro r hr
    obtain ⟨s, hs⟩ := exists_strand_notMem_of_erases hch' finite_empty hr
    exact ⟨s, fun h => hs (Or.inl h)⟩
  choose! σ hσ using h1
  set F : Set (ℝ × ℝ × ℝ) := range fun r => D.strand r (σ r) with hF
  have hFfin : F.Finite := finite_range _
  -- the marks of a first presentation, off the coupons of `W` and off these points
  obtain ⟨Y₁, K₁, hK₁, hd₁, hY₁, hc₁⟩ := D.exists_presents_of_isClosed
    (W.isClosed_squares.union hFfin.isClosed)
    (fun r hr => exists_strand_notMem_of_erases hch hFfin hr)
  -- the marks of a second presentation, off the coupons of `W'` and off the first marks
  obtain ⟨Y₂, K₂, hK₂, hd₂, hY₂, hc₂⟩ := D.exists_presents_of_isClosed
    (W'.isClosed_squares.union hK₁) (fun r hr => ⟨σ r, by
      rintro (h2 | h2)
      · exact hσ r hr h2
      · exact Set.disjoint_left.1 hd₁ h2 (Or.inr (mem_range_self r))⟩)
  have e1 : val W = val Y₁ := apply_eq_of_erases_of_disjoint hval
    (hd₁.mono_right subset_union_left).symm hW hY₁ (erases_squares hch) hc₁
  have e2 : val W' = val Y₂ := apply_eq_of_erases_of_disjoint hval
    (hd₂.mono_right subset_union_left).symm hW' hY₂ (erases_squares hch') hc₂
  have e3 : val Y₁ = val Y₂ := apply_eq_of_erases_of_disjoint hval
    (hd₂.mono_right subset_union_right).symm hY₁ hY₂ hc₁ hc₂
  exact e1.trans (e3.trans e2.symm)

end Diagram

end RibbonGraphB

end
