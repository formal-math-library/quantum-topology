/-
Splitting a chain of erasures of marks of a stack or of a juxtaposition of ribbon diagrams
along the middle plane.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.ErasureChain
import Canon.Lemmas.RibbonGraph.EvalLaws.ErasureStack
import Canon.Lemmas.RibbonGraph.EvalLaws.Presentation

/-!
# Marked stacks and juxtapositions

A stack of two ribbon diagrams is cut by the plane of height `1 / 2` into the two diagrams, and
a juxtaposition by the plane of second coordinate `1 / 2`. A diagram from which the stack is
obtained by erasing marks whose squares miss the plane is again a stack: each mark lies on one
side of the plane, so it is a mark of the lower or of the upper diagram.

## Main results

* `RibbonGraphB.Diagram.IsStack.exists_strand_ne`: an annular ribbon of a stack has a point off
  the middle plane.
* `RibbonGraphB.Diagram.IsStack.annular_eq_false_left`,
  `RibbonGraphB.Diagram.IsStack.annular_eq_false_right`: the two diagrams of a stack without
  annular ribbons have no annular ribbon.
* `RibbonGraphB.Diagram.IsStack.exists_isStack_of_erases`: a chain of erasures of marks off the
  middle plane that ends at a stack starts at a stack of two diagrams with chains of erasures
  to the two diagrams.
* `RibbonGraphB.Diagram.IsTensor.strand_ne`, `RibbonGraphB.Diagram.IsTensor.annular_eq_false_left`,
  `RibbonGraphB.Diagram.IsTensor.annular_eq_false_right`,
  `RibbonGraphB.Diagram.IsTensor.exists_isTensor_of_erases`: the same for juxtapositions, where
  no point of a ribbon lies on the middle plane.
* `RibbonGraphB.Diagram.IsTensor.lt_or_gt_of_annular`,
  `RibbonGraphB.Diagram.IsTensor.annular_eq_false`: an annular ribbon of a juxtaposition lies
  in one half and comes from an annular ribbon of the diagram of that half.
* `RibbonGraphB.Diagram.IsTensor.exists_isTensor_of_erases_left`,
  `RibbonGraphB.Diagram.IsTensor.exists_isTensor_of_erases_right`: chains of erasures of marks
  on one side of the middle plane change one of the two diagrams only.
* `RibbonGraphB.Diagram.IsStack.exists_presents`, `RibbonGraphB.Diagram.IsTensor.exists_presents`,
  `RibbonGraphB.Diagram.IsTensor.exists_presents_right`: a stack or a juxtaposition is presented
  by a stack or a juxtaposition of presentations of the two diagrams.
-/

open CategoryTheory MonoidalCategory Set Relation
open scoped Topology ContDiff

universe v u

namespace RibbonGraphB

/-- A continuous real function on a preconnected set that does not take the value `a` is
everywhere smaller than `a` or everywhere larger. -/
theorem forall_lt_or_forall_gt_of_isPreconnected {α : Type*} [TopologicalSpace α] {s : Set α}
    (hs : IsPreconnected s) {g : α → ℝ} (hg : ContinuousOn g s) {a : ℝ}
    (h : ∀ x ∈ s, g x ≠ a) : (∀ x ∈ s, g x < a) ∨ ∀ x ∈ s, a < g x := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨x, hx, hxa⟩, y, hy, hya⟩ := hcon
  obtain ⟨z, hz, hza⟩ := hs.intermediate_value hy hx hg ⟨hya, hxa⟩
  exact h z hz hza

/-- The closed unit square is preconnected. -/
theorem isPreconnected_unitSquare : IsPreconnected unitSquare :=
  ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)).isPreconnected

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B E A' B' : Boundary C}

/-- If an injective continuous map of space carries the ribbon points of a diagram `X` to
ribbon points of a diagram `W` without annular ribbons, then `X` has no annular ribbon. -/
theorem annular_eq_false_of_image_points_subset (W : Diagram A B) (X : Diagram A' B')
    {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hf : Continuous f) (hinj : Function.Injective f)
    (h : ∀ z ∈ X.figure.1, f z.1 ∈ (fun z => z.1) '' W.figure.1)
    (hW : ∀ r, W.graph.annular r = false) (r : Fin X.graph.ribbons) :
    X.graph.annular r = false := by
  by_contra hr
  have hr' : X.graph.annular r = true := by simpa using hr
  have hsub : range (f ∘ X.strand r) ⊆ ⋃ r', W.strand r' '' Icc 0 1 := by
    rintro _ ⟨s, rfl⟩
    rw [← image_fst_figure]
    have e1 : Int.fract s = s + ((-⌊s⌋ : ℤ) : ℝ) := by
      rw [Int.fract, Int.cast_neg]
      ring
    have e2 : X.strand r s = X.strand r (Int.fract s) := by
      rw [e1, X.strand_add_intCast hr']
    have h1 : X.strand r (Int.fract s) ∈ (fun z => z.1) '' X.figure.1 := by
      rw [image_fst_figure]
      exact mem_iUnion.2 ⟨r, Int.fract s, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, rfl⟩
    obtain ⟨z, hz, hzs⟩ := h1
    have hzs' : z.1 = X.strand r (Int.fract s) := hzs
    have h2 := h z hz
    rw [hzs', ← e2] at h2
    exact h2
  obtain ⟨r', hr'', -⟩ := W.exists_annular_of_range_subset
    (hf.comp (X.strand_contDiff r).continuous)
    (fun s => congrArg f ((X.annular_periodic r hr').1 s))
    (fun s s' e => X.exists_int_of_strand_eq hr' (hinj e)) hsub
  rw [hW r'] at hr''
  exact absurd hr'' (by simp)

/-- An annular ribbon is injective on the parameters of `[0, 1)`. -/
theorem injOn_strand_Ico (D : Diagram A B) (r : Fin D.graph.ribbons) :
    InjOn (D.strand r) (Ico 0 1) := by
  intro s hs s' hs' e
  rcases (D.strand_injective r r s s' (Ico_subset_Icc_self hs) (Ico_subset_Icc_self hs') e).2
    with h | ⟨-, h⟩
  · exact h
  · have : |s - s'| < 1 := by
      rw [abs_lt]
      exact ⟨by linarith [hs.1, hs'.2], by linarith [hs.2, hs'.1]⟩
    linarith

namespace IsStack

variable {F : Diagram A B} {G : Diagram B E} {H : Diagram A E}

/-- The ribbon points of the lower diagram of a stack, retracted to the lower half of the cube,
are ribbon points of the stack. -/
theorem squeeze_mem_left (hS : F.IsStack G H) {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ F.figure.1) : squeeze false z.1 ∈ (fun z => z.1) '' H.figure.1 := by
  rw [hS.1]
  exact ⟨_, Or.inl (mem_image_of_mem _ hz), rfl⟩

/-- The ribbon points of the upper diagram of a stack, retracted to the upper half of the cube,
are ribbon points of the stack. -/
theorem squeeze_mem_right (hS : F.IsStack G H)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ G.figure.1) :
    squeeze true z.1 ∈ (fun z => z.1) '' H.figure.1 := by
  rw [hS.1]
  exact ⟨_, Or.inr (mem_image_of_mem _ hz), rfl⟩

/-- The lower diagram of a stack without annular ribbons has no annular ribbon. -/
theorem annular_eq_false_left (hS : F.IsStack G H) (hH : ∀ r, H.graph.annular r = false)
    (r : Fin F.graph.ribbons) : F.graph.annular r = false :=
  H.annular_eq_false_of_image_points_subset F (contDiff_squeeze false).continuous
    (squeeze_injective false) (fun _ hz => hS.squeeze_mem_left hz) hH r

/-- The upper diagram of a stack without annular ribbons has no annular ribbon. -/
theorem annular_eq_false_right (hS : F.IsStack G H) (hH : ∀ r, H.graph.annular r = false)
    (r : Fin G.graph.ribbons) : G.graph.annular r = false :=
  H.annular_eq_false_of_image_points_subset G (contDiff_squeeze true).continuous
    (squeeze_injective true) (fun _ hz => hS.squeeze_mem_right hz) hH r

/-- A point of a ribbon of a stack at the height `1 / 2` is the image of an end of a ribbon of
the lower diagram or of the upper diagram. -/
theorem exists_level_of_height (hS : F.IsStack G H) {r : Fin H.graph.ribbons} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (h : (H.strand r s).2.2 = 1 / 2) :
    (∃ b : Fin F.graph.ribbons × Bool, H.strand r s = squeeze false (F.strand b.1 (level b.2))) ∨
      ∃ b : Fin G.graph.ribbons × Bool, H.strand r s = squeeze true (G.strand b.1 (level b.2)) := by
  have h1 : H.strand r s ∈ (fun z => z.1) '' H.figure.1 := by
    rw [image_fst_figure]
    exact mem_iUnion.2 ⟨r, s, hs, rfl⟩
  obtain ⟨z, hz, hzs⟩ := h1
  rw [hS.1] at hz
  rcases hz with ⟨z', hz', rfl⟩ | ⟨z', hz', rfl⟩
  · obtain ⟨r', s', hs', a, -, b, -, c, rfl⟩ := hz'
    have e : H.strand r s = squeeze false (F.strand r' s') := hzs.symm
    left
    by_cases hfree : ∀ e, F.graph.IsFree (r', e) → s' ≠ level e
    · exfalso
      have h2 := (F.strand_mem_openCube r' s' hs' hfree).2.2
      rw [e] at h
      simp only [squeeze, level, Bool.false_eq_true, if_false] at h
      linarith
    · push Not at hfree
      obtain ⟨e', -, rfl⟩ := hfree
      exact ⟨(r', e'), e⟩
  · obtain ⟨r', s', hs', a, -, b, -, c, rfl⟩ := hz'
    have e : H.strand r s = squeeze true (G.strand r' s') := hzs.symm
    right
    by_cases hfree : ∀ e, G.graph.IsFree (r', e) → s' ≠ level e
    · exfalso
      have h2 := (G.strand_mem_openCube r' s' hs' hfree).2.1
      rw [e] at h
      simp only [squeeze, level, if_true] at h
      linarith
    · push Not at hfree
      obtain ⟨e', -, rfl⟩ := hfree
      exact ⟨(r', e'), e⟩

/-- Every ribbon of a stack has a point off the plane of height `1 / 2`, with a parameter in
`[0, 1)`: only finitely many points of the ribbons of a stack lie on that plane, the images of
the ends of the ribbons of the two diagrams. -/
theorem exists_strand_ne (hS : F.IsStack G H) (r : Fin H.graph.ribbons) :
    ∃ s ∈ Ico (0 : ℝ) 1, (H.strand r s).2.2 ≠ 1 / 2 := by
  by_contra hne
  push Not at hne
  have hsub : H.strand r '' Ico 0 1 ⊆
      range (fun b : Fin F.graph.ribbons × Bool => squeeze false (F.strand b.1 (level b.2))) ∪
        range (fun b : Fin G.graph.ribbons × Bool => squeeze true (G.strand b.1 (level b.2))) := by
    rintro _ ⟨s, hs, rfl⟩
    rcases hS.exists_level_of_height (Ico_subset_Icc_self hs) (hne s hs) with ⟨b, hb⟩ | ⟨b, hb⟩
    · exact Or.inl ⟨b, hb.symm⟩
    · exact Or.inr ⟨b, hb.symm⟩
  have hfin : (H.strand r '' Ico 0 1).Finite :=
    ((finite_range _).union (finite_range _)).subset hsub
  exact ((Ico_infinite (zero_lt_one' ℝ)).image (H.injOn_strand_Ico r)) hfin

/-- A chain of erasures of marks that ends at a stack of `F` and `G`, all of whose marks have
their squares off the plane of height `1 / 2`, starts at a stack of two diagrams from which `F`
and `G` are obtained by chains of erasures of marks: each mark of the chain lies below the
plane, and is a mark of the lower diagram, or above it, and is a mark of the upper diagram. -/
theorem exists_isStack_of_erases (hS : F.IsStack G H) {K : Set (ℝ × ℝ × ℝ)}
    (hK : ∀ p ∈ K, p.2.2 ≠ 1 / 2) {W : Diagram A E} (h : ReflTransGen (ErasesIn K) W H) :
    ∃ (F' : Diagram A B) (G' : Diagram B E), F'.IsStack G' W ∧
      ReflTransGen (ErasesIn univ) F' F ∧ ReflTransGen (ErasesIn univ) G' G := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact ⟨F, G, hS, ReflTransGen.refl, ReflTransGen.refl⟩
  | head hac _ ih =>
    obtain ⟨F₁, G₁, hS₁, hF₁, hG₁⟩ := ih
    obtain ⟨c, x₀, x₁, hE, hsub⟩ := hac
    rcases forall_lt_or_forall_gt_of_isPreconnected isPreconnected_unitSquare
      (g := fun q => (_ : Diagram A E).plaque c q |>.2.2)
      ((continuous_snd.comp (continuous_snd.comp
        (Diagram.plaque_contDiff _ c).continuous)).continuousOn)
      (fun q hq => hK _ (hsub (mem_image_of_mem _ hq))) with hlow | hup
    · obtain ⟨F', c', hF', hS'⟩ := hS₁.exists_isErasure_lower hE hlow
      exact ⟨F', G₁, hS', ReflTransGen.head ⟨c', x₀, x₁, hF', subset_univ _⟩ hF₁, hG₁⟩
    · obtain ⟨G', c', hG', hS'⟩ := hS₁.exists_isErasure_upper hE hup
      exact ⟨F₁, G', hS', hF₁, ReflTransGen.head ⟨c', x₀, x₁, hG', subset_univ _⟩ hG₁⟩

end IsStack

namespace IsTensor

variable {F : Diagram A B} {G : Diagram A' B'} {H : Diagram (A.tensor A') (B.tensor B')}

/-- The ribbon points of the first diagram of a juxtaposition, moved into the half
`y < 1 / 2`, are ribbon points of the juxtaposition. -/
theorem tube_mem_left (hT : F.IsTensor G H)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ F.figure.1) :
    Block.tube (fun _ => Block.lHalf) z.1 ∈ (fun z => z.1) '' H.figure.1 := by
  rw [congrArg Prod.fst hT]
  exact ⟨_, Or.inl (mem_image_of_mem _ hz), rfl⟩

/-- The ribbon points of the second diagram of a juxtaposition, moved into the half
`y > 1 / 2`, are ribbon points of the juxtaposition. -/
theorem tube_mem_right (hT : F.IsTensor G H)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ G.figure.1) :
    Block.tube (fun _ => Block.rHalf) z.1 ∈ (fun z => z.1) '' H.figure.1 := by
  rw [congrArg Prod.fst hT]
  exact ⟨_, Or.inr (mem_image_of_mem _ hz), rfl⟩

/-- The first diagram of a juxtaposition without annular ribbons has no annular ribbon. -/
theorem annular_eq_false_left (hT : F.IsTensor G H) (hH : ∀ r, H.graph.annular r = false)
    (r : Fin F.graph.ribbons) : F.graph.annular r = false :=
  H.annular_eq_false_of_image_points_subset F (Block.contDiff_tube_const _).continuous
    (Block.tube_const_injective (by simp [Block.lHalf])) (fun _ hz => hT.tube_mem_left hz) hH r

/-- The second diagram of a juxtaposition without annular ribbons has no annular ribbon. -/
theorem annular_eq_false_right (hT : F.IsTensor G H) (hH : ∀ r, H.graph.annular r = false)
    (r : Fin G.graph.ribbons) : G.graph.annular r = false :=
  H.annular_eq_false_of_image_points_subset G (Block.contDiff_tube_const _).continuous
    (Block.tube_const_injective (by simp [Block.rHalf])) (fun _ hz => hT.tube_mem_right hz) hH r

/-- The second coordinate of a point moved into the half `y < 1 / 2`. -/
theorem _root_.RibbonGraphB.Block.tube_lHalf_snd_fst (p : ℝ × ℝ × ℝ) :
    (Block.tube (fun _ => Block.lHalf) p).2.1 = p.2.1 / 2 := by
  simp only [Block.tube, Block.lHalf, Block.app_rect]
  ring

/-- The second coordinate of a point moved into the half `y > 1 / 2`. -/
theorem _root_.RibbonGraphB.Block.tube_rHalf_snd_fst (p : ℝ × ℝ × ℝ) :
    (Block.tube (fun _ => Block.rHalf) p).2.1 = (1 + p.2.1) / 2 := by
  simp only [Block.tube, Block.rHalf, Block.app_rect]
  ring

/-- No point of a ribbon of a juxtaposition lies on the plane of second coordinate `1 / 2`. -/
theorem strand_ne (hT : F.IsTensor G H) (r : Fin H.graph.ribbons) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : (H.strand r s).2.1 ≠ 1 / 2 := by
  have h1 : H.strand r s ∈ (fun z => z.1) '' H.figure.1 := by
    rw [image_fst_figure]
    exact mem_iUnion.2 ⟨r, s, hs, rfl⟩
  obtain ⟨z, hz, hzs⟩ := h1
  have hzs' : z.1 = H.strand r s := hzs
  rw [congrArg Prod.fst hT] at hz
  rcases hz with ⟨z', hz', rfl⟩ | ⟨z', hz', rfl⟩
  · have h2 := (F.mem_openSquare_and_mem_Icc_of_mem_support
      (F.fst_mem_support_of_mem_figure hz')).1.2.2
    rw [← hzs']
    show (Block.tube (fun _ => Block.lHalf) z'.1).2.1 ≠ 1 / 2
    rw [Block.tube_lHalf_snd_fst]
    simp only at h2
    intro h3
    linarith
  · have h2 := (G.mem_openSquare_and_mem_Icc_of_mem_support
      (G.fst_mem_support_of_mem_figure hz')).1.2.1
    rw [← hzs']
    show (Block.tube (fun _ => Block.rHalf) z'.1).2.1 ≠ 1 / 2
    rw [Block.tube_rHalf_snd_fst]
    simp only at h2
    intro h3
    linarith

/-- An annular ribbon of a juxtaposition lies in one of the two halves, and the diagram of
that half has an annular ribbon. -/
theorem lt_or_gt_of_annular (hT : F.IsTensor G H) {r : Fin H.graph.ribbons}
    (hr : H.graph.annular r = true) :
    ((∀ s, (H.strand r s).2.1 < 1 / 2) ∧ ∃ r', F.graph.annular r' = true) ∨
      ((∀ s, 1 / 2 < (H.strand r s).2.1) ∧ ∃ r', G.graph.annular r' = true) := by
  have hfract : ∀ s, H.strand r s = H.strand r (Int.fract s) := by
    intro s
    have e1 : Int.fract s = s + ((-⌊s⌋ : ℤ) : ℝ) := by
      rw [Int.fract, Int.cast_neg]
      ring
    rw [e1, H.strand_add_intCast hr]
  have hIcc : ∀ s, Int.fract s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
  have hne : ∀ s ∈ (univ : Set ℝ), (H.strand r s).2.1 ≠ 1 / 2 := by
    intro s _
    rw [hfract s]
    exact hT.strand_ne r (hIcc s)
  have hmem : ∀ s, H.strand r s ∈ (fun z => z.1) '' H.figure.1 := by
    intro s
    rw [hfract s, image_fst_figure]
    exact mem_iUnion.2 ⟨r, Int.fract s, hIcc s, rfl⟩
  have hcont : Continuous (H.strand r) := (H.strand_contDiff r).continuous
  have hl : (0 : ℝ) < Block.lHalf.det := by simp [Block.lHalf]
  have hrd : (0 : ℝ) < Block.rHalf.det := by simp [Block.rHalf]
  rcases forall_lt_or_forall_gt_of_isPreconnected isPreconnected_univ
    (g := fun s => (H.strand r s).2.1)
    ((continuous_fst.comp (continuous_snd.comp hcont)).continuousOn) hne with hlt | hgt
  · refine Or.inl ⟨fun s => hlt s (mem_univ s), ?_⟩
    have hsub : range (Block.tube (fun _ => Block.lHalf.inv) ∘ H.strand r) ⊆
        ⋃ r', F.strand r' '' Icc 0 1 := by
      rintro _ ⟨s, rfl⟩
      rw [← image_fst_figure]
      obtain ⟨z, hz, hzs⟩ := hmem s
      have hzs' : z.1 = H.strand r s := hzs
      rw [congrArg Prod.fst hT] at hz
      rcases hz with ⟨z', hz', rfl⟩ | ⟨z', hz', rfl⟩
      · refine ⟨z', hz', ?_⟩
        show z'.1 = Block.tube (fun _ => Block.lHalf.inv) (H.strand r s)
        rw [← hzs']
        exact (tube_inv_tube hl.ne' z'.1).symm
      · exfalso
        have h1 := hlt s (mem_univ s)
        have h2 := (G.mem_openSquare_and_mem_Icc_of_mem_support
          (G.fst_mem_support_of_mem_figure hz')).1.2.1
        have h3 : (H.strand r s).2.1 = (1 + z'.1.2.1) / 2 := by
          rw [← hzs']
          exact Block.tube_rHalf_snd_fst z'.1
        simp only at h1 h2
        linarith
    have hinj : Function.Injective (Block.tube fun _ => Block.lHalf.inv) :=
      Function.LeftInverse.injective (g := Block.tube fun _ => Block.lHalf)
        (tube_tube_inv hl.ne')
    obtain ⟨r', hr', -⟩ := F.exists_annular_of_range_subset
      ((Block.contDiff_tube_const _).continuous.comp hcont)
      (fun s => congrArg (Block.tube fun _ => Block.lHalf.inv) ((H.annular_periodic r hr).1 s))
      (fun s s' e => H.exists_int_of_strand_eq hr (hinj e)) hsub
    exact ⟨r', hr'⟩
  · refine Or.inr ⟨fun s => hgt s (mem_univ s), ?_⟩
    have hsub : range (Block.tube (fun _ => Block.rHalf.inv) ∘ H.strand r) ⊆
        ⋃ r', G.strand r' '' Icc 0 1 := by
      rintro _ ⟨s, rfl⟩
      rw [← image_fst_figure]
      obtain ⟨z, hz, hzs⟩ := hmem s
      have hzs' : z.1 = H.strand r s := hzs
      rw [congrArg Prod.fst hT] at hz
      rcases hz with ⟨z', hz', rfl⟩ | ⟨z', hz', rfl⟩
      · exfalso
        have h1 := hgt s (mem_univ s)
        have h2 := (F.mem_openSquare_and_mem_Icc_of_mem_support
          (F.fst_mem_support_of_mem_figure hz')).1.2.2
        have h3 : (H.strand r s).2.1 = z'.1.2.1 / 2 := by
          rw [← hzs']
          exact Block.tube_lHalf_snd_fst z'.1
        simp only at h1 h2
        linarith
      · refine ⟨z', hz', ?_⟩
        show z'.1 = Block.tube (fun _ => Block.rHalf.inv) (H.strand r s)
        rw [← hzs']
        exact (tube_inv_tube hrd.ne' z'.1).symm
    have hinj : Function.Injective (Block.tube fun _ => Block.rHalf.inv) :=
      Function.LeftInverse.injective (g := Block.tube fun _ => Block.rHalf)
        (tube_tube_inv hrd.ne')
    obtain ⟨r', hr', -⟩ := G.exists_annular_of_range_subset
      ((Block.contDiff_tube_const _).continuous.comp hcont)
      (fun s => congrArg (Block.tube fun _ => Block.rHalf.inv) ((H.annular_periodic r hr).1 s))
      (fun s s' e => H.exists_int_of_strand_eq hr (hinj e)) hsub
    exact ⟨r', hr'⟩

/-- A juxtaposition of two diagrams without annular ribbons has no annular ribbon. -/
theorem annular_eq_false (hT : F.IsTensor G H) (hF : ∀ r, F.graph.annular r = false)
    (hG : ∀ r, G.graph.annular r = false) (r : Fin H.graph.ribbons) :
    H.graph.annular r = false := by
  by_contra hr
  rcases hT.lt_or_gt_of_annular (by simpa using hr) with ⟨-, r', hr'⟩ | ⟨-, r', hr'⟩
  · rw [hF r'] at hr'
    exact absurd hr' (by simp)
  · rw [hG r'] at hr'
    exact absurd hr' (by simp)

/-- If the first diagram of a juxtaposition has no annular ribbon, every annular ribbon of
the juxtaposition lies in the half `y > 1 / 2`. -/
theorem lt_strand_of_annular (hT : F.IsTensor G H) (hF : ∀ r, F.graph.annular r = false)
    {r : Fin H.graph.ribbons} (hr : H.graph.annular r = true) (s : ℝ) :
    1 / 2 < (H.strand r s).2.1 := by
  rcases hT.lt_or_gt_of_annular hr with ⟨-, r', hr'⟩ | ⟨h, -⟩
  · rw [hF r'] at hr'
    exact absurd hr' (by simp)
  · exact h s

/-- A chain of erasures of marks that ends at a juxtaposition of `F` and `G`, all of whose
marks have their squares in the half `y > 1 / 2`, starts at a juxtaposition of `F` and a
diagram from which `G` is obtained by a chain of erasures of marks. -/
theorem exists_isTensor_of_erases_right (hT : F.IsTensor G H) {K : Set (ℝ × ℝ × ℝ)}
    (hK : ∀ p ∈ K, 1 / 2 < p.2.1) {W : Diagram (A.tensor A') (B.tensor B')}
    (h : ReflTransGen (ErasesIn K) W H) :
    ∃ G' : Diagram A' B', F.IsTensor G' W ∧ ReflTransGen (ErasesIn univ) G' G := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact ⟨G, hT, ReflTransGen.refl⟩
  | head hac _ ih =>
    obtain ⟨G₁, hT₁, hG₁⟩ := ih
    obtain ⟨c, x₀, x₁, hE, hsub⟩ := hac
    obtain ⟨G', c', hG', hT'⟩ := hT₁.exists_isErasure_right hE
      fun q hq => hK _ (hsub (mem_image_of_mem _ hq))
    exact ⟨G', hT', ReflTransGen.head ⟨c', x₀, x₁, hG', subset_univ _⟩ hG₁⟩

/-- A chain of erasures of marks that ends at a juxtaposition of `F` and `G`, all of whose
marks have their squares in the half `y < 1 / 2`, starts at a juxtaposition of a diagram from
which `F` is obtained by a chain of erasures of marks and of `G`. -/
theorem exists_isTensor_of_erases_left (hT : F.IsTensor G H) {K : Set (ℝ × ℝ × ℝ)}
    (hK : ∀ p ∈ K, p.2.1 < 1 / 2) {W : Diagram (A.tensor A') (B.tensor B')}
    (h : ReflTransGen (ErasesIn K) W H) :
    ∃ F' : Diagram A B, F'.IsTensor G W ∧ ReflTransGen (ErasesIn univ) F' F := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact ⟨F, hT, ReflTransGen.refl⟩
  | head hac _ ih =>
    obtain ⟨F₁, hT₁, hF₁⟩ := ih
    obtain ⟨c, x₀, x₁, hE, hsub⟩ := hac
    obtain ⟨F', c', hF', hT'⟩ := hT₁.exists_isErasure_left hE
      fun q hq => hK _ (hsub (mem_image_of_mem _ hq))
    exact ⟨F', hT', ReflTransGen.head ⟨c', x₀, x₁, hF', subset_univ _⟩ hF₁⟩

/-- A chain of erasures of marks that ends at a juxtaposition of `F` and `G`, all of whose
marks have their squares off the plane of second coordinate `1 / 2`, starts at a juxtaposition
of two diagrams from which `F` and `G` are obtained by chains of erasures of marks. -/
theorem exists_isTensor_of_erases (hT : F.IsTensor G H) {K : Set (ℝ × ℝ × ℝ)}
    (hK : ∀ p ∈ K, p.2.1 ≠ 1 / 2) {W : Diagram (A.tensor A') (B.tensor B')}
    (h : ReflTransGen (ErasesIn K) W H) :
    ∃ (F' : Diagram A B) (G' : Diagram A' B'), F'.IsTensor G' W ∧
      ReflTransGen (ErasesIn univ) F' F ∧ ReflTransGen (ErasesIn univ) G' G := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact ⟨F, G, hT, ReflTransGen.refl, ReflTransGen.refl⟩
  | head hac _ ih =>
    obtain ⟨F₁, G₁, hT₁, hF₁, hG₁⟩ := ih
    obtain ⟨c, x₀, x₁, hE, hsub⟩ := hac
    rcases forall_lt_or_forall_gt_of_isPreconnected isPreconnected_unitSquare
      (g := fun q => (_ : Diagram (A.tensor A') (B.tensor B')).plaque c q |>.2.1)
      ((continuous_fst.comp (continuous_snd.comp
        (Diagram.plaque_contDiff _ c).continuous)).continuousOn)
      (fun q hq => hK _ (hsub (mem_image_of_mem _ hq))) with hl | hr
    · obtain ⟨F', c', hF', hT'⟩ := hT₁.exists_isErasure_left hE hl
      exact ⟨F', G₁, hT', ReflTransGen.head ⟨c', x₀, x₁, hF', subset_univ _⟩ hF₁, hG₁⟩
    · obtain ⟨G', c', hG', hT'⟩ := hT₁.exists_isErasure_right hE hr
      exact ⟨F₁, G', hT', hF₁, ReflTransGen.head ⟨c', x₀, x₁, hG', subset_univ _⟩ hG₁⟩

end IsTensor

/-! ### Presentations of stacks and juxtapositions -/

namespace IsStack

variable {F : Diagram A B} {G : Diagram B E} {H : Diagram A E}

/-- **Presentations of a stack.** A stack `H` of `F` and `G` is presented by a stack of a
presentation of `F` and of a presentation of `G`: the closed ribbons of `H` are marked off the
plane of height `1 / 2`, and the marked diagram is split along that plane. -/
theorem exists_presents (hS : F.IsStack G H) :
    ∃ (F' : Diagram A B) (G' : Diagram B E) (W : Diagram A E),
      F'.Presents F ∧ G'.Presents G ∧ W.Presents H ∧ F'.IsStack G' W := by
  obtain ⟨W, K₁, -, hdisj, hW, hchain⟩ := H.exists_presents_of_isClosed
    (K := {p | p.2.2 = 1 / 2}) (isClosed_eq (by fun_prop) continuous_const)
    (fun r _ => (hS.exists_strand_ne r).imp fun s hs => hs.2)
  obtain ⟨F', G', hS', hF', hG'⟩ := hS.exists_isStack_of_erases (K := K₁)
    (fun p hp h => Set.disjoint_left.1 hdisj hp h) hchain
  exact ⟨F', G', W, ⟨hS'.annular_eq_false_left hW, hF'⟩, ⟨hS'.annular_eq_false_right hW, hG'⟩,
    ⟨hW, ReflTransGen.mono (fun _ _ h => ErasesIn.mono (subset_univ _) h) _ _ hchain⟩, hS'⟩

end IsStack

namespace IsTensor

variable {F : Diagram A B} {G : Diagram A' B'} {H : Diagram (A.tensor A') (B.tensor B')}

/-- **Presentations of a juxtaposition.** A juxtaposition `H` of `F` and `G` is presented by a
juxtaposition of a presentation of `F` and of a presentation of `G`: the closed ribbons of `H`
are marked off the plane of second coordinate `1 / 2`, and the marked diagram is split along
that plane. -/
theorem exists_presents (hT : F.IsTensor G H) :
    ∃ (F' : Diagram A B) (G' : Diagram A' B') (W : Diagram (A.tensor A') (B.tensor B')),
      F'.Presents F ∧ G'.Presents G ∧ W.Presents H ∧ F'.IsTensor G' W := by
  obtain ⟨W, K₁, -, hdisj, hW, hchain⟩ := H.exists_presents_of_isClosed
    (K := {p | p.2.1 = 1 / 2}) (isClosed_eq (by fun_prop) continuous_const)
    (fun r _ => ⟨0, hT.strand_ne r ⟨le_rfl, zero_le_one⟩⟩)
  obtain ⟨F', G', hT', hF', hG'⟩ := hT.exists_isTensor_of_erases (K := K₁)
    (fun p hp h => Set.disjoint_left.1 hdisj hp h) hchain
  exact ⟨F', G', W, ⟨hT'.annular_eq_false_left hW, hF'⟩, ⟨hT'.annular_eq_false_right hW, hG'⟩,
    ⟨hW, ReflTransGen.mono (fun _ _ h => ErasesIn.mono (subset_univ _) h) _ _ hchain⟩, hT'⟩

/-- **Presentations of a juxtaposition with a diagram without annular ribbons on the left.**
If the first diagram `F` of a juxtaposition `H` of `F` and `G` has no annular ribbon, then `H`
is presented by a juxtaposition of `F` itself and of a presentation of `G`: the closed ribbons
of `H` lie in the half `y > 1 / 2` and are marked there. -/
theorem exists_presents_right (hT : F.IsTensor G H) (hF : ∀ r, F.graph.annular r = false) :
    ∃ (G' : Diagram A' B') (W : Diagram (A.tensor A') (B.tensor B')),
      G'.Presents G ∧ W.Presents H ∧ F.IsTensor G' W := by
  obtain ⟨W, K₁, -, hdisj, hW, hchain⟩ := H.exists_presents_of_isClosed
    (K := {p | p.2.1 ≤ 1 / 2}) (isClosed_le (by fun_prop) continuous_const)
    (fun r hr => ⟨0, fun h => absurd (hT.lt_strand_of_annular hF hr 0) (not_lt.2 h)⟩)
  obtain ⟨G', hT', hG'⟩ := hT.exists_isTensor_of_erases_right (K := K₁)
    (fun p hp => not_le.1 fun h => Set.disjoint_left.1 hdisj hp h) hchain
  exact ⟨G', W, ⟨hT'.annular_eq_false_right hW, hG'⟩,
    ⟨hW, ReflTransGen.mono (fun _ _ h => ErasesIn.mono (subset_univ _) h) _ _ hchain⟩, hT'⟩

end IsTensor

end Diagram

end RibbonGraphB
