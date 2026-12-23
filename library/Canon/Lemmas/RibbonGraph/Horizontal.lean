/-
Points of a figure with a horizontal tangent, and closed diagrams with one ribbon.
-/
import Canon.Lemmas.RibbonGraph.Stacks
import Canon.Lemmas.RibbonGraph.StructureDiagrams

/-!
# Points with a horizontal tangent and closed diagrams with one ribbon

A closed ribbon of a ribbon diagram of the cube has a highest and a lowest point, and there its
tangent is horizontal.  So a closed diagram without coupons whose figure has at most two points
with a horizontal tangent has at most one ribbon.

## Main results

* `RibbonGraphB.Figure.horizontal`: the points of a figure at which the tangent direction is
  horizontal, with its behaviour under unions, the retractions of the cube onto its halves and
  the maps of space given by one block; it is empty for vertical ribbons and for tubes, and has
  at most one point for an arc.
* `RibbonGraphB.Diagram.subsingleton_ribbons_of_horizontal`: a closed diagram without coupons
  whose figure has at most two points with a horizontal tangent has at most one ribbon.
-/

universe v u

open CategoryTheory MonoidalCategory Set
open scoped ContDiff

noncomputable section

namespace RibbonGraphB

section Figure

variable {C : Type u} [Category.{v} C]

/-- The points of a figure at which the tangent direction is horizontal. -/
def Figure.horizontal (T : Figure C) : Set (ℝ × ℝ × ℝ) :=
  {p | ∃ z ∈ T.1, z.1 = p ∧ z.2.1.2.2 = 0}

theorem Figure.horizontal_sup (T U : Figure C) :
    Figure.horizontal (T ⊔ U) = Figure.horizontal T ∪ Figure.horizontal U := by
  ext p
  simp only [Figure.horizontal, Prod.fst_sup, sup_eq_union, mem_union, mem_ofPred_eq]
  constructor
  · rintro ⟨z, hz | hz, h⟩
    · exact Or.inl ⟨z, hz, h⟩
    · exact Or.inr ⟨z, hz, h⟩
  · rintro (⟨z, hz, h⟩ | ⟨z, hz, h⟩)
    · exact ⟨z, Or.inl hz, h⟩
    · exact ⟨z, Or.inr hz, h⟩

theorem Figure.horizontal_map_squeeze (top : Bool) (T : Figure C) :
    Figure.horizontal (T.map (squeeze top)) = squeeze top '' Figure.horizontal T := by
  rw [Figure.map_squeeze]
  ext p
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl, h0⟩
    refine ⟨z.1, ⟨z, hz, rfl, ?_⟩, rfl⟩
    have h1 : z.2.1.2.2 / 2 = 0 := by simpa [squeezeL_apply] using h0
    linarith
  · rintro ⟨_, ⟨z, hz, rfl, h0⟩, rfl⟩
    exact ⟨_, ⟨z, hz, rfl⟩, rfl, by simp [squeezeL_apply, h0]⟩

theorem Figure.horizontal_map_tube_const (m : Block) (T : Figure C) :
    Figure.horizontal (T.map (Block.tube fun _ => m)) =
      (Block.tube fun _ => m) '' Figure.horizontal T := by
  ext p
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl, h0⟩
    refine ⟨z.1, ⟨z, hz, rfl, ?_⟩, rfl⟩
    simpa [Block.fderiv_tube_const, Block.linTube_apply] using h0
  · rintro ⟨_, ⟨z, hz, rfl, h0⟩, rfl⟩
    exact ⟨_, ⟨z, hz, rfl⟩, rfl, by simp [Block.fderiv_tube_const, Block.linTube_apply, h0]⟩

/-- Vertical ribbons have no point with a horizontal tangent. -/
theorem Boundary.horizontal_cylinder (A : Boundary C) : Figure.horizontal A.cylinder = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  rintro p ⟨z, ⟨a, -, t, -, x, hx, y, -, w, rfl⟩, -, h0⟩
  exact mul_ne_zero hx.ne' (outward_ne_zero _) h0

/-- The tube of an object along a smooth path of blocks has no point with a horizontal
tangent. -/
theorem Boundary.horizontal_tubeFigure (A : Boundary C) {P : ℝ → Block} (hP : ContDiff ℝ ∞ P) :
    Figure.horizontal (A.tubeFigure P) = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  rintro p ⟨z, hz, -, h0⟩
  obtain ⟨a, -, t, -, x, hx, y, -, w, rfl⟩ := (A.mem_tubeFigure_fst hP z).1 hz
  have hd : DifferentiableAt ℝ (fun s : ℝ => Block.tube P (a.1.1, a.1.2, s)) t :=
    (((Block.contDiff_tube hP).differentiable (by simp)).comp
      (by fun_prop :
        Differentiable ℝ fun s : ℝ => ((a.1.1, a.1.2, s) : ℝ × ℝ × ℝ))).differentiableAt
  have h1 : HasDerivAt (fun s : ℝ => (Block.tube P (a.1.1, a.1.2, s)).2.2)
      (deriv (fun s : ℝ => Block.tube P (a.1.1, a.1.2, s)) t).2.2 t :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt
  have h2 : HasDerivAt (fun s : ℝ => (Block.tube P (a.1.1, a.1.2, s)).2.2) 1 t :=
    hasDerivAt_id t
  have h3 := h1.unique h2
  simp only [Prod.smul_snd, smul_eq_mul, h3, mul_one] at h0
  exact mul_ne_zero hx.ne' (outward_ne_zero _) h0

/-- An arc has at most one point with a horizontal tangent, its middle point. -/
theorem horizontal_arcFigure (top : Bool) (c : ℝ) (p v : ℝ × ℝ) {σ : ℝ} (hσ : σ ≠ 0) (X : C) :
    Figure.horizontal (arcFigure top c p v σ X) ⊆ {arc top c p (1 / 2)} := by
  rintro q ⟨z, ⟨s, -, a, ha, b, -, e, rfl⟩, rfl, h0⟩
  rw [(hasDerivAt_arc top c p s).deriv] at h0
  simp only [Prod.smul_snd, smul_eq_mul] at h0
  have h1 : deriv arcHeight s = 0 := by
    rcases mul_eq_zero.1 h0 with h | h
    · exact absurd h (mul_ne_zero ha.ne' hσ)
    · rcases mul_eq_zero.1 (neg_eq_zero.1 h) with h' | h'
      · exact absurd h' (outward_ne_zero _)
      · exact h'
  have hs : s = 1 / 2 := by
    rcases lt_trichotomy s (1 / 2) with h | h | h
    · exact absurd h1 (deriv_arcHeight_pos h).ne'
    · exact h
    · exact absurd h1 (deriv_arcHeight_neg h).ne
  rw [hs]
  rfl

end Figure

namespace Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The vertical component of the velocity of a ribbon is the derivative of its height. -/
theorem hasDerivAt_height {A B : Boundary C} (Λ : Diagram A B) (r : Fin Λ.graph.ribbons)
    (s : ℝ) : HasDerivAt (fun s => (Λ.strand r s).2.2) (deriv (Λ.strand r) s).2.2 s :=
  ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt s
      (((Λ.strand_contDiff r).differentiable (by simp)).differentiableAt.hasDerivAt)

/-- An annular ribbon has a highest point and a lowest point, and its tangent is horizontal at
both. -/
theorem exists_horizontal_of_annular {A B : Boundary C} (Λ : Diagram A B)
    (r : Fin Λ.graph.ribbons) (hr : Λ.graph.annular r = true) :
    ∃ s₁ ∈ Icc (0 : ℝ) 1, ∃ s₂ ∈ Icc (0 : ℝ) 1,
      (deriv (Λ.strand r) s₁).2.2 = 0 ∧ (deriv (Λ.strand r) s₂).2.2 = 0 ∧
        (∀ s, (Λ.strand r s).2.2 ≤ (Λ.strand r s₁).2.2) ∧
          ∀ s, (Λ.strand r s₂).2.2 ≤ (Λ.strand r s).2.2 := by
  have hcont : Continuous fun s => (Λ.strand r s).2.2 :=
    (continuous_snd.comp continuous_snd).comp (Λ.strand_contDiff r).continuous
  have hper : Function.Periodic (fun s => (Λ.strand r s).2.2) 1 := fun s => by
    show (Λ.strand r (s + 1)).2.2 = (Λ.strand r s).2.2
    rw [(Λ.annular_periodic r hr).1 s]
  obtain ⟨s₁, hs₁, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one)
    hcont.continuousOn
  obtain ⟨s₂, hs₂, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
    hcont.continuousOn
  have gmax : ∀ s, (Λ.strand r s).2.2 ≤ (Λ.strand r s₁).2.2 := by
    intro s
    obtain ⟨y, hy, e⟩ := hper.exists_mem_Ico₀ one_pos s
    have := hmax (Ico_subset_Icc_self hy)
    simp only [mem_ofPred_eq] at this
    calc (Λ.strand r s).2.2 = (Λ.strand r y).2.2 := e
      _ ≤ _ := this
  have gmin : ∀ s, (Λ.strand r s₂).2.2 ≤ (Λ.strand r s).2.2 := by
    intro s
    obtain ⟨y, hy, e⟩ := hper.exists_mem_Ico₀ one_pos s
    have := hmin (Ico_subset_Icc_self hy)
    simp only [mem_ofPred_eq] at this
    calc (Λ.strand r s₂).2.2 ≤ (Λ.strand r y).2.2 := this
      _ = _ := e.symm
  refine ⟨s₁, hs₁, s₂, hs₂, ?_, ?_, gmax, gmin⟩
  · have h : IsLocalMax (fun s => (Λ.strand r s).2.2) s₁ := Filter.Eventually.of_forall gmax
    rw [← (Λ.hasDerivAt_height r s₁).deriv]
    exact h.deriv_eq_zero
  · have h : IsLocalMin (fun s => (Λ.strand r s).2.2) s₂ := Filter.Eventually.of_forall gmin
    rw [← (Λ.hasDerivAt_height r s₂).deriv]
    exact h.deriv_eq_zero

/-- A closed diagram without coupons has only annular ribbons. -/
theorem annular_of_closed (Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty)
    (h2 : Λ.figure.2 = ∅) (r : Fin Λ.graph.ribbons) : Λ.graph.annular r = true := by
  by_contra hr
  have hr' : Λ.graph.annular r = false := by simpa using hr
  have hc : IsEmpty (Fin Λ.graph.coupons) := by
    have h' : Λ.couponFigure = ∅ := h2
    rw [Diagram.couponFigure, range_eq_empty_iff] at h'
    exact h'
  have hfree : Λ.graph.IsFree (r, false) := ⟨hr', fun c => isEmptyElim c⟩
  obtain ⟨top, a, ha, -⟩ := Λ.free_end (r, false) hfree
  cases top <;> simp [Boundary.empty] at ha

/-- A closed diagram without coupons whose figure has at most two points with a horizontal
tangent has at most one ribbon: every ribbon is closed, so it has a highest and a lowest point,
which are two points with a horizontal tangent unless the whole ribbon is horizontal. -/
theorem subsingleton_ribbons_of_horizontal
    (Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty) (h2 : Λ.figure.2 = ∅)
    (P Q : ℝ × ℝ × ℝ) (hh : Figure.horizontal Λ.figure ⊆ {P, Q}) :
    Subsingleton (Fin Λ.graph.ribbons) := by
  refine ⟨fun r r' => ?_⟩
  by_contra hne
  have hann := Λ.annular_of_closed h2
  obtain ⟨s₁, hs₁, -, -, d₁, -, -, -⟩ := Λ.exists_horizontal_of_annular r (hann r)
  obtain ⟨s₁', hs₁', s₂', hs₂', d₁', d₂', hmax', hmin'⟩ :=
    Λ.exists_horizontal_of_annular r' (hann r')
  have mem : ∀ (ρ : Fin Λ.graph.ribbons) (s : ℝ), s ∈ Icc (0 : ℝ) 1 →
      (deriv (Λ.strand ρ) s).2.2 = 0 → Λ.strand ρ s = P ∨ Λ.strand ρ s = Q := by
    intro ρ s hs hd
    have h : Λ.strand ρ s ∈ ({P, Q} : Set (ℝ × ℝ × ℝ)) := by
      apply hh
      refine ⟨(Λ.strand ρ s, (1 * outward (Λ.graph.dir ρ)) • deriv (Λ.strand ρ) s,
        (1 : ℝ) • Λ.framing ρ s + (0 : ℝ) • deriv (Λ.strand ρ) s, Λ.colouring.ribbon ρ),
        ⟨ρ, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl, ?_⟩
      simp [hd]
    simpa only [mem_insert_iff, mem_singleton_iff] using h
  have disj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, Λ.strand r s ≠ Λ.strand r' s' :=
    fun s hs s' hs' h => hne (Λ.strand_injective r r' s s' hs hs' h).1
  have hM := mem r s₁ hs₁ d₁
  have hM' := mem r' s₁' hs₁' d₁'
  have hm' := mem r' s₂' hs₂' d₂'
  have key : Λ.strand r' s₁' = Λ.strand r' s₂' := by
    rcases hM with h | h <;> rcases hM' with h' | h' <;> rcases hm' with h'' | h''
    all_goals first
      | exact absurd (h.trans h'.symm) (disj _ hs₁ _ hs₁')
      | exact absurd (h.trans h''.symm) (disj _ hs₁ _ hs₂')
      | exact h'.trans h''.symm
  have hconst : ∀ s, (Λ.strand r' s).2.2 = (Λ.strand r' s₁').2.2 := fun s =>
    le_antisymm (hmax' s) (by rw [key]; exact hmin' s)
  have hd0 : ∀ s, (deriv (Λ.strand r') s).2.2 = 0 := by
    intro s
    have h1 := Λ.hasDerivAt_height r' s
    have h2 : HasDerivAt (fun s => (Λ.strand r' s).2.2) 0 s := by
      have e : (fun s => (Λ.strand r' s).2.2) = fun _ => (Λ.strand r' s₁').2.2 := funext hconst
      rw [e]
      exact hasDerivAt_const _ _
    exact h1.unique h2
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h12 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have e0 := mem r' 0 h0 (hd0 0)
  have e1 := mem r' (1 / 2) h12 (hd0 _)
  have e01 : Λ.strand r' 0 = Λ.strand r' (1 / 2) := by
    rcases hM with h | h <;> rcases e0 with h' | h' <;> rcases e1 with h'' | h''
    all_goals first
      | exact absurd (h.trans h'.symm) (disj _ hs₁ _ h0)
      | exact absurd (h.trans h''.symm) (disj _ hs₁ _ h12)
      | exact h'.trans h''.symm
  rcases (Λ.strand_injective r' r' 0 (1 / 2) h0 h12 e01).2 with h | ⟨-, h⟩ <;> norm_num at h

end Diagram

end RibbonGraphB

end
