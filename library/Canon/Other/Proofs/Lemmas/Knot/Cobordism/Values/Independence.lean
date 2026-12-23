import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Values.Theory

/-!
# The value does not depend on the cutting

A stretch of no length only changes drawings, so it has one value. Suppose that every stretch
between two slices can be cut into arbitrarily small columns, and that small columns over the
time of an elementary column compose to its morphism. Then every value is attained by arbitrarily
small columns, values split at every time at which a slice is drawn, and so two values of one
stretch between the same drawings are equal.

## Main definitions

* `LinkCobordism.ColumnTheory.HasSmallValues`, `LinkCobordism.ColumnTheory.ColumnsAbsorb`.

## Main results

* `LinkCobordism.ColumnTheory.HasValueWithin.eq_of_self`;
* `LinkCobordism.ColumnTheory.HasValueWithin.unique`.
-/

noncomputable section

open Set

namespace Canon.LinkCobordism.ColumnTheory

open CategoryTheory

variable {C : Type*} [Category C] (Θ : ColumnTheory C) {L₀ L₁ : Link} (T : LinkCobordism L₀ L₁)

/-- Every stretch of the unit interval between drawn slices has values by arbitrarily small
columns. -/
def HasSmallValues : Prop :=
  ∀ (δ R : ℝ), 0 < δ → ∀ (a b : ℝ) (X Y : DrawnDiagram), a ≤ b → (a < b → Icc a b ⊆ Icc 0 1) →
    T.IsSliceAt a X.link →
      T.IsSliceAt b Y.link → ∃ φ, Θ.HasValueWithin T (T.IsSmallColumn δ R) a X b Y φ

/-- Sufficiently small columns over the time of an elementary column compose to its morphism. -/
def ColumnsAbsorb : Prop :=
  ∀ {centre : ℝ × ℝ} {radius a b : ℝ} {d : ℤ}, T.IsElementaryColumn centre radius a b d →
    ∀ {X Y : DrawnDiagram}, T.IsSliceAt a X.link → T.IsSliceAt b Y.link →
      ∀ (K : T.ColumnCut centre radius a b X.drawing Y.drawing) {g : Θ.obj X ⟶ Θ.obj Y},
        Θ.IsColumnMap K d g →
          ∃ δ > 0, ∃ R, ∀ φ, Θ.HasValueWithin T (T.IsSmallColumn δ R) a X b Y φ → φ = g

namespace HasValueWithin

variable {Θ T} {P Q : ℝ × ℝ → ℝ → ℝ → ℝ → Prop} {a b : ℝ} {X Y W : DrawnDiagram}
  {φ φ' : Θ.obj X ⟶ Θ.obj Y} (hΘ : Θ.IsLawful)

section
include hΘ

/-- A stretch of no length has the value of one change of drawing. -/
theorem exists_isRedrawing (h : Θ.HasValueWithin T P a X b Y φ) (hab : b ≤ a) :
    ∃ M : X.diagram.Relabelling Y.diagram, IsRedrawing X Y M ∧ Θ.IsRelabelMap M φ := by
  induction h with
  | @refl X h =>
    let M : X.diagram.Relabelling X.diagram :=
      ⟨Equiv.refl _, Equiv.refl _, fun _ => rfl, fun x => by simp⟩
    obtain ⟨g, hg⟩ := hΘ.exists_relabel M
    obtain rfl := hΘ.relabel_refl rfl rfl hg
    exact ⟨M, isRedrawing_self M rfl rfl, hg⟩
  | step init column _ _ _ _ _ => exact absurd hab (not_le.2 (init.le.trans_lt column.lt))
  | redraw _ N hN _ hg ih =>
    obtain ⟨M, hM, hφ⟩ := ih hab
    exact ⟨relabellingComp M N, hM.trans hN (fun _ => rfl) (fun _ => rfl),
      hΘ.relabel_comp hM hN (fun _ => rfl) (fun _ => rfl) hφ hg⟩

/-- The value of a stretch of no length is unique. -/
theorem eq_of_self (h : Θ.HasValueWithin T P a X b Y φ) (h' : Θ.HasValueWithin T Q a X b Y φ')
    (hab : b ≤ a) : φ = φ' := by
  obtain ⟨M, hM, hφ⟩ := h.exists_isRedrawing hΘ hab
  obtain ⟨N, hN, hφ'⟩ := h'.exists_isRedrawing hΘ hab
  obtain ⟨mc, mk, mp, me⟩ := M
  obtain ⟨nc, nk, np, ne⟩ := N
  obtain rfl : mc = nc := Equiv.ext fun c =>
    Y.drawing.crossingPoint_injective ((hM.crossingPoint_eq c).trans (hN.crossingPoint_eq c).symm)
  obtain rfl : mk = nk := Equiv.ext fun z =>
    Y.drawing.circleSet_injective ((hM.circleSet_eq z).trans (hN.circleSet_eq z).symm)
  exact hΘ.relabel_unique hφ hφ'

end

/-- Every value is attained by arbitrarily small columns. -/
theorem exists_small (hE : Θ.HasSmallValues T) (hL : Θ.ColumnsAbsorb T)
    (h : Θ.HasValueWithin T P a X b Y φ) :
    ∃ δ₀ > 0, ∃ R₀, ∀ δ > 0, δ ≤ δ₀ → ∀ R, R₀ ≤ R →
      Θ.HasValueWithin T (T.IsSmallColumn δ R) a X b Y φ := by
  induction h with
  | refl h => exact ⟨1, one_pos, 0, fun _ _ _ _ _ => .refl h⟩
  | step init column _ hs K hg ih =>
    obtain ⟨δ₀, hδ₀, R₀, h₀⟩ := ih
    obtain ⟨δ₁, hδ₁, R₁, h₁⟩ := hL column init.isSliceAt_right hs K hg
    refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, max R₀ R₁, fun δ hδ hle R hR => ?_⟩
    obtain ⟨ψ, hψ⟩ := hE δ R hδ _ _ _ _ column.lt.le
      (fun _ => column.subset) init.isSliceAt_right hs
    rw [← h₁ ψ (hψ.mono fun _ _ _ _ => IsSmallColumn.mono (hle.trans (min_le_right _ _))
      ((le_max_right _ _).trans hR))]
    exact (h₀ δ hδ (hle.trans (min_le_left _ _)) R ((le_max_left _ _).trans hR)).trans hψ
  | redraw _ M hM hs hg ih =>
    obtain ⟨δ₀, hδ₀, R₀, h₀⟩ := ih
    exact ⟨δ₀, hδ₀, R₀, fun δ hδ hle R hR => (h₀ δ hδ hle R hR).redraw M hM hs hg⟩

include hΘ

/-- A value splits at every time of its stretch at which a slice is drawn. -/
theorem exists_split (hE : Θ.HasSmallValues T) (hL : Θ.ColumnsAbsorb T)
    (h : Θ.HasValueWithin T P a X b Y φ) {t : ℝ} (ht : t ∈ Icc a b)
    (hW : T.IsSliceAt t W.link) :
    ∃ φ₁ φ₂, Θ.HasValue T a X t W φ₁ ∧ Θ.HasValue T t W b Y φ₂ ∧ φ₁ ≫ φ₂ = φ := by
  induction h with
  | @refl X h =>
    obtain rfl : t = _ := le_antisymm ht.2 ht.1
    obtain ⟨φ₁, h₁⟩ := hE 1 0 one_pos t t X W le_rfl (absurd · (lt_irrefl t)) h hW
    obtain ⟨φ₂, h₂⟩ := hE 1 0 one_pos t t W X le_rfl (absurd · (lt_irrefl t)) hW h
    exact ⟨φ₁, φ₂, h₁.mono fun _ _ _ _ _ => trivial, h₂.mono fun _ _ _ _ _ => trivial,
      (h₁.trans h₂).eq_of_self hΘ (Q := T.IsSmallColumn 1 0) (.refl h) le_rfl⟩
  | @step m c X Y Z φ init centre radius d column _ hs K g hg ih =>
    rcases le_total t m with htm | hmt
    · obtain ⟨φ₁, φ₂, h₁, h₂, rfl⟩ := ih ⟨ht.1, htm⟩
      exact ⟨φ₁, φ₂ ≫ g, h₁, h₂.step column trivial hs K hg, (Category.assoc _ _ _).symm⟩
    · obtain ⟨δ, hδ, R, hR⟩ := hL column init.isSliceAt_right hs K hg
      obtain ⟨ψ₁, k₁⟩ := hE δ R hδ m t Y W hmt
        (fun _ => (Icc_subset_Icc_right ht.2).trans column.subset) init.isSliceAt_right hW
      obtain ⟨ψ₂, k₂⟩ := hE δ R hδ t c W Z ht.2
        (fun _ => (Icc_subset_Icc_left hmt).trans column.subset) hW hs
      refine ⟨φ ≫ ψ₁, ψ₂, (init.mono fun _ _ _ _ _ => trivial).trans
        (k₁.mono fun _ _ _ _ _ => trivial), k₂.mono fun _ _ _ _ _ => trivial, ?_⟩
      rw [Category.assoc, hR _ (k₁.trans k₂)]
  | redraw _ M hM hs hg ih =>
    obtain ⟨φ₁, φ₂, h₁, h₂, rfl⟩ := ih ht
    exact ⟨φ₁, _, h₁, h₂.redraw M hM hs hg, (Category.assoc _ _ _).symm⟩

/-- Two values of one stretch between the same drawings are equal. -/
theorem unique (hE : Θ.HasSmallValues T) (hL : Θ.ColumnsAbsorb T)
    (h : Θ.HasValueWithin T P a X b Y φ) (h' : Θ.HasValueWithin T Q a X b Y φ') : φ = φ' := by
  replace h' : Θ.HasValue T a X b Y φ' := h'.mono fun _ _ _ _ _ => trivial
  induction h with
  | refl h => exact eq_of_self hΘ (P := P) (.refl h) h' le_rfl
  | @step m c X Y Z φ init centre radius d column _ hs K g hg ih =>
    obtain ⟨φ₁, φ₂, h₁, h₂, rfl⟩ :=
      h'.exists_split hΘ hE hL ⟨init.le, column.lt.le⟩ init.isSliceAt_right
    obtain ⟨δ₀, hδ₀, R₀, h₀⟩ := h₂.exists_small hE hL
    obtain ⟨δ₁, hδ₁, R₁, hK⟩ := hL column init.isSliceAt_right hs K hg
    have := hK φ₂ ((h₀ (min δ₀ δ₁) (lt_min hδ₀ hδ₁) (min_le_left _ _) (max R₀ R₁)
      (le_max_left _ _)).mono fun _ _ _ _ =>
        IsSmallColumn.mono (min_le_right _ _) (le_max_right _ _))
    rw [this, ih h₁]
  | @redraw m X Y Z φ init M hM hs g hg ih =>
    obtain ⟨φ₁, φ₂, h₁, h₂, rfl⟩ :=
      h'.exists_split hΘ hE hL ⟨init.le, le_rfl⟩ init.isSliceAt_right
    have := eq_of_self hΘ (P := P)
      ((HasValueWithin.refl init.isSliceAt_right).redraw M hM hs hg) h₂ le_rfl
    rw [ih h₁, ← this, Category.id_comp]

end HasValueWithin

end Canon.LinkCobordism.ColumnTheory
