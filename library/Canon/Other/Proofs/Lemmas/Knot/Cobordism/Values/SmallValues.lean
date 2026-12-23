import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.EventColumn
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Values.Independence

/-!
# Fine surfaces have values by small columns

A stretch of a fine surface is cut at times of general position so that each piece has either one
small column about its event or only pictures in general position, over which a small column far
away does nothing. So a theory with morphisms for the columns about events gives values by
arbitrarily small columns.

## Main definitions

* `LinkCobordism.ColumnTheory.HasColumnMaps`.

## Main results

* `LinkCobordism.ColumnTheory.hasSmallValues_of_isFine`.
-/

noncomputable section

open Set Filter Topology

namespace Canon.LinkCobordism.ColumnTheory

open CategoryTheory

variable {C : Type*} [Category C] (Θ : ColumnTheory C) {L₀ L₁ : Link}

/-- About the event at the time there are elementary columns with discs and intervals as small as
desired and morphisms for all their cuts. -/
def HasColumnMaps (T : LinkCobordism L₀ L₁) (t : ℝ) : Prop :=
  ∀ δ > 0, ∃ (x : ℝ × ℝ) (r a b : ℝ) (d : ℤ), r < δ ∧ t - δ < a ∧ a < t ∧ t < b ∧ b < t + δ ∧
    ¬ T.IsGenericOver t {x} ∧ T.IsElementaryColumn x r a b d ∧
      ∀ {X Y : DrawnDiagram}, T.IsSliceAt a X.link → T.IsSliceAt b Y.link →
        ∀ K : T.ColumnCut x r a b X.drawing Y.drawing, ∃ φ, Θ.IsColumnMap K d φ

variable {Θ} {T : LinkCobordism L₀ L₁} {t δ R a b : ℝ} {X Y : DrawnDiagram}

/-- An elementary column with a morphism is a value. -/
theorem exists_value_of_column {centre : ℝ × ℝ} {radius : ℝ} {d : ℤ}
    (hcol : T.IsElementaryColumn centre radius a b d) {P : ℝ × ℝ → ℝ → ℝ → ℝ → Prop}
    (hP : P centre radius a b) (hX : T.IsSliceAt a X.link) (hY : T.IsSliceAt b Y.link)
    (hmap : ∀ K : T.ColumnCut centre radius a b X.drawing Y.drawing, ∃ φ, Θ.IsColumnMap K d φ) :
    ∃ φ, Θ.HasValueWithin T P a X b Y φ := by
  obtain ⟨K⟩ := hcol.toIsColumn.exists_columnCut hX hY X.drawing Y.drawing
  obtain ⟨g, hg⟩ := hmap K
  exact ⟨_, (HasValueWithin.refl hX).step hcol hP hY K hg⟩

variable (hΘ : Θ.IsLawful) (hδ : 0 < δ)
include hΘ hδ

/-- A short stretch of general position has a value by one column far away. -/
theorem exists_value_of_isGenericOver (hab : a ≤ b) (hsub : a < b → Icc a b ⊆ Icc 0 1)
    (hshort : b - a < δ) (hgen : ∀ τ ∈ Icc a b, T.IsGenericOver τ univ)
    (hX : T.IsSliceAt a X.link) (hY : T.IsSliceAt b Y.link) :
    ∃ φ, Θ.HasValueWithin T (T.IsSmallColumn δ R) a X b Y φ := by
  rcases hab.eq_or_lt with rfl | hlt
  · obtain ⟨M, hM⟩ := exists_redrawing hX hY
    obtain ⟨g, hg⟩ := hΘ.exists_relabel M
    exact ⟨_, (HasValueWithin.refl hX).redraw M hM hY hg⟩
  obtain ⟨x, hx, hcol, hfar⟩ := exists_emptyColumn hlt (hsub hlt) hgen R (half_pos hδ)
  exact exists_value_of_column (isElementaryColumn_of_missed hcol fun p hp _ => hfar p hp)
    ⟨half_lt_self hδ, hshort, .inr ⟨hx, fun p hp _ => hfar p hp⟩⟩ hX hY
    (hΘ.exists_missed hcol hX hY (fun p hp _ => hfar p hp) hgen)

variable (hT : T.IsFine)
  (hE : ∀ t ∈ Icc (0 : ℝ) 1, ¬ T.IsGenericOver t univ → Θ.HasColumnMaps T t)
include hT hE

/-- About each time there is an interval over whose stretches there are values by small
columns. -/
theorem eventually_exists_value (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ ε > 0, ∀ u v X Y, t - ε < u → u ≤ v → v < t + ε → 0 ≤ u → v ≤ 1 →
      T.IsSliceAt u X.link → T.IsSliceAt v Y.link →
        ∃ φ, Θ.HasValueWithin T (T.IsSmallColumn δ R) u X v Y φ := by
  have hclosed : IsClosed ({τ ∈ Icc (0 : ℝ) 1 | ¬ T.IsGenericOver τ univ} \ {t}) :=
    (hT.finite.subset sdiff_subset).isClosed
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.isOpen_iff.1 hclosed.isOpen_compl t fun h => h.2 rfl
  refine ⟨min ε₀ (δ / 2), lt_min hε₀ (half_pos hδ), fun u v X Y hu huv hv h0 h1 hX hY => ?_⟩
  have hle := min_le_left ε₀ (δ / 2)
  have hle' := min_le_right ε₀ (δ / 2)
  have hother : ∀ τ ∈ Icc u v, τ ≠ t → T.IsGenericOver τ univ := fun τ hτ hne => by
    by_contra hn
    exact hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]
                    constructor <;> linarith [hτ.1, hτ.2])
      ⟨⟨⟨h0.trans hτ.1, hτ.2.trans h1⟩, hn⟩, hne⟩
  by_cases hsing : t ∈ Icc u v ∧ ¬ T.IsGenericOver t univ
  swap
  · refine exists_value_of_isGenericOver hΘ hδ huv (fun _ => Icc_subset_Icc h0 h1)
      (by linarith) (fun τ hτ => ?_) hX hY
    rcases eq_or_ne τ t with rfl | hne
    exacts [not_not.1 fun hn => hsing ⟨hτ, hn⟩, hother τ hτ hne]
  obtain ⟨⟨hut, htv⟩, hn⟩ := hsing
  have hut' : u < t := hut.lt_of_ne fun h => hn (h ▸ hX.isGenericOver_univ X.drawing.generic)
  have htv' : t < v := htv.lt_of_ne fun h => hn (h ▸ hY.isGenericOver_univ Y.drawing.generic)
  set δ' := min δ (min (t - u) (v - t))
  have hδu : δ' ≤ t - u := (min_le_right _ _).trans (min_le_left _ _)
  have hδv : δ' ≤ v - t := (min_le_right _ _).trans (min_le_right _ _)
  have hδδ : δ' ≤ δ := min_le_left _ _
  obtain ⟨x, r, a, b, d, hr, hta, hat, htb, hbt, hover, helem, hmaps⟩ :=
    hE t ht hn δ' (lt_min hδ (lt_min (by linarith) (by linarith)))
  have hcol := helem.toIsColumn
  have hsub : Icc a b ⊆ Icc u v := Icc_subset_Icc (by linarith) (by linarith)
  have hab : a ≤ b := by linarith
  obtain ⟨A, hA⟩ := exists_drawnDiagram (hcol.subset (left_mem_Icc.2 hab)) hcol.generic_start
  obtain ⟨B, hB⟩ := exists_drawnDiagram (hcol.subset (right_mem_Icc.2 hab)) hcol.generic_end
  obtain ⟨φ₁, k₁⟩ := exists_value_of_isGenericOver (R := R) hΘ hδ
    (show u ≤ a from (hsub (left_mem_Icc.2 hab)).1)
    (fun _ => Icc_subset_Icc h0 (by linarith)) (by linarith)
    (fun τ hτ => hother τ ⟨hτ.1, by linarith [hτ.2]⟩ (by linarith [hτ.2] : τ < t).ne) hX hA
  obtain ⟨φ₂, k₂⟩ := exists_value_of_column helem (P := T.IsSmallColumn δ R)
    ⟨by linarith, by linarith, .inl ⟨t, ⟨hat, htb⟩, hover⟩⟩ hA hB fun K => hmaps hA hB K
  obtain ⟨φ₃, k₃⟩ := exists_value_of_isGenericOver (R := R) hΘ hδ
    (show b ≤ v from (hsub (right_mem_Icc.2 hab)).2)
    (fun _ => Icc_subset_Icc (by linarith) h1) (by linarith)
    (fun τ hτ => hother τ ⟨by linarith [hτ.1], hτ.2⟩ (by linarith [hτ.1] : t < τ).ne') hB hY
  exact ⟨_, (k₁.trans k₂).trans k₃⟩

omit hδ

/-- A fine surface with morphisms for small columns about its events has values by arbitrarily
small columns. -/
theorem hasSmallValues_of_isFine : Θ.HasSmallValues T := by
  intro δ R hδ a b X Y hab hsub hX hY
  rcases hab.eq_or_lt with rfl | hlt
  · exact exists_value_of_isGenericOver hΘ hδ le_rfl hsub (by linarith)
      (fun τ hτ => (le_antisymm hτ.2 hτ.1).symm ▸ hX.isGenericOver_univ X.drawing.generic) hX hY
  have hI := hsub hlt
  set S : Set ℝ := {v ∈ Icc a b | T.IsGenericOver v univ ∧ ∀ Z : DrawnDiagram,
    T.IsSliceAt v Z.link → ∃ φ, Θ.HasValueWithin T (T.IsSmallColumn δ R) a X v Z φ}
  have hgenX := hX.isGenericOver_univ X.drawing.generic
  have haS : a ∈ S := ⟨left_mem_Icc.2 hlt.le, hgenX, fun Z hZ =>
    exists_value_of_isGenericOver hΘ hδ le_rfl (fun h => (lt_irrefl _ h).elim) (by linarith)
      (fun τ hτ => (le_antisymm hτ.2 hτ.1).symm ▸ hgenX) hX hZ⟩
  have hbdd : BddAbove S := ⟨b, fun v hv => hv.1.2⟩
  set c := sSup S
  have hac : a ≤ c := le_csSup hbdd haS
  have hcb : c ≤ b := csSup_le ⟨a, haS⟩ fun v hv => hv.1.2
  obtain ⟨ε, hε, hval⟩ :=
    eventually_exists_value (R := R) hΘ hδ hT hE (hI ⟨hac, hcb⟩)
  obtain ⟨w, hwS, hwc⟩ := exists_lt_of_lt_csSup ⟨a, haS⟩ (show c - ε < c by linarith)
  obtain ⟨hw, hwgen, hwval⟩ := hwS
  have hwle : w ≤ c := le_csSup hbdd ⟨hw, hwgen, hwval⟩
  obtain ⟨W, hW⟩ := exists_drawnDiagram (hI hw) hwgen
  obtain ⟨φ, hφ⟩ := hwval W hW
  -- from there one short stretch leads past the supremum
  have hreach : ∀ v, w ≤ v → v < c + ε → v ≤ b → ∀ Z : DrawnDiagram, T.IsSliceAt v Z.link →
      ∃ ψ, Θ.HasValueWithin T (T.IsSmallColumn δ R) a X v Z ψ := fun v hwv hvc hvb Z hZ => by
    obtain ⟨ψ, hψ⟩ := hval w v W Z hwc hwv hvc (hI hw).1
      (hI ⟨hw.1.trans hwv, hvb⟩).2 hW hZ
    exact ⟨_, hφ.trans hψ⟩
  by_cases hbc : b < c + ε
  · exact hreach b hw.2 hbc le_rfl Y hY
  obtain ⟨z, hz, hzgen⟩ : ∃ z ∈ Ioo c (c + ε), T.IsGenericOver z univ := by
    obtain ⟨z, hz, hzn⟩ := ((Ioo_infinite (show c < c + ε by linarith)).sdiff hT.finite).nonempty
    exact ⟨z, hz, not_not.1 fun hn =>
      hzn ⟨hI ⟨by linarith [hz.1], by linarith [hz.2]⟩, hn⟩⟩
  refine absurd (le_csSup hbdd (show z ∈ S from
    ⟨⟨by linarith [hz.1], by linarith [hz.2]⟩, hzgen, fun Z hZ =>
      hreach z (by linarith [hz.1]) hz.2 (by linarith [hz.2]) Z hZ⟩)) (not_le.2 hz.1)

end Canon.LinkCobordism.ColumnTheory
