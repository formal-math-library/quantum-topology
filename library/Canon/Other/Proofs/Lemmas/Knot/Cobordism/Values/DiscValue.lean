import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Values.Theory
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.InnerCut
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.PlanarStep

/-!
# Values of columns inside a column

A value over the time of a column by columns each of which lies inside its disc or misses the
picture runs through sections of a pair of cuts of the column, so it has every property of
morphisms between sections that composites inherit and that the morphisms of changes of drawing,
of the inner columns and of the missed columns have.

## Main results

* `LinkCobordism.ColumnCut.discInduction`.
-/

noncomputable section

open Set

namespace Canon.LinkCobordism.ColumnCut

open CategoryTheory LinkHomology

variable {C : Type*} [Category C] {Θ : ColumnTheory C} {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁}
  {c : ℝ × ℝ} {r a b : ℝ} {X Y : DrawnDiagram} {P : ℝ × ℝ → ℝ → ℝ → ℝ → Prop}

/-- **Values of columns inside a column** have every inherited property of morphisms between its
sections. -/
theorem discInduction (K : T.ColumnCut c r a b X.drawing Y.drawing) (hΘ : Θ.IsLawful)
    (hcol : T.IsColumn c r a b) (hX : T.IsSliceAt a X.link) (hY : T.IsSliceAt b Y.link)
    (Q : ∀ {s t : ℝ} {W W' : DrawnDiagram}, K.Section s W → K.Section t W' →
      (Θ.obj W ⟶ Θ.obj W') → Prop)
    (comp : ∀ {s t u : ℝ} {W W' W'' : DrawnDiagram} (S : K.Section s W) (S' : K.Section t W')
      (S'' : K.Section u W'') (f : Θ.obj W ⟶ Θ.obj W') (g : Θ.obj W' ⟶ Θ.obj W''),
      s ≤ t → t ≤ u → Q S S' f → Q S' S'' g → Q S S'' (f ≫ g))
    (redraw : ∀ {t : ℝ} {W W' : DrawnDiagram} (S : K.Section t W) (S' : K.Section t W')
      {M : W.diagram.Relabelling W'.diagram}, IsRedrawing W W' M → ∀ {g},
      Θ.IsRelabelMap M g → Q S S' g)
    (missed : ∀ {s t : ℝ} {c' : ℝ × ℝ} {r' : ℝ} {W W' : DrawnDiagram}
      (S : K.Section s W) (S' : K.Section t W'), T.IsColumn c' r' s t →
      (∀ τ ∈ Icc s t, T.IsGenericOver τ univ) →
      ∀ K' : T.ColumnCut c' r' s t W.drawing W'.drawing,
      (∀ p ∈ T.carrier, p.2 ∈ Icc s t → shadowPoint p ∉ roundDisc c' r') →
      ∀ {g}, Θ.IsColumnMap K' 0 g → Q S S' g)
    (step : ∀ {s t : ℝ} {c' : ℝ × ℝ} {r' : ℝ} {d : ℤ} {W W' : DrawnDiagram}
      (S : K.Section s W) (S' : K.Section t W'), P c' r' s t →
      T.IsElementaryColumn c' r' s t d → roundDisc c' r' ⊆ openRoundDisc c r →
      ∀ (K' : T.ColumnCut c' r' s t W.drawing W'.drawing) {g}, Θ.IsColumnMap K' d g → Q S S' g)
    (allowed : ∀ {c' : ℝ × ℝ} {r' s t : ℝ}, P c' r' s t → 0 < r' → a ≤ s → t ≤ b →
      roundDisc c' r' ⊆ openRoundDisc c r ∨
        ∀ p ∈ T.carrier, p.2 ∈ Icc s t → shadowPoint p ∉ roundDisc c' r')
    {φ : Θ.obj X ⟶ Θ.obj Y} (h : Θ.HasValueWithin T P a X b Y φ) :
    Q (K.start hcol hX) (K.finish hcol hY) φ := by
  have same : ∀ {t : ℝ} {W : DrawnDiagram} (S S' : K.Section t W), Q S S' (𝟙 (Θ.obj W)) := by
    intro t W S S'
    let M : W.diagram.Relabelling W.diagram :=
      ⟨Equiv.refl _, Equiv.refl _, fun _ => rfl, fun x => by simp⟩
    obtain ⟨g, hg⟩ := hΘ.exists_relabel M
    rw [← hΘ.relabel_refl rfl rfl hg]
    exact redraw S S' (isRedrawing_self M rfl rfl) hg
  suffices key : ∀ {l m : ℝ} {V W : DrawnDiagram} {φ : Θ.obj V ⟶ Θ.obj W},
      Θ.HasValueWithin T P l V m W φ → m ≤ b → ∀ S₀ : K.Section l V,
        ∃ S : K.Section m W, Q S₀ S φ by
    obtain ⟨S, hS⟩ := key h le_rfl (K.start hcol hX)
    rw [← Category.comp_id φ]
    exact comp _ S _ _ _ hcol.lt.le le_rfl hS (same S _)
  intro l m V W φ h hm S₀
  induction h with
  | refl h => exact ⟨S₀, same S₀ S₀⟩
  | @step t u V W W' φ init c' r' d column hP hs K' g hg ih =>
    have htb : t ≤ b := column.lt.le.trans hm
    obtain ⟨S, hS⟩ := ih htb S₀
    obtain ⟨S'⟩ := K.exists_section hcol hX
      ⟨(S₀.time_mem.1.trans init.le).trans column.lt.le, hm⟩ hs column.generic_end
    refine ⟨S', comp _ S _ _ _ init.le column.lt.le hS ?_⟩
    rcases allowed hP column.radius_pos (S₀.time_mem.1.trans init.le) hm with hin | hout
    · exact step S S' hP column hin K' hg
    · have hgen : ∀ τ ∈ Icc t u, T.IsGenericOver τ univ := fun τ hτ => by
        refine ((column.generic_outside τ hτ).union ⟨?_, ?_, ?_⟩).mono
          (fun x _ => (Classical.em (x ∈ openRoundDisc c' r')).symm)
        all_goals exact fun p hp => absurd (le_of_lt (α := ℝ) hp.2.2) (hout p hp.1 (hp.2.1 ▸ hτ))
      have hd : d = 0 := by
        rcases column.kind with ⟨rfl, -⟩ | ⟨hM, -⟩
        · rfl
        · obtain ⟨p, hp, -⟩ := hM.exists_critical
          exact absurd hp.2.1 (hout p hp.1 hp.2.2)
      subst hd
      exact missed S S' column.toIsColumn hgen K' hout hg
  | @redraw t V W W' φ init M hM hs g hg ih =>
    obtain ⟨S, hS⟩ := ih hm S₀
    obtain ⟨S'⟩ := K.exists_section hcol hX S.time_mem hs S.isGenericOver
    exact ⟨S', comp _ S _ _ _ init.le le_rfl hS (redraw S S' hM hg)⟩

end Canon.LinkCobordism.ColumnCut

end
