import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.EventlessSection
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.InnerCut
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.Lawful
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.PlanarStep

/-!
# Values of columns inside a column

A value over the time of a column by columns each of which lies inside its disc or misses the
picture is the map of the column given by a map over the disc. That map has every property of maps
between sections which composites inherit and which the renumbering maps and the maps of the inner
columns have.

## Main results

* `LinkCobordism.ColumnCut.exists_disc_map`.
-/

noncomputable section

open Set Function

namespace Canon.LinkCobordism.ColumnCut

open CategoryTheory BarNatan LinkHomology

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ} {X Y : DrawnDiagram}
  {P : ℝ × ℝ → ℝ → ℝ → ℝ → Prop}

/-- **Values of columns inside a column** are maps of the column, with every inherited property. -/
theorem exists_disc_map (K : T.ColumnCut c r a b X.drawing Y.drawing)
    (hcol : T.IsColumn c r a b) (hX : T.IsSliceAt a X.link) (hY : T.IsSliceAt b Y.link)
    (Q : ∀ {s t : ℝ} {W W' : DrawnDiagram} (S : K.Section s W) (S' : K.Section t W'),
      (S.discBracket ⟶ S'.discBracket) → Prop)
    (comp : ∀ {s t u : ℝ} {W W' W'' : DrawnDiagram} (S : K.Section s W) (S' : K.Section t W')
      (S'' : K.Section u W'') (f : S.discBracket ⟶ S'.discBracket)
      (g : S'.discBracket ⟶ S''.discBracket), s ≤ t → t ≤ u → Q S S' f → Q S' S'' g →
        Q S S'' (f ≫ g))
    (renumber : ∀ {s t : ℝ} {W W' : DrawnDiagram} (S : K.Section s W) (S' : K.Section t W')
      (f : S.discBracket ⟶ S'.discBracket), s ≤ t → (∀ τ ∈ Icc s t, T.IsGenericOver τ univ) →
        VirtualTangleDiagram.IsRenumberingMap f → Q S S' f)
    (step : ∀ {s t : ℝ} {c' : ℝ × ℝ} {r' : ℝ} {d : ℤ} {W W' : DrawnDiagram}
      (S : K.Section s W) (S' : K.Section t W'), P c' r' s t →
      T.IsElementaryColumn c' r' s t d →
      roundDisc c' r' ⊆ openRoundDisc c r →
      ∀ (K' : T.ColumnCut c' r' s t W.drawing W'.drawing) {m : ℕ}
        (ρ : Fin (m + 1) → Fin (1 + K'.numOutside)), ρ 0 = K'.discHole →
      ∀ {E : ArcCode (fun i => K'.numEnds (ρ i)) (K.numEnds K.discHole)}
        (cE : BarNatan.Cut E (fun i => K'.tangle (ρ i)) (S.tangle K.discHole))
        (cE' : BarNatan.Cut E (fun i => K'.tangle' (ρ i)) (S'.tangle K.discHole)),
      (∀ i, i ≠ 0 → K'.tangle (ρ i) = K'.tangle' (ρ i)) →
      E.IsDirected (fun i => (K'.tangle (ρ i)).isInward) (S.tangle K.discHole).isInward →
      ∀ f, IsDegreeGenerator (d + K'.signShift) f →
        Q S S' (cE.map cE' (S.isPlanar _) (S'.isPlanar _)
          (slotFamily (hT := fun i => K'.isPlanar (ρ i)) (hT' := fun i => K'.isPlanar' (ρ i))
            0 f)))
    (allowed : ∀ {c' : ℝ × ℝ} {r' s t : ℝ}, P c' r' s t → 0 < r' → a ≤ s → t ≤ b →
      roundDisc c' r' ⊆ openRoundDisc c r ∨
        ∀ p ∈ T.carrier, p.2 ∈ Icc s t → shadowPoint p ∉ roundDisc c' r')
    {φ : X.undottedBracket ℤ ⟶ Y.undottedBracket ℤ} (h : T.HasValueWithin P a X b Y φ) :
    ∃ f : K.discBracket ⟶ K.discBracket',
      Q (K.start hcol hX) (K.finish hcol hY) f ∧ φ = K.map f := by
  -- changes of drawing
  have redraw : ∀ {t : ℝ} {W W' : DrawnDiagram} (S : K.Section t W) (S' : K.Section t W')
      (M : W.diagram.Relabelling W'.diagram), IsRedrawing W W' M → ∀ {χ : _},
      (MovieStep.relabel M).IsFormalStepMap ℤ W.drawing.isPlanar_ofLinkDiagram
        W'.drawing.isPlanar_ofLinkDiagram χ →
      ∃ g, Q S S' g ∧ (toKobUpToSign ℤ).map χ = S.map S' g := fun S S' M hM χ hχ => by
    obtain ⟨g, hg, hmap⟩ := S.exists_redraw S' hM hχ
    refine ⟨g, renumber S S' g le_rfl (fun τ hτ => ?_) hg, hmap⟩
    obtain rfl := le_antisymm hτ.2 hτ.1
    exact S.isGenericOver
  -- the same drawing
  have same : ∀ {t : ℝ} {W : DrawnDiagram} (S S' : K.Section t W),
      ∃ g, Q S S' g ∧ 𝟙 (W.undottedBracket ℤ) = S.map S' g := fun {t W} S S' => by
    let M : W.diagram.Relabelling W.diagram :=
      ⟨Equiv.refl _, Equiv.refl _, fun _ => rfl, fun x => by simp⟩
    obtain ⟨χ, hχ⟩ := exists_isFormalStepMap_relabel ℤ W.drawing.isPlanar_ofLinkDiagram
      W.drawing.isPlanar_ofLinkDiagram M
    obtain ⟨g, hg, hmap⟩ := redraw S S' M (isRedrawing_self M rfl rfl) hχ
    refine ⟨g, hg, ?_⟩
    rw [← hmap, eq_id_of_isFormalStepMap_relabel M rfl rfl hχ]
    exact ((toKobUpToSign ℤ).map_id _).symm
  suffices key : ∀ {l m : ℝ} {V W : DrawnDiagram}
      {φ : formalKhTheory.obj V ⟶ formalKhTheory.obj W},
      T.HasValueWithin P l V m W φ → m ≤ b → ∀ S₀ : K.Section l V,
        ∃ (S : K.Section m W) (f : _), Q S₀ S f ∧ φ = S₀.map S f by
    obtain ⟨S, f, hf, rfl⟩ := key h le_rfl (K.start hcol hX)
    obtain ⟨g, hg, hmap⟩ := same S (K.finish hcol hY)
    refine ⟨f ≫ g, comp _ S _ f g hcol.lt.le le_rfl hf hg, ?_⟩
    rw [← Section.start_map_finish hcol hX hY]
    exact ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) hmap)).trans
      (Section.map_comp (K.start hcol hX) S (K.finish hcol hY) f g)
  intro l m V W φ h hm S₀
  induction h with
  | refl h =>
    obtain ⟨g, hg, hmap⟩ := same S₀ S₀
    exact ⟨S₀, g, hg, hmap⟩
  | @step t u V W W' φ init c' r' d column hP hs K' _ hmap₀ ih =>
    obtain ⟨g, hg, rfl⟩ := hmap₀
    have htb : t ≤ b := column.lt.le.trans hm
    obtain ⟨S, f, hf, rfl⟩ := ih htb S₀
    obtain ⟨S'⟩ := K.exists_section hcol hX
      ⟨(S₀.time_mem.1.trans init.le).trans column.lt.le, hm⟩ hs column.generic_end
    suffices ∃ f', Q S S' f' ∧ K'.map g = S.map S' f' by
      obtain ⟨f', hf', hmap⟩ := this
      refine ⟨S', f ≫ f', comp _ S _ f f' init.le column.lt.le hf hf', ?_⟩
      rw [hmap, Section.map_comp]
    rcases allowed hP column.radius_pos (S₀.time_mem.1.trans init.le) hm with hin | hout
    · obtain ⟨n, ρ, E, cE, cE', hρ, hsame, hdir, hall, -⟩ :=
        S.exists_innerCut S' hcol hX column.toIsColumn hin K'
      obtain ⟨f', -, hf', hmap⟩ := hall g
      exact ⟨_, step S S' hP column hin K' ρ hρ cE cE' hsame hdir f' (hf' _ hg), hmap⟩
    · have hgen : ∀ τ ∈ Icc t u, T.IsGenericOver τ univ := fun τ hτ => by
        refine ((column.generic_outside τ hτ).union ⟨?_, ?_, ?_⟩).mono
          (fun x _ => (Classical.em (x ∈ openRoundDisc c' r')).symm)
        all_goals exact fun p hp => absurd (le_of_lt (α := ℝ) hp.2.2) (hout p hp.1 (hp.2.1 ▸ hτ))
      obtain ⟨f₀, f', hf₀, hf', hmap⟩ := S.exists_eventless S' hcol hX hgen column.toIsColumn K'
      refine ⟨f₀, renumber S S' f₀ column.lt.le hgen hf₀, ?_⟩
      have hd : d = 0 := by
        rcases column.kind with ⟨rfl, -⟩ | ⟨hM, -⟩
        · rfl
        · obtain ⟨p, hp, -⟩ := hM.exists_critical
          exact absurd hp.2.1 (hout p hp.1 hp.2.2)
      rw [hd, K'.signShift_eq_zero_of_missed init.isSliceAt_right hs (fun p hp hpt => hout p hp
        (by rcases hpt with h | h <;> simp [show p.2 = _ from h, column.lt.le])),
        add_zero] at hg
      obtain ⟨e, rfl, he, he'⟩ := hf'.exists_iso
      rw [hmap]
      exact K'.map_eq_of_isDegreeGenerator hg (K'.isDegreeGenerator_of_missed init.isSliceAt_right
        (fun p hp hpt => hout p hp (hpt.symm ▸ left_mem_Icc.2 column.lt.le)) e he he')
  | @redraw t V W W' φ init M hM hs _ hmap₀ ih =>
    obtain ⟨χ, hχ, rfl⟩ := hmap₀
    obtain ⟨S, f, hf, rfl⟩ := ih hm S₀
    obtain ⟨S'⟩ := K.exists_section hcol hX S.time_mem hs S.isGenericOver
    obtain ⟨g, hg, hmap⟩ := redraw S S' M hM hχ
    exact ⟨S', f ≫ g, comp _ S _ f g init.le le_rfl hf hg, by rw [hmap, Section.map_comp]⟩

end Canon.LinkCobordism.ColumnCut

end
