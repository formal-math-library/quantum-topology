/-
The class of a framed tangle with the blackboard framing is the class of the word of its diagram.
-/
import Canon.Lemmas.Tangle.LevelCut
import Canon.Lemmas.Tangle.Ribbon.SlabClass

/-!
# The class of a blackboard tangle is the class of its word

A framed tangle with the blackboard framing and vertical ends whose diagram reads as a word of
slabs has the class of the word: the composite of the classes of its slabs
(`TangleB.FramedHom.Stacking.isClassOf_wordClass_of_isBlackboard`).  The tangle is cut at a
regular level above its lowest node; the lower part reads one slab and has the class of the
slab, and the upper part reads the rest of the word.
-/

open Set Autonomous Autonomous.WordCat

namespace TangleB

variable {a c : ℕ}

/-- **Cutting off the lowest node.**  A tangle whose diagram reads as a nonempty word has a
regular level, strictly inside the box, below which it reads the first slab and above which it
reads the rest of the word. -/
theorem IsMorseWord.exists_cut_cons {T : TangleB a c} {s : Slab RibbonCat.sig}
    {W : List (Slab RibbonCat.sig)} (h : T.IsMorseWord (s :: W)) :
    ∃ (ζ : ℝ) (l : List Bool), 0 < ζ ∧ ζ < T.height ∧ T.IsLevelWord 0 T.width ζ l ∧
      T.IsWordIn 0 T.width 0 ζ [] [s] ∧ T.IsWordIn 0 T.width ζ T.height [] W := by
  obtain ⟨zs, ws, hpw, hmem, hitems, hflat, hreg⟩ := h
  cases hitems with
  | nil => exact absurd hflat (List.cons_ne_nil _ _)
  | @cons z₁ w₁ zs' ws' hitem htail =>
    obtain ⟨s₁, hlay, rfl⟩ := isItemAt_nil_iff.1 hitem
    have e : s = s₁ ∧ W = ws'.flatten := by
      rw [List.flatten_cons, List.singleton_append] at hflat
      exact List.cons.inj hflat
    obtain ⟨rfl, rfl⟩ := e
    have hz₁ := hmem z₁ List.mem_cons_self
    rw [List.pairwise_cons] at hpw
    -- a level between the lowest node and the next one
    obtain ⟨ζ, h1, h2, h3⟩ : ∃ ζ, z₁ < ζ ∧ ζ < T.height ∧ ∀ z ∈ zs', ζ < z := by
      cases zs' with
      | nil =>
        exact ⟨(z₁ + T.height) / 2, by linarith [hz₁.2], by linarith [hz₁.2],
          fun z hz => absurd hz List.not_mem_nil⟩
      | cons z₂ zs'' =>
        have h12 := hpw.1 z₂ List.mem_cons_self
        have hz₂ := hmem z₂ (List.mem_cons_of_mem _ List.mem_cons_self)
        refine ⟨(z₁ + z₂) / 2, by linarith, by linarith [hz₂.2], fun z hz => ?_⟩
        rcases List.mem_cons.1 hz with rfl | hz
        · linarith
        · have := (List.pairwise_cons.1 hpw.2).1 z hz
          linarith
    have hnot : ζ ∉ z₁ :: zs' := by
      intro hmem'
      rcases List.mem_cons.1 hmem' with rfl | hmem'
      · exact lt_irrefl _ h1
      · exact lt_irrefl _ (h3 ζ hmem')
    obtain ⟨⟨l, hl⟩, -⟩ := hreg ζ ⟨(hz₁.1.trans h1).le, h2.le⟩ hnot
    refine ⟨ζ, l, hz₁.1.trans h1, h2, hl,
      ⟨[z₁], [[s]], List.pairwise_singleton _ _, fun z hz => ?_, List.Forall₂.cons hitem .nil,
        rfl, fun z hz hn => ?_⟩,
      ⟨zs', ws', hpw.2, fun z hz => ⟨h3 z hz, (hmem z (List.mem_cons_of_mem _ hz)).2⟩, htail,
        rfl, fun z hz hn => ?_⟩⟩
    · rw [List.mem_singleton.1 hz]
      exact ⟨hz₁.1, h1⟩
    · refine hreg z ⟨hz.1, hz.2.trans h2.le⟩ fun hmem' => ?_
      rcases List.mem_cons.1 hmem' with rfl | hmem'
      · exact hn List.mem_cons_self
      · exact absurd hz.2 (not_le.2 (h3 z hmem'))
    · refine hreg z ⟨(hz₁.1.trans h1).le.trans hz.1, hz.2⟩ fun hmem' => ?_
      rcases List.mem_cons.1 hmem' with rfl | hmem'
      · exact absurd hz.1 (not_le.2 h1)
      · exact hn hmem'

namespace FramedHom.Stacking

variable (G : Stacking)

/-- The class of a framed tangle with the blackboard framing and vertical ends is the class of
every word of its diagram that starts at its word on the bottom line. -/
theorem isClassOf_wordClass_of_botWord_eq :
    ∀ (W : List (Slab RibbonCat.sig)) {a c : ℕ} (T : FramedTangleB a c), T.IsBlackboard →
      T.toTangleB.HasVerticalEnds → T.toTangleB.IsMorseWord W → ∀ {v w : List Bool}
      (hp : IsPath v W w), T.botWord = v → (G.wordClass W hp).IsClassOf T
  | [], a, c, T, hT, _, hW, v, w, hp, hbot => by
    have e : v = w := hp
    subst e
    subst hbot
    exact isClassOf_strands_of_isMorseWord_nil hT hW
  | s :: W, a, c, T, hT, hv, hW, v, w, hp, hbot => by
    obtain ⟨ζ, l, hζ0, hζ1, hl, hlow, hup⟩ := hW.exists_cut_cons
    obtain ⟨T', hiso, hvert, hflat, hv', h0', h1', -, -, hbb', hwin⟩ :=
      FramedTangleB.exists_fixedEndIsotopic_isVerticalAt_of_isWordIn hv (hT.isFlatAt 0)
        (hT.isFlatAt _) hW ⟨hζ0, hζ1⟩ hl
    have hT' := hbb' hT
    have hh : T'.height = T.height := hiso.toTangleB.height_eq.symm
    have hwd : T'.width = T.width := hiso.toTangleB.width_eq.symm
    have hlow' : T'.toTangleB.IsWordIn 0 T'.width 0 ζ [] [s] := by
      rw [hwd]
      exact hwin _ _ _ hlow
    have hup' : T'.toTangleB.IsWordIn 0 T'.width ζ T'.height [] W := by
      rw [hwd, hh]
      exact hwin _ _ _ hup
    obtain ⟨a₁, c₁, a₂, c₂, T₁, T₂, hprod, hv₁, -, -, -, -, -, hw₂, hw₁, hbb⟩ :=
      FramedTangleB.exists_isProduct_of_isVerticalAt hv' h0' (hh ▸ h1') ⟨hζ0, hh ▸ hζ1⟩ hvert
        hflat hlow' hup'
    obtain ⟨hb₁, hb₂⟩ := hbb hT'
    obtain ⟨rfl, hp2⟩ := hp
    -- the lower part has the class of the slab, the upper part the class of the rest
    have hc₂ : (G.slabClass s).IsClassOf T₂ := G.isClassOf_slabClass hb₂ hw₂
    have hbot₁ : T₁.botWord = s.tgt := hprod.1.botWord_eq_topWord.trans hc₂.1.2
    have hc₁ : (G.wordClass W hp2).IsClassOf T₁ :=
      isClassOf_wordClass_of_botWord_eq W T₁ hb₁ hv₁ hw₁ hp2 hbot₁
    have hT'e : T'.HasEnds s.src w :=
      ⟨hprod.1.botWord_eq.trans hc₂.1.1, hprod.1.topWord_eq.trans hc₁.1.2⟩
    have hcomp : FramedHom.mk T' hT'e = G.comp (G.slabClass s) (G.wordClass W hp2) :=
      (G.isComp_iff _ _ _).1
        ⟨_, _, _, _, _, _, T₂, T₁, T', hc₂, hc₁, FramedHom.isClassOf_mk _ _, hprod⟩
    have hcl : (G.comp (G.slabClass s) (G.wordClass W hp2)).IsClassOf T' :=
      hcomp ▸ FramedHom.isClassOf_mk T' hT'e
    exact hcl.of_freeEndIsotopic hiso.isotopic.freeEndIsotopic.symm

/-- **The class of a blackboard tangle is the class of its word.**  A framed tangle with the
blackboard framing and vertical ends whose diagram reads as the word `W` has the class of `W`:
the composite of the classes of the slabs of `W`. -/
theorem isClassOf_wordClass_of_isBlackboard {T : FramedTangleB a c} (hT : T.IsBlackboard)
    (hv : T.toTangleB.HasVerticalEnds) {W : List (Slab RibbonCat.sig)}
    (hW : T.toTangleB.IsMorseWord W) : (G.wordClass W hW.isPath).IsClassOf T :=
  G.isClassOf_wordClass_of_botWord_eq W T hT hv hW hW.isPath rfl

end FramedHom.Stacking

end TangleB
