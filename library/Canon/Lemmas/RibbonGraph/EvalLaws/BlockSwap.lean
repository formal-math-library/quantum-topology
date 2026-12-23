/-
Two neighbouring coupons in the order of the feet of a cutting can be exchanged.
-/
import Canon.Lemmas.RibbonGraph.TailIndep.BlockPassCut
import Canon.Lemmas.RibbonGraph.TailIndep.NarrowCut
import Canon.Lemmas.RibbonGraph.TailIndep.ValIsotopy
import Canon.Lemmas.RibbonGraph.EvalLaws.PlugSplit
import Canon.Lemmas.RibbonGraph.TangleBridge.CableSlab
import Canon.Lemmas.RibbonGraph.TailIndep.BlockPassCable
import Canon.Lemmas.RibbonGraph.EvalLaws.BlockSwapPlug

/-!
# Exchanging two neighbouring coupons of a cutting

Let `X` be a cutting of a ribbon diagram without annuli in which the feet of the coupon `c'`
come directly after the feet of the coupon `c`. There is a cutting in which the two coupons are
exchanged in the order of the feet and which has the same value, for any morphisms put in at
the feet (`RibbonGraphB.Diagram.Cutting.exists_swap`).

The band of `c'` is first narrowed, so that its feet fit between the feet of `c` and what lies
to the left of them (`RibbonGraphB.Diagram.Cutting.exists_narrow_room`). Then the lower end of
the tail of `c'` is passed to the left in front of the feet of `c`
(`RibbonGraphB.Diagram.Cutting.pass`). The tangle of the new cut diagram is the tangle of the
old one on top of the cable of `c'` crossing over the strands of `c`, and the morphism put in
at the feet of `c` slides through this crossing
(`RibbonGraphB.Diagram.Cutting.val_pass`).
-/

open CategoryTheory MonoidalCategory Set Autonomous
open scoped Topology

universe v u

noncomputable section

namespace RibbonGraphB

open TangleB.RibbonCat

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V]

namespace Diagram

variable {A B : Boundary V} {D : Diagram A B}

namespace Cutting

open TailSystem

variable {l₁ l₂ : List (Fin D.graph.coupons)} {c c' : Fin D.graph.coupons} {m Δ : ℝ}

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- **Room for a pass.** If the feet of `c'` come directly after the feet of `c`, the band of
`c'` can be narrowed so that the block of its feet, moved by some `Δ` to the left, lies inside
the centre line, to the right of the points of the bottom of the diagram and of the feet of the
coupons before `c`, and to the left of the feet of `c`. -/
theorem exists_narrow_room (X : D.Cutting) (h : X.order = l₁ ++ c :: c' :: l₂) :
    ∃ (w : Fin D.graph.coupons → ℝ) (Δ : ℝ), 0 < Δ ∧
      0 < (X.tails.narrow w).footLeft c' - Δ ∧
      (∀ a ∈ A.pts, a.1.2 < (X.tails.narrow w).footLeft c' - Δ) ∧
      (X.tails.narrow w).footRight c' - Δ < (X.tails.narrow w).footLeft c ∧
      ∀ d ∈ l₁, (X.tails.narrow w).footRight d < (X.tails.narrow w).footLeft c' - Δ := by
  classical
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = X.tails := ⟨_, rfl⟩
  have hσ : τ.IsFootOrder (l₁ ++ c :: c' :: l₂) := by
    rw [hτ, ← h]
    exact X.isFootOrder
  have hr : τ.IsRightFooted := hτ ▸ X.isRightFooted
  rw [← hτ]
  have hlt : ∀ d, τ.footLeft d < τ.footRight d := fun d => by
    unfold footLeft footRight
    linarith [(τ d).halfWidth_pos]
  obtain ⟨-, hp⟩ := hσ
  rw [List.pairwise_append, List.pairwise_cons, List.pairwise_cons] at hp
  obtain ⟨-, ⟨hc, -, -⟩, hp₁₂⟩ := hp
  have hcc' : τ.footRight c < τ.footLeft c' := hc c' (by simp)
  have hne : c ≠ c' := by
    rintro rfl
    linarith [hlt c]
  -- a level to the left of the feet of `c` and to the right of everything before them
  obtain ⟨ρ, hρ0, hρF, hρA, hρl⟩ : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < τ.footLeft c ∧
      (∀ a ∈ A.pts, a.1.2 ≤ ρ) ∧ ∀ d ∈ l₁, τ.footRight d ≤ ρ := by
    obtain ⟨S, hS⟩ : ∃ S : Set ℝ, S = insert 0
        ((fun a : (ℝ × ℝ) × (ℝ × ℝ) × V × Bool => a.1.2) '' A.pts ∪
          (fun d => τ.footRight d) '' {d | d ∈ l₁}) := ⟨_, rfl⟩
    have hfin : S.Finite := by
      rw [hS]
      exact ((A.finite.image _).union ((List.finite_toSet l₁).image _)).insert 0
    have h0S : (0 : ℝ) ∈ S := by
      rw [hS]
      exact mem_insert _ _
    obtain ⟨ρ, hρS, hmax⟩ := Set.exists_max_image S id hfin ⟨0, h0S⟩
    refine ⟨ρ, hmax 0 h0S, ?_, fun a ha => hmax _ ?_, fun d hd => hmax _ ?_⟩
    · rw [hS] at hρS
      rcases hρS with rfl | ⟨a, ha, rfl⟩ | ⟨d, hd, rfl⟩
      · exact (τ c).foot_pos
      · exact hr a ha c
      · exact hp₁₂ d hd c (by simp)
    · rw [hS]
      exact mem_insert_of_mem _ (Or.inl ⟨a, ha, rfl⟩)
    · rw [hS]
      exact mem_insert_of_mem _ (Or.inr ⟨d, hd, rfl⟩)
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min ((τ.footLeft c - ρ) / 4) (τ c').halfWidth := ⟨_, rfl⟩
  have hε0 : 0 < ε := by
    rw [hε]
    exact lt_min (by linarith) (τ c').halfWidth_pos
  have hεw : ε ≤ (τ c').halfWidth := hε ▸ min_le_right _ _
  have hε4 : ε ≤ (τ.footLeft c - ρ) / 4 := hε ▸ min_le_left _ _
  obtain ⟨w, hw⟩ : ∃ w : Fin D.graph.coupons → ℝ, w = fun d => if d = c' then ε else 0 :=
    ⟨_, rfl⟩
  have hwc' : w c' = ε := by
    rw [hw]
    exact if_pos rfl
  have hwd : ∀ d, d ≠ c' → w d = 0 := fun d hd => by
    rw [hw]
    exact if_neg hd
  -- the blocks of the feet of the narrowed system
  have hother : ∀ d, d ≠ c' → (τ.narrow w).footLeft d = τ.footLeft d ∧
      (τ.narrow w).footRight d = τ.footRight d := by
    intro d hd
    have hh : ((τ d).narrow (w d)).halfWidth = (τ d).halfWidth := by
      change (τ d).narrowWidth (w d) = _
      rw [Tail.narrowWidth, hwd d hd, if_neg (lt_irrefl 0)]
    unfold footLeft footRight
    rw [narrow_apply, hh]
    exact ⟨rfl, rfl⟩
  have hself : (τ.narrow w).footLeft c' = (τ c').shift + (τ c').column - ε ∧
      (τ.narrow w).footRight c' = (τ c').shift + (τ c').column + ε := by
    have hh : ((τ c').narrow (w c')).halfWidth = ε := by
      rw [hwc']
      exact (τ c').narrow_halfWidth hε0 hεw
    unfold footLeft footRight
    rw [narrow_apply, hh]
    exact ⟨rfl, rfl⟩
  have hcentre : τ.footLeft c' < (τ c').shift + (τ c').column := by
    unfold footLeft
    linarith [(τ c').halfWidth_pos]
  refine ⟨w, (τ c').shift + (τ c').column - (ρ + τ.footLeft c) / 2, ?_, ?_, fun a ha => ?_, ?_,
    fun d hd => ?_⟩
  · linarith [hlt c]
  · rw [hself.1]
    linarith
  · rw [hself.1]
    linarith [hρA a ha]
  · rw [hself.2, (hother c hne).1]
    linarith
  · have hd' : d ≠ c' := by
      rintro rfl
      have := hp₁₂ d hd d (by simp)
      linarith [hlt d]
    rw [(hother d hd').2, hself.1]
    linarith [hρl d hd]

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- The separation of the passed system of tails of a cutting. -/
theorem isSeparated_pass (Y : D.Cutting) (hpass : Y.tails.IsPass c c' m Δ) :
    (TailSystem.pass hpass).IsSeparated :=
  (hpass.isFanClear_pass Y.isFanClear Y.isMonotone).isClear.isSeparated

/-- The cutting in which the lower end of the tail of `c'` is passed to the left in front of
the feet of `c`, which come directly before the feet of `c'`: in the order of the feet of the
new cutting the two coupons are exchanged. -/
def pass (Y : D.Cutting) (hpass : Y.tails.IsPass c c' m Δ)
    (hY : Y.order = l₁ ++ c :: c' :: l₂) : D.Cutting where
  tails := TailSystem.pass hpass
  order := l₁ ++ c' :: c :: l₂
  bottom := (TailSystem.pass hpass).bottom (Y.isSeparated_pass hpass)
  diagram := (exists_isCut_bottom (Y.isSeparated_pass hpass)).choose
  isFanClear := hpass.isFanClear_pass Y.isFanClear Y.isMonotone
  isMonotone := hpass.isMonotone_pass Y.isMonotone
  column_eq d := (hpass.pass_band_eq d).1.trans (Y.column_eq d)
  isRightFooted := hpass.isRightFooted_pass Y.isRightFooted
  isFootOrder := hpass.isFootOrder_pass (hY ▸ Y.isFootOrder)
  isCut := (exists_isCut_bottom (Y.isSeparated_pass hpass)).choose_spec
  colWord_bottom := (TailSystem.pass hpass).colWord_eq
    (hpass.isFootOrder_pass (hY ▸ Y.isFootOrder)) (hpass.isRightFooted_pass Y.isRightFooted) rfl

variable {θ : 𝟭 V ≅ 𝟭 V} (hθ : TensorCat.IsRibbon θ)

/-- **Passing a tail does not change the value.** In a diagram without annuli, the cutting in
which the lower end of the tail of `c'` is passed in front of the feet of `c` has the same
value as the given one, for any morphisms put in at the feet: the tangle of the new cut diagram
is the tangle of the old one on top of the cable of `c'` crossing over the strands of `c`, and
the morphism put in at the feet of `c` slides through this crossing. -/
theorem val_pass (hann : ∀ r, D.graph.annular r = false) (Y : D.Cutting)
    (hpass : Y.tails.IsPass c c' m Δ) (hY : Y.order = l₁ ++ c :: c' :: l₂)
    (p : ∀ c, 𝟙_ V ⟶ listObj signedObj (D.footWord c)) (hA : A.IsCentred) (hB : B.IsCentred) :
    (Y.pass hpass hY).val hθ p hA hB = Y.val hθ p hA hB := by
  have hσ : Y.tails.IsFootOrder (l₁ ++ c :: c' :: l₂) := hY ▸ Y.isFootOrder
  have hm := hpass.pos
  have hm2 := hpass.collar.lt
  obtain ⟨δ₁, hall, δa, hδa, -⟩ := Y.isCut.exists_width
  obtain ⟨δ₁', hall', δb, hδb, -⟩ := (Y.pass hpass hY).isCut.exists_width
  obtain ⟨δ₂, hδ₂, Hagree⟩ := hpass.exists_forall_agree
  obtain ⟨δ₃, hδ₃, Hvert⟩ := hpass.exists_forall_vertical Y.isMonotone hA
  obtain ⟨δ₄, hδ₄, Hmono⟩ := hpass.exists_forall_monotone Y.isMonotone hA
  obtain ⟨δ₅, hδ₅, Hpts⟩ := hpass.exists_forall_points Y.isMonotone hA
  have hδ₁ : 0 < δ₁ := hδa.1.trans hδa.2
  have hδ₁' : 0 < δ₁' := hδb.1.trans hδb.2
  -- one small splicing width for the two cuttings
  have hμ : 0 < min δ₁ (min δ₁' (min δ₂ (min δ₃ (min δ₄ δ₅)))) :=
    lt_min hδ₁ (lt_min hδ₁' (lt_min hδ₂ (lt_min hδ₃ (lt_min hδ₄ hδ₅))))
  obtain ⟨δ, hδ0, hlt⟩ : ∃ δ > 0, δ < min δ₁ (min δ₁' (min δ₂ (min δ₃ (min δ₄ δ₅)))) :=
    ⟨_, half_pos hμ, half_lt_self hμ⟩
  simp only [lt_min_iff] at hlt
  obtain ⟨h1, h1', h2, h3, h4, h5⟩ := hlt
  obtain ⟨E, hE⟩ := hall δ ⟨hδ0, h1⟩
  obtain ⟨E', hE'⟩ := hall' δ ⟨hδ0, h1'⟩
  have hcut : Y.tails.IsCut E := ⟨Y.isCut.pts_eq, δ₁, hall, δ, ⟨hδ0, h1⟩, hE⟩
  have hcut' : (Y.pass hpass hY).tails.IsCut E' :=
    ⟨(Y.pass hpass hY).isCut.pts_eq, δ₁', hall', δ, ⟨hδ0, h1'⟩, hE'⟩
  have hA₁ := Y.isCut.isCentred hA
  have hA₂ := (Y.pass hpass hY).isCut.isCentred hA
  -- the words of directions of the lines and of the cable
  have eL : (baseLine A ++ Y.tails.footLine l₁).map Prod.snd =
      (A.colWord ++ D.footWords l₁).map Prod.snd := by
    rw [List.map_append, List.map_append, map_snd_baseLine, map_snd_footLine]
  have eK : (Y.tails.footLine [c']).map Prod.snd = (D.footWord c').map Prod.snd := by
    rw [map_snd_footLine]
    exact congrArg (List.map Prod.snd) (List.append_nil _)
  have eM : (Y.tails.footLine [c]).map Prod.snd = (D.footWord c).map Prod.snd := by
    rw [map_snd_footLine]
    exact congrArg (List.map Prod.snd) (List.append_nil _)
  have eR : (Y.tails.footLine l₂).map Prod.snd = (D.footWords l₂).map Prod.snd :=
    map_snd_footLine _ _
  have htop : Y.bottom.signs = (A.colWord ++ D.footWords l₁).map Prod.snd ++
      ((D.footWord c).map Prod.snd ++ ((D.footWord c').map Prod.snd ++
        (D.footWords l₂).map Prod.snd)) := by
    rw [hA₁.signs_eq, Y.colWord_bottom, hY, D.footWords_append_cons]
    change (A.colWord ++ (D.footWords l₁ ++ (D.footWord c ++ (D.footWord c' ++
      D.footWords l₂)))).map Prod.snd = _
    simp only [List.map_append, List.append_assoc]
  have hbot : (Y.pass hpass hY).bottom.signs = (A.colWord ++ D.footWords l₁).map Prod.snd ++
      ((D.footWord c').map Prod.snd ++ ((D.footWord c).map Prod.snd ++
        (D.footWords l₂).map Prod.snd)) := by
    rw [hA₂.signs_eq, (Y.pass hpass hY).colWord_bottom]
    change (A.colWord ++ D.footWords (l₁ ++ c' :: c :: l₂)).map Prod.snd = _
    rw [D.footWords_append_cons]
    change (A.colWord ++ (D.footWords l₁ ++ (D.footWord c' ++ (D.footWord c ++
      D.footWords l₂)))).map Prod.snd = _
    simp only [List.map_append, List.append_assoc]
  -- the class of the cable crossing over the strands of `c`
  obtain ⟨g, hg⟩ : ∃ g : TangleB.FramedHom (Y.pass hpass hY).bottom.signs Y.bottom.signs,
      HEq g (TangleB.FramedHom.stacking.wordClass
        (braidSlabs ((A.colWord ++ D.footWords l₁).map Prod.snd) ((D.footWord c').map Prod.snd)
          ((D.footWord c).map Prod.snd) ((D.footWords l₂).map Prod.snd))
        (isPath_braidSlabs _ _ _ _)) :=
    ⟨cast (by rw [hbot, htop]) (TangleB.FramedHom.stacking.wordClass
        (braidSlabs ((A.colWord ++ D.footWords l₁).map Prod.snd) ((D.footWord c').map Prod.snd)
          ((D.footWord c).map Prod.snd) ((D.footWords l₂).map Prod.snd))
        (isPath_braidSlabs _ _ _ _)), cast_heq _ _⟩
  have hζ : 2 * m / 3 ≤ 5 * m / 6 := by linarith
  -- the tangle of the old cut diagram on top of the crossing is the tangle of the new one
  have hcomp : g.IsComp (E.tangleClass hcut.coupons_eq_zero hA₁ hB)
      (E'.tangleClass hcut'.coupons_eq_zero hA₂ hB) := by
    refine HasStrands.isComp_braidSlabs hE hE' _ _ (fun r => hann r) hA₁ hA₂ hB
      (ζ₀ := 3 * m / 4) (ζ := 5 * m / 6) (ζ₁ := m) (by linarith) (by linarith) (by linarith)
      (by linarith) (Hagree δ ⟨hδ0, h2⟩) (Hvert δ ⟨hδ0, h3⟩) (Hmono δ ⟨hδ0, h4⟩)
      (L := baseLine A ++ Y.tails.footLine l₁) (K := Y.tails.footLine [c'])
      (M := Y.tails.footLine [c]) (R := Y.tails.footLine l₂) (q := passCurve m Δ)
      (hpass.isCablePass hσ Y.isRightFooted hA hζ) (fun P hP => ?_) (hpass.passCurve_lt hζ)
      (hpass.left_lt hσ) (hpass.block_mem hζ) (hpass.lt_right hσ hζ) ?_ ?_ ?_
    · -- the points of the new cut diagram below the crossing
      refine (Hpts δ ⟨hδ0, h5⟩ P (by linarith)).trans (and_congr_right fun _ => ?_)
      rw [← or_assoc]
      refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
      · rintro (⟨a, ha, e1, e2⟩ | ⟨ℓ, hℓ, e1, e2⟩)
        · exact ⟨_, (hpass.mem_lines hσ).2 (Or.inl ⟨a, ha, rfl⟩), e1, e2⟩
        · exact ⟨_, (hpass.mem_lines hσ).2 (Or.inr ⟨ℓ, hℓ, rfl⟩), e1, e2⟩
      · rintro ⟨a, ha, e1, e2⟩
        rcases (hpass.mem_lines hσ).1 ha with ⟨a₀, ha₀, rfl⟩ | ⟨ℓ, hℓ, rfl⟩
        · exact Or.inl ⟨a₀, ha₀, e1, e2⟩
        · exact Or.inr ⟨ℓ, hℓ, e1, e2⟩
      · rintro ⟨ℓ, hℓ, e1, e2⟩
        refine ⟨_, mem_footLine.2 ⟨ℓ, List.mem_singleton.2 hℓ, rfl⟩, ?_, ?_⟩
        · rw [e1]
          change _ = 1 / 2 - -passBump m P.2.2
          ring
        · rw [e2]
          change _ = -(Δ * slideWeight m P.2.2) + (Y.tails.foot ℓ).1.2
          ring
      · rintro ⟨o, ho, e1, e2⟩
        obtain ⟨ℓ, hℓ, rfl⟩ := mem_footLine.1 ho
        refine ⟨ℓ, List.mem_singleton.1 hℓ, ?_, ?_⟩
        · rw [e1]
          change 1 / 2 - -passBump m P.2.2 = _
          ring
        · rw [e2]
          change -(Δ * slideWeight m P.2.2) + (Y.tails.foot ℓ).1.2 = _
          ring
    · rw [eL, eK, eM, eR]
      exact hbot
    · rw [eL, eK, eM, eR]
      exact htop
    · rw [eL, eK, eM, eR]
      exact hg
  -- the new cut diagram has no annuli
  have hannE' : ∀ r, E'.graph.annular r = false := fun r => by
    obtain ⟨r', rfl⟩ := hE'.exists_ribbon_eq r
    exact (annular_cast hE'.1 r').trans (hann r')
  rw [Y.val_eq_plugVal hθ p hA hB hcut, (Y.pass hpass hY).val_eq_plugVal hθ p hA hB hcut']
  have key : ∀ (σ : List (Fin D.graph.coupons)) (_ : Y.order = σ)
      (hw : Y.bottom.colWord = A.colWord ++ D.footWords σ),
      D.plugVal hθ p Y.order E hcut.coupons_eq_zero hA₁ hB Y.colWord_bottom =
        D.plugVal hθ p σ E hcut.coupons_eq_zero hA₁ hB hw := by
    rintro σ rfl hw
    rfl
  rw [key _ hY (hY ▸ Y.colWord_bottom)]
  exact D.plugVal_swap_of_isComp hθ p l₁ l₂ c c' _ _ hannE' hA₁ hA₂ hB _ _ hg hcomp

/-- **Exchanging two neighbouring coupons.** Let `X` be a cutting of a ribbon diagram without
annuli in which the feet of the coupon `c'` come directly after the feet of the coupon `c`.
There is a cutting with the two coupons exchanged in the order of the feet, and with the same
value, for any morphisms put in at the feet. -/
theorem exists_swap (hann : ∀ r, D.graph.annular r = false) (X : D.Cutting)
    (h : X.order = l₁ ++ c :: c' :: l₂) :
    ∃ X' : D.Cutting, X'.order = l₁ ++ c' :: c :: l₂ ∧
      ∀ (p : ∀ c, 𝟙_ V ⟶ listObj signedObj (D.footWord c)) (hA : A.IsCentred)
        (hB : B.IsCentred), X'.val hθ p hA hB = X.val hθ p hA hB := by
  obtain ⟨w, Δ, hΔ, h0, hright, hroom, hl₁⟩ := X.exists_narrow_room h
  have hσ : (X.narrow w).tails.IsFootOrder (l₁ ++ c :: c' :: l₂) :=
    h ▸ (X.narrow w).isFootOrder
  -- a collar of the diagram, flat when the bottom is centred
  obtain ⟨m₀, hm₀, hflat⟩ : ∃ m₀, D.IsCollar m₀ ∧ (A.IsCentred → ∀ r, ∀ t ∈ Icc (0 : ℝ) 1,
      (D.strand r t).2.2 ≤ m₀ → D.framing r t = (1, 0, 0)) := by
    by_cases hA : A.IsCentred
    · obtain ⟨m₀, hm₀, hflat⟩ := D.exists_flat_collar hA
      exact ⟨m₀, hm₀, fun _ => hflat⟩
    · obtain ⟨m₀, hm₀⟩ := D.exists_isCollar
      exact ⟨m₀, hm₀, fun hA' => absurd hA' hA⟩
  obtain ⟨m, hpass⟩ := (X.narrow w).tails.exists_isPass hσ hΔ h0 hright hroom hl₁ hm₀ hflat
  exact ⟨(X.narrow w).pass hpass h, rfl, fun p hA hB =>
    ((X.narrow w).val_pass hθ hann hpass h p hA hB).trans (X.val_narrow hθ w p hA hB)⟩

end Cutting

end Diagram

end RibbonGraphB

end
