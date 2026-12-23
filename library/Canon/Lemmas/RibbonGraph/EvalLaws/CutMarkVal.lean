/-
The value of a cutting as the value of the cut diagram with a cup put in at the feet of a mark.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.CupJoinClass
import Canon.Lemmas.RibbonGraph.EvalLaws.CupJoinExists
import Canon.Lemmas.RibbonGraph.EvalLaws.CutPlug
import Canon.Lemmas.RibbonGraph.EvalLaws.FootCount
import Canon.Lemmas.RibbonGraph.EvalLaws.MarkFeet

/-!
# The value of a cutting with a cup at the feet of a mark

Let `V` be a ribbon category, `W` a `V`-coloured ribbon diagram between centred boundaries and
`c` a mark of `W`: a coupon coloured by an identity with one ribbon on each base. In a cutting
of `W` the two feet of the mark are next to each other on the bottom of the cut diagram, and the
plug of the mark is the value of a cup. So the two ribbons that end at these feet can be joined
by a cup, and the value of the cutting is the value of the diagram so obtained, with the plugs
of the other coupons put in.

* `RibbonGraphB.Diagram.IsMark.exists_isCupJoin_val`: the value of a cutting is the value of
  the cut diagram with a cup put in at the two feet of a mark, after the plugs of the other
  coupons.
-/

open CategoryTheory MonoidalCategory Set Autonomous Autonomous.WordCat

universe v u

noncomputable section

namespace RibbonGraphB

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V]

namespace Diagram

variable {A B : Boundary V} {θ : 𝟭 V ≅ 𝟭 V} (hθ : TensorCat.IsRibbon θ)

/-- **The value of a cutting with a cup at the feet of a mark.** Let `c` be a mark of the
diagram `W` whose two legs are bases of different ribbons, let `X` be a cutting of `W`, and let
`σ₁` and `σ₂` be the lists of the coupons before and after `c` in the order of the feet. For
every small splicing width `δ`, every diagram `G` with the ribbons of `W` cut along the tails
of `X` and every centred boundary `A''` that consists of the points of the bottom of `G` other
than the two feet of the mark, there are a site for a cup at the two feet, below the margin of
the tail of the mark, and a diagram `E` over `A''` that is `G` with the cup put in, such that
the value of the cutting is the value of `E` after the plugs of the coupons other than `c`. -/
theorem IsMark.exists_isCupJoin_val {W : Diagram A B} {c : Fin W.graph.coupons} {x₀ x₁ : ℝ}
    (hm : W.IsMark c x₀ x₁) (hann : ∀ ρ, W.graph.annular ρ = false)
    (hne : ∀ b t : Fin W.graph.ribbons × Bool, W.graph.legs c false = [b] →
      W.graph.legs c true = [t] → b.1 ≠ t.1)
    (X : W.Cutting) {σ₁ σ₂ : List (Fin W.graph.coupons)} (hσ : X.order = σ₁ ++ c :: σ₂)
    (i : Fin (W.graph.legs c false).length) (j : Fin (W.graph.legs c true).length)
    (hA : A.IsCentred) (hB : B.IsCentred) :
    ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioo 0 δ₀, ∀ (G : Diagram X.bottom B)
      (hG : G.HasStrands W.graph.cut (X.tails.cutStrand δ) (X.tails.cutFraming δ))
      {A'' : Boundary V} (hA'' : A''.IsCentred)
      (_ : ∀ a, a ∈ A''.pts ↔ a ∈ X.bottom.pts ∧ a.1 ≠ (X.tails.foot ⟨c, false, i⟩).1 ∧
        a.1 ≠ (X.tails.foot ⟨c, true, j⟩).1)
      (hw : A''.colWord = A.colWord ++ W.footWords (σ₁ ++ σ₂)),
      ∃ (z₀ z₁ d : ℝ) (E : Diagram A'' B), z₁ < (X.tails c).margin ∧
        G.IsCupSite (hG.ribbon (W.graph.legEnd ⟨c, false, i⟩).1)
          (hG.ribbon (W.graph.legEnd ⟨c, true, j⟩).1) (W.graph.legEnd ⟨c, false, i⟩).2
          (W.graph.legEnd ⟨c, true, j⟩).2
          (X.tails.legSpeed ⟨c, false, i⟩ * X.tails.cutScale (W.graph.legEnd ⟨c, false, i⟩).1)
          (X.tails.legSpeed ⟨c, true, j⟩ * X.tails.cutScale (W.graph.legEnd ⟨c, true, j⟩).1)
          ((X.tails c).shift + X.tails.legColumn ⟨c, false, i⟩)
          ((X.tails c).shift + X.tails.legColumn ⟨c, true, j⟩) z₀ z₁ d ∧
        ∃ hE : G.IsCupJoin (hG.ribbon (W.graph.legEnd ⟨c, false, i⟩).1)
          (hG.ribbon (W.graph.legEnd ⟨c, true, j⟩).1) (W.graph.legEnd ⟨c, false, i⟩).2
          (W.graph.legEnd ⟨c, true, j⟩).2
          (X.tails.legSpeed ⟨c, false, i⟩ * X.tails.cutScale (W.graph.legEnd ⟨c, false, i⟩).1)
          (X.tails.legSpeed ⟨c, true, j⟩ * X.tails.cutScale (W.graph.legEnd ⟨c, true, j⟩).1)
          ((X.tails c).shift + X.tails.legColumn ⟨c, false, i⟩)
          ((X.tails c).shift + X.tails.legColumn ⟨c, true, j⟩) z₀ z₁ d E,
          X.val hθ (W.plug θ) hA hB =
            W.plugInsert (W.plug θ) (σ₁ ++ σ₂) hw ≫ E.freeVal hθ hE.coupons hA'' hB := by
  obtain ⟨δ₁, hall, δ', hδ', -⟩ := X.isCut.exists_width
  have hsp₀ := X.tails.legSpeed_pos ⟨c, false, i⟩
  have hsp₁ := X.tails.legSpeed_pos ⟨c, true, j⟩
  have hw₀ := (X.tails c).halfWidth_pos
  have hc₀ := hm.legColumn_bottom X.tails i
  have hc₁ := hm.legColumn_top X.tails j
  refine ⟨min δ₁ (min (1 / (6 * X.tails.legSpeed ⟨c, false, i⟩))
    (1 / (6 * X.tails.legSpeed ⟨c, true, j⟩))),
    lt_min (hδ'.1.trans hδ'.2) (lt_min (by positivity) (by positivity)), ?_⟩
  intro δ hδ G hG A'' hA'' hpts hw
  have hδ₀ : 2 * δ * X.tails.legSpeed ⟨c, false, i⟩ ≤ 1 / 3 := by
    have h := hδ.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    rw [lt_div_iff₀ (by positivity)] at h
    linarith
  have hδ₁ : 2 * δ * X.tails.legSpeed ⟨c, true, j⟩ ≤ 1 / 3 := by
    have h := hδ.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    rw [lt_div_iff₀ (by positivity)] at h
    linarith
  -- the cutting along the same tails whose cut diagram is `G`
  have hcut : X.tails.IsCut G :=
    ⟨X.isCut.pts_eq, δ₁, hall, δ, ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩, hG⟩
  have hval : X.val hθ (W.plug θ) hA hB =
      Cutting.val hθ { X with diagram := G, isCut := hcut } (W.plug θ) hA hB :=
    Cutting.val_eq_of_tails_eq hθ (X := X) (X' := { X with diagram := G, isCut := hcut })
      rfl rfl _ hA hB
  -- the site of the cup
  have hne' : (W.graph.legEnd ⟨c, false, i⟩).1 ≠ (W.graph.legEnd ⟨c, true, j⟩).1 := by
    obtain ⟨b, t, hb, ht, -⟩ := hm.exists_legs
    have hb' : W.graph.legEnd ⟨c, false, i⟩ = b := by
      have h : W.graph.legEnd ⟨c, false, i⟩ ∈ W.graph.legs c false := W.graph.legEnd_mem _
      rw [hb] at h
      exact List.mem_singleton.1 h
    have ht' : W.graph.legEnd ⟨c, true, j⟩ = t := by
      have h : W.graph.legEnd ⟨c, true, j⟩ ∈ W.graph.legs c true := W.graph.legEnd_mem _
      rw [ht] at h
      exact List.mem_singleton.1 h
    rw [hb', ht']
    exact hne b t hb ht
  obtain ⟨z₁, hz₁, hz₁m, hflat, hsite⟩ := hm.exists_isCupSite X.tails
    (ℓ₀ := ⟨c, false, i⟩) (ℓ₁ := ⟨c, true, j⟩) rfl rfl rfl rfl hne' hA X.isCut.pts_eq
    (X.forall_le_or_le_of_isMark hm i j) hδ.1 hδ₀ hδ₁ hG
  have hS := hsite (z₁ / 3) (min ((X.tails c).halfWidth / 2) (z₁ / 3)) (by positivity)
    (lt_min (by positivity) (by positivity)) (min_le_left _ _)
    (by linarith [min_le_right ((X.tails c).halfWidth / 2) (z₁ / 3)])
  have h0 : G.graph.coupons = 0 := hcut.coupons_eq_zero
  obtain ⟨E, hE⟩ := hS.exists_isCupJoin h0 hpts
  refine ⟨_, z₁, _, E, hz₁m, hS, hE, ?_⟩
  obtain ⟨L, R, s, f, hL, e₁, e₂, hf, hcomp⟩ :=
    hS.exists_isComp_tangleClass h0 (hcut.isCentred hA) hB hA'' hflat hE
  -- the diagram with the cup has no annular ribbons
  have hGann : ∀ r, G.graph.annular r = false := by
    intro r
    obtain ⟨r', rfl⟩ := hG.exists_ribbon_eq r
    exact (annular_cast hG.1 r').trans (hann r')
  have hEann : ∀ r, E.graph.annular r = false := by
    obtain ⟨ρ₀, ι, h₀, -, -, hι⟩ := hE.exists_ribbons
    intro r
    by_cases hr : r = ρ₀
    · rw [hr, h₀]
    · have h := (hι (ι.symm ⟨r, hr⟩)).1
      rw [Equiv.apply_symm_apply] at h
      exact h.trans (hGann _)
  -- the points to the left of the site
  have hmin : ∀ ℓ' : W.graph.Leg, ℓ'.coupon = c →
      (X.tails.foot ⟨c, false, i⟩).1.2 ≤ (X.tails.foot ℓ').1.2 := by
    rintro ⟨c', top, k⟩ rfl
    rw [TailSystem.foot_fst_snd, TailSystem.foot_fst_snd, hc₀]
    cases top
    · rw [hm.legColumn_bottom X.tails k]
    · rw [hm.legColumn_top X.tails k]
      linarith
  have hset : {a | a ∈ A''.pts ∧
      a.1.2 < (X.tails c).shift + X.tails.legColumn ⟨c, false, i⟩} =
      {a | a ∈ X.bottom.pts ∧ a.1.2 < (X.tails.foot ⟨c, false, i⟩).1.2} := by
    ext a
    constructor
    · exact fun h => ⟨((hpts a).1 h.1).1, h.2⟩
    · intro h
      have h₂ : a.1.2 < (X.tails c).shift + X.tails.legColumn ⟨c, false, i⟩ := h.2
      refine ⟨(hpts a).2 ⟨h.1, fun heq => ?_, fun heq => ?_⟩, h₂⟩
      · rw [heq] at h₂
        exact lt_irrefl _ h₂
      · rw [heq] at h₂
        exact lt_irrefl _ (h₂.trans hS.lt)
  rw [hset, X.ncard_lt_foot hσ ⟨c, false, i⟩ rfl hmin] at hL
  rw [hval]
  exact Cutting.val_eq_of_isComp_cup hθ { X with diagram := G, isCut := hcut } hm hσ hw E
    hE.coupons hEann hA hA'' hB hL e₁ e₂ f hf hcomp

end Diagram

end RibbonGraphB

end
