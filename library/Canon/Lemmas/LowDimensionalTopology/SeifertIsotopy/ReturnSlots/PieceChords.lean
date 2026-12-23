/-
The pieces of a part as pieces of a band.
-/
import Canon.Lemmas.LowDimensionalTopology.SeifertIsotopy.ReturnSlots.BandPiece
import Canon.Lemmas.LowDimensionalTopology.SeifertIsotopy.ReturnSlots.Chords
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.ReturnClasses
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.TwistPieces

/-!
# The pieces of a part over one strip

Let no passage of a part join two spots, let there be a level, and let a piece cross at most one
strip. Moved into one strip it is a chord across, or one back between neighbouring gaps, or two
that meet on the glued slits, one of them back to a gap beside its spot. So it is a piece of the
band, and its winding is read from the strips crossed and the step between the holes of its ends.

## Main results

* `Manifold3.SeifertIsotopy.LevelFrame.IsTautCircle.exists_bandPiece`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function
open scoped Real

noncomputable section

namespace Manifold3.SeifertIsotopy.LevelFrame

open Blowup

variable {M : Type*} [TopologicalSpace M] [T2Space M] {L A A' D D' : Set M} {α β : Fin 3 → ℤ}
  {F : LevelFrame L A A' D D' α β} {γ : C(ℝ, L)} {k : ℤ} {τ τ' : ℝ} {r : Bool} {G G' n : ℤ}
  {g g' h : ℝ}

/-- The place of a time is the given one, up to periods. -/
private def AtPlace (F : LevelFrame L A A' D D' α β) (γ : C(ℝ, L)) (k : ℤ) (τ a : ℝ) : Prop :=
  ∃ m : ℤ, F.dividingPlace k (γ τ) = a + m

/-- A piece of the band between two times, with the strips crossed and the step of the holes
from the first time to the second. -/
private def HasPiece (F : LevelFrame L A A' D D' α β) (γ : C(ℝ, L)) (k : ℤ) (τ τ' : ℝ)
    (x₀ y₀ : ℤ) : Prop :=
  ∃ x y a b, IsBandPiece (F.arcEnds γ k false true) (F.backEnds γ k) x y a b ∧
    ((AtPlace F γ k τ a ∧ AtPlace F γ k τ' b ∧ x₀ = x ∧ y₀ = y) ∨
      (AtPlace F γ k τ' a ∧ AtPlace F γ k τ b ∧ x₀ = -x ∧ y₀ = -y))

omit [T2Space M] in
private theorem HasPiece.symm {x₀ y₀ : ℤ} (h : HasPiece F γ k τ τ' x₀ y₀) :
    HasPiece F γ k τ' τ (-x₀) (-y₀) := by
  obtain ⟨x, y, a, b, hp, ⟨h₁, h₂, h₃, h₄⟩ | ⟨h₁, h₂, h₃, h₄⟩⟩ := h
  exacts [⟨x, y, a, b, hp, .inr ⟨h₁, h₂, by omega, by omega⟩⟩,
    ⟨x, y, a, b, hp, .inl ⟨h₁, h₂, by omega, by omega⟩⟩]

omit [T2Space M] in
/-- The place, read on the edge. -/
private def edgePlace (r : Bool) (G : ℤ) (g : ℝ) : ℝ :=
  bif r then -(g - G - 3 / 4) else g - G - 3 / 4

/-- The end of an arc in a gap. -/
private theorem IsBandArc.exists_gap_end {u w : ℝ} {c : ℝ → ℂ} {e : ℝ → ℝ × ℝ}
    (h : F.IsBandArc γ k u w c e) (hτ : τ = u ∨ τ = w) (hs : c τ ∉ spots) :
    ∃ r g, ∃ G : ℤ, e τ = (edgeX k r, g) ∧ g - G ∈ Ioo (3 / 4 : ℝ) (5 / 4) ∧
      ⌊(c τ).im⌋ = G ∧ (c τ).re = edgeX k r ∧ AtPlace F γ k τ (edgePlace r G g) := by
  have hτI : τ ∈ Icc u w := by
    rcases hτ with rfl | rfl
    exacts [left_mem_Icc.2 h.lt.le, right_mem_Icc.2 h.lt.le]
  have hside : c τ ∈ stripSides k := by
    rcases hτ with rfl | rfl
    exacts [h.left_mem, h.right_mem]
  obtain ⟨r, hr⟩ := exists_edgeX_of_mem hside
  have hgap := isGap_of_notMem_spots (hr.trans (edgeX_eq k r)) hs
  refine ⟨r, (liftPoint (c τ)).2, ⌊(c τ).im⌋, ?_, ?_, rfl, hr, ?_⟩
  · rw [h.eq_liftPoint hτI hs]
    exact Prod.ext hr rfl
  · exact liftPoint_sub_mem (hr.trans (edgeX_eq k r)) hgap
  · have e : F.dividingPlace k (γ τ) = stripPlace k (c τ) := by
      rw [h.toIsPassage.eq_chart_end hτ hs, F.dividingPlace_chart k hs]
    unfold AtPlace
    rw [e, stripPlace_edge hr, edgePlace]
    refine ⟨-⌊(if r then -1 else 1) * ((liftPoint (c τ)).2 - ⌊(c τ).im⌋ - 3 / 4)⌋, ?_⟩
    cases r <;> simp <;> rw [Int.fract] <;> ring_nf

omit [T2Space M] in
/-- The start of a piece across with a turn to a gap. -/
private theorem exists_start (hh : h - n ∈ Ioo (1 / 4 : ℝ) (3 / 4))
    (hg : g - G ∈ Ioo (3 / 4 : ℝ) (5 / 4)) (hG : G = n - 1 ∨ G = n)
    (hback : (h, g) ∈ F.arcEnds γ k r r) :
    ∃ σ : ℝ, IsBandStart (F.backEnds γ k) r h G σ ∧ ∃ m : ℤ, -(g - G - 3 / 4) = σ + m := by
  rcases hG with rfl | rfl
  · refine ⟨_, .inr ⟨g, hg, .inr ⟨by simpa using hh, ⟨F.arcEnds_swap hback, ?_⟩, rfl⟩⟩, -1, ?_⟩
    · push_cast at hg ⊢
      show g < h
      linarith [hg.2, hh.1]
    · push_cast
      ring
  · exact ⟨_, .inr ⟨g, hg, .inl ⟨hh, ⟨hback, show h < g by linarith [hg.1, hh.2]⟩, rfl⟩⟩, 0,
      by simp⟩

omit [T2Space M] in
/-- A piece that is one arc across. -/
private theorem hasPiece_across (hg : g - G ∈ Ioo (3 / 4 : ℝ) (5 / 4))
    (hg' : g' - G' ∈ Ioo (3 / 4 : ℝ) (5 / 4)) (harc : (g, g') ∈ F.arcEnds γ k false true)
    (hτ : AtPlace F γ k τ (edgePlace false G g)) (hτ' : AtPlace F γ k τ' (edgePlace true G' g')) :
    HasPiece F γ k τ τ' 1 (G' - G) := by
  obtain ⟨m, hm⟩ := hτ'
  refine ⟨1, G' - G, g - G - 3 / 4, 1 - (g' - G' - 3 / 4),
    .inl ⟨rfl, _, harc, G, G', _, .inl ⟨hg, rfl⟩, .inl ⟨hg', rfl⟩, rfl, rfl⟩,
    .inl ⟨hτ, ⟨m - 1, ?_⟩, rfl, rfl⟩⟩
  rw [hm, edgePlace, cond_true]
  push_cast
  ring

omit [T2Space M] in
/-- A piece of an arc back to a spot and one across from the other side of its crossing. -/
private theorem hasPiece_turn (hh : h - n ∈ Ioo (1 / 4 : ℝ) (3 / 4))
    (hg : g - G ∈ Ioo (3 / 4 : ℝ) (5 / 4)) (hG : G = n - 1 ∨ G = n)
    (hg' : g' - G' ∈ Ioo (3 / 4 : ℝ) (5 / 4)) (hback : (h, g) ∈ F.arcEnds γ k r r)
    (hacross : (h, g') ∈ F.arcEnds γ k (!r) r) (hτ : AtPlace F γ k τ (edgePlace r G g))
    (hτ' : AtPlace F γ k τ' (edgePlace r G' g')) :
    HasPiece F γ k τ τ' (if r then 1 else -1) (G' - G) := by
  obtain ⟨σ, hσ, l, hl⟩ := exists_start hh hg hG hback
  obtain ⟨m, hm⟩ := hτ
  obtain ⟨m', hm'⟩ := hτ'
  cases r
  · refine ⟨1, G - G', g' - G' - 3 / 4, 1 - σ,
      .inl ⟨rfl, _, F.arcEnds_swap hacross, G', G, σ, .inl ⟨hg', rfl⟩, hσ, rfl, rfl⟩,
      .inr ⟨⟨m', hm'⟩, ⟨m - 1 - l, ?_⟩, by simp, by ring⟩⟩
    rw [hm, edgePlace, cond_false]
    push_cast
    linarith
  · refine ⟨1, G' - G, σ, 1 - (g' - G' - 3 / 4),
      .inl ⟨rfl, _, hacross, G, G', _, hσ, .inl ⟨hg', rfl⟩, rfl, rfl⟩,
      .inl ⟨⟨m + l, ?_⟩, ⟨m' - 1, ?_⟩, by simp, rfl⟩⟩
    · rw [hm, edgePlace, cond_true]
      push_cast
      linarith
    · rw [hm', edgePlace, cond_true]
      push_cast
      ring

omit [T2Space M] in
/-- The places of the ends of a piece round a slit. -/
private theorem loop_places {r' : Bool} (hτ : AtPlace F γ k τ (edgePlace r (n - 1) g))
    (hτ' : AtPlace F γ k τ' (edgePlace r' n g')) :
    AtPlace F γ k τ (bif r then 1 - (g + (-n : ℤ) + 1 / 4) else g + (-n : ℤ) + 1 / 4) ∧
      AtPlace F γ k τ'
        (bif r' then 1 - (g' + (-n : ℤ) - 3 / 4) else 1 + (g' + (-n : ℤ) - 3 / 4)) := by
  obtain ⟨m, hm⟩ := hτ
  obtain ⟨m', hm'⟩ := hτ'
  constructor
  · refine ⟨bif r then m - 1 else m, ?_⟩
    cases r <;> simp [edgePlace] at hm ⊢ <;> linarith
  · refine ⟨m' - 1, ?_⟩
    cases r' <;> simp [edgePlace] at hm' ⊢ <;> linarith

omit [T2Space M] in
/-- A piece that is one arc back, between the gaps beside a spot. -/
private theorem hasPiece_back (hg : g - (n - 1 : ℤ) ∈ Ioo (3 / 4 : ℝ) (5 / 4))
    (hg' : g' - n ∈ Ioo (3 / 4 : ℝ) (5 / 4)) (hback : (g, g') ∈ F.arcEnds γ k r r)
    (hτ : AtPlace F γ k τ (edgePlace r (n - 1) g)) (hτ' : AtPlace F γ k τ' (edgePlace r n g')) :
    HasPiece F γ k τ τ' 0 1 := by
  push_cast at hg
  obtain ⟨h₁, h₂⟩ := loop_places hτ hτ'
  refine ⟨0, 1, _, _, .inr ⟨rfl, rfl, r, r, g' + (-n : ℤ), g + (-n : ℤ), ?_, ?_, rfl, rfl,
    .inl ⟨rfl, F.arcEnds_add hback (-n), ?_⟩⟩, .inl ⟨h₁, h₂, rfl, rfl⟩⟩
  · push_cast; constructor <;> linarith [hg.1, hg.2]
  · push_cast; constructor <;> linarith [hg'.1, hg'.2]
  · push_cast; linarith [hg.2, hg'.1]

omit [T2Space M] in
/-- A piece of two arcs back that meet on the slits. -/
private theorem hasPiece_round (hh : h - n ∈ Ioo (1 / 4 : ℝ) (3 / 4))
    (hg : g - (n - 1 : ℤ) ∈ Ioo (3 / 4 : ℝ) (5 / 4)) (hg' : g' - n ∈ Ioo (3 / 4 : ℝ) (5 / 4))
    (hlow : (h, g) ∈ F.arcEnds γ k r r) (hhigh : (h, g') ∈ F.arcEnds γ k (!r) (!r))
    (hτ : AtPlace F γ k τ (edgePlace r (n - 1) g))
    (hτ' : AtPlace F γ k τ' (edgePlace (!r) n g')) : HasPiece F γ k τ τ' 0 1 := by
  push_cast at hg
  obtain ⟨h₁, h₂⟩ := loop_places hτ hτ'
  refine ⟨0, 1, _, _, .inr ⟨rfl, rfl, r, !r, g' + (-n : ℤ), g + (-n : ℤ), ?_, ?_, rfl, rfl,
    .inr ⟨rfl, h + (-n : ℤ), ?_, ⟨F.arcEnds_add (F.arcEnds_swap hlow) (-n), ?_⟩,
      F.arcEnds_add hhigh (-n), ?_⟩⟩, .inl ⟨h₁, h₂, rfl, rfl⟩⟩
  · push_cast; constructor <;> linarith [hg.1, hg.2]
  · push_cast; constructor <;> linarith [hg'.1, hg'.2]
  · push_cast; constructor <;> linarith [hh.1, hh.2]
  · push_cast; linarith [hg.2, hh.1]
  · push_cast; linarith [hg'.1, hh.2]

namespace IsTautCircle

variable (hT : F.IsTautCircle γ)
include hT

/-- A passage back from a spot ends beside it. -/
private theorem floor_of_back {j₀ : ℤ} (hj : HasLevel (F.crossingEnds γ k) j₀) {u w : ℝ}
    {c : ℝ → ℂ} (hc : F.IsPassage γ k u w c) {t t' : ℝ} (hends : t = u ∧ t' = w ∨ t = w ∧ t' = u)
    (hs : c t ∈ spots) (hns : c t' ∉ spots) (hn : (c t).im = n) (hre : (c t').re = (c t).re) :
    ⌊(c t').im⌋ = n - 1 ∨ ⌊(c t').im⌋ = n := by
  have e := (hc.step_of_spot hT.isCrossingCircle hT.cross_dividing hj (hT.notNull _ _ _ _ hc)
    hends hs 0 0).2 hns
  simp only [endHeight_of_notMem _ hns, endHeight_of_mem _ hs, hre, hn] at e
  rcases e with e | e
  · left
    exact_mod_cast (show (⌊(c t').im⌋ : ℝ) = ((n - 1 : ℤ) : ℝ) by push_cast; linarith)
  · right
    rw [mem_singleton_iff] at e
    exact_mod_cast (show (⌊(c t').im⌋ : ℝ) = ((n : ℤ) : ℝ) by linarith)

/-- **A piece that crosses one strip at most is a piece of the band**, and winds as the strips
crossed and the step of the holes say. -/
theorem exists_bandPiece {i : Fin 3} (hi : i ≠ 0) {W : M → Circle} {G : M → Circle × Circle}
    {R : M → ℝ} (hM : F.IsPartMap i W G R) (hk : stripPart k = i) {j₀ : ℤ}
    (hj : HasLevel (F.crossingEnds γ k) j₀)
    (hno : ∀ {k' u w c}, stripPart k' = i → F.IsPassage γ k' u w c → c u ∈ spots → c w ∉ spots)
    {a₀ b₀ : ℝ} (hpiece : F.IsPiece (fun t => (γ t : M)) i a₀ b₀)
    (hone : ∀ (θ : ℝ → ℂ) (x y : ℤ), ContinuousOn θ (Icc a₀ b₀) → (∀ t ∈ Icc a₀ b₀, G (γ t) =
      (Circle.exp (2 * π * (θ t).re), Circle.exp (2 * π * (θ t).im))) →
      (θ b₀).re - (θ a₀).re = x → (x = 0 → y ≠ 0) →
      HasWinding W (fun t => (γ t : M)) a₀ b₀ (α i * x + β i * y) → |x| ≤ 1) :
    ∃ x y a b, IsBandPiece (F.arcEnds γ k false true) (F.backEnds γ k) x y a b ∧
      (((∃ m : ℤ, F.dividingPlace k (γ a₀) = a + m) ∧
          (∃ m : ℤ, F.dividingPlace k (γ b₀) = b + m) ∧
          HasWinding W (fun t => (γ t : M)) a₀ b₀ (α i * x + β i * y)) ∨
        ((∃ m : ℤ, F.dividingPlace k (γ b₀) = a + m) ∧
          (∃ m : ℤ, F.dividingPlace k (γ a₀) = b + m) ∧
          HasWinding W (fun t => (γ t : M)) a₀ b₀ (-(α i * x + β i * y)))) := by
  have hlen := hpiece.le_add_one fun t => congrArg Subtype.val (hT.isCrossingCircle.periodic t)
  obtain ⟨θ, hθ, hθG, x', y', hx', hxy', hwin'⟩ := hT.exists_torus_winding hi hM hpiece
  replace hone : |(θ b₀).re - (θ a₀).re| ≤ 1 := by
    rw [hx']
    exact_mod_cast hone θ x' y' hθ hθG hx' hxy' hwin'
  have hessential : θ a₀ ≠ θ b₀ := hT.essential i hi G hM.continuousOn hM.eq_one_iff hM.injOn
    hM.image_eq hM.fst_eq_one a₀ b₀ hpiece hlen θ hθ hθG
  have hwin : ∀ x₀ y₀ : ℤ, (θ b₀).re - (θ a₀).re = x₀ → (θ b₀).im - (θ a₀).im = y₀ →
      HasPiece F γ k a₀ b₀ x₀ y₀ → ∃ x y a b,
      IsBandPiece (F.arcEnds γ k false true) (F.backEnds γ k) x y a b ∧
      ((AtPlace F γ k a₀ a ∧ AtPlace F γ k b₀ b ∧
          HasWinding W (fun t => (γ t : M)) a₀ b₀ (α i * x + β i * y)) ∨
        (AtPlace F γ k b₀ a ∧ AtPlace F γ k a₀ b ∧
          HasWinding W (fun t => (γ t : M)) a₀ b₀ (-(α i * x + β i * y)))) := by
    rintro x₀ y₀ hx hy ⟨x, y, a, b, hp, ⟨h₁, h₂, h₃, h₄⟩ | ⟨h₁, h₂, h₃, h₄⟩⟩ <;>
      refine ⟨x, y, a, b, hp, ?_⟩
    · exact .inl ⟨h₁, h₂, hasWinding_of_torusLift hM.continuousOn_defect hM.defect_eq_zero
        hM.turn_eq hpiece hθ hθG (by rw [hx, hy, h₃, h₄]; push_cast; ring)⟩
    · exact .inr ⟨h₁, h₂, hasWinding_of_torusLift hM.continuousOn_defect hM.defect_eq_zero
        hM.turn_eq hpiece hθ hθG (by rw [hx, hy, h₃, h₄]; push_cast; ring)⟩
  rcases hT.exists_passages hi (fun hk' h' => hno hk' h') hpiece hlen with
    ⟨k₁, c₁, hc₁, hk₁, ha, hb⟩ | ⟨t, ht, k₁, c₁, k₂, c₂, hc₁, hc₂, hk₁, hk₂, ha, ht₁, ht₂, hb⟩
  · -- one passage
    obtain ⟨c, e, hce, hsp⟩ := hc₁.exists_arc_in (hk₁.trans hk.symm)
    have hsa : c a₀ ∉ spots := mt (hsp a₀).1 ha
    have hsb : c b₀ ∉ spots := mt (hsp b₀).1 hb
    obtain ⟨hre, him⟩ := hT.lift_step hM hpiece hθ hθG hce.toIsPassage hk le_rfl le_rfl
    obtain ⟨ra, ga, Ga, hea, hga, hfa, hca, hpa⟩ := hce.exists_gap_end (.inl rfl) hsa
    obtain ⟨rb, gb, Gb, heb, hgb, hfb, hcb, hpb⟩ := hce.exists_gap_end (.inr rfl) hsb
    rw [endHeight_of_notMem _ hsa, endHeight_of_notMem _ hsb, hfa, hfb] at him
    rw [hca, hcb] at hre
    have harc : (ga, gb) ∈ F.arcEnds γ k ra rb :=
      ⟨a₀, b₀, c, e, hce, .inl ⟨hea, heb⟩⟩
    refine hwin ((if rb then 1 else 0) - if ra then 1 else 0) (Gb - Ga) ?_
      (by rw [him]; push_cast; ring) ?_
    · rw [hre, edgeX_eq, edgeX_eq]
      push_cast
      ring
    by_cases hab : ra = rb
    · subst hab
      rw [sub_self]
      have hgapa := isGap_of_notMem_spots (hca.trans (edgeX_eq k ra)) hsa
      have hgapb := isGap_of_notMem_spots (hcb.trans (edgeX_eq k ra)) hsb
      have hea' : c a₀ = ⟨(sideSpot k ra).re, (c a₀).im⟩ := Complex.ext hca rfl
      have heb' : c b₀ = ⟨(sideSpot k ra).re, (c b₀).im⟩ := Complex.ext hcb rfl
      rcases lt_trichotomy (c a₀).im (c b₀).im with g | g | g
      · have := hT.floor_eq_of_return hce.toIsPassage (.inl ⟨hea', heb'⟩) hgapa hgapb g
        rw [hfa, hfb] at this
        subst this
        simpa using hasPiece_back (n := Ga + 1) (by simpa using hga) hgb harc
          (by simpa using hpa) hpb
      · exact absurd (Complex.ext (hca.trans hcb.symm) g) (hT.notNull _ _ _ _ hce.toIsPassage)
      · have := hT.floor_eq_of_return hce.toIsPassage (.inr ⟨hea', heb'⟩) hgapb hgapa g
        rw [hfa, hfb] at this
        subst this
        have e := (hasPiece_back (n := Gb + 1) (by simpa using hgb) hga (F.arcEnds_swap harc)
          (by simpa using hpb) hpa).symm
        rwa [show Gb - (Gb + 1) = -1 by ring]
    cases ra <;> cases rb <;> try simp at hab
    · simpa using hasPiece_across hga hgb harc hpa hpb
    · simpa using (hasPiece_across hgb hga (F.arcEnds_swap harc) hpb hpa).symm
  · -- two passages that meet at a spot
    obtain ⟨c, e, hce, hsp⟩ := hc₁.exists_arc_in (hk₁.trans hk.symm)
    obtain ⟨c', e', hce', hsp'⟩ := hc₂.exists_arc_in (hk₂.trans hk.symm)
    have hst : c t ∈ spots := (hsp t).2 ht₁
    have hst' : c' t ∈ spots := (hsp' t).2 ht₂
    have htI := right_mem_Icc.2 hce.lt.le
    have htI' := left_mem_Icc.2 hce'.lt.le
    have hside := hce.toIsPassage.side_ne hT.isCrossingCircle hce'.toIsPassage hst hst'
    obtain ⟨r, hr⟩ := exists_edgeX_of_mem hce.right_mem
    have hr' : (c' t).re = edgeX k (!r) := by
      obtain ⟨r', hr'⟩ := exists_edgeX_of_mem hce'.left_mem
      rw [hr'] at hside ⊢
      rw [hr] at hside
      cases r <;> cases r' <;> first | rfl | exact absurd rfl hside
    obtain ⟨-, n, -, hn⟩ := id hst
    obtain ⟨-, n', -, hn'⟩ := id hst'
    -- the second lift moved to the spot of the first
    obtain ⟨c'', e'', hce'', hn'', hr'', hst'', hsb⟩ : ∃ c'' e'', F.IsBandArc γ k t b₀ c'' e'' ∧
        (c'' t).im = n ∧ (c'' t).re = edgeX k (!r) ∧ c'' t ∈ spots ∧ c'' b₀ ∉ spots := by
      refine ⟨_, _, hce'.add_height (n - n'), by simp [hn'], by simp [hr'], ?_, fun hs => ?_⟩
      · exact ⟨k + if !r then 1 else 0, n, by simp [hr', edgeX_eq], by simp [hn']⟩
      · obtain ⟨p, q, hp, hq⟩ := hs
        exact hb ((hsp' b₀).1 ⟨p, q - (n - n'), by simpa using hp,
          by simp at hq; push_cast; linarith⟩)
    have hsa : c a₀ ∉ spots := mt (hsp a₀).1 ha
    obtain ⟨ra, ga, Ga, hea, hga, hfa, hca, hpa⟩ := hce.exists_gap_end (.inl rfl) hsa
    obtain ⟨rb, gb, Gb, heb, hgb, hfb, hcb, hpb⟩ := hce''.exists_gap_end (.inr rfl) hsb
    have hD' : (γ t : M) ∉ D' := hT.triple t (hce.toIsPassage.mem_disc_of_spot (.inr rfl) hst)
    have hh := hce.sub_mem htI hst hD'
    have hh'' := hce''.sub_mem (left_mem_Icc.2 hce''.lt.le) hst'' hD'
    rw [hn] at hh
    rw [hn''] at hh''
    set h := (e t).2 with hdef
    have het : e t = (edgeX k r, h) := Prod.ext ((hce.fst_eq t htI).trans hr) rfl
    have het' : e'' t = (edgeX k (!r), h) := by
      refine Prod.ext ((hce''.fst_eq t (left_mem_Icc.2 hce''.lt.le)).trans hr'') ?_
      have hf := hce''.fract_eq hce (left_mem_Icc.2 hce''.lt.le) htI hst'' hst rfl
      rw [← hdef] at hf
      obtain ⟨l, hl⟩ := Int.fract_eq_fract.1 hf
      have e₁ : l < 1 := by exact_mod_cast (show (l : ℝ) < 1 by linarith [hh.1, hh''.2])
      have e₂ : -1 < l := by exact_mod_cast (show (-1 : ℝ) < l by linarith [hh.2, hh''.1])
      rw [show l = 0 by omega, Int.cast_zero] at hl
      linarith
    have harc : (h, ga) ∈ F.arcEnds γ k r ra := ⟨a₀, t, c, e, hce, .inr ⟨hea, het⟩⟩
    have harc' : (h, gb) ∈ F.arcEnds γ k (!r) rb := ⟨t, b₀, c'', e'', hce'', .inl ⟨het', heb⟩⟩
    obtain ⟨hre₁, him₁⟩ := hT.lift_step hM hpiece hθ hθG hce.toIsPassage hk le_rfl ht.2.le
    obtain ⟨hre₂, him₂⟩ := hT.lift_step hM hpiece hθ hθG hce''.toIsPassage hk ht.1.le le_rfl
    rw [endHeight_of_notMem _ hsa, endHeight_of_mem _ hst, hfa, hn] at him₁
    rw [endHeight_of_notMem _ hsb, endHeight_of_mem _ hst'', hfb, hn''] at him₂
    rw [hca, hr] at hre₁
    rw [hcb, hr''] at hre₂
    have hy : (θ b₀).im - (θ a₀).im = ((Gb - Ga : ℤ) : ℝ) := by push_cast; linarith
    have hadja : ra = r → Ga = n - 1 ∨ Ga = n := fun g => hfa ▸
      hT.floor_of_back hj hce.toIsPassage (.inr ⟨rfl, rfl⟩) hst hsa hn (by rw [hca, hr, g])
    have hadjb : rb = !r → Gb = n - 1 ∨ Gb = n := fun g => hfb ▸
      hT.floor_of_back hj hce''.toIsPassage (.inl ⟨rfl, rfl⟩) hst'' hsb hn''
        (by rw [hcb, hr'', g])
    by_cases hra : ra = r <;> by_cases hrb : rb = !r
    · -- round the spot
      subst hra hrb
      have hne : Ga ≠ Gb := fun g => hessential (Complex.ext (by linarith) (by
        rw [g, sub_self, Int.cast_zero] at hy
        linarith))
      rcases hadja rfl with rfl | rfl
      · obtain rfl := (hadjb rfl).resolve_left fun g => hne g.symm
        exact hwin 0 1 (by push_cast; linarith) (by rw [hy]; simp)
          (hasPiece_round hh hga hgb harc harc' hpa hpb)
      · obtain rfl := (hadjb rfl).resolve_right fun g => hne g.symm
        exact hwin 0 (-1) (by push_cast; linarith) (by rw [hy]; simp)
          (hasPiece_round (r := !ra) hh hgb hga harc' (by simpa using harc) hpb
            (by simpa using hpa)).symm
    · -- back and then across
      subst hra
      obtain rfl : rb = ra := by
        revert hrb
        cases ra <;> cases rb <;> decide
      refine hwin (if rb then 1 else -1) _ ?_ hy
        (hasPiece_turn hh hga (hadja rfl) hgb harc harc' hpa hpb)
      simp only [edgeX_eq] at hre₁ hre₂
      cases rb <;> simp at hre₁ hre₂ ⊢ <;> linarith
    · -- across and then back
      subst hrb
      obtain rfl : ra = !r := by
        revert hra
        cases ra <;> cases r <;> decide
      refine hwin (-(if !r then 1 else -1)) (-(Ga - Gb)) ?_ (by rw [hy]; push_cast; ring)
        (hasPiece_turn hh hgb (hadjb rfl) hga harc' (by simpa using harc) hpb hpa).symm
      simp only [edgeX_eq] at hre₁ hre₂
      cases r <;> simp at hre₁ hre₂ ⊢ <;> linarith
    · exfalso
      rw [edgeX_eq, edgeX_eq] at hre₁ hre₂
      rw [show (θ b₀).re - (θ a₀).re = (θ b₀).re - (θ t).re + ((θ t).re - (θ a₀).re) by ring,
        hre₁, hre₂, abs_le] at hone
      cases r <;> cases ra <;> cases rb <;> simp at hra hrb hone <;> linarith [hone.1, hone.2]

end IsTautCircle

end Manifold3.SeifertIsotopy.LevelFrame

end
