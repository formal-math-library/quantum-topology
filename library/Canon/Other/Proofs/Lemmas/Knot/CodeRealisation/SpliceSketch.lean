import Canon.Other.Proofs.Lemmas.Knot.CodeRealisation.Sketch
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.Spliced
import Mathlib.Topology.Order.Compact

/-!
# A sketch of a splice from sketches of its halves

The sketches of two codes, each with the two ends of one edge open on its top line, are drawn on
the two sides of that line, the second one turned half round. The open ends then meet in pairs
and give a sketch of the splice of the two codes.

## Main results

* `Canon.UnorientedDiagram.Sketch.ofHalves`: arcs that meet in pairs at their ends give a sketch.
* `Canon.LinkDiagram.IsSpliceVia.splicedSketch`: the sketch of a splice.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Canon

open CodeRealisation

namespace UnorientedDiagram

variable (D : UnorientedDiagram)

/-- The facts about arcs from all slots of which those from the slots in `O` end in the middles of
their edges and the others at the far ends, all below `H`. -/
structure IsHalves (point : Fin D.numCrossings → ℝ × ℝ) (rot : Fin D.numCrossings → Fin 4) (H : ℝ)
    (O : Finset (Fin D.numCrossings × Fin 4))
    (f : Fin D.numCrossings × Fin 4 → ℝ → ℝ × ℝ) : Prop where
  edge_mem : ∀ x, x ∈ O → D.edge x ∈ O
  smooth : ∀ x, ContDiff ℝ ∞ (f x)
  germ : ∀ x : Fin D.numCrossings × Fin 4,
    ∀ᶠ t in 𝓝 (0 : ℝ), f x t = point x.1 + t • cornerVector (x.2 + rot x.1)
  deriv_ne_zero : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, deriv (f x) t ≠ 0
  below : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, (f x t).2 < H
  closed : ∀ x, x ∉ O → ∀ t, f (D.edge x) t = f x (1 - t)
  seam : ∀ x ∈ O, ∀ᶠ u in 𝓝 (1 : ℝ), f x u = f (D.edge x) (1 - (u - 1))
  point_injective : Function.Injective point
  meet : ∀ x y, ∀ t ∈ Ioc (0 : ℝ) 1, (t < 1 ∨ x ∈ O) → ∀ u ∈ Icc (0 : ℝ) 1, f x t = f y u →
    y = x ∧ u = t ∨ y = D.edge x ∧ (x ∉ O ∧ u = 1 - t ∨ x ∈ O ∧ t = 1 ∧ u = 1)

variable {D}

/-- The arc of a whole edge made of its half arcs. -/
def gluedCurve (O : Finset (Fin D.numCrossings × Fin 4))
    (f : Fin D.numCrossings × Fin 4 → ℝ → ℝ × ℝ) (x : Fin D.numCrossings × Fin 4) :
    ℝ → ℝ × ℝ :=
  if x ∈ O then joined (f x) (fun v => f (D.edge x) (1 - v)) else f x

variable {point : Fin D.numCrossings → ℝ × ℝ} {rot : Fin D.numCrossings → Fin 4} {H : ℝ}
  {O : Finset (Fin D.numCrossings × Fin 4)} {f : Fin D.numCrossings × Fin 4 → ℝ → ℝ × ℝ}
  {x y : Fin D.numCrossings × Fin 4}

/-- A cut edge is glued from two arcs. -/
theorem gluedCurve_of_mem (hx : x ∈ O) :
    gluedCurve O f x = joined (f x) (fun v => f (D.edge x) (1 - v)) := if_pos hx

/-- An edge that is not cut keeps its arc. -/
theorem gluedCurve_of_notMem (hx : x ∉ O) : gluedCurve O f x = f x := if_neg hx

/-- A value of a glued arc at an inner parameter is a value of a half arc. -/
theorem IsHalves.gluedCurve_cases (h : D.IsHalves point rot H O f) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ (x' : Fin D.numCrossings × Fin 4) (a : ℝ), a ∈ Icc (0 : ℝ) 1 ∧
      gluedCurve O f x t = f x' a ∧ (x' ∈ O ↔ x ∈ O) ∧ (t ∈ Ioo (0 : ℝ) 1 → 0 < a) ∧
      (x ∉ O ∧ x' = x ∧ a = t ∨ x ∈ O ∧ stretch t ≤ 1 ∧ x' = x ∧ a = stretch t ∨
        x ∈ O ∧ 1 < stretch t ∧ x' = D.edge x ∧ a = 2 - stretch t) := by
  by_cases hx : x ∈ O
  · have h₀ : 0 ≤ stretch t := stretch_zero ▸ strictMono_stretch.monotone ht.1
    have h₂ : stretch t ≤ 2 := stretch_one ▸ strictMono_stretch.monotone ht.2
    rcases le_or_gt (stretch t) 1 with hs | hs
    · refine ⟨x, stretch t, ⟨h₀, hs⟩, ?_, Iff.rfl, fun h' => ?_,
        Or.inr (Or.inl ⟨hx, hs, rfl, rfl⟩)⟩
      · simp [gluedCurve_of_mem hx, joined, hs]
      · exact stretch_zero ▸ strictMono_stretch h'.1
    · refine ⟨D.edge x, 2 - stretch t, ⟨by linarith, by linarith⟩, ?_,
        iff_of_true (h.edge_mem x hx) hx, fun h' => ?_, Or.inr (Or.inr ⟨hx, hs, rfl, rfl⟩)⟩
      · simp only [gluedCurve_of_mem hx, joined, not_le.2 hs, if_false]
        ring_nf
      · linarith [stretch_one ▸ strictMono_stretch h'.2]
  · exact ⟨x, t, ht, by rw [gluedCurve_of_notMem hx], Iff.rfl, fun h' => h'.1,
      Or.inl ⟨hx, rfl, rfl⟩⟩

/-- Half arcs that meet in pairs at their ends give a sketch. -/
def Sketch.ofHalves (h : D.IsHalves point rot H O f) : D.Sketch Finset.univ [] where
  point := point
  rot := rot
  height := H
  pos := fun _ => 0
  curve := gluedCurve O f
  pairwise := List.Pairwise.nil
  fst_mem := by simp
  smooth x _ := by
    by_cases hx : x ∈ O
    · rw [gluedCurve_of_mem hx]
      exact contDiff_joined (h.smooth x) ((h.smooth _).comp (contDiff_const.sub contDiff_id))
        (h.seam x hx)
    · rw [gluedCurve_of_notMem hx]
      exact h.smooth x
  germ x _ := by
    by_cases hx : x ∈ O
    · rw [gluedCurve_of_mem hx]
      filter_upwards [h.germ x, joined_eventually_zero (f := f x)
        (g := fun v => f (D.edge x) (1 - v))] with t h₁ h₂
      exact h₂.trans h₁
    · rw [gluedCurve_of_notMem hx]
      exact h.germ x
  deriv_ne_zero x _ t ht := by
    by_cases hx : x ∈ O
    · rw [gluedCurve_of_mem hx]
      have hs : ContDiff ℝ ∞ fun v => f (D.edge x) (1 - v) :=
        (h.smooth _).comp (contDiff_const.sub contDiff_id)
      refine deriv_joined_ne_zero (h.smooth x) hs (h.seam x hx) (h.deriv_ne_zero x)
        (fun v hv => ?_) ht
      rw [deriv_comp_const_sub, neg_ne_zero]
      exact h.deriv_ne_zero _ _ ⟨by linarith [hv.2], by linarith [hv.1]⟩
    · rw [gluedCurve_of_notMem hx]
      exact h.deriv_ne_zero x t ht
  below x _ t ht := by
    obtain ⟨x', a, ha, e, -⟩ := h.gluedCurve_cases (x := x) (Ico_subset_Icc_self ht)
    rw [e]
    exact h.below x' a ha
  top := by simp
  closed x _ _ := by
    refine ⟨Finset.mem_univ _, List.not_mem_nil, fun t => ?_⟩
    by_cases hx : x ∈ O
    · simp only [gluedCurve_of_mem hx, gluedCurve_of_mem (h.edge_mem x hx), joined, D.edge_edge,
        stretch_one_sub]
      rcases lt_trichotomy (stretch t) 1 with hs | hs | hs
      · rw [if_pos hs.le, if_neg (by linarith)]
        ring_nf
      · rw [if_pos hs.le, if_pos (by linarith), hs]
        have := (h.seam x hx).self_of_nhds
        norm_num at this
        norm_num
        exact this.symm
      · rw [if_neg (not_le.2 hs), if_pos (by linarith)]
        ring_nf
    · have hx' : D.edge x ∉ O := fun e => hx (by simpa [D.edge_edge] using h.edge_mem _ e)
      rw [gluedCurve_of_notMem hx, gluedCurve_of_notMem hx']
      exact h.closed x hx t
  point_injOn := h.point_injective.injOn
  meet x y _ _ t ht u hu e := by
    obtain ⟨x', a, ha, ex, hxO, ha0, hx'⟩ := h.gluedCurve_cases (x := x) (Ioo_subset_Icc_self ht)
    obtain ⟨y', b, hb, ey, hyO, -, hy'⟩ := h.gluedCurve_cases (x := y) hu
    rw [ex, ey] at e
    have ha1 : a < 1 ∨ x' ∈ O := by
      rcases hx' with ⟨-, -, rfl⟩ | ⟨hx, -⟩ | ⟨hx, -⟩
      exacts [Or.inl ht.2, Or.inr (hxO.2 hx), Or.inr (hxO.2 hx)]
    have hinj := strictMono_stretch.injective
    have hrev : stretch u = 2 - stretch t → u = 1 - t := fun e' =>
      hinj (e'.trans (stretch_one_sub t).symm)
    have hL : x ∉ ([] : List (Fin D.numCrossings × Fin 4)) := List.not_mem_nil
    rcases h.meet x' y' a ⟨ha0 ht, ha.2⟩ ha1 b hb e with
      ⟨rfl, rfl⟩ | ⟨rfl, ⟨hx, rfl⟩ | ⟨hx, rfl, rfl⟩⟩
    · rcases hx' with ⟨hx, rfl, rfl⟩ | ⟨hx, -, rfl, rfl⟩ | ⟨hx, -, rfl, rfl⟩ <;>
        rcases hy' with ⟨hy, hxy, hab⟩ | ⟨hy, -, hxy, hab⟩ | ⟨hy, -, hxy, hab⟩
      · exact Or.inl ⟨hxy.symm, hab.symm⟩
      · exact absurd (hyO.2 hy) hx
      · exact absurd (hyO.2 hy) hx
      · exact absurd (hxy ▸ hx) hy
      · exact Or.inl ⟨hxy.symm, (hinj hab).symm⟩
      · exact Or.inr ⟨hL, by rw [hxy, D.edge_edge], hrev (by linarith)⟩
      · exact absurd (hxy ▸ hxO.2 hx) hy
      · exact Or.inr ⟨hL, hxy.symm, hrev (by linarith)⟩
      · exact Or.inl ⟨(D.edge.injective hxy).symm, hinj (by linarith)⟩
    · rcases hx' with ⟨-, rfl, rfl⟩ | ⟨hx₁, -⟩ | ⟨hx₁, -⟩
      · rcases hy' with ⟨-, hxy, hab⟩ | ⟨hy, -⟩ | ⟨hy, -⟩
        · exact Or.inr ⟨hL, hxy.symm, hab.symm⟩
        · exact absurd (hyO.2 hy) fun e' => hx (by simpa [D.edge_edge] using h.edge_mem _ e')
        · exact absurd (hyO.2 hy) fun e' => hx (by simpa [D.edge_edge] using h.edge_mem _ e')
      · exact absurd (hxO.2 hx₁) hx
      · exact absurd (hxO.2 hx₁) hx
    · rcases hx' with ⟨hx₁, -⟩ | ⟨-, -, rfl, ha'⟩ | ⟨-, h', -, ha'⟩
      · exact absurd (hxO.1 hx) hx₁
      · rcases hy' with ⟨hy, -⟩ | ⟨-, -, hxy, hb'⟩ | ⟨-, h', -, hb'⟩
        · exact absurd (hyO.1 (h.edge_mem _ hx)) hy
        · exact Or.inr ⟨hL, hxy.symm, hrev (by linarith)⟩
        · linarith
      · linarith

end UnorientedDiagram

namespace LinkDiagram

open UnorientedDiagram

variable {D D₁ D₂ : LinkDiagram}
  (e : Fin D₁.numCrossings ⊕ Fin D₂.numCrossings ≃ Fin D.numCrossings)
  {x₁ : Fin D₁.numCrossings × Fin 4} {x₂ : Fin D₂.numCrossings × Fin 4}

/-- The slots of both diagrams as the slots of the spliced one. -/
def spliceSlot : (Fin D₁.numCrossings × Fin 4) ⊕ (Fin D₂.numCrossings × Fin 4) ≃
    Fin D.numCrossings × Fin 4 :=
  (Equiv.sumProdDistrib _ _ _).symm.trans (e.prodCongr (Equiv.refl _))

/-- The slots of the first diagram. -/
@[simp] theorem spliceSlot_inl (y : Fin D₁.numCrossings × Fin 4) :
    spliceSlot e (.inl y) = spliceSlot₁ e y := rfl

/-- The slots of the second diagram. -/
@[simp] theorem spliceSlot_inr (y : Fin D₂.numCrossings × Fin 4) :
    spliceSlot e (.inr y) = spliceSlot₂ e y := rfl

variable (K₁ : D₁.toUnorientedDiagram.Sketch Finset.univ [x₁, D₁.edge x₁])
  (K₂ : D₂.toUnorientedDiagram.Sketch Finset.univ [x₂, D₂.edge x₂])

/-- The arcs of the two sketches, the second one turned half round onto the top line of the
first. -/
def halfArc (x : Fin D.numCrossings × Fin 4) : ℝ → ℝ × ℝ :=
  Sum.elim K₁.curve (fun y t => halfTurned (K₁.height + K₂.height) (K₂.curve y t))
    ((spliceSlot e).symm x)

/-- The crossings of the two sketches, placed likewise. -/
def halfPoint (c : Fin D.numCrossings) : ℝ × ℝ :=
  Sum.elim K₁.point (fun d => halfTurned (K₁.height + K₂.height) (K₂.point d)) (e.symm c)

/-- The turns of the crossings, placed likewise. -/
def halfRot (c : Fin D.numCrossings) : Fin 4 :=
  Sum.elim K₁.rot (fun d => K₂.rot d + 2) (e.symm c)

/-- The four slots of the edges that are cut. -/
def cutSlots (x₁ : Fin D₁.numCrossings × Fin 4) (x₂ : Fin D₂.numCrossings × Fin 4) :
    Finset (Fin D.numCrossings × Fin 4) :=
  {spliceSlot₁ e x₁, spliceSlot₁ e (D₁.edge x₁), spliceSlot₂ e x₂, spliceSlot₂ e (D₂.edge x₂)}

variable {e} {K₁ K₂}

/-- The cut slots of the first diagram. -/
theorem spliceSlot₁_mem_cutSlots {y : Fin D₁.numCrossings × Fin 4} :
    spliceSlot₁ e y ∈ cutSlots e x₁ x₂ ↔ y ∈ [x₁, D₁.edge x₁] := by
  simp [cutSlots, spliceSlot₁, spliceSlot₂, Prod.ext_iff]

/-- The cut slots of the second diagram. -/
theorem spliceSlot₂_mem_cutSlots {y : Fin D₂.numCrossings × Fin 4} :
    spliceSlot₂ e y ∈ cutSlots e x₁ x₂ ↔ y ∈ [x₂, D₂.edge x₂] := by
  simp [cutSlots, spliceSlot₁, spliceSlot₂, Prod.ext_iff]

/-- The arcs of the first sketch. -/
@[simp] theorem halfArc_spliceSlot₁ (y : Fin D₁.numCrossings × Fin 4) :
    halfArc e K₁ K₂ (spliceSlot₁ e y) = K₁.curve y := by
  simp [halfArc, ← spliceSlot_inl]

/-- The arcs of the second sketch. -/
@[simp] theorem halfArc_spliceSlot₂ (y : Fin D₂.numCrossings × Fin 4) :
    halfArc e K₁ K₂ (spliceSlot₂ e y) =
      fun t => halfTurned (K₁.height + K₂.height) (K₂.curve y t) := by
  simp [halfArc, ← spliceSlot_inr]

/-- The hypotheses under which two sketches can be spliced: the places of the open ends match,
and all of the second is below the height `H` once turned. -/
structure Matches (K₁ : D₁.toUnorientedDiagram.Sketch Finset.univ [x₁, D₁.edge x₁])
    (K₂ : D₂.toUnorientedDiagram.Sketch Finset.univ [x₂, D₂.edge x₂]) (H : ℝ) : Prop where
  pos₁ : K₂.pos x₂ = -K₁.pos (D₁.edge x₁)
  pos₂ : K₂.pos (D₂.edge x₂) = -K₁.pos x₁
  height_lt : K₁.height < H
  snd_lt : ∀ y, ∀ t ∈ Icc (0 : ℝ) 1, K₁.height + K₂.height - H < (K₂.curve y t).2

/-- A splice has the half arcs of the sketches of its parts. -/
theorem IsSpliceVia.isHalves (h : IsSpliceVia D D₁ D₂ e x₁ x₂) {H : ℝ}
    (hK : Matches K₁ K₂ H) :
    D.toUnorientedDiagram.IsHalves (halfPoint e K₁ K₂) (halfRot e K₁ K₂) H (cutSlots e x₁ x₂)
      (halfArc e K₁ K₂) := by
  set C := K₁.height + K₂.height with hC
  have cases : ∀ x, (∃ y, x = spliceSlot₁ e y) ∨ ∃ y, x = spliceSlot₂ e y := fun x => by
    obtain ⟨y | y, rfl⟩ := (spliceSlot e).surjective x
    exacts [Or.inl ⟨y, rfl⟩, Or.inr ⟨y, rfl⟩]
  have hedge₁' : D.edge (spliceSlot₁ e (D₁.edge x₁)) = spliceSlot₂ e x₂ := by
    rw [← h.edge₂, D.edge_edge]
  have hedge₂' : D.edge (spliceSlot₂ e (D₂.edge x₂)) = spliceSlot₁ e x₁ := by
    rw [← h.edge₁, D.edge_edge]
  have hlow : ∀ y, ∀ t ∈ Icc (0 : ℝ) 1, (t < 1 ∨ y ∉ [x₂, D₂.edge x₂]) →
      K₁.height < (halfTurned C (K₂.curve y t)).2 := fun y t ht h' => by
    have := K₂.snd_lt (Finset.mem_univ _) (x := y) ht h'
    simp only [halfTurned, hC]
    linarith
  have end₁ : ∀ y, ∀ t ∈ Icc (0 : ℝ) 1, K₁.height ≤ (K₁.curve y t).2 →
      t = 1 ∧ y ∈ [x₁, D₁.edge x₁] := fun y t ht h' => by
    by_contra hn
    refine absurd (K₁.snd_lt (Finset.mem_univ _) (x := y) ht ?_) (not_lt.2 h')
    rcases lt_or_eq_of_le ht.2 with h'' | rfl
    exacts [Or.inl h'', Or.inr fun hy => hn ⟨rfl, hy⟩]
  have end₂ : ∀ y, ∀ t ∈ Icc (0 : ℝ) 1, (halfTurned C (K₂.curve y t)).2 ≤ K₁.height →
      t = 1 ∧ y ∈ [x₂, D₂.edge x₂] := fun y t ht h' => by
    by_contra hn
    refine absurd (hlow y t ht ?_) (not_lt.2 h')
    rcases lt_or_eq_of_le ht.2 with h'' | rfl
    exacts [Or.inl h'', Or.inr fun hy => hn ⟨rfl, hy⟩]
  have hK₁ : x₁ ∈ [x₁, D₁.edge x₁] ∧ D₁.edge x₁ ∈ [x₁, D₁.edge x₁] := by simp
  have hK₂ : x₂ ∈ [x₂, D₂.edge x₂] ∧ D₂.edge x₂ ∈ [x₂, D₂.edge x₂] := by simp
  have one₁ : ∀ y ∈ [x₁, D₁.edge x₁], ∀ᶠ u in 𝓝 (1 : ℝ),
      K₁.curve y u = (K₁.pos y, K₁.height + (u - 1)) := fun y hy => K₁.top y hy
  have one₂ : ∀ y ∈ [x₂, D₂.edge x₂], ∀ᶠ u in 𝓝 (1 : ℝ),
      halfTurned C (K₂.curve y u) = (-K₂.pos y, K₁.height - (u - 1)) := fun y hy => by
    filter_upwards [K₂.top y hy] with u e
    rw [e, halfTurned, hC]
    ext
    · rfl
    · ring
  have hback : Tendsto (fun u : ℝ => 1 - (u - 1)) (𝓝 1) (𝓝 1) := by
    simpa using (continuous_const.sub (continuous_id.sub continuous_const)).tendsto (1 : ℝ)
      (f := fun u : ℝ => 1 - (u - 1))
  -- open ends of the two sides meet only at partners
  have cross : ∀ y y', ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
      K₁.curve y t = halfTurned C (K₂.curve y' u) → t = 1 ∧ u = 1 ∧
        D.edge (spliceSlot₁ e y) = spliceSlot₂ e y' ∧ y ∈ [x₁, D₁.edge x₁] := by
    intro y y' t ht u hu eq
    rcases le_or_gt K₁.height (K₁.curve y t).2 with h' | h'
    · obtain ⟨rfl, hy⟩ := end₁ y t ht h'
      have h2 : (halfTurned C (K₂.curve y' u)).2 ≤ K₁.height := by
        rw [← eq, K₁.curve_one hy]
      obtain ⟨rfl, hy'⟩ := end₂ y' u hu h2
      refine ⟨rfl, rfl, ?_, hy⟩
      have hp : K₁.pos y = -K₂.pos y' := by
        simpa [K₁.curve_one hy, K₂.curve_one hy', halfTurned] using congrArg Prod.fst eq
      have hne := K₁.pos_ne hK₁.1 hK₁.2 (D₁.edge_ne x₁).symm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy hy'
      rcases hy with rfl | rfl <;> rcases hy' with rfl | rfl
      · rw [hK.pos₁] at hp; rcases hne with h'' | h'' <;> linarith
      · exact h.edge₁
      · exact hedge₁'
      · rw [hK.pos₂] at hp; rcases hne with h'' | h'' <;> linarith
    · have : (halfTurned C (K₂.curve y' u)).2 ≤ K₁.height := by rw [← eq]; exact h'.le
      obtain ⟨rfl, hy'⟩ := end₂ y' u hu this
      rw [eq, K₂.curve_one hy'] at h'
      simp [halfTurned, hC] at h'
  refine ⟨fun x hx => ?_, fun x => ?_, fun x => ?_, fun x t ht => ?_, fun x t ht => ?_,
    fun x hx => ?_, fun x hx => ?_, ?_, ?_⟩
  · simp only [cutSlots, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl <;> simp [h.edge₁, h.edge₂, hedge₁', hedge₂']
  · rcases cases x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · simpa using K₁.smooth y (Finset.mem_univ _)
    · simpa using contDiff_halfTurned_comp C (K₂.smooth y (Finset.mem_univ _))
  · rcases cases x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · simp only [halfArc_spliceSlot₁]
      simpa [halfPoint, halfRot, spliceSlot₁] using K₁.germ y (Finset.mem_univ _)
    · simp only [halfArc_spliceSlot₂]
      simpa [halfPoint, halfRot, spliceSlot₂, add_assoc] using
        halfTurned_eventually_zero C (K₂.germ y (Finset.mem_univ _))
  · rcases cases x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · simpa using K₁.deriv_ne_zero y (Finset.mem_univ _) t ht
    · simpa using deriv_halfTurned_comp_ne_zero C (K₂.smooth y (Finset.mem_univ _))
        (K₂.deriv_ne_zero y (Finset.mem_univ _) t ht)
  · rcases cases x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · rw [halfArc_spliceSlot₁]
      exact (K₁.snd_le (Finset.mem_univ _) ht).trans_lt hK.height_lt
    · have := hK.snd_lt y t ht
      simp only [halfArc_spliceSlot₂, halfTurned, ← hC]
      linarith
  · rcases cases x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · rw [spliceSlot₁_mem_cutSlots] at hx
      have hy : y ≠ x₁ ∧ y ≠ D₁.edge x₁ := by simpa using hx
      intro t
      simpa [h.edge_of_ne₁ y hy.1 hy.2] using (K₁.closed y (Finset.mem_univ _) hx).2.2 t
    · rw [spliceSlot₂_mem_cutSlots] at hx
      have hy : y ≠ x₂ ∧ y ≠ D₂.edge x₂ := by simpa using hx
      intro t
      simp [h.edge_of_ne₂ y hy.1 hy.2, (K₂.closed y (Finset.mem_univ _) hx).2.2 t]
  · simp only [cutSlots, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · filter_upwards [one₁ _ hK₁.1, hback.eventually (one₂ _ hK₂.2)] with u a b
      simp only [h.edge₁, halfArc_spliceSlot₁, halfArc_spliceSlot₂, ← hC, a, b, hK.pos₂]
      ext <;> simp; ring
    · filter_upwards [one₁ _ hK₁.2, hback.eventually (one₂ _ hK₂.1)] with u a b
      simp only [hedge₁', halfArc_spliceSlot₁, halfArc_spliceSlot₂, ← hC, a, b, hK.pos₁]
      ext <;> simp; ring
    · filter_upwards [one₂ _ hK₂.1, hback.eventually (one₁ _ hK₁.2)] with u a b
      simp only [h.edge₂, halfArc_spliceSlot₁, halfArc_spliceSlot₂, ← hC, a, b, hK.pos₁]
      ext <;> simp; ring
    · filter_upwards [one₂ _ hK₂.2, hback.eventually (one₁ _ hK₁.1)] with u a b
      simp only [hedge₂', halfArc_spliceSlot₁, halfArc_spliceSlot₂, ← hC, a, b, hK.pos₂]
      ext <;> simp; ring
  · intro c d eq
    obtain ⟨c, rfl⟩ := e.surjective c
    obtain ⟨d, rfl⟩ := e.surjective d
    have z₁ : ∀ c, K₁.point c = K₁.curve (c, 0) 0 := fun c =>
      (K₁.curve_zero (x := (c, 0)) (Finset.mem_univ _)).symm
    have z₂ : ∀ c, K₂.point c = K₂.curve (c, 0) 0 := fun c =>
      (K₂.curve_zero (x := (c, 0)) (Finset.mem_univ _)).symm
    simp only [halfPoint, Equiv.symm_apply_apply] at eq
    rcases c with c | c <;> rcases d with d | d <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at eq
    · rw [K₁.point_injOn (Finset.mem_univ _) (Finset.mem_univ _) eq]
    · rw [z₁, z₂] at eq
      exact absurd (cross _ _ 0 (by simp) 0 (by simp) eq).1 zero_ne_one
    · rw [z₁, z₂] at eq
      exact absurd (cross _ _ 0 (by simp) 0 (by simp) eq.symm).1 zero_ne_one
    · rw [K₂.point_injOn (Finset.mem_univ _) (Finset.mem_univ _) (halfTurned_injective C eq)]
  · intro x y t ht htO u hu eq
    rcases cases x with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rcases cases y with ⟨b, rfl⟩ | ⟨b, rfl⟩ <;>
      simp only [halfArc_spliceSlot₁, halfArc_spliceSlot₂, ← hC] at eq
    · rw [spliceSlot₁_mem_cutSlots] at htO ⊢
      rcases K₁.meet' (Finset.mem_univ _) (Finset.mem_univ _) ht htO hu eq with
        ⟨rfl, h'⟩ | ⟨hxL, rfl, h'⟩
      · exact Or.inl ⟨rfl, h'⟩
      · have ha : a ≠ x₁ ∧ a ≠ D₁.edge x₁ := by simpa using hxL
        exact Or.inr ⟨(h.edge_of_ne₁ a ha.1 ha.2).symm, Or.inl ⟨hxL, h'⟩⟩
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := cross a b t (Ioc_subset_Icc_self ht) u hu eq
      exact Or.inr ⟨h₃.symm, Or.inr ⟨spliceSlot₁_mem_cutSlots.2 h₄, h₁, h₂⟩⟩
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := cross b a u hu t (Ioc_subset_Icc_self ht) eq.symm
      have h₅ : D.edge (spliceSlot₂ e a) = spliceSlot₁ e b := by rw [← h₃, D.edge_edge]
      refine Or.inr ⟨h₅.symm, Or.inr ⟨?_, h₂, h₁⟩⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h₄
      rcases h₄ with rfl | rfl
      · rw [show spliceSlot₂ e a = spliceSlot₂ e (D₂.edge x₂) from h₃.symm.trans h.edge₁]
        simp [cutSlots]
      · rw [show spliceSlot₂ e a = spliceSlot₂ e x₂ from h₃.symm.trans hedge₁']
        simp [cutSlots]
    · rw [spliceSlot₂_mem_cutSlots] at htO ⊢
      rcases K₂.meet' (Finset.mem_univ _) (Finset.mem_univ _) ht htO hu
          (halfTurned_injective C eq) with ⟨rfl, h'⟩ | ⟨hxL, rfl, h'⟩
      · exact Or.inl ⟨rfl, h'⟩
      · have ha : a ≠ x₂ ∧ a ≠ D₂.edge x₂ := by simpa using hxL
        exact Or.inr ⟨(h.edge_of_ne₂ a ha.1 ha.2).symm, Or.inl ⟨hxL, h'⟩⟩

/-- The sketch of a splice from those of its parts. -/
def IsSpliceVia.splicedSketch (h : IsSpliceVia D D₁ D₂ e x₁ x₂) {H : ℝ} (hK : Matches K₁ K₂ H) :
    D.toUnorientedDiagram.Sketch Finset.univ [] :=
  .ofHalves (h.isHalves hK)

end LinkDiagram

end Canon
