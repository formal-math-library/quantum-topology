import Canon.CobordismProgram.CobordismCategory.Proofs.Levels.Simplices
import Canon.Lemmas.StableMappingClass.TimeBounded.GraphMove
import Canon.Lemmas.StableMappingClass.Trace.Bordism
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Sliding the incoming end of a bordism

The map of heights `u ↦ u - K (1 - step ((u - p) / L))` is the translation by `-K` up to a little
after `p` and the identity from a little before `p + L` on, and has positive slope when `K ≥ 0`.
Pulling a bordism back along it moves its incoming end up by at most `K` and keeps everything after
`p + L`.  Prepending straight cylinders commutes with it.

## Main definitions

* `StableMappingClass.Trace.straightBordism`: the cylinder between two retimings.
* `StableMappingClass.Trace.SlideData`: the data of a slide, and
  `StableMappingClass.Trace.SlideData.bordism`: the slid bordism.

## Main results

* `StableMappingClass.Trace.SlideData.bordism_zero`,
  `StableMappingClass.Trace.SlideData.bordism_comp`,
  `StableMappingClass.Trace.SlideData.straight_comp_bordism`,
  `StableMappingClass.Trace.SlideData.bordism_pullback`,
  `StableMappingClass.Trace.SlideData.isPositiveBordism`.
-/

open Bundle CategoryTheory HigherBord CobordismProgram CobordismProgram.LongManifold Set

open scoped ContDiff Topology

noncomputable section

namespace StableMappingClass.Trace

variable {X : Type} {F : Type} {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {d l m : ℕ}

/-- The graphs of bordisms only matter on the slab: reaching is decided there. -/
theorem reaches_congr_slab {S S' : Set ((ℕ → ℝ) × ℝ)} {a b : ℝ}
    (hK : IsCompact (PositiveBoundary.slab S Prod.snd a b))
    (h : PositiveBoundary.slab S' Prod.snd a b = PositiveBoundary.slab S Prod.snd a b) :
    PositiveBoundary.Reaches S' Prod.snd a b ↔ PositiveBoundary.Reaches S Prod.snd a b := by
  rw [PositiveBoundary.reaches_iff_slab continuous_snd hK,
    PositiveBoundary.reaches_iff_slab continuous_snd (h.symm ▸ hK), h]

/-- Products with a line reach every height. -/
theorem reaches_below {S : Set ((ℕ → ℝ) × ℝ)} {a b : ℝ}
    (h : ∀ v u u', a ≤ u → u ≤ b → a ≤ u' → u' ≤ b → (v, u) ∈ S → (v, u') ∈ S) :
    PositiveBoundary.Reaches S Prod.snd a b := by
  rintro ⟨v, u⟩ hy hay
  rcases le_total b u with hbu | hub
  · exact ⟨(v, u), mem_connectedComponentIn ⟨hy, hay⟩, hbu⟩
  refine ⟨(v, b), ?_, le_rfl⟩
  have hseg : _root_.IsPreconnected ((fun t : ℝ => ((v, t) : (ℕ → ℝ) × ℝ)) '' Icc u b) :=
    isPreconnected_Icc.image _ (continuous_const.prodMk continuous_id).continuousOn
  refine hseg.subset_connectedComponentIn ⟨u, ⟨le_rfl, hub⟩, rfl⟩ ?_ ⟨b, ⟨hub, le_rfl⟩, rfl⟩
  rintro _ ⟨t, ⟨h1, h2⟩, rfl⟩
  have hat : a ≤ t := le_trans (show a ≤ u from hay) h1
  exact ⟨h v u t hay hub hat h2 hy, hat⟩

/-- The straight cylinder between two retimings of a family of objects. -/
def straightBordism (A : CobObj F E d l) {a b : ExtSimplex l → ℝ} (ha : ExtSimplex.IsSmooth a)
    (hb : ExtSimplex.IsSmooth b) (hab : ∀ s, a s < b s) :
    Bordism (retime A ha) (retime A hb) where
  graph := A.cylinder ∩ {z | a (graphParam z) ≤ graphTime z ∧ graphTime z ≤ b (graphParam z)}
  time_lt := hab
  time_le_graphTime _ hz := hz.2.1
  graphTime_le_time _ hz := hz.2.2
  collar_left := ⟨fun s => b s - a s, (retime A hb).continuous_time.sub
    (retime A ha).continuous_time, fun s => sub_pos.2 (hab s), fun _ h₁ h₂ =>
      and_iff_left ⟨h₁, le_of_lt (by simpa [retime] using h₂)⟩⟩
  collar_right := ⟨fun s => b s - a s, (retime A hb).continuous_time.sub
    (retime A ha).continuous_time, fun s => sub_pos.2 (hab s), fun _ h₁ h₂ =>
      and_iff_left ⟨le_of_lt (by simpa [retime] using h₂), h₁⟩⟩
  isFamily := by
    convert A.isFamily.restrict (isOpen_timeSlab (retime A ha).continuous_time
      (retime A hb).continuous_time) (subset_univ _) using 1
    ext z
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.1.le, h.2.2.le⟩, h.2⟩⟩

/-- The data of a slide over the extended simplex: the pivot, the amount and the length. -/
structure SlideData (l : ℕ) where
  /-- The pivot. -/
  pivot : ExtSimplex l → ℝ
  /-- The pivot is smooth. -/
  isSmooth_pivot : ExtSimplex.IsSmooth pivot
  /-- The amount of the slide. -/
  amount : ExtSimplex l → ℝ
  /-- The amount is smooth. -/
  isSmooth_amount : ExtSimplex.IsSmooth amount
  /-- The amount is not negative. -/
  amount_nonneg : ∀ s, 0 ≤ amount s
  /-- The length of the transition. -/
  length : ℝ
  /-- The length is positive. -/
  length_pos : 0 < length

namespace SlideData

variable (D : SlideData l)

/-- The map of heights. -/
def map (u : ℝ) (e : Fin (l + 1) → ℝ) : ℝ :=
  u - D.amount (simplexRetraction l e) *
    (1 - middleStep ((u - D.pivot (simplexRetraction l e)) / D.length))

/-- The slope of the map of heights. -/
def slope (u : ℝ) (e : Fin (l + 1) → ℝ) : ℝ :=
  1 + D.amount (simplexRetraction l e) *
    (deriv middleStep ((u - D.pivot (simplexRetraction l e)) / D.length) / D.length)

/-- The slope is positive. -/
theorem slope_pos (u : ℝ) (e : Fin (l + 1) → ℝ) : 0 < D.slope u e := by
  have := mul_nonneg (D.amount_nonneg (simplexRetraction l e))
    (div_nonneg (deriv_middleStep_nonneg ((u - D.pivot (simplexRetraction l e)) / D.length))
      D.length_pos.le)
  rw [slope]
  linarith

/-- The slide is a reparametrisation of the height. -/
theorem isReparam : IsReparam D.map D.slope := by
  refine ⟨?_, fun u e => ?_⟩
  · exact contDiff_fst.sub (((contDiff_comp_retraction D.isSmooth_amount).comp contDiff_snd).mul
      (contDiff_const.sub (contDiff_middleStep.comp ((contDiff_fst.sub
        ((contDiff_comp_retraction D.isSmooth_pivot).comp contDiff_snd)).div_const _))))
  · have hs := (contDiff_middleStep.differentiable (by simp)
      ((u - D.pivot (simplexRetraction l e)) / D.length)).hasDerivAt
    have h := (hasDerivAt_id u).sub (((hs.comp u (((hasDerivAt_id u).sub_const
      (D.pivot (simplexRetraction l e))).div_const D.length)).const_sub 1).const_mul
        (D.amount (simplexRetraction l e)))
    refine h.congr_deriv ?_
    simp only [slope]
    ring

/-- The map is strictly increasing in the height. -/
theorem strictMono (e : Fin (l + 1) → ℝ) : StrictMono (D.map · e) :=
  strictMono_of_deriv_pos fun u => by
    rw [(D.isReparam.2 u e).deriv]
    exact D.slope_pos u e

/-- The map moves each height down by at most the amount. -/
theorem map_mem_Icc (u : ℝ) (s : ExtSimplex l) :
    u - D.amount s ≤ D.map u s.1 ∧ D.map u s.1 ≤ u := by
  have h0 : 0 ≤ middleStep ((u - D.pivot s) / D.length) := Real.smoothTransition.nonneg _
  have h1 : middleStep ((u - D.pivot s) / D.length) ≤ 1 := Real.smoothTransition.le_one _
  have := D.amount_nonneg s
  rw [map, simplexRetraction_self]
  constructor <;> nlinarith

/-- Up to a third of the length after the pivot the map is the translation. -/
theorem map_of_le {u : ℝ} {s : ExtSimplex l} (h : 3 * (u - D.pivot s) ≤ D.length) :
    D.map u s.1 = u - D.amount s := by
  rw [map, simplexRetraction_self, middleStep_of_le, sub_zero, mul_one]
  rw [← mul_div_assoc, div_le_one D.length_pos]
  exact h

/-- From two thirds of the length after the pivot on the map is the identity. -/
theorem map_of_ge {u : ℝ} {s : ExtSimplex l} (h : 2 * D.length ≤ 3 * (u - D.pivot s)) :
    D.map u s.1 = u := by
  rw [map, simplexRetraction_self, middleStep_of_ge, sub_self, mul_zero, sub_zero]
  rw [← mul_div_assoc, le_div_iff₀ D.length_pos]
  exact h

/-- There the slope is one. -/
theorem slope_of_ge {u : ℝ} {s : ExtSimplex l} (h : 2 * D.length < 3 * (u - D.pivot s)) :
    D.slope u s.1 = 1 := by
  refine (D.isReparam.2 u s.1).unique ?_
  refine (hasDerivAt_id u).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt continuous_const (continuous_const.mul
    (continuous_id.sub continuous_const))).mem_nhds h] with v hv
  exact D.map_of_ge (show 2 * D.length < 3 * (v - D.pivot s) from hv).le

/-- The slide is pulled back along maps of extended simplices. -/
def pullback (f : Fin (m + 1) → Fin (l + 1)) : SlideData m where
  pivot s := D.pivot (ExtSimplex.map f s)
  isSmooth_pivot := D.isSmooth_pivot.comp_map f
  amount s := D.amount (ExtSimplex.map f s)
  isSmooth_amount := D.isSmooth_amount.comp_map f
  amount_nonneg _ := D.amount_nonneg _
  length := D.length
  length_pos := D.length_pos

variable {A B C : CobObj F E d l}

/-- A bordism can be slid to start at the times `q`. -/
structure Applies (W : Bordism A B) (q : ExtSimplex l → ℝ) : Prop where
  /-- The times are smooth. -/
  smooth : ExtSimplex.IsSmooth q
  /-- The new start is not after the pivot. -/
  le_pivot : ∀ s, q s ≤ D.pivot s
  /-- The translated new start is not after the old one. -/
  sub_le : ∀ s, q s - D.amount s ≤ A.time s
  /-- The bordism goes on until the transition is over. -/
  pivot_add_le : ∀ s, D.pivot s + D.length ≤ B.time s

/-- Far enough up the pullback is the long manifold itself. -/
theorem mem_graphMove_of_ge {G : Set (GraphInf F E 1 l)} (hG : IsStructuredFamily F E d univ G)
    {z : GraphInf F E 1 l}
    (hz : 2 * D.length < 3 * (graphTime z - D.pivot (graphParam z))) :
    z ∈ graphMove D.map D.slope G ↔ z ∈ G := by
  have hpt : movePoint D.map z.1.1 = movePoint (fun u _ => u) z.1.1 :=
    Prod.ext rfl (Prod.ext (funext fun _ => D.map_of_ge hz.le) rfl)
  refine (mem_graphMove_congr (φ := D.map) (φ' := D.slope) (ψ := fun u _ => u)
    (ψ' := fun _ _ => 1) (z := z) (z' := z) hpt rfl rfl (D.slope_of_ge hz)
    fun _ _ => Iff.rfl).trans ?_
  rw [graphMove_id hG (fun _ _ => rfl) (fun _ _ => rfl)]

/-- Where the map lands before the old start the pullback is the cylinder. -/
theorem mem_graphMove_of_lt (W : Bordism A B) {ε : ExtSimplex l → ℝ}
    (hε : ∀ z : GraphInf F E 1 l, graphTime z < A.time (graphParam z) + ε (graphParam z) →
      (z ∈ longGraph (CobHom.bordism W : A ⟶ B) ↔ z ∈ A.cylinder))
    {z : GraphInf F E 1 l}
    (hz : D.map (graphTime z) (graphParam z).1 < A.time (graphParam z) + ε (graphParam z)) :
    z ∈ graphMove D.map D.slope (longGraph (CobHom.bordism W : A ⟶ B)) ↔ z ∈ A.cylinder := by
  refine (mem_graphMove_congr (φ := D.map) (φ' := D.slope) (ψ := D.map) (ψ' := D.slope)
    (z := z) (z' := z) (G' := A.cylinder) rfl rfl rfl rfl fun w hw => ?_).trans
    (TimeBounded.mem_graphMove_invariant A.isFamily (mem_iff_setTime_mem A.translate_mem))
  refine hε w ?_
  have ht : graphTime w = D.map (graphTime z) (graphParam z).1 :=
    congrFun (congrArg Prod.fst hw) 0
  have hp : graphParam w = graphParam z :=
    (congrArg (fun q : (Fin 1 → ℝ) × ExtSimplex l => q.2) hw :)
  rw [ht, hp]
  exact hz

variable {D}

/-- The slid bordism. -/
def bordism {W : Bordism A B} {q : ExtSimplex l → ℝ} (h : D.Applies W q) :
    Bordism (retime A h.smooth) B where
  graph := graphMove D.map D.slope (longGraph (CobHom.bordism W : A ⟶ B)) ∩
    {z | q (graphParam z) ≤ graphTime z ∧ graphTime z ≤ B.time (graphParam z)}
  time_lt s := by
    change q s < B.time s
    linarith [h.le_pivot s, h.pivot_add_le s, D.length_pos]
  time_le_graphTime _ hz := hz.2.1
  graphTime_le_time _ hz := hz.2.2
  collar_left := by
    obtain ⟨ε, hεc, hpos, hε⟩ := exists_collar_longGraph_left (CobHom.bordism W : A ⟶ B)
    refine ⟨fun s => min (ε s) (D.length / 3), hεc.min continuous_const,
      fun s => lt_min (hpos s) (by linarith [D.length_pos]), fun z h₁ h₂ => ?_⟩
    set s := graphParam z
    change q s ≤ graphTime z at h₁
    change graphTime z < q s + min (ε s) (D.length / 3) at h₂
    have hl := min_le_left (ε s) (D.length / 3)
    have hr := min_le_right (ε s) (D.length / 3)
    have hp := h.le_pivot s
    refine (and_iff_left ⟨h₁, by linarith [h.pivot_add_le s, D.length_pos]⟩).trans
      (D.mem_graphMove_of_lt W hε ?_)
    rw [D.map_of_le (by linarith)]
    linarith [h.sub_le s]
  collar_right := by
    obtain ⟨ε, hεc, hpos, hε⟩ := exists_collar_longGraph_right (CobHom.bordism W : A ⟶ B)
    refine ⟨fun s => min (ε s) (D.length / 3), hεc.min continuous_const,
      fun s => lt_min (hpos s) (by linarith [D.length_pos]), fun z h₁ h₂ => ?_⟩
    set s := graphParam z
    change graphTime z ≤ B.time s at h₁
    change B.time s - min (ε s) (D.length / 3) < graphTime z at h₂
    have hl := min_le_left (ε s) (D.length / 3)
    have hr := min_le_right (ε s) (D.length / 3)
    have hT := h.pivot_add_le s
    refine (and_iff_left ⟨by linarith [h.le_pivot s, D.length_pos], h₁⟩).trans
      ((D.mem_graphMove_of_ge (isStructuredFamily_longGraph _) (by linarith)).trans (hε z ?_))
    linarith
  isFamily := by
    have hfam : IsStructuredFamily F E d univ
        (graphMove D.map D.slope (longGraph (CobHom.bordism W : A ⟶ B))) :=
      isStructuredFamily_graphMove D.isReparam (fun u e => (D.slope_pos u e).le)
        (fun _ => Iff.rfl) (isStructuredFamily_longGraph _)
        fun p hp => absurd hp (D.slope_pos _ _).ne'
    convert hfam.restrict (isOpen_timeSlab (retime A h.smooth).continuous_time B.continuous_time)
      (subset_univ _) using 1
    ext z
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.1.le, h.2.2.le⟩, h.2⟩⟩

/-- A slide by zero changes nothing. -/
theorem bordism_zero {W : Bordism A B} (h : D.Applies W A.time) (h0 : ∀ s, D.amount s = 0) :
    bordism h = W := by
  refine Bordism.ext (Set.ext fun z => ?_)
  have hm : ∀ u (s : ExtSimplex l), D.map u s.1 = u := fun u s => by
    simp [map, simplexRetraction_self, h0]
  have hs : ∀ u (s : ExtSimplex l), D.slope u s.1 = 1 := fun u s => by
    simp [slope, simplexRetraction_self, h0]
  change z ∈ graphMove D.map D.slope (longGraph (CobHom.bordism W : A ⟶ B)) ∧ _ ↔ z ∈ W.graph
  rw [graphMove_id (isStructuredFamily_longGraph _) hm hs]
  refine ⟨fun hz => (mem_longGraph_bordism W hz.2.1 hz.2.2).1 hz.1, fun hz => ?_⟩
  have h1 := W.time_le_graphTime z hz
  have h2 := W.graphTime_le_time z hz
  exact ⟨(mem_longGraph_bordism W h1 h2).2 hz, h1, h2⟩

/-- What comes after the transition is not slid. -/
theorem bordism_comp {W : Bordism A B} {W' : Bordism B C} {q : ExtSimplex l → ℝ}
    (h : D.Applies W q) (h' : D.Applies (W.comp W') q) :
    bordism h' = (bordism h).comp W' := by
  refine Bordism.ext (Set.ext fun z => ?_)
  set s := graphParam z
  let f : A ⟶ B := CobHom.bordism W
  let g : B ⟶ C := CobHom.bordism W'
  have hL : (CobHom.bordism (W.comp W') : A ⟶ C) = f ≫ g := rfl
  have hle : graphTime z ≤ B.time s →
      (z ∈ graphMove D.map D.slope (longGraph (f ≫ g)) ↔
        z ∈ graphMove D.map D.slope (longGraph f)) := fun hz => by
    refine mem_graphMove_congr rfl rfl rfl rfl fun w hw => mem_longGraph_comp_of_le _ _ ?_
    have ht : graphTime w = D.map (graphTime z) s.1 := congrFun (congrArg Prod.fst hw) 0
    have hp : graphParam w = s :=
      (congrArg (fun q : (Fin 1 → ℝ) × ExtSimplex l => q.2) hw :)
    rw [ht, hp]
    exact (D.map_mem_Icc _ _).2.trans hz
  change z ∈ graphMove D.map D.slope (longGraph (CobHom.bordism (W.comp W') : A ⟶ C)) ∧ _ ↔
    (z ∈ graphMove D.map D.slope (longGraph f) ∧ _) ∨ z ∈ W'.graph
  rw [hL]
  constructor
  · rintro ⟨hz, h1, h2⟩
    rcases le_or_gt (graphTime z) (B.time s) with hb | hb
    · exact Or.inl ⟨(hle hb).1 hz, h1, hb⟩
    · rw [D.mem_graphMove_of_ge (isStructuredFamily_longGraph _)
        (by linarith [h.pivot_add_le s, D.length_pos]), mem_longGraph_comp_of_ge _ _ hb.le,
        mem_longGraph_bordism W' hb.le h2] at hz
      exact Or.inr hz
  · rintro (⟨hz, h1, h2⟩ | hz)
    · exact ⟨(hle h2).2 hz, h1, h2.trans (W'.time_lt s).le⟩
    · have h1 := W'.time_le_graphTime z hz
      have h2 := W'.graphTime_le_time z hz
      have hT := h.pivot_add_le s
      have hq := h.le_pivot s
      refine ⟨?_, by linarith [D.length_pos], h2⟩
      rw [D.mem_graphMove_of_ge (isStructuredFamily_longGraph _)
        (by linarith [D.length_pos]), mem_longGraph_comp_of_ge _ _ h1,
        mem_longGraph_bordism W' h1 h2]
      exact hz

/-- A cylinder prepended after sliding lowers the new start. -/
theorem straight_comp_bordism {W : Bordism A B} {q q' : ExtSimplex l → ℝ} (h : D.Applies W q)
    (h' : D.Applies W q') (hqq : ∀ s, q' s < q s) :
    (straightBordism A h'.smooth h.smooth hqq).comp (bordism h) = bordism h' := by
  refine Bordism.ext (Set.ext fun z => ?_)
  set s := graphParam z
  obtain ⟨ε, -, hpos, hε⟩ := exists_collar_longGraph_left (CobHom.bordism W : A ⟶ B)
  have hlow : graphTime z ≤ q s →
      (z ∈ graphMove D.map D.slope (longGraph (CobHom.bordism W : A ⟶ B)) ↔ z ∈ A.cylinder) :=
    fun hz => D.mem_graphMove_of_lt W hε (by
      refine lt_of_le_of_lt ((D.strictMono s.1).monotone hz) ?_
      change D.map (q s) s.1 < _
      rw [D.map_of_le (by linarith [h.le_pivot s, D.length_pos])]
      linarith [h.sub_le s, hpos s])
  constructor
  · rintro (⟨hz, h1, h2⟩ | ⟨hz, h1, h2⟩)
    · refine ⟨(hlow h2).2 hz, h1, ?_⟩
      have hb : q s < B.time s := (bordism h).time_lt s
      linarith
    · exact ⟨hz, le_trans (hqq s).le h1, h2⟩
  · rintro ⟨hz, h1, h2⟩
    rcases le_total (graphTime z) (q s) with hq | hq
    · exact Or.inl ⟨(hlow hq).1 hz, h1, hq⟩
    · exact Or.inr ⟨hz, hq, h2⟩

/-- The pulled back slide applies to the pulled back bordism. -/
theorem Applies.pullback {W : Bordism A B} {q : ExtSimplex l → ℝ} (h : D.Applies W q)
    (f : Fin (m + 1) → Fin (l + 1)) :
    (D.pullback f).Applies (W.pullback f) (fun s => q (ExtSimplex.map f s)) where
  smooth := h.smooth.comp_map f
  le_pivot _ := h.le_pivot _
  sub_le _ := h.sub_le _
  pivot_add_le _ := h.pivot_add_le _

/-- Sliding commutes with pullback. -/
theorem bordism_pullback {W : Bordism A B} {q : ExtSimplex l → ℝ} (h : D.Applies W q)
    (f : Fin (m + 1) → Fin (l + 1)) :
    (bordism h).pullback f = bordism (h.pullback f) := by
  refine Bordism.ext ?_
  change GraphInf.map f ⁻¹' (graphMove D.map D.slope _ ∩ _) = graphMove _ _ _ ∩ _
  rw [preimage_inter, preimage_graphMove f (ψ := (D.pullback f).map) (ψ' := (D.pullback f).slope)
    (fun u s => by simp [map, SlideData.pullback, simplexRetraction_self])
    (fun u s => by simp [slope, SlideData.pullback, simplexRetraction_self]), longGraph_pullback]
  rfl

/-- Sliding keeps positive boundary. -/
theorem isPositiveBordism {W : Bordism A B} {q : ExtSimplex l → ℝ} (h : D.Applies W q)
    (hW : PositiveBoundary.IsPositiveBordism W) :
    PositiveBoundary.IsPositiveBordism (bordism h) := by
  intro s
  set L := longGraph (CobHom.bordism W : A ⟶ B)
  have hLfam : IsStructuredFamily F E d univ L := isStructuredFamily_longGraph _
  set S := PositiveBoundary.slice L s
  -- the long manifold reaches the outgoing end from below the old start
  set a' := D.map (q s) s.1
  have hqT : q s < B.time s := (bordism h).time_lt s
  have ha' : a' ≤ A.time s := by
    simp only [a']
    rw [D.map_of_le (by linarith [h.le_pivot s, D.length_pos])]
    exact h.sub_le s
  have hlow : ∀ v u u', u ≤ A.time s → u' ≤ A.time s → (v, u) ∈ S → (v, u') ∈ S := by
    intro v u u' hu hu' hv
    obtain ⟨ε, -, hpos, hε⟩ := exists_collar_longGraph_left (CobHom.bordism W : A ⟶ B)
    obtain ⟨z, hz, e1, e2, rfl⟩ := PositiveBoundary.mem_slice_iff.1 hv
    refine PositiveBoundary.mem_slice_iff.2 ⟨setTime u' z, ?_, e1, rfl, rfl⟩
    have hz' : z ∈ A.cylinder := (hε z (by
      have e2' : graphTime z = u := e2
      linarith [hpos (graphParam z)])).1 hz
    exact (hε (setTime u' z) (lt_of_le_of_lt hu' (lt_add_of_pos_right _ (hpos _)))).2
      ((mem_iff_setTime_mem A.translate_mem _ z).1 hz')
  have hcompact : ∀ (G : Set (GraphInf F E 1 l)), IsStructuredFamily F E d univ G → ∀ a b,
      IsCompact (PositiveBoundary.slab (PositiveBoundary.slice G s) Prod.snd a b) := by
    intro G hG a b
    obtain ⟨U, -, hsU, r, M, f, hM, -, hfG⟩ := hG s
    have hslice : PositiveBoundary.slice G s = PositiveBoundary.slice (bundleGraph f) s := by
      ext p
      simp only [hfG, PositiveBoundary.mem_slice_iff]
      exact exists_congr fun z => ⟨fun hz => ⟨⟨hz.1, show graphParam z ∈ U from hz.2.2.2 ▸ hsU⟩,
        hz.2⟩, fun hz => ⟨hz.1.1, hz.2⟩⟩
    rw [hslice]
    exact isCompact_slab_slice hM s (fun _ => ⟨trivial, hsU⟩) a b
  have hWS : PositiveBoundary.Reaches S Prod.snd (A.time s) (B.time s) := by
    refine (reaches_congr_slab (hcompact L hLfam _ _) ?_).1 (hW s)
    ext p
    simp only [PositiveBoundary.slab, mem_inter_iff, mem_ofPred_eq, L,
      PositiveBoundary.mem_slice_iff]
    refine and_congr_left fun hp => ?_
    constructor
    · rintro ⟨z, hz, e1, e2, rfl⟩
      exact ⟨z, (mem_longGraph_bordism W (e2 ▸ hp.1) (e2 ▸ hp.2)).2 hz, e1, e2, rfl⟩
    · rintro ⟨z, hz, e1, e2, rfl⟩
      exact ⟨z, (mem_longGraph_bordism W (e2 ▸ hp.1) (e2 ▸ hp.2)).1 hz, e1, e2, rfl⟩
  have hall : PositiveBoundary.Reaches S Prod.snd a' (B.time s) :=
    (reaches_below fun v u u' _ hu _ hu' hv => hlow v u u' hu hu' hv).trans hWS ha'
  -- move it by the inverse of the slide
  have hsurj : Function.Surjective (D.map · s.1) := by
    intro y
    have hc : Continuous (D.map · s.1) :=
      continuous_iff_continuousAt.2 fun u => (D.isReparam.2 u s.1).continuousAt
    obtain ⟨u, -, hu⟩ := intermediate_value_Icc
      (by linarith [D.amount_nonneg s] : y ≤ y + D.amount s) hc.continuousOn
      ⟨(D.map_mem_Icc y s).2, by linarith [(D.map_mem_Icc (y + D.amount s) s).1]⟩
    exact ⟨u, hu⟩
  let e := StrictMono.orderIsoOfSurjective _ (D.strictMono s.1) hsurj
  have hinv : Continuous fun p : (ℕ → ℝ) × ℝ => ((p.1, e.symm p.2) : (ℕ → ℝ) × ℝ) :=
    continuous_fst.prodMk (e.toHomeomorph.symm.continuous.comp continuous_snd)
  set T := PositiveBoundary.slice (graphMove D.map D.slope L) s
  have hmem : ∀ p, p ∈ T ↔ (p.1, D.map p.2 s.1) ∈ S := fun p =>
    TimeBounded.mem_slice_graphMove hLfam
  have htop : D.map (B.time s) s.1 = B.time s :=
    D.map_of_ge (by linarith [h.pivot_add_le s, D.length_pos])
  have hT : PositiveBoundary.Reaches T Prod.snd (q s) (B.time s) := by
    refine TimeBounded.reaches_of_monotone hinv (fun p hp ha => ⟨?_, ?_⟩) ?_ (fun p _ hb => ?_)
      hall
    · rw [hmem]
      change (p.1, e (e.symm p.2)) ∈ S
      rw [e.apply_symm_apply]
      exact hp
    · rw [← e.le_iff_le, OrderIso.apply_symm_apply]
      exact ha
    · intro p hp hq
      exact ⟨(p.1, D.map p.2 s.1), (hmem p).1 hp, (D.strictMono s.1).monotone hq,
        Prod.ext rfl (e.symm_apply_apply p.2)⟩
    · rw [← e.le_iff_le, OrderIso.apply_symm_apply]
      exact htop.trans_le hb
  have hfam : IsStructuredFamily F E d univ (graphMove D.map D.slope L) :=
    isStructuredFamily_graphMove D.isReparam (fun u e => (D.slope_pos u e).le)
      (fun _ => Iff.rfl) hLfam fun p hp => absurd hp (D.slope_pos _ _).ne'
  refine (reaches_congr_slab (hcompact _ hfam _ _) ?_).2 hT
  ext p
  simp only [PositiveBoundary.slab, mem_inter_iff, mem_ofPred_eq, PositiveBoundary.mem_slice_iff]
  refine and_congr_left fun hp => ?_
  constructor
  · rintro ⟨z, hz, e1, e2, rfl⟩
    exact ⟨z, hz.1, e1, e2, rfl⟩
  · rintro ⟨z, hz, e1, e2, rfl⟩
    exact ⟨z, ⟨hz, e2 ▸ hp.1, e2 ▸ hp.2⟩, e1, e2, rfl⟩

end SlideData

end StableMappingClass.Trace
