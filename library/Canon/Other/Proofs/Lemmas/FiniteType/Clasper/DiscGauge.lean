import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.NodeArm
import Canon.Other.Proofs.Lemmas.Topology.GaugeExtension
import Canon.Other.Proofs.FiniteType.Clasper.Surgery

/-!
# The gauges of the disc of an oval at a node

In a clasper of one node with three arms the disc of an oval at the node gives gauges with values
in `ℤ` off that oval, one jump across the disc. Their monodromy is `-1` round the oval, they have
a potential along every component of the link other than the two of their edge, and none along
the leaf of their edge.

## Main definitions

* `Canon.GraphClasper.IsThreeArmed.discGauges`: the gauges.

## Main results

* `Canon.GraphClasper.IsThreeArmed.monodromy_smallMeridian`
* `Canon.GraphClasper.IsThreeArmed.exists_potential_component`
* `Canon.GraphClasper.IsThreeArmed.not_isPotential_leaf`
-/

noncomputable section

open Set Topology Filter Function
open scoped Manifold ContDiff

namespace Canon

open Clasper
open UnknotTube (V)
open PoincareStar (planeSide ovalSq mem_oval_iff continuous_planeSide ovalSq_of_le ovalSq_le_one
  half_le_ovalSq mem_Icc_of_lt_ovalSq ovalSq_of_eleven_le)

/-- The closed disc of the oval. -/
def Clasper.ovalPlate : Set V := {p | p 2 = 0 ∧ 0 ≤ planeSide p}

theorem Clasper.ovalPlate_bounds {p : V} (hp : p ∈ ovalPlate) :
    -7 / 4 < p 0 ∧ p 0 < 47 / 4 ∧ |p 1| ≤ 1 := by
  obtain ⟨-, h⟩ := hp
  rw [planeSide] at h
  obtain ⟨h₁, h₂⟩ := mem_Icc_of_lt_ovalSq (x := p 0) (c := -1 / 4) (by norm_num)
    (by nlinarith [sq_nonneg (p 1)])
  exact ⟨by linarith, by linarith,
    abs_le_one_iff_mul_self_le_one.2 (by nlinarith [ovalSq_le_one (p 0)])⟩

theorem Clasper.ovalPlate_subset : ovalPlate ⊆ armBox := fun p hp => by
  obtain ⟨h₁, h₂, h₃⟩ := ovalPlate_bounds hp
  exact ⟨by linarith, by linarith, h₃.trans_lt one_lt_two, by simp [hp.1]⟩

theorem Clasper.isCompact_ovalPlate : IsCompact ovalPlate := by
  refine Metric.isCompact_of_isClosed_isBounded ((isClosed_eq (PiLp.continuous_apply 2 _ 2)
    continuous_const).inter (isClosed_le continuous_const continuous_planeSide)) ?_
  refine (Metric.isBounded_closedBall (x := (0 : V)) (r := 14)).subset fun p hp => ?_
  obtain ⟨h₁, h₂, h₃⟩ := ovalPlate_bounds hp
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Real.sqrt_le_iff,
    Fin.sum_univ_three]
  refine ⟨by norm_num, ?_⟩
  simp only [Real.norm_eq_abs, sq_abs, hp.1]
  rw [abs_le] at h₃
  nlinarith

theorem Clasper.oval_subset_armBox : widen '' roundOval ⊆ armBox := fun _ hp =>
  ovalPlate_subset ⟨(mem_oval_iff.1 hp).1, (mem_oval_iff.1 hp).2.ge⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M}

namespace GraphClasper

/-- A component of the link is the image of the oval in the glued chart. -/
theorem halfEdgeImage_eq_image_oval (G : GraphClasper o) (i : Fin G.numEdges × Bool) :
    G.halfEdgeImage i hairpin = G.halfChart i '' (widen '' roundOval) := by
  obtain ⟨W, K, -, -, -, hK, -, -, hS⟩ := G.exists_ovalLink
  rw [← (hS.2 i).2.1, ← hK.range_core, ← range_comp]
  rfl

namespace IsThreeArmed

variable {G : GraphClasper o} {v : Fin G.numConstituents} {a : Fin 3 → Fin G.numEdges × Bool}
  (h : G.IsThreeArmed v a)
include h

theorem apply_ne_farEnd (j l : Fin 3) : a l ≠ G.farEnd (a j) := fun e => by
  have hk := h.kind_leaf j
  rw [← e, h.attach_fst, h.kind_node] at hk
  exact Constituent.noConfusion hk

theorem fst_apply_ne {j l : Fin 3} (hlj : l ≠ j) : (a l).1 ≠ (a j).1 :=
  fun e => hlj (h.edge_injective e)

/-- Of the leaves the box of an arm meets that of its own edge only. -/
theorem eq_of_mem_component_far {j l : Fin 3} {p : V} (hp : p ∈ armBox)
    (hi : G.halfChart (a j) p ∈ G.halfEdgeImage (G.farEnd (a l)) hairpin) : l = j := by
  by_contra hlj
  obtain ⟨l', -, e, -⟩ := h.exists_of_mem_component (i := G.farEnd (a l))
    (h.fst_apply_ne hlj) hp hi
  exact h.apply_ne_farEnd l l' e.symm

/-- Another oval of the node crosses the disc at most where its own first coordinate is zero. -/
theorem of_mem_component_plate {j l : Fin 3} (hlj : l ≠ j) {q : V} (hq : q ∈ widen '' roundOval)
    (hm : G.halfChart (a l) q ∈ G.halfChart (a j) '' ovalPlate) : l = j + 2 ∧ q 0 = 0 := by
  obtain ⟨p, hp, he⟩ := hm
  obtain ⟨l', -, hl', r, hr, e⟩ := h.exists_of_mem_component (j := j) (i := a l)
    (h.fst_apply_ne hlj) (ovalPlate_subset hp)
    (he ▸ G.halfEdgeImage_eq_image_oval (a l) ▸ mem_image_of_mem _ hq)
  obtain rfl : l' = l := h.edge_injective (congrArg Prod.fst hl'.symm)
  obtain ⟨hp2, hps⟩ := hp
  rcases (by decide : ∀ j l : Fin 3, l ≠ j → l = j + 1 ∨ l = j + 2) j l' hlj with rfl | rfl
  · -- the tip of that oval is outside
    exfalso
    have e₀ := nodeTurn_coord e j
    have e₁ := nodeTurn_coord e (j + 1)
    have e₂ := nodeTurn_coord e (j + 2)
    simp only [sub_self, add_sub_cancel_left, sub_add_cancel_left, add_sub_add_left_eq_sub] at e₀ e₁ e₂
    change p 0 = r 2 at e₀
    change p 2 = r 1 at e₂
    rw [planeSide, e₀, hr.2.2, PoincareStar.ovalSq_zero, e₁,
      eq_of_mem_of_height_eq_zero hr (e₂ ▸ hp2)] at hps
    norm_num at hps
  · have e₀ := nodeTurn_coord e j
    have e₂ := nodeTurn_coord e (j + 2)
    simp only [sub_self, add_sub_cancel_left, sub_add_cancel_left] at e₀ e₂
    change p 2 = r 0 at e₂
    refine ⟨rfl, ?_⟩
    have hr0 : r 0 = 0 := by rw [← e₂, hp2]
    have hr1 := (hairpin_bounds hr).1.2.2
    have hrB : r ∈ armBox :=
      ⟨by linarith, by linarith, hr1.trans_lt one_lt_two, by simp [hr.2.2]⟩
    change p 0 = r 1 at e₀
    have : G.halfChart (a (j + 2)) r = G.halfChart (a (j + 2)) q := by
      rw [← he, halfChart, if_pos (by linarith), h.nearChart_eq, ← e, halfChart,
        if_pos (by linarith [(abs_le.1 hr1).2]), h.nearChart_eq]
    rw [← h.injOn_arm _ hrB (oval_subset_armBox hq) this, hr0]

/-- The glued chart takes open parts of the box to open sets. -/
theorem isOpen_arm_image (j : Fin 3) {S : Set V} (hS : IsOpen S) :
    IsOpen (G.halfChart (a j) '' {p | p ∈ armBox ∧ p ∈ S}) := by
  rw [show G.halfChart (a j) '' {p | p ∈ armBox ∧ p ∈ S} =
      armBox.domRestrict (G.halfChart (a j)) '' (Subtype.val ⁻¹' S) by
    ext y; simp [domRestrict]; grind]
  exact (h.isOpenEmbedding_arm j).isOpenMap _ (hS.preimage continuous_subtype_val)

variable [T2Space M]

open scoped Classical in
/-- The gauges of the disc: one jump, downwards across the disc seen from above. -/
def discGauges (j : Fin 3) :
    LocalGauges ↥(G.halfEdgeImage (a j) hairpin)ᶜ (Multiplicative ℤ) Bool where
  baseSet b := Subtype.val ⁻¹' bif b then G.halfChart (a j) '' {p | p ∈ armBox ∧ 0 < planeSide p}
    else (G.halfChart (a j) '' ovalPlate)ᶜ
  isOpen_baseSet b := by
    refine IsOpen.preimage continuous_subtype_val ?_
    cases b
    · exact ((isCompact_ovalPlate.image_of_continuousOn
        ((continuousOn_iff_continuous_domRestrict.2 (h.isOpenEmbedding_arm j).continuous).mono
          ovalPlate_subset)).isClosed).isOpen_compl
    · exact h.isOpen_arm_image j (isOpen_lt continuous_const continuous_planeSide)
  exists_mem y := by
    by_cases hy : (y : M) ∈ G.halfChart (a j) '' ovalPlate
    · obtain ⟨p, hp, he⟩ := hy
      refine ⟨true, p, ⟨ovalPlate_subset hp, lt_of_le_of_ne hp.2 fun e => y.2 ?_⟩, he⟩
      rw [← he]
      exact (h.mem_component_iff_node j (ovalPlate_subset hp)).2 ⟨hp.1, e.symm⟩
    · exact ⟨false, hy⟩
  gauge b y := if b ∧ (y : M) ∈ G.halfChart (a j) '' {p | p ∈ armBox ∧ 0 < p 2} then .ofAdd 1 else 1
  eventually_eq b c y hy := by
    classical
    -- beside the disc the points are on one side of it
    have key : (y : M) ∈ G.halfChart (a j) '' {p | p ∈ armBox ∧ 0 < planeSide p} →
        (y : M) ∉ G.halfChart (a j) '' ovalPlate → ∀ᶠ w : ↥(G.halfEdgeImage (a j) hairpin)ᶜ in 𝓝 y,
          ((w : M) ∈ G.halfChart (a j) '' {p | p ∈ armBox ∧ 0 < p 2} ↔
            (y : M) ∈ G.halfChart (a j) '' {p | p ∈ armBox ∧ 0 < p 2}) := by
      rintro ⟨p, ⟨hpB, hps⟩, he⟩ hn
      have hp2 : p 2 ≠ 0 := fun e => hn ⟨p, ⟨e, hps.le⟩, he⟩
      have hy' : (y : M) ∈ G.halfChart (a j) '' {q | q ∈ armBox ∧ q ∈ {q | 0 < q 2 * p 2}} :=
        ⟨p, ⟨hpB, mul_self_pos.2 hp2⟩, he⟩
      filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
        ((h.isOpen_arm_image j (isOpen_lt continuous_const
          ((PiLp.continuous_apply 2 _ 2).mul continuous_const))).mem_nhds hy')]
      rintro w ⟨q, ⟨hqB, hq⟩, hw⟩
      rw [← hw, ← he, (h.injOn_arm j).mem_image_iff (fun x hx => hx.1) hqB,
        (h.injOn_arm j).mem_image_iff (fun x hx => hx.1) hpB]
      exact ⟨fun h' => ⟨hpB, (pos_iff_pos_of_mul_pos hq).1 h'.2⟩,
        fun h' => ⟨hqB, (pos_iff_pos_of_mul_pos hq).2 h'.2⟩⟩
    cases b <;> cases c
    · exact Eventually.of_forall fun w => by simp
    · filter_upwards [key hy.2 hy.1] with w hw
      simp [hw]
    · filter_upwards [key hy.1 hy.2] with w hw
      simp [hw]
    · exact Eventually.of_forall fun w => by simp

/-- The monodromy round the oval, upwards at the middle of its far side. -/
theorem monodromy_smallMeridian (j : Fin 3) (γ : C(ℝ, ↥(G.halfEdgeImage (a j) hairpin)ᶜ))
    (hγ : ∀ t, (γ t : M) =
      G.halfChart (a j) !₂[5, 1 + Real.cos t / 2, Real.sin t / 2]) :
    (h.discGauges j).monodromy γ = Multiplicative.ofAdd (-1) := by
  obtain ⟨H, hH⟩ := LocalGauges.exists_potential_path (L := h.discGauges j) γ
  have hB : ∀ t, (!₂[5, 1 + Real.cos t / 2, Real.sin t / 2] : V) ∈ armBox := fun t => by
    refine ⟨by simp; norm_num, by simp; norm_num, ?_, ?_⟩ <;> simp [abs_lt] <;> constructor <;>
      linarith [Real.neg_one_le_cos t, Real.cos_le_one t, Real.neg_one_le_sin t,
        Real.sin_le_one t]
  have hside : ∀ t, planeSide !₂[5, 1 + Real.cos t / 2, Real.sin t / 2] =
      -Real.cos t * (1 + Real.cos t / 4) := fun t => by
    have : ovalSq 5 = 1 := by rw [ovalSq_of_le (by norm_num), profile_eq_one (by norm_num)]
    simp [planeSide, this]; ring
  have hpos : ∀ t, 0 < 1 + Real.cos t / 4 := fun t => by linarith [Real.neg_one_le_cos t]
  -- off the disc for cos t > 0, across it for cos t < 0
  have hout : ∀ {A B : ℝ}, (∀ t ∈ Icc A B, 0 < Real.cos t ∨ Real.sin t ≠ 0) → A ≤ B →
      H A = H B := fun {A B} hAB hle => by
    have := hH.eq_of_isPreconnected (i := false) isPreconnected_Icc (fun t ht => ?_)
      (left_mem_Icc.2 hle) (right_mem_Icc.2 hle)
    · simpa [LocalGauges.comap, discGauges] using this
    rintro ⟨p, hp, he⟩
    rw [hγ] at he
    have hpe := h.injOn_arm j (ovalPlate_subset hp) (hB t) he
    subst hpe
    have h2 : Real.sin t = 0 := by have := hp.1; simpa using this
    have h3 := hp.2
    rw [hside] at h3
    rcases hAB t ht with h' | h'
    · nlinarith [hpos t]
    · exact h' h2
  have hpi := Real.pi_pos
  have e₁ : H 0 = H (3 * Real.pi / 4) := hout (fun t ht => by
    rcases eq_or_lt_of_le ht.1 with rfl | h'
    · simp
    · exact .inr (Real.sin_pos_of_pos_of_lt_pi h' (by linarith [ht.2])).ne') (by linarith)
  have e₂ : H (5 * Real.pi / 4) = H (2 * Real.pi) := hout (fun t ht => by
    rcases eq_or_lt_of_le ht.2 with rfl | h'
    · simp
    · refine .inr fun hs => ?_
      have := Real.sin_pos_of_pos_of_lt_pi (x := t - Real.pi) (by linarith [ht.1]) (by linarith)
      rw [Real.sin_sub_pi, hs] at this
      simp at this) (by linarith)
  have e₃ := hH.eq_of_isPreconnected (i := true) (a := 3 * Real.pi / 4) (b := 5 * Real.pi / 4)
    isPreconnected_Icc (fun t ht => ⟨_, ⟨hB t, by
      rw [hside]
      have : Real.cos t < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt
        (by linarith [ht.1]) (by linarith [ht.2])
      nlinarith [hpos t]⟩, (hγ t).symm⟩)
    (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith))
  have hA : (γ (3 * Real.pi / 4) : M) ∈ G.halfChart (a j) '' {p | p ∈ armBox ∧ 0 < p 2} := by
    rw [hγ]
    refine mem_image_of_mem _ ⟨hB _, ?_⟩
    simpa using Real.sin_pos_of_pos_of_lt_pi (by linarith : (0 : ℝ) < 3 * Real.pi / 4) (by linarith)
  have hB' : (γ (5 * Real.pi / 4) : M) ∉ G.halfChart (a j) '' {p | p ∈ armBox ∧ 0 < p 2} := by
    rw [hγ, (h.injOn_arm j).mem_image_iff (fun x hx => hx.1) (hB _)]
    rintro ⟨-, h'⟩
    have := Real.sin_pos_of_pos_of_lt_pi (x := 5 * Real.pi / 4 - Real.pi) (by linarith) (by linarith)
    rw [Real.sin_sub_pi] at this
    simp at h'
    linarith
  simp only [LocalGauges.comap, discGauges, hA, hB', and_true, and_false, if_true, if_false,
    inv_one, mul_one] at e₃
  rw [LocalGauges.monodromy_eq hH, e₁, ← e₂, ← e₃, mul_comm, inv_mul_cancel_left]
  rfl

/-- Along every component but the two of its edge the gauges have a potential. -/
theorem exists_potential_component {j : Fin 3} {i : Fin G.numEdges × Bool}
    (hi : i.1 ≠ (a j).1) {Y : Type*} [TopologicalSpace Y]
    (f : C(Y, ↥(G.halfEdgeImage (a j) hairpin)ᶜ))
    (hf : ∀ y, (f y : M) ∈ G.halfEdgeImage i hairpin) :
    ∃ s, ((h.discGauges j).comap f).IsPotential s := by
  classical
  by_cases hmiss : ∀ y, (f y : M) ∉ G.halfChart (a j) '' ovalPlate
  · exact ⟨fun _ => 1, .of_exists fun y => ⟨false, hmiss y, Eventually.of_forall fun w => by
      simp [LocalGauges.comap, discGauges]⟩⟩
  push Not at hmiss
  obtain ⟨y₀, hy₀⟩ := hmiss
  obtain ⟨l, hlj, rfl⟩ : ∃ l, l ≠ j ∧ i = a l := by
    obtain ⟨p, hp, he⟩ := hy₀
    obtain ⟨l, hl, rfl, -⟩ :=
      h.exists_of_mem_component hi (ovalPlate_subset hp) (he ▸ hf y₀)
    exact ⟨l, hl, rfl⟩
  refine ⟨fun y => if (f y : M) ∈ G.halfChart (a l) '' {q | q ∈ armBox ∧ 0 < q 0} then
    .ofAdd 1 else 1, .of_exists fun y => ?_⟩
  obtain ⟨q, hq, hqy⟩ := (G.halfEdgeImage_eq_image_oval (a l)).subset (hf y)
  have hqB := oval_subset_armBox hq
  by_cases hq0 : q 0 = 0
  · -- across the disc
    have hl : l = j + 2 := by
      obtain ⟨q', hq', he'⟩ := (G.halfEdgeImage_eq_image_oval (a l)).subset (hf y₀)
      exact (h.of_mem_component_plate hlj hq' (he' ▸ hy₀)).1
    subst hl
    have hturn : ∀ w : V, w ∈ armBox → w 0 < 5 → |w 1| < 3 / 2 →
        (!₂[w 1, w 2, w 0] : V) 0 < 5 ∧ G.halfChart (a (j + 2)) w =
          G.halfChart (a j) !₂[w 1, w 2, w 0] := fun w hw hw5 hw1 => by
      have hp0 : (!₂[w 1, w 2, w 0] : V) 0 < 5 := by simp; linarith [(abs_lt.1 hw1).2]
      refine ⟨hp0, ?_⟩
      rw [halfChart, if_pos hw5, halfChart, if_pos hp0, h.nearChart_eq, h.nearChart_eq]
      congr 1
      have h3 : ∀ (j i : Fin 3), i = j ∨ i = j + 1 ∨ i = j + 2 := by decide
      ext i
      rcases h3 j i with rfl | rfl | rfl <;>
        simp [nodeTurn, show (-2 : Fin 3) = 1 from by decide]
    let S : Set V := {w | (w 0 < 1 ∧ -1 < w 0 ∧ |w 1| < 3 / 2 ∧ |w 2| < 3 / 2) ∧
      0 < planeSide !₂[w 1, w 2, w 0]}
    have hSopen : IsOpen S := by
      have c := fun i : Fin 3 => (UnknotTube.contDiff_coord i).continuous
      refine ((isOpen_lt (c 0) continuous_const).inter ((isOpen_lt continuous_const (c 0)).inter
        ((isOpen_lt (c 1).abs continuous_const).inter (isOpen_lt (c 2).abs continuous_const)))).inter
        (isOpen_lt continuous_const (continuous_planeSide.comp ?_))
      exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
        fin_cases i <;> simp <;> fun_prop)
    have hqS : q ∈ S := by
      obtain ⟨hq2, hqs⟩ := mem_oval_iff.1 hq
      rw [planeSide, hq0, PoincareStar.ovalSq_zero] at hqs
      have h1 : |q 1| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
      refine ⟨⟨by linarith, by linarith, by linarith, by simp [hq2]⟩, ?_⟩
      simp only [planeSide, Matrix.cons_val_zero, Matrix.cons_val_one, hq2]
      have := half_le_ovalSq (x := q 1) (by linarith [(abs_le.1 h1).1])
        (by linarith [(abs_le.1 h1).2])
      simp; linarith
    have hval : ∀ w, f w ∈ Subtype.val ⁻¹' (G.halfChart (a (j + 2)) '' {x | x ∈ armBox ∧ x ∈ S}) →
        (f w : M) ∈ G.halfChart (a j) '' {p | p ∈ armBox ∧ 0 < planeSide p} ∧
        ((f w : M) ∈ G.halfChart (a (j + 2)) '' {x | x ∈ armBox ∧ 0 < x 0} ↔
          (f w : M) ∈ G.halfChart (a j) '' {p | p ∈ armBox ∧ 0 < p 2}) := by
      rintro w ⟨x, ⟨hxB, ⟨⟨hx0, hx0', hx1, hx2⟩, hxs⟩⟩, hxw⟩
      obtain ⟨-, he⟩ := hturn x hxB (by linarith) hx1
      have hpB : (!₂[x 1, x 2, x 0] : V) ∈ armBox := by
        rw [abs_lt] at hx1 hx2
        refine ⟨by simp; linarith, by simp; linarith, ?_, ?_⟩ <;> simp [abs_lt] <;>
          constructor <;> linarith
      rw [← hxw]
      refine ⟨he ▸ mem_image_of_mem _ ⟨hpB, hxs⟩, ?_⟩
      rw [(h.injOn_arm _).mem_image_iff (fun z hz => hz.1) hxB, he,
        (h.injOn_arm _).mem_image_iff (fun z hz => hz.1) hpB]
      simp [hxB, hpB]
    have hy : f y ∈ Subtype.val ⁻¹'
        (G.halfChart (a (j + 2)) '' {x | x ∈ armBox ∧ x ∈ S}) := ⟨q, ⟨hqB, hqS⟩, hqy⟩
    refine ⟨true, (hval y hy).1, ?_⟩
    filter_upwards [f.continuous.continuousAt.preimage_mem_nhds
      (((h.isOpen_arm_image _ hSopen).preimage continuous_subtype_val).mem_nhds hy)] with w hw
    simp [LocalGauges.comap, discGauges, (hval w hw).2, (hval y hy).2]
  · -- off it
    have hn : (f y : M) ∉ G.halfChart (a j) '' ovalPlate := fun hm =>
      hq0 (h.of_mem_component_plate hlj hq (hqy ▸ hm)).2
    refine ⟨false, hn, ?_⟩
    have hy : (f y : M) ∈ G.halfChart (a l) '' {w | w ∈ armBox ∧ w ∈ {w | 0 < w 0 * q 0}} :=
      ⟨q, ⟨hqB, mul_self_pos.2 hq0⟩, hqy⟩
    filter_upwards [(continuous_subtype_val.comp f.continuous).continuousAt.preimage_mem_nhds
      ((h.isOpen_arm_image l (isOpen_lt continuous_const
        ((PiLp.continuous_apply 2 _ 0).mul continuous_const))).mem_nhds hy)]
    rintro w ⟨x, ⟨hxB, hx⟩, hw⟩
    simp only [LocalGauges.comap, discGauges, Bool.false_eq_true, false_and, if_false, inv_one,
      mul_one]
    rw [← hqy, show (f w : M) = G.halfChart (a l) x from hw.symm]
    simp only [(h.injOn_arm l).mem_image_iff (fun z (hz : z ∈ {z | z ∈ armBox ∧ 0 < z 0}) => hz.1)
      hxB, (h.injOn_arm l).mem_image_iff (fun z (hz : z ∈ {z | z ∈ armBox ∧ 0 < z 0}) => hz.1) hqB]
    simp [hxB, hqB, pos_iff_pos_of_mul_pos hx]

/-- Along the leaf of their edge, which crosses the disc once, they have none. -/
theorem not_isPotential_leaf {j : Fin 3} {τ : Circle × ℂ → M} (hτ : IsOpenEmbedding τ)
    (hcore : coreCircle τ = G.halfEdgeImage (G.farEnd (a j)) hairpin)
    (f : C(Circle, ↥(G.halfEdgeImage (a j) hairpin)ᶜ)) (hf : ∀ u, (f u : M) = τ (u, 0))
    (s : Circle → Multiplicative ℤ) : ¬ ((h.discGauges j).comap f).IsPotential s := by
  intro hs
  classical
  set P : ℝ → V := fun c => !₂[17 / 2 + c ^ 2, 0, c]
  have hPB : ∀ {c : ℝ}, |c| < 1 / 2 → P c ∈ armBox := fun {c} hc => by
    rw [abs_lt] at hc
    refine ⟨by simp [P]; nlinarith, by simp [P]; nlinarith, by simp [P], ?_⟩
    simp [P, abs_lt]; constructor <;> linarith
  have hPc : ∀ {c : ℝ}, |c| < 1 / 2 →
      G.halfChart (a j) (P c) ∈ G.halfEdgeImage (G.farEnd (a j)) hairpin := fun {c} hc => by
    refine (h.mem_component_iff_leaf j (hPB hc)).2 ⟨by simp [P], ?_⟩
    rw [show (20 : ℝ) - P c 0 = 23 / 2 - c ^ 2 by simp [P]; ring,
      ovalSq_of_eleven_le (by nlinarith [(abs_lt.1 hc).1, (abs_lt.1 hc).2])]
    simp [P]
  obtain ⟨u₀, hu₀⟩ : ∃ u, τ (u, 0) = G.halfChart (a j) (P 0) :=
    (hcore.symm ▸ hPc (by simp) : _ ∈ coreCircle τ)
  -- the other points of the leaf are off the disc
  have hoff : ∀ u, u ≠ u₀ → f u ∈ (h.discGauges j).baseSet false := by
    rintro u hu ⟨p, hp, he⟩
    have hp0 := ovalPlate_bounds hp
    obtain ⟨h1, h2⟩ := (h.mem_component_iff_leaf j (ovalPlate_subset hp)).1 (by
      rw [he, hf, ← hcore]; exact mem_range_self _)
    rw [hp.1, zero_pow two_ne_zero] at h2
    have h8 : p = P 0 := by
      have h' : (11 : ℝ) ≤ 20 - p 0 := le_of_not_gt fun h' => by
        linarith [half_le_ovalSq (x := 20 - p 0) (by linarith) h'.le]
      rw [ovalSq_of_eleven_le h'] at h2
      ext i; fin_cases i <;> simp [P, h1, hp.1]
      linarith
    rw [h8, ← hu₀, hf] at he
    exact hu (congrArg Prod.fst (hτ.injective he)).symm
  obtain ⟨t₀, rfl⟩ : ∃ t, Circle.exp t = u₀ := ⟨_, Circle.exp_arg u₀⟩
  have hconn : IsPreconnected {u : Circle | u ≠ Circle.exp t₀} := by
    rw [show {u : Circle | u ≠ Circle.exp t₀} = Circle.exp '' Ioo t₀ (t₀ + 2 * Real.pi) from ?_]
    · exact isPreconnected_Ioo.image _ Circle.exp.continuous.continuousOn
    ext u
    refine ⟨fun hu => ?_, ?_⟩
    · obtain ⟨x, hx, hxu⟩ := (Circle.periodic_exp).exists_mem_Ico₀ (by positivity) (Complex.arg u - t₀)
      refine ⟨x + t₀, ⟨lt_of_le_of_ne (by linarith [hx.1]) fun e => hu ?_, by linarith [hx.2]⟩, ?_⟩
      · have : x = 0 := by linarith
        rw [this, Circle.exp_zero, Circle.exp_sub, Circle.exp_arg] at hxu
        exact div_eq_one.1 hxu
      · rw [Circle.exp_add, ← hxu, Circle.exp_sub, Circle.exp_arg, div_mul_cancel]
    · rintro ⟨x, hx, rfl⟩ e
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 e
      have h0 : (0 : ℝ) < m := by nlinarith [hx.1, Real.pi_pos]
      have h1 : (m : ℝ) < 1 := by nlinarith [hx.2, Real.pi_pos]
      norm_cast at h0 h1
      omega
  have hconst : ∀ {u u'}, u ≠ Circle.exp t₀ → u' ≠ Circle.exp t₀ → s u = s u' := fun {u u'} hu hu' => by
    simpa [LocalGauges.comap, discGauges] using
      hs.eq_of_isPreconnected (i := false) hconn hoff hu hu'
  -- near the crossing it jumps
  have hmem : f (Circle.exp t₀) ∈ (h.discGauges j).baseSet true := by
    refine ⟨P 0, ⟨hPB (by simp), ?_⟩, by rw [hf, hu₀]⟩
    show 0 < planeSide (P 0)
    have := half_le_ovalSq (x := 17 / 2) (by norm_num) (by norm_num)
    simp [planeSide, P]; linarith
  have hsign : ∀ δ : ℝ, |δ| < 1 / 2 → δ ≠ 0 → ∃ u, u ≠ Circle.exp t₀ ∧
      τ (u, 0) = G.halfChart (a j) (P δ) := fun δ hδ hδ0 => by
    obtain ⟨u, hu⟩ : ∃ u, τ (u, 0) = G.halfChart (a j) (P δ) :=
      (hcore.symm ▸ hPc hδ : _ ∈ coreCircle τ)
    refine ⟨u, fun e => hδ0 ?_, hu⟩
    have := h.injOn_arm j (hPB (c := 0) (by simp)) (hPB hδ) (by rw [← hu₀, ← hu, e])
    simpa [P] using (congrArg (fun x : V => x 2) this).symm
  have hnear := hs true (Circle.exp t₀) hmem
  obtain ⟨U, hu, hUo, hU⟩ := eventually_nhds_iff.1 hnear
  -- points of the leaf close to the crossing on both sides
  have hPcont : Continuous P := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    fin_cases i <;> simp <;> fun_prop)
  have hgc : ContinuousAt (fun c => G.halfChart (a j) (P c)) 0 :=
    (((continuousOn_iff_continuous_domRestrict.2 (h.isOpenEmbedding_arm j).continuous).continuousAt
      (isOpen_armBox.mem_nhds (hPB (by simp)))).comp hPcont.continuousAt)
  have hev : ∀ᶠ c in 𝓝 (0 : ℝ), G.halfChart (a j) (P c) ∈ τ '' (U ×ˢ univ) :=
    hgc.preimage_mem_nhds (((hτ.isOpenMap _ (hUo.prod isOpen_univ))).mem_nhds
      ⟨_, ⟨hU, mem_univ _⟩, hu₀⟩)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hd : ∀ c : ℝ, |c| = min (δ / 2) (1 / 4) → ∃ u, u ≠ Circle.exp t₀ ∧ u ∈ U ∧
      ((f u : M) ∈ G.halfChart (a j) '' {p | p ∈ armBox ∧ 0 < p 2} ↔ 0 < c) := fun c hc => by
    have hpos : 0 < min (δ / 2) (1 / 4) := by positivity
    have hc1 : |c| < 1 / 2 := by rw [hc]; exact (min_le_right _ _).trans_lt (by norm_num)
    obtain ⟨u, hne, he⟩ := hsign c hc1 (abs_pos.1 (hc ▸ hpos))
    refine ⟨u, hne, ?_, ?_⟩
    · obtain ⟨⟨w, x⟩, ⟨hw, -⟩, hwx⟩ := hball (y := c)
        (by rw [dist_zero_right, Real.norm_eq_abs, hc]; linarith [min_le_left (δ / 2) (1 / 4)])
      rw [← he] at hwx
      have e : w = u := congrArg Prod.fst (hτ.injective hwx)
      exact e ▸ hw
    · rw [hf, he, (h.injOn_arm j).mem_image_iff (fun z hz => hz.1) (hPB hc1)]
      exact ⟨fun h' => by simpa [P] using h'.2, fun h' => ⟨hPB hc1, by simpa [P] using h'⟩⟩
  have hm : 0 < min (δ / 2) (1 / 4) := by positivity
  obtain ⟨u₁, hu₁, hU₁, e₁⟩ := hd (min (δ / 2) (1 / 4)) (abs_of_pos hm)
  obtain ⟨u₂, hu₂, hU₂, e₂⟩ := hd (-min (δ / 2) (1 / 4)) (by rw [abs_neg, abs_of_pos hm])
  have := (hu u₁ hU₁).trans (hu u₂ hU₂).symm
  simp only [LocalGauges.comap, discGauges, true_and] at this
  rw [if_pos (e₁.2 hm), if_neg (mt e₂.1 (not_lt.2 (neg_nonpos.2 hm.le))), hconst hu₁ hu₂] at this
  simp at this

end IsThreeArmed

end GraphClasper

end Canon
