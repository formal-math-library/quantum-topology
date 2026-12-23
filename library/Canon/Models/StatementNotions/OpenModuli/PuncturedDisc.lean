/-
Discs with open and closed boundaries, cut out of the half-plane.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.HalfPlaneDiscs
import Canon.StatementNotions.OpenModuli.OpenClosedFamily

/-!
# Discs with open and closed boundaries

Discs and half-discs taken out of a large half-disc leave a disc with an incoming boundary for each
of them, closed for a disc and open for a half-disc, and one outgoing open boundary.

## Main definitions

* `StatementNotions.OpenModuli.PuncturedDisc.family`: the disc with these boundaries.
-/

open Set Filter Topology TopologicalSpace Manifold
open scoped Manifold ContDiff

universe u

noncomputable section

namespace StatementNotions.OpenModuli

namespace PuncturedDisc

variable {c o : ℕ}

/-- The boundaries from left to right: the open ones, then the closed ones. -/
def index (k : Fin c ⊕ Fin o) : ℕ := k.elim (fun i => o + i.1) Fin.val

theorem index_injective : Function.Injective (index (c := c) (o := o)) := by
  rintro (i | i) (j | j) e <;> simp only [index, Sum.elim_inl, Sum.elim_inr] at e
  · exact congrArg _ (Fin.ext (by omega))
  · omega
  · omega
  · exact congrArg _ (Fin.ext e)

theorem index_lt (k : Fin c ⊕ Fin o) : index k < c + o := by
  rcases k with i | i <;> simp only [index, Sum.elim_inl, Sum.elim_inr] <;> omega

/-- The second coordinate of the centre of the boundary `k`. -/
def position (k : Fin c ⊕ Fin o) : ℝ := 16 * index k

/-- The centre of the boundary `k`, at height `9` for a disc and `0` for a half-disc. -/
def centre (k : Fin c ⊕ Fin o) : Plane := !₂[k.elim (fun _ => 9) fun _ => 0, position k]

theorem le_abs_position_sub {k l : Fin c ⊕ Fin o} (h : k ≠ l) :
    16 ≤ |position k - position l| := by
  have h' : (1 : ℝ) ≤ |(index k : ℝ) - index l| := by
    have := Int.one_le_abs (sub_ne_zero.2 fun e : (index k : ℤ) = index l =>
      h (index_injective (by exact_mod_cast e)))
    exact_mod_cast this
  rw [position, position, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
  linarith

theorem position_nonneg (k : Fin c ⊕ Fin o) : 0 ≤ position k := by
  rw [position]
  positivity

theorem position_le (k : Fin c ⊕ Fin o) : position k + 16 ≤ 16 * (c + o) := by
  have h : (index k : ℝ) + 1 ≤ c + o := by exact_mod_cast index_lt k
  rw [position]
  linarith

variable (c o) in
/-- The half-discs, in a half-disc that leaves room for the discs. -/
def halfDiscs : HalfDiscs o where
  point i := position (.inr i : Fin c ⊕ Fin o)
  size _ := 1
  outer := 16 * (c + o) + 17
  size_pos _ := one_pos
  outer_pos := by positivity
  abs_add_le i := by
    rw [abs_of_nonneg (position_nonneg _)]
    linarith [position_le (.inr i : Fin c ⊕ Fin o)]
  add_le i j h := by
    have h : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast h
    simp only [position, index, Sum.elim_inr]
    linarith

theorem abs_lt_of_mem_collar {k : Fin c ⊕ Fin o} (z : collar k) : |z.1.1 1| < 8 := by
  rcases k with k | k
  · have h := PiLp.norm_apply_le (z.1.1 - !₂[9, 0]) 1
    have h' : ‖z.1.1 - !₂[9, 0]‖ < 8 := z.2.2
    simp only [PiLp.sub_apply, Real.norm_eq_abs] at h
    refine lt_of_le_of_lt ?_ h'
    simpa using h
  · have h' : ‖z.1.1‖ < 8 := z.2.2
    exact (PiLp.norm_apply_le z.1.1 1).trans_lt h'

theorem norm_lt_of_mem_collar {k : Fin c ⊕ Fin o} (z : collar k) : ‖z.1.1‖ < 17 := by
  rcases k with k | k
  · have h' : ‖z.1.1 - !₂[9, 0]‖ < 8 := z.2.2
    have h9 : ‖(!₂[9, 0] : Plane)‖ = 9 := by simp [EuclideanSpace.norm_eq]
    linarith [norm_le_norm_sub_add z.1.1 (!₂[9, 0] : Plane)]
  · have h' : ‖z.1.1‖ < 8 := z.2.2
    linarith

theorem norm_centre_le (k : Fin c ⊕ Fin o) : ‖centre k‖ ≤ 16 * (c + o) - 7 := by
  have h : centre k = !₂[k.elim (fun _ => 9) fun _ => 0, 0] + realPoint (position k) := by
    ext i
    fin_cases i <;> simp [centre, realPoint]
  have h9 : ‖(!₂[k.elim (fun _ => 9) fun _ => 0, 0] : Plane)‖ ≤ 9 := by
    rcases k with k | k <;> simp [EuclideanSpace.norm_eq]
  have h' := norm_add_le (!₂[k.elim (fun _ => 9) fun _ => 0, 0] : Plane) (realPoint (position k))
  rw [HalfDiscs.norm_realPoint, abs_of_nonneg (position_nonneg k)] at h'
  rw [h]
  linarith [position_le k]

/-- The point of the disc at the point `z` of the collar of the incoming boundary `k`. -/
abbrev translate (k : Fin c ⊕ Fin o) : EuclideanHalfSpace 2 → EuclideanHalfSpace 2 :=
  affineMap (position k) 1 zero_le_one

theorem norm_translate_sub (k : Fin c ⊕ Fin o) (x : EuclideanHalfSpace 2) :
    ‖(translate k x).1 - centre k‖ = collarRadius k x := by
  have h : (translate k x).1 - centre k = x.1 - !₂[k.elim (fun _ => 9) fun _ => 0, 0] := by
    show realPoint (position k) + (1 : ℝ) • x.1 - centre k = _
    ext i
    fin_cases i <;> simp [centre, realPoint]
  rw [h]
  rcases k with k | k
  · rfl
  · show ‖x.1 - !₂[0, 0]‖ = ‖x.1‖
    congr 1
    ext i
    fin_cases i <;> simp

variable (c o) in
/-- The radius of the large half-disc. -/
abbrev outer : ℝ := 16 * (c + o) + 17

variable (c o) in
/-- The part of the half-plane inside the half-disc of radius `8 * outer` and outside the small
discs and half-discs. -/
def region : Opens (EuclideanHalfSpace 2) where
  carrier := {x | ‖x.1‖ < 8 * outer c o ∧ ∀ k : Fin c ⊕ Fin o, 1 < ‖x.1 - centre k‖}
  is_open' := by
    have h : {x : EuclideanHalfSpace 2 | ‖x.1‖ < 8 * outer c o ∧
        ∀ k : Fin c ⊕ Fin o, 1 < ‖x.1 - centre k‖} =
        {x | ‖x.1‖ < 8 * outer c o} ∩ ⋂ k : Fin c ⊕ Fin o, {x | 1 < ‖x.1 - centre k‖} := by
      ext
      simp
    rw [h]
    exact (isOpen_lt continuous_subtype_val.norm continuous_const).inter <|
      isOpen_iInter_of_finite fun k => isOpen_lt continuous_const
        (continuous_subtype_val.sub continuous_const).norm

theorem outer_pos : 0 < outer c o := by positivity

theorem le_norm_sub_centre (k : Fin c ⊕ Fin o) {x : EuclideanHalfSpace 2}
    (hx : outer c o ≤ ‖x.1‖) : 24 ≤ ‖x.1 - centre k‖ := by
  have h := norm_centre_le k
  have h' : ‖x.1‖ - ‖centre k‖ ≤ ‖x.1 - centre k‖ := norm_sub_norm_le _ _
  have h0 : outer c o = 16 * (c + o) + 17 := rfl
  linarith

theorem incoming_mem (k : Fin c ⊕ Fin o) (z : collar k) : translate k z.1 ∈ region c o := by
  refine ⟨?_, fun l => ?_⟩
  · have h := norm_add_le (realPoint (position k)) ((1 : ℝ) • z.1.1)
    rw [HalfDiscs.norm_realPoint, one_smul, abs_of_nonneg (position_nonneg k)] at h
    have h' : ‖(translate k z.1).1‖ ≤ position k + ‖z.1.1‖ := by
      show ‖realPoint (position k) + (1 : ℝ) • z.1.1‖ ≤ _
      rwa [one_smul]
    have h0 : outer c o = 16 * (c + o) + 17 := rfl
    linarith [norm_lt_of_mem_collar z, position_le k, outer_pos (c := c) (o := o)]
  · rcases eq_or_ne k l with rfl | hkl
    · rw [norm_translate_sub]
      exact z.2.1
    · have h := PiLp.norm_apply_le ((translate k z.1).1 - centre l) 1
      rw [PiLp.sub_apply, HalfDiscs.affineMap_apply_one] at h
      have h1 := le_abs_position_sub hkl
      have h2 := abs_lt_of_mem_collar z
      have h3 : ‖position k + 1 * z.1.1 1 - centre l 1‖ = |position k - position l + z.1.1 1| := by
        rw [Real.norm_eq_abs]
        congr 1
        simp [centre]
        ring
      rw [h3] at h
      have h4 := abs_sub_abs_le_abs_sub (position k - position l) (-z.1.1 1)
      rw [abs_neg, sub_neg_eq_add] at h4
      linarith

theorem outgoing_mem (z : halfAnnulus) :
    affineMap 0 (outer c o) outer_pos.le z.1 ∈ region c o := by
  have h1 : 1 < ‖z.1.1‖ := z.2.1
  have h8 : ‖z.1.1‖ < 8 := z.2.2
  have hs := outer_pos (c := c) (o := o)
  have hz := HalfDiscs.norm_affineMap_sub 0 (outer c o) hs.le z.1
  rw [show realPoint 0 = 0 by ext i; fin_cases i <;> simp [realPoint], sub_zero] at hz
  refine ⟨?_, fun k => ?_⟩
  · rw [hz]
    nlinarith
  · refine lt_of_lt_of_le (by norm_num) (le_norm_sub_centre k ?_)
    rw [hz]
    nlinarith

/-- The collar of an incoming boundary. -/
def incoming (k : Fin c ⊕ Fin o) (z : collar k) : region c o := ⟨_, incoming_mem k z⟩

/-- The collar of the outgoing boundary. -/
def outgoing (z : halfAnnulus) : region c o := ⟨_, outgoing_mem z⟩

theorem norm_incoming (k : Fin c ⊕ Fin o) (z : collar k) :
    ‖(incoming k z).1.1 - centre k‖ = collarRadius k z := norm_translate_sub k z.1

theorem norm_outgoing (z : halfAnnulus) :
    ‖(outgoing (c := c) (o := o) z).1.1‖ = outer c o * radius z := by
  have h := HalfDiscs.norm_affineMap_sub 0 (outer c o) outer_pos.le z.1
  rwa [show realPoint 0 = 0 by ext i; fin_cases i <;> simp [realPoint], sub_zero] at h

theorem norm_incoming_lt (k : Fin c ⊕ Fin o) (z : collar k) :
    ‖(incoming k z).1.1‖ < outer c o := by
  refine lt_of_not_ge fun h => ?_
  have h1 := le_norm_sub_centre k h
  rw [norm_incoming] at h1
  linarith [z.2.2]

theorem incoming_ne_outgoing (k : Fin c ⊕ Fin o) (z : collar k) (w : halfAnnulus) :
    incoming k z ≠ outgoing w := fun h => by
  have h1 := norm_incoming_lt k z
  rw [h, norm_outgoing] at h1
  have h2 : 1 < radius w := w.2.1
  nlinarith [outer_pos (c := c) (o := o)]

theorem incoming_ne {k l : Fin c ⊕ Fin o} (h : k ≠ l) (z : collar k) (w : collar l) :
    incoming k z ≠ incoming l w := fun e => by
  have h1 : (translate k z.1).1 1 = (translate l w.1).1 1 := congrArg (fun x => x.1.1 1) e
  rw [HalfDiscs.affineMap_apply_one, HalfDiscs.affineMap_apply_one] at h1
  have h2 := le_abs_position_sub h
  have h3 := abs_sub (w.1.1 1) (z.1.1 1)
  rw [show position k - position l = w.1.1 1 - z.1.1 1 by linarith] at h2
  linarith [abs_lt_of_mem_collar z, abs_lt_of_mem_collar w]

theorem tendsto_incoming (k : Fin c ⊕ Fin o) :
    Tendsto (incoming k) (comap (fun z => collarRadius k z) (𝓝[>] 1)) (cocompact (region c o)) :=
  HalfDiscs.tendsto_cocompact_of_comp _
    ((continuous_subtype_val.comp continuous_subtype_val).sub continuous_const).norm
    (fun x => (x.2.2 k).ne') (norm_incoming k)

theorem tendsto_outgoing :
    Tendsto (outgoing (c := c) (o := o)) (comap radius (𝓝[<] 8)) (cocompact (region c o)) := by
  have hF : Continuous fun x : region c o => (outer c o)⁻¹ * ‖x.1.1‖ :=
    (continuous_subtype_val.comp continuous_subtype_val).norm.const_mul _
  refine HalfDiscs.tendsto_cocompact_of_comp _ hF (fun x hx => ?_) fun z => ?_
  · exact x.2.1.ne (by rwa [inv_mul_eq_iff_eq_mul₀ outer_pos.ne', mul_comm] at hx)
  · show (outer c o)⁻¹ * ‖(outgoing z).1.1‖ = radius z
    rw [norm_outgoing, inv_mul_cancel_left₀ outer_pos.ne']

theorem exists_incoming_eq {k : Fin c ⊕ Fin o} {x : region c o} (h : ‖x.1.1 - centre k‖ < 8) :
    ∃ z, incoming k z = x := by
  have hx : translate k ((affineDiffeo (position k) 1 one_pos).symm x.1) = x.1 :=
    (affineDiffeo (position k) 1 one_pos).apply_symm_apply x.1
  have hn := norm_translate_sub k ((affineDiffeo (position k) 1 one_pos).symm x.1)
  rw [hx] at hn
  exact ⟨⟨_, hn ▸ x.2.2 k, hn ▸ h⟩, Subtype.ext hx⟩

theorem exists_outgoing_eq {x : region c o} (h : outer c o < ‖x.1.1‖) : ∃ z, outgoing z = x :=
  have h0 : ‖x.1.1 - realPoint 0‖ = ‖x.1.1‖ := by
    rw [show realPoint 0 = 0 by ext i; fin_cases i <;> simp [realPoint], sub_zero]
  let ⟨z, hz⟩ := HalfDiscs.exists_eq_affineMap outer_pos (h0.symm ▸ h) (h0.symm ▸ x.2.1)
  ⟨z, Subtype.ext hz⟩

theorem isCompact_core : IsCompact ((⋃ k, incoming k '' {z | collarRadius k z < 2}) ∪
    ⋃ _ : Fin 0 ⊕ Fin 1, outgoing '' {z | 4 < radius z} : Set (region c o))ᶜ := by
  have hr : Continuous radius := (continuous_subtype_val.comp continuous_subtype_val).norm
  have hi : ∀ k : Fin c ⊕ Fin o, IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ (incoming k) := fun k =>
    isLocalDiffeomorph_of_coe_eq_affineMap one_pos fun _ => rfl
  have hk : ∀ k : Fin c ⊕ Fin o, Continuous fun z : collar k => collarRadius k z := fun k => by
    simp only [← norm_incoming]
    exact ((continuous_subtype_val.comp (hi k).contMDiff.continuous.subtype_val).sub
      continuous_const).norm
  have hc : IsOpen ((⋃ k, incoming k '' {z | collarRadius k z < 2}) ∪
      ⋃ _ : Fin 0 ⊕ Fin 1, outgoing '' {z | 4 < radius z} : Set (region c o)) :=
    (isOpen_iUnion fun k => (hi k).isOpenMap _ (isOpen_lt (hk k) continuous_const)).union <|
      isOpen_iUnion fun _ => (isLocalDiffeomorph_of_coe_eq_affineMap outer_pos
        fun _ => rfl).isOpenMap _ (isOpen_lt continuous_const hr)
  let K : Set Plane := Metric.closedBall 0 (4 * outer c o) ∩
    ({x | 0 ≤ x 0} ∩ ⋂ k : Fin c ⊕ Fin o, {x | 2 ≤ ‖x - centre k‖})
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right <|
    (isClosed_le continuous_const (by fun_prop)).inter <| isClosed_iInter fun i =>
      isClosed_le continuous_const (continuous_id.sub continuous_const).norm
  have hι : IsInducing fun x : region c o => x.1.1 := .comp .subtypeVal .subtypeVal
  have ho := outer_pos (c := c) (o := o)
  refine ((hι.isCompact_preimage_iff fun x hx => ?_).2 hK).of_isClosed_subset hc.isClosed_compl
    fun x hx => ⟨?_, x.1.2, mem_iInter.2 fun k => ?_⟩
  · have h0 : ‖x‖ ≤ 4 * outer c o := mem_closedBall_zero_iff.1 hx.1
    refine ⟨⟨⟨x, hx.2.1⟩, ?_, fun i => ?_⟩, rfl⟩
    · show ‖x‖ < _
      linarith
    · have h : 2 ≤ ‖x - centre i‖ := mem_iInter.1 hx.2.2 i
      show 1 < ‖x - centre i‖
      linarith
  · refine mem_closedBall_zero_iff.2 (le_of_not_gt fun h => hx (.inr (mem_iUnion.2 ⟨.inr 0, ?_⟩)))
    obtain ⟨z, rfl⟩ := exists_outgoing_eq (x := x) (by linarith)
    rw [norm_outgoing, mul_comm, mul_lt_mul_iff_right₀ ho] at h
    exact ⟨z, h, rfl⟩
  · show 2 ≤ ‖x.1.1 - centre k‖
    refine le_of_not_gt fun h => hx (.inl (mem_iUnion.2 ⟨k, ?_⟩))
    obtain ⟨z, rfl⟩ := exists_incoming_eq (k := k) (x := x) (by linarith)
    rw [norm_incoming] at h
    exact ⟨z, h, rfl⟩

theorem nonempty_freeBoundary_of_lt {x : region c o} (hx : outer c o < ‖x.1.1‖) :
    (connectedComponent x ∩ (𝓡∂ 2).boundary (region c o)).Nonempty := by
  have hr : 0 < ‖x.1.1‖ := outer_pos.trans hx
  have hn : ∀ s ∈ Icc (0 : ℝ) 1, ‖HalfPlanePolar.point (s, ‖x.1.1‖)‖ = ‖x.1.1‖ := fun s hs =>
    congrArg Prod.snd (HalfPlanePolar.polar_point hs hr)
  have hm : ∀ s : Icc (0 : ℝ) 1, 0 ≤ HalfPlanePolar.point (s, ‖x.1.1‖) 0 := fun s => by
    refine mul_nonneg hr.le (Real.sin_nonneg_of_nonneg_of_le_pi (by have := s.2.1; positivity) ?_)
    exact mul_le_of_le_one_right Real.pi_pos.le s.2.2
  let γ : Icc (0 : ℝ) 1 → region c o := fun s =>
    ⟨⟨HalfPlanePolar.point (s, ‖x.1.1‖), hm s⟩, (hn s s.2).trans_lt x.2.1, fun j =>
      lt_of_lt_of_le (by norm_num) (le_norm_sub_centre j (x := ⟨_, hm s⟩)
        (hx.le.trans_eq (hn s s.2).symm))⟩
  have hγ : Continuous γ := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact HalfPlanePolar.contDiff_point.continuous.comp (by fun_prop)
  have hx' : γ ⟨_, HalfPlanePolar.polar_fst_mem x.1.2⟩ = x :=
    Subtype.ext (Subtype.ext (HalfPlanePolar.point_polar x.1.1))
  refine ⟨γ ⟨0, by simp⟩, (isPreconnected_range hγ).subset_connectedComponent ⟨_, hx'⟩ ⟨_, rfl⟩,
    HalfDiscs.mem_boundary_iff.2 ?_⟩
  show ‖x.1.1‖ * Real.sin (Real.pi * 0) = 0
  simp

/-- The distance from the centre of a boundary in coordinates. -/
theorem one_lt_norm_sub_iff {v w : Plane} :
    1 < ‖v - w‖ ↔ 1 < (v 0 - w 0) ^ 2 + (v 1 - w 1) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.lt_sqrt zero_le_one, Fin.sum_univ_two]
  simp

/-- The points of the disc can be moved up or down until they leave the discs behind. -/
theorem nonempty_freeBoundary (x : region c o) :
    (connectedComponent x ∩ (𝓡∂ 2).boundary (region c o)).Nonempty := by
  rcases lt_or_ge (outer c o) ‖x.1.1‖ with hx | hx
  · exact nonempty_freeBoundary_of_lt hx
  have ho := outer_pos (c := c) (o := o)
  have hx0 : 0 ≤ x.1.1 0 := x.1.2
  have hp : ∀ k : Fin c ⊕ Fin o, 1 < (x.1.1 0 - centre k 0) ^ 2 + (x.1.1 1 - position k) ^ 2 :=
    fun k => one_lt_norm_sub_iff.1 (x.2.2 k)
  by_cases h : ∃ k : Fin c, x.1.1 0 ≤ 9 ∧ |x.1.1 1 - position (.inl k : Fin c ⊕ Fin o)| ≤ 1
  · obtain ⟨k, h9, hk⟩ := h
    let γ : Icc (0 : ℝ) 1 → region c o := fun t =>
      ⟨⟨!₂[t * x.1.1 0, x.1.1 1], mul_nonneg t.2.1 hx0⟩, by
        have ht : t * x.1.1 0 ≤ x.1.1 0 := mul_le_of_le_one_left hx0 t.2.2
        have ht0 : 0 ≤ t * x.1.1 0 := mul_nonneg t.2.1 hx0
        refine ⟨lt_of_le_of_lt ?_ x.2.1, fun l => one_lt_norm_sub_iff.2 ?_⟩
        · rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
          refine Real.sqrt_le_sqrt ?_
          simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
          show (t * x.1.1 0) ^ 2 + x.1.1 1 ^ 2 ≤ _
          nlinarith
        · show 1 < (t * x.1.1 0 - centre l 0) ^ 2 + (x.1.1 1 - position l) ^ 2
          rcases eq_or_ne (.inl k) l with rfl | hl
          · refine (hp (.inl k)).trans_le ?_
            show (x.1.1 0 - 9) ^ 2 + _ ≤ (t * x.1.1 0 - 9) ^ 2 + _
            nlinarith
          · have h1 := le_abs_position_sub hl
            have h2 := abs_sub_abs_le_abs_sub (position (.inl k : Fin c ⊕ Fin o) - position l)
              (position (.inl k : Fin c ⊕ Fin o) - x.1.1 1)
            rw [abs_sub_comm _ (x.1.1 1), sub_sub_sub_cancel_left] at h2
            have h3 : 15 ≤ |x.1.1 1 - position l| := by linarith
            nlinarith [sq_abs (x.1.1 1 - position l), sq_nonneg (t * x.1.1 0 - centre l 0)]⟩
    have hγ : Continuous γ := Continuous.subtype_mk (Continuous.subtype_mk (by fun_prop) _) _
    have hx' : γ ⟨1, by simp⟩ = x := Subtype.ext (Subtype.ext (by
      ext i
      fin_cases i <;> simp [γ]))
    have : PreconnectedSpace (Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
    refine ⟨γ ⟨0, by simp⟩, (isPreconnected_range hγ).subset_connectedComponent ⟨_, hx'⟩ ⟨_, rfl⟩,
      HalfDiscs.mem_boundary_iff.2 ?_⟩
    show 0 * x.1.1 0 = 0
    exact zero_mul _
  · have hu : ∀ (t : ℝ), 0 ≤ t → ∀ l : Fin c ⊕ Fin o,
        1 < (x.1.1 0 + t - centre l 0) ^ 2 + (x.1.1 1 - position l) ^ 2 := fun t ht l => by
      rcases l with l | l
      · by_cases h1 : |x.1.1 1 - position (.inl l : Fin c ⊕ Fin o)| ≤ 1
        · have h9 : 9 < x.1.1 0 := lt_of_not_ge fun h9 => h ⟨l, h9, h1⟩
          refine (hp (.inl l)).trans_le ?_
          show (x.1.1 0 - 9) ^ 2 + _ ≤ (x.1.1 0 + t - 9) ^ 2 + _
          nlinarith
        · nlinarith [sq_abs (x.1.1 1 - position (.inl l : Fin c ⊕ Fin o)),
            sq_nonneg (x.1.1 0 + t - centre (.inl l : Fin c ⊕ Fin o) 0)]
      · refine (hp (.inr l)).trans_le ?_
        show (x.1.1 0 - 0) ^ 2 + _ ≤ (x.1.1 0 + t - 0) ^ 2 + _
        nlinarith
    let γ : Icc (0 : ℝ) (2 * outer c o) → region c o := fun t =>
      ⟨⟨!₂[x.1.1 0 + t, x.1.1 1], add_nonneg hx0 t.2.1⟩, by
        refine ⟨?_, fun l => one_lt_norm_sub_iff.2 (hu t t.2.1 l)⟩
        have e : (!₂[x.1.1 0 + t, x.1.1 1] : Plane) = x.1.1 + !₂[(t : ℝ), 0] := by
          ext i
          fin_cases i <;> simp
        have h' := norm_add_le x.1.1 (!₂[(t : ℝ), 0] : Plane)
        have ht : ‖(!₂[(t : ℝ), 0] : Plane)‖ = t := by
          simp [EuclideanSpace.norm_eq, Real.sqrt_sq t.2.1]
        show ‖(!₂[x.1.1 0 + t, x.1.1 1] : Plane)‖ < _
        rw [e]
        linarith [t.2.2]⟩
    have hγ : Continuous γ := Continuous.subtype_mk (Continuous.subtype_mk (by fun_prop) _) _
    have hx' : γ ⟨0, by simp [ho.le]⟩ = x := Subtype.ext (Subtype.ext (by
      ext i
      fin_cases i <;> simp [γ]))
    have : PreconnectedSpace (Icc (0 : ℝ) (2 * outer c o)) :=
      Subtype.preconnectedSpace isPreconnected_Icc
    have hm : γ ⟨2 * outer c o, by simp [ho.le]⟩ ∈ connectedComponent x :=
      (isPreconnected_range hγ).subset_connectedComponent ⟨_, hx'⟩ ⟨_, rfl⟩
    rw [connectedComponent_eq hm]
    refine nonempty_freeBoundary_of_lt ?_
    have h' := PiLp.norm_apply_le (γ ⟨2 * outer c o, by simp [ho.le]⟩).1.1 0
    have e : (γ ⟨2 * outer c o, by simp [ho.le]⟩).1.1 0 = x.1.1 0 + 2 * outer c o := rfl
    rw [e, Real.norm_of_nonneg (by positivity)] at h'
    linarith

theorem centre_inr (i : Fin o) :
    centre (.inr i : Fin c ⊕ Fin o) = realPoint ((halfDiscs c o).point i) := rfl

/-- The disc lies outside the half-discs. -/
theorem region_le : region c o ≤ (halfDiscs c o).region := fun x hx => by
  refine ⟨hx.1, fun i => ?_⟩
  rw [← centre_inr]
  exact hx.2 (.inr i)

/-- The free boundary of the disc outside the half-discs. -/
def toHalfDiscs (x : (𝓡∂ 2).boundary (region c o)) :
    (𝓡∂ 2).boundary (halfDiscs c o).region :=
  ⟨Set.inclusion region_le x.1, HalfDiscs.mem_boundary_iff.2 (HalfDiscs.mem_boundary_iff.1 x.2)⟩

theorem continuous_toHalfDiscs : Continuous (toHalfDiscs (c := c) (o := o)) :=
  ((continuous_inclusion region_le).comp continuous_subtype_val).subtype_mk _

/-- The disc with the incoming boundaries `α` and one outgoing open boundary, the free boundary
labelled `a`, from left to right. -/
def family {L : Type u} (α : OpenClosedBoundary L) (a : Fin (α.numOpen + 1) → L)
    (hs : ∀ i, α.src i = a i.castSucc) (ht : ∀ i, α.tgt i = a i.succ) (n : ℕ) :
    OpenClosedFamily α (.interval (a 0) (a (Fin.last _))) n :=
  have := borderedRiemannSurface_opens (region α.numClosed α.numOpen)
  { carrier := region α.numClosed α.numOpen
    J := fun _ _ => planeI
    isComplexFamily := isComplexFamily_of_borderedRiemannSurface _ n
    incoming := fun i _ => incoming i
    isCollar_incoming := fun i => ⟨isEmbeddingFamily_of_coe_eq_affineMap one_pos (fun _ => rfl) n,
      fun _ => mfderiv_planeI_of_coe_eq_affineMap one_pos fun _ => rfl, fun _ _ _ _ => rfl⟩
    tendsto_incoming := fun i _ => tendsto_incoming i
    incoming_ne := fun i j h _ => incoming_ne h
    outgoing
      | .inl j, _ => j.elim0
      | .inr _, _ => outgoing
    isCollar_outgoing
      | .inl j => j.elim0
      | .inr _ => ⟨isEmbeddingFamily_of_coe_eq_affineMap outer_pos (fun _ => rfl) n,
        fun _ => mfderiv_planeI_of_coe_eq_affineMap outer_pos fun _ => rfl, fun _ _ _ _ => rfl⟩
    tendsto_outgoing
      | .inl j, _ => j.elim0
      | .inr _, _ => tendsto_outgoing
    outgoing_ne
      | .inl j, _, _ => j.elim0
      | .inr _, .inl j, _ => j.elim0
      | .inr j, .inr j', h => absurd (congrArg Sum.inr (Subsingleton.elim (α := Fin 1) j j')) h
    radius_le_radius := fun i j _ z w h => match j with
      | .inl j => j.elim0
      | .inr _ => absurd h (incoming_ne_outgoing i z w)
    isCompact_core := fun _ => (congrArg (fun s => IsCompact (_ ∪ s)ᶜ) (iUnion_congr fun j =>
      match j with
      | .inl j => j.elim0
      | .inr _ => rfl)).mpr isCompact_core
    nonempty_boundary := fun _ x => .inl (nonempty_freeBoundary x)
    label := fun x => a ((halfDiscs α.numClosed α.numOpen).count (x.1.1.1 1))
    isLocallyConstant_label :=
      ((halfDiscs _ _).isLocallyConstant_count.comp a).comp_continuous continuous_toHalfDiscs
    label_incoming := fun i _ z x hx => by
      have h := HalfDiscs.mem_boundary_iff.1 x.2
      rw [hx] at h ⊢
      exact (congrArg a ((halfDiscs _ _).count_incoming (i := i) (z := z) h)).trans
        (by rw [apply_ite a, hs, ht])
    label_outgoing := fun _ _ z x hx => by
      have h := HalfDiscs.mem_boundary_iff.1 x.2
      rw [hx] at h ⊢
      exact (congrArg a ((halfDiscs _ _).count_outgoing (z := z) h)).trans (by
        rw [apply_ite a]
        rfl) }

end PuncturedDisc

end StatementNotions.OpenModuli

end
