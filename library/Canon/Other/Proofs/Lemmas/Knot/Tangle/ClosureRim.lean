import Canon.Other.Proofs.Lemmas.Knot.Tangle.ClosureEvents
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The seams of a closed-up motion

The boundary points lie on the rim of the disc in their cyclic order, the bottom ones from left to
right on its first quarter and the top ones from right to left on the second. Meetings inside and
outside the disc keep away from the seams.
-/

noncomputable section

open Set Filter Topology Real
open Canon.Link (planeCross)

namespace Canon.Tangle

variable {n m : ℕ} {T : Tangle n m}

@[simp] lemma boundaryParam_stripBoundaryEquiv_endpoint (T : Tangle n m) (i : Fin T.numArcs)
    (b : Fin 2) :
    T.boundaryParam (stripBoundaryEquiv n m (T.endpoint (i, b))) =
      (Sum.inl i, ((b : ℕ) : ℝ)) := by
  simp [boundaryParam]

lemma exists_eq_stripBoundaryEquiv_endpoint (T : Tangle n m) (k : Fin (n + m)) :
    ∃ i b, k = stripBoundaryEquiv n m (T.endpoint (i, b)) := by
  obtain ⟨e, rfl⟩ := (stripBoundaryEquiv n m).surjective k
  obtain ⟨⟨i, b⟩, rfl⟩ := T.endpoint.surjective e
  exact ⟨i, b, rfl⟩

namespace Motion

variable {x : T.Component × ℝ} {p q : Fin (T.numArcs + T.numCircles + 1) × ℝ}

/-- A parameter inside the tangle is shown inside the disc. -/
lemma isLifted_of_isInside (hx : T.IsInside x) : IsLifted x (T.liftParam T.closureIndex x) := by
  refine isLifted_liftParam ?_ fun i hi => ?_
  · obtain ⟨i | i, t⟩ := x
    exacts [hx.1, Ico_subset_Icc_self hx.1]
  · obtain ⟨c, t⟩ := x
    obtain rfl : c = .inl i := hi
    have hne : ∀ b : Fin 2, t ≠ ((b : ℕ) : ℝ) := fun b e =>
      hx.2 (stripBoundaryEquiv n m (T.endpoint (i, b))) (by simp [e])
    exact ⟨lt_of_le_of_ne hx.1.1 fun e => hne 0 (by simpa using e.symm),
      lt_of_le_of_ne hx.1.2 fun e => hne 1 (by simpa using e)⟩

/-- A parameter of the link inside the disc shows a parameter inside the tangle. -/
lemma IsLifted.exists_isInside (h : IsLifted x p) :
    ∃ y, T.IsInside y ∧ IsLifted y p := by
  obtain ⟨i | i, s⟩ := x
  · obtain ⟨h₀, h₁⟩ := h.2.2 i rfl
    refine ⟨(.inl i, s), ⟨⟨h₀.le, h₁.le⟩, fun k e => ?_⟩, h⟩
    obtain ⟨j, b, rfl⟩ := T.exists_eq_stripBoundaryEquiv_endpoint k
    simp only [boundaryParam_stripBoundaryEquiv_endpoint, Prod.mk.injEq] at e
    fin_cases b <;> simp at e <;> linarith [e.2]
  · refine ⟨(.inr i, Int.fract s), ⟨⟨Int.fract_nonneg s, Int.fract_lt_one s⟩,
      fun k e => by simp [boundaryParam] at e⟩, ?_⟩
    have hs : IsLifted (.inr i, Int.fract s) (T.liftParam T.closureIndex (.inr i, Int.fract s)) :=
      isLifted_liftParam ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩ (by simp)
    have hshift : SameParam (T.liftParam T.closureIndex (.inr i, Int.fract s))
        (T.liftParam T.closureIndex (.inr i, s)) := ⟨rfl, ⌊s⌋, (Int.fract_add_floor s).symm⟩
    exact hs.congr (hshift.trans h.1)

variable {G : T.Motion} {η : ℝ} {v : Fin T.numArcs × Fin 2 → ℝ} {hG : G.IsStraight η v} {τ : ℝ}

/-- Off the last width `η` of an arc at both ends. -/
lemma mem_middle_of_forall {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : ∀ b : Fin 2, η ≤ |s - ((b : ℕ) : ℝ)|) : s ∈ Icc η (1 - η) := by
  have h₀ := h 0
  have h₁ := h 1
  simp only [Fin.val_zero, Nat.cast_zero, sub_zero, abs_of_nonneg hs.1] at h₀
  simp only [Fin.val_one, Nat.cast_one, abs_sub_comm s, abs_of_nonneg (sub_nonneg.2 hs.2)] at h₁
  exact ⟨h₀, by linarith⟩

include hG in
/-- A meeting inside the disc keeps away from the ends of the arcs. -/
theorem IsLifted.mem_middle (hx : IsLifted x p) (hm : (closureFamily hG).IsMeeting τ p q)
    {i : Fin T.numArcs} (hi : x.1 = .inl i) : x.2 ∈ Icc η (1 - η) := by
  refine mem_middle_of_forall hx.2.1 fun b => le_of_not_gt fun hb => ?_
  obtain ⟨y, hy⟩ := hx.exists_of_meeting hm
  obtain ⟨y', hy', hy'q⟩ := hy.exists_isInside
  have he := ((hx.plane_eq_iff hG hy'q τ).1 hm.1).symm
  obtain ⟨c, s⟩ := x
  obtain rfl : c = .inl i := hi
  obtain ⟨h₁, h₂⟩ := hG.eq_of_plane_eq _ (squeezeTime_mem τ) i b s hx.2.1 hb _ _ hy'.1 he
  obtain rfl : y' = (.inl i, s) := Prod.ext h₁ h₂
  exact hm.2 (hx.1.symm.trans hy'q.1)

/-- A meeting outside the disc keeps away from the ends of the arcs. -/
theorem fract_mem_of_lower {i j : Fin T.numArcs}
    (hp : p.1 = T.closureIndex (some (.inl i))) (hq : q.1 = T.closureIndex (some (.inl j)))
    (hi : 1 / 2 < Int.fract p.2) (hj : 1 / 2 < Int.fract q.2)
    (hm : (closureFamily hG).IsMeeting τ p q) :
    Int.fract p.2 ∈ Icc (1 / 2 + η / 2) (1 - η / 2) := by
  have he := hm.1
  simp only [hp, hq, Equiv.symm_apply_apply] at he
  rcases closure_meet he with ⟨_, _, ⟨h, -⟩, -⟩ | ⟨_, _, -, -, -, -, hpl, -, -⟩
  · linarith
  have hI : ∀ {t : ℝ}, 1 / 2 < Int.fract t → 2 - 2 * Int.fract t ∈ Icc (0 : ℝ) 1 :=
    fun {t} h => ⟨by linarith [Int.fract_lt_one t], by linarith⟩
  obtain ⟨h₁, h₂⟩ : 2 - 2 * Int.fract p.2 ∈ Icc η (1 - η) := by
    refine mem_middle_of_forall (hI hi) fun b => le_of_not_gt fun hb => hm.2 ?_
    obtain ⟨h₁, h₂⟩ := hG.eq_of_plane_eq 0 ⟨le_rfl, zero_le_one⟩ i b _ (hI hi) hb (.inl j) _
      (hI hj) hpl.symm
    refine ⟨by rw [hp, hq, h₁], ⌊q.2⌋ - ⌊p.2⌋, ?_⟩
    push_cast
    linarith [Int.fract_add_floor p.2, Int.fract_add_floor q.2]
  exact ⟨by linarith, by linarith⟩

/-! ### The rim -/

/-- The rim parameter under a point of the bottom face. -/
def rimAngle (G : T.Motion) (x : ℝ) : ℝ :=
  arctan (sinh (π * (x + G.closureRange))) / (2 * π)

lemma rimAngle_lt (G : T.Motion) {x y : ℝ} (h : x < y) : G.rimAngle x < G.rimAngle y :=
  div_lt_div_of_pos_right (arctan_strictMono (sinh_strictMono
    (mul_lt_mul_of_pos_left (by linarith) pi_pos))) (by positivity)

lemma rimAngle_mem (G : T.Motion) {x : ℝ} (hx : -G.closureRange < x) :
    G.rimAngle x ∈ Ioo (0 : ℝ) (1 / 4) := by
  have h₁ := arctan_strictMono
    (sinh_pos_iff.2 (mul_pos pi_pos (show (0 : ℝ) < x + G.closureRange by linarith)))
  rw [arctan_zero] at h₁
  refine ⟨div_pos h₁ (by positivity), ?_⟩
  rw [rimAngle, div_lt_iff₀ (by positivity)]
  linarith [arctan_lt_pi_div_two (sinh (π * (x + G.closureRange)))]

lemma closurePlane_none_rimAngle (G : T.Motion) (τ x : ℝ) :
    G.closurePlane none (τ, G.rimAngle x) = slabChart G.closureRange (x, 0) ∧
      G.closurePlane none (τ, 1 / 2 - G.rimAngle x) = slabChart G.closureRange (x, 1) := by
  have hθ : 2 * π * G.rimAngle x = arctan (sinh (π * (x + G.closureRange))) :=
    mul_div_cancel₀ _ (by positivity)
  have hθ' : 2 * π * (1 / 2 - G.rimAngle x) = π - arctan (sinh (π * (x + G.closureRange))) := by
    rw [mul_sub, hθ]; ring
  have hr : √(1 + sinh (π * (x + G.closureRange)) ^ 2) = cosh (π * (x + G.closureRange)) := by
    rw [show 1 + sinh (π * (x + G.closureRange)) ^ 2 = cosh (π * (x + G.closureRange)) ^ 2 by
      rw [cosh_sq]; ring, sqrt_sq (cosh_pos _).le]
  constructor <;> simp only [closurePlane, slabChart, slabDenom, hθ, hθ'] <;>
    simp [sin_arctan, cos_arctan, hr, neg_div]

/-- The rim parameters of the boundary points. -/
def rimPos (G : T.Motion) (k : Fin (n + m)) : ℝ :=
  Sum.elim (fun i => G.rimAngle (tangleBoundaryPoint (Sum.inl i : Fin n ⊕ Fin m) 0))
    (fun j => 1 / 2 - G.rimAngle (tangleBoundaryPoint (Sum.inr j : Fin n ⊕ Fin m) 0))
    ((stripBoundaryEquiv n m).symm k)

lemma closurePlane_none_rimPos (G : T.Motion) (τ : ℝ) (e : Fin n ⊕ Fin m) :
    G.closurePlane none (τ, G.rimPos (stripBoundaryEquiv n m e)) =
      slabChart G.closureRange (tangleBoundaryPoint e 0, tangleBoundaryPoint e 2) := by
  cases e <;> simp only [rimPos, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
  · rw [(closurePlane_none_rimAngle G τ _).1]
    simp [tangleBoundaryPoint]
  · rw [(closurePlane_none_rimAngle G τ _).2]
    simp [tangleBoundaryPoint]

lemma tangleBoundaryPoint_range (G : T.Motion) (e : Fin n ⊕ Fin m) :
    -G.closureRange < tangleBoundaryPoint e 0 := by
  cases e <;> simp [tangleBoundaryPoint] <;>
    linarith [G.closureRange_pos, Nat.cast_nonneg (α := ℝ) (Fin.val ‹_›)]

lemma rimPos_mem (G : T.Motion) (k : Fin (n + m)) : G.rimPos k ∈ Ioo (0 : ℝ) (1 / 2) := by
  obtain ⟨e, rfl⟩ := (stripBoundaryEquiv n m).surjective k
  obtain ⟨h₁, h₂⟩ := rimAngle_mem G (G.tangleBoundaryPoint_range e)
  cases e <;> simp only [rimPos, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr] <;>
    constructor <;> linarith

theorem strictMono_rimPos (G : T.Motion) : StrictMono G.rimPos := by
  intro k l hkl
  obtain ⟨e, rfl⟩ := (stripBoundaryEquiv n m).surjective k
  obtain ⟨e', rfl⟩ := (stripBoundaryEquiv n m).surjective l
  have hmem := fun e => rimAngle_mem G (G.tangleBoundaryPoint_range (n := n) (m := m) e)
  rcases e with i | i <;> rcases e' with j | j <;>
    simp only [rimPos, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr] <;>
    rw [Fin.lt_def] at hkl <;> simp [stripBoundaryEquiv] at hkl
  · refine G.rimAngle_lt ?_
    simpa [tangleBoundaryPoint] using (show ((i : ℕ) : ℝ) < (j : ℕ) by exact_mod_cast hkl)
  · linarith [(hmem (.inl i)).2, (hmem (.inr j)).2]
  · omega
  · refine sub_lt_sub_left (G.rimAngle_lt ?_) _
    simpa [tangleBoundaryPoint] using
      (show ((j : ℕ) : ℝ) < (i : ℕ) by exact_mod_cast (show (j : ℕ) < i by omega))

/-- The velocity at an end points into the slab at a beginning and out of it at an end. -/
theorem IsStraight.mul_velocity_pos (hG : G.IsStraight η v) (i : Fin T.numArcs) (b : Fin 2) :
    0 < (1 - 2 * tangleBoundaryPoint (T.endpoint (i, b)) 2) * (1 - 2 * ((b : ℕ) : ℝ)) *
      v (i, b) := by
  have hη := hG.pos
  have hη' := hG.lt
  set s := ((b : ℕ) : ℝ) + (1 - 2 * ((b : ℕ) : ℝ)) * (η / 2) with hs
  have hsI : s ∈ Ioo (0 : ℝ) 1 := by
    fin_cases b <;> simp [s] <;> constructor <;> linarith
  have hclose : |s - ((b : ℕ) : ℝ)| < η := by
    rw [abs_lt]
    fin_cases b <;> simp [s] <;> constructor <;> linarith
  have h := (G.admits 0 ⟨le_rfl, zero_le_one⟩).arc_mem_slab i s hsI
  rw [hG.curve_eq i b 0 s hclose] at h
  cases he : T.endpoint (i, b) <;> simp [he, tangleBoundaryPoint, s] at h ⊢ <;>
    fin_cases b <;> simp at h ⊢ <;> nlinarith [h.1, h.2]

/-- A seam: the rim passes over the end, from the left exactly if the arc starts there. -/
theorem seam_closure (hG : G.IsStraight η v) (τ : ℝ) (i : Fin T.numArcs) (b : Fin 2) :
    let k := stripBoundaryEquiv n m (T.endpoint (i, b))
    let p := T.liftParam T.closureIndex (.inl i, ((b : ℕ) : ℝ))
    (closureFamily hG).plane (T.closureIndex none) (τ, G.rimPos k) =
        (closureFamily hG).plane p.1 (τ, p.2) ∧
      (closureFamily hG).height p.1 (τ, p.2) <
        (closureFamily hG).height (T.closureIndex none) (τ, G.rimPos k) ∧
      (0 < (closureFamily hG).cross τ (T.closureIndex none, G.rimPos k) p ↔ b = 0) := by
  intro k p
  have hb : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := by fin_cases b <;> simp
  set e : ℝ × ℝ :=
    (tangleBoundaryPoint (T.endpoint (i, b)) 0, tangleBoundaryPoint (T.endpoint (i, b)) 2)
  have hpl : G.plane (.inl i) (squeezeTime τ, ((b : ℕ) : ℝ)) = e := by
    rw [plane, (G.admits _ (squeezeTime_mem τ)).arc_endpoint i b]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [(plane_liftParam hG (x := (.inl i, ((b : ℕ) : ℝ))) hb τ).1, hpl]
    simp only [Equiv.symm_apply_apply]
    exact closurePlane_none_rimPos G τ _
  · simp only [p, liftParam, Equiv.symm_apply_apply]
    exact closureHeight_lt_rim _ τ _
  have hf : Int.fract (((b : ℕ) : ℝ) / 2) = ((b : ℕ) : ℝ) / 2 :=
    Int.fract_eq_self.2 ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have hrange : -G.closureRange < e.1 := G.tangleBoundaryPoint_range _
  have hsin : sin (π * e.2) = 0 := by
    cases h : T.endpoint (i, b) <;> simp [e, h, tangleBoundaryPoint]
  have hcos : cos (π * e.2) = 1 - 2 * e.2 := by
    cases h : T.endpoint (i, b) <;> simp [e, h, tangleBoundaryPoint]
    norm_num
  have hrad := radial_fderiv_slabChart hrange hsin
  rw [← closurePlane_none_rimPos G τ (T.endpoint (i, b))] at hrad
  have hd : HasDerivAt (fun t => G.closurePlane none (τ, t))
      (cos (2 * π * G.rimPos k) * (2 * π), -(-sin (2 * π * G.rimPos k) * (2 * π)))
      (G.rimPos k) := by
    have hu : HasDerivAt (fun x => 2 * π * x) (2 * π) (G.rimPos k) := by
      simpa using (hasDerivAt_id (G.rimPos k)).const_mul (2 * π)
    exact hu.sin.prodMk hu.cos.neg
  rw [CurveFamily.cross]
  simp only [p, liftParam, Sum.elim_inl, Equiv.symm_apply_apply]
  rw [hG.partialParam_closure_seam i b τ _ hf, (hasDerivAt_param
    ((hG.contDiff_closure none).1.differentiable (by simp) (τ, G.rimPos k))).unique hd,
    show ((0 : ℝ), 2 * v (i, b)) = (2 * v (i, b)) • ((0 : ℝ), (1 : ℝ)) by simp, map_smul]
  simp only [closurePlane] at hrad
  have hC := cosh_pos (π * (e.1 + G.closureRange))
  have hkey : planeCross
      (cos (2 * π * G.rimPos k) * (2 * π), -(-sin (2 * π * G.rimPos k) * (2 * π)))
      ((2 * v (i, b)) • fderiv ℝ (slabChart G.closureRange) e (0, 1)) =
      (4 * π * π / cosh (π * (e.1 + G.closureRange))) * ((1 - 2 * e.2) * v (i, b)) := by
    simp only [planeCross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [hcos] at hrad
    linear_combination (-4 * π * v (i, b)) * hrad
  rw [hkey, mul_pos_iff_of_pos_left (by positivity)]
  have hv := hG.mul_velocity_pos i b
  fin_cases b <;> simp [e] at hv ⊢ <;> nlinarith

end Motion

end Canon.Tangle
