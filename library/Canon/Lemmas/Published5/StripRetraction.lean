/-
The thickened fat graph retracts to the fat graph.
-/
import Canon.Skein.Teichmuller.Fock.RibbonGraph

/-!
# The thickened fat graph retracts to the fat graph

## Main definitions

* `Published5.squeeze Γ`: the deformation of the thickened fat graph to the fat graph.
-/

noncomputable section

open Set unitInterval

namespace Published5

variable (Γ : CombinatorialMap) {Y : Type*} [TopologicalSpace Y]

/-- The point at the height `y`, moved to the edge in the time `t`. -/
def lower (t : I) (y : Ico (0 : ℝ) 1) : Ico (0 : ℝ) 1 :=
  ⟨(1 - t) * y, mul_nonneg (sub_nonneg.2 t.2.2) y.2.1,
    (mul_le_of_le_one_left y.2.1 (by linarith [t.2.1])).trans_lt y.2.2⟩

theorem lower_zero_left (y : Ico (0 : ℝ) 1) : lower 0 y = y :=
  Subtype.ext (by simp [lower])

theorem lower_one_left (y : Ico (0 : ℝ) 1) : lower 1 y = 0 :=
  Subtype.ext (by simp [lower])

theorem lower_zero_right (t : I) : lower t 0 = 0 :=
  Subtype.ext (by simp [lower])

theorem continuous_lower : Continuous fun p : I × Ico (0 : ℝ) 1 => lower p.1 p.2 := by
  unfold lower
  fun_prop

/-- The two strips along an edge are glued along it. -/
theorem stripPoint_opp (h : Γ.H) (x : I) :
    Γ.stripPoint (Γ.opp h) (σ x) 0 = Γ.stripPoint h x 0 :=
  (Quot.sound (.edge h x)).symm

/-- The strip along a half-edge is glued to the next strip around the face on its left. -/
theorem stripPoint_facePerm (h : Γ.H) (y : Ico (0 : ℝ) 1) :
    Γ.stripPoint (Γ.facePerm h) 0 y = Γ.stripPoint h 1 y :=
  (Quot.sound (.face h y)).symm

/-- Half-edges with the same vertex start at the same point. -/
theorem stripPoint_rot (h : Γ.H) : Γ.stripPoint (Γ.rot h) 0 0 = Γ.stripPoint h 0 0 := by
  have h1 : Γ.facePerm (Γ.opp (Γ.rot h)) = h := by simp [CombinatorialMap.facePerm, Γ.opp_opp]
  have h2 := stripPoint_opp Γ (Γ.rot h) 0
  rw [symm_zero] at h2
  exact h2.symm.trans ((stripPoint_facePerm Γ _ 0).symm.trans
    (congrArg (Γ.stripPoint · 0 0) h1))

variable {Γ}

/-- An inner point of an edge lies on that edge only. -/
theorem eq_or_of_stripPoint_eq {a b : Γ.H} {x y : I} (hx : (x : ℝ) ∈ Ioo (0 : ℝ) 1)
    (h : Γ.stripPoint a x 0 = Γ.stripPoint b y 0) : b = a ∧ y = x ∨ b = Γ.opp a ∧ y = σ x := by
  classical
  have key := congrArg (Quot.lift (fun p : Σ _ : Γ.H, I × Ico (0 : ℝ) 1 =>
    if (p.2.1 : ℝ) ∈ Ioo (0 : ℝ) 1 ∧ p.2.2 = 0 then
      ({(p.1, p.2.1), (Γ.opp p.1, σ p.2.1)} : Set (Γ.H × I)) else ∅) (by
      rintro _ _ (⟨h, x⟩ | ⟨h, y⟩)
      · have hx : (x : ℝ) ∈ Ioo (0 : ℝ) 1 ↔ (σ x : ℝ) ∈ Ioo (0 : ℝ) 1 := by
          simp [and_comm]
        simp only [hx, Γ.opp_opp, unitInterval.symm_symm, pair_comm]
      · simp)) h
  change (if (x : ℝ) ∈ Ioo (0 : ℝ) 1 ∧ (0 : Ico (0 : ℝ) 1) = 0 then
      ({(a, x), (Γ.opp a, σ x)} : Set (Γ.H × I)) else ∅) =
    if (y : ℝ) ∈ Ioo (0 : ℝ) 1 ∧ (0 : Ico (0 : ℝ) 1) = 0 then {(b, y), (Γ.opp b, σ y)} else ∅ at key
  rw [if_pos ⟨hx, rfl⟩] at key
  split_ifs at key
  · have hb : (b, y) ∈ ({(a, x), (Γ.opp a, σ x)} : Set (Γ.H × I)) := key ▸ mem_insert _ _
    simpa using hb
  · exact absurd key (insert_nonempty _ _).ne_empty

/-- Two half-edges that start at the same point have the same vertex. -/
theorem sameCycle_of_stripPoint_eq {a b : Γ.H} (h : Γ.stripPoint a 0 0 = Γ.stripPoint b 0 0) :
    Γ.rot.SameCycle a b := by
  classical
  have key := congrArg (Quot.lift (fun p : Σ _ : Γ.H, I × Ico (0 : ℝ) 1 =>
    if p.2.2 = 0 then
      if p.2.1 = 0 then {c | Γ.rot.SameCycle p.1 c} else
        if p.2.1 = 1 then {c | Γ.rot.SameCycle (Γ.opp p.1) c} else ∅
    else (∅ : Set Γ.H)) (by
      rintro _ _ (⟨h, x⟩ | ⟨h, y⟩)
      · by_cases h0 : x = 0
        · simp [h0, Γ.opp_opp]
        · by_cases h1 : x = 1
          · simp [h1]
          · have h0' : σ x ≠ 1 := fun h => h0 (by simpa using congrArg σ h)
            have h1' : σ x ≠ 0 := fun h => h1 (by simpa using congrArg σ h)
            simp [h0, h1, h0', h1']
      · simp [CombinatorialMap.facePerm])) h
  have hab : {c | Γ.rot.SameCycle a c} = {c | Γ.rot.SameCycle b c} := by
    simpa [CombinatorialMap.stripPoint] using key
  exact (Set.ext_iff.1 hab b).2 (.refl _ _)

/-- The points of a strip depend continuously on their parameters. -/
theorem continuous_stripPoint (h : Γ.H) :
    Continuous fun p : I × Ico (0 : ℝ) 1 => Γ.stripPoint h p.1 p.2 :=
  continuous_quot_mk.comp (@continuous_sigmaMk Γ.H (fun _ => I × Ico (0 : ℝ) 1) _ h)

/-- A family of maps of the thickened graph is continuous when it is continuous on the strips. -/
theorem continuous_of_strips {f : I × Γ.surface → Y} (hf : ∀ h,
    Continuous fun p : I × I × Ico (0 : ℝ) 1 => f (p.1, Γ.stripPoint h p.2.1 p.2.2)) :
    Continuous f := by
  refine isQuotientMap_quot_mk.continuous_lift_prod_right ?_
  have h := (continuous_sigma (f := fun p : Σ _ : Γ.H, (I × Ico (0 : ℝ) 1) × I =>
    f (p.2.2, Γ.stripPoint p.1 p.2.1.1 p.2.1.2)) fun h => (hf h).comp continuous_swap).comp
      (Homeomorph.sigmaProdDistrib (X := fun _ : Γ.H => I × Ico (0 : ℝ) 1) (Y := I)).continuous
  exact h.comp continuous_swap

variable (Γ)

/-- The **deformation of the thickened fat graph to the fat graph**: every point of a strip moves
straight to the edge. -/
def squeeze : C(I × Γ.surface, Γ.surface) where
  toFun p := Quot.lift (r := Γ.StripRel)
    (fun q => Γ.stripPoint q.1 q.2.1 (lower p.1 q.2.2)) (by
      rintro _ _ (⟨h, x⟩ | ⟨h, y⟩)
      · rw [lower_zero_right]
        exact (stripPoint_opp Γ h x).symm
      · exact (stripPoint_facePerm Γ h _).symm) p.2
  continuous_toFun := continuous_of_strips fun h =>
    (continuous_stripPoint h).comp ((continuous_fst.comp continuous_snd).prodMk
      (continuous_lower.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))

/-- The deformation begins at the identity. -/
theorem squeeze_zero (z : Γ.surface) : squeeze Γ (0, z) = z := by
  obtain ⟨h, x, y⟩ := z
  exact congrArg (Γ.stripPoint h x) (lower_zero_left y)

/-- The deformation ends in the graph. -/
theorem squeeze_one (z : Γ.surface) : ∃ h x, squeeze Γ (1, z) = Γ.stripPoint h x 0 := by
  obtain ⟨h, x, y⟩ := z
  exact ⟨h, x, congrArg (Γ.stripPoint h x) (lower_one_left y)⟩

/-- The deformation fixes the points of the graph. -/
theorem squeeze_edge (t : I) (h : Γ.H) (x : I) :
    squeeze Γ (t, Γ.stripPoint h x 0) = Γ.stripPoint h x 0 :=
  congrArg (Γ.stripPoint h x) (lower_zero_right t)

end Published5
