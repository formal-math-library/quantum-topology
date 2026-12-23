/-
The density of a product of two-forms on screens over four base directions.
-/
import Canon.Lemmas.Manifold3.KKT.Anomaly.EdgeForm
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The density on screens

Let vertices run together, with an anchor `a`, and let the forms on the edges live on the product
of a space of base directions and the screens `V → ℝ³`.  The frame puts three base directions in
the slots of the anchor and moves the screen in the other slots, with the differential `ρ` of a
gauge as component along a fourth base direction.  If all forms kill the radial vector of the
screen, the value does not change when screen vectors are added to the base directions.

## Main definitions

* `Manifold3.KKT.screenVector`, `Manifold3.KKT.frameVector`: the vectors.
* `Manifold3.KKT.screenValue`: the value of the product of the forms on the frame.

## Main results

* `Manifold3.KKT.screenValue_eq_sum`: the value as a sum over the slot of the fourth direction.
* `Manifold3.KKT.screenValue_shift`: the invariance under screen vectors.

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

namespace Manifold3.KKT

/-- Three-space. -/
abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {V : Type*} [Fintype V] [DecidableEq V] {P : Type*} [AddCommGroup P] [Module ℝ P]
  {p : V × Fin 3 → V × Fin 3} {T : Finset (V × Fin 3)}

/-- The motion of the vertex of a slot along its axis. -/
def screenVector (c : V × Fin 3) : V → R3 :=
  Pi.single c.1 (EuclideanSpace.single c.2 1)

/-- A screen with the anchor at the origin is the combination of the motions of the slots. -/
theorem sum_smul_screenVector {a : V} {z : V → R3} (ha : z a = 0) :
    ∑ c : V × Fin 3, (if c.1 = a then 0 else z c.1 c.2) • screenVector c = z := by
  have h3 : ∀ x : R3, ∑ i, x i • EuclideanSpace.single i (1 : ℝ) = x := fun x => by
    simpa using (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr x
  funext v
  rw [Fintype.sum_prod_type, Finset.sum_apply, Finset.sum_eq_single v]
  · simp only [Finset.sum_apply, Pi.smul_apply, screenVector, Pi.single_eq_same]
    split_ifs with h
    · subst h; simp [ha]
    · exact h3 _
  · intro w _ hw
    rw [Finset.sum_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [Pi.smul_apply, screenVector, Pi.single_eq_of_ne (Ne.symm hw), smul_zero]
  · exact fun h => absurd (Finset.mem_univ v) h

variable (a : V)

/-- The frame: base directions at the anchor, screen motions with a component along the fourth
base direction elsewhere. -/
def frameVector (ρ : (V → R3) →ₗ[ℝ] ℝ) (Y : Fin 4 → P) (c : V × Fin 3) : P × (V → R3) :=
  if c.1 = a then (Y c.2.succ, 0) else (ρ (screenVector c) • Y 0, screenVector c)

/-- The frame with one slot of the screen given to a vector. -/
def slotFrame (X : Fin 4 → P × (V → R3)) (b : Option (V × Fin 3)) (c : V × Fin 3) :
    P × (V → R3) :=
  if some c = b then X 0 else if c.1 = a then X c.2.succ else (0, screenVector c)

/-- The base directions as vectors of the product. -/
def baseVectors (Y : Fin 4 → P) (i : Fin 4) : P × (V → R3) := (Y i, 0)

variable (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T)

/-- The value of the product of the forms on the frame. -/
def screenValue (β : V × Fin 3 → P × (V → R3) →ₗ[ℝ] P × (V → R3) →ₗ[ℝ] ℝ)
    (ρ : (V → R3) →ₗ[ℝ] ℝ) (Y : Fin 4 → P) : ℝ :=
  edgeForm hp hT β (frameVector a ρ Y)

/-- All forms kill the radial vector of the screen. -/
def KillsRadial (T : Finset (V × Fin 3))
    (β : V × Fin 3 → P × (V → R3) →ₗ[ℝ] P × (V → R3) →ₗ[ℝ] ℝ) (u : V → R3) : Prop :=
  ∀ h ∈ T, ∀ x, β h (0, u) x = 0 ∧ β h x (0, u) = 0

variable {a} {β : V × Fin 3 → P × (V → R3) →ₗ[ℝ] P × (V → R3) →ₗ[ℝ] ℝ} {u : V → R3}

include hp hT

/-- A tuple among whose vectors are all the motions of the screen has value zero. -/
theorem edgeForm_eq_zero_of_screens (hrad : KillsRadial T β u) (hua : u a = 0) (hu : u ≠ 0)
    (w : V × Fin 3 → P × (V → R3)) (hw : ∀ c, c.1 ≠ a → w c = (0, screenVector c)) :
    edgeForm hp hT β w = 0 := by
  have hne : ∃ c : V × Fin 3, (if c.1 = a then 0 else u c.1 c.2) ≠ 0 := by
    by_contra! h
    refine hu ?_
    rw [← sum_smul_screenVector hua]
    simp [h]
  obtain ⟨c₀, hc₀⟩ := hne
  have hsum : ∑ c, (if c.1 = a then (0 : ℝ) else u c.1 c.2) • w c = (0, u) := by
    calc ∑ c, (if c.1 = a then (0 : ℝ) else u c.1 c.2) • w c
        = ∑ c, (if c.1 = a then (0 : ℝ) else u c.1 c.2) • ((0 : P), screenVector c) :=
          Finset.sum_congr rfl fun c _ => by
            split_ifs with h
            · simp
            · rw [hw c h]
      _ = (0, u) := by
          refine Prod.ext ?_ ?_
          · simp only [Prod.fst_sum, Prod.smul_fst, smul_zero, Finset.sum_const_zero]
          · rw [Prod.snd_sum]
            simp only [Prod.smul_snd]
            exact sum_smul_screenVector hua
  refine edgeForm_eq_zero_of_comb hp hT β w
    (fun c => if c.1 = a then (0 : ℝ) else u c.1 c.2) (a := c₀) hc₀ ?_ ?_ <;>
      intro h hh x <;> rw [hsum]
  exacts [(hrad h hh x).1, (hrad h hh x).2]

/-- The value is the sum over the slot of the fourth direction. -/
theorem screenValue_eq_sum (hrad : KillsRadial T β u) (hua : u a = 0) (hu : u ≠ 0)
    (ρ : (V → R3) →ₗ[ℝ] ℝ) (Y : Fin 4 → P) :
    screenValue a hp hT β ρ Y = ∑ c ∈ Finset.univ.filter fun c : V × Fin 3 => c.1 ≠ a,
      ρ (screenVector c) * edgeForm hp hT β (slotFrame a (baseVectors Y) (some c)) := by
  set r : V × Fin 3 → ℝ := fun c => if c.1 = a then 0 else ρ (screenVector c) with hr
  have hframe : frameVector a ρ Y =
      fun c => slotFrame a (baseVectors Y) none c + r c • baseVectors Y 0 := by
    funext c
    by_cases h : c.1 = a <;> simp [frameVector, slotFrame, baseVectors, hr, h]
  have hzero : edgeForm hp hT β (slotFrame a (baseVectors Y) none) = 0 :=
    edgeForm_eq_zero_of_screens hp hT hrad hua hu _ fun c hc => by simp [slotFrame, hc]
  rw [screenValue, hframe]
  set f := edgeForm hp hT β with hf
  set v := slotFrame a (baseVectors Y) none with hv
  set U := baseVectors (V := V) Y 0 with hU
  -- expansion in the component along the fourth direction
  have hexp : ∀ S : Finset (V × Fin 3),
      f (fun c => if c ∈ S then v c + r c • U else v c) =
        f v + ∑ j ∈ S, r j * f (Function.update v j U) := by
    have hupd : ∀ (S : Finset (V × Fin 3)) (j : V × Fin 3), j ∉ S →
        f (Function.update (fun c => if c ∈ S then v c + r c • U else v c) j U) =
          f (Function.update v j U) := by
      intro S j hj
      induction S using Finset.induction_on with
      | empty => simp
      | @insert b S hb ih =>
        have hbj : b ≠ j := fun e => hj (e ▸ Finset.mem_insert_self b S)
        set g := Function.update (fun c => if c ∈ S then v c + r c • U else v c) j U with hg
        have e : Function.update (fun c => if c ∈ insert b S then v c + r c • U else v c) j U =
            Function.update g b (v b + r b • U) := by
          funext c
          rcases eq_or_ne c b with rfl | hcb
          · simp [hg, hbj]
          · rcases eq_or_ne c j with rfl | hcj <;> simp [*]
        have hz : f (Function.update g b U) = 0 :=
          f.map_eq_zero_of_eq _ (i := b) (j := j) (by simp [hg, hbj.symm]) hbj
        have hself : Function.update g b (v b) = g := by
          rw [Function.update_eq_self_iff]
          simp [hg, hb, hbj]
        rw [e, AlternatingMap.map_update_add, AlternatingMap.map_update_smul, hz, smul_zero,
          add_zero, hself]
        exact ih fun h => hj (Finset.mem_insert_of_mem h)
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert b S hb ih =>
      set g := fun c => if c ∈ S then v c + r c • U else v c with hg
      have e : (fun c => if c ∈ insert b S then v c + r c • U else v c) =
          Function.update g b (v b + r b • U) := by
        funext c
        rcases eq_or_ne c b with rfl | hcb <;> simp [g, *]
      have hself : Function.update g b (v b) = g := by
        rw [Function.update_eq_self_iff]
        simp [hg, hb]
      rw [e, AlternatingMap.map_update_add, AlternatingMap.map_update_smul, hself,
        hupd S b hb, ih, Finset.sum_insert hb, smul_eq_mul]
      ring
  have h := hexp Finset.univ
  simp only [Finset.mem_univ, if_true] at h
  rw [h, hzero, zero_add, Finset.sum_filter]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : c.1 = a
  · simp [hr, hc]
  · have e : Function.update v c U = slotFrame a (baseVectors Y) (some c) := by
      funext d
      rcases eq_or_ne d c with rfl | hd <;> simp [v, U, slotFrame, *]
    simp [hr, hc, e]

/-- Adding screen vectors to the four directions does not change the value on a slot frame. -/
theorem edgeForm_slotFrame_shift (hrad : KillsRadial T β u) (hua : u a = 0) (hu : u ≠ 0)
    {b : V × Fin 3} (hb : b.1 ≠ a) (X : Fin 4 → P × (V → R3)) (z : Fin 4 → V → R3)
    (hz : ∀ i, z i a = 0) :
    edgeForm hp hT β (slotFrame a (fun i => X i + (0, z i)) (some b)) =
      edgeForm hp hT β (slotFrame a X (some b)) := by
  set f := edgeForm hp hT β with hf
  -- the place of each direction
  set pos : Fin 4 → V × Fin 3 := Fin.cases b fun i => (a, i) with hpos
  have hposinj : Function.Injective pos := by
    intro i j e
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [hpos, Prod.ext_iff] at e ⊢ <;> try exact e
    exacts [absurd e.1.symm (Ne.symm hb), absurd e.1 (Ne.symm hb)]
  have hval : ∀ (Z : Fin 4 → P × (V → R3)) (i : Fin 4), slotFrame a Z (some b) (pos i) = Z i := by
    intro Z i
    cases i using Fin.cases with
    | zero => simp [slotFrame, hpos]
    | succ i => simp [slotFrame, hpos, Prod.ext_iff, Ne.symm hb]
  have hupd : ∀ (Z : Fin 4 → P × (V → R3)) (i : Fin 4) (x : P × (V → R3)),
      Function.update (slotFrame a Z (some b)) (pos i) x =
        slotFrame a (Function.update Z i x) (some b) := by
    intro Z i x
    funext c
    rcases eq_or_ne c (pos i) with rfl | hc
    · rw [Function.update_self, hval, Function.update_self]
    · rw [Function.update_of_ne hc]
      simp only [slotFrame, Option.some.injEq]
      split_ifs with h1 h2
      · rw [Function.update_of_ne]
        rintro rfl
        exact hc (by simp [hpos, h1])
      · rw [Function.update_of_ne]
        rintro rfl
        exact hc (by simp [hpos, Prod.ext_iff, h2])
      · rfl
  -- a direction replaced by a motion of the screen gives zero
  have hkill : ∀ (Z : Fin 4 → P × (V → R3)) (i : Fin 4) (c : V × Fin 3), c.1 ≠ a →
      f (slotFrame a (Function.update Z i (0, screenVector c)) (some b)) = 0 := by
    intro Z i c hc
    set W := slotFrame a (Function.update Z i ((0 : P), screenVector c)) (some b) with hW
    by_cases hcb : c = b
    · subst hcb
      cases i using Fin.cases with
      | zero =>
        refine edgeForm_eq_zero_of_screens hp hT hrad hua hu _ fun d hd => ?_
        by_cases hdc : d = c <;> simp [hW, slotFrame, hdc, hd]
      | succ i =>
        have hne : pos i.succ ≠ c := fun e => hb (by rw [← e]; simp [hpos])
        have hsw := f.map_swap W hne
        have hz : f (W ∘ Equiv.swap (pos i.succ) c) = 0 := by
          refine edgeForm_eq_zero_of_screens hp hT hrad hua hu _ fun d hd => ?_
          have hd' : d ≠ pos i.succ := fun e => hd (by rw [e]; simp [hpos])
          by_cases hdc : d = c
          · subst hdc
            simp only [Function.comp_apply, Equiv.swap_apply_right, hW]
            rw [hval, Function.update_self]
          · simp [Equiv.swap_apply_of_ne_of_ne hd' hdc, hW, slotFrame, hdc, hd]
        rw [hz] at hsw
        simpa using hsw.symm
    · refine f.map_eq_zero_of_eq _ (i := pos i) (j := c) ?_ ?_
      · rw [hW, hval, Function.update_self]
        simp [slotFrame, hcb, hc]
      · cases i using Fin.cases with
        | zero => simpa [hpos] using Ne.symm hcb
        | succ i => exact fun e => hc (by rw [← e]; simp [hpos])
  have hone : ∀ (Z : Fin 4 → P × (V → R3)) (i : Fin 4) (y : V → R3), y a = 0 →
      f (slotFrame a (Function.update Z i (Z i + (0, y))) (some b)) =
        f (slotFrame a Z (some b)) := by
    intro Z i y hy
    rw [← hupd, AlternatingMap.map_update_add, hupd, hupd, Function.update_eq_self]
    have hsplit : ((0 : P), y) = ∑ c : V × Fin 3,
        (if c.1 = a then (0 : ℝ) else y c.1 c.2) • ((0 : P), screenVector c) := by
      refine Prod.ext (by simp only [Prod.fst_sum, Prod.smul_fst, smul_zero,
        Finset.sum_const_zero]) ?_
      rw [Prod.snd_sum]
      simp only [Prod.smul_snd]
      exact (sum_smul_screenVector hy).symm
    rw [← hupd, hsplit, AlternatingMap.map_update_sum]
    refine add_eq_left.2 (Finset.sum_eq_zero fun c _ => ?_)
    rw [AlternatingMap.map_update_smul]
    by_cases hc : c.1 = a
    · simp [hc]
    · rw [hupd, hkill Z i c hc, smul_zero]
  have hall : ∀ S : Finset (Fin 4),
      f (slotFrame a (fun i => if i ∈ S then X i + (0, z i) else X i) (some b)) =
        f (slotFrame a X (some b)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [← ih, ← hone (fun j => if j ∈ S then X j + (0, z j) else X j) i (z i) (hz i)]
      congr 2
      funext j
      rcases eq_or_ne j i with rfl | hj <;> simp [*]
  simpa using hall Finset.univ

/-- The value is unchanged when the forms are pulled back by a shear from the base to screens. -/
theorem screenValue_shift (hrad : KillsRadial T β u) (hua : u a = 0) (hu : u ≠ 0)
    (A : P →ₗ[ℝ] (V → R3)) (hA : ∀ x, A x a = 0) (ρ : (V → R3) →ₗ[ℝ] ℝ) (Y : Fin 4 → P) :
    screenValue a hp hT (fun h => (β h).compl₁₂
        (LinearMap.prod (LinearMap.fst ℝ P (V → R3))
          (LinearMap.snd ℝ P (V → R3) + A.comp (LinearMap.fst ℝ P (V → R3))))
        (LinearMap.prod (LinearMap.fst ℝ P (V → R3))
          (LinearMap.snd ℝ P (V → R3) + A.comp (LinearMap.fst ℝ P (V → R3))))) ρ Y =
      screenValue a hp hT β ρ Y := by
  set g : P × (V → R3) →ₗ[ℝ] P × (V → R3) := LinearMap.prod (LinearMap.fst ℝ P (V → R3))
    (LinearMap.snd ℝ P (V → R3) + A.comp (LinearMap.fst ℝ P (V → R3))) with hg
  have hg0 : ∀ y : V → R3, g (0, y) = (0, y) := fun y => by simp [hg]
  have hrad' : KillsRadial T (fun h => (β h).compl₁₂ g g) u := fun h hh x => by
    simp [hg0, (hrad h hh (g x)).1, (hrad h hh (g x)).2]
  rw [screenValue_eq_sum hp hT hrad' hua hu, screenValue_eq_sum hp hT hrad hua hu]
  refine Finset.sum_congr rfl fun c hc => congrArg (_ * ·) ?_
  have hc' : c.1 ≠ a := (Finset.mem_filter.1 hc).2
  rw [edgeForm_comp, ← edgeForm_slotFrame_shift hp hT hrad hua hu hc' (baseVectors Y)
    (fun i => A (Y i)) fun i => hA _]
  congr 1
  funext d
  simp only [Function.comp_apply, slotFrame, Option.some.injEq]
  split_ifs <;> simp [hg, baseVectors]

end Manifold3.KKT

end
