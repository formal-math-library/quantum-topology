/-
Blocks have a marked point exactly when their union reaches the rest of the boundary.
-/
import Canon.Lemmas.SkeinStructure.Guts.Arcs.Basic
import Canon.Lemmas.SkeinStructure.Guts.Arcs.Parallel
import Canon.Lemmas.SkeinStructure.Guts.Arcs.Strip
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Marked points and the boundary

Over an inner point of a block and over an inner point of an arc the union of the blocks is
locally all of space, so inside it there is no boundary point off the ends.  So the union reaches
the boundary off `P` in its interior exactly when some rim point is marked.

## Main results

* `SkeinStructure.Guts.Blocks.notMem_boundary_arc`: no boundary over the inside of an arc.
* `SkeinStructure.Guts.Blocks.exists_mem_marked`: boundary points off `P` lie over marked points.
* `SkeinStructure.Guts.Blocks.exists_marked_iff`.
-/

open Set Topology Metric TopManifold
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

namespace Blocks

variable {X : Type*} [TopologicalSpace X] {P W : Set X} {b k : ℕ} (B : Blocks P W b k)

/-- Off the two ends, no point over the inside of a disc is on the boundary. -/
theorem notMem_boundary_disc (r : Fin b) {z : closedBall (0 : ℂ) 1} (hz : ‖(z : ℂ)‖ < 1) {s : I}
    (hs : s ≠ 0 ∧ s ≠ 1) : B.block r (z, s) ∉ boundary 3 X := by
  have hs' : (s : ℝ) ∈ Ioo 0 1 :=
    ⟨lt_of_le_of_ne s.2.1 fun h => hs.1 (Subtype.ext h.symm),
      lt_of_le_of_ne s.2.2 fun h => hs.2 (Subtype.ext h)⟩
  obtain ⟨w, hw⟩ := Real.range_sigmoid ▸ hs'
  let u : EuclideanSpace ℝ (Fin 3) → ball (0 : ℂ) 1 := fun v =>
    Homeomorph.unitBall ⟨v 0, v 1⟩
  let f : EuclideanSpace ℝ (Fin 3) → X := fun v => B.block r
    (⟨u v, ball_subset_closedBall (u v).2⟩, ⟨Real.sigmoid (v 2), Real.sigmoid_nonneg _,
      Real.sigmoid_le_one _⟩)
  have hc : Continuous f := by
    have h : Continuous fun v : EuclideanSpace ℝ (Fin 3) => (⟨v 0, v 1⟩ : ℂ) :=
      Complex.equivRealProdCLM.symm.continuous.comp
        (f := fun v : EuclideanSpace ℝ (Fin 3) => (v 0, v 1)) (by fun_prop)
    fun_prop
  have hinj : Function.Injective f := fun v v' h => by
    obtain ⟨-, h⟩ := B.eq_of_notMem_arc h fun j _ t e => by
      have h' := congrArg (fun z : closedBall (0 : ℂ) 1 => ‖(z : ℂ)‖) e
      simp only [B.norm_arc] at h'
      exact (mem_ball_zero_iff.1 (u v).2).ne h'.symm
    have h1 := Homeomorph.unitBall.injective
      (Subtype.ext (congrArg (fun p : closedBall (0 : ℂ) 1 × I => (p.1 : ℂ)) h) :
        Homeomorph.unitBall (⟨v 0, v 1⟩ : ℂ) = Homeomorph.unitBall ⟨v' 0, v' 1⟩)
    have h2 := Real.sigmoid_strictMono.injective
      (congrArg (fun p : closedBall (0 : ℂ) 1 × I => (p.2 : ℝ)) h)
    ext i
    fin_cases i
    exacts [congrArg Complex.re h1, congrArg Complex.im h1, h2]
  obtain ⟨c, hc'⟩ : ∃ c : ℂ, (Homeomorph.unitBall c : ℂ) = z :=
    ⟨Homeomorph.unitBall.symm ⟨z, mem_ball_zero_iff.2 hz⟩, by simp⟩
  have hf : f !₂[c.re, c.im, w] = B.block r (z, s) := by
    show B.block r (_, _) = _
    congr 2 <;> refine Subtype.ext ?_
    · simpa [u] using hc'
    · simpa using hw
  exact hf ▸ notMem_boundary_of_injOn hc hinj ⟨OpenPartialHomeomorph.refl _, mem_univ _⟩

/-- Off the two ends, no point over the inside of an arc is on the boundary. -/
theorem notMem_boundary_arc (j : Fin k × Bool) {t s : I} (ht : t ≠ 0 ∧ t ≠ 1)
    (hs : s ≠ 0 ∧ s ≠ 1) : B.block (B.owner j) (B.arc j t, s) ∉ boundary 3 X := by
  have key : ∀ u : I, u ≠ 0 ∧ u ≠ 1 → (u : ℝ) ∈ range Real.sigmoid := fun u hu =>
    Real.range_sigmoid.symm ▸ ⟨lt_of_le_of_ne u.2.1 fun h => hu.1 (Subtype.ext h.symm),
      lt_of_le_of_ne u.2.2 fun h => hu.2 (Subtype.ext h)⟩
  obtain ⟨a, ha⟩ := key t ht
  obtain ⟨w, hw⟩ := key s hs
  let toI : ℝ → I := fun x => ⟨Real.sigmoid x, Real.sigmoid_nonneg _, Real.sigmoid_le_one _⟩
  have htoI : Function.Injective toI := fun x y h =>
    Real.sigmoid_strictMono.injective (congrArg Subtype.val h)
  let depth : ℝ → I := fun u =>
    ⟨(1 + |u|)⁻¹, by positivity, inv_le_one_of_one_le₀ (le_add_of_nonneg_right (abs_nonneg _))⟩
  let point : Fin k × Bool → ℝ → ℝ → closedBall (0 : ℂ) 1 := fun i x u =>
    polarPoint (depth u) (B.first i + toI x * (B.last i - B.first i))
  have hpoint : ∀ i x u, ‖(point i x u : ℂ)‖ = (1 + |u|)⁻¹ := fun i x u => norm_polarPoint _ _
  have hzero : ∀ i x, point i x 0 = B.arc i (toI x) := fun i x => by
    show polarPoint (depth 0) _ = _
    rw [show depth 0 = 1 from Subtype.ext (by simp [depth]), polarPoint_one]
    rfl
  let f : EuclideanSpace ℝ (Fin 3) → X := fun v =>
    if 0 ≤ v 1 then B.block (B.owner j) (point j (v 0) (v 1), toI (v 2))
    else B.block (B.owner (otherArc j))
      (point (otherArc j) (v 0) (v 1), turnHeight (B.flip j.1) (toI (v 2)))
  have hc : Continuous f := by
    have hsc : Continuous toI := continuous_sigmoid.subtype_mk _
    have hdc : Continuous depth :=
      ((continuous_const.add continuous_abs).inv₀ fun u =>
        (add_pos_of_pos_of_nonneg one_pos (abs_nonneg u)).ne').subtype_mk _
    have hpc : ∀ i, Continuous fun v : EuclideanSpace ℝ (Fin 3) => point i (v 0) (v 1) := fun i =>
      continuous_polarPoint.comp
        (f := fun v : EuclideanSpace ℝ (Fin 3) =>
          (depth (v 1), B.first i + toI (v 0) * (B.last i - B.first i))) (by fun_prop)
    refine Continuous.if_le ((B.block _).continuous.comp ((hpc j).prodMk (by fun_prop)))
      ((B.block _).continuous.comp ((hpc _).prodMk ((continuous_turnHeight _).comp (by fun_prop))))
      continuous_const (by fun_prop) fun v hv => ?_
    rw [← hv, hzero, hzero]
    exact B.block_arc j _ _
  have hlt : ∀ u : ℝ, u ≠ 0 → (1 + |u|)⁻¹ < 1 := fun u hu =>
    inv_lt_one_of_one_lt₀ (lt_add_of_pos_right _ (abs_pos.2 hu))
  have hin : ∀ (i : Fin k × Bool) x u, u ≠ 0 → ∀ i' t', B.arc i' t' ≠ point i x u :=
    fun i x u hu i' t' e => by
      have h' := congrArg (fun z : closedBall (0 : ℂ) 1 => ‖(z : ℂ)‖) e
      simp only [B.norm_arc, hpoint] at h'
      exact (hlt u hu).ne h'.symm
  have hrad : ∀ i i' x x' u u', point i x u = point i' x' u' →
      |u| = |u'| ∧ B.arc i (toI x) = B.arc i' (toI x') := fun i i' x x' u u' e => by
    obtain ⟨h1, h2⟩ := polarPoint_eq (fun h0 => by
      have := congrArg Subtype.val h0
      simp only [depth, Icc.coe_zero, inv_eq_zero] at this
      linarith [abs_nonneg u]) e
    exact ⟨by simpa [depth] using congrArg Subtype.val h1, h2⟩
  have hinj : Function.Injective f := by
    have main : ∀ v v' : EuclideanSpace ℝ (Fin 3), 0 ≤ v 1 → v' 1 < 0 → f v ≠ f v' :=
      fun v v' h h' e => by
        simp only [f, if_pos h, if_neg (not_le.2 h')] at e
        obtain ⟨ho, hp⟩ := B.eq_of_notMem_arc e.symm fun i _ t' => hin _ _ _ h'.ne i t'
        exact otherArc_ne j (B.arc_eq_arc ho (hrad _ _ _ _ _ _ (congrArg Prod.fst hp)).2).1
    intro v v' e
    have fin : v 0 = v' 0 → v 1 = v' 1 → v 2 = v' 2 → v = v' := fun h0 h1 h2 => by
      ext i
      fin_cases i <;> assumption
    by_cases h : 0 ≤ v 1 <;> by_cases h' : 0 ≤ v' 1
    · simp only [f, if_pos h, if_pos h'] at e
      by_cases hz : v 1 = 0
      · rw [hz, hzero] at e
        rcases B.eq_or_eq_of_block_eq e with ⟨-, hp⟩ | ⟨ho, hp⟩ <;>
          obtain ⟨hp1, hp2⟩ := Prod.ext_iff.1 hp
        · rw [← hzero j (v 0)] at hp1
          obtain ⟨hu, ha'⟩ := hrad _ _ _ _ _ _ hp1
          exact fin (htoI (B.arc_injective j ha'.symm))
            (by rw [abs_of_nonneg h', abs_zero] at hu; linarith [hu]) (htoI hp2.symm)
        · rw [← hzero (otherArc j) (v 0)] at hp1
          exact absurd (B.arc_eq_arc ho (hrad _ _ _ _ _ _ hp1).2).1 (otherArc_ne j).symm
      · obtain ⟨-, hp⟩ := B.eq_of_notMem_arc e fun i _ t' => hin _ _ _ hz i t'
        obtain ⟨hu, ha'⟩ := hrad _ _ _ _ _ _ (congrArg Prod.fst hp)
        exact fin (htoI (B.arc_injective j ha')) (by rwa [abs_of_nonneg h, abs_of_nonneg h'] at hu)
          (htoI (congrArg Prod.snd hp :))
    · exact absurd e (main v v' h (not_le.1 h'))
    · exact absurd e.symm (main v' v h' (not_le.1 h))
    · simp only [f, if_neg h, if_neg h'] at e
      obtain ⟨-, hp⟩ := B.eq_of_notMem_arc e fun i _ t' => hin _ _ _ (not_le.1 h).ne i t'
      obtain ⟨hu, ha'⟩ := hrad _ _ _ _ _ _ (congrArg Prod.fst hp)
      refine fin (htoI (B.arc_injective _ ha')) ?_ (htoI ?_)
      · rw [abs_of_neg (not_le.1 h), abs_of_neg (not_le.1 h')] at hu
        linarith
      · simpa using congrArg (turnHeight (B.flip j.1)) (congrArg Prod.snd hp :)
  have hf : f !₂[a, 0, w] = B.block (B.owner j) (B.arc j t, s) := by
    simp [f, hzero, show toI a = t from Subtype.ext ha, show toI w = s from Subtype.ext hw]
  exact hf ▸ notMem_boundary_of_injOn hc hinj ⟨OpenPartialHomeomorph.refl _, mem_univ _⟩

/-- A point of the boundary off `P` inside the union lies on the line over a marked point. -/
theorem exists_mem_marked {y : X} (hy : y ∈ interior W) (hyb : y ∈ boundary 3 X) (hyP : y ∉ P) :
    ∃ r z, z ∈ B.marked r ∧ ∃ s, B.block r (z, s) = y := by
  obtain ⟨r, ⟨z, s⟩, rfl⟩ := mem_iUnion.1 (B.iUnion_range.symm.subset (interior_subset hy))
  have hs := not_or.1 fun h => hyP ((B.mem_iff r (z, s)).2 h)
  refine ⟨r, z, by_contra fun hno => ?_, s, rfl⟩
  rcases (mem_closedBall_zero_iff.1 z.2).lt_or_eq with hlt | hone
  · exact B.notMem_boundary_disc r hlt hs hyb
  by_cases harc : ∀ j, B.owner j = r → ∀ t : I, B.arc j t = z → t = 0 ∨ t = 1
  · exact B.notMem_interior r z hone harc hno s hy
  · simp only [not_forall, not_or, exists_prop] at harc
    obtain ⟨j, rfl, t, rfl, ht⟩ := harc
    exact B.notMem_boundary_arc j ht hs hyb

/-- **Marked points and the boundary.**  Some rim point is marked exactly when the interior of the
union holds a boundary point off `P`. -/
theorem exists_marked_iff :
    (∃ r, (B.marked r).Nonempty) ↔ (interior W ∩ (boundary 3 X \ P)).Nonempty := by
  constructor
  · rintro ⟨r, z, hz⟩
    let s : I := ⟨1 / 2, by norm_num, by norm_num⟩
    obtain ⟨h1, h2⟩ := B.marked_mem r z hz s
    refine ⟨_, h1, h2, fun h => ?_⟩
    rcases (B.mem_iff r (z, s)).1 h with h' | h' <;>
      exact absurd (congrArg Subtype.val h') (by norm_num [s])
  · rintro ⟨y, hy, hyb, hyP⟩
    obtain ⟨r, z, hz, -⟩ := B.exists_mem_marked hy hyb hyP
    exact ⟨r, z, hz⟩

end Blocks

end SkeinStructure.Guts

end
