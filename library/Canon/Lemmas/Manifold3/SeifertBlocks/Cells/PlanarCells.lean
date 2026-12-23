/-
The cells of the compact pants and of the polygon.
-/
import Canon.Lemmas.Gauge.SeifertTorsion.Cells.Meridians
import Canon.Lemmas.Manifold3.SeifertBlocks.Cells.PantsHalves
import Canon.Lemmas.Topology.RegularCells.Partition

/-!
# The cells of the compact pants and of the circle

The nodes and arcs of the three grids, the three seams on the real line and the two halves are
cells of the compact pants, and the nodes and edges of a polygon are cells of the circle.

* `Manifold3.SeifertBlocks.PantsCell`, `Manifold3.SeifertBlocks.pantsCellMap`: the cells of the
  pants, with `Manifold3.SeifertBlocks.isCellPartition_pantsCellMap`.
* `Manifold3.SeifertBlocks.PolygonCell`, `Manifold3.SeifertBlocks.polygonCellMap`: the cells of
  the circle, with `Manifold3.SeifertBlocks.isCellPartition_polygonCellMap`.
-/

open Set Metric Real
open Gauge.SeifertTorsion (PantsNode PantsEdge PantsFace nodeRep)

noncomputable section

namespace Manifold3.SeifertBlocks

/-- The coordinate in `[0, 1]` of a point of the cube of dimension one. -/
def unitParam (v : Fin 1 → ℝ) : ℝ := (v 0 + 1) / 2

/-- The coordinate of a closed cube is in the closed interval, that of an open one in the open
one, and the sphere gives the ends. -/
theorem unitParam_mem {v : Fin 1 → ℝ} :
    (v ∈ closedBall (0 : Fin 1 → ℝ) 1 ↔ unitParam v ∈ Icc 0 1) ∧
      (v ∈ ball (0 : Fin 1 → ℝ) 1 ↔ unitParam v ∈ Ioo 0 1) ∧
      (v ∈ sphere (0 : Fin 1 → ℝ) 1 ↔ unitParam v = 0 ∨ unitParam v = 1) := by
  have hn : ‖v‖ = |v 0| := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i => ?_)
      (norm_le_pi_norm v 0)
    rw [Subsingleton.elim i 0, Real.norm_eq_abs]
  simp only [mem_closedBall_zero_iff, mem_ball_zero_iff, mem_sphere_zero_iff_norm, hn, abs_le,
    abs_lt, abs_eq zero_le_one, mem_Icc, mem_Ioo, unitParam]
  refine ⟨⟨fun h => ⟨by linarith, by linarith⟩, fun h => ⟨by linarith, by linarith⟩⟩,
    ⟨fun h => ⟨by linarith, by linarith⟩, fun h => ⟨by linarith, by linarith⟩⟩, ?_⟩
  constructor <;> rintro (h | h)
  · exact .inr (by linarith)
  · exact .inl (by linarith)
  · exact .inr (by linarith)
  · exact .inl (by linarith)

/-- Every number is the coordinate of a point. -/
theorem unitParam_const (t : ℝ) : unitParam (fun _ => 2 * t - 1) = t := by
  simp [unitParam]

/-- The coordinate determines the point. -/
theorem injective_unitParam : Function.Injective unitParam := fun v w h => by
  funext i
  rw [Subsingleton.elim i 0]
  simp only [unitParam] at h
  linarith

variable {n : ℕ}

/-- The representatives of the nodes are in `1, …, n + 1`, and congruent to their numbers. -/
theorem nodeRep_mem (j : Fin (n + 1)) :
    (nodeRep j : ℤ) ∈ Icc (1 : ℤ) (n + 1) ∧ ∃ e : ℤ, nodeRep j = (j : ℕ) + e * (n + 1) := by
  rw [nodeRep]
  split_ifs with h
  · exact ⟨⟨by omega, le_rfl⟩, 1, by rw [h]; simp⟩
  · have h0 : (j : ℕ) ≠ 0 := fun e => h (Fin.ext e)
    have := j.isLt
    exact ⟨⟨by omega, by omega⟩, 0, by simp⟩

/-- Every number is, up to whole turns, a node plus a number in `[0, 1)`, in one way. -/
theorem exists_nodeRep_add (x : ℝ) :
    ∃ j : Fin (n + 1), ∃ t ∈ Ico (0 : ℝ) 1, ∃ k : ℤ,
      x - ((nodeRep j : ℝ) + t) = k * ((n + 1 : ℕ) : ℝ) := by
  set k := ⌊x⌋ % ((n : ℤ) + 1)
  have h0 : 0 ≤ k := Int.emod_nonneg _ (by omega)
  have h1 : k < (n : ℤ) + 1 := Int.emod_lt_of_pos _ (by omega)
  refine ⟨⟨k.toNat, by omega⟩, x - ⌊x⌋, ⟨by linarith [Int.floor_le x],
    by linarith [Int.lt_floor_add_one x]⟩, ?_⟩
  obtain ⟨-, e, he⟩ := nodeRep_mem (⟨k.toNat, by omega⟩ : Fin (n + 1))
  refine ⟨⌊x⌋ / ((n : ℤ) + 1) - e, ?_⟩
  have hd := Int.mul_ediv_add_emod ⌊x⌋ ((n : ℤ) + 1)
  rw [he, Fin.val_mk, Int.toNat_of_nonneg h0]
  have : ((⌊x⌋ : ℤ) : ℝ) = ((n : ℝ) + 1) * ((⌊x⌋ / ((n : ℤ) + 1) : ℤ) : ℝ) + (k : ℝ) := by
    exact_mod_cast hd.symm
  push_cast
  linear_combination this

/-- Nodes plus numbers in `[0, 1)` differing by whole turns are equal. -/
theorem eq_of_nodeRep_add {j j' : Fin (n + 1)} {t t' : ℝ} (ht : t ∈ Ico (0 : ℝ) 1)
    (ht' : t' ∈ Ico (0 : ℝ) 1) {k : ℤ}
    (h : (nodeRep j : ℝ) + t - ((nodeRep j' : ℝ) + t') = k * ((n + 1 : ℕ) : ℝ)) :
    j = j' ∧ t = t' := by
  have hm : ((nodeRep j - nodeRep j' - k * (n + 1) : ℤ) : ℝ) = t' - t := by
    push_cast at h ⊢
    linarith
  have h0 : nodeRep j - nodeRep j' - k * (n + 1) = 0 := by
    have h1 : ((nodeRep j - nodeRep j' - k * (n + 1) : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by
      rw [hm]; push_cast; linarith [ht.1, ht'.2]
    have h2 : ((-1 : ℤ) : ℝ) < ((nodeRep j - nodeRep j' - k * (n + 1) : ℤ) : ℝ) := by
      rw [hm]; push_cast; linarith [ht'.1, ht.2]
    have h1' : nodeRep j - nodeRep j' - k * (n + 1) < 1 := by exact_mod_cast h1
    have h2' : -1 < nodeRep j - nodeRep j' - k * (n + 1) := by exact_mod_cast h2
    omega
  refine ⟨?_, by rw [h0, Int.cast_zero] at hm; linarith⟩
  obtain ⟨⟨a1, a2⟩, e, he⟩ := nodeRep_mem j
  obtain ⟨⟨b1, b2⟩, e', he'⟩ := nodeRep_mem j'
  have hkey : ((j : ℕ) : ℤ) - (j' : ℕ) = (k - e + e') * ((n : ℤ) + 1) := by
    linear_combination h0 - he + he'
  have hj := j.isLt
  have hj' := j'.isLt
  have : k - e + e' = 0 := by
    rcases lt_trichotomy (k - e + e') 0 with hlt | he0 | hgt
    · have := mul_le_mul_of_nonneg_right (show k - e + e' ≤ -1 by omega)
        (show (0 : ℤ) ≤ n + 1 by omega)
      omega
    · exact he0
    · have := mul_le_mul_of_nonneg_right (show 1 ≤ k - e + e' by omega)
        (show (0 : ℤ) ≤ n + 1 by omega)
      omega
  rw [this, zero_mul, sub_eq_zero] at hkey
  exact Fin.ext (by exact_mod_cast hkey)

/-- The cells of the pants: nodes, edges and the two faces. -/
abbrev PantsCell (n : ℕ) : Type := (PantsNode n ⊕ PantsEdge n) ⊕ PantsFace

/-- The dimension of a cell of the pants. -/
abbrev pantsDim : PantsCell n → ℕ
  | .inl (.inl _) => 0
  | .inl (.inr _) => 1
  | .inr _ => 2

/-- The squares onto the halves. -/
def faceMap : Bool → (Fin 2 → ℝ) → ℂ := exists_faceMap.choose

/-- The properties of the squares onto the halves. -/
theorem faceMap_spec (b : Bool) :
    Continuous (faceMap b) ∧ InjOn (faceMap b) (closedBall 0 1) ∧
      faceMap b '' closedBall 0 1 = {z ∈ holedPants | 0 ≤ (bif b then z.im else -z.im)} ∧
      faceMap b '' ball 0 1 =
        {z ∈ holedPants | 0 < (bif b then z.im else -z.im) ∧ ∀ i, ¬ OnEnd i z} :=
  exists_faceMap.choose_spec b

/-- The sphere of a square goes onto the part of its half on the real line or the circles. -/
theorem mem_image_faceMap_sphere (b : Bool) (w : ℂ) (hw : w ∈ holedPants)
    (hws : 0 ≤ (bif b then w.im else -w.im)) (hwb : w.im = 0 ∨ ∃ i, OnEnd i w) :
    w ∈ faceMap b '' sphere 0 1 := by
  obtain ⟨-, -, hcl, hop⟩ := faceMap_spec b
  obtain ⟨u, hu, rfl⟩ := hcl.symm.subset (show w ∈ _ from ⟨hw, hws⟩)
  refine mem_image_of_mem _ (closedBall_sdiff_ball.subset ⟨hu, fun hub => ?_⟩)
  obtain ⟨-, h1, h2⟩ := hop.subset (mem_image_of_mem _ hub)
  rcases hwb with h0 | ⟨i, hi⟩
  · cases b <;> simp [h0] at h1
  · exact h2 i hi

/-- The start of the seam `i`, the node `0` of the circle `i`. -/
def seamStart (i : Fin 3) : ℝ := endCentre i + endRadius i

/-- The end of the seam `i`, the middle node of the circle before. -/
def seamEnd (i : Fin 3) : ℝ := endCentre (i - 1) - endRadius (i - 1)

/-- The point of the seam `i` with the parameter `t`. -/
def seamPoint (i : Fin 3) (t : ℝ) : ℂ :=
  ((seamStart i + t * (seamEnd i - seamStart i) : ℝ) : ℂ)

/-- The numbers of the seams. -/
theorem seam_values :
    (seamStart 0 = -2 ∧ seamEnd 0 = -1 / 4) ∧ (seamStart 1 = 1 ∧ seamEnd 1 = 2) ∧
      (seamStart 2 = 1 / 4 ∧ seamEnd 2 = 1 / 2) := by
  simp only [seamStart, seamEnd, show (0 : Fin 3) - 1 = 2 from rfl,
    show (1 : Fin 3) - 1 = 0 from rfl, show (2 : Fin 3) - 1 = 1 from rfl, endCentre, endRadius,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

/-- Inside, a seam is off the circles, and it determines the seam and the parameter. -/
theorem seamPoint_mem {i : Fin 3} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    seamPoint i t ∈ holedPants ∧ (t ∈ Ioo (0 : ℝ) 1 → ∀ k, ¬ OnEnd k (seamPoint i t)) := by
  obtain ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩⟩ := seam_values
  obtain ⟨t0, t1⟩ := ht
  have hn : ∀ c : ℝ, ‖seamPoint i t - (c : ℂ)‖ =
      |seamStart i + t * (seamEnd i - seamStart i) - c| := fun c => by
    rw [seamPoint, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have h0 : ‖seamPoint i t‖ = |seamStart i + t * (seamEnd i - seamStart i)| := by
    simpa using hn 0
  refine ⟨?_, fun ht k hk => ?_⟩
  · simp only [holedPants, mem_ofPred_eq, h0, hn (3 / 4)]
    fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, a0, b0, a1, b1, a2, b2] <;>
      refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, ?_, ?_⟩ <;> rw [le_abs] <;>
      first
      | (left; linarith)
      | (right; linarith)
  · rw [OnEnd, hn] at hk
    obtain ⟨t0', t1'⟩ := ht
    fin_cases i <;> fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, a0, b0, a1, b1, a2, b2, endCentre,
        endRadius, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hk <;>
      norm_num at hk <;> rcases abs_choice (_ : ℝ) with h | h <;> rw [h] at hk <;> linarith

/-- The seams meet in no parameters. -/
theorem seamPoint_eq {i j : Fin 3} {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (h : seamPoint i s = seamPoint j t) : i = j ∧ s = t := by
  obtain ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩⟩ := seam_values
  rw [seamPoint, seamPoint, Complex.ofReal_inj] at h
  obtain ⟨s0, s1⟩ := hs
  obtain ⟨t0, t1⟩ := ht
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, a0, b0, a1, b1, a2, b2] at h <;>
    first
    | exact ⟨rfl, by linarith⟩
    | linarith

/-- A real point of the pants is on a circle or inside a seam. -/
theorem exists_seamPoint_eq {z : ℂ} (hz : z ∈ holedPants) (him : z.im = 0)
    (hoff : ∀ k, ¬ OnEnd k z) : ∃ i, ∃ t ∈ Ioo (0 : ℝ) 1, seamPoint i t = z := by
  obtain ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩⟩ := seam_values
  have hzx : z = (z.re : ℂ) := Complex.ext rfl (by simpa using him)
  obtain ⟨h2, h1, h3⟩ := hz
  have e0 := hoff 0
  have e1 := hoff 1
  have e2 := hoff 2
  rw [OnEnd, hzx, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at e0 e1 e2
  simp [endCentre, endRadius] at e0 e1 e2
  rw [hzx, Complex.norm_real, Real.norm_eq_abs] at h2 h1
  rw [hzx, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h3
  have key : ∀ i, seamStart i < z.re → z.re < seamEnd i →
      ∃ t ∈ Ioo (0 : ℝ) 1, seamPoint i t = z := fun i l r => by
    refine ⟨(z.re - seamStart i) / (seamEnd i - seamStart i),
      ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩, ?_⟩
    rw [seamPoint, div_mul_cancel₀ _ (by linarith), add_sub_cancel]
    exact hzx.symm
  rw [abs_le] at h2
  rcases le_abs.1 h1 with h1 | h1
  · have g4 : (1 / 4 : ℝ) < z.re := lt_of_le_of_ne h1 fun h => e2 (by rw [← h]; norm_num)
    rcases le_abs.1 h3 with h3 | h3
    · refine ⟨1, key 1 ?_ ?_⟩
      · rw [a1]
        exact lt_of_le_of_ne (by linarith) fun h => e1 (by rw [← h]; norm_num)
      · rw [b1]
        exact lt_of_le_of_ne h2.2 fun h => e0 (by rw [h]; norm_num)
    · refine ⟨2, key 2 (by rw [a2]; exact g4) ?_⟩
      rw [b2]
      exact lt_of_le_of_ne (by linarith) fun h => e1 (by rw [h]; norm_num)
  · refine ⟨0, key 0 ?_ ?_⟩
    · rw [a0]
      exact lt_of_le_of_ne h2.1 fun h => e0 (by rw [← h]; norm_num)
    · rw [b0]
      exact lt_of_le_of_ne (by linarith) fun h => e2 (by rw [h]; norm_num)

/-- The characteristic maps of the cells of the pants. -/
def pantsCellMap : ∀ c : PantsCell n, (Fin (pantsDim c) → ℝ) → ℂ
  | .inl (.inl p) => fun _ => gridCircle (n + 1) p.1 (nodeRep p.2)
  | .inl (.inr (.inl p)) => fun v => gridCircle (n + 1) p.1 (nodeRep p.2 + unitParam v)
  | .inl (.inr (.inr i)) => fun v => seamPoint i (unitParam v)
  | .inr b => faceMap b

/-- The open part of a node. -/
theorem image_node (p : PantsNode n) :
    pantsCellMap (.inl (.inl p)) '' ball 0 1 = {gridCircle (n + 1) p.1 (nodeRep p.2)} := by
  ext z
  exact ⟨fun ⟨_, _, h⟩ => h ▸ rfl, 
    fun h => ⟨0, mem_ball_self one_pos, (mem_singleton_iff.1 h).symm⟩⟩

/-- The open part of an arc or seam. -/
theorem image_interval (g : ℝ → ℂ) :
    (fun v : Fin 1 → ℝ => g (unitParam v)) '' ball 0 1 = g '' Ioo 0 1 ∧
      (fun v : Fin 1 → ℝ => g (unitParam v)) '' sphere 0 1 = {g 0, g 1} := by
  refine ⟨?_, ?_⟩ <;> ext z <;> constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨_, unitParam_mem.2.1.1 hv, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨fun _ => 2 * t - 1, unitParam_mem.2.1.2 (by rwa [unitParam_const]), ?_⟩
    simp only [unitParam_const]
  · rintro ⟨v, hv, rfl⟩
    rcases unitParam_mem.2.2.1 hv with h | h <;> simp [h]
  · rintro (rfl | rfl)
    · exact ⟨fun _ => 2 * 0 - 1, unitParam_mem.2.2.2 (.inl (unitParam_const 0)),
        by simp only [unitParam_const]⟩
    · exact ⟨fun _ => 2 * 1 - 1, unitParam_mem.2.2.2 (.inr (unitParam_const 1)),
        by simp only [unitParam_const]⟩

/-- A whole number is congruent to a node. -/
theorem exists_nodeRep_int (x : ℤ) :
    ∃ j : Fin (n + 1), ∃ k : ℤ, (x : ℝ) - nodeRep j = k * ((n + 1 : ℕ) : ℝ) := by
  obtain ⟨j, t, ht, k, hk⟩ := exists_nodeRep_add (n := n) (x : ℝ)
  have hm : ((x - nodeRep j - k * (n + 1) : ℤ) : ℝ) = t := by
    push_cast at hk ⊢
    linarith
  have h1 : x - nodeRep j - k * (n + 1) < 1 := by
    exact_mod_cast show ((x - nodeRep j - k * (n + 1) : ℤ) : ℝ) < ((1 : ℤ) : ℝ) by
      rw [hm, Int.cast_one]; exact ht.2
  have h2 : 0 ≤ x - nodeRep j - k * (n + 1) := by
    exact_mod_cast show (0 : ℝ) ≤ ((x - nodeRep j - k * (n + 1) : ℤ) : ℝ) by
      rw [hm]; exact ht.1
  refine ⟨j, k, ?_⟩
  rw [← hk, ← hm, show x - nodeRep j - k * (n + 1) = 0 by omega, Int.cast_zero, add_zero]

/-- A whole number is at a node. -/
theorem exists_node_eq (i : Fin 3) (x : ℤ) :
    ∃ j : Fin (n + 1), gridCircle (n + 1) i x = gridCircle (n + 1) i (nodeRep j) :=
  (exists_nodeRep_int x).imp fun _ ⟨k, hk⟩ => (gridCircle_eq_iff n.succ_ne_zero).2 ⟨k, hk⟩

/-- The open arcs are below the real axis before `mid` and above it afterwards. -/
theorem im_arc {mid : ℕ} (hN : n + 1 = 2 * mid) (i : Fin 3) (j : Fin (n + 1)) :
    (mid ≤ (j : ℕ) → ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (gridCircle (n + 1) i (nodeRep j + t)).im) ∧
      ((j : ℕ) < mid → ∀ t ∈ Ioo (0 : ℝ) 1, (gridCircle (n + 1) i (nodeRep j + t)).im < 0) := by
  have hrep : (j : ℕ) = 0 ∧ nodeRep j = n + 1 ∨ 0 < (j : ℕ) ∧ nodeRep j = (j : ℕ) := by
    rw [nodeRep]
    split_ifs with h
    · exact .inl ⟨by rw [h]; rfl, rfl⟩
    · exact .inr ⟨Nat.pos_of_ne_zero fun e => h (Fin.ext e), rfl⟩
  have hw : 0 < |endRadius i| := abs_pos.2 (by fin_cases i <;> norm_num [endRadius])
  have hmid : (0 : ℝ) < mid := by exact_mod_cast (show 0 < mid by omega)
  have hNr : ((n + 1 : ℕ) : ℝ) = 2 * mid := by exact_mod_cast hN
  obtain ⟨⟨a1, a2⟩, -⟩ := nodeRep_mem j
  have hang : ∀ x : ℝ, 2 * π * x / ((n + 1 : ℕ) : ℝ) = π * x / mid := fun x => by
    rw [hNr]
    field_simp
  simp only [im_gridCircle, hang, Left.neg_pos_iff, Left.neg_neg_iff]
  rcases lt_or_ge (nodeRep j) (mid : ℤ) with h | h
  · refine ⟨fun h' => absurd h' (by omega), fun _ t ht => ?_⟩
    have : (nodeRep j : ℝ) + 1 ≤ mid := by exact_mod_cast (show nodeRep j + 1 ≤ (mid : ℤ) by omega)
    have h1 : (1 : ℝ) ≤ nodeRep j := by exact_mod_cast a1
    refine mul_pos hw (Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos Real.pi_pos ?_) hmid) ?_)
    · linarith [ht.1]
    · rw [div_lt_iff₀ hmid]
      exact mul_lt_mul_of_pos_left (by linarith [ht.2]) Real.pi_pos
  · have h1 : (mid : ℝ) ≤ nodeRep j := by exact_mod_cast h
    rcases lt_or_eq_of_le a2 with h2 | h2
    · refine ⟨fun _ t ht => ?_, fun h' => absurd h' (by omega)⟩
      have : (nodeRep j : ℝ) + 1 ≤ 2 * mid := by
        rw [← hNr]; exact_mod_cast (show nodeRep j + 1 ≤ ((n + 1 : ℕ) : ℤ) by omega)
      refine mul_neg_of_pos_of_neg hw ?_
      rw [show π * (nodeRep j + t) / mid = (π * (nodeRep j + t) / mid - π) + π by ring,
        Real.sin_add_pi, Left.neg_neg_iff]
      refine Real.sin_pos_of_pos_of_lt_pi (sub_pos.2 ?_) (sub_lt_iff_lt_add.2 ?_)
      · rw [lt_div_iff₀ hmid]
        exact mul_lt_mul_of_pos_left (by linarith [ht.1]) Real.pi_pos
      · rw [div_lt_iff₀ hmid, show (π + π) * mid = π * (2 * mid) by ring]
        exact mul_lt_mul_of_pos_left (by linarith [ht.2]) Real.pi_pos
    · refine ⟨fun h' => absurd h' (by omega), fun _ t ht => ?_⟩
      rw [show π * ((nodeRep j : ℝ) + t) / mid = π * t / mid + 2 * π by
        rw [show (nodeRep j : ℝ) = 2 * mid by rw [← hNr, h2]; push_cast; rfl]
        field_simp
        ring, Real.sin_add_two_pi]
      refine mul_pos hw (Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos Real.pi_pos ht.1) hmid) ?_)
      rw [div_lt_iff₀ hmid]
      have : (1 : ℝ) ≤ mid := by exact_mod_cast (show 1 ≤ mid by omega)
      exact mul_lt_mul_of_pos_left (by linarith [ht.2]) Real.pi_pos

/-- The seams join the nodes `0` and `mid`. -/
theorem seamPoint_ends {mid : ℕ} (hN : n + 1 = 2 * mid) (i : Fin 3) :
    seamPoint i 0 = gridCircle (n + 1) i (0 : ℤ) ∧
      seamPoint i 1 = gridCircle (n + 1) (i - 1) (mid : ℤ) := by
  have hmid : (mid : ℝ) ≠ 0 := by exact_mod_cast (show mid ≠ 0 by omega)
  refine ⟨by simp [seamPoint, seamStart, gridCircle_apply], ?_⟩
  have e : 2 * π * ((mid : ℤ) : ℝ) / ((n + 1 : ℕ) : ℝ) = π := by
    rw [hN]
    push_cast
    field_simp
  rw [gridCircle_apply, e, seamPoint, one_mul, add_sub_cancel, seamEnd]
  rcases (show endSense (i - 1) = 1 ∨ endSense (i - 1) = -1 by
    generalize i - 1 = k
    fin_cases k <;> norm_num [endSense]) with h | h <;> rw [h] <;>
    simp [Complex.exp_neg, sub_eq_add_neg]

/-- The cells partition the compact pants. -/
theorem isCellPartition_pantsCellMap {mid : ℕ} (hN : n + 1 = 2 * mid) :
    Topology.IsCellPartition holedPants pantsDim (pantsCellMap (n := n)) where
  continuousOn c := by
    rcases c with (p | p | i) | b
    · exact continuousOn_const
    · refine (Continuous.comp (g := gridCircle (n + 1) p.1) ?_ ?_).continuousOn
      · exact (continuous_iff_continuousAt.2 fun x => by
          rw [funext (gridCircle_apply (n + 1) p.1)]
          fun_prop)
      · exact continuous_const.add (((continuous_apply 0).add continuous_const).div_const 2)
    · exact (Complex.continuous_ofReal.comp (continuous_const.add
        ((((continuous_apply 0).add continuous_const).div_const 2).mul
          continuous_const))).continuousOn
    · exact (faceMap_spec b).1.continuousOn
  injOn c := by
    rcases c with (p | p | i) | b
    · exact fun v _ w _ _ => funext fun i => i.elim0
    · intro v hv w hw h
      refine injective_unitParam ?_
      obtain ⟨k, hk⟩ := (gridCircle_eq_iff n.succ_ne_zero).1 h
      obtain ⟨v0, v1⟩ := unitParam_mem.1.1 hv
      obtain ⟨w0, w1⟩ := unitParam_mem.1.1 hw
      have h2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ n + 1 by omega)
      rcases lt_trichotomy k 0 with hlt | rfl | hgt
      · have : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
        nlinarith
      · simp at hk
        linarith
      · have : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
        nlinarith
    · exact fun v hv w hw h => injective_unitParam
        (seamPoint_eq (unitParam_mem.1.1 hv) (unitParam_mem.1.1 hw) h).2
    · exact (faceMap_spec b).2.1
  mapsTo c := by
    rcases c with (p | p | i) | b
    · exact fun _ _ => (onEnd_gridCircle _ _ _).mem_holedPants
    · exact fun _ _ => (onEnd_gridCircle _ _ _).mem_holedPants
    · exact fun v hv => (seamPoint_mem (unitParam_mem.1.1 hv)).1
    · intro v hv
      have h : faceMap b v ∈ faceMap b '' closedBall 0 1 := mem_image_of_mem _ hv
      rw [(faceMap_spec b).2.2.1] at h
      exact h.1
  existsUnique_open := by
    intro z hz
    have hseam : ∀ i, pantsCellMap (.inl (.inr (.inr i)) : PantsCell n) '' ball 0 1 =
        seamPoint i '' Ioo 0 1 := fun i => (image_interval (seamPoint i)).1
    have harc : ∀ p : PantsNode n, pantsCellMap (.inl (.inr (.inl p))) '' ball 0 1 =
        (fun t => gridCircle (n + 1) p.1 (nodeRep p.2 + t)) '' Ioo 0 1 := fun p =>
      (image_interval fun t => gridCircle (n + 1) p.1 (nodeRep p.2 + t)).1
    by_cases hend : ∃ i, OnEnd i z
    · obtain ⟨i, hi⟩ := hend
      obtain ⟨x, hx⟩ := exists_gridCircle_eq n.succ_ne_zero hi
      obtain ⟨j, t, ht, k, hk⟩ := exists_nodeRep_add (n := n) x
      have hz' : z = gridCircle (n + 1) i (nodeRep j + t) :=
        hx ▸ (gridCircle_eq_iff n.succ_ne_zero).2 ⟨k, hk⟩
      have huniq : ∀ (i' : Fin 3) (j' : Fin (n + 1)) (t' : ℝ), t' ∈ Ico (0 : ℝ) 1 →
          z = gridCircle (n + 1) i' (nodeRep j' + t') → i' = i ∧ j' = j ∧ t' = t := by
        intro i' j' t' ht' h
        obtain rfl : i' = i := (h ▸ onEnd_gridCircle _ _ _ : OnEnd i' z).eq hi
        obtain ⟨k', hk'⟩ := (gridCircle_eq_iff n.succ_ne_zero).1 (h.symm.trans hz')
        exact ⟨rfl, eq_of_nodeRep_add ht' ht hk'⟩
      have hnot : ∀ b, z ∉ pantsCellMap (.inr b : PantsCell n) '' ball 0 1 := fun b hb => by
        change z ∈ faceMap b '' ball 0 1 at hb
        rw [(faceMap_spec b).2.2.2] at hb
        exact hb.2.2 i hi
      have hnots : ∀ k', z ∉ pantsCellMap (.inl (.inr (.inr k')) : PantsCell n) '' ball 0 1 :=
        fun k' hk' => by
          rw [hseam] at hk'
          obtain ⟨s, hs, rfl⟩ := hk'
          exact (seamPoint_mem (Ioo_subset_Icc_self hs)).2 hs i hi
      rcases eq_or_lt_of_le ht.1 with rfl | htpos
      · refine ⟨.inl (.inl (i, j)), ?_, fun c hc => ?_⟩
        · beta_reduce
          rw [image_node, mem_singleton_iff, hz', add_zero]
        · rcases c with (p | p | k') | b
          · rw [image_node, mem_singleton_iff] at hc
            obtain ⟨h1, h2, -⟩ := huniq p.1 p.2 0 (left_mem_Ico.2 one_pos)
              (by rw [add_zero]; exact hc)
            exact congrArg (Sum.inl ∘ Sum.inl) (Prod.ext h1 h2)
          · rw [harc] at hc
            obtain ⟨s, hs, hs'⟩ := hc
            exact absurd (huniq p.1 p.2 s (Ioo_subset_Ico_self hs) hs'.symm).2.2 hs.1.ne'
          · exact absurd hc (hnots k')
          · exact absurd hc (hnot b)
      · refine ⟨.inl (.inr (.inl (i, j))), ?_, fun c hc => ?_⟩
        · beta_reduce
          rw [harc]
          exact ⟨t, ⟨htpos, ht.2⟩, hz'.symm⟩
        · rcases c with (p | p | k') | b
          · rw [image_node, mem_singleton_iff] at hc
            exact absurd (huniq p.1 p.2 0 (left_mem_Ico.2 one_pos) (by rw [add_zero]; exact hc)).2.2
              htpos.ne
          · rw [harc] at hc
            obtain ⟨s, hs, hs'⟩ := hc
            obtain ⟨h1, h2, -⟩ := huniq p.1 p.2 s (Ioo_subset_Ico_self hs) hs'.symm
            exact congrArg (fun q => Sum.inl (Sum.inr (Sum.inl q))) (Prod.ext h1 h2)
          · exact absurd hc (hnots k')
          · exact absurd hc (hnot b)
    · push Not at hend
      have hnode : ∀ p : PantsNode n, z ∉ pantsCellMap (.inl (.inl p)) '' ball 0 1 := fun p hp => by
        rw [image_node, mem_singleton_iff] at hp
        exact hend p.1 (hp ▸ onEnd_gridCircle _ _ _)
      have hnoarc : ∀ p : PantsNode n, z ∉ pantsCellMap (.inl (.inr (.inl p))) '' ball 0 1 :=
        fun p hp => by
          rw [harc] at hp
          obtain ⟨s, -, rfl⟩ := hp
          exact hend p.1 (onEnd_gridCircle _ _ _)
      by_cases him : z.im = 0
      · obtain ⟨i, t, ht, rfl⟩ := exists_seamPoint_eq hz him hend
        refine ⟨.inl (.inr (.inr i)), ?_, fun c hc => ?_⟩
        · beta_reduce
          rw [hseam]
          exact ⟨t, ht, rfl⟩
        · rcases c with (p | p | k') | b
          · exact absurd hc (hnode p)
          · exact absurd hc (hnoarc p)
          · rw [hseam] at hc
            obtain ⟨s, hs, hs'⟩ := hc
            rw [(seamPoint_eq (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self ht) hs').1]
          · change seamPoint i t ∈ faceMap b '' ball 0 1 at hc
            rw [(faceMap_spec b).2.2.2] at hc
            obtain ⟨-, hc, -⟩ := hc
            cases b <;> simp [seamPoint] at hc
      · obtain ⟨b, hb⟩ : ∃ b : Bool, 0 < (bif b then z.im else -z.im) := by
          rcases lt_or_gt_of_ne him with h | h
          · exact ⟨false, by simpa using h⟩
          · exact ⟨true, h⟩
        refine ⟨.inr b, ?_, fun c hc => ?_⟩
        · show z ∈ faceMap b '' ball 0 1
          rw [(faceMap_spec b).2.2.2]
          exact ⟨hz, hb, hend⟩
        · rcases c with (p | p | k') | b'
          · exact absurd hc (hnode p)
          · exact absurd hc (hnoarc p)
          · rw [hseam] at hc
            obtain ⟨s, -, rfl⟩ := hc
            exact absurd (Complex.ofReal_im _) him
          · change z ∈ faceMap b' '' ball 0 1 at hc
            rw [(faceMap_spec b').2.2.2] at hc
            obtain ⟨-, hc, -⟩ := hc
            cases b <;> cases b' <;> simp at hb hc ⊢ <;> linarith
  exists_of_mem_sphere c v hv := by
    have hnode : ∀ (i : Fin 3) (x : ℤ), ∀ S : Set ℂ, gridCircle (n + 1) i x ∈ S →
        ∃ f : PantsCell n, pantsDim f = 0 ∧
          gridCircle (n + 1) i x ∈ pantsCellMap f '' ball 0 1 ∧ pantsCellMap f '' ball 0 1 ⊆ S := by
      intro i x S hS
      obtain ⟨j, hj⟩ := exists_node_eq (n := n) i x
      refine ⟨.inl (.inl (i, j)), rfl, ?_, ?_⟩ <;> rw [image_node]
      · exact hj
      · exact singleton_subset_iff.2 (hj ▸ hS)
    rcases c with (p | p | i) | b
    · rw [mem_sphere_zero_iff_norm, Subsingleton.elim v 0, norm_zero] at hv
      exact absurd hv zero_ne_one
    · obtain ⟨x, hx⟩ : ∃ x : ℤ,
          pantsCellMap (.inl (.inr (.inl p))) v = gridCircle (n + 1) p.1 x := by
        rcases unitParam_mem.2.2.1 hv with h | h
        · exact ⟨nodeRep p.2, by simp [pantsCellMap, h]⟩
        · exact ⟨nodeRep p.2 + 1, by simp [pantsCellMap, h]⟩
      obtain ⟨f, h0, h1, h2⟩ :=
        hnode p.1 x (pantsCellMap (.inl (.inr (.inl p))) '' sphere 0 1) ⟨v, hv, hx⟩
      exact ⟨f, by rw [h0]; exact one_pos, by rw [hx]; exact h1, h2⟩
    · obtain ⟨k, x, hx⟩ : ∃ (k : Fin 3) (x : ℤ),
          pantsCellMap (.inl (.inr (.inr i)) : PantsCell n) v = gridCircle (n + 1) k x := by
        rcases unitParam_mem.2.2.1 hv with h | h
        · exact ⟨i, 0, by simp only [pantsCellMap, h]; exact (seamPoint_ends hN i).1⟩
        · exact ⟨i - 1, mid, by simp only [pantsCellMap, h]; exact (seamPoint_ends hN i).2⟩
      obtain ⟨f, h0, h1, h2⟩ :=
        hnode k x (pantsCellMap (.inl (.inr (.inr i)) : PantsCell n) '' sphere 0 1) ⟨v, hv, hx⟩
      exact ⟨f, by rw [h0]; exact one_pos, by rw [hx]; exact h1, h2⟩
    · obtain ⟨-, hinj, hcl, hop⟩ := faceMap_spec b
      set z := faceMap b v with hzdef
      have hcb := sphere_subset_closedBall hv
      obtain ⟨hz, hzs⟩ : z ∈ holedPants ∧ 0 ≤ (bif b then z.im else -z.im) := by
        have h := mem_image_of_mem (faceMap b) hcb
        exact hcl.subset h
      have hsph := mem_image_faceMap_sphere b
      have hzb : z.im = 0 ∨ ∃ i, OnEnd i z := by
        by_contra hne
        push Not at hne
        obtain ⟨u, hu, hue⟩ := hop.symm.subset (show z ∈ _ from ⟨hz, hzs.lt_of_ne
          (fun h => hne.1 (by
          cases b <;> simp at h ⊢ <;> linarith)), hne.2⟩)
        rw [hinj (ball_subset_closedBall hu) hcb hue] at hu
        exact (mem_ball.1 hu).ne hv
      by_cases hend : ∃ i, OnEnd i z
      · obtain ⟨i, hi⟩ := hend
        obtain ⟨x, hx⟩ := exists_gridCircle_eq n.succ_ne_zero hi
        obtain ⟨j, t, ht, k, hk⟩ := exists_nodeRep_add (n := n) x
        have hz' : z = gridCircle (n + 1) i (nodeRep j + t) :=
          hx ▸ (gridCircle_eq_iff n.succ_ne_zero).2 ⟨k, hk⟩
        rcases eq_or_lt_of_le ht.1 with rfl | htpos
        · refine ⟨.inl (.inl (i, j)), two_pos, ?_, ?_⟩ <;> rw [image_node]
          · rw [mem_singleton_iff]
            show z = _
            rw [hz', add_zero]
          · rw [← add_zero (nodeRep j : ℝ), ← hz']
            exact singleton_subset_iff.2 (mem_image_of_mem _ hv)
        · refine ⟨.inl (.inr (.inl (i, j))), one_lt_two, ⟨fun _ => 2 * t - 1,
            unitParam_mem.2.1.2 (by rw [unitParam_const]; exact ⟨htpos, ht.2⟩),
            by simp only [pantsCellMap, unitParam_const]; exact hz'.symm⟩, ?_⟩
          rintro _ ⟨u, hu, rfl⟩
          refine hsph _ (onEnd_gridCircle _ _ _).mem_holedPants ?_
            (.inr ⟨i, onEnd_gridCircle _ _ _⟩)
          have hu' := unitParam_mem.2.1.1 hu
          rw [hz'] at hzs
          rcases (le_or_gt mid (j : ℕ)).imp (im_arc hN i j).1 (im_arc hN i j).2 with h | h
          · have := h t ⟨htpos, ht.2⟩
            cases b
            · simp only [cond_false] at hzs
              linarith
            · exact (h _ hu').le
          · have := h t ⟨htpos, ht.2⟩
            cases b
            · exact neg_nonneg.2 (h _ hu').le
            · simp only [cond_true] at hzs
              linarith
      · have him : z.im = 0 := hzb.resolve_right hend
        push Not at hend
        obtain ⟨i, t, ht, hzt⟩ := exists_seamPoint_eq hz him hend
        refine ⟨.inl (.inr (.inr i)), one_lt_two, ⟨fun _ => 2 * t - 1,
          unitParam_mem.2.1.2 (by rw [unitParam_const]; exact ht),
          by simp only [pantsCellMap, unitParam_const]; exact hzt⟩, ?_⟩
        rintro _ ⟨u, hu, rfl⟩
        refine hsph _ (seamPoint_mem (unitParam_mem.1.1 (ball_subset_closedBall hu))).1 ?_
          (.inl (Complex.ofReal_im _))
        cases b <;> simp [pantsCellMap, seamPoint]

/-- The cells of the polygon: nodes and edges. -/
abbrev PolygonCell (n : ℕ) : Type := Fin (n + 1) ⊕ Fin (n + 1)

/-- The dimension of a cell of the polygon. -/
abbrev polygonDim : PolygonCell n → ℕ
  | .inl _ => 0
  | .inr _ => 1

/-- The point `y` of the circle with `N` steps to a turn. -/
def polygonPoint (N : ℕ) (y : ℝ) : Circle := Circle.exp (2 * π * y / N)

/-- Two points of the circle agree exactly when they differ by whole turns. -/
theorem polygonPoint_eq_iff {N : ℕ} (hN : N ≠ 0) {x y : ℝ} :
    polygonPoint N x = polygonPoint N y ↔ ∃ k : ℤ, x - y = k * (N : ℝ) := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  rw [polygonPoint, polygonPoint, Circle.exp_eq_exp]
  refine exists_congr fun k => ?_
  rw [div_eq_iff hN', add_mul, div_mul_cancel₀ _ hN']
  constructor <;> intro h
  · exact mul_left_cancel₀ Real.two_pi_pos.ne' (by linear_combination h)
  · linear_combination (2 * π) * h

/-- The characteristic maps of the cells of the polygon. -/
def polygonCellMap : ∀ c : PolygonCell n, (Fin (polygonDim c) → ℝ) → Circle
  | .inl y => fun _ => polygonPoint (n + 1) (y : ℕ)
  | .inr y => fun v => polygonPoint (n + 1) ((y : ℕ) + unitParam v)

/-- The open part of a node of the polygon. -/
theorem image_polygonNode (y : Fin (n + 1)) :
    polygonCellMap (.inl y) '' ball 0 1 = {polygonPoint (n + 1) (y : ℕ)} := by
  ext z
  exact ⟨fun ⟨_, _, h⟩ => h ▸ rfl,
    
    fun h => ⟨0, mem_ball_self one_pos, (mem_singleton_iff.1 h).symm⟩⟩

/-- The open part of an edge of the polygon. -/
theorem image_polygonEdge (y : Fin (n + 1)) :
    polygonCellMap (.inr y) '' ball 0 1 =
      (fun t => polygonPoint (n + 1) ((y : ℕ) + t)) '' Ioo 0 1 := by
  ext z
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨_, unitParam_mem.2.1.1 hv, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨fun _ => 2 * t - 1, unitParam_mem.2.1.2 (by rwa [unitParam_const]),
      by simp only [polygonCellMap, unitParam_const]⟩

/-- The cells of a polygon with at least two nodes partition the circle. -/
theorem isCellPartition_polygonCellMap (hn : 0 < n) :
    Topology.IsCellPartition (univ : Set Circle) polygonDim (polygonCellMap (n := n)) where
  continuousOn c := by
    rcases c with y | y
    · exact continuousOn_const
    · exact (Circle.exp.continuous.comp (((continuous_const.mul (continuous_const.add
        (((continuous_apply 0).add continuous_const).div_const 2)))).div_const _)).continuousOn
  injOn c := by
    rcases c with y | y
    · exact fun v _ w _ _ => funext fun i => i.elim0
    · intro v hv w hw h
      refine injective_unitParam ?_
      obtain ⟨k, hk⟩ := (polygonPoint_eq_iff n.succ_ne_zero).1 h
      obtain ⟨v0, v1⟩ := unitParam_mem.1.1 hv
      obtain ⟨w0, w1⟩ := unitParam_mem.1.1 hw
      have h2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ n + 1 by omega)
      rcases lt_trichotomy k 0 with hlt | rfl | hgt
      · have : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
        nlinarith
      · simp at hk
        linarith
      · have : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
        nlinarith
  mapsTo c := fun _ _ => mem_univ _
  existsUnique_open z _ := by
    obtain ⟨s, rfl⟩ : ∃ s, polygonPoint (n + 1) s = z := by
      obtain ⟨a, rfl⟩ := Circle.exp_surjective z
      refine ⟨a * ((n + 1 : ℕ) : ℝ) / (2 * π), congrArg Circle.exp ?_⟩
      field_simp
    obtain ⟨j, t, ht, k, hk⟩ := exists_nodeRep_add (n := n) s
    obtain ⟨-, e, he⟩ := nodeRep_mem j
    have hs : polygonPoint (n + 1) s = polygonPoint (n + 1) ((j : ℕ) + t) := by
      refine (polygonPoint_eq_iff n.succ_ne_zero).2 ⟨k + e, ?_⟩
      rw [he] at hk
      push_cast at hk ⊢
      linear_combination hk
    have huniq : ∀ (y : Fin (n + 1)) (u : ℝ), u ∈ Ico (0 : ℝ) 1 →
        polygonPoint (n + 1) s = polygonPoint (n + 1) ((y : ℕ) + u) → y = j ∧ u = t := by
      intro y u hu h
      obtain ⟨k', hk'⟩ := (polygonPoint_eq_iff n.succ_ne_zero).1 (h.symm.trans hs)
      obtain ⟨-, e', he'⟩ := nodeRep_mem y
      refine eq_of_nodeRep_add hu ht (k := k' + e' - e) ?_
      rw [he, he']
      push_cast at hk' ⊢
      linear_combination hk'
    rcases eq_or_lt_of_le ht.1 with rfl | htpos
    · refine ⟨.inl j, ?_, fun c hc => ?_⟩
      · beta_reduce
        rw [image_polygonNode, mem_singleton_iff, hs, add_zero]
      · rcases c with y | y
        · rw [image_polygonNode, mem_singleton_iff] at hc
          rw [(huniq y 0 (left_mem_Ico.2 one_pos) (by rw [add_zero]; exact hc)).1]
        · rw [image_polygonEdge] at hc
          obtain ⟨u, hu, hu'⟩ := hc
          exact absurd (huniq y u (Ioo_subset_Ico_self hu) hu'.symm).2 hu.1.ne'
    · refine ⟨.inr j, ?_, fun c hc => ?_⟩
      · beta_reduce
        rw [image_polygonEdge]
        exact ⟨t, ⟨htpos, ht.2⟩, hs.symm⟩
      · rcases c with y | y
        · rw [image_polygonNode, mem_singleton_iff] at hc
          exact absurd (huniq y 0 (left_mem_Ico.2 one_pos) (by rw [add_zero]; exact hc)).2
            htpos.ne
        · rw [image_polygonEdge] at hc
          obtain ⟨u, hu, hu'⟩ := hc
          rw [(huniq y u (Ioo_subset_Ico_self hu) hu'.symm).1]
  exists_of_mem_sphere c v hv := by
    rcases c with y | y
    · rw [mem_sphere_zero_iff_norm, Subsingleton.elim v 0, norm_zero] at hv
      exact absurd hv zero_ne_one
    · obtain ⟨x, hx⟩ : ∃ x : ℤ, polygonCellMap (.inr y) v = polygonPoint (n + 1) x := by
        rcases unitParam_mem.2.2.1 hv with h | h
        · exact ⟨(y : ℕ), by simp [polygonCellMap, h]⟩
        · exact ⟨(y : ℕ) + 1, by simp [polygonCellMap, h]⟩
      obtain ⟨j, k, hk⟩ := exists_nodeRep_int (n := n) x
      obtain ⟨-, e, he⟩ := nodeRep_mem j
      have hj : polygonCellMap (.inr y) v = polygonPoint (n + 1) (j : ℕ) := by
        rw [hx]
        refine (polygonPoint_eq_iff n.succ_ne_zero).2 ⟨k + e, ?_⟩
        rw [he] at hk
        push_cast at hk ⊢
        linear_combination hk
      refine ⟨.inl j, one_pos, ?_, ?_⟩ <;> rw [image_polygonNode]
      · exact hj
      · exact singleton_subset_iff.2 ⟨v, hv, hj⟩

end Manifold3.SeifertBlocks
