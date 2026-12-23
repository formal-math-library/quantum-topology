import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Complex.Norm
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# A cell cut out of the plane by nearly straight lines

A finite family of functions that differ by small Lipschitz terms from the affine functions of
perpendicular bisectors between `0` and separated sites cuts out a cell around `0`. Each side of
this cell is connected, at each corner exactly one side starts and exactly one ends, and the sides
form one closed chain.
-/

noncomputable section

open Set Filter Topology

namespace Canon.SurfaceCells

/-- The signed area spanned by two vectors of the plane. -/
def cross (u w : ℂ) : ℝ := u.re * w.im - u.im * w.re

/-- The scalar product of two vectors of the plane. -/
def dot (u w : ℂ) : ℝ := u.re * w.re + u.im * w.im

lemma cross_comm (u w : ℂ) : cross w u = -cross u w := by simp [cross]; ring

lemma cross_sub (u a b : ℂ) : cross u (a - b) = cross u a - cross u b := by simp [cross]; ring

lemma dot_sub (u a b : ℂ) : dot u (a - b) = dot u a - dot u b := by simp [dot]; ring

lemma dot_smul (u a : ℂ) (s : ℝ) : dot u (s • a) = s * dot u a := by simp [dot]; ring

lemma dot_mul_dot_add (v w u : ℂ) :
    ‖v‖ ^ 2 * dot w u = dot v w * dot v u + cross v w * cross v u := by
  simp [dot, cross, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

lemma dot_sq_add_cross_sq (v u : ℂ) : dot v u ^ 2 + cross v u ^ 2 = ‖v‖ ^ 2 * ‖u‖ ^ 2 := by
  simp [dot, cross, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

lemma abs_cross_le (v u : ℂ) : |cross v u| ≤ ‖v‖ * ‖u‖ :=
  abs_le_of_sq_le_sq (by nlinarith [dot_sq_add_cross_sq v u]) (by positivity)

lemma abs_dot_le (v u : ℂ) : |dot v u| ≤ ‖v‖ * ‖u‖ :=
  abs_le_of_sq_le_sq (by nlinarith [dot_sq_add_cross_sq v u]) (by positivity)

lemma norm_sub_sq_eq (v w : ℂ) : ‖v - w‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2 - 2 * dot v w := by
  simp [dot, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

/-- Nearly straight constraints round the origin: site vectors that are neither short, long nor
close to each other, with small Lipschitz error terms, so that the cell is small. -/
structure NearVoronoi (ι : Type*) where
  /-- The vector from the origin to a site. -/
  v : ι → ℂ
  /-- The error term of a constraint. -/
  e : ι → ℂ → ℝ
  norm_ge : ∀ i, 9 / 10 ≤ ‖v i‖
  norm_le : ∀ i, ‖v i‖ ≤ 5
  sep : ∀ i j, i ≠ j → 9 / 10 ≤ ‖v i - v j‖
  err : ∀ i u, ‖u‖ ≤ 3 → |e i u| ≤ 1 / 100000
  lip : ∀ i u w, ‖u‖ ≤ 3 → ‖w‖ ≤ 3 → |e i u - e i w| ≤ 1 / 100000 * ‖u - w‖
  bounded : ∀ u, ‖u‖ ≤ 2 → (∀ i, dot (v i) u - ‖v i‖ ^ 2 / 2 + e i u ≤ 0) → ‖u‖ < 5 / 4

namespace NearVoronoi

variable {ι : Type*} (N : NearVoronoi ι) {i j : ι} {p q u w : ℂ}

/-- The constraint of a site: positive on the far side of the bisector. -/
def val (i : ι) (u : ℂ) : ℝ := dot (N.v i) u - ‖N.v i‖ ^ 2 / 2 + N.e i u

/-- The cell of the origin. -/
def cell : Set ℂ := {u | ‖u‖ ≤ 2 ∧ ∀ i, N.val i u ≤ 0}

/-- The side of the cell on the bisector of a site. -/
def edge (i : ι) : Set ℂ := {u | u ∈ N.cell ∧ N.val i u = 0}

/-- A site has a side of positive length. -/
def IsSide (i : ι) : Prop := ∃ u ∈ N.edge i, ∃ w ∈ N.edge i, u ≠ w

/-- The side of the site `i` starts at `p`, in the counterclockwise sense about the origin. -/
def IsStart (i : ι) (p : ℂ) : Prop :=
  p ∈ N.edge i ∧ (∃ w ∈ N.edge i, cross (N.v i) p < cross (N.v i) w) ∧
    ∀ w ∈ N.edge i, cross (N.v i) p ≤ cross (N.v i) w

/-- The side of the site `i` ends at `p`. -/
def IsStop (i : ι) (p : ℂ) : Prop :=
  p ∈ N.edge i ∧ (∃ w ∈ N.edge i, cross (N.v i) w < cross (N.v i) p) ∧
    ∀ w ∈ N.edge i, cross (N.v i) w ≤ cross (N.v i) p

lemma norm_lt_of_mem_cell (h : u ∈ N.cell) : ‖u‖ < 5 / 4 := N.bounded u h.1 h.2

lemma norm_le_three_of_mem_cell (h : u ∈ N.cell) : ‖u‖ ≤ 3 := h.1.trans (by norm_num)

lemma continuousOn_val (i : ι) : ContinuousOn (N.val i) {u | ‖u‖ ≤ 3} := by
  have h : ContinuousOn (N.e i) {u | ‖u‖ ≤ 3} :=
    (LipschitzOnWith.of_dist_le_mul (K := (1 / 100000 : NNReal)) fun u hu w hw => by
      simpa [dist_eq_norm, Real.norm_eq_abs] using N.lip i u w hu hw).continuousOn
  exact (((Complex.continuous_re.const_mul _).add
    (Complex.continuous_im.const_mul _)).continuousOn.sub continuousOn_const).add h

lemma val_zero_neg (i : ι) : N.val i 0 < 0 := by
  have h := abs_le.1 (N.err i 0 (by simp))
  have : dot (N.v i) 0 = 0 := by simp [dot]
  rw [val, this]
  nlinarith [N.norm_ge i]

lemma isClosed_cell : IsClosed N.cell := by
  have h3 : IsClosed {u : ℂ | ‖u‖ ≤ 2} := isClosed_le continuous_norm continuous_const
  have : N.cell = {u : ℂ | ‖u‖ ≤ 2} ∩ ⋂ i, ({u : ℂ | ‖u‖ ≤ 2} ∩ N.val i ⁻¹' Iic 0) := by
    ext u
    simp +contextual [cell]
  rw [this]
  exact h3.inter (isClosed_iInter fun i => ((N.continuousOn_val i).mono fun u (hu : ‖u‖ ≤ 2) =>
    hu.trans (by norm_num)).preimage_isClosed_of_isClosed h3 isClosed_Iic)

/-- A ray from the origin meets each bisector at most once, and then leaves. -/
lemma val_smul_neg (hu : ‖u‖ ≤ 3) (h : N.val i u ≤ 0) {s : ℝ} (hs0 : 0 ≤ s) (hs : s < 1) :
    N.val i (s • u) < 0 := by
  by_contra hc
  push Not at hc
  have hsu : ‖s • u‖ ≤ 3 := by
    rw [norm_smul, Real.norm_of_nonneg hs0]
    nlinarith [norm_nonneg u]
  have hd := abs_le.1 (N.lip i u (s • u) hu hsu)
  have he := abs_le.1 (N.err i (s • u) hsu)
  have hn : ‖u - s • u‖ = (1 - s) * ‖u‖ := by
    rw [show u - s • u = (1 - s) • u by rw [sub_smul, one_smul], norm_smul,
      Real.norm_of_nonneg (by linarith)]
  rw [hn] at hd
  simp only [val, dot_smul] at h hc
  have hA : (81 : ℝ) / 200 - 1 / 100000 ≤ s * dot (N.v i) u := by nlinarith [N.norm_ge i]
  have hpos : 2 / 5 ≤ dot (N.v i) u := by nlinarith
  nlinarith [norm_nonneg u]

/-- The bisectors of two sites that meet near the origin are transverse. -/
lemma abs_cross_ge (hij : i ≠ j) (hu : ‖u‖ ≤ 3) (hi : N.val i u = 0) (hj : N.val j u = 0) :
    1 / 100 ≤ |cross (N.v i) (N.v j)| := by
  by_contra hc
  push Not at hc
  have ei := abs_le.1 (N.err i u hu)
  have ej := abs_le.1 (N.err j u hu)
  have hl := abs_le.1 (abs_dot_le (N.v i) (N.v j))
  have hA : ‖N.v i‖ ^ 2 ≤ 25 := by nlinarith [N.norm_le i, norm_nonneg (N.v i)]
  have hB : ‖N.v j‖ ^ 2 ≤ 25 := by nlinarith [N.norm_le j, norm_nonneg (N.v j)]
  have hA' : 81 / 100 ≤ ‖N.v i‖ ^ 2 := by nlinarith [N.norm_ge i]
  have hB' : 81 / 100 ≤ ‖N.v j‖ ^ 2 := by nlinarith [N.norm_ge j]
  have hl' : |dot (N.v i) (N.v j)| ≤ 25 :=
    (abs_dot_le _ _).trans
      ((mul_le_mul (N.norm_le i) (N.norm_le j) (norm_nonneg _) (by norm_num)).trans (by norm_num))
  have key : ∀ a b : ι, N.val a u = 0 → N.val b u = 0 → |cross (N.v a) (N.v b)| < 1 / 100 →
      |dot (N.v a) (N.v b)| ≤ 25 →
      ‖N.v a‖ ^ 2 * (‖N.v b‖ ^ 2 - dot (N.v a) (N.v b)) < 32 / 100 := by
    intro a b ha hb hab hdot
    have hid := dot_mul_dot_add (N.v a) (N.v b) u
    simp only [val] at ha hb
    have ea := N.err a u hu
    have eb := N.err b u hu
    have hx : |cross (N.v a) u| ≤ 15 :=
      (abs_cross_le _ _).trans (by nlinarith [N.norm_le a, norm_nonneg (N.v a), norm_nonneg u])
    have h1 : |cross (N.v a) (N.v b) * cross (N.v a) u| ≤ 15 / 100 := by
      rw [abs_mul]; nlinarith [abs_nonneg (cross (N.v a) (N.v b)), abs_nonneg (cross (N.v a) u)]
    have h2 : |dot (N.v a) (N.v b) * N.e a u| ≤ 25 / 100000 := by
      rw [abs_mul]; nlinarith [abs_nonneg (dot (N.v a) (N.v b)), abs_nonneg (N.e a u)]
    have h3 : |‖N.v a‖ ^ 2 * N.e b u| ≤ 25 / 100000 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      nlinarith [abs_nonneg (N.e b u), N.norm_le a, norm_nonneg (N.v a)]
    rw [show dot (N.v b) u = ‖N.v b‖ ^ 2 / 2 - N.e b u by linarith,
      show dot (N.v a) u = ‖N.v a‖ ^ 2 / 2 - N.e a u by linarith] at hid
    nlinarith [(abs_le.1 h1).2, (abs_le.1 h2).1, (abs_le.1 h3).2]
  have h₁ := key i j hi hj hc hl'
  have hsym : dot (N.v j) (N.v i) = dot (N.v i) (N.v j) := by simp [dot]; ring
  have h₂ := key j i hj hi (by rw [cross_comm, abs_neg]; exact hc) (hsym ▸ hl')
  rw [hsym] at h₂
  have hs := norm_sub_sq_eq (N.v i) (N.v j)
  have hsep : 81 / 100 ≤ ‖N.v i - N.v j‖ ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num) (N.sep i j hij) 2
    norm_num at this
    exact this
  rw [hs] at hsep
  clear hs hl hc hl' ei ej
  generalize ‖N.v i‖ ^ 2 = a, ‖N.v j‖ ^ 2 = b, dot (N.v i) (N.v j) = l at *
  have small : ∀ c x : ℝ, 81 / 100 ≤ c → c * x < 32 / 100 → x < 32 / 81 := fun c x hc h => by
    by_contra hx
    push Not at hx
    nlinarith [mul_le_mul hc hx (by norm_num) (by linarith)]
  linarith [small a _ hA' h₁, small b _ hB' h₂]

/-- Along a bisector, displacement is almost perpendicular to its site vector. -/
lemma dot_sub_le (hu : ‖u‖ ≤ 3) (hw : ‖w‖ ≤ 3) (hiu : N.val i u = 0) (hiw : N.val i w = 0) :
    |dot (N.v i) (w - u)| ≤ 1 / 100000 * ‖w - u‖ := by
  have h := N.lip i w u hw hu
  simp only [val] at hiu hiw
  rwa [show dot (N.v i) (w - u) = -(N.e i w - N.e i u) by rw [dot_sub]; linarith, abs_neg]

/-- Along a bisector the signed area coordinate moves at least as fast as the point. -/
lemma norm_sub_le_cross (hu : ‖u‖ ≤ 3) (hw : ‖w‖ ≤ 3) (hiu : N.val i u = 0)
    (hiw : N.val i w = 0) : 4 / 5 * ‖w - u‖ ≤ |cross (N.v i) w - cross (N.v i) u| := by
  have h := N.dot_sub_le hu hw hiu hiw
  rw [← cross_sub]
  refine abs_le_of_sq_le_sq ?_ (abs_nonneg _) |> fun h' => (le_abs_self _).trans h'
  have hsq : dot (N.v i) (w - u) ^ 2 ≤ (1 / 100000 * ‖w - u‖) ^ 2 :=
    sq_le_sq' (by linarith [neg_abs_le (dot (N.v i) (w - u))]) ((le_abs_self _).trans h)
  rw [sq_abs]
  nlinarith [dot_sq_add_cross_sq (N.v i) (w - u),
    mul_le_mul_of_nonneg_right (show (81 : ℝ) / 100 ≤ ‖N.v i‖ ^ 2 by nlinarith [N.norm_ge i])
      (sq_nonneg ‖w - u‖)]

lemma eq_of_cross_eq (hu : ‖u‖ ≤ 3) (hw : ‖w‖ ≤ 3) (hiu : N.val i u = 0) (hiw : N.val i w = 0)
    (h : cross (N.v i) u = cross (N.v i) w) : u = w := by
  have := N.norm_sub_le_cross hu hw hiu hiw
  rw [h, sub_self, abs_zero] at this
  exact (sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith))).symm

/-- Along the bisector of `i` the constraint of a transverse site changes with the sign of the
area of the two site vectors. -/
lemma val_sub_mul_cross_pos (hu : ‖u‖ ≤ 3) (hw : ‖w‖ ≤ 3) (hiu : N.val i u = 0)
    (hiw : N.val i w = 0) (hc : 1 / 100 ≤ |cross (N.v i) (N.v j)|)
    (hx : cross (N.v i) u < cross (N.v i) w) :
    0 < (N.val j w - N.val j u) * cross (N.v i) (N.v j) := by
  have hd := N.dot_sub_le hu hw hiu hiw
  have hn := N.norm_sub_le_cross hu hw hiu hiw
  rw [abs_of_pos (sub_pos.2 hx)] at hn
  have hid := dot_mul_dot_add (N.v i) (N.v j) (w - u)
  have hX : cross (N.v i) (w - u) = cross (N.v i) w - cross (N.v i) u := cross_sub ..
  have hl : |dot (N.v i) (N.v j)| ≤ 25 :=
    (abs_dot_le _ _).trans
      ((mul_le_mul (N.norm_le i) (N.norm_le j) (norm_nonneg _) (by norm_num)).trans (by norm_num))
  set n := ‖w - u‖
  set c := cross (N.v i) (N.v j)
  have hn0 : 0 < n := norm_pos_iff.2 (sub_ne_zero.2 fun h => hx.ne (by rw [h]))
  have h1 : |dot (N.v i) (N.v j) * dot (N.v i) (w - u)| ≤ 25 * (1 / 100000 * n) := by
    rw [abs_mul]; exact mul_le_mul hl hd (abs_nonneg _) (by norm_num)
  have h2 : |‖N.v i‖ ^ 2 * (N.e j w - N.e j u)| ≤ 25 * (1 / 100000 * n) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul (by nlinarith [N.norm_le i, norm_nonneg (N.v i)]) (N.lip j w u hw hu)
      (abs_nonneg _) (by norm_num)
  have hval : ‖N.v i‖ ^ 2 * (N.val j w - N.val j u) =
      c * (cross (N.v i) w - cross (N.v i) u) +
        (dot (N.v i) (N.v j) * dot (N.v i) (w - u) + ‖N.v i‖ ^ 2 * (N.e j w - N.e j u)) := by
    rw [← hX]
    simp only [val, dot_sub] at hid ⊢
    linear_combination hid
  have hA : 0 < ‖N.v i‖ ^ 2 := by nlinarith [N.norm_ge i]
  have h3 := (abs_add_le (dot (N.v i) (N.v j) * dot (N.v i) (w - u))
    (‖N.v i‖ ^ 2 * (N.e j w - N.e j u))).trans (add_le_add h1 h2)
  generalize dot (N.v i) (N.v j) * dot (N.v i) (w - u) + ‖N.v i‖ ^ 2 * (N.e j w - N.e j u) = r
    at hval h3
  have hX0 : 0 < cross (N.v i) w - cross (N.v i) u := sub_pos.2 hx
  have hc0 : 0 < |c| := lt_of_lt_of_le (by norm_num) hc
  have h6 : |r| < |c| * (cross (N.v i) w - cross (N.v i) u) := by
    have : (1 / 100 : ℝ) * (4 / 5 * n) ≤ |c| * (cross (N.v i) w - cross (N.v i) u) :=
      mul_le_mul hc hn (by positivity) hc0.le
    linarith
  have h7 : |c * r| < |c| * (|c| * (cross (N.v i) w - cross (N.v i) u)) := by
    rw [abs_mul]; exact mul_lt_mul_of_pos_left h6 hc0
  rw [← mul_assoc, abs_mul_abs_self] at h7
  have h5 : 0 < ‖N.v i‖ ^ 2 * ((N.val j w - N.val j u) * c) := by
    rw [← mul_assoc, hval]
    have h8 := (abs_lt.1 h7).1
    nlinarith [h8]
  exact pos_of_mul_pos_right h5 hA.le

/-- A constraint cannot vanish at two points of another bisector. -/
lemma eq_of_two_zeros (hij : i ≠ j) (hu : ‖u‖ ≤ 3) (hw : ‖w‖ ≤ 3) (hiu : N.val i u = 0)
    (hiw : N.val i w = 0) (hju : N.val j u = 0) (hjw : N.val j w = 0) : u = w := by
  have hc := N.abs_cross_ge hij hu hiu hju
  rcases lt_trichotomy (cross (N.v i) u) (cross (N.v i) w) with h | h | h
  · simpa [hju, hjw] using N.val_sub_mul_cross_pos hu hw hiu hiw hc h
  · exact N.eq_of_cross_eq hu hw hiu hiw h
  · simpa [hju, hjw] using N.val_sub_mul_cross_pos hw hu hiw hiu hc h

/-- The bisector of a site has a point at each coordinate near the origin. -/
lemma exists_on_bisector (i : ι) {x : ℝ} (hx : |x| ≤ 13 / 10 * ‖N.v i‖) :
    ∃ u, ‖u‖ ≤ 3 ∧ N.val i u = 0 ∧ cross (N.v i) u = x := by
  set A := ‖N.v i‖ ^ 2 with hAdef
  have hv := N.norm_ge i
  have hA : 81 / 100 ≤ A := by nlinarith
  let g : ℝ → ℂ := fun t => (⟨t, x / A⟩ : ℂ) * N.v i
  have hgn : ∀ t ∈ Icc (49 / 100 : ℝ) (51 / 100), ‖g t‖ ≤ 3 := fun t ht => by
    have h1 : ‖g t‖ ^ 2 = (t ^ 2 + (x / A) ^ 2) * A := by
      simp only [g, norm_mul, mul_pow, hAdef, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    have h2 : (x / A) ^ 2 * A ≤ 169 / 100 := by
      rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have := mul_self_le_mul_self (abs_nonneg x) hx
      rw [abs_mul_abs_self] at this
      nlinarith
    have h3 : t ^ 2 * A ≤ (51 / 100) ^ 2 * 25 :=
      mul_le_mul (by nlinarith [ht.1, ht.2]) (by nlinarith [N.norm_le i]) (by positivity)
        (by norm_num)
    nlinarith [norm_nonneg (g t)]
  have hdot : ∀ t, dot (N.v i) (g t) = t * A := fun t => by
    simp [g, dot, hAdef, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hcont : ContinuousOn (fun t => N.val i (g t)) (Icc (49 / 100 : ℝ) (51 / 100)) :=
    (N.continuousOn_val i).comp (Continuous.continuousOn (by
      simp only [g]
      exact (Complex.equivRealProdCLM.symm.continuous.comp
        (continuous_id.prodMk continuous_const)).mul continuous_const)) hgn
  have ha := abs_le.1 (N.err i _ (hgn (49 / 100) ⟨le_rfl, by norm_num⟩))
  have hb := abs_le.1 (N.err i _ (hgn (51 / 100) ⟨by norm_num, le_rfl⟩))
  obtain ⟨t, ht, h0⟩ := intermediate_value_Icc (by norm_num) hcont
    (show (0 : ℝ) ∈ Icc _ _ from ⟨by simp only [val, hdot, ← hAdef]; nlinarith,
      by simp only [val, hdot, ← hAdef]; nlinarith⟩)
  refine ⟨g t, hgn t ht, h0, ?_⟩
  have : cross (N.v i) (g t) = x / A * A := by
    simp [g, cross, hAdef, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [this, div_mul_cancel₀ _ (by positivity)]

/-- The point with a given coordinate on the bisector of a site. -/
def onBisector (i : ι) (x : ℝ) : ℂ :=
  if h : |x| ≤ 13 / 10 * ‖N.v i‖ then (N.exists_on_bisector i h).choose else 0

lemma onBisector_spec {x : ℝ} (h : |x| ≤ 13 / 10 * ‖N.v i‖) :
    ‖N.onBisector i x‖ ≤ 3 ∧ N.val i (N.onBisector i x) = 0 ∧
      cross (N.v i) (N.onBisector i x) = x := by
  rw [onBisector, dif_pos h]
  exact (N.exists_on_bisector i h).choose_spec

lemma continuousOn_onBisector (i : ι) :
    ContinuousOn (N.onBisector i) {x | |x| ≤ 13 / 10 * ‖N.v i‖} := by
  refine (LipschitzOnWith.of_dist_le_mul (K := 5 / 4) fun x hx y hy => ?_).continuousOn
  obtain ⟨hxn, hxi, hxc⟩ := N.onBisector_spec (i := i) hx
  obtain ⟨hyn, hyi, hyc⟩ := N.onBisector_spec (i := i) hy
  have := N.norm_sub_le_cross hyn hxn hyi hxi
  rw [hxc, hyc] at this
  rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs]
  push_cast
  linarith

lemma abs_cross_le_of_mem_cell (hu : u ∈ N.cell) :
    |cross (N.v i) u| ≤ 5 / 4 * ‖N.v i‖ :=
  (abs_cross_le _ _).trans (by nlinarith [N.norm_lt_of_mem_cell hu, N.norm_ge i])

lemma onBisector_cross (hu : u ∈ N.edge i) :
    N.onBisector i (cross (N.v i) u) = u := by
  have h : |cross (N.v i) u| ≤ 13 / 10 * ‖N.v i‖ :=
    (N.abs_cross_le_of_mem_cell hu.1).trans (by nlinarith [N.norm_ge i])
  obtain ⟨h1, h2, h3⟩ := N.onBisector_spec h
  exact N.eq_of_cross_eq h1 (N.norm_le_three_of_mem_cell hu.1) h2 hu.2 h3

/-- Between two points of a side the other constraints are negative and the point is in the
cell. -/
lemma edge_between (hu : u ∈ N.edge i) (hw : w ∈ N.edge i) {x : ℝ}
    (h1 : cross (N.v i) u < x) (h2 : x < cross (N.v i) w) :
    N.onBisector i x ∈ N.edge i ∧ cross (N.v i) (N.onBisector i x) = x ∧
      ∀ j, j ≠ i → N.val j (N.onBisector i x) < 0 := by
  have hu' := abs_le.1 (N.abs_cross_le_of_mem_cell (i := i) hu.1)
  have hw' := abs_le.1 (N.abs_cross_le_of_mem_cell (i := i) hw.1)
  have hsub : Icc (cross (N.v i) u) (cross (N.v i) w) ⊆ {x | |x| ≤ 13 / 10 * ‖N.v i‖} :=
    fun y hy => show |y| ≤ _ from
      abs_le.2 ⟨by nlinarith [hy.1, N.norm_ge i], by nlinarith [hy.2, N.norm_ge i]⟩
  obtain ⟨hpn, hpi, hpc⟩ := N.onBisector_spec (hsub ⟨h1.le, h2.le⟩)
  set p := N.onBisector i x
  have hneg : ∀ j, j ≠ i → N.val j p < 0 := by
    intro j hj
    by_contra hcon
    push Not at hcon
    have hg : ContinuousOn (fun y => N.val j (N.onBisector i y))
        (Icc (cross (N.v i) u) (cross (N.v i) w)) :=
      (N.continuousOn_val j).comp ((N.continuousOn_onBisector i).mono hsub)
        fun y hy => (N.onBisector_spec (hsub hy)).1
    obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc h1.le
      (hg.mono (Icc_subset_Icc le_rfl h2.le))
      (show (0 : ℝ) ∈ Icc _ _ from ⟨by rw [N.onBisector_cross hu]; exact hu.1.2 j, hcon⟩)
    obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' h2.le
      (hg.mono (Icc_subset_Icc h1.le le_rfl))
      (show (0 : ℝ) ∈ Icc _ _ from ⟨by rw [N.onBisector_cross hw]; exact hw.1.2 j, hcon⟩)
    simp only at hy0 hz0
    obtain ⟨hyn, hyi, hyc⟩ := N.onBisector_spec (hsub (Icc_subset_Icc le_rfl h2.le hy))
    obtain ⟨hzn, hzi, hzc⟩ := N.onBisector_spec (hsub (Icc_subset_Icc h1.le le_rfl hz))
    have heq := congrArg (cross (N.v i)) (N.eq_of_two_zeros hj.symm hyn hzn hyi hzi hy0 hz0)
    rw [hyc, hzc] at heq
    have hyx : y = x := le_antisymm hy.2 (heq ▸ hz.1)
    rw [hyx] at hy0
    have hc := N.abs_cross_ge hj.symm hpn hpi hy0
    have k1 := N.val_sub_mul_cross_pos (N.norm_le_three_of_mem_cell hu.1) hpn hu.2 hpi hc
      (hpc.symm ▸ h1)
    have k2 := N.val_sub_mul_cross_pos hpn (N.norm_le_three_of_mem_cell hw.1) hpi hw.2 hc
      (hpc.symm ▸ h2)
    rw [show N.val j p = 0 from hy0] at k1 k2
    rcases le_or_gt 0 (cross (N.v i) (N.v j)) with hs | hs
    · nlinarith [hw.1.2 j]
    · nlinarith [hu.1.2 j]
  have hnorm : ‖p‖ ≤ 2 := by
    have hA : 81 / 100 ≤ ‖N.v i‖ ^ 2 := by nlinarith [N.norm_ge i]
    have hx : x ^ 2 ≤ (5 / 4 * ‖N.v i‖) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have hd := abs_le.1 (N.dot_sub_le (N.norm_le_three_of_mem_cell hu.1) hpn hu.2 hpi)
    have hn : ‖p - u‖ ≤ 6 :=
      (norm_sub_le _ _).trans (by linarith [N.norm_le_three_of_mem_cell hu.1])
    have hdu := abs_le.1 (abs_dot_le (N.v i) u)
    have hul := N.norm_lt_of_mem_cell hu.1
    rw [dot_sub] at hd
    have hbound : |dot (N.v i) p| ≤ 13 / 10 * ‖N.v i‖ :=
      abs_le.2 ⟨by nlinarith [N.norm_ge i], by nlinarith [N.norm_ge i]⟩
    have := dot_sq_add_cross_sq (N.v i) p
    rw [hpc] at this
    have h4 : ‖p‖ ^ 2 * ‖N.v i‖ ^ 2 ≤ (2 : ℝ) ^ 2 * ‖N.v i‖ ^ 2 := by
      nlinarith [sq_abs (dot (N.v i) p), mul_self_le_mul_self (abs_nonneg _) hbound]
    exact pow_le_pow_iff_left₀ (norm_nonneg p) (by norm_num) two_ne_zero |>.1
      (le_of_mul_le_mul_right h4 (by linarith))
  refine ⟨⟨⟨hnorm, fun j => ?_⟩, hpi⟩, hpc, hneg⟩
  rcases eq_or_ne j i with rfl | hj
  · exact hpi.le
  · exact (hneg j hj).le

/-- A side is connected. -/
lemma isPreconnected_edge (i : ι) : IsPreconnected (N.edge i) := by
  rcases (N.edge i).eq_empty_or_nonempty with h | ⟨u₀, hu₀⟩
  · rw [h]; exact isPreconnected_empty
  have hI : OrdConnected (cross (N.v i) '' N.edge i) := by
    refine ⟨?_⟩
    rintro _ ⟨u, hu, rfl⟩ _ ⟨w, hw, rfl⟩ x ⟨h1, h2⟩
    rcases h1.eq_or_lt with rfl | h1
    · exact mem_image_of_mem _ hu
    rcases h2.eq_or_lt with rfl | h2
    · exact mem_image_of_mem _ hw
    obtain ⟨hp, hpc, -⟩ := N.edge_between hu hw h1 h2
    exact ⟨_, hp, hpc⟩
  have himg : N.edge i = N.onBisector i '' (cross (N.v i) '' N.edge i) := by
    rw [image_image]
    exact (image_congr fun u hu => N.onBisector_cross hu).trans (image_id' _) |>.symm
  rw [himg]
  refine hI.isPreconnected.image _ ((N.continuousOn_onBisector i).mono ?_)
  rintro _ ⟨u, hu, rfl⟩
  exact (N.abs_cross_le_of_mem_cell hu.1).trans (by nlinarith [N.norm_ge i])

/-- A side has a start and a stop. -/
lemma exists_start [Finite ι] (h : N.IsSide i) : ∃! p, N.IsStart i p := by
  obtain ⟨u, hu, w, hw, huw⟩ := h
  have hc : IsCompact (N.edge i) := by
    refine Metric.isCompact_of_isClosed_isBounded ?_
      ((Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 2)).subset
        fun x hx => mem_closedBall_zero_iff.2 hx.1.1)
    exact ((N.continuousOn_val i).mono fun x hx => N.norm_le_three_of_mem_cell hx)
      |>.preimage_isClosed_of_isClosed N.isClosed_cell isClosed_singleton
  have hcont : Continuous (cross (N.v i)) :=
    (Complex.continuous_im.const_mul _).sub (Complex.continuous_re.const_mul _)
  obtain ⟨p, hp, hmin⟩ := hc.exists_isMinOn ⟨u, hu⟩ hcont.continuousOn
  have hne : ∀ q ∈ N.edge i, q ≠ p → cross (N.v i) p < cross (N.v i) q := fun q hq hqp =>
    (isMinOn_iff.1 hmin q hq).lt_of_ne fun he => hqp (N.eq_of_cross_eq
      (N.norm_le_three_of_mem_cell hq.1) (N.norm_le_three_of_mem_cell hp.1) hq.2 hp.2 he.symm)
  refine ⟨p, ⟨hp, ?_, fun q hq => isMinOn_iff.1 hmin q hq⟩, fun q hq => ?_⟩
  · rcases eq_or_ne u p with rfl | h
    exacts [⟨w, hw, hne w hw huw.symm⟩, ⟨u, hu, hne u hu h⟩]
  · exact by_contra fun h => absurd (hne q hq.1 h) (not_lt.2 (hq.2.2 p hp))

lemma IsStart.isSide {p : ℂ} (h : N.IsStart i p) : N.IsSide i := by
  obtain ⟨hp, ⟨w, hw, hlt⟩, -⟩ := h
  exact ⟨p, hp, w, hw, fun e => hlt.ne (by rw [e])⟩

lemma cross_lt_onBisector_eventually (hp : p ∈ N.edge i) :
    Tendsto (N.onBisector i) (𝓝 (cross (N.v i) p)) (𝓝 p) := by
  have h := N.abs_cross_le_of_mem_cell (i := i) hp.1
  have hn := N.norm_ge i
  have hmem : {x : ℝ | |x| ≤ 13 / 10 * ‖N.v i‖} ∈ 𝓝 (cross (N.v i) p) :=
    mem_of_superset ((isOpen_lt continuous_abs continuous_const).mem_nhds
      (show |cross (N.v i) p| < 13 / 10 * ‖N.v i‖ by nlinarith))
        (ofPred_subset_ofPred.2 fun _ => le_of_lt)
  simpa [N.onBisector_cross hp] using ((N.continuousOn_onBisector i).continuousAt hmem).tendsto

/-- Near a point of the cell, only the constraints that vanish there matter. -/
lemma eventually_mem_cell [Finite ι] (hp : p ∈ N.cell) :
    ∀ᶠ u in 𝓝 p, (∀ j, N.val j p = 0 → N.val j u ≤ 0) → u ∈ N.cell := by
  have h3 : {u : ℂ | ‖u‖ ≤ 3} ∈ 𝓝 p :=
    mem_of_superset ((isOpen_lt continuous_norm continuous_const).mem_nhds
      (show ‖p‖ < 3 by linarith [N.norm_lt_of_mem_cell hp]))
        (ofPred_subset_ofPred.2 fun _ => le_of_lt)
  have hev : ∀ j, ∀ᶠ u in 𝓝 p, N.val j p = 0 ∨ N.val j u < 0 := fun j => by
    rcases (hp.2 j).eq_or_lt with h | h
    · exact Eventually.of_forall fun _ => Or.inl h
    · exact (((N.continuousOn_val j).continuousAt h3).eventually (Iio_mem_nhds h)).mono
        fun _ => Or.inr
  filter_upwards [eventually_all.2 hev, (isOpen_lt continuous_norm continuous_const).mem_nhds
    (show ‖p‖ < 2 by linarith [N.norm_lt_of_mem_cell hp])] with u hu hu2 hz
  exact ⟨le_of_lt hu2, fun j => (hu j).elim (hz j) le_of_lt⟩

/-- Near a point, on its bisector, the coordinate may be moved a little in either direction. -/
lemma eventually_onBisector_mem [Finite ι] (hp : p ∈ N.edge i) :
    ∀ᶠ x in 𝓝 (cross (N.v i) p),
      (∀ j, j ≠ i → N.val j p = 0 → N.val j (N.onBisector i x) ≤ 0) →
        N.onBisector i x ∈ N.edge i ∧ cross (N.v i) (N.onBisector i x) = x := by
  have h := N.abs_cross_le_of_mem_cell (i := i) hp.1
  filter_upwards [(N.cross_lt_onBisector_eventually hp).eventually (N.eventually_mem_cell hp.1),
    (isOpen_lt continuous_abs continuous_const).mem_nhds
      (show |cross (N.v i) p| < 13 / 10 * ‖N.v i‖ by nlinarith [N.norm_ge i])] with x hx hb hz
  obtain ⟨-, h2, h3⟩ := N.onBisector_spec (le_of_lt hb)
  refine ⟨⟨hx fun j hj => ?_, h2⟩, h3⟩
  rcases eq_or_ne j i with rfl | hji
  exacts [h2.le, hz j hji hj]

/-- The start of a side lies on another bisector. -/
lemma IsStart.exists_other [Finite ι] {p : ℂ} (h : N.IsStart i p) :
    ∃ j, j ≠ i ∧ N.val j p = 0 := by
  by_contra hno
  push Not at hno
  obtain ⟨x, hx, hlt⟩ := ((N.eventually_onBisector_mem h.1).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (a := cross (N.v i) p) (s := Iio _)) |>.exists (f := 𝓝[<] cross (N.v i) p)
  obtain ⟨hm, hc⟩ := hx fun j hj hj0 => absurd hj0 (hno j hj)
  exact absurd (hc ▸ h.2.2 _ hm) (not_le.2 hlt)

/-- An interior point of a side lies on no other bisector. -/
lemma start_or_stop_of_mem_two (hp : p ∈ N.edge i) (hj : N.val j p = 0) (hij : i ≠ j)
    (hs : N.IsSide i) : N.IsStart i p ∨ N.IsStop i p := by
  obtain ⟨u, hu, w, hw, huw⟩ := hs
  have hinj : ∀ q ∈ N.edge i, q ≠ p → cross (N.v i) q ≠ cross (N.v i) p := fun q hq hqp he =>
    hqp (N.eq_of_cross_eq (N.norm_le_three_of_mem_cell hq.1) (N.norm_le_three_of_mem_cell hp.1)
      hq.2 hp.2 he)
  have hmid : ∀ a ∈ N.edge i, ∀ b ∈ N.edge i, cross (N.v i) a < cross (N.v i) p →
      cross (N.v i) p < cross (N.v i) b → False := fun a ha b hb h1 h2 => by
    obtain ⟨-, -, hneg⟩ := N.edge_between ha hb h1 h2
    have := hneg j hij.symm
    rw [N.onBisector_cross hp, hj] at this
    exact lt_irrefl _ this
  obtain ⟨q, hq, hqp⟩ : ∃ q ∈ N.edge i, q ≠ p := by
    rcases eq_or_ne u p with rfl | h
    exacts [⟨w, hw, huw.symm⟩, ⟨u, hu, h⟩]
  rcases (hinj q hq hqp).lt_or_gt with h | h
  · exact Or.inr ⟨hp, ⟨q, hq, h⟩, fun b hb => not_lt.1 fun hlt => hmid q hq b hb h hlt⟩
  · exact Or.inl ⟨hp, ⟨q, hq, h⟩, fun a ha => not_lt.1 fun hlt => hmid a ha q hq hlt h⟩

lemma IsStart.cross_neg {p : ℂ} (h : N.IsStart i p) (hji : j ≠ i) (hj : N.val j p = 0) :
    cross (N.v i) (N.v j) < 0 := by
  obtain ⟨hp, ⟨w, hw, hlt⟩, -⟩ := h
  have hp3 := N.norm_le_three_of_mem_cell hp.1
  have k := N.val_sub_mul_cross_pos hp3 (N.norm_le_three_of_mem_cell hw.1) hp.2 hw.2
    (N.abs_cross_ge hji.symm hp3 hp.2 hj) hlt
  rw [hj, sub_zero] at k
  by_contra hc
  push Not at hc
  nlinarith [hw.1.2 j]

/-- At a corner at most one side starts. -/
lemma IsStart.unique {p : ℂ} (hi : N.IsStart i p) (hj : N.IsStart j p) : i = j := by
  by_contra hne
  have h1 := hi.cross_neg (N := N) (Ne.symm hne) hj.1.2
  have h2 := hj.cross_neg (N := N) hne hi.1.2
  rw [cross_comm] at h2
  linarith

/-- At a corner a side starts. -/
lemma exists_isStart [Finite ι] (hp : p ∈ N.cell) (hij : i ≠ j) (hi : N.val i p = 0)
    (hj : N.val j p = 0) : ∃ k, N.IsStart k p := by
  have : Fintype ι := Fintype.ofFinite ι
  classical
  let s := Finset.univ.filter fun k => N.val k p = 0
  have hp3 := N.norm_le_three_of_mem_cell hp
  have hpos : ∀ k, N.val k p = 0 → 0 < dot (N.v k) p := fun k hk => by
    have := abs_le.1 (N.err k p hp3)
    simp only [val] at hk
    nlinarith [N.norm_ge k]
  obtain ⟨k, hk, hmax⟩ := s.exists_max_image (fun k => cross p (N.v k) / dot (N.v k) p)
    ⟨i, by simp [s, hi]⟩
  replace hk : N.val k p = 0 := by simpa [s] using hk
  have hsign : ∀ l, l ≠ k → N.val l p = 0 → cross (N.v k) (N.v l) < 0 := fun l hlk hl => by
    have h := hmax l (by simp [s, hl])
    rw [div_le_div_iff₀ (hpos l hl) (hpos k hk)] at h
    have hid : ‖p‖ ^ 2 * cross (N.v k) (N.v l) =
        dot (N.v k) p * cross p (N.v l) - cross p (N.v k) * dot (N.v l) p := by
      simp [dot, cross, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hc := N.abs_cross_ge hlk.symm hp3 hk hl
    have hp0 : 0 < ‖p‖ ^ 2 := by
      have : p ≠ 0 := fun e => by simpa [e, dot] using hpos k hk
      positivity
    rcases le_abs.1 hc with hc | hc
    · nlinarith
    · linarith
  obtain ⟨l, hlk, hl⟩ : ∃ l, l ≠ k ∧ N.val l p = 0 := by
    rcases eq_or_ne i k with rfl | h
    exacts [⟨j, hij.symm, hj⟩, ⟨i, h, hi⟩]
  have hpk : p ∈ N.edge k := ⟨hp, hk⟩
  obtain ⟨x, ⟨hx, hb⟩, hgt⟩ := (((N.eventually_onBisector_mem hpk).and
    ((isOpen_lt continuous_abs continuous_const).mem_nhds
      (show |cross (N.v k) p| < 13 / 10 * ‖N.v k‖ by
        nlinarith [N.abs_cross_le_of_mem_cell (i := k) hp, N.norm_ge k]))).filter_mono
      nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (a := cross (N.v k) p) (s := Ioi _)) |>.exists
      (f := 𝓝[>] cross (N.v k) p)
  obtain ⟨hn, hki, hkc⟩ := N.onBisector_spec (le_of_lt (α := ℝ) hb)
  have hdec : ∀ m, m ≠ k → N.val m p = 0 → N.val m (N.onBisector k x) < 0 := fun m hmk hm => by
    have := N.val_sub_mul_cross_pos hp3 hn hk hki (N.abs_cross_ge hmk.symm hp3 hk hm)
      (by rw [hkc]; exact hgt)
    rw [hm, sub_zero] at this
    nlinarith [hsign m hmk hm]
  obtain ⟨hm, hc⟩ := hx fun m hmk hm => (hdec m hmk hm).le
  refine ⟨k, hpk, ⟨_, hm, hc.symm ▸ hgt⟩, fun w hw => not_lt.1 fun hlt => ?_⟩
  have := N.val_sub_mul_cross_pos (N.norm_le_three_of_mem_cell hw.1) hp3 hw.2 hk
    (N.abs_cross_ge hlk.symm hp3 hk hl) hlt
  rw [hl] at this
  nlinarith [hsign l hlk hl, hw.1.2 l]

section Mirror

open ComplexConjugate

/-- The mirror image of the constraints. -/
def mirror : NearVoronoi ι where
  v i := conj (N.v i)
  e i u := N.e i (conj u)
  norm_ge i := by simpa using N.norm_ge i
  norm_le i := by simpa using N.norm_le i
  sep i j h := by simpa [← map_sub] using N.sep i j h
  err i u h := N.err i _ (by simpa using h)
  lip i u w hu hw := by
    simpa [← map_sub] using N.lip i (conj u) (conj w) (by simpa using hu) (by simpa using hw)
  bounded u hu h := by
    have := N.bounded (conj u) (by simpa using hu) fun i => by
      simpa [dot] using h i
    simpa using this

lemma mirror_val (i : ι) (u : ℂ) : N.mirror.val i u = N.val i (conj u) := by
  simp [val, mirror, dot]

lemma mirror_cross (i : ι) (u : ℂ) : cross (N.mirror.v i) u = -cross (N.v i) (conj u) := by
  simp [mirror, cross]; ring

lemma mem_mirror_edge {i : ι} {u : ℂ} : u ∈ N.mirror.edge i ↔ conj u ∈ N.edge i := by
  simp [edge, cell, mirror_val]

lemma mirror_isStart {i : ι} {p : ℂ} : N.mirror.IsStart i (conj p) ↔ N.IsStop i p := by
  simp only [IsStart, IsStop, mem_mirror_edge, Complex.conj_conj, mirror_cross]
  refine and_congr_right fun _ => and_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rintro ⟨w, hw, h⟩; exact ⟨conj w, hw, by linarith⟩
  · rintro ⟨w, hw, h⟩
    exact ⟨conj w, by simpa using hw, by simpa using h⟩
  · intro h w hw; simpa using h (conj w) (by simpa using hw)
  · intro h w hw; linarith [h (conj w) hw]

/-- A side has exactly one stop. -/
lemma exists_stop [Finite ι] (h : N.IsSide i) : ∃! p, N.IsStop i p := by
  have hs : N.mirror.IsSide i := by
    obtain ⟨u, hu, w, hw, huw⟩ := h
    exact ⟨conj u, N.mem_mirror_edge.2 (by simpa using hu), conj w,
      N.mem_mirror_edge.2 (by simpa using hw), fun e => huw (star_injective e)⟩
  obtain ⟨p, hp, huniq⟩ := N.mirror.exists_start hs
  refine ⟨conj p, N.mirror_isStart.1 (by simpa using hp), fun q hq => ?_⟩
  rw [← huniq _ (N.mirror_isStart.2 hq), Complex.conj_conj]

/-- At a corner at most one side stops. -/
lemma IsStop.unique {p : ℂ} (hi : N.IsStop i p) (hj : N.IsStop j p) : i = j :=
  (N.mirror_isStart.2 hi).unique (N := N.mirror) (N.mirror_isStart.2 hj)

/-- At a corner a side stops. -/
lemma exists_isStop [Finite ι] (hp : p ∈ N.cell) (hij : i ≠ j) (hi : N.val i p = 0)
    (hj : N.val j p = 0) : ∃ k, N.IsStop k p := by
  obtain ⟨k, hk⟩ := N.mirror.exists_isStart (p := conj p)
    (by simpa [cell, mirror_val] using hp) hij (by simpa [mirror_val] using hi)
    (by simpa [mirror_val] using hj)
  exact ⟨k, N.mirror_isStart.1 hk⟩

/-- The stop of a side lies on another bisector. -/
lemma IsStop.exists_other [Finite ι] {p : ℂ} (h : N.IsStop i p) :
    ∃ j, j ≠ i ∧ N.val j p = 0 := by
  simpa [mirror_val] using (N.mirror_isStart.2 h).exists_other (N := N.mirror)

end Mirror

/-- Each point on the rim of the cell lies on a side of positive length. -/
lemma exists_side_of_mem_edge [Finite ι] (hp : p ∈ N.edge i) : ∃ k, N.IsSide k ∧ p ∈ N.edge k := by
  by_cases h : ∃ j, j ≠ i ∧ N.val j p = 0
  · obtain ⟨j, hji, hj⟩ := h
    obtain ⟨k, hk⟩ := N.exists_isStart hp.1 hji.symm hp.2 hj
    exact ⟨k, hk.isSide, hk.1⟩
  push Not at h
  obtain ⟨x, hx, hne⟩ := ((N.eventually_onBisector_mem hp).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (a := cross (N.v i) p) (s := {cross (N.v i) p}ᶜ)) |>.exists
  obtain ⟨hm, hc⟩ := hx fun j hj hj0 => absurd hj0 (h j hj)
  exact ⟨i, ⟨p, hp, _, hm, fun e => hne (by rw [mem_singleton_iff, ← hc, ← e])⟩, hp⟩

/-- The segment from the origin to a point of the cell stays strictly inside before that point. -/
lemma smul_mem_cell (hu : u ∈ N.cell) {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1) : s • u ∈ N.cell := by
  refine ⟨?_, fun i => ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg hs0]; nlinarith [hu.1, norm_nonneg u]
  · rcases hs.eq_or_lt with rfl | hs
    · simpa using hu.2 i
    · exact (N.val_smul_neg (N.norm_le_three_of_mem_cell hu) (hu.2 i) hs0 hs).le

lemma zero_mem_cell : (0 : ℂ) ∈ N.cell := ⟨by simp, fun i => (N.val_zero_neg i).le⟩

/-- Each ray from the origin meets the rim of the cell. -/
lemma exists_rim_on_ray [Finite ι] {θ : ℂ} (hθ : ‖θ‖ = 1) :
    ∃ s : ℝ, 0 < s ∧ ∃ i, s • θ ∈ N.edge i := by
  let S : Set ℝ := {s | 0 ≤ s ∧ s ≤ 2 ∧ s • θ ∈ N.cell}
  have hScl : IsClosed S := (isClosed_le continuous_const continuous_id).inter
    ((isClosed_le continuous_id continuous_const).inter
      (N.isClosed_cell.preimage (continuous_id.smul continuous_const)))
  have hSc : IsCompact S :=
    isCompact_Icc.of_isClosed_subset hScl fun s hs => ⟨hs.1, hs.2.1⟩
  have hS0 : S.Nonempty := ⟨0, le_rfl, by norm_num, by simpa using N.zero_mem_cell⟩
  obtain ⟨s, hs, hmax⟩ := hSc.exists_isMaxOn hS0 continuous_id.continuousOn
  suffices h : ∃ i, s • θ ∈ N.edge i by
    obtain ⟨i, hi⟩ := h
    refine ⟨s, hs.1.lt_of_ne ?_, i, hi⟩
    rintro rfl
    rw [zero_smul] at hi
    exact (N.val_zero_neg i).ne hi.2
  by_contra hno
  have hev := N.eventually_mem_cell hs.2.2
  have hnorm := N.norm_lt_of_mem_cell hs.2.2
  rw [norm_smul, hθ, mul_one, Real.norm_of_nonneg hs.1] at hnorm
  obtain ⟨t, ht, htgt⟩ := ((((continuous_id.smul continuous_const).tendsto s).eventually hev).and
    (Iio_mem_nhds (show s < 2 by linarith))).filter_mono nhdsWithin_le_nhds |>.and
    (self_mem_nhdsWithin (a := s) (s := Ioi s)) |>.exists
  have htS : t ∈ S := ⟨hs.1.trans (le_of_lt htgt), le_of_lt ht.2, ht.1 fun j hj =>
    absurd (⟨j, hs.2.2, hj⟩ : ∃ j, s • θ ∈ N.edge j) hno⟩
  exact absurd (isMaxOn_iff.1 hmax t htS) (not_le.2 htgt)

/-- The rim of the cell is one closed chain of sides. -/
lemma sides_connected [Finite ι] {A : Set ι} (hA : ∀ i ∈ A, N.IsSide i) (hne : A.Nonempty)
    (hclosed : ∀ i ∈ A, ∀ j, N.IsSide j → (N.edge i ∩ N.edge j).Nonempty → j ∈ A) :
    ∀ j, N.IsSide j → j ∈ A := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let R : Set ℂ := ⋃ i, N.edge i
  have hRc : IsCompact R := by
    refine isCompact_iUnion fun i => Metric.isCompact_of_isClosed_isBounded ?_
      ((Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 2)).subset
        fun x hx => mem_closedBall_zero_iff.2 hx.1.1)
    exact ((N.continuousOn_val i).mono fun x hx => N.norm_le_three_of_mem_cell hx)
      |>.preimage_isClosed_of_isClosed N.isClosed_cell isClosed_singleton
  -- every ray meets the rim exactly once
  have hR0 : ∀ u ∈ R, u ≠ 0 := by
    rintro u hu rfl
    obtain ⟨i, hi⟩ := mem_iUnion.1 hu
    exact (N.val_zero_neg i).ne hi.2
  let π : ℂ → ℂ := fun u => ‖u‖⁻¹ • u
  have hπ : InjOn π R := by
    intro u hu w hw he
    have hu0 := norm_pos_iff.2 (hR0 u hu)
    have hw0 := norm_pos_iff.2 (hR0 w hw)
    obtain ⟨i, hi⟩ := mem_iUnion.1 hu
    obtain ⟨k, hk⟩ := mem_iUnion.1 hw
    have key : ∀ (a b : ℂ) (l : ι), a ∈ N.edge l → b ∈ N.cell → 0 < ‖a‖ → π a = π b →
        ‖b‖ ≤ ‖a‖ := by
      intro a b l ha hb ha0 hab
      by_contra hlt
      push Not at hlt
      have hb0 : 0 < ‖b‖ := ha0.trans hlt
      have h := N.val_smul_neg (N.norm_le_three_of_mem_cell hb) (hb.2 l)
        (s := ‖a‖ / ‖b‖) (by positivity) ((div_lt_one hb0).2 hlt)
      have : (‖a‖ / ‖b‖) • b = a := by
        have h' := congrArg (fun z => ‖a‖ • z) hab
        simp only [π, smul_smul, mul_inv_cancel₀ ha0.ne', one_smul] at h'
        rw [div_eq_mul_inv]
        exact h'.symm
      rw [this, ha.2] at h
      exact lt_irrefl _ h
    have : ‖u‖ = ‖w‖ :=
      le_antisymm (key w u k hk hi.1 hw0 he.symm) (key u w i hi hk.1 hu0 he)
    simp only [π, this] at he
    exact smul_right_injective ℂ (inv_ne_zero hw0.ne') he
  have himg : π '' R = Metric.sphere (0 : ℂ) 1 := by
    refine Subset.antisymm ?_ fun θ hθ => ?_
    · rintro _ ⟨u, hu, rfl⟩
      simp [π, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hR0 u hu))]
    rw [mem_sphere_zero_iff_norm] at hθ
    obtain ⟨s, hs0, i, hi⟩ := N.exists_rim_on_ray hθ
    have hrim : s • θ ∈ R := mem_iUnion.2 ⟨i, hi⟩
    refine ⟨s • θ, hrim, ?_⟩
    simp only [π, norm_smul, hθ, mul_one, Real.norm_of_nonneg hs0.le, smul_smul,
      inv_mul_cancel₀ hs0.ne', one_smul]
  have hRconn : IsPreconnected R := by
    have hcont : ContinuousOn π R :=
      (continuous_norm.continuousOn.inv₀ fun u hu => norm_ne_zero_iff.2 (hR0 u hu)).smul
        continuousOn_id
    have : CompactSpace R := isCompact_iff_compactSpace.1 hRc
    let f : R → Metric.sphere (0 : ℂ) 1 := fun u => ⟨π u, himg ▸ mem_image_of_mem π u.2⟩
    have hfc : Continuous f := (hcont.domRestrict).subtype_mk _
    have hfb : Function.Bijective f :=
      ⟨fun a b h => Subtype.ext (hπ a.2 b.2 (congrArg Subtype.val h)), fun θ => by
        obtain ⟨u, hu, he⟩ := himg.ge θ.2
        exact ⟨⟨u, hu⟩, Subtype.ext he⟩⟩
    let e := hfc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hfb)
    have : PreconnectedSpace (Metric.sphere (0 : ℂ) 1) :=
      isPreconnected_iff_preconnectedSpace.1
        (isConnected_sphere (by
          rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]; norm_num) _
          zero_le_one).isPreconnected
    have h := isPreconnected_range (continuous_subtype_val.comp e.symm.continuous)
    rwa [range_comp, e.symm.surjective.range_eq, image_univ, Subtype.range_coe] at h
  intro j hj
  by_contra hjA
  let U : Set ℂ := ⋃ i ∈ A, N.edge i
  let V : Set ℂ := ⋃ i ∈ {k | N.IsSide k ∧ k ∉ A}, N.edge i
  have hclosedEdge : ∀ i, IsClosed (N.edge i) := fun i =>
    ((N.continuousOn_val i).mono fun x hx => N.norm_le_three_of_mem_cell hx)
      |>.preimage_isClosed_of_isClosed N.isClosed_cell isClosed_singleton
  have hU : IsClosed U := (toFinite A).isClosed_biUnion fun i _ => hclosedEdge i
  have hV : IsClosed V := (toFinite _).isClosed_biUnion fun i _ => hclosedEdge i
  have hcov : R ⊆ U ∪ V := by
    intro p hp
    obtain ⟨i, hi⟩ := mem_iUnion.1 hp
    obtain ⟨k, hk, hpk⟩ := N.exists_side_of_mem_edge hi
    by_cases hkA : k ∈ A
    · exact Or.inl (mem_biUnion hkA hpk)
    · exact Or.inr (mem_biUnion ⟨hk, hkA⟩ hpk)
  obtain ⟨i₀, hi₀⟩ := hne
  obtain ⟨a, ha, -⟩ := hA i₀ hi₀
  obtain ⟨b, hb, -⟩ := id hj
  obtain ⟨p, -, hpU, hpV⟩ := isPreconnected_closed_iff.1 hRconn U V hU hV hcov
    ⟨a, mem_iUnion.2 ⟨i₀, ha⟩, mem_biUnion hi₀ ha⟩
    ⟨b, mem_iUnion.2 ⟨j, hb⟩, mem_biUnion ⟨hj, hjA⟩ hb⟩
  obtain ⟨i, hiA, hpi⟩ := mem_iUnion₂.1 hpU
  obtain ⟨k, ⟨hk, hkA⟩, hpk⟩ := mem_iUnion₂.1 hpV
  exact hkA (hclosed i hiA k hk ⟨p, hpi, hpk⟩)

end NearVoronoi

end Canon.SurfaceCells
