import Canon.Other.Proofs.Lemmas.Braid.Braiding.Periodize
import Canon.Other.Proofs.Lemmas.Knot.SeifertAlgorithm.Model
import Canon.Other.Proofs.Lemmas.Knot.SeifertAlgorithm.Window
import Canon.Other.Proofs.Lemmas.Knot.SkeinRealisation.HeightIsotopy

/-!
# The link in the position of the edges of the bands

Over a projection the heights are lowered to the heights of the edges of the bands: zero away from
the crossings, and near each crossing negative, the upper branch above the lower one.
-/

noncomputable section

open scoped ContDiff Topology
open Set Function Filter

namespace Canon.LinkDiagram.ProjectionFrame

variable {D : LinkDiagram} {L : Link} (F : ProjectionFrame D L)

/-- The dip of the edge at a visit of a crossing, as a function of the parameter. -/
def dip (x : Fin D.numCrossings × Bool) : ℝ → ℝ :=
  Braiding.periodize (-(1 / 2)) (fun r => SeifertBand.edgeHeight (branchSign x.2) (r / F.size)) ∘
    fun t => t - (F.strand x).2

/-- The height of the edges of the bands along a component. -/
def bottomHeight (i : Fin L.numComponents) (t : ℝ) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x => (F.strand x).1 = i), F.dip x t

lemma edgeHeight_div_size_eq_zero (x : Fin D.numCrossings × Bool) {r : ℝ} (h : F.size ≤ |r|) :
    SeifertBand.edgeHeight (branchSign x.2) (r / F.size) = 0 := by
  refine SeifertBand.edgeHeight_eq_zero _ ?_
  rw [div_pow, one_le_div (pow_pos F.size_pos 2)]
  nlinarith [sq_abs r, F.size_pos]

lemma contDiff_dip (x : Fin D.numCrossings × Bool) : ContDiff ℝ ∞ (F.dip x) := by
  refine (Braiding.contDiff_periodize (d := 1 / 4) (by norm_num) (fun r hr => ?_) (fun r hr => ?_)
    ((SeifertBand.contDiff_edgeHeight (branchSign_cases x.2)).comp
      (contDiff_id.div_const _))).comp (contDiff_id.sub contDiff_const)
  · exact F.edgeHeight_div_size_eq_zero x (by simp only [id]; linarith [neg_le_abs r, F.size_lt])
  · exact F.edgeHeight_div_size_eq_zero x (by simp only [id]; linarith [le_abs_self r, F.size_lt])

lemma periodic_dip (x : Fin D.numCrossings × Bool) : Periodic (F.dip x) 1 := fun t => by
  simpa only [dip, comp_apply, add_sub_right_comm] using
    Braiding.periodic_periodize _ _ (t - (F.strand x).2)

lemma dip_near (x : Fin D.numCrossings × Bool) {q : ℝ} (hq : |q| ≤ 3) :
    F.dip x ((F.strand x).2 + F.size * q) = SeifertBand.edgeHeight (branchSign x.2) q := by
  have := abs_le.1 hq
  have := F.size_lt
  have := F.size_pos
  rw [dip, comp_apply, Braiding.periodize_eq (m := 0)
    ⟨by push_cast; nlinarith, by push_cast; nlinarith⟩]
  congr 1
  field_simp
  push_cast
  ring

lemma exists_of_dip_ne_zero {x : Fin D.numCrossings × Bool} {t : ℝ} (h : F.dip x t ≠ 0) :
    ∃ q : ℝ, |q| < 1 ∧ ∃ k : ℤ, t = (F.strand x).2 + F.size * q + k := by
  obtain ⟨m, hm⟩ := Braiding.exists_mem_period (-(1 / 2)) (t - (F.strand x).2)
  rw [dip, comp_apply, Braiding.periodize_eq hm] at h
  have hs := F.size_pos
  refine ⟨(t - (F.strand x).2 - m) / F.size, ?_, m, by field_simp; ring⟩
  rw [abs_div, abs_of_pos hs, div_lt_one hs]
  exact lt_of_not_ge fun hle => h (F.edgeHeight_div_size_eq_zero x hle)

/-- Two visits on one component less than `20` window sizes apart are the same. -/
lemma eq_of_near {x y : Fin D.numCrossings × Bool} {a : ℝ} {k : ℤ}
    (hc : (F.strand y).1 = (F.strand x).1) (h : (F.strand y).2 = (F.strand x).2 + a + k)
    (ha : |a| < 20 * F.size) : y = x := by
  obtain ⟨ha₁, ha₂⟩ := abs_lt.1 ha
  rcases lt_trichotomy a 0 with hlt | rfl | hgt
  · refine absurd ?_ (F.not_isDoublePoint y ((F.strand y).2 + -a)
      ⟨by linarith, by linarith [F.size_lt_gap y]⟩)
    rw [hc, h, show (F.strand x).2 + a + k + -a = (F.strand x).2 + k by ring,
      L.isDoublePoint_iff_of_eq_add_int]
    exact F.isDoublePoint_strand x
  · exact F.isVia.1 (L.eq_of_sameParam_of_mem (F.strand_mem_Ico x) (F.strand_mem_Ico y)
      ⟨hc.symm, k, by linarith⟩).symm
  · refine absurd ?_ (F.not_isDoublePoint x ((F.strand x).2 + a)
      ⟨by linarith, by linarith [F.size_lt_gap x]⟩)
    rw [← L.isDoublePoint_iff_of_eq_add_int _ _ k, ← h, ← hc]
    exact F.isDoublePoint_strand y

lemma contDiff_bottomHeight (i : Fin L.numComponents) : ContDiff ℝ ∞ (F.bottomHeight i) :=
  ContDiff.sum fun x _ => F.contDiff_dip x

lemma periodic_bottomHeight (i : Fin L.numComponents) : Periodic (F.bottomHeight i) 1 := fun t =>
  Finset.sum_congr rfl fun x _ => F.periodic_dip x t

/-- In a window the bottom height is the height of the edge of the band. -/
lemma bottomHeight_near (x : Fin D.numCrossings × Bool) {q : ℝ} (hq : |q| ≤ 3) :
    F.bottomHeight (F.strand x).1 ((F.strand x).2 + F.size * q) =
      SeifertBand.edgeHeight (branchSign x.2) q := by
  rw [bottomHeight, Finset.sum_eq_single_of_mem x (by simp) fun y hy hne => ?_, F.dip_near x hq]
  by_contra h0
  obtain ⟨q', hq', k, hk⟩ := F.exists_of_dip_ne_zero h0
  refine hne (F.eq_of_near (a := F.size * (q - q')) (k := -k) (by simpa using hy)
    (by push_cast; linarith) ?_)
  rw [abs_mul, abs_of_pos F.size_pos, mul_comm]
  exact mul_lt_mul_of_pos_right (by linarith [abs_sub q q']) F.size_pos

/-- Away from the crossings the bottom height vanishes. -/
lemma bottomHeight_eq_zero {i : Fin L.numComponents} {t : ℝ}
    (h : ∀ (x : Fin D.numCrossings × Bool) (q : ℝ) (k : ℤ), (F.strand x).1 = i → |q| < 1 →
      t ≠ (F.strand x).2 + F.size * q + k) :
    F.bottomHeight i t = 0 := by
  refine Finset.sum_eq_zero fun x hx => ?_
  by_contra h0
  obtain ⟨q, hq, k, hk⟩ := F.exists_of_dip_ne_zero h0
  exact h x q k (by simpa using hx) hq hk

lemma bottomHeight_lt {p q : Fin L.numComponents × ℝ} (hp : p.2 ∈ Ico (0 : ℝ) 1)
    (hq : q.2 ∈ Ico (0 : ℝ) 1) (hsh : L.shadow p.1 p.2 = L.shadow q.1 q.2)
    (hlt : L.curve p.1 p.2 2 < L.curve q.1 q.2 2) :
    F.bottomHeight p.1 p.2 < F.bottomHeight q.1 q.2 := by
  have hne : ¬(q.1 = p.1 ∧ ∃ k : ℤ, p.2 = q.2 + k) := fun ⟨h1, k, hk⟩ => hlt.ne <| by
    rw [← h1, hk, L.curve_add_int]
  obtain ⟨⟨c, b⟩, rfl⟩ := (F.isVia.2.1 p).2 ⟨hp, q, hq, hne, hsh.symm⟩
  have hsh' : L.shadow (F.strand (c, b)).1 (F.strand (c, b)).2 =
      L.shadow (F.strand (c, !b)).1 (F.strand (c, !b)).2 := by
    cases b
    exacts [(F.shadow_strand c).symm, F.shadow_strand c]
  rcases F.isGeneric.double (F.strand (c, b)) q (F.strand (c, !b)) hp hq (F.strand_mem_Ico _) hsh
    hsh' with h | h | rfl
  · exact absurd (congrArg (fun p => L.curve p.1 p.2 2) h) hlt.ne
  · simpa using congrArg Prod.snd (F.isVia.1 h)
  have e : ∀ b', F.bottomHeight (F.strand (c, b')).1 (F.strand (c, b')).2 =
      SeifertBand.edgeHeight (branchSign b') 0 := fun b' => by
    simpa using F.bottomHeight_near (c, b') (q := 0) (by norm_num)
  have hc := (F.isVia.2.2.1 c).2.1
  cases b
  · rw [e, e]
    simpa [branchSign] using SeifertBand.edgeHeight_neg_one_lt (q := 0) (by norm_num)
  · simp only [Bool.not_true] at hlt
    linarith

/-- The link with the shadow of the projection at the heights of the edges of the bands. -/
def bottomLink : Link :=
  L.withHeight F.isGeneric F.bottomHeight F.contDiff_bottomHeight F.periodic_bottomHeight
    (Link.separatesDoublePoints_of_lt fun _ _ hp hq => F.bottomHeight_lt hp hq)

/-- Lowering the link to the edges of the bands is an isotopy. -/
theorem isIsotopic_bottomLink : L.IsIsotopic F.bottomLink :=
  Link.isIsotopic_withHeight F.isGeneric F.contDiff_bottomHeight F.periodic_bottomHeight
    fun _ _ hp hq => F.bottomHeight_lt hp hq

end Canon.LinkDiagram.ProjectionFrame
