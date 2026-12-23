/-
Homotopies of maps of a fat graph from the classes of the paths of its darts.
-/
import Canon.Lemmas.Surface.FatGraph.WalkPath
import Canon.Lemmas.Topology.PathSameClass

/-!
# Homotopies dart by dart

Two maps of the space of a fat graph are homotopic when paths join their values at the vertices
and carry the path of every dart under one map into that under the other, up to homotopy.

* `Path.exists_square`: two homotopic ways round a square fill it.
* `Surface.FatGraph.homotopic_of_paths`: the homotopy.
-/

noncomputable section

open unitInterval Set Topology

namespace Path

/-- From the homotopy square to the square, collapsing two sides to corners. -/
private def squeeze : C(I × I, I × I) where
  toFun p := (projIcc 0 1 zero_le_one ((p.2 : ℝ) + (2 * p.1 - 1) * min (p.2 : ℝ) (1 - p.2)),
    projIcc 0 1 zero_le_one ((p.2 : ℝ) - (2 * p.1 - 1) * min (p.2 : ℝ) (1 - p.2)))

private theorem squeeze_coe (p : I × I) :
    (((squeeze p).1 : ℝ) = (p.2 : ℝ) + (2 * p.1 - 1) * min (p.2 : ℝ) (1 - p.2)) ∧
    (((squeeze p).2 : ℝ) = (p.2 : ℝ) - (2 * p.1 - 1) * min (p.2 : ℝ) (1 - p.2)) := by
  obtain ⟨⟨a, ha0, ha1⟩, ⟨b, hb0, hb1⟩⟩ := p
  set m := min b (1 - b) with hm
  have hmb : m ≤ b := min_le_left _ _
  have hm1 : m ≤ 1 - b := min_le_right _ _
  have hm0 : 0 ≤ m := le_min hb0 (by linarith)
  constructor <;>
    exact congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨by nlinarith, by nlinarith⟩)

private theorem surjective_squeeze : Function.Surjective squeeze := by
  rintro ⟨⟨u, hu0, hu1⟩, ⟨t, ht0, ht1⟩⟩
  set b := (u + t) / 2 with hb
  set m := min b (1 - b) with hm
  have hm0 : 0 ≤ m := le_min (by linarith) (by linarith)
  have habs : -m ≤ (u - t) / 2 ∧ (u - t) / 2 ≤ m := by
    rcases min_choice b (1 - b) with e | e <;> rw [hm, e, hb] <;> constructor <;> linarith
  obtain ⟨a, ha, e⟩ : ∃ a ∈ Icc (0 : ℝ) 1, (2 * a - 1) * m = (u - t) / 2 := by
    rcases hm0.eq_or_lt with h | h
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [← h]; linarith⟩
    · exact ⟨((u - t) / 2 / m + 1) / 2,
        ⟨by linarith [(le_div_iff₀ h).2 (show -1 * m ≤ (u - t) / 2 by linarith)],
          by linarith [(div_le_iff₀ h).2 (show (u - t) / 2 ≤ 1 * m by linarith)]⟩,
        by field_simp; ring⟩
  refine ⟨(⟨a, ha⟩, ⟨b, by linarith, by linarith⟩), ?_⟩
  obtain ⟨h1, h2⟩ := squeeze_coe (⟨a, ha⟩, ⟨b, by linarith, by linarith⟩)
  exact Prod.ext (Subtype.ext (h1.trans (by simp only [← hm]; linarith)))
    (Subtype.ext (h2.trans (by simp only [← hm]; linarith)))

/-- Two homotopic ways round a square fill it. -/
theorem exists_square {Z : Type*} [TopologicalSpace Z] {a b c d : Z} (p : Path a b)
    (q : Path b d) (r : Path a c) (s : Path c d) (h : (p.trans q).Homotopic (r.trans s)) :
    ∃ K : C(I × I, Z), (∀ t, K (0, t) = p t) ∧ (∀ t, K (1, t) = s t) ∧ (∀ u, K (u, 0) = r u) ∧
      ∀ u, K (u, 1) = q u := by
  obtain ⟨H⟩ := h
  have hq : IsQuotientMap squeeze :=
    squeeze.continuous.isClosedMap.isQuotientMap squeeze.continuous surjective_squeeze
  have hfac : Function.FactorsThrough H squeeze := by
    intro x y he
    obtain ⟨x1, x2⟩ := squeeze_coe x
    obtain ⟨y1, y2⟩ := squeeze_coe y
    rw [he] at x1 x2
    have e2 : x.2 = y.2 := Subtype.ext (by linarith)
    have e1 : ((2 : ℝ) * x.1 - 1) * min (x.2 : ℝ) (1 - x.2) =
        ((2 : ℝ) * y.1 - 1) * min (x.2 : ℝ) (1 - x.2) := by rw [e2] at x1 ⊢; linarith
    obtain ⟨a, z⟩ := x
    obtain ⟨a', z'⟩ := y
    obtain rfl : z = z' := e2
    by_cases hm : min (z : ℝ) (1 - z) = 0
    · rcases min_choice (z : ℝ) (1 - z) with e | e <;> rw [e] at hm
      · obtain rfl : z = 0 := Subtype.ext hm
        exact (H.source _).trans (H.source _).symm
      · obtain rfl : z = 1 := Subtype.ext (by simp only [Icc.coe_one]; linarith)
        exact (H.target _).trans (H.target _).symm
    · obtain rfl : a = a' := Subtype.ext (by linarith [mul_right_cancel₀ hm e1])
      rfl
  let K := hq.lift H.toContinuousMap hfac
  have hK : ∀ x, K (squeeze x) = H x := fun x =>
    DFunLike.congr_fun (hq.lift_comp H.toContinuousMap hfac) x
  have at0 : ∀ z : I, H (0, z) = (p.trans q) z := H.apply_zero
  have at1 : ∀ z : I, H (1, z) = (r.trans s) z := H.apply_one
  refine ⟨K, fun t => ?_, fun t => ?_, fun u => ?_, fun u => ?_⟩
  · have hz : (t : ℝ) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
    obtain ⟨e1, e2⟩ := squeeze_coe ((0 : I), ⟨_, hz⟩)
    simp only [Icc.coe_zero, min_eq_left (show (t : ℝ) / 2 ≤ 1 - t / 2 by linarith [t.2.2])]
      at e1 e2
    rw [show ((0 : I), t) = squeeze (0, ⟨_, hz⟩) from Prod.ext
      (Subtype.ext (by simp only [Icc.coe_zero]; linarith)) (Subtype.ext (by linarith)),
      hK, at0, Path.trans_apply, dif_pos (by simp only; linarith [t.2.2])]
    exact congrArg p (Subtype.ext (by simp only; linarith))
  · have hz : (1 + (t : ℝ)) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
    obtain ⟨e1, e2⟩ := squeeze_coe ((1 : I), ⟨_, hz⟩)
    simp only [Icc.coe_one,
      min_eq_right (show 1 - (1 + (t : ℝ)) / 2 ≤ (1 + t) / 2 by linarith [t.2.1])] at e1 e2
    rw [show ((1 : I), t) = squeeze (1, ⟨_, hz⟩) from Prod.ext
      (Subtype.ext (by simp only [Icc.coe_one]; linarith)) (Subtype.ext (by linarith)),
      hK, at1, Path.trans_apply]
    split_ifs with h'
    · obtain rfl : t = 0 := Subtype.ext (by simp only [Icc.coe_zero] at h' ⊢; linarith [t.2.1])
      simp only [Icc.coe_zero, add_zero]
      exact ((congrArg r (Subtype.ext (by norm_num))).trans r.target).trans s.source.symm
    · exact congrArg s (Subtype.ext (by simp only; linarith))
  · have hz : (u : ℝ) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [u.2.1], by linarith [u.2.2]⟩
    obtain ⟨e1, e2⟩ := squeeze_coe ((1 : I), ⟨_, hz⟩)
    simp only [Icc.coe_one, min_eq_left (show (u : ℝ) / 2 ≤ 1 - u / 2 by linarith [u.2.2])]
      at e1 e2
    rw [show (u, (0 : I)) = squeeze (1, ⟨_, hz⟩) from Prod.ext
      (Subtype.ext (by linarith)) (Subtype.ext (by simp only [Icc.coe_zero]; linarith)),
      hK, at1, Path.trans_apply, dif_pos (by simp only; linarith [u.2.2])]
    exact congrArg r (Subtype.ext (by simp only; linarith))
  · have hz : (1 + (u : ℝ)) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [u.2.1], by linarith [u.2.2]⟩
    obtain ⟨e1, e2⟩ := squeeze_coe ((0 : I), ⟨_, hz⟩)
    simp only [Icc.coe_zero,
      min_eq_right (show 1 - (1 + (u : ℝ)) / 2 ≤ (1 + u) / 2 by linarith [u.2.1])] at e1 e2
    rw [show (u, (1 : I)) = squeeze (0, ⟨_, hz⟩) from Prod.ext
      (Subtype.ext (by linarith)) (Subtype.ext (by simp only [Icc.coe_one]; linarith)),
      hK, at0, Path.trans_apply]
    split_ifs with h'
    · obtain rfl : u = 0 := Subtype.ext (by simp only [Icc.coe_zero] at h' ⊢; linarith [u.2.1])
      simp only [Icc.coe_zero, add_zero]
      exact ((congrArg p (Subtype.ext (by norm_num))).trans p.target).trans q.source.symm
    · exact congrArg q (Subtype.ext (by simp only; linarith))

end Path

namespace Surface

namespace FatGraph

variable {G : FatGraph} {Z : Type*} [TopologicalSpace Z] {F F' : C(G.Space, Z)}

/-- **Homotopies from the paths of the darts.** -/
theorem homotopic_of_paths (c : ∀ d, Path (F (Space.mk d 0)) (F' (Space.mk d 0)))
    (hc : ∀ d, (c (G.σ d)).SameClass (c d))
    (h : ∀ d, (((isWalk_singleton d).toPath.map F.continuous).trans (c (G.τ d))).SameClass
      ((c d).trans ((isWalk_singleton d).toPath.map F'.continuous))) : F.Homotopic F' := by
  classical
  -- one dart for every vertex
  let r : G.Dart → G.Dart := fun d =>
    (Quotient.mk (Equiv.Perm.SameCycle.setoid G.σ) d).out
  have hr : ∀ d, G.SameVertex (r d) d := fun d =>
    Quotient.mk_out (s := Equiv.Perm.SameCycle.setoid G.σ) d
  have hr' : ∀ d, r (G.σ d) = r d := fun d =>
    congrArg Quotient.out (Quotient.sound (s := Equiv.Perm.SameCycle.setoid G.σ)
      ((sameVertex_σ d).symm))
  let c' : ∀ d, Path (F (Space.mk d 0)) (F' (Space.mk d 0)) := fun d =>
    (c (r d)).cast (congrArg F (hr d).mk_zero_eq.symm) (congrArg F' (hr d).mk_zero_eq.symm)
  have hsame : ∀ {a b}, G.SameVertex a b → (c a).SameClass (c b) := by
    intro a b hab
    obtain ⟨n, rfl⟩ := hab.exists_nat_pow_eq
    clear hab
    induction n with
    | zero => exact Path.SameClass.refl _
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact ih.trans (hc _).symm
  have hc' : ∀ d, (c' d).SameClass (c d) := fun d =>
    (Path.sameClass_cast _ _ _).trans (hsame (hr d))
  refine homotopic_of_darts (fun d => (c' d).toContinuousMap) (fun d => ?_) fun d => ?_
  · refine ContinuousMap.ext fun t => ?_
    show c (r (G.σ d)) t = c (r d) t
    rw [hr']
  · obtain ⟨K, h0, h1, h2, h3⟩ := Path.exists_square _ _ _ _
      (((Path.SameClass.refl _).comp (hc' (G.τ d))).trans ((h d).trans
        ((hc' d).symm.comp (Path.SameClass.refl _)))).homotopic
    refine ⟨K, fun t => ?_, fun t => ?_, fun s => h2 s, fun s => h3 s⟩
    · rw [h0, Path.map_coe, Function.comp_apply, toPath_singleton]
    · rw [h1, Path.map_coe, Function.comp_apply, toPath_singleton]

end FatGraph

end Surface

end
