/-
The maps of joined lines are composites.
-/
import Canon.Lemmas.MonopoleFloer.Lines.Exists
import Canon.Lemmas.MonopoleFloer.Lines.Sliding
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Continuation.Composites
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Continuation.FormRanges
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Continuation.MapOfEquation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.JoinedFamilies

/-!
# Composites of the maps of lines

Two lines between data of monopole Floer theory are joined in a line with a long neck.  Its
continuation map is the composite of those of the two lines, up to a homotopy and a sign.

The maps of joints with longer and longer necks are homotopic, and for a very long neck the
equation becomes regular by a small form such that its map is the composite.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.Line.exists_isMapOf`: the maps of a line.
* `FurtherProofs.MonopoleKnot.SliceDatum.Line.KeepsJoints.exists_joints`: longer and longer necks.
* `FurtherProofs.MonopoleKnot.SliceDatum.Line.KeepsJoints.exists_isMapOf_comp`: a long neck.
* `FurtherProofs.MonopoleKnot.SliceDatum.Line.KeepsJoints.areHomotopic_comp`: **composites**.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MonopoleFloer Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot
open SpincBundle.Continuation (IsMapOf Keeps)

namespace SliceDatum.Line

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

section Lines

variable {D D' D'' : SliceDatum} {f : D.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} {f' : D'.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y}
  {f'' : D''.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} {V : D.Line D' f f'} {V' : D'.Line D'' f' f''}
  {B : Set (ℝ × Y → PairSpace)} {η : ℝ × Y → PairSpace} {x : ℝ × Y}

private theorem timeAfter_neg (hx : x.1 ≤ V.stop + 22) : V.timeAfter x < 0 :=
  PropertyP.lateTime_neg (by linarith)

private theorem timeBefore_neg (hx : V.start - 22 ≤ x.1) : V.timeBefore x < 0 :=
  PropertyP.lateTime_neg (by linarith)

/-- The perturbations on the ends do not act between the cylinders. -/
theorem notMem_support_endTerm (hx : x ∈ V.core) (k) :
    x ∉ (SpincBundle.Ends.endTerm V.ends k).support := by
  rintro ⟨⟨t, y⟩, ⟨ht, -⟩, rfl⟩
  have h1 := (SpincBundle.Ends.endTerm V.ends k).tsupport_weight_subset ht
  rcases k with k | k
  · have h2 : 0 < -1 * t := h1
    have h3 := V.map_inl (t + -1 * 20) y (by linarith)
    have h4 := hx.1.1.trans_eq (congrArg Prod.fst h3)
    linarith
  · have h2 : 0 < 1 * t := h1
    have h3 := V.map_inr (t + 1 * 20) y (by linarith)
    have h4 := (congrArg Prod.fst h3).symm.trans_le hx.1.2
    linarith

end Lines

variable [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {N N' N'' : CountedDatum} {f : N.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} {f' : N'.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y}
  {f'' : N''.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} {V : N.Line N'.toSliceDatum f f'}
  {V' : N'.Line N''.toSliceDatum f' f''} {E : Set (N.CriticalClass × N''.CriticalClass)}
  {c : N'.Slice → Fin 3 → ℝ} {hc : IsTame N'.isLocalFrameOn N'.field fun _ => (c, 0)}
  {B B' : Set (ℝ × Y → PairSpace)} {r : ℝ}

/-- **The maps of a line** exist. -/
theorem exists_isMapOf {C : Set (N.CriticalClass × N'.CriticalClass)}
    (hB : V.bundle.IsFormRange V.core B)
    (h : ∀ η ∈ B, Keeps V.ends C ((V.equation 1).add fun _ => (2 : ℝ) • η)) :
    ∃ F, IsMapOf V.ends (V.equation 1) {η | (2 : ℝ) • η ∈ B} F := by
  obtain ⟨P, hP, h1, -, h2⟩ := SpincBundle.Ends.exists_equation_eq V.ends V.isForm_base
  have h3 : P.equation () = V.equation 1 := h2
  rw [← h3]
  refine SpincBundle.Continuation.exists_isMapOf (C := C) V.isCompact_core
    (fun U => V.nonempty_inter_interior_core) (fun U => V.exists_time_pos) hB.two_smul hP
    (fun m => ?_) fun η hη => ?_
  · obtain ⟨k, hk⟩ := h1 m
    exact hk ▸ disjoint_left.2 fun x hx => notMem_support_endTerm hx k
  · have h0 := (hB.eventually_smul_mem (hB.isForm hη) (hB.tsupport_subset hη)).self_of_nhds
    rw [zero_smul] at h0
    have h4 := h _ (hB.convex.smul_mem_of_zero_mem h0 hη (t := 1 / 4) (by norm_num))
    rw [smul_smul, smul_smul, show (2 : ℝ) * (1 / 4) * 2 = 1 by norm_num, one_smul] at h4
    exact h3 ▸ h4

omit [CompactSpace Y] [T2Space Y] in
/-- The family `P` has the equation of the line `V` with the form `η`.  It does not change on the
ends. -/
private structure IsFamilyOf (V : N.Line N'.toSliceDatum f f') (B : Set (ℝ × Y → PairSpace))
    (P : V.bundle.Family Unit) (η : ℝ × Y → PairSpace) : Prop where
  isOver : P.IsOver V.ends
  exists_endTerm (m : P.Index) : ∃ k, P.neckTerm m = SpincBundle.Ends.endTerm V.ends k
  mem_Icc {x : ℝ × Y} : x ∈ P.core → x.1 ∈ Icc (V.start - 22) (V.stop + 22)
  two_smul_mem : (2 : ℝ) • η ∈ B
  equation_eq : P.equation () = (V.equation 1).add fun _ => η

/-- **The map of a line** is that of such a family. -/
private theorem exists_isFamilyOf (hB : V.bundle.IsFormRange V.core B) {F}
    (hF : IsMapOf V.ends (V.equation 1) {η | (2 : ℝ) • η ∈ B} F) :
    ∃ P η, IsFamilyOf V B P η ∧ ∃ h : P.IsRegularOver V.ends (fun _ _ => ()) univ 0,
      SpincBundle.Continuation.map V.ends h.hasRegularEnds.toIsCylindrical = F := by
  obtain ⟨P, η, hη, hP, h1, h2, h3, h, rfl⟩ :=
    hF.exists_family V.isForm_base fun _ => hB.two_smul.isForm
  refine ⟨P, η, ⟨hP, h1, fun {x} hx => ?_, hη, h3⟩,
    h.of_withLimits zero_le_two h.hasRegularEnds fun x => ⟨x, rfl⟩, rfl⟩
  rcases tsupport_add _ _ (h2.subset hx) with hx | hx
  · exact (V.tsupport_base_subset hx).1
  · have h4 := (hB.two_smul.tsupport_subset hη hx).1
    exact ⟨by linarith [h4.1], by linarith [h4.2]⟩

/-- **Families on both lines** are joined to a family with the equation of the joint. -/
private theorem Joint.exists_isHalf (J : V.Joint V') (hB : V.bundle.IsFormRange V.core B)
    (hB' : V'.bundle.IsFormRange V'.core B') {P : V.bundle.Family Unit} {η : ℝ × Y → PairSpace}
    (hP : IsFamilyOf V B P η) {P' : V'.bundle.Family Unit} {η' : ℝ × Y → PairSpace}
    (hP' : IsFamilyOf V' B' P' η') {g}
    (hg : IsMapOf J.line.ends (J.equation hc (J.weight 0 0)) (J.forms B B') g) :
    ∃ (R : J.line.bundle.Family (Unit × Unit)) (ζ : ℝ × Y → PairSpace), R.IsOver J.line.ends ∧
      (∀ m, Disjoint (J.neck.left '' V.core) (R.neckTerm m).support) ∧
      (2 : ℝ) • ζ ∈ J.forms B B' ∧
      (∀ l, R.equation l = (J.equation hc (J.weight 0 0)).add fun _ => ζ) ∧
      R.IsHalf P J.neck.left V.timeAfter J.radius 0 Prod.fst ∧
      R.IsHalf P' J.neck.right V'.timeBefore J.radius 0 Prod.snd := by
  have hPs : P.IsOver (SpincBundle.Ends.swap V.ends) :=
    hP.isOver.reorder (Equiv.sumComm _ _).bijective (by rintro (k | k) <;> rfl)
  obtain ⟨R, hR, h1, h2, h3⟩ := J.isNeckOf.exists_isOver J.hasOuterEnds hPs hP'.isOver le_rfl
    (fun x hx => timeAfter_neg (hP.mem_Icc hx).2) fun x hx => timeBefore_neg (hP'.mem_Icc hx).1
  have hl := J.neck.isNeckHalf_left.source_eq
  have hr := J.neck.isNeckHalf_right.source_eq
  have hJ : 0 ≤ 2 * J.radius := (mul_pos two_pos J.neck.pos).le
  have hy (y : ℝ × Y) : (∃ x ∈ J.neck.left.source, J.neck.left x = y) ∨
      ∃ x ∈ J.neck.right.source, J.neck.right x = y := by
    rcases lt_or_ge (J.neck.time y) J.radius with h | h
    · have h4 : y ∈ J.neck.left.target := J.neck.isNeckHalf_left.target_eq ▸ h
      exact .inl ⟨_, J.neck.left.map_target h4, J.neck.left.right_inv h4⟩
    · have h4 : y ∈ J.neck.right.target := by
        rw [J.neck.isNeckHalf_right.target_eq]
        exact (neg_nonpos.2 (J.neck.pos.le.trans h)).trans_lt J.neck.pos
      exact .inr ⟨_, J.neck.right.map_target h4, J.neck.right.right_inv h4⟩
  -- the equation on both halves
  have h4 (l v x) (hx : x ∈ J.neck.left.source) : R.term l v (J.neck.left x) =
      (J.equation hc (J.weight 0 0)).term v (J.neck.left x) + η x := by
    rw [h1.term_eq l hJ le_rfl (u := fun x => v (J.neck.left x)) (fun _ _ => rfl) x (hl.subset hx),
      (J.equation_term hc).1 hx fun _ _ => rfl]
    exact congrFun₂ (congrArg Equation.term hP.equation_eq) _ x
  have h5 (l v x) (hx : x ∈ J.neck.right.source) : R.term l v (J.neck.right x) =
      (J.equation hc (J.weight 0 0)).term v (J.neck.right x) + η' x := by
    rw [h2.term_eq l hJ le_rfl (u := fun x => v (J.neck.right x)) (fun _ _ => rfl) x (hr.subset hx),
      (J.equation_term hc).2 hx fun _ _ => rfl]
    exact congrFun₂ (congrArg Equation.term hP'.equation_eq) _ x
  have h6 (l) : R.metric l = 1 := MetricFrame.Stretch.ext <| funext fun y => by
    rcases hy y with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · exact (h1.metric_eq l x (hl.subset hx)).trans
        (congrArg (fun Q : Equation V.frame => Q.metric.toFun x) hP.equation_eq)
    · exact (h2.metric_eq l x (hr.subset hx)).trans
        (congrArg (fun Q : Equation V'.frame => Q.metric.toFun x) hP'.equation_eq)
  -- the form
  let ζ (y : ℝ × Y) : PairSpace := R.term 0 0 y - (J.equation hc (J.weight 0 0)).term 0 y
  have h7 (x) (hx : x ∈ J.neck.left.source) : ζ (J.neck.left x) = η x := by
    simp only [ζ, h4 0 0 x hx, add_sub_cancel_left]
  have h8 (x) (hx : x ∈ J.neck.right.source) : ζ (J.neck.right x) = η' x := by
    simp only [ζ, h5 0 0 x hx, add_sub_cancel_left]
  have h9 : HasCompactSupport ζ := by
    refine .intro J.isCompact_cores fun y h => ?_
    rcases hy y with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · exact (h7 x hx).trans (image_eq_zero_of_notMem_tsupport fun h10 =>
        h (.inl ⟨x, hB.two_smul.tsupport_subset hP.two_smul_mem h10, rfl⟩))
    · exact (h8 x hx).trans (image_eq_zero_of_notMem_tsupport fun h10 =>
        h (.inr ⟨x, hB'.two_smul.tsupport_subset hP'.two_smul_mem h10, rfl⟩))
  have h10 {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] (Q : J.line.bundle.Family Λ)
      (l : Λ) : J.line.bundle.targets.IsSmooth (Q.term l 0) :=
    (Q.isForm_form l).isSmooth.add (MetricBundle.isSmooth_sum _ fun m =>
      ((Q.neckTerm m).isSmooth_term MetricBundle.isSmooth_zero).const_smul _)
  have h11 : J.line.bundle.IsForm ζ := by
    obtain ⟨Q, -, -, ⟨ξ, hξ, hQ⟩, -⟩ := hg
    refine ⟨?_, h9, fun y => ?_⟩
    · have h12 : ζ = fun y => R.term 0 0 y - (Q.term () 0 y - ξ y) := funext fun y => by
        rw [show Q.term () 0 y = (J.equation hc (J.weight 0 0)).term 0 y + ξ y from
          congrFun₂ (congrArg Equation.term hQ) 0 y, add_sub_cancel_right]
      exact h12 ▸ (h10 R _).sub ((h10 Q _).sub hξ.1.isSmooth)
    · rcases hy y with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · exact h7 x hx ▸ (hB.two_smul.isForm hP.two_smul_mem).eq_zero x
      · exact h8 x hx ▸ (hB'.two_smul.isForm hP'.two_smul_mem).eq_zero x
  refine ⟨R, ζ, hR, fun m => disjoint_left.2 ?_, ⟨h11.const_smul 2,
    ⟨_, hP.two_smul_mem, fun x hx => congrArg ((2 : ℝ) • ·) (h7 x hx)⟩,
      _, hP'.two_smul_mem, fun x hx => congrArg ((2 : ℝ) • ·) (h8 x hx)⟩,
        fun l => (Equation.mk.injEq ..).mpr ⟨h6 l, funext₂ fun v y => ?_⟩, h1, h2⟩
  · rintro _ ⟨x, hx, rfl⟩ h12
    obtain ⟨m', h13⟩ := h3 m x (hl.subset (J.mem_source_left hx.1.2)) h12
    obtain ⟨k, hk⟩ := hP.exists_endTerm m'
    exact notMem_support_endTerm hx k (hk ▸ h13)
  · rcases hy y with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    exacts [(h4 l v x hx).trans (congrArg (_ + ·) (h7 x hx).symm),
      (h5 l v x hx).trans (congrArg (_ + ·) (h8 x hx).symm)]

namespace KeepsJoints

variable (h : V.KeepsJoints V' E hc B B' r 42) (hr : 21 ≤ r) (hB : V.bundle.IsFormRange V.core B)
  (hB' : V'.bundle.IsFormRange V'.core B')
include h hB hB'

include hr in
/-- **Joints with longer and longer necks** have the same map up to homotopies and the signs of
isomorphisms. -/
theorem exists_joints (J : V.Joint V') (hJ : r ≤ J.radius) :
    ∃ (K : ℕ → V.Joint V') (F : ∀ n, (K (n + 1)).line.bundle.Transport (K n).line.bundle)
      (θ : ∀ _, _), K 0 = J ∧ (∀ n, r ≤ (K n).radius) ∧
      Tendsto (fun n => (K n).radius) atTop atTop ∧
      (∀ n, (F n).IsFlat (K (n + 1)).line.ends (K n).line.ends (θ n)) ∧
      (∀ n, (F n).rotation = 1) ∧ ∀ {s : ℕ → ℤˣ},
        (∀ n, (F n).HasSign (K (n + 1)).line.ends (K n).line.ends (s n * s (n + 1))) → ∀ {n g g'},
          IsMapOf (K 0).line.ends ((K 0).equation hc ((K 0).weight 0 0)) ((K 0).forms B B') g →
          IsMapOf (K n).line.ends ((K n).equation hc ((K n).weight 0 0)) ((K n).forms B B') g' →
            CountedDatum.AreHomotopic E g ((s 0 * s n) • g') := by
  choose L F θ hL hF hF' hFg using
    fun J : {J : V.Joint V' // r ≤ J.radius} => exists_longer h hr hB hB' J.1 J.2
  let K : ℕ → {J : V.Joint V' // r ≤ J.radius} :=
    Nat.rec ⟨J, hJ⟩ fun _ J => ⟨L J, J.2.trans (by rw [hL]; linarith)⟩
  have h1 (n : ℕ) : J.radius + n / 2 = (K n).1.radius := by
    induction n with
    | zero => simp [K]
    | succ n ih =>
      refine Eq.trans ?_ (hL (K n)).symm
      rw [← ih]
      push_cast
      ring
  refine ⟨fun n => (K n).1, fun n => F (K n), fun n => θ (K n), rfl, fun n => (K n).2,
    (tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_div_const two_pos)).congr
      h1, fun n => hF (K n), fun n => hF' (K n), fun {s} hs {n} => ?_⟩
  induction n with
  | zero =>
    intro g g' hg hg'
    rw [Int.units_mul_self, one_smul]
    exact areHomotopic h hB hB' J hJ (a := 0) (by simp) (by simp) (by simp) hg hg'
  | succ n ih =>
    intro g g' hg hg'
    obtain ⟨g₁, hg₁⟩ := exists_isMapOf h hB hB' (K n).1 (K n).2 (a := 0) (s := 0) (by simp)
      (.inl rfl)
    have h2 := (ih hg hg₁).trans ((hFg (K n) (hs n) hg₁ hg').smul (s 0 * s n))
    rwa [smul_smul, mul_assoc, ← mul_assoc (s n), Int.units_mul_self, one_mul] at h2

/-- **For a long neck** the composite of the maps of the lines is a map of the joint, up to the sign
of monopoles on composites. -/
theorem exists_isMapOf_comp {K : ℕ → V.Joint V'}
    (hK : Tendsto (fun n => (K n).radius) atTop atTop) (hr' : ∀ n, r ≤ (K n).radius) {F G}
    (hF : IsMapOf V.ends (V.equation 1) {η | (2 : ℝ) • η ∈ B} F)
    (hG : IsMapOf V'.ends (V'.equation 1) {η | (2 : ℝ) • η ∈ B'} G) {χ : ℕ → ℤˣ}
    (hχ : SpincBundle.Continuation.SignsMultiply (fun n => (K n).neck) V.ends V'.ends
      (fun n => (K n).line.ends) χ) :
    ∃ n, IsMapOf (K n).line.ends ((K n).equation hc ((K n).weight 0 0)) ((K n).forms B B')
      (χ n • G ∘ₗ F) := by
  choose g' hg' using fun n =>
    exists_isMapOf h hB hB' (K n) (hr' n) (a := 0) (s := 0) (by simp) (.inl rfl)
  obtain ⟨P, η, hη, hP, rfl⟩ := exists_isFamilyOf hB hF
  obtain ⟨P', η', hη', hP', rfl⟩ := exists_isFamilyOf hB' hG
  choose R ζ hR hRK hζ hRζ hR1 hR2 using fun n => (K n).exists_isHalf hB hB' hη hη' (hg' n)
  have hf (n) := (K n).isFormRange_forms hB hB'
  have hf0 (n) : 0 ∈ (K n).forms B B' := by
    have h1 := ((hf n).eventually_smul_mem SpincBundle.isForm_zero (by simp)).self_of_nhds
    rwa [smul_zero] at h1
  -- small forms keep the allowed pairs
  have hA {n} {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {Q : (K n).line.bundle.Family Λ}
      {ξ} (hξ : ξ ∈ (K n).forms B B')
      (hQ : ∀ l, Q.equation l = ((K n).equation hc ((K n).weight 0 0)).add fun _ => ξ) :
      Q.KeepsAllowed (K n).line.ends := fun l v x hv hx hs ha => by
    have h1 := h (K n) (hr' n) 0 ⟨le_rfl, by norm_num⟩ 0 ⟨le_rfl, zero_le_one⟩ ((1 / 2 : ℝ) • ξ)
      ((hf n).convex.smul_mem_of_zero_mem (hf0 n) hξ ⟨by norm_num, by norm_num⟩)
    rw [smul_smul, mul_one_div_cancel two_ne_zero, one_smul, ← hQ l] at h1
    have h2 := ha (.inl ()) (neg_one_lt_zero (R := ℝ))
    exact Sum.rec (fun _ => h2) fun _ =>
      h1.mem_allowed ⟨hv.isField, hv.equation_eq_zero, rfl⟩ hx hs h2
  have hA' {n ξ} (hξ : (2 : ℝ) • ξ ∈ (K n).forms B B') : ζ n + ξ ∈ (K n).forms B B' := by
    have h1 := (hf n).convex (hζ n) hξ (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num)
      (by norm_num)
    simpa only [smul_smul, one_div, inv_mul_cancel₀ (two_ne_zero (α := ℝ)), one_smul] using h1
  have hM (n) (t : ℝ) (U : Set (ℝ × Y)) (hU : IsClopen U) (hne : U.Nonempty) :
      ∃ x ∈ U, t < (K n).line.ends.time x :=
    (K n).line.ends.isEndSystem.exists_lt_of_exists hU ((K n).line.exists_time_pos hU hne) t
  have hX : IsStretching atTop (fun n => (K n).neck) (SpincBundle.Ends.swap V.ends) V'.ends
      (fun n => (K n).line.ends) R P P' (fun _ _ _ => ((), ())) (fun _ _ => ()) fun _ _ => () :=
    { tendsto := hK
      isNeckOf := fun n => (K n).isNeckOf
      hasOuterEnds := fun n => (K n).hasOuterEnds
      hasRegularEnds := fun n => (hR n).hasRegularEnds SpincBundle.Continuation.isRegular_slices
        (hA (by simpa using hA' (n := n) (ξ := 0) (by simpa using hf0 n)) (hRζ n)) (hM n)
          ((K n).line.bundle.theory.isCondition_of_contDiff contDiff_const)
      hasRegularEnds_left := hP.hasRegularEnds.reorder (W := V.ends)
        (W' := SpincBundle.Ends.swap V.ends) (Equiv.sumComm _ _).bijective
          (by rintro (k | k) <;> rfl) rfl
      hasRegularEnds_right := hP'.hasRegularEnds
      sign_eq_or := .inl fun _ _ => rfl
      exists_isHalf := ⟨0, fun n =>
        ⟨hR1 n, hR2 n, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩⟩ }
  have hQ (n) {ξ : ℝ × Y → PairSpace} (hξ : (K n).line.bundle.IsForm ξ) (l : Unit) :
      (((R n).comp (f := fun _ : Unit => ((), ())) contDiff_const).addForm (b := fun _ => 1)
        contDiff_const hξ).equation l =
          ((K n).equation hc ((K n).weight 0 0)).add fun _ => ζ n + ξ := by
    refine (Equation.mk.injEq ..).mpr ⟨congrArg Equation.metric (hRζ n ((), ())),
      funext₂ fun v x => ?_⟩
    rw [SpincBundle.Family.addForm_term, one_smul]
    exact (congrArg (· + ξ x) (congrFun₂ (congrArg Equation.term (hRζ n ((), ()))) v x)).trans
      (add_assoc _ _ _)
  have hC (n ξ) (hξ : (K n).line.bundle.IsForm ξ) (hξK : tsupport ξ ⊆ (K n).neck.left '' V.core) :
      ∀ᶠ c in 𝓝 (0 : ℝ), c • ξ ∈ {ξ | (2 : ℝ) • ξ ∈ (K n).forms B B'} := by
    refine ((hf n).eventually_smul_mem (hξ.const_smul 2) (((closure_mono
      (Function.support_const_smul_subset _ _)).trans hξK).trans subset_union_left)).mono
        fun c h1 => ?_
    rwa [mem_ofPred, smul_comm]
  -- for a long neck the composite is the map of the joint
  obtain ⟨n, ξ, hξ, -, hξA, h1, h2⟩ := (SpincBundle.Continuation.exists_map_eq_comp hX (by simp)
    (extendsGauge V') hP hP' (hχ hX _ _ (congrArg Equation.metric hη.equation_eq)
      (congrArg Equation.metric hη'.equation_eq)) (fun n => (hR n).hasNecks)
    (fun n => V.isCompact_core.image_of_continuousOn
      ((K n).neck.left.continuousOn.mono fun x hx => (K n).mem_source_left hx.1.2)) hRK
    (fun n _ => (K n).nonempty_inter_interior_left) hC
    (fun n ξ hξ _ hξA => hA (hA' hξA) (hQ n hξ)) 2).exists
  have h3 := (hR n).comp (f := fun _ : Unit => ((), ())) contDiff_const
  have h4 : (((R n).comp (f := fun _ : Unit => ((), ())) contDiff_const).addForm (b := fun _ => 1)
      contDiff_const hξ).IsOver (K n).line.ends :=
    ⟨h3.posDef, h3.exists_endTerm, h3.isInner, h3.disjoint⟩
  exact ⟨n, _, ⟨h4.hasRegularEnds SpincBundle.Continuation.isRegular_slices
    (hA (hA' hξA) (hQ n hξ)) (hM n)
      ((K n).line.bundle.theory.isCondition_of_contDiff contDiff_const), isOpen_univ,
        (toFinite _).isCompact, fun x => (h1 x).mono fun z hz => hz.1, fun _ _ _ => by simp⟩, h4,
          ⟨_, hA' hξA, hQ n hξ ()⟩, h2 _⟩

include hr in
/-- **The map of a joint** is the composite of the maps of the lines up to homotopy and a sign. -/
theorem areHomotopic_comp (J : V.Joint V') (hJ : r ≤ J.radius) {F G g}
    (hF : IsMapOf V.ends (V.equation 1) {η | (2 : ℝ) • η ∈ B} F)
    (hG : IsMapOf V'.ends (V'.equation 1) {η | (2 : ℝ) • η ∈ B'} G)
    (hg : IsMapOf J.line.ends (J.equation hc (J.weight 0 0)) (J.forms B B') g) :
    ∃ χ : ℤˣ, CountedDatum.AreHomotopic E g (χ • G ∘ₗ F) := by
  obtain ⟨K, T, θ, rfl, hr', hK, hT, -, hTg⟩ := exists_joints h hr hB hB' J hJ
  obtain ⟨χ, hχ⟩ := SpincBundle.Continuation.exists_signsMultiply hK (fun n => (K n).isNeckOf)
    fun n => (K n).hasOuterEnds
  obtain ⟨n, h1⟩ := exists_isMapOf_comp h hB hB' hK hr' hF hG hχ
  choose ε hε using fun n => (hT n).exists_hasSign
  have h2 := hTg (s := fun n => ∏ i ∈ Finset.range n, ε i) (fun n => ?_) hg h1
  · exact ⟨_, by rwa [smul_smul] at h2⟩
  · rw [Finset.prod_range_succ, ← mul_assoc, Int.units_mul_self, one_mul]
    exact hε n

end KeepsJoints

end SliceDatum.Line

end FurtherProofs.MonopoleKnot
