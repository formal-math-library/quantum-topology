/-
Intersection graphs with numbered punctures.
-/
import Canon.Models.Published5.MeridionalSurface
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Graphs.Drawing

/-!
# Intersection graphs with numbered punctures

The exteriors of two knots may be one space. Its boundary torus then has two pairs of a longitude
and a meridian. If a meridian of the first knot winds `n` times along the second one, then a
boundary circle of a meridional surface for the first knot meets each one of a surface for the
second knot `|n|` times.

## Main definitions and results

* `Links5.LevelGraph.Winding`: the two tori and the numbers of the punctures in circle order.
* `Links5.LevelGraph.Winding.endpoint`: the common points of the boundary circles, numbered.
* `Links5.LevelGraph.Winding.graphs`: the intersection graphs, from the pairing of these points.
-/

open Set Topology
open Canon.GordonLuecke (CircleLift windingPoint exp_mul_windingPoint_zpow windingLabel
  windingLabel_eq pairing pairing_spec windingLabel_pairing_snd)
open Published5 (MeridionalSurface)
open Published5.MeridionalSurface (IsTransverse IntersectionGraph IntersectionGraphs component)
open scoped Real

noncomputable section

namespace Links5.LevelGraph

/-- The numbers of the positions around a vertex, in the opposite order if `n` is negative. -/
def turn (n : ℤ) (m : ℕ) : Equiv.Perm (ZMod m) :=
  if 0 < n then Equiv.refl _ else Equiv.neg _

/-- Turning twice changes nothing. -/
@[simp] theorem turn_turn (n : ℤ) (m : ℕ) (i : ZMod m) : turn n m (turn n m i) = i := by
  by_cases h : 0 < n <;> simp [turn, h]

/-- The number of a turned position. -/
theorem turn_intCast (n : ℤ) (m : ℕ) (k : ℤ) :
    turn n m k = ((if 0 < n then k else -k : ℤ) : ZMod m) := by
  by_cases h : 0 < n <;> simp [turn, h]

/-- The positions around the vertices, turned if the winding number is negative. -/
def turnEnds (n : ℤ) (V : Type*) (m : ℕ) : Equiv.Perm (V × ZMod m) :=
  (Equiv.refl V).prodCongr (turn n m)

/-- Turning twice changes nothing. -/
@[simp] theorem turnEnds_turnEnds (n : ℤ) {V : Type*} {m : ℕ} (d : V × ZMod m) :
    turnEnds n V m (turnEnds n V m d) = d := Prod.ext rfl (turn_turn n m d.2)

/-- Turning keeps the vertex. -/
@[simp] theorem turnEnds_fst (n : ℤ) {V : Type*} {m : ℕ} (d : V × ZMod m) :
    (turnEnds n V m d).1 = d.1 := rfl

/-- Turning on the positions. -/
@[simp] theorem turnEnds_snd (n : ℤ) {V : Type*} {m : ℕ} (d : V × ZMod m) :
    (turnEnds n V m d).2 = turn n m d.2 := rfl

variable {M M' X : Type*} [TopologicalSpace M] [TopologicalSpace M'] [TopologicalSpace X]
  {ν : Circle × ℂ → M} {ν' : Circle × ℂ → M'}

/-- On the boundary torus the meridians of the first knot wind `n` times along the second one, and
the angles `a` and `b` number the punctures of two meridional surfaces in circle order. -/
structure Winding (P : MeridionalSurface ν X) (Q : MeridionalSurface ν' X) (n : ℤ)
    (Z W : Finset Circle) (a b : ℤ → ℝ) : Prop where
  ne_zero : n ≠ 0
  torus_eq : ∀ z u : Circle, P.torus (z, u) = Q.torus (z * u ^ n, u)
  lift : CircleLift Z a
  lift' : CircleLift W b
  mem_punctures_iff : ∀ z, z ∈ P.punctures ↔ z ∈ Z
  mem_punctures_iff' : ∀ z, z ∈ Q.punctures ↔ z ∈ W

namespace Winding

variable {P : MeridionalSurface ν X} {Q : MeridionalSurface ν' X} {n : ℤ} {Z W : Finset Circle}
  {a b : ℤ → ℝ}
  (h : Winding P Q n Z W a b)

include h in
/-- The same with the surfaces exchanged. -/
theorem symm : Winding Q P (-n) W Z b a where
  ne_zero := neg_ne_zero.2 h.ne_zero
  torus_eq z u := by
    rw [h.torus_eq, mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
  lift := h.lift'
  lift' := h.lift
  mem_punctures_iff := h.mem_punctures_iff'
  mem_punctures_iff' := h.mem_punctures_iff

variable [NeZero Z.card] [NeZero W.card] {N : ℕ}

/-- The numbers of the punctures. -/
def puncture : ZMod Z.card ≃ P.punctures :=
  Equiv.ofBijective
    (fun i => ⟨Circle.exp (a i.val), (h.mem_punctures_iff _).2 (h.lift.mem _)⟩)
    ⟨fun i j hij => by simpa [h.lift.exp_eq_iff] using hij, fun z => by
      obtain ⟨k, hk⟩ := h.lift.range_exp.symm.subset ((h.mem_punctures_iff _).1 z.2)
      exact ⟨k, Subtype.ext (hk ▸ h.lift.exp_eq_iff.2 (by simp))⟩⟩

omit [NeZero W.card] in
/-- The puncture with a given number. -/
@[simp] theorem coe_puncture (i : ZMod Z.card) : (h.puncture i : Circle) = Circle.exp (a i.val) :=
  rfl

/-- The common point of two boundary circles with a given number. -/
def endpoint (_ : Winding P Q n Z W a b) (d : ZMod Z.card × ZMod (N * W.card)) : X :=
  P.torus (Circle.exp (a d.1.val), windingPoint b n (a d.1.val) d.2.val)

omit [NeZero Z.card] [NeZero W.card] in
/-- The place of a common point on the second torus. -/
theorem endpoint_eq (d : ZMod Z.card × ZMod (N * W.card)) : h.endpoint d =
    Q.torus (Circle.exp (b d.2.val), windingPoint b n (a d.1.val) d.2.val) := by
  rw [endpoint, h.torus_eq, exp_mul_windingPoint_zpow b h.ne_zero]

/-- These are all the points of the boundary on both surfaces. -/
theorem range_endpoint (hN : n.natAbs = N) :
    range (h.endpoint : ZMod Z.card × ZMod (N * W.card) → X) =
      P.surface ∩ Q.surface ∩ TopManifold.boundary 3 X := by
  ext x
  constructor
  · rintro ⟨d, rfl⟩
    refine ⟨⟨(P.torus_mem_surface_iff _ _).2 ((h.mem_punctures_iff _).2 (h.lift.mem _)), ?_⟩,
      P.torus_mem_boundary _⟩
    rw [h.endpoint_eq]
    exact (Q.torus_mem_surface_iff _ _).2 ((h.mem_punctures_iff' _).2 (h.lift'.mem _))
  · rintro ⟨⟨hP, hQ⟩, hx⟩
    obtain ⟨⟨z, u⟩, rfl⟩ := P.exists_torus_eq hx
    rw [h.torus_eq] at hQ
    obtain ⟨d, hd⟩ := (Canon.GordonLuecke.windingEquiv h.lift' h.lift h.ne_zero hN).surjective
      ⟨(z, u), (h.mem_punctures_iff _).1 ((P.torus_mem_surface_iff _ _).1 hP),
        (h.mem_punctures_iff' _).1 ((Q.torus_mem_surface_iff _ _).1 hQ)⟩
    exact ⟨d, congrArg (fun p => P.torus p) (congrArg Subtype.val hd)⟩

omit [NeZero Z.card] [NeZero W.card] in
include h in
/-- The angles of the common points around a puncture increase with the positions. -/
theorem strictMono_angle (c : ℝ) :
    StrictMono fun k : ℤ => (b (if 0 < n then k else -k) - c) / n := by
  intro j k hjk
  rcases h.ne_zero.lt_or_gt with hn | hn
  · have h1 := h.lift'.strictMono (neg_lt_neg hjk)
    have hn' : (n : ℝ) < 0 := Int.cast_lt_zero.2 hn
    simp only [hn.not_gt, if_false]
    exact (div_lt_div_right_of_neg hn').2 (by linarith)
  · have h1 := h.lift'.strictMono hjk
    have hn' : (0 : ℝ) < n := Int.cast_pos.2 hn
    simp only [hn, if_true]
    exact div_lt_div_of_pos_right (by linarith) hn'

omit [NeZero Z.card] [NeZero W.card] in
include h in
/-- After `|n|` times the number of punctures the common points repeat. -/
theorem angle_add (hN : n.natAbs = N) (c : ℝ) (k : ℤ) :
    (b (if 0 < n then k + (N * W.card : ℕ) else -(k + (N * W.card : ℕ))) - c) / n =
      (b (if 0 < n then k else -k) - c) / n + 2 * π := by
  have hn' : (n : ℝ) ≠ 0 := Int.cast_ne_zero.2 h.ne_zero
  subst hN
  rcases h.ne_zero.lt_or_gt with hn | hn
  · simp only [hn.not_gt, if_false]
    rw [show -(k + ((n.natAbs * W.card : ℕ) : ℤ)) = -k + n * W.card by
      push_cast
      rw [abs_of_neg hn]
      ring, h.lift'.add_mul_card]
    field_simp
    ring
  · simp only [hn, if_true]
    rw [show k + ((n.natAbs * W.card : ℕ) : ℤ) = k + n * W.card by
      push_cast
      rw [abs_of_pos hn], h.lift'.add_mul_card]
    field_simp
    ring

/-- The common point at a position. -/
theorem endpoint_turn (hN : n.natAbs = N) (v : ZMod Z.card) (k : ℤ) :
    h.endpoint (v, turn n (N * W.card) k) =
      P.torus (h.puncture v, Circle.exp ((b (if 0 < n then k else -k) - a v.val) / n)) := by
  subst hN
  have : NeZero n.natAbs := ⟨Int.natAbs_ne_zero.2 h.ne_zero⟩
  rw [turn_intCast, endpoint]
  congr 2
  exact (h.lift'.windingPoint_eq_iff h.ne_zero _).2 (by simp)

include h in
omit [NeZero Z.card] in
/-- The puncture of the second surface at a position. -/
theorem exp_windingLabel [NeZero N] (i : ZMod (N * W.card)) :
    Circle.exp (b (windingLabel N W.card i).val) = Circle.exp (b i.val) := by
  rw [h.lift'.exp_eq_iff, windingLabel_eq]
  simp

omit [NeZero Z.card] [NeZero W.card] in
include h in
/-- A boundary circle runs along the second knot in the sense in which it winds along it. -/
theorem eventually_torus_eq {z w w' y : Circle} (hy : P.torus (z, w) = Q.torus (y, w')) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∃ t ∈ Ico 0 π, ∃ w', P.torus (z, w * Circle.exp s) =
      Q.torus (y * Circle.exp ((if 0 < n then 1 else -1 : ℤˣ) * SignType.sign s * t), w') := by
  rw [h.torus_eq] at hy
  have hy : z * w ^ n = y := congrArg Prod.fst (Q.injective_torus hy)
  have h1 : Continuous fun s : ℝ => |n * s| := by fun_prop
  filter_upwards [(h1.tendsto' 0 0 (by simp)).eventually (gt_mem_nhds Real.pi_pos)] with s hs
  refine ⟨|n * s|, ⟨abs_nonneg _, hs⟩, w * Circle.exp s, ?_⟩
  rw [h.torus_eq, mul_zpow, ← mul_assoc, hy, ← Circle.exp_intCast_mul, abs_mul, mul_assoc,
    mul_left_comm _ |(n : ℝ)|, sign_mul_abs, ← mul_assoc]
  congr 5
  rcases h.ne_zero.lt_or_gt with hn | hn
  · rw [if_neg hn.not_gt, abs_of_neg (Int.cast_lt_zero.2 hn)]
    simp
  · rw [if_pos hn, abs_of_pos (Int.cast_pos.2 hn)]
    simp

/-- The intersection graph on the first surface. -/
def graph [NeZero N] (hN : n.natAbs = N) (ht : IsTransverse P Q)
    (flip : ZMod Z.card × ZMod (N * W.card) → ZMod Z.card × ZMod (N * W.card))
    (hne : ∀ d, flip d ≠ d)
    (hcomp : ∀ d, component P Q (h.endpoint d) ∩ TopManifold.boundary 3 X =
      {h.endpoint d, h.endpoint (flip d)}) :
    IntersectionGraph P Q (ZMod Z.card) (N * W.card) where
  isTransverse := ht
  puncture := h.puncture
  label i := h.symm.puncture (windingLabel _ _ (turn n _ i))
  endpoint d := h.endpoint (turnEnds n _ _ d)
  range_endpoint := by
    rw [← h.range_endpoint hN]
    exact (turnEnds n _ _).surjective.range_comp h.endpoint
  exists_angle v := ⟨fun k => (b (if 0 < n then k else -k) - a v.val) / n, h.strictMono_angle _,
    fun k => ⟨h.angle_add hN _ k, h.endpoint_turn hN v k⟩⟩
  exists_eq_torus v i := by
    refine ⟨windingPoint b n (a v.val) (turn n _ i).val, ?_⟩
    rw [coe_puncture, h.exp_windingLabel]
    exact h.endpoint_eq _
  exists_sense := ⟨if 0 < n then 1 else -1, fun v i w hw => by
    refine h.eventually_torus_eq (w' := windingPoint b n (a v.val) (turn n _ i).val)
      (hw.symm.trans ?_)
    rw [coe_puncture, h.exp_windingLabel]
    exact h.endpoint_eq _⟩
  partner d := turnEnds n _ _ (flip (turnEnds n _ _ d))
  partner_ne d hd := hne _ ((turnEnds n _ _).injective (hd.trans (turnEnds_turnEnds n d).symm))
  component_inter d := by
    rw [hcomp]
    simp

variable {k : ℤ} (h : Winding P Q (-k) Z W a b) (h' : Winding Q P k W Z b a)

/-- The two numbers of a common point. -/
theorem endpoint_pairing (d : ZMod W.card × ZMod (k.natAbs * Z.card)) :
    h.endpoint (pairing h.lift h.lift' h'.ne_zero d) = h'.endpoint d := by
  have : NeZero k.natAbs := ⟨Int.natAbs_ne_zero.2 h'.ne_zero⟩
  rw [h.endpoint_eq, (pairing_spec h.lift h.lift' h'.ne_zero d).2, ← h.exp_windingLabel,
    windingLabel_pairing_snd]
  rfl

/-- The two intersection graphs, from the pairing of the ends of the arcs. -/
def graphs [NeZero k.natAbs] (ht : IsTransverse P Q)
    (flip : ZMod Z.card × ZMod (k.natAbs * W.card) → ZMod Z.card × ZMod (k.natAbs * W.card))
    (flip' : ZMod W.card × ZMod (k.natAbs * Z.card) → ZMod W.card × ZMod (k.natAbs * Z.card))
    (hne : ∀ d, flip d ≠ d)
    (hpair : ∀ d, pairing h.lift h.lift' h'.ne_zero (flip' d) =
      flip (pairing h.lift h.lift' h'.ne_zero d))
    (hcomp : ∀ d, component P Q (h.endpoint d) ∩ TopManifold.boundary 3 X =
      {h.endpoint d, h.endpoint (flip d)}) :
    IntersectionGraphs P Q (ZMod Z.card) (ZMod W.card) (k.natAbs * W.card)
      (k.natAbs * Z.card) where
  graph := h.graph (Int.natAbs_neg k) ht flip hne hcomp
  dual := h'.graph rfl ht.symm flip' (fun d hd => hne _ (by rw [← hpair, hd])) fun d => by
    rw [← h.endpoint_pairing h', ← h.endpoint_pairing h', hpair, ← hcomp]
    simp only [component, inter_comm]

end Winding

end Links5.LevelGraph

end
