/-
Moving legs from one member of an ambiently isotopic family to another.
-/
import Canon.Lemmas.SurfaceKnot.Colouring
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Affine.AddTorsor

/-!
# Moving legs along an ambient isotopy

An ambient isotopy carries a leg of one time to a leg of another, after a piece at its end has
been added along which the isotopy is undone.  The result depends continuously on the leg and
on both times, so it is functorial up to homotopy of legs.

## Main definitions

* `SurfaceKnot.Family.Ambient.move`: the homeomorphism from one time to another.
* `SurfaceKnot.Family.IsBelow`: the surfaces of a set of times lie below a height.
* `SurfaceKnot.Family.Ambient.transfer`: the moved leg.

## Main results

* `SurfaceKnot.Family.Ambient.joined_transfer_self`, `joined_transfer_transfer`: functoriality.
* `SurfaceKnot.Family.Ambient.joined_transfer_of_family`: the moved start of a continuous family
  of legs is homotopic to its end.
-/

noncomputable section

open Set Filter Topology unitInterval

namespace SurfaceKnot

/-- A number clamped to the unit interval. -/
def clamp (x : ℝ) : I := Set.projIcc 0 1 zero_le_one x

@[fun_prop]
theorem continuous_clamp : Continuous clamp := continuous_projIcc (h := zero_le_one)

theorem coe_clamp (x : ℝ) : (clamp x : ℝ) = max 0 (min 1 x) := rfl

theorem clamp_of_one_le {x : ℝ} (h : 1 ≤ x) : clamp x = 1 := Set.projIcc_of_right_le _ h

theorem clamp_of_le_zero {x : ℝ} (h : x ≤ 0) : clamp x = 0 := Set.projIcc_of_le_left _ h

theorem clamp_ne_zero {x : ℝ} (h : 0 < x) : clamp x ≠ 0 := fun h0 => by
  have := congrArg Subtype.val h0
  rw [coe_clamp] at this
  rw [max_eq_right (le_min zero_le_one h.le)] at this
  exact (lt_min one_pos h).ne' this

/-- Legs joined by a continuous family of legs are joined. -/
theorem Leg.joined_of_family {S : Set E4} {R : ℝ} {γ γ' : Leg S R} (F : I → I → E4)
    (hF : Continuous fun p : I × I => F p.1 p.2)
    (hleg : ∀ r, IsLeg S R ⟨F r, hF.comp (Continuous.prodMk_right r)⟩)
    (h0 : ∀ s, F 0 s = γ.1 s) (h1 : ∀ s, F 1 s = γ'.1 s) : Joined γ γ' := by
  let G : C(I, C(I, E4)) := (⟨fun p : I × I => F p.1 p.2, hF⟩ : C(I × I, E4)).curry
  exact ⟨{
    toFun := fun r => ⟨G r, hleg r⟩
    continuous_toFun := G.continuous.subtype_mk _
    source' := Subtype.ext (ContinuousMap.ext h0)
    target' := Subtype.ext (ContinuousMap.ext h1) }⟩

variable {M : Type*} [TopologicalSpace M] {A : Atlas M}

namespace Family

variable {e : Family A}

/-- The surfaces at the times of `J` lie at heights at most `R`. -/
def IsBelow (e : Family A) (J : Set ℝ) (R : ℝ) : Prop := ∀ t ∈ J, ∀ a, e.level t a ≤ R

theorem IsBelow.notMem_surface {J : Set ℝ} {R t : ℝ} (h : e.IsBelow J R) (ht : t ∈ J) {y : E4}
    (hy : R < lastCoord y) : y ∉ e.surface t := by
  rintro ⟨a, rfl⟩
  exact absurd hy (not_lt.2 (h t ht a))

/-- A bound on the heights of a family over a compact set of times. -/
theorem exists_isBelow [CompactSpace M] (e : Family A) {J : Set ℝ} (hJ : IsCompact J) :
    ∃ R, e.IsBelow J R := by
  obtain ⟨R, hR⟩ := ((hJ.prod isCompact_univ).image e.continuous_level).bddAbove
  exact ⟨R, fun t ht a => hR ⟨(t, a), ⟨ht, mem_univ a⟩, rfl⟩⟩

namespace Ambient

variable (H : e.Ambient)

/-- The homeomorphism of the ambient isotopy from the time `a` to the time `b`. -/
def move (a b : ℝ) (y : E4) : E4 := H.toHomeo b ((H.toHomeo a).symm y)

theorem continuous_move : Continuous fun p : ℝ × ℝ × E4 => H.move p.1 p.2.1 p.2.2 :=
  H.continuous_uncurry.comp (continuous_snd.fst.prodMk
    (H.continuous_symm.comp (continuous_fst.prodMk continuous_snd.snd)))

/-- Composing with `move` keeps continuity. -/
@[fun_prop]
theorem continuous_move' {T : Type*} [TopologicalSpace T] {a b : T → ℝ} {y : T → E4}
    (ha : Continuous a) (hb : Continuous b) (hy : Continuous y) :
    Continuous fun x => H.move (a x) (b x) (y x) :=
  H.continuous_move.comp (ha.prodMk (hb.prodMk hy))

@[simp] theorem move_self (a : ℝ) (y : E4) : H.move a a y = y :=
  (H.toHomeo a).apply_symm_apply y

theorem move_toFun (a b : ℝ) (x : M) : H.move a b (e.toFun a x) = e.toFun b x := by
  rw [move, ← H.apply_eq a x, Homeomorph.symm_apply_apply, H.apply_eq]

theorem move_move (a b c : ℝ) (y : E4) : H.move b c (H.move a b y) = H.move a c y := by
  simp [move]

theorem move_mem_surface_iff (a b : ℝ) (y : E4) :
    H.move a b y ∈ e.surface b ↔ y ∈ e.surface a := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, by rw [← H.move_toFun b a x, hx, H.move_move, H.move_self]⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x, (H.move_toFun a b x).symm⟩

/-- The time of the isotopy at a parameter of a moved leg. -/
def legTime (a b : ℝ) (s : I) : ℝ := a + (b - a) * (clamp (2 * (s : ℝ) - 1) : ℝ)

/-- A leg moved from the time `a` to the time `b`: the moved leg followed by the track of its
end point. -/
def transferFun (a b : ℝ) (γ : C(I, E4)) (s : I) : E4 :=
  H.move (legTime a b s) b (γ (clamp (2 * (s : ℝ))))

theorem continuous_transferFun :
    Continuous fun p : (ℝ × ℝ × C(I, E4)) × I => H.transferFun p.1.1 p.1.2.1 p.1.2.2 p.2 := by
  refine H.continuous_move' ?_ continuous_fst.snd.fst ?_
  · unfold legTime; fun_prop
  · exact continuous_eval.comp (continuous_fst.snd.snd.prodMk (by fun_prop))

/-- The moved leg as a map. -/
def transferMap (a b : ℝ) (γ : C(I, E4)) : C(I, E4) :=
  ⟨H.transferFun a b γ, H.continuous_transferFun.comp (Continuous.prodMk_right (a, b, γ))⟩

theorem continuous_transferMap :
    Continuous fun p : ℝ × ℝ × C(I, E4) => H.transferMap p.1 p.2.1 p.2.2 :=
  (⟨_, H.continuous_transferFun⟩ : C((ℝ × ℝ × C(I, E4)) × I, E4)).curry.continuous

variable {J : Set ℝ} {R : ℝ}

theorem isLeg_transferMap (hJ : Convex ℝ J) (hR : e.IsBelow J R) {a b : ℝ} (ha : a ∈ J)
    (hb : b ∈ J) {γ : C(I, E4)} (hγ : IsLeg (e.surface a) R γ) :
    IsLeg (e.surface b) R (H.transferMap a b γ) := by
  have hend : clamp (2 * ((1 : I) : ℝ) - 1) = 1 := clamp_of_one_le (by simp; norm_num)
  have hend' : clamp (2 * ((1 : I) : ℝ)) = 1 := clamp_of_one_le (by simp)
  refine ⟨?_, ?_, fun s hs hmem => ?_⟩
  · show H.transferFun a b γ 0 ∈ _
    simp only [transferFun, legTime, Icc.coe_zero, mul_zero, zero_sub,
      clamp_of_le_zero (show (-1 : ℝ) ≤ 0 by norm_num), clamp_of_le_zero le_rfl, mul_zero, add_zero]
    exact (H.move_mem_surface_iff _ _ _).2 hγ.1
  · show R < lastCoord (H.transferFun a b γ 1)
    rw [transferFun, legTime, hend, hend']
    simpa using hγ.2.1
  · change H.transferFun a b γ s ∈ e.surface b at hmem
    rw [transferFun, H.move_mem_surface_iff] at hmem
    rcases le_or_gt (2 * (s : ℝ)) 1 with h | h
    · rw [legTime, clamp_of_le_zero (by linarith)] at hmem
      simp at hmem
      exact hγ.2.2 _ (clamp_ne_zero (by
        have : (s : ℝ) ≠ 0 := fun h0 => hs (Subtype.ext h0)
        have := lt_of_le_of_ne s.2.1 this.symm
        linarith)) hmem
    · rw [clamp_of_one_le h.le] at hmem
      refine hR.notMem_surface ?_ hγ.2.1 hmem
      have := (clamp (2 * (s : ℝ) - 1)).2
      have := hJ.add_smul_sub_mem ha hb this
      rwa [smul_eq_mul, mul_comm] at this

variable (hJ : Convex ℝ J) (hR : e.IsBelow J R)

/-- A leg of the time `a` moved to the time `b`. -/
def transfer {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J) (γ : Leg (e.surface a) R) :
    Leg (e.surface b) R :=
  ⟨H.transferMap a b γ.1, H.isLeg_transferMap hJ hR ha hb γ.2⟩

theorem continuous_transfer {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J) :
    Continuous (H.transfer hJ hR ha hb) :=
  (H.continuous_transferMap.comp (continuous_const.prodMk
    (continuous_const.prodMk continuous_subtype_val))).subtype_mk _

/-- Moving keeps joined legs joined. -/
theorem joined_transfer {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J) {γ γ' : Leg (e.surface a) R}
    (h : Joined γ γ') : Joined (H.transfer hJ hR ha hb γ) (H.transfer hJ hR ha hb γ') :=
  h.map (H.continuous_transfer hJ hR ha hb)

/-- Moving a leg to its own time gives a homotopic leg. -/
theorem joined_transfer_self {a : ℝ} (ha : a ∈ J) (γ : Leg (e.surface a) R) :
    Joined (H.transfer hJ hR ha ha γ) γ := by
  refine Leg.joined_of_family (fun r s => γ.1 (clamp ((2 - (r : ℝ)) * (s : ℝ))))
    (γ.1.continuous.comp (by fun_prop)) (fun r => ⟨?_, ?_, fun s hs => γ.2.2.2 _ ?_⟩)
    (fun s => ?_) fun s => ?_
  · show γ.1 (clamp _) ∈ e.surface a
    simp only [Icc.coe_zero, mul_zero, clamp_of_le_zero le_rfl]
    exact γ.2.1
  · show R < lastCoord (γ.1 (clamp _))
    rw [clamp_of_one_le (by have := r.2.2; simp; linarith)]
    exact γ.2.2.1
  · exact clamp_ne_zero (mul_pos (by have := r.2.2; linarith)
      (lt_of_le_of_ne s.2.1 fun h0 => hs (Subtype.ext h0.symm)))
  · show γ.1 _ = H.transferFun a a γ.1 s
    simp [transferFun, legTime]
  · congr 1
    apply Subtype.ext
    rw [coe_clamp]
    have h0 := s.2.1
    have h1 := s.2.2
    simp only [Icc.coe_one]
    norm_num [h0, h1]

/-- The moved start of a continuous family of legs is homotopic to its end. -/
theorem joined_transfer_of_family (τ : I → ℝ) (hτ : Continuous τ) (hτJ : ∀ r, τ r ∈ J)
    (F : I → C(I, E4)) (hF : Continuous F) (hleg : ∀ r, IsLeg (e.surface (τ r)) R (F r)) :
    Joined (H.transfer hJ hR (hτJ 0) (hτJ 1) ⟨F 0, hleg 0⟩) ⟨F 1, hleg 1⟩ := by
  refine Joined.trans ⟨{
    toFun := fun r => H.transfer hJ hR (hτJ r) (hτJ 1) ⟨F r, hleg r⟩
    continuous_toFun := (H.continuous_transferMap.comp
      (hτ.prodMk (continuous_const.prodMk hF))).subtype_mk _
    source' := rfl
    target' := rfl }⟩ (H.joined_transfer_self hJ hR (hτJ 1) _)

/-- The moved start of a continuous family of legs is homotopic to its end, with given end
times. -/
theorem joined_transfer_of_family_of_eq {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J) (τ : I → ℝ)
    (hτ : Continuous τ) (hτJ : ∀ r, τ r ∈ J) (hτ0 : τ 0 = a) (hτ1 : τ 1 = b)
    (F : I → C(I, E4)) (hF : Continuous F) (hleg : ∀ r, IsLeg (e.surface (τ r)) R (F r))
    (γ : Leg (e.surface a) R) (γ' : Leg (e.surface b) R) (h0 : γ.1 = F 0) (h1 : γ'.1 = F 1) :
    Joined (H.transfer hJ hR ha hb γ) γ' := by
  subst hτ0 hτ1
  obtain rfl : γ = ⟨F 0, hleg 0⟩ := Subtype.ext h0
  obtain rfl : γ' = ⟨F 1, hleg 1⟩ := Subtype.ext h1
  exact H.joined_transfer_of_family hJ hR τ hτ hτJ F hF hleg

/-- Moving in two steps gives a homotopic leg. -/
theorem joined_transfer_transfer {a b c : ℝ} (ha : a ∈ J) (hb : b ∈ J) (hc : c ∈ J)
    (γ : Leg (e.surface a) R) :
    Joined (H.transfer hJ hR hb hc (H.transfer hJ hR ha hb γ)) (H.transfer hJ hR ha hc γ) := by
  have hmem : ∀ r : I, b + (c - b) * (r : ℝ) ∈ J := fun r => by
    have := hJ.add_smul_sub_mem hb hc r.2
    rwa [smul_eq_mul, mul_comm] at this
  have h := H.joined_transfer_of_family_of_eq hJ hR hb hc (fun r : I => b + (c - b) * (r : ℝ))
    (by fun_prop) hmem (by simp) (by simp) (fun r => H.transferMap a (b + (c - b) * (r : ℝ)) γ.1)
    (H.continuous_transferMap.comp (continuous_const.prodMk
      (Continuous.prodMk (by fun_prop) continuous_const)))
    (fun r => H.isLeg_transferMap hJ hR ha (hmem r) γ.2)
    (H.transfer hJ hR ha hb γ) (H.transfer hJ hR ha hc γ) (by simp [transfer]) (by simp [transfer])
  exact h

end Ambient

end Family

end SurfaceKnot
