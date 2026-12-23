import Canon.Other.Proofs.Lemmas.Knot.ConnectedSumSurface.SeamedSurface
import Canon.Other.Proofs.Lemmas.Manifold.Surface.LevelCopies

/-!
# Parallel copies of a line surface

An even number `L` of copies of a line surface at the levels `(2 j + 1 - L) / (2 L)` of its product
neighbourhood, with alternating normals, is a line surface with `L` times as many lines, shifted by
half a gap, and with alternating speeds on them. The copies are injective on fundamental groups
and boundary injective when the surface is.

## Main results

* `Canon.ConnectedSumSurface.LineSurface.exists_copies`
-/

noncomputable section

open Set Filter Topology
open scoped Real unitInterval
open Canon.TorusExamples (expPair continuous_expPair)
open Path.Homotopic.Quotient (mk_trans mk_symm trans_assoc trans_symm trans_refl)

namespace Canon.ConnectedSumSurface.LineSurface

/-- The levels of `L` evenly spaced copies. -/
def copyLevels (L : ℕ) : Set (Ioo (-1 : ℝ) 1) :=
  Subtype.val ⁻¹' ((fun j : ℕ => (2 * (j : ℝ) + 1 - L) / (2 * L)) '' Iio L)

/-- There are finitely many levels. -/
theorem finite_copyLevels (L : ℕ) : (copyLevels L).Finite :=
  ((finite_Iio L).image _).preimage Subtype.val_injective.injOn

/-- The levels stay half a spacing inside the middle half. -/
theorem abs_le_of_mem_copyLevels {L : ℕ} {l : Ioo (-1 : ℝ) 1} (h : l ∈ copyLevels L) :
    |(l : ℝ)| ≤ 1 / 2 - 1 / (2 * L) := by
  obtain ⟨j, hj, hl : _ = (l : ℝ)⟩ := h
  have hj' : (j : ℝ) + 1 ≤ L := by exact_mod_cast Nat.succ_le_of_lt (mem_Iio.1 hj)
  have hL : (0 : ℝ) < L := lt_of_lt_of_le (by positivity) hj'
  rw [← hl, show (1 : ℝ) / 2 - 1 / (2 * L) = (L - 1) / (2 * L) by field_simp, abs_div,
    abs_of_pos (show (0 : ℝ) < 2 * L by positivity)]
  gcongr
  exact abs_le.2 ⟨by linarith [j.cast_nonneg (α := ℝ)], by linarith⟩

/-- The signs of the normals are signs. -/
theorem abs_sin_of_mem_copyLevels {L : ℕ} (hL : Even L) {l : Ioo (-1 : ℝ) 1}
    (h : l ∈ copyLevels L) : |Real.sin (π * L * l)| = 1 := by
  obtain ⟨j, hj, hl : _ = (l : ℝ)⟩ := h
  obtain ⟨i, rfl⟩ := hL
  have hi : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 fun h => by simp [h] at hj
  rw [← hl, show π * ((i + i : ℕ) : ℝ) * ((2 * (j : ℝ) + 1 - (i + i : ℕ)) /
      (2 * ((i + i : ℕ) : ℝ))) = ((j - i : ℤ) : ℝ) * π + π / 2 by
        push_cast; field_simp; ring,
    Real.sin_add_pi_div_two, Real.abs_cos_int_mul_pi]

variable {X : Type} [TopologicalSpace X] (P₀ : LineSurface X)

/-- The slope times the number of lines is an integer. -/
theorem exists_int_slope : ∃ c : ℤ, P₀.slope * P₀.num = c := by
  have hp : expPair ((0 : ℝ) + 2 * π, P₀.shape 0) = expPair ((0 : ℝ), P₀.shape 0) :=
    Prod.ext (Circle.exp_add_two_pi 0) rfl
  have h := (P₀.mem_iff ((0 : ℝ), P₀.shape 0)).2 ⟨0, by simp⟩
  rw [← hp] at h
  obtain ⟨k, hk⟩ := (P₀.mem_iff _).1 h
  simp only [P₀.shape_add] at hk
  refine ⟨-k, mul_right_cancel₀ Real.two_pi_pos.ne' ?_⟩
  have hN : (P₀.num : ℝ) ≠ 0 := Nat.cast_ne_zero.2 P₀.num_pos.ne'
  have : (k : ℝ) * (2 * π / P₀.num) = -(2 * π * P₀.slope) := by linarith
  rw [← mul_div_assoc, div_eq_iff hN] at this
  push_cast
  linarith

/-- The height of a copy: it is `±1` on the copies, with alternating signs. -/
def copyWave (L : ℕ) (w : ℝ × ℝ) : ℝ :=
  Real.cos (P₀.num * L / 2 * (w.2 - (P₀.shape w.1 + π / (P₀.num * L))))

/-- The wave has the periods of the torus. -/
theorem copyWave_congr {L : ℕ} (hL : Even L) {w w' : ℝ × ℝ} (h : expPair w = expPair w') :
    P₀.copyWave L w = P₀.copyWave L w' := by
  obtain ⟨a, ha⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst h)
  obtain ⟨b, hb⟩ := Circle.exp_eq_exp.1 (congrArg Prod.snd h)
  obtain ⟨c, hc⟩ := P₀.exists_int_slope
  obtain ⟨i, rfl⟩ := hL
  rw [copyWave, copyWave, ← Real.cos_add_int_mul_two_pi
    (P₀.num * (i + i : ℕ) / 2 * (w'.2 - (P₀.shape w'.1 + π / (P₀.num * (i + i : ℕ)))))
    (i * (P₀.num * b - a * c))]
  congr 1
  rw [ha, hb, P₀.shape_add_int]
  push_cast
  rw [← hc]
  ring

/-- The speed of the copies on the torus. -/
def copySpeed (L : ℕ) (κ : ℝ) (z : Torus) : ℝ :=
  κ * P₀.copyWave L ((z.1 : ℂ).arg, (z.2 : ℂ).arg)

/-- The speed of the copies at a point of the plane. -/
theorem copySpeed_expPair {L : ℕ} (hL : Even L) (κ : ℝ) (w : ℝ × ℝ) :
    P₀.copySpeed L κ (expPair w) = κ * P₀.copyWave L w := by
  rw [copySpeed, P₀.copyWave_congr hL (w := (((expPair w).1 : ℂ).arg, ((expPair w).2 : ℂ).arg))
    (w' := w) (Prod.ext (Circle.exp_arg _) (Circle.exp_arg _))]

/-- The speed of the copies is continuous. -/
theorem continuous_copySpeed {L : ℕ} (hL : Even L) (κ : ℝ) :
    Continuous (P₀.copySpeed L κ) := by
  have hq : IsOpenQuotientMap expPair := IsOpenQuotientMap.prodMap
    ⟨fun z => ⟨(z : ℂ).arg, Circle.exp_arg z⟩, Circle.exp.continuous,
      Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap⟩
    ⟨fun z => ⟨(z : ℂ).arg, Circle.exp_arg z⟩, Circle.exp.continuous,
      Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap⟩
  refine hq.isQuotientMap.continuous_iff.2 ?_
  rw [show P₀.copySpeed L κ ∘ expPair = fun w => κ * P₀.copyWave L w from
    funext (P₀.copySpeed_expPair hL κ)]
  unfold copyWave
  fun_prop

variable (hspeed : ∀ z, P₀.torus z ∈ P₀.carrier → |P₀.speed z| = 2 * π / P₀.num)

include hspeed in
/-- Over a point of the trace the copies have the speed of the surface, up to the alternating
sign. -/
theorem copySpeed_shift {L : ℕ} (hL : Even L) (hL0 : 0 < L) (κ : ℝ) {z : Torus}
    (hz : P₀.torus z ∈ P₀.carrier) (l : ℝ) :
    P₀.copySpeed L κ (z.1, z.2 * Circle.exp (P₀.speed z * l)) =
      κ * (P₀.speed z / (2 * π / P₀.num)) * Real.sin (π * L * l) := by
  have hze : expPair ((z.1 : ℂ).arg, (z.2 : ℂ).arg) = z :=
    Prod.ext (Circle.exp_arg _) (Circle.exp_arg _)
  obtain ⟨k, hk⟩ := (P₀.mem_iff _).1 (by rwa [hze])
  simp only at hk
  obtain ⟨i, rfl⟩ := hL
  have hi : 0 < i := by omega
  rw [show (z.1, z.2 * Circle.exp (P₀.speed z * l)) =
    expPair ((z.1 : ℂ).arg, (z.2 : ℂ).arg + P₀.speed z * l) by
      simp [expPair, Circle.exp_add, Circle.exp_arg], P₀.copySpeed_expPair ⟨i, rfl⟩, mul_assoc]
  congr 1
  have hN : (P₀.num : ℝ) ≠ 0 := Nat.cast_ne_zero.2 P₀.num_pos.ne'
  have hi' : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hi.ne'
  set ε := P₀.speed z / (2 * π / P₀.num)
  have hε : ε = 1 ∨ ε = -1 := by
    rw [← abs_eq one_pos.le, abs_div, hspeed z hz, abs_of_pos P₀.gap_pos, div_self P₀.gap_pos.ne']
  have hv : P₀.speed z = ε * (2 * π / P₀.num) := (div_mul_cancel₀ _ P₀.gap_pos.ne').symm
  rw [copyWave, hk, hv]
  dsimp only
  rw [show (P₀.num : ℝ) * ((i + i : ℕ) : ℝ) / 2 * (P₀.shape (z.1 : ℂ).arg +
      k * (2 * π / P₀.num) + ε * (2 * π / P₀.num) * l -
        (P₀.shape (z.1 : ℂ).arg + π / (P₀.num * (i + i : ℕ)))) =
      (ε * (π * (i + i : ℕ) * l) - π / 2) + ((i * k : ℤ) : ℝ) * (2 * π) by
        push_cast; field_simp; ring,
    Real.cos_add_int_mul_two_pi, Real.cos_sub_pi_div_two]
  rcases hε with h | h <;> simp [h]

variable (hS : IsTopologicalManifoldWithBoundary 2 P₀.carrier)
  (hbd : manifoldBoundary 3 X = range P₀.torus) {L : ℕ}
  (hreach : ∀ l ∈ copyLevels L, |((l : Ioo (-1 : ℝ) 1) : ℝ)| < P₀.reach)

include hS hbd hreach in
/-- A point of a copy on the torus is shifted from a point of the trace along the meridian. -/
theorem exists_of_width_mem_torus {a : P₀.carrier} {l : Ioo (-1 : ℝ) 1} (hl : l ∈ copyLevels L)
    {z : Torus} (h : P₀.torus z = P₀.width (a, l)) : ∃ z₀,
      P₀.torus z₀ = a ∧ z = (z₀.1, z₀.2 * Circle.exp (P₀.speed z₀ * l)) := by
  obtain ⟨z₀, hz₀⟩ := mem_range_torus_of_width hS hbd a l ⟨z, h⟩
  obtain ⟨a, ha⟩ := a
  subst hz₀
  rw [P₀.width_torus z₀ ha l (hreach l hl)] at h
  exact ⟨z₀, rfl, P₀.isEmbedding_torus.injective h⟩

include hspeed hS hbd hreach in
/-- The copies meet the torus in the lines half a new gap away from the old ones. -/
theorem mem_levelCopies_iff (hL : Even L) (hL0 : 0 < L) (w : ℝ × ℝ) :
    P₀.torus (expPair w) ∈ levelCopies P₀.width (copyLevels L) ↔
      ∃ m : ℤ, w.2 = P₀.shape w.1 + π / (P₀.num * L) + m * (2 * π / (P₀.num * L : ℕ)) := by
  have hN : (P₀.num : ℝ) ≠ 0 := Nat.cast_ne_zero.2 P₀.num_pos.ne'
  obtain ⟨i, rfl⟩ := hL
  have hi : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  constructor
  · rintro ⟨⟨a, l⟩, ⟨-, hl⟩, e⟩
    obtain ⟨z₀, hz₀, hw⟩ := P₀.exists_of_width_mem_torus hS hbd hreach hl e.symm
    have hz : P₀.torus (expPair (w.1, w.2 - P₀.speed z₀ * l)) ∈ P₀.carrier := by
      have h1 : Circle.exp w.1 = z₀.1 := congrArg Prod.fst hw
      have h2 : Circle.exp w.2 = z₀.2 * Circle.exp (P₀.speed z₀ * l) := congrArg Prod.snd hw
      rw [show expPair (w.1, w.2 - P₀.speed z₀ * l) = z₀ from Prod.ext h1 (by
        show Circle.exp _ = _
        rw [Circle.exp_sub, h2, mul_div_cancel_right]), hz₀]
      exact a.2
    obtain ⟨k, hk⟩ := (P₀.mem_iff _).1 hz
    obtain ⟨j, hj, hjl : _ = (l : ℝ)⟩ := hl
    dsimp only at hk
    rcases (abs_eq P₀.gap_pos.le).1 (hspeed z₀ (hz₀ ▸ a.2)) with hv | hv
    · refine ⟨k * (i + i) + j - i, ?_⟩
      rw [sub_eq_iff_eq_add.1 hk, hv, ← hjl]
      push_cast
      field_simp
      ring
    · refine ⟨k * (i + i) - j + i - 1, ?_⟩
      rw [sub_eq_iff_eq_add.1 hk, hv, ← hjl]
      push_cast
      field_simp
      ring
  · rintro ⟨m, hm⟩
    have hd : (0 : ℤ) < i + i := by omega
    set k := (m + i) / (i + i : ℤ)
    obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = (m + i) % (i + i : ℤ) :=
      ⟨_, Int.toNat_of_nonneg (Int.emod_nonneg _ hd.ne')⟩
    have hji : j < i + i := by
      have := Int.emod_lt_of_pos (m + i) hd
      omega
    have hmk : (m : ℝ) = k * (i + i) + j - i := by
      have : m = k * (i + i) + j - i := by
        have := Int.emod_add_mul_ediv (m + i) (i + i : ℤ)
        rw [hj]
        linarith
      exact_mod_cast this
    set z₀ := expPair (P₀.linePoint k w.1)
    have hz₀ : P₀.torus z₀ ∈ P₀.carrier := P₀.plane_linePoint_mem k w.1
    obtain ⟨j', hj', hv⟩ : ∃ j' : ℕ, j' < i + i ∧ P₀.speed z₀ * ((2 * (j' : ℝ) + 1 - (i + i)) /
        (2 * (i + i))) = 2 * π / P₀.num * ((2 * (j : ℝ) + 1 - (i + i)) / (2 * (i + i))) := by
      rcases (abs_eq P₀.gap_pos.le).1 (hspeed z₀ hz₀) with hv | hv
      · exact ⟨j, hji, by rw [hv]⟩
      · refine ⟨i + i - 1 - j, by omega, ?_⟩
        rw [hv, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        push_cast
        field_simp
        ring
    let x : ℝ := (2 * (j' : ℝ) + 1 - (i + i : ℕ)) / (2 * (i + i : ℕ))
    have hx : x ∈ Ioo (-1 : ℝ) 1 := by
      have h1 : (j' : ℝ) + 1 ≤ (i + i : ℕ) := by exact_mod_cast Nat.succ_le_of_lt hj'
      constructor <;> simp only [x] <;>
        [rw [lt_div_iff₀ (by linarith [j'.cast_nonneg (α := ℝ)])];
          rw [div_lt_iff₀ (by linarith [j'.cast_nonneg (α := ℝ)])]] <;>
        linarith [j'.cast_nonneg (α := ℝ)]
    have hl : (⟨x, hx⟩ : Ioo (-1 : ℝ) 1) ∈ copyLevels (i + i) := ⟨j', hj', rfl⟩
    refine ⟨(⟨P₀.torus z₀, hz₀⟩, ⟨x, hx⟩), ⟨mem_univ _, hl⟩, ?_⟩
    rw [P₀.width_torus z₀ hz₀ _ (hreach _ hl)]
    refine congrArg P₀.torus (Prod.ext rfl ?_)
    show Circle.exp (P₀.linePoint k w.1).2 * Circle.exp (P₀.speed z₀ * x) = Circle.exp w.2
    rw [← Circle.exp_add, show x = (2 * (j' : ℝ) + 1 - (i + i)) / (2 * (i + i)) by simp [x], hv,
      hm, hmk]
    congr 1
    simp only [linePoint, ContinuousMap.coe_mk]
    push_cast
    field_simp
    ring

/-- The surface, pushed to one level of its copies. -/
def toCopy {Λ : Set (Ioo (-1 : ℝ) 1)} (l : Λ) : C(P₀.carrier, levelCopies P₀.width Λ) :=
  ⟨fun a => levelCopiesHomeomorph P₀.isOpenEmbedding_width Λ (a, l), by fun_prop⟩

/-- The levels between the surface and one of its copies. -/
def trackLevel (l : Ioo (-1 : ℝ) 1) : C(I, Ioo (-1 : ℝ) 1) :=
  ⟨fun t => ⟨(t : ℝ) * l, abs_lt.1 (by
    rw [abs_mul, abs_of_nonneg t.2.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) t.2.2).trans_lt (abs_lt.2 l.2))⟩, by fun_prop⟩

/-- The track starts at level zero. -/
@[simp]
theorem trackLevel_zero (l : Ioo (-1 : ℝ) 1) : trackLevel l 0 = ⟨0, by simp⟩ :=
  Subtype.ext (by simp [trackLevel])

/-- The track ends at its level. -/
@[simp]
theorem trackLevel_one (l : Ioo (-1 : ℝ) 1) : trackLevel l 1 = l :=
  Subtype.ext (by simp [trackLevel])

/-- The track of a point of the surface to its copy at a level. -/
def track {Λ : Set (Ioo (-1 : ℝ) 1)} (a : P₀.carrier) (l : Λ) :
    Path (a : X) (P₀.toCopy l a : levelCopies P₀.width Λ) where
  toFun t := P₀.width (a, trackLevel l t)
  continuous_toFun := P₀.isOpenEmbedding_width.continuous.comp (by fun_prop)
  source' := by simp [P₀.width_zero]
  target' := by simp [toCopy]

include hreach in
/-- The tracks of points of the trace to the levels of the copies run in the torus. -/
theorem track_mem_torus {a : P₀.carrier} (ha : (a : X) ∈ range P₀.torus) (l : copyLevels L)
    (t : I) : P₀.track a l t ∈ range P₀.torus := by
  obtain ⟨z, hz⟩ := ha
  obtain ⟨a, ha⟩ := a
  subst hz
  refine ⟨_, (P₀.width_torus z ha _ (lt_of_le_of_lt ?_ (hreach l l.2))).symm⟩
  show |(t : ℝ) * ((l : Ioo (-1 : ℝ) 1) : ℝ)| ≤ _
  rw [abs_mul, abs_of_nonneg t.2.1]
  exact mul_le_of_le_one_left (abs_nonneg _) t.2.2

/-- A path of the surface and its copy are homotopic along the tracks of their ends. -/
theorem homotopic_toCopy {Λ : Set (Ioo (-1 : ℝ) 1)} (l : Λ) {a b : P₀.carrier} (α : Path a b)
    (β : Path ((P₀.toCopy l a : levelCopies P₀.width Λ) : X) (P₀.toCopy l b))
    (h : ((α.map (P₀.toCopy l).continuous).map continuous_subtype_val).Homotopic β) :
    (α.map continuous_subtype_val).Homotopic
      ((P₀.track a l).trans (β.trans (P₀.track b l).symm)) := by
  let G : C(I × I, X) := ⟨fun p => P₀.width (α p.1, trackLevel l p.2),
    P₀.isOpenEmbedding_width.continuous.comp (by fun_prop)⟩
  have hI : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  let idI : Path (0 : I) 1 := ⟨ContinuousMap.id I, rfl, rfl⟩
  let P : Path ((0, 0) : I × I) (1, 1) := (idI.prod (Path.refl 0)).trans ((Path.refl 1).prod idI)
  let Q : Path ((0, 0) : I × I) (1, 1) := ((Path.refl 0).prod idI).trans (idI.prod (Path.refl 1))
  have h0 : G (0, 0) = (a : X) := by simp [G, P₀.width_zero]
  have h1 : G (1, 1) = ((P₀.toCopy l b : levelCopies P₀.width Λ) : X) := by simp [G, toCopy]
  have sq : ((α.map continuous_subtype_val).trans (P₀.track b l)).Homotopic
      ((P₀.track a l).trans ((α.map (P₀.toCopy l).continuous).map continuous_subtype_val)) := by
    have hh := ((SimplyConnectedSpace.paths_homotopic P Q).map G).pathCast h0.symm h1.symm
    convert hh using 1 <;> ext t <;>
      simp only [Path.cast_coe, Path.map_coe, Function.comp_apply, P, Q, Path.trans_apply] <;>
      split_ifs <;> (simp [G, idI, toCopy, P₀.width_zero]; try rfl)
  refine Path.Homotopic.Quotient.eq.1 ?_
  have e := Path.Homotopic.Quotient.eq.2 sq
  rw [mk_trans, mk_trans, Path.Homotopic.Quotient.eq.2 h] at e
  rw [mk_trans, mk_trans, mk_symm, ← trans_assoc, ← e, trans_assoc, trans_symm, trans_refl]

/-- A path of the copies runs at one level and is the copy of a path of the surface. -/
theorem exists_toCopy {Λ : Set (Ioo (-1 : ℝ) 1)} (hΛ : Λ.Finite)
    {x y : levelCopies P₀.width Λ} (α : Path x y) :
    ∃ (l : Λ) (a b : P₀.carrier) (hx : P₀.toCopy l a = x) (hy : P₀.toCopy l b = y)
      (α₀ : Path a b), α = (α₀.map (P₀.toCopy l).continuous).cast hx.symm hy.symm := by
  have : Finite Λ := hΛ.to_subtype
  set ψ := levelCopiesHomeomorph P₀.isOpenEmbedding_width Λ
  have hconst : ∀ t, (ψ.symm (α t)).2 = (ψ.symm x).2 := fun t => by
    have := PreconnectedSpace.constant (f := fun t => (ψ.symm (α t)).2) inferInstance
      (by fun_prop) (x := t) (y := (0 : I))
    rwa [α.source] at this
  refine ⟨(ψ.symm x).2, (ψ.symm x).1, (ψ.symm y).1, ψ.apply_symm_apply x, ?_,
    ⟨⟨fun t => (ψ.symm (α t)).1, by fun_prop⟩, by simp, by simp⟩, ?_⟩
  · show ψ ((ψ.symm y).1, (ψ.symm x).2) = y
    rw [← hconst 1, α.target]
    exact ψ.apply_symm_apply y
  · ext t
    show _ = ((ψ ((ψ.symm (α t)).1, (ψ.symm x).2) : levelCopies P₀.width Λ) : X)
    rw [← hconst t, Prod.mk.eta, ψ.apply_symm_apply]

/-- The copies are injective on fundamental groups when the surface is. -/
theorem isPi1Injective_levelCopies {Λ : Set (Ioo (-1 : ℝ) 1)} (hΛ : Λ.Finite)
    (hinj : IsPi1Injective P₀.carrier) : IsPi1Injective (levelCopies P₀.width Λ) := by
  intro x
  refine (fundamentalGroup_map_injective_iff _ x).2 fun q hq => ?_
  induction q using Path.Homotopic.Quotient.ind with | mk p => ?_
  obtain ⟨l, a, b, rfl, hb, α, rfl⟩ := P₀.exists_toCopy hΛ p
  obtain rfl : b = a := by
    simpa [toCopy] using hb
  have h : ((α.map (P₀.toCopy l).continuous).map continuous_subtype_val).Homotopic
      (Path.refl _) := Path.Homotopic.Quotient.eq.1 hq
  have h0 : (α.map continuous_subtype_val).Homotopic (Path.refl (b : X)) := by
    refine (P₀.homotopic_toCopy l α _ h).trans (Path.Homotopic.Quotient.eq.1 ?_)
    simp [mk_trans, mk_symm]
  have hn := (fundamentalGroup_map_injective_iff _ b).1 (hinj b) (.mk α)
    (Path.Homotopic.Quotient.eq.2 h0)
  rw [← Path.Homotopic.Quotient.mk_refl] at hn ⊢
  exact Path.Homotopic.Quotient.eq.2 ((Path.Homotopic.Quotient.eq.1 hn).map (P₀.toCopy l))

include hS hbd hreach in
/-- The copies are boundary injective when the surface is. -/
theorem exists_path_in_torus_levelCopies (hinj : P₀.IsBoundaryInjective)
    ⦃x y : levelCopies P₀.width (copyLevels L)⦄ (α : Path x y) (β : Path (x : X) y)
    (hβ : ∀ t, β t ∈ range P₀.torus) (h : (α.map continuous_subtype_val).Homotopic β) :
    ∃ δ : Path x y, (∀ t, (δ t : X) ∈ range P₀.torus) ∧ α.Homotopic δ := by
  obtain ⟨l, a, b, rfl, rfl, α₀, rfl⟩ := P₀.exists_toCopy (finite_copyLevels L) α
  have hz : ∀ c : P₀.carrier, P₀.width (c, l) ∈ range P₀.torus → (c : X) ∈ range P₀.torus :=
    fun c hc => mem_range_torus_of_width hS hbd c l hc
  have hend : ∀ c : P₀.carrier, (P₀.toCopy l c : X) = P₀.width (c, l) := fun c => rfl
  have hs := hz a (by simpa [hend] using hβ 0)
  have ht := hz b (by simpa [hend] using hβ 1)
  have hγ : ∀ t, (P₀.track a l).trans (β.trans (P₀.track b l).symm) t ∈ range P₀.torus := by
    intro t
    simp only [Path.trans_apply]
    split_ifs
    exacts [P₀.track_mem_torus hreach hs l _, hβ _, P₀.track_mem_torus hreach ht l _]
  obtain ⟨δ, hδ, hαδ⟩ := hinj α₀ _ hγ (P₀.homotopic_toCopy l α₀ β h)
  exact ⟨δ.map (P₀.toCopy l).continuous, fun t => by
    have := P₀.track_mem_torus hreach (hδ t) l 1
    rwa [Path.target] at this, hαδ.map (P₀.toCopy l)⟩

omit hspeed hS hbd hreach in
/-- An even number of copies of a connected line surface with alternating normals is a line
surface with alternating speeds, as small as wanted. -/
theorem exists_copies (P₀ : LineSurface X) (hS : IsTopologicalManifoldWithBoundary 2 P₀.carrier)
    (hconn : IsPreconnected P₀.carrier) (hbd : manifoldBoundary 3 X = range P₀.torus)
    (hspeed : ∀ z, P₀.torus z ∈ P₀.carrier → |P₀.speed z| = 2 * π / P₀.num)
    (hinj : IsPi1Injective P₀.carrier) (hbinj : P₀.IsBoundaryInjective)
    {L : ℕ} (hL : Even L) (hL0 : 0 < L) (hreach : 1 / 2 - 1 / (8 * L) ≤ P₀.reach) :
    ∃ κ₀ > 0, ∀ κ ∈ Ioc 0 κ₀, ∃ P : LineSurface X, P.torus = P₀.torus ∧ P.slope = P₀.slope ∧
      (∀ u, P.shape u = P₀.shape u + π / (P₀.num * L)) ∧ P.num = P₀.num * L ∧ 1 ≤ P.reach ∧
      (∀ (k : ℤ) (u : ℝ), P.speed (expPair (P.linePoint k u)) = (-1) ^ k * κ) ∧
      IsTopologicalManifoldWithBoundary 2 P.carrier ∧
      (∀ a ∈ P.carrier, ∃ z, P.torus z ∈ connectedComponentIn P.carrier a) ∧
      IsPi1Injective P.carrier ∧ P.IsBoundaryInjective := by
  have he := P₀.isOpenEmbedding_width
  set ψ := levelCopiesHomeomorph he (copyLevels L)
  have hfin := finite_copyLevels L
  have : Finite (copyLevels L) := hfin.to_subtype
  have hLR : (0 : ℝ) < L := Nat.cast_pos.2 hL0
  have hgap := P₀.gap_pos
  let sg : P₀.carrier × copyLevels L → ℝ := fun p => Real.sin (π * L * (p.2 : Ioo (-1 : ℝ) 1))
  have hσ : ∀ p, |sg p| = 1 := fun p => abs_sin_of_mem_copyLevels hL p.2.2
  obtain ⟨r, c, hr, hc, hc₀, hcv⟩ := exists_bicollar_levelCopies he hfin sg
    ((IsLocallyConstant.of_discrete fun l : copyLevels L =>
      Real.sin (π * L * (l : Ioo (-1 : ℝ) 1))).comp_continuous continuous_snd) hσ
  have hlev : ∀ l ∈ copyLevels L, |((l : Ioo (-1 : ℝ) 1) : ℝ)| + 1 / (4 * L) < P₀.reach := by
    intro l hl
    have h := abs_le_of_mem_copyLevels hl
    have h1 : 1 / (4 * (L : ℝ)) = 2 * (1 / (8 * L)) := by field_simp; norm_num
    have h2 : 1 / (2 * (L : ℝ)) = 4 * (1 / (8 * L)) := by field_simp; norm_num
    linarith [show 0 < 1 / (8 * (L : ℝ)) by positivity]
  have hl0 : ∀ l ∈ copyLevels L, |((l : Ioo (-1 : ℝ) 1) : ℝ)| < P₀.reach := fun l hl =>
    lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) (hlev l hl)
  refine ⟨min r (1 / (4 * L)) * (2 * π / P₀.num), by positivity, fun κ ⟨hκ, hκ'⟩ => ?_⟩
  set q := κ / (2 * π / P₀.num)
  have hq : 0 < q ∧ q ≤ r ∧ q ≤ 1 / (4 * L) :=
    ⟨div_pos hκ hgap, le_min_iff.1 ((div_le_iff₀ hgap).2 hκ')⟩
  have hsc : ∀ t : Ioo (-1 : ℝ) 1, q / r * (t : ℝ) ∈ Ioo (-1 : ℝ) 1 := fun t => by
    refine abs_lt.1 ?_
    rw [abs_mul, abs_of_pos (div_pos hq.1 hr)]
    exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hr).2 hq.2.1)).trans_lt (abs_lt.2 t.2)
  have hsco : IsOpenEmbedding fun t : Ioo (-1 : ℝ) 1 => (⟨_, hsc t⟩ : Ioo (-1 : ℝ) 1) :=
    (IsOpenEmbedding.of_comp_iff _ isOpen_Ioo.isOpenEmbedding_subtypeVal).1
      ((Homeomorph.mulLeft₀ (q / r) (div_pos hq.1 hr).ne').isOpenEmbedding.comp
        isOpen_Ioo.isOpenEmbedding_subtypeVal)
  have hmem := P₀.mem_levelCopies_iff hspeed hS hbd hl0 hL hL0
  have hcv' : ∀ (p : P₀.carrier × copyLevels L) (t : Ioo (-1 : ℝ) 1),
      ∃ h, c (ψ p, ⟨_, hsc t⟩) =
        P₀.width (p.1, ⟨((p.2 : Ioo (-1 : ℝ) 1) : ℝ) + sg p * (q * t), h⟩) := fun p t => by
    obtain ⟨h, hh⟩ := hcv p ⟨_, hsc t⟩
    have e' : r * (q / r * (t : ℝ)) = q * t := by field_simp
    simp only [e'] at h hh
    exact ⟨h, hh⟩
  have hwt : ∀ z (hz : P₀.torus z ∈ levelCopies P₀.width (copyLevels L)) (t : Ioo (-1 : ℝ) 1),
      c (⟨P₀.torus z, hz⟩, ⟨_, hsc t⟩) =
        P₀.torus (z.1, z.2 * Circle.exp (P₀.copySpeed L κ z * t)) := by
    intro z hz t
    obtain ⟨⟨⟨a, ha⟩, l⟩, hp⟩ := ψ.surjective ⟨P₀.torus z, hz⟩
    have hpz : P₀.width (⟨a, ha⟩, l.1) = P₀.torus z := congrArg Subtype.val hp
    obtain ⟨z₀, hz₀, rfl⟩ := P₀.exists_of_width_mem_torus hS hbd hl0 l.2 hpz.symm
    subst hz₀
    obtain ⟨h, hh⟩ := hcv' (⟨_, ha⟩, l) t
    rw [← hp, hh]
    dsimp only
    rw [P₀.width_torus z₀ ha _ ?_, P₀.copySpeed_shift hspeed hL hL0 κ ha]
    · refine congrArg P₀.torus (Prod.ext rfl ?_)
      simp only [sg, q, mul_assoc z₀.2, ← Circle.exp_add]
      congr 2
      field_simp
    · show |((l : Ioo (-1 : ℝ) 1) : ℝ) + sg _ * (q * t)| < _
      refine (abs_add_le _ _).trans_lt (lt_of_le_of_lt ?_ (hlev _ l.2))
      rw [abs_mul, hσ, one_mul, abs_mul, abs_of_pos hq.1]
      linarith [mul_le_of_le_one_right hq.1.le (abs_le.2 ⟨t.2.1.le, t.2.2.le⟩), hq.2.2]
  have hne : ∀ z ∈ P₀.torus ⁻¹' levelCopies P₀.width (copyLevels L), P₀.copySpeed L κ z ≠ 0 := by
    rintro z ⟨⟨⟨a, ha⟩, l⟩, ⟨-, hl⟩, hp⟩
    obtain ⟨z₀, hz₀, rfl⟩ := P₀.exists_of_width_mem_torus hS hbd hl0 hl hp.symm
    subst hz₀
    rw [P₀.copySpeed_shift hspeed hL hL0 κ ha]
    refine mul_ne_zero (mul_ne_zero hκ.ne' (div_ne_zero (P₀.speed_ne_zero z₀ ha) hgap.ne')) ?_
    intro h0
    simpa [h0] using abs_sin_of_mem_copyLevels hL hl
  let P : LineSurface X :=
    { torus := P₀.torus
      isEmbedding_torus := P₀.isEmbedding_torus
      carrier := levelCopies P₀.width (copyLevels L)
      isCompact_carrier := by
        have : CompactSpace P₀.carrier := isCompact_iff_compactSpace.1 P₀.isCompact_carrier
        exact (isCompact_univ.prod hfin.isCompact).image he.continuous
      width := fun p => c (p.1, ⟨_, hsc p.2⟩)
      isOpenEmbedding_width := hc.comp (IsOpenEmbedding.id.prodMap hsco)
      width_zero := fun x => by simp [hc₀]
      shape := ⟨fun u => P₀.shape u + π / (P₀.num * L), by fun_prop⟩
      slope := P₀.slope
      shape_add := fun u => by
        show P₀.shape (u + 2 * π) + _ = P₀.shape u + _ + _
        rw [P₀.shape_add]
        ring
      num := P₀.num * L
      num_pos := mul_pos P₀.num_pos hL0
      mem_iff := hmem
      speed := P₀.copySpeed L κ
      continuousOn_speed := (P₀.continuous_copySpeed hL κ).continuousOn
      speed_ne_zero := hne
      reach := 1
      reach_pos := one_pos
      width_torus := fun z hz t _ => hwt z hz t }
  refine ⟨P, rfl, rfl, fun u => rfl, rfl, le_rfl, fun k u => ?_,
    hS.prod_discrete.of_homeomorph ψ, fun x hx => ?_, P₀.isPi1Injective_levelCopies hfin hinj,
    P₀.exists_path_in_torus_levelCopies hS hbd hl0 hbinj⟩
  · show P₀.copySpeed L κ _ = _
    rw [P₀.copySpeed_expPair hL, mul_comm]
    congr 1
    rw [← Real.cos_int_mul_pi]
    show Real.cos _ = Real.cos _
    congr 1
    have hN : (P₀.num : ℝ) ≠ 0 := Nat.cast_ne_zero.2 P₀.num_pos.ne'
    simp only [linePoint, P, ContinuousMap.coe_mk]
    push_cast
    field_simp
    ring
  · obtain ⟨⟨a, l⟩, ⟨-, hl⟩, rfl⟩ := hx
    let z₀ := expPair (P₀.linePoint 0 0)
    have hz₀ : P₀.torus z₀ ∈ P₀.carrier := P₀.plane_linePoint_mem 0 0
    refine ⟨(z₀.1, z₀.2 * Circle.exp (P₀.speed z₀ * l)), ?_⟩
    rw [show connectedComponentIn P.carrier (P₀.width (a, l)) =
      P₀.width '' (connectedComponent a ×ˢ {l}) from
      connectedComponentIn_levelCopies he hfin (a, ⟨l, hl⟩)]
    have : PreconnectedSpace P₀.carrier := isPreconnected_iff_preconnectedSpace.1 hconn
    exact ⟨(⟨_, hz₀⟩, l), ⟨by simp [PreconnectedSpace.connectedComponent_eq_univ], rfl⟩,
      P₀.width_torus z₀ hz₀ l (hl0 l hl)⟩

end Canon.ConnectedSumSurface.LineSurface

end
