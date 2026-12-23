/-
Scale partitions of clustered points and their coordinates.
-/
import Canon.Lemmas.Manifold3.KKT.Stokes.Cutoff
import Mathlib.LinearAlgebra.Determinant

/-!
# Blocks of points at one scale

A division of the points and the origin into blocks inside the clusters is given by the first
member of the block of each point, the origin coming first.  In its coordinates at scale `ε` the
first member of a block keeps its position and the others are given by their offsets from it in
units of `ε`.

## Main definitions

* `Manifold3.KKT.BlockMap`: the divisions into blocks.
* `Manifold3.KKT.BlockMap.scaleMap`: the coordinates at scale `ε`.
* `Manifold3.KKT.BlockMap.blockCutoff`: the cutoff seen at that scale.

## Main results

* `Manifold3.KKT.BlockMap.det_scaleMap_pos`
* `Manifold3.KKT.BlockMap.pairVector_scaleMap`
* `Manifold3.KKT.BlockMap.exists_of_setoid`

This file contains lemmas and auxiliary definitions only.
-/

open Jacobi.PointClusters Filter
open scoped ContDiff Topology

noncomputable section

namespace Manifold3.KKT

variable {m : ℕ} {ι : Type*}

/-- The place in the order of the points, the origin first. -/
def pointOrder : Option (Fin m) → ℕ :=
  Option.elim' 0 fun v => (v : ℕ) + 1

theorem pointOrder_injective : Function.Injective (pointOrder (m := m)) := by
  rintro (_ | v) (_ | w) h <;> simp [pointOrder] at h ⊢
  exact Fin.ext h

/-- A division of the points and the origin into blocks inside the clusters: the first member of
the block of each point. -/
@[ext]
structure BlockMap (cl : Option (Fin m) → ι) where
  /-- The first member of the block. -/
  first : Option (Fin m) → Option (Fin m)
  /-- The first member is in its own block. -/
  idem : ∀ a, first (first a) = first a
  /-- A block is inside a cluster. -/
  cluster : ∀ a, cl (first a) = cl a
  /-- The first member comes first. -/
  least : ∀ a, pointOrder (first a) ≤ pointOrder a

namespace BlockMap

variable {cl : Option (Fin m) → ι} (f : BlockMap cl)

instance : Finite (BlockMap cl) :=
  Finite.of_injective (fun f => f.first) fun _ _ h => BlockMap.ext h

theorem first_none : f.first none = none :=
  pointOrder_injective (Nat.le_zero.1 (f.least none))

/-- Some block has more than one member. -/
def Nontrivial : Prop :=
  ∃ a, f.first a ≠ a

theorem cluster_eq {a b : Option (Fin m)} (h : f.first a = f.first b) : cl a = cl b := by
  rw [← f.cluster a, h, f.cluster]

/-- An equivalence inside the clusters has exactly one division into blocks. -/
theorem exists_of_setoid (r : Setoid (Option (Fin m))) (hr : ∀ a b, r.r a b → cl a = cl b) :
    ∃! f : BlockMap cl, ∀ a b, f.first a = f.first b ↔ r.r a b := by
  classical
  have hex : ∀ a, ∃ b, r.r a b ∧ ∀ c, r.r a c → pointOrder b ≤ pointOrder c := fun a => by
    obtain ⟨b, hb, hmin⟩ := Finset.exists_min_image (Finset.univ.filter (r.r a)) pointOrder
      ⟨a, by simp⟩
    exact ⟨b, (Finset.mem_filter.1 hb).2, fun c hc => hmin c (by simp [hc])⟩
  choose g hg hmin using hex
  have hgg : ∀ a b, r.r a b → g a = g b := fun a b h => pointOrder_injective (le_antisymm
    (hmin a _ (r.trans h (hg b))) (hmin b _ (r.trans (r.symm h) (hg a))))
  refine ⟨⟨g, fun a => (hgg a _ (hg a)).symm, fun a => (hr a _ (hg a)).symm,
    fun a => hmin a a (r.refl a)⟩, fun a b => ⟨fun h => r.trans (hg a) ((show g a = g b from h) ▸ r.symm (hg b)),
    hgg a b⟩, fun f hf => ?_⟩
  ext1
  funext a
  refine pointOrder_injective (le_antisymm ?_ (hmin a _ ((hf a _).1 (f.idem a).symm)))
  have h : f.first (g a) = f.first a := (hf _ _).2 (r.symm (hg a))
  exact h ▸ f.least (g a)

/-- The offset of a point from the first member of its block, zero for this one. -/
def offset (a : Option (Fin m)) : (Fin m → E3) →L[ℝ] E3 :=
  if f.first a = a then 0 else position a

/-- The configuration at scale `ε` with given first members and offsets. -/
def scaleMap (ε : ℝ) : (Fin m → E3) →L[ℝ] Fin m → E3 :=
  ContinuousLinearMap.pi fun v => position (f.first (some v)) + ε • f.offset (some v)

theorem position_scaleMap (ε : ℝ) (a : Option (Fin m)) (q : Fin m → E3) :
    position a (f.scaleMap ε q) = position (f.first a) q + ε • f.offset a q := by
  cases a with
  | none => simp [position_apply, offset, first_none]
  | some v => simp [position_apply, scaleMap]

/-- The difference of the offsets of two points. -/
def offsetVector (c : Option (Fin m) × Option (Fin m)) : (Fin m → E3) →L[ℝ] E3 :=
  f.offset c.1 - f.offset c.2

theorem pairVector_scaleMap (ε : ℝ) (c : Option (Fin m) × Option (Fin m)) (q : Fin m → E3) :
    pairVector c (f.scaleMap ε q) = pairVector c (f.scaleMap 0 q) + ε • f.offsetVector c q := by
  have e : ∀ (x : Fin m → E3), pairVector c x = position c.1 x - position c.2 x := fun x => rfl
  simp only [e, position_scaleMap, offsetVector, sub_apply]
  module

theorem pairVector_scaleMap_zero {c : Option (Fin m) × Option (Fin m)}
    (h : f.first c.1 = f.first c.2) (q : Fin m → E3) : pairVector c (f.scaleMap 0 q) = 0 := by
  show position c.1 (f.scaleMap 0 q) - position c.2 (f.scaleMap 0 q) = 0
  simp [position_scaleMap, h]

theorem pairVector_scaleMap_of_eq (ε : ℝ) {c : Option (Fin m) × Option (Fin m)}
    (h : f.first c.1 = f.first c.2) (q : Fin m → E3) :
    pairVector c (f.scaleMap ε q) = ε • f.offsetVector c q := by
  rw [pairVector_scaleMap, pairVector_scaleMap_zero f h, zero_add]

/-- The dilation of the offsets. -/
def dilation (ε : ℝ) : (Fin m → E3) →L[ℝ] Fin m → E3 :=
  ContinuousLinearMap.pi fun v => if f.first (some v) = some v then
    ContinuousLinearMap.proj v else ε • ContinuousLinearMap.proj v

theorem dilation_dilation (s t : ℝ) (q : Fin m → E3) :
    f.dilation s (f.dilation t q) = f.dilation (s * t) q := by
  funext v
  simp only [dilation, ContinuousLinearMap.pi_apply]
  split_ifs with h <;> simp [h, smul_smul]

theorem dilation_one (q : Fin m → E3) : f.dilation 1 q = q := by
  funext v
  simp only [dilation, ContinuousLinearMap.pi_apply]
  split_ifs <;> simp

theorem scaleMap_eq_comp (ε : ℝ) :
    f.scaleMap ε = (f.scaleMap 1).comp (f.dilation ε) := by
  refine ContinuousLinearMap.ext fun q => funext fun v => ?_
  simp only [scaleMap, ContinuousLinearMap.comp_apply, ContinuousLinearMap.pi_apply, add_apply,
    smul_apply, one_smul]
  have hfix : ∀ a, f.first a = a → position a (f.dilation ε q) = position a q := fun a ha => by
    cases a with
    | none => simp [position_apply]
    | some w => simp [position_apply, dilation, ha]
  rw [hfix _ (f.idem _), offset]
  split_ifs with h
  · simp
  · simp [position_apply, dilation, h]

/-- The change of coordinates at scale `ε` preserves orientation. -/
theorem det_scaleMap_pos {ε : ℝ} (hε : 0 < ε) : 0 < (f.scaleMap ε).det := by
  have hmul : ∀ A B : (Fin m → E3) →L[ℝ] Fin m → E3, (A.comp B).det = A.det * B.det :=
    fun A B => LinearMap.det_comp (A : (Fin m → E3) →ₗ[ℝ] Fin m → E3) B
  have hone : (ContinuousLinearMap.id ℝ (Fin m → E3)).det = 1 := LinearMap.det_id
  have hdd : ∀ s t, (f.dilation s).det * (f.dilation t).det = (f.dilation (s * t)).det :=
    fun s t => by
      rw [← hmul]
      exact congrArg _ (ContinuousLinearMap.ext fun q => f.dilation_dilation s t q)
  have hd1 : (f.dilation 1).det = 1 :=
    (congrArg _ (ContinuousLinearMap.ext fun q => f.dilation_one q)).trans hone
  have hdne : ∀ s : ℝ, s ≠ 0 → (f.dilation s).det ≠ 0 := fun s hs h => by
    have := hdd s s⁻¹
    rw [mul_inv_cancel₀ hs, hd1, h, zero_mul] at this
    exact zero_ne_one this
  have hdpos : ∀ s : ℝ, 0 < s → 0 < (f.dilation s).det := fun s hs => by
    rw [show s = √s * √s from (Real.mul_self_sqrt hs.le).symm, ← hdd]
    exact mul_self_pos.2 (hdne _ (Real.sqrt_pos.2 hs).ne')
  -- the shear from the offsets to the configuration
  set N : (Fin m → E3) →L[ℝ] Fin m → E3 :=
    f.scaleMap 1 - ContinuousLinearMap.id ℝ (Fin m → E3) with hN
  have hNapply : ∀ q v, N q v =
      if f.first (some v) = some v then 0 else position (f.first (some v)) q := fun q v => by
    simp only [hN, sub_apply, scaleMap, ContinuousLinearMap.pi_apply, offset, Pi.sub_apply,
      ContinuousLinearMap.id_apply, add_apply, one_smul]
    split_ifs with h
    · rw [h]
      simp [position_apply]
    · simp [position_apply]
  have hNfix : ∀ q a, f.first a = a → position a (N q) = 0 := fun q a ha => by
    cases a with
    | none => simp [position_apply]
    | some w => simp [position_apply, hNapply, ha]
  have hNN : ∀ q, N (N q) = 0 := fun q => funext fun v => by
    rw [hNapply]
    split_ifs
    · rfl
    · exact hNfix q _ (f.idem _)
  have hshear : ∀ s t : ℝ, ((ContinuousLinearMap.id ℝ (Fin m → E3) + s • N).comp
      (ContinuousLinearMap.id ℝ (Fin m → E3) + t • N)) =
      ContinuousLinearMap.id ℝ (Fin m → E3) + (s + t) • N := fun s t => by
    refine ContinuousLinearMap.ext fun q => ?_
    simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.id_apply,
      smul_apply, map_add, map_smul, hNN]
    module
  have hL1 : f.scaleMap 1 = ContinuousLinearMap.id ℝ (Fin m → E3) + (1 : ℝ) • N := by
    simp [hN]
  have hpos : 0 < (f.scaleMap 1).det := by
    have hne : ∀ s : ℝ, (ContinuousLinearMap.id ℝ (Fin m → E3) + s • N).det ≠ 0 := fun s h => by
      have := congrArg ContinuousLinearMap.det (hshear s (-s))
      rw [hmul, h, zero_mul, add_neg_cancel,
        show ContinuousLinearMap.id ℝ (Fin m → E3) + (0 : ℝ) • N =
          ContinuousLinearMap.id ℝ (Fin m → E3) from by ext; simp, hone] at this
      exact zero_ne_one this
    rw [hL1, show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, ← hshear, hmul]
    exact mul_self_pos.2 (hne _)
  rw [scaleMap_eq_comp, hmul]
  exact mul_pos hpos (hdpos ε hε)

variable [DecidableEq ι]

/-- The pairs inside blocks. -/
def blockPairs : Finset (Option (Fin m) × Option (Fin m)) :=
  (clusterPairs cl).filter fun c => f.first c.1 = f.first c.2

/-- The pairs of one cluster in different blocks. -/
def crossPairs : Finset (Option (Fin m) × Option (Fin m)) :=
  (clusterPairs cl).filter fun c => f.first c.1 ≠ f.first c.2

/-- The cutoff in the offsets. -/
def blockCutoff (q : Fin m → E3) : ℝ :=
  ∏ c ∈ f.blockPairs, pairBump (f.offsetVector c q)

theorem contDiff_blockCutoff : ContDiff ℝ ∞ f.blockCutoff :=
  contDiff_prod fun c _ => contDiff_pairBump.comp (f.offsetVector c).contDiff

/-- Where the pairs in different blocks are two units apart the cutoff is that of the offsets. -/
theorem cutoff_scaleMap {ε : ℝ} (hε : 0 < ε) {q : Fin m → E3}
    (h : ∀ c ∈ f.crossPairs, 2 * ε ≤ ‖pairVector c (f.scaleMap ε q)‖) :
    cutoff cl ε (f.scaleMap ε q) = f.blockCutoff q := by
  classical
  rw [cutoff, ← Finset.prod_filter_mul_prod_filter_not (clusterPairs cl)
    fun c => f.first c.1 = f.first c.2]
  have h2 : ∏ c ∈ (clusterPairs cl).filter fun c => ¬f.first c.1 = f.first c.2,
      pairBump (ε⁻¹ • pairVector c (f.scaleMap ε q)) = 1 :=
    Finset.prod_eq_one fun c hc => pairBump_of_ge (by
      rw [norm_inv_smul_pairVector hε, le_div_iff₀ hε]
      exact h c hc)
  rw [h2, mul_one]
  refine Finset.prod_congr rfl fun c hc => ?_
  rw [pairVector_scaleMap_of_eq f ε (Finset.mem_filter.1 hc).2, smul_smul,
    inv_mul_cancel₀ hε.ne', one_smul]

end BlockMap

end Manifold3.KKT

end
