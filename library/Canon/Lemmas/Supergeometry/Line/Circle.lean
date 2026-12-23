import Canon.Lemmas.Supergeometry.Line.Global
import Canon.Lemmas.Supergeometry.Line.Quotient
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Families of super Euclidean circles

The quotient of `S × ℝ^{1|1}` by the powers of an isometry of the line that depends on the
parameters and moves the time forward is a family of circles over `S`.

## Main definitions

* `Supermanifold.LineFamily.GlobalCoords.circle`: the family of circles.
-/

open TopologicalSpace Set Topology

noncomputable section

universe u

namespace Supermanifold.LineFamily.GlobalCoords

open SuperCommAlgebra (LinePoint LineIsometry)

/-- The distance by which an isometry moves the time of the points over `s`. -/
def shiftAt {S : Supermanifold.{u}} (s : S.space) :
    LineIsometry (S.functions ⊤) →* Multiplicative ℝ where
  toFun g := .ofAdd (S.evalAt (⟨s, trivial⟩ : (⊤ : Opens S.space)) g.shift)
  map_one' := congrArg Multiplicative.ofAdd (map_zero _)
  map_mul' g h := congrArg Multiplicative.ofAdd (by
    rw [LineIsometry.shift_mul, map_add, map_add, map_mul,
      evalAt_of_odd g.oddIsometry.parity_translation, zero_mul, add_zero]
    rfl)

variable {S : Supermanifold.{0}} {Y : LineFamily S} (c : GlobalCoords Y)
  (g : LineIsometry (S.functions ⊤))

/-- The length of the circle over `s`. -/
abbrev length (s : S.space) : ℝ := (shiftAt s g).toAdd

theorem time_move_zpow (n : ℤ) (y : Y.total.space) :
    c.time (c.move c (.id S) (g ^ n) y) = n * length g (Y.proj y) + c.time y := by
  refine (c.time_move c _ _ y).trans (congrArg (· + _) ?_)
  refine (congrArg Multiplicative.toAdd (map_zpow (shiftAt (Y.proj y)) g n)).trans ?_
  rw [toAdd_zpow, zsmul_eq_mul]

theorem time_div_move_zpow (hg : ∀ s, 0 < length g s) (n : ℤ) (y : Y.total.space) :
    c.time (c.move c (.id S) (g ^ n) y) / length g (Y.proj (c.move c (.id S) (g ^ n) y)) =
      n + c.time y / length g (Y.proj y) := by
  rw [show Y.proj (c.move c (.id S) (g ^ n) y) = Y.proj y from c.proj_move c _ _ y,
    time_move_zpow, add_div, mul_div_cancel_right₀ _ (hg _).ne']

theorem continuous_length : Continuous (length g) :=
  (continuous_evalAt g.shift).comp (Homeomorph.Set.univ S.space).symm.continuous

variable (hg : ∀ s, 0 < length g s)

/-- The points of `S × ℝ` in the coordinate in which the circles have length one. -/
def rescale : S.space × ℝ ≃ₜ S.space × ℝ where
  toFun x := (x.1, x.2 / length g x.1)
  invFun x := (x.1, x.2 * length g x.1)
  left_inv x := Prod.ext rfl (div_mul_cancel₀ _ (hg x.1).ne')
  right_inv x := Prod.ext rfl (mul_div_cancel_right₀ _ (hg x.1).ne')
  continuous_toFun := continuous_fst.prodMk (continuous_snd.div
    ((continuous_length g).comp continuous_fst) fun x => (hg x.1).ne')
  continuous_invFun := continuous_fst.prodMk (continuous_snd.mul
    ((continuous_length g).comp continuous_fst))

/-- The point of the circle of length one. -/
def circleMap (y : Y.total.space) : S.space × AddCircle (1 : ℝ) :=
  (Y.proj y, ((c.time y / length g (Y.proj y) : ℝ) : AddCircle (1 : ℝ)))

include hg in
theorem isOpenQuotientMap_circleMap : IsOpenQuotientMap (c.circleMap g) :=
  (IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk).comp
    ((rescale g hg).isOpenQuotientMap.comp c.homeomorph.isOpenQuotientMap)

include hg in
theorem circleMap_eq_iff {x y : Y.total.space} :
    c.circleMap g x = c.circleMap g y ↔ ∃ n : ℤ, c.move c (.id S) (g ^ n) x = y := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 (congrArg Prod.snd h))
    have h₁ : Y.proj x = Y.proj y := congrArg Prod.fst h
    refine ⟨n, (rescale g hg).injective.comp c.homeomorph.injective (Prod.ext ?_ ?_)⟩
    · exact (c.proj_move c _ _ x).trans h₁
    · refine (c.time_div_move_zpow g hg n x).trans ?_
      rw [zsmul_one] at hn
      exact (add_comm _ _).trans (eq_neg_add_iff_add_eq.1 hn)
  · rintro ⟨n, rfl⟩
    refine Prod.ext (c.proj_move c (.id S) (g ^ n) x).symm (QuotientAddGroup.eq.2 ?_)
    exact AddSubgroup.mem_zmultiples_iff.2 ⟨n, by
      rw [c.time_div_move_zpow g hg, zsmul_one]
      ring⟩

include hg in
theorem exists_small (y : Y.total.space) : ∃ U : Opens Y.total.space, y ∈ U ∧
    ∀ z ∈ U, ∀ n : ℤ, c.move c (.id S) (g ^ n) z ∈ U → n = 0 := by
  let u (z : Y.total.space) : ℝ := c.time z / length g (Y.proj z)
  have hu : Continuous u := ((rescale g hg).continuous.comp c.homeomorph.continuous).snd
  refine ⟨⟨{z | |u z - u y| < 1 / 2}, isOpen_lt (hu.sub continuous_const).abs continuous_const⟩, ?_,
    fun z (hz : |u z - u y| < 1 / 2) n hn => ?_⟩
  · change |u y - u y| < 1 / 2
    simp
  · have h : |u (c.move c (.id S) (g ^ n) z) - u y| < 1 / 2 := hn
    rw [show u _ = n + u z from c.time_div_move_zpow g hg n z, add_comm] at h
    exact eq_zero_of_abs_sub_lt hz h

/-- The powers of an isometry that moves the time forward. -/
def circleCovering : Covering Y.total (Multiplicative ℤ) (S.space × AddCircle (1 : ℝ)) where
  proj := ⟨c.circleMap g, (c.isOpenQuotientMap_circleMap g hg).continuous⟩
  isOpenQuotientMap_proj := c.isOpenQuotientMap_circleMap g hg
  act n := c.move c (.id S) (g ^ n.toAdd)
  act_one := (congrArg (c.move c _) (zpow_zero g)).trans c.move_one
  act_mul n m := by
    refine Eq.trans ?_ (c.move_comp_move c c _ _ _ _).symm
    refine congrArg (c.move c _) ((zpow_add g n.toAdd m.toAdd).trans (congrArg (· * _) ?_))
    exact (LineIsometry.ext (S.restrict_refl _ _) (SuperCommAlgebra.OddIsometry.ext
      (S.restrict_refl _ _) (S.restrict_refl _ _))).symm
  proj_eq_iff _ _ := c.circleMap_eq_iff g hg
  exists_small := c.exists_small g hg

/-- The quotient of `S × ℝ^{1|1}` by the powers of an isometry that moves the time forward. -/
def circle : LineFamily S :=
  Y.quotient (c.circleCovering g hg) (.id S) (fun _ => ⟨⊤, trivial, isOpenEmbeddingOn_id ⊤⟩)
    fun n => ⟨.id S, c.isometry c (.id S) (g ^ n.toAdd), rfl, rfl⟩

end Supermanifold.LineFamily.GlobalCoords

end
