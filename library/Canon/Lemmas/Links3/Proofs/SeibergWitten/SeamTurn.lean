/-
The map dual to a seam is the collapse map of a bicollar.
-/
import Canon.Lemmas.BranchedCover.ThreeFold.ArcShape
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.SeamMap
import Canon.Published3.Topology.CollapseMap

/-!
# Maps dual to seams are collapse maps

The map dual to a seam of a cut three-manifold turns once across the collar of the seam and is one
elsewhere.  It turns at a smooth speed which vanishes near both sides, while a collapse map turns at
constant speed.  With the height of the collar rescaled accordingly, the collar becomes a bicollar
of the middle torus of the seam, and the map dual to the seam is its collapse map.

## Main definitions

* `Published3.Links.seamTorus`: the middle torus of a seam.
* `Published3.Links.seamBicollar`: its bicollar.

## Main results

* `Published3.Links.exists_isCollapseMap_seamTurn`: the map dual to a seam is the collapse map.
-/

open Set Function Topology Real Module
open SeibergWitten.TorsionSide SeibergWitten.Cylinder

noncomputable section

namespace Published3.Links

/-- The height on the collar of a seam for which the dual map turns at constant speed: on the part
of the collar where the map turns it is twice the share of the turn already made, minus one, and
beyond that part it is eight times the old height.  It is continuous but has kinks at `±1/8`, which
a bicollar, being topological, allows. -/
def turnHeight (s : ℝ) : ℝ :=
  2 * smoothTransition (4 * s + 1 / 2) - 1 + max (8 * s - 1) 0 + min (8 * s + 1) 0

/-- Above the part of the collar where the map turns the new height is eight times the old one. -/
theorem turnHeight_of_ge {s : ℝ} (hs : 1 / 8 ≤ s) : turnHeight s = 8 * s := by
  rw [turnHeight, smoothTransition.one_of_one_le (by linarith), max_eq_left (by linarith),
    min_eq_right (by linarith)]
  ring

/-- Below the part of the collar where the map turns the new height is eight times the old one. -/
theorem turnHeight_of_le {s : ℝ} (hs : s ≤ -(1 / 8)) : turnHeight s = 8 * s := by
  rw [turnHeight, smoothTransition.zero_of_nonpos (by linarith), max_eq_right (by linarith),
    min_eq_left (by linarith)]
  ring

/-- Where the map turns the new height is read off the share of the turn already made. -/
theorem turnHeight_of_abs_le {s : ℝ} (hs : |s| ≤ 1 / 8) :
    turnHeight s = 2 * smoothTransition (4 * s + 1 / 2) - 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hs
  rw [turnHeight, max_eq_right (by linarith), min_eq_right (by linarith), add_zero, add_zero]

/-- The map turns exactly between the new heights minus one and one. -/
theorem abs_turnHeight_le_one {s : ℝ} : |turnHeight s| ≤ 1 ↔ |s| ≤ 1 / 8 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra! hs
    rcases lt_abs.1 hs with hs | hs
    · rw [turnHeight_of_ge hs.le] at h
      linarith [(abs_le.1 h).2]
    · rw [turnHeight_of_le (by linarith)] at h
      linarith [(abs_le.1 h).1]
  · rw [turnHeight_of_abs_le h]
    exact abs_le.2 ⟨by linarith [smoothTransition.nonneg (4 * s + 1 / 2)],
      by linarith [smoothTransition.le_one (4 * s + 1 / 2)]⟩

/-- The new height increases strictly with the old one. -/
theorem strictMono_turnHeight : StrictMono turnHeight := fun x y hxy => by
  have hS := smoothTransition.monotone (show 4 * x + 1 / 2 ≤ 4 * y + 1 / 2 by linarith)
  have hM : max (8 * x - 1) 0 ≤ max (8 * y - 1) 0 := max_le_max (by linarith) le_rfl
  have hm : min (8 * x + 1) 0 ≤ min (8 * y + 1) 0 := min_le_min (by linarith) le_rfl
  simp only [turnHeight]
  rcases lt_or_ge (1 / 8) y with hy | hy
  · have : max (8 * x - 1) 0 < max (8 * y - 1) 0 := by
      rw [max_eq_left (show (0 : ℝ) ≤ 8 * y - 1 by linarith)]
      exact max_lt (by linarith) (by linarith)
    linarith
  rcases lt_or_ge x (-(1 / 8)) with hx | hx
  · have : min (8 * x + 1) 0 < min (8 * y + 1) 0 := by
      rw [min_eq_left (show 8 * x + 1 ≤ 0 by linarith)]
      exact lt_min (by linarith) (by linarith)
    linarith
  · have := BranchedCover.strictMonoOn_smoothTransition
      (show 4 * x + 1 / 2 ∈ Icc (0 : ℝ) 1 from ⟨by linarith, by linarith⟩)
      (show 4 * y + 1 / 2 ∈ Icc (0 : ℝ) 1 from ⟨by linarith, by linarith⟩) (by linarith)
    linarith

/-- Every real number is a new height. -/
theorem surjective_turnHeight : Surjective turnHeight := fun t => by
  have hc : Continuous turnHeight := by
    unfold turnHeight
    have := smoothTransition.continuous
    fun_prop
  refine mem_range_of_exists_le_of_exists_ge hc ⟨min (-(1 / 8)) (t / 8), ?_⟩
    ⟨max (1 / 8) (t / 8), ?_⟩
  · rw [turnHeight_of_le (min_le_left _ _)]
    linarith [min_le_right (-(1 / 8)) (t / 8)]
  · rw [turnHeight_of_ge (le_max_left _ _)]
    linarith [le_max_right (1 / 8) (t / 8)]

/-- The change of height as a homeomorphism of the line. -/
def turnHomeomorph : ℝ ≃ₜ ℝ :=
  (strictMono_turnHeight.orderIsoOfSurjective _ surjective_turnHeight).toHomeomorph

/-- The homeomorphism takes a height to the new height. -/
theorem turnHomeomorph_apply (s : ℝ) : turnHomeomorph s = turnHeight s :=
  rfl

/-- Beyond the part of the collar where the dual map turns its value is one. -/
theorem exp_smoothTransition_eq_one {s : ℝ} (hs : 1 / 8 ≤ |s|) :
    Circle.exp (2 * π * smoothTransition (4 * s + 1 / 2)) = 1 := by
  rcases le_abs.1 hs with h | h
  · rw [smoothTransition.one_of_one_le (by linarith), mul_one, Circle.exp_two_pi]
  · rw [smoothTransition.zero_of_nonpos (by linarith), mul_zero, Circle.exp_zero]

variable {M : TorusManifold} {ι : Type} {P : ι → TorusManifold} (C : TorusCut M P)
  {n : ι → ℕ} {b : ∀ a, Basis (Fin (n a)) ℤ (P a).H} (d : ∀ a, (P a).Data (b a))
  (k : Fin C.numSeams)

/-- The thickened torus around a seam, in the coordinates of its first side. -/
def seamEnd : C(Torus × ℝ, M.carrier) :=
  (C.incl _).comp ((P _).torusEnd (C.side (k, false)).2)

/-- The thickened torus is openly embedded. -/
theorem isOpenEmbedding_seamEnd : IsOpenEmbedding (seamEnd C k) :=
  (C.isOpenEmbedding_incl _).comp ((P _).isOpenEmbedding_torusEnd _)

/-- The middle torus of a seam. -/
def seamTorus : C(Torus, M.carrier) :=
  (seamEnd C k).comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 0))

/-- The bicollar of the middle torus of a seam: the collar of the seam with its height rescaled. -/
def seamBicollar : (seamTorus C k).Bicollar where
  toFun := (seamEnd C k).comp ⟨Prod.map id turnHomeomorph.symm, by fun_prop⟩
  isOpenEmbedding := (isOpenEmbedding_seamEnd C k).comp
    ((Homeomorph.refl _).prodCongr turnHomeomorph.symm).isOpenEmbedding
  zero x := by
    have h : turnHomeomorph.symm 0 = 0 := by
      rw [Homeomorph.symm_apply_eq, turnHomeomorph_apply, turnHeight_of_abs_le (by norm_num)]
      have := BranchedCover.smoothTransition_one_sub (1 / 2)
      norm_num at this ⊢
      linarith
    simp [seamTorus, h]

/-- A point of the thickened torus in the coordinates of the collar of the seam. -/
theorem exists_seamCollar_eq_seamEnd (p : Torus × ℝ) :
    ∃ y : Fin 3 → ℝ, y 2 = p.2 ∧ C.seamCollar d k y = seamEnd C k p := by
  obtain ⟨z, rfl⟩ := TorusManifold.surjective_torusCover p
  obtain ⟨y, rfl⟩ := ((d _).endCoord (C.side (k, false)).2).surjective z
  exact ⟨y, ((d _).endCoord_two _ y).symm, rfl⟩

/-- The map dual to a seam is one off the part of the collar of height less than one. -/
theorem seamTurn_eq_one {x : M.carrier} (hx : ∀ p, |p.2| < 1 → seamEnd C k p ≠ x) :
    C.seamTurn d k x = 1 := by
  refine collarExtend_of_notMem _ _ fun ⟨y, hy, hxy⟩ => ?_
  obtain ⟨p, hp, hyp⟩ := TorusCut.sideMap_eq_incl_torusEnd (C := C) (d := d) (k, false) y
  exact hx p (by rwa [hp]) (hyp.symm.trans hxy)

/-- The values of the map dual to a seam on the thickened torus around it. -/
theorem seamTurn_seamEnd (p : Torus × ℝ) :
    C.seamTurn d k (seamEnd C k p) = Circle.exp (2 * π * smoothTransition (4 * p.2 + 1 / 2)) := by
  rcases lt_or_ge |p.2| 1 with hp | hp
  · obtain ⟨y, hy, h⟩ := exists_seamCollar_eq_seamEnd C d k p
    rw [← h, C.seamTurn_seamCollar d k (show |y 2| < 1 by rwa [hy]), hy, Circle.coe_exp]
  · rw [exp_smoothTransition_eq_one (by linarith), Circle.coe_one]
    refine seamTurn_eq_one C d k fun q hq h => ?_
    rw [(isOpenEmbedding_seamEnd C k).injective h] at hq
    exact hp.not_gt hq

/-- **The map dual to a seam is a collapse map**: it is the collapse map of the bicollar of the
middle torus of the seam. -/
theorem exists_isCollapseMap_seamTurn :
    ∃ u : C(M.carrier, Circle), IsCollapseMap (seamBicollar C k) u ∧
      ∀ x, (u x : ℂ) = C.seamTurn d k x := by
  refine ⟨⟨fun x => ⟨C.seamTurn d k x, mem_sphere_zero_iff_norm.2 (C.norm_seamTurn d k x)⟩,
    (C.contMDiff_seamTurn d k).continuous.subtype_mk _⟩, ⟨fun x t ht => ?_, fun y hy => ?_⟩,
    fun x => rfl⟩
  · obtain ⟨s, rfl⟩ := turnHomeomorph.surjective t
    refine Circle.ext ((seamTurn_seamEnd C d k _).trans ?_)
    simp only [ContinuousMap.coe_mk, Prod.map_apply, Homeomorph.symm_apply_apply]
    rw [turnHomeomorph_apply, turnHeight_of_abs_le (abs_turnHeight_le_one.1 (abs_le.2 ht))]
    congr 2
    ring
  · refine Circle.ext (?_ : C.seamTurn d k y = 1)
    by_cases h : ∃ p, seamEnd C k p = y
    · obtain ⟨⟨x, s⟩, rfl⟩ := h
      rw [seamTurn_seamEnd, exp_smoothTransition_eq_one, Circle.coe_one]
      by_contra! hs
      refine hy ⟨(x, turnHomeomorph s), ⟨mem_univ _, abs_le.1 (abs_turnHeight_le_one.2 hs.le)⟩, ?_⟩
      simp [seamBicollar]
    · exact seamTurn_eq_one C d k fun p _ hp => h ⟨p, hp⟩

end Published3.Links

end
