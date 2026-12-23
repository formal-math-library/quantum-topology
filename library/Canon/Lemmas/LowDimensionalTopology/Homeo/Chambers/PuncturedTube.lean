/-
The group of a solid torus less its core.
-/
import Canon.Lemmas.FundamentalGroup.FreeLoopValue
import Canon.Lemmas.NormalSurfaces.SeifertClass.FibreClass
import Canon.Lemmas.NormalSurfaces.SeifertClass.TubeClasses

/-!
# The punctured solid torus

The solid torus less its core retracts by deformation onto its boundary torus, and shrinking it
towards the core is homotopic to the identity.  So maps of it have the same image on fundamental
groups as their restrictions to the boundary or to smaller copies.

## Main definitions

* `LowDimensionalTopology.Chambers.PuncturedTube`: the space.
* `LowDimensionalTopology.Chambers.rimMap`, `LowDimensionalTopology.Chambers.dirMap`, `LowDimensionalTopology.Chambers.shrink`:
  the boundary, the retraction and the smaller copies.
-/

open Set Topology FundamentalGroup Metric NormalSurfaces.SeifertClass
open scoped unitInterval

noncomputable section

namespace LowDimensionalTopology.Chambers

/-- The solid torus less its core. -/
abbrev PuncturedTube : Type :=
  {p : closedBall (0 : ℂ) 1 × Circle // (p.1 : ℂ) ≠ 0}

/-- The boundary torus in the punctured solid torus. -/
def rimMap : C(Circle × Circle, PuncturedTube) where
  toFun a := ⟨(⟨(a.1 : ℂ), mem_closedBall_zero_iff.2 (Circle.norm_coe a.1).le⟩, a.2),
    Circle.coe_ne_zero a.1⟩
  continuous_toFun := (((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk
    continuous_snd).subtype_mk _

/-- The radial retraction onto the boundary torus. -/
def dirMap : C(PuncturedTube, Circle × Circle) where
  toFun p := (⟨(p.1.1 : ℂ) / (‖(p.1.1 : ℂ)‖ : ℂ), mem_sphere_zero_iff_norm.2 (by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 p.2)])⟩, p.1.2)
  continuous_toFun := by
    have h : Continuous fun p : PuncturedTube => (p.1.1 : ℂ) := by fun_prop
    refine (Continuous.subtype_mk (h.div₀ (Complex.continuous_ofReal.comp h.norm) fun p =>
      Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 p.2)) _).prodMk (by fun_prop)

/-- The retraction fixes the boundary torus. -/
theorem dirMap_rimMap (a : Circle × Circle) : dirMap (rimMap a) = a :=
  Prod.ext (Circle.ext (by
    show (a.1 : ℂ) / ((‖(a.1 : ℂ)‖ : ℝ) : ℂ) = a.1
    rw [Circle.norm_coe, Complex.ofReal_one, div_one])) rfl

/-- The copy of a point at the factor `s` nearer the core. -/
def shrink (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1) : C(PuncturedTube, PuncturedTube) where
  toFun p := ⟨(⟨(s : ℂ) * (p.1.1 : ℂ), mem_closedBall_zero_iff.2 (by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
      exact mul_le_one₀ hs1 (norm_nonneg _) (mem_closedBall_zero_iff.1 p.1.1.2))⟩, p.1.2),
    mul_ne_zero (Complex.ofReal_ne_zero.2 hs0.ne') p.2⟩
  continuous_toFun := (((continuous_const.mul (continuous_subtype_val.comp
    (continuous_fst.comp continuous_subtype_val))).subtype_mk _).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _

/-- The norm of a shrunk point. -/
theorem norm_shrink_le {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (p : PuncturedTube) :
    ‖((shrink s hs0 hs1 p).1.1 : ℂ)‖ ≤ s := by
  show ‖(s : ℂ) * (p.1.1 : ℂ)‖ ≤ s
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
  exact mul_le_of_le_one_right hs0.le (mem_closedBall_zero_iff.1 p.1.1.2)

/-- A map that moves every point along its ray is homotopic to the identity by a homotopy that
keeps fixed the points at which the factor is one. -/
theorem exists_homotopy_id (f : C(PuncturedTube, PuncturedTube)) (c : C(PuncturedTube, ℝ))
    (hc : ∀ p, 0 < c p) (h : ∀ p, (f p).1.1 = (c p : ℂ) * (p.1.1 : ℂ) ∧ (f p).1.2 = p.1.2) :
    ∃ H : f.Homotopy (ContinuousMap.id _), ∀ t p, c p = 1 → H (t, p) = p := by
  have hbound : ∀ (t : I) (p : PuncturedTube),
      0 < (1 - (t : ℝ)) * c p + t ∧ ((1 - (t : ℝ)) * c p + t) * ‖(p.1.1 : ℂ)‖ ≤ 1 := fun t p => by
    have h1 : ‖((f p).1.1 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 (f p).1.1.2
    rw [(h p).1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc p).le] at h1
    have h2 : ‖(p.1.1 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 p.1.1.2
    refine ⟨?_, by nlinarith [t.2.1, t.2.2]⟩
    rcases t.2.2.lt_or_eq with ht | ht
    · nlinarith [t.2.1, hc p]
    · rw [ht]
      simp
  refine ⟨{
    toFun := fun q => ⟨(⟨(((1 - (q.1 : ℝ)) * c q.2 + q.1 : ℝ) : ℂ) * (q.2.1.1 : ℂ),
      mem_closedBall_zero_iff.2 (by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hbound _ _).1.le]
        exact (hbound _ _).2)⟩, q.2.1.2),
      mul_ne_zero (Complex.ofReal_ne_zero.2 (hbound _ _).1.ne') q.2.2⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun p => Subtype.ext (Prod.ext (Subtype.ext (by simp [(h p).1]))
      (h p).2.symm)
    map_one_left := fun p => Subtype.ext (Prod.ext (Subtype.ext (by simp)) rfl) }, fun t p hp => ?_⟩
  refine Subtype.ext (Prod.ext (Subtype.ext ?_) rfl)
  show (((1 - (t : ℝ)) * c p + t : ℝ) : ℂ) * (p.1.1 : ℂ) = _
  simp [hp]

/-- Shrinking is homotopic to the identity. -/
theorem nonempty_homotopy_shrink {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    Nonempty ((shrink s hs0 hs1).Homotopy (ContinuousMap.id _)) :=
  ⟨(exists_homotopy_id _ (ContinuousMap.const _ s) (fun _ => hs0) fun _ => ⟨rfl, rfl⟩).choose⟩

/-- The retraction followed by the inclusion is homotopic to the identity relative to the
boundary. -/
theorem exists_homotopy_rimMap :
    ∃ H : (rimMap.comp dirMap).Homotopy (ContinuousMap.id _),
      ∀ t p, ‖(p.1.1 : ℂ)‖⁻¹ = 1 → H (t, p) = p :=
  exists_homotopy_id _ ⟨fun p => ‖(p.1.1 : ℂ)‖⁻¹, (Continuous.inv₀ (by fun_prop) fun p =>
    norm_ne_zero_iff.2 p.2)⟩ (fun p => inv_pos.2 (norm_pos_iff.2 p.2)) fun p =>
      ⟨by
        show (p.1.1 : ℂ) / ((‖(p.1.1 : ℂ)‖ : ℝ) : ℂ) = ((‖(p.1.1 : ℂ)‖⁻¹ : ℝ) : ℂ) * (p.1.1 : ℂ)
        rw [Complex.ofReal_inv, div_eq_inv_mul], rfl⟩

/-- The punctured solid torus is path connected. -/
instance : PathConnectedSpace PuncturedTube := by
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  obtain ⟨H, -⟩ := exists_homotopy_rimMap
  refine ⟨⟨rimMap (1, 1)⟩, fun p q => ?_⟩
  exact (Joined.symm ⟨H.evalAt p⟩).trans
    (((PathConnectedSpace.joined (dirMap p) (dirMap q)).map rimMap.continuous).trans
      ⟨H.evalAt q⟩)

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A map homotopic to the identity is surjective on fundamental groups. -/
theorem map_surjective_of_homotopy_id {f : C(X, X)} (H : f.Homotopy (ContinuousMap.id X)) (x : X) :
    Function.Surjective (FundamentalGroup.map f x) := fun g => by
  let g' : FundamentalGroup X x := fundamentalGroupMulEquivOfPath (H.evalAt x) g
  refine ⟨g', (fundamentalGroupMulEquivOfPath (H.evalAt x)).injective ?_⟩
  exact (map_eq_mulEquivOfPath_evalAt H x g').symm.trans (map_id_apply x g')

/-- The image on fundamental groups of a map, between given base points. -/
abbrev loopImage (f : C(X, Y)) {x : X} {y : Y} (h : f x = y) : Subgroup (FundamentalGroup Y y) :=
  (mapOfEq f h).range

/-- A map through another has the smaller image. -/
theorem loopImage_comp_le {Z : Type*} [TopologicalSpace Z] (f : C(Y, Z)) (k : C(X, Y)) {x : X}
    {z : Z} (h : f (k x) = z) : loopImage (f.comp k) (show f.comp k x = z from h) ≤ loopImage f h :=
  fun _ ⟨u, hu⟩ => ⟨mapOfEq k rfl u, (mapOfEq_mapOfEq f k rfl h u).trans hu⟩

/-- A map after one homotopic to the identity has the same image. -/
theorem loopImage_comp_eq {Z : Type*} [TopologicalSpace Z] (f : C(Y, Z)) (k : C(Y, Y))
    (H : k.Homotopy (ContinuousMap.id Y)) {x : Y} {z : Z} (h : f (k x) = z) :
    loopImage (f.comp k) (show f.comp k x = z from h) = loopImage f h := by
  refine le_antisymm (loopImage_comp_le f k h) fun w ⟨u, hu⟩ => ?_
  obtain ⟨v, rfl⟩ := map_surjective_of_homotopy_id H x u
  refine ⟨v, ?_⟩
  rw [← hu, ← mapOfEq_rfl k v, mapOfEq_mapOfEq f k rfl h v]

/-- The change of base point along a path of the source carries images to images. -/
theorem map_loopImage (f : C(X, Y)) {a b : X} {x y : Y} (ha : f a = x) (hb : f b = y)
    (c : Path a b) (Γ : Path x y) (hΓ : ∀ t, Γ t = f (c t)) :
    (loopImage f ha).map (fundamentalGroupMulEquivOfPath Γ).toMonoidHom = loopImage f hb := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
    exact ⟨fundamentalGroupMulEquivOfPath c u, (mulEquivOfPath_mapOfEq f ha hb c Γ hΓ u).symm⟩
  · rintro _ ⟨u, rfl⟩
    refine ⟨_, ⟨(fundamentalGroupMulEquivOfPath c).symm u, rfl⟩, ?_⟩
    refine (mulEquivOfPath_mapOfEq f ha hb c Γ hΓ _).trans ?_
    rw [MulEquiv.apply_symm_apply]

/-- The image of a map of the punctured solid torus is that of its boundary torus. -/
theorem loopImage_rimMap (f : C(PuncturedTube, Y)) {a : Circle × Circle} {y : Y}
    (h : f (rimMap a) = y) :
    loopImage (f.comp rimMap) (show f.comp rimMap a = y from h) = loopImage f h := by
  refine le_antisymm (loopImage_comp_le f rimMap h) fun w ⟨u, hu⟩ => ?_
  obtain ⟨H, -⟩ := exists_homotopy_rimMap
  have key : ∀ p, Function.Surjective (FundamentalGroup.map rimMap (dirMap p)) := fun p g => by
    obtain ⟨v, rfl⟩ := map_surjective_of_homotopy_id H p g
    exact ⟨_, (map_comp_apply rimMap dirMap p v).symm⟩
  have hsurj := key (rimMap a)
  rw [dirMap_rimMap] at hsurj
  obtain ⟨v, rfl⟩ := hsurj u
  refine ⟨v, ?_⟩
  rw [← hu, ← mapOfEq_rfl rimMap v, mapOfEq_mapOfEq f rimMap rfl h v]

/-- The class of a curve through a map. -/
theorem map_positiveGenerator (g : C(Circle, X)) :
    FundamentalGroup.map g 1 (Circle.positiveGenerator 1) = circleClass g := by
  rw [Circle.eq_positiveGenerator Circle.fundamentalGroupEquiv_circleClass_id |>.symm]
  rfl

/-- The class of a straight curve on the torus. -/
theorem mapOfEq_torusLine (p q : ℤ) (g : C(Circle, Circle × Circle))
    (hg : ∀ θ, g θ = (θ ^ p, θ ^ q)) (h : g 1 = (1, 1)) :
    mapOfEq g h (Circle.positiveGenerator 1) = torusClass (1, 1) p q := by
  have key : ∀ (x : Circle × Circle) (hx : g 1 = x),
      mapOfEq g hx (Circle.positiveGenerator 1) = torusClass x p q := by
    rintro _ rfl
    rw [mapOfEq_rfl, map_positiveGenerator, circleClass_eq_torusClass]
    congr 1
    · rw [show ContinuousMap.fst.comp g = ⟨fun z : Circle => z ^ p, continuous_zpow p⟩ from
        ContinuousMap.ext fun θ => congrArg Prod.fst (hg θ)]
      exact Circle.degree_zpow p
    · rw [show ContinuousMap.snd.comp g = ⟨fun z : Circle => z ^ q, continuous_zpow q⟩ from
        ContinuousMap.ext fun θ => congrArg Prod.snd (hg θ)]
      exact Circle.degree_zpow q
  exact key _ h

end LowDimensionalTopology.Chambers
