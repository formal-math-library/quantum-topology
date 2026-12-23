/-
The eigenvalue of a turn of a point of a standard sphere in a vacua modular functor.
-/
import Canon.TopologicalTheories.ConformalBlocks.VacuaModularFunctor
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.SphereCurve
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.SphereHom
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.SphereMotions
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Factorisation.EnergyVectors
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.SectionImage
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Paths.TurnPath
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.Evaluation
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Union.AssocImage

/-!
# The eigenvalue of a turn of a point

Full turns of a small cap about a point of the standard sphere turn the coordinate there uniformly
and fix those at the other points, so a covariantly constant section is multiplied by the
exponential of minus the angle times the energy, and the morphism of `k` turns with the integer
`s` is `exp (2 π i k Δ) exp (-π i c s / 4)`, `Δ` being the conformal weight of the label.

## Main results

* `FarTopology.ConformalBlocks.PointedCurve.IsTurning.isExtension_curve`: the end of a turning
  path read as a given curve.
* `FarTopology.ConformalBlocks.isTurning_pointCap`: the turns of a cap.
* `FarTopology.ConformalBlocks.IsVacuaModularFunctor.map_pointTurnHom`: the eigenvalue.
-/

open Set Filter Function Topology BordismB BordismB.MarkedSurface CFT
open scoped Manifold ContDiff TensorProduct RealInnerProductSpace

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

noncomputable section

namespace FarTopology.ConformalBlocks

/-- **A curve which is the image of `c` under a stage of a turning family**, with the coordinates
of `c` near the points, is the curve of the path at that time. -/
theorem PointedCurve.IsTurning.isExtension_curve {S : MarkedSurface} {m : ℕ}
    {c d : PointedCurve S m} {φ : ℝ → S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    {θ : PointIndex S m → ℝ} (h : PointedCurve.IsTurning c φ θ) {τ : ℝ}
    (hd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (M := c.complexStructure.Curve)
      (M' := d.complexStructure.Curve) (φ τ))
    (hi : ∀ i, d.point i = c.point i ∧ d.coord i =ᶠ[𝓝 (c.point i)] c.coord i) :
    IsExtension (Embedding.refl _) (h.curve τ) d := by
  refine ⟨?_, fun i => ?_⟩
  · have h1 := hd.comp
      ((c.complexStructure.imageEquiv (φ τ) (h.preserves τ)).symm.mdifferentiable (by simp))
    exact fun y => (h1 y).congr_of_eventuallyEq
      (.of_forall fun y => ((φ τ).apply_symm_apply y).symm)
  · rw [show i.map id (Embedding.refl (Fin m)) = i by cases i <;> rfl, h.curve_point]
    exact ⟨(hi i).1, (hi i).2.trans (h.curve_coord_eventuallyEq τ i).symm⟩

/-- The rates of `k` turns at the `j`-th standard point. -/
def turnRate (n : ℕ) (j : Fin n) (k : ℤ) : PointIndex (standardSphere n) 0 → ℝ :=
  Sum.elim (fun p => if (standardNumbering n).symm p = j then 2 * Real.pi * k else 0) fun i =>
    i.elim0

/-- The rate at the `l`-th standard point. -/
theorem turnRate_inl (n : ℕ) (j l : Fin n) (k : ℤ) :
    turnRate n j k (Sum.inl (standardNumbering n l)) = if l = j then 2 * Real.pi * k else 0 := by
  show (if (standardNumbering n).symm (standardNumbering n l) = j then _ else _) = _
  rw [Equiv.symm_apply_apply]

/-- The `l`-th standard point is in the middle of its coordinate. -/
theorem standardPoint_mem_sphereCoord_source (n : ℕ) (l : Fin n) :
    standardPoint n l ∈ (sphereCoord (standardAngle n l)).source := by
  show ⟪Surface.equatorPoint (standardAngle n l), (standardPoint n l).1⟫ ≠ -1
  rw [standardPoint_val, Surface.inner_equatorPoint, sub_self,
    Real.cos_zero]
  norm_num

/-- A small cap about another standard point fixes a neighbourhood of this one. -/
theorem eventually_pointCap_eq_self {n : ℕ} [NeZero n] {j l : Fin n} (h : l ≠ j) (c : ℝ) :
    ∀ᶠ y in 𝓝 (standardPoint n l : (ClosedOrientedManifold.sphere 2).carrier),
      pointCap n j c y = y := by
  have hc : Continuous fun y : (ClosedOrientedManifold.sphere 2).carrier =>
      ⟪Surface.equatorPoint (standardAngle n j), y.1⟫ := by fun_prop
  have hn : (2 : ℝ) ≤ n := by
    exact_mod_cast (by have := Fin.val_ne_of_ne h; omega : 2 ≤ n)
  have hπ := Real.pi_pos
  have hlt : ⟪Surface.equatorPoint (standardAngle n j), (standardPoint n l).1⟫ <
      Real.cos (Real.pi / (2 * n)) := by
    rw [standardPoint_val, Surface.inner_equatorPoint]
    refine (cos_standardAngle_sub_le h.symm).trans_lt
      (Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_)
    · rw [div_le_iff₀ (by positivity)]
      nlinarith
    · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
  filter_upwards [(hc.tendsto _).eventually (gt_mem_nhds hlt)] with y hy
  refine Subtype.ext ((pointCap_val n j _ y).trans (Surface.equatorTurn_of_cos_eq_one ?_))
  rw [capAngle_of_ge (cos_pointRadius n) hy.le, Real.cos_zero]

/-- A small cap multiplies the coordinate near its centre by the unit number of its angle. -/
theorem eventually_sphereCoord_pointCap {n : ℕ} [NeZero n] (j : Fin n) (c : ℝ) :
    ∀ᶠ y in 𝓝 (standardPoint n j : (ClosedOrientedManifold.sphere 2).carrier),
      sphereCoord (standardAngle n j) (pointCap n j c y) =
        Complex.exp ((c : ℂ) * Complex.I) * sphereCoord (standardAngle n j) y := by
  have hc : Continuous fun y : (ClosedOrientedManifold.sphere 2).carrier =>
      ⟪Surface.equatorPoint (standardAngle n j), y.1⟫ := by fun_prop
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
  have hπ := Real.pi_pos
  have hlt : Real.cos (Real.pi / (4 * n)) <
      ⟪Surface.equatorPoint (standardAngle n j), (standardPoint n j).1⟫ := by
    rw [standardPoint_val, Surface.inner_equatorPoint, sub_self]
    refine Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl ?_ (by positivity)
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  filter_upwards [(hc.tendsto _).eventually (lt_mem_nhds hlt),
    (sphereCoord (standardAngle n j)).open_source.mem_nhds
      (standardPoint_mem_sphereCoord_source n j)] with y hy hys
  refine (sphereCoord_equatorTurn (contDiff_capAngle _ _ _) hys).trans ?_
  rw [capAngle_of_le (cos_pointRadius n) hy.le]

/-- A small cap fixes every standard point. -/
theorem pointCap_standardPoint {n : ℕ} [NeZero n] (j l : Fin n) (c : ℝ) :
    pointCap n j c (standardPoint n l) = standardPoint n l := by
  by_cases h : l = j
  · subst h
    refine Subtype.ext ((pointCap_val n l _ _).trans ?_)
    rw [standardPoint_val, Surface.equatorTurn_equatorPoint]
  · exact (eventually_pointCap_eq_self h c).self_of_nhds

/-- **The turns of a cap turn the standard curve.** -/
theorem isTurning_pointCap (n : ℕ) [NeZero n] (j : Fin n) (k : ℤ) :
    PointedCurve.IsTurning (standardCurve n)
      (fun τ => pointCap n j (2 * Real.pi * k * τ)) (turnRate n j k) := by
  have hfix : ∀ τ l, ∀ᶠ y in 𝓝 (standardPoint n l : (ClosedOrientedManifold.sphere 2).carrier),
      sphereCoord (standardAngle n l) (pointCap n j (2 * Real.pi * k * τ) y) =
        PointedCurve.turnFactor (if l = j then 2 * Real.pi * k else 0) τ *
          sphereCoord (standardAngle n l) y := by
    intro τ l
    by_cases hlj : l = j
    · subst hlj
      filter_upwards [eventually_sphereCoord_pointCap l (2 * Real.pi * k * τ)] with y hy
      rw [hy, if_pos rfl, PointedCurve.turnFactor]
    · filter_upwards [eventually_pointCap_eq_self hlj (2 * Real.pi * k * τ)] with y hy
      rw [hy, if_neg hlj]
      simp [PointedCurve.turnFactor]
  refine ⟨contMDiff_pointCap_family n j _, fun τ => preserves_pointCap n j _, ?_, ?_⟩
  · rintro τ (p | i)
    · obtain ⟨l, rfl⟩ := (standardNumbering n).surjective p
      exact pointCap_standardPoint j l _
    · exact i.elim0
  · rintro τ (p | i)
    · obtain ⟨l, rfl⟩ := (standardNumbering n).surjective p
      show ∀ᶠ y in 𝓝 (standardPoint n l : (ClosedOrientedManifold.sphere 2).carrier),
        sphereCoord (standardAngle n ((standardNumbering n).symm (standardNumbering n l)))
          (pointCap n j _ y) = PointedCurve.turnFactor
            (if (standardNumbering n).symm (standardNumbering n l) = j then _ else _) τ *
          sphereCoord (standardAngle n ((standardNumbering n).symm (standardNumbering n l))) y
      rw [Equiv.symm_apply_apply]
      exact hfix τ l
    · exact i.elim0

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ}

/-- A diffeomorphism which fixes the marked points moves no factor. -/
theorem pushForm_of_indexEquiv_eq {S : MarkedSurface} {m : ℕ} {φ : Morphism.MarkedDiffeo S S}
    (hφ : ∀ i, indexEquiv φ m i = i) {l : S.points → Weight N K}
    (hl : ∀ p : S.points, l ⟨φ.1 p, (φ.2.apply_mem_points_iff p).2 p.2⟩ = l p)
    (Φ : Module.Dual ℂ (StateSpace hN l m)) : pushForm hN φ l l hl Φ = Φ := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun u => ?_)
  refine (congrArg Φ (pullTensor_tprod hl u)).trans (congrArg Φ (congrArg _ (funext fun i => ?_)))
  have h : ∀ i' (_ : i' = i) (h : pointWeight hN l i' = pointWeight hN l i),
      moduleCast hN h (u i') = u i := by
    rintro _ rfl h
    rfl
  exact h _ (hφ i) _

/-- **A turn of a point multiplies a section** by the exponential of minus the angle times the
conformal weight there. -/
theorem apply_image_pointTurn {n : ℕ} [NeZero n]
    {L : (standardSphere n).points → Weight N K} (Φ : flatSections hN L) (j : Fin n) (k : ℤ) :
    Φ.1 0 ((standardCurve n).image (pointTurn n j k)) =
      Complex.exp (-(2 * (Real.pi : ℂ) * k * Complex.I *
        conformalWeight (L (standardNumbering n j)))) • Φ.1 0 (standardCurve n) := by
  set c := standardCurve n
  set φ := pointTurn n j k
  have h := isTurning_pointCap n j k
  have himg := c.isImage_image φ
  have hidx : ∀ i, indexEquiv φ 0 i = i := by
    rintro (p | i)
    · obtain ⟨l, rfl⟩ := (standardNumbering n).surjective p
      exact congrArg Sum.inl (Subtype.ext (pointTurn_apply n j l k))
    · exact i.elim0
  have h1 : pointCap n j (2 * Real.pi * k * 1) = φ.1 := by rw [mul_one]; rfl
  have e1 : Φ.1 0 (c.image φ) = Φ.1 0 (h.curve 1) := by
    refine (flatSection_eq_of_isExtension_refl Φ (h.isExtension_curve ?_ fun i => ?_)).symm
    · show MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (M := c.complexStructure.Curve)
        (M' := (c.image φ).complexStructure.Curve) (pointCap n j (2 * Real.pi * k * 1))
      rw [h1]
      exact himg.1
    have hp : φ.1 (c.point i) = c.point i := h1 ▸ h.apply_point 1 i
    refine ⟨by rw [← hp, ← himg.point_eq, hidx], ?_⟩
    have ht : Tendsto φ.1.symm (𝓝 (c.point i)) (𝓝 (c.point i)) := by
      have h' := φ.1.symm.continuous.tendsto (c.point i)
      have hs : φ.1.symm (c.point i) = c.point i := φ.1.toEquiv.symm_apply_eq.2 hp.symm
      rwa [hs] at h'
    filter_upwards [ht.eventually (himg.coord_eventuallyEq i),
      ht.eventually (h1 ▸ h.coord_apply 1 i)] with y hy hy'
    rw [hidx] at hy
    replace hy : (c.image φ).coord i y = c.coord i (φ.1.symm y) :=
      (congrArg ((c.image φ).coord i) (φ.1.apply_symm_apply y).symm).trans hy
    replace hy' : c.coord i y =
        PointedCurve.turnFactor (turnRate n j k i) 1 * c.coord i (φ.1.symm y) :=
      (congrArg (c.coord i) (φ.1.apply_symm_apply y).symm).trans hy'
    rw [hy, hy']
    rcases i with p | i
    · by_cases hpj : (standardNumbering n).symm p = j
      · have hone : PointedCurve.turnFactor (2 * Real.pi * k) 1 = 1 := by
          rw [PointedCurve.turnFactor, ← Complex.exp_int_mul_two_pi_mul_I k]
          push_cast
          ring_nf
        simp [turnRate, hpj, hone]
      · simp [turnRate, PointedCurve.turnFactor, hpj]
    · exact i.elim0
  have e0 : Φ.1 0 (h.curve 0) = Φ.1 0 c := by
    refine flatSection_eq_of_isExtension_refl Φ (h.isExtension_curve ?_ fun i => ⟨rfl, .rfl⟩)
    exact fun y => (mdifferentiable_id y).congr_of_eventuallyEq (.of_forall fun x => by
      show pointCap n j (2 * Real.pi * k * 0) x = x
      rw [mul_zero]
      exact pointCap_zero n j x)
  refine ext_energyVectors fun u d hu => ?_
  rw [e1, LinearMap.smul_apply, smul_eq_mul, h.apply_curve Φ hu 1, e0]
  congr 1
  refine (congrArg (fun z : ℂ => Complex.exp (-z * (1 : ℝ)))
    (Fintype.sum_eq_single (Sum.inl (standardNumbering n j)) ?_)).trans ?_
  · rintro (p | i) hne
    · obtain ⟨q, rfl⟩ := (standardNumbering n).surjective p
      have hq : q ≠ j := fun e => hne (e ▸ rfl)
      have := (turnRate_inl n j q k).trans (if_neg hq)
      simp only [mul_eq_zero, Complex.ofReal_eq_zero]
      exact .inl (.inl this)
    · exact i.elim0
  · have := (turnRate_inl n j j k).trans (if_pos rfl)
    erw [this]
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-(k * d (Sum.inl (standardNumbering n j))), ?_⟩
    show -(((2 * Real.pi * k : ℝ) : ℂ) * Complex.I *
        ((conformalWeight (L (standardNumbering n j)) : ℂ) +
          d (Sum.inl (standardNumbering n j)))) * ((1 : ℝ) : ℂ) = _
    push_cast
    ring

namespace IsVacuaModularFunctor

/-- **The eigenvalue of a turn of a point**: `k` turns at a point with the label of conformal
weight `Δ`, with the integer `s`, act by `exp (2 π i k Δ) exp (-π i c s / 4)`. -/
theorem map_pointTurnHom {W : BordismB.ModularFunctor (LevelLabel hN K)}
    (hW : IsVacuaModularFunctor W) {n : ℕ} [NeZero n] (l : Fin n → LevelLabel hN K) (j : Fin n)
    (k s : ℤ) (x : W.obj (standardLabeled l)) :
    W.map (pointTurnHom l j k s) x =
      (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * k * conformalWeight (l j).weight) *
        Complex.exp (-((Real.pi : ℂ) * Complex.I * centralCharge N K * s) / 4)) • x := by
  obtain ⟨e, hmap, -, -⟩ := hW
  let c : PointedCurve (standardLabeled l).toMarkedSurface 0 := standardCurve n
  let φ : Morphism.MarkedDiffeo (standardLabeled l).toMarkedSurface
    (standardLabeled l).toMarkedSurface := pointTurn n j k
  refine (e _).injective ((bijective_vacuumValue hN _ (c.image φ)).1 (Subtype.ext ?_))
  show (e _ (W.map _ x)).1 0 (c.image φ) = (e _ (_ • x)).1 0 (c.image φ)
  have : Subsingleton (AlgebraicTopology.singularCohomologyB ℤ
      (standardLabeled l).toMarkedSurface.surface.carrier ℤ 1) :=
    subsingleton_cohomology_standardSphere n
  have hΨ := (isPushforward_iff _).1 (hmap _ _ (pointTurnHom l j k s) x φ rfl 0 c _
    (c.isImage_image φ))
  rw [ghostFactor_of_subsingleton] at hΨ
  have hidx : ∀ i, indexEquiv φ 0 i = i := by
    rintro (p | i)
    · obtain ⟨q, rfl⟩ := (standardNumbering n).surjective p
      exact congrArg Sum.inl (Subtype.ext (pointTurn_apply n j q k))
    · exact i.elim0
  refine hΨ.trans ((pushForm_of_indexEquiv_eq hidx _ _).trans ?_)
  rw [map_smul, Submodule.coe_smul, Pi.smul_apply, Pi.smul_apply]
  refine Eq.trans ?_ (congrArg (_ • ·) (apply_image_pointTurn (e _ x) j k).symm)
  refine Eq.trans ?_ (smul_smul _ _ _).symm
  refine congrArg (fun r : ℂ => r • (e (standardLabeled l) x).1 0 c) ?_
  have hw : labelWeight (standardLabeled l) (standardNumbering n j) = (l j).weight :=
    congrArg LevelLabel.weight (standardLabeled_label l j)
  show Complex.exp (-(Real.pi * Complex.I * (centralCharge N K / 2) * (s : ℂ)) / 2) = _
  erw [hw]
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  ring

end IsVacuaModularFunctor

end FarTopology.ConformalBlocks

end
