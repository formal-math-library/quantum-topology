import Canon.CobordismProgram.Collapse.Proofs.BordismMember
import Canon.CobordismProgram.Collapse.Proofs.Ladder
import Canon.Lemmas.Links5.Proofs.SubmanifoldSpace.ColimitHomotopy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Changing the first coordinates of families of manifolds

The first `d` coordinates of a closed manifold in `ℝ^(d+q)` can be stretched. This moves the loops
of closed manifolds, compatibly with the steps and the colours.

## Main definitions

* `Links5.SubmanifoldSpace.stretchMember`: a member with stretched coordinates.
* `Links5.SubmanifoldSpace.stretchGamma`: the homotopy of the Γ-space of loops of closed manifolds.
-/

open CategoryTheory MonoidalCategory Simplicial Set Canon.Bordism
open CobordismProgram CobordismProgram.Submanifolds CobordismProgram.Collapse
open scoped ContDiff unitInterval

noncomputable section

namespace Links5.SubmanifoldSpace

/-- A coordinate between `sinh (x / 2)` and `x`. -/
def stretchCoord (u x : ℝ) : ℝ := (1 - u) * Real.sinh (x / 2) + u * x

/-- The derivative of the coordinate. -/
theorem hasDerivAt_stretchCoord (u x : ℝ) :
    HasDerivAt (stretchCoord u) ((1 - u) * (Real.cosh (x / 2) / 2) + u) x := by
  have h := ((((hasDerivAt_id x).div_const 2).sinh).const_mul (1 - u)).add
    ((hasDerivAt_id x).const_mul u)
  exact h.congr_deriv (by rw [id, mul_one, mul_one_div])

/-- The derivative of the coordinate is positive for the parameters in the unit interval. -/
theorem deriv_stretchCoord_pos (u : I) (x : ℝ) : 0 < deriv (stretchCoord u) x := by
  rw [(hasDerivAt_stretchCoord _ _).deriv]
  have h := Real.cosh_pos (x / 2)
  rcases u.2.1.eq_or_lt with h0 | h0
  · simp [← h0, h]
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 u.2.2) (by positivity)) h0

variable {d q : ℕ}

/-- A point with stretched times. -/
def stretchTimes (u : ℝ) (w : EuclideanSpace ℝ (Fin (d + q))) : EuclideanSpace ℝ (Fin (d + q)) :=
  (coordEquiv d q).symm ((coordEquiv d q w).1, fun i => stretchCoord u ((coordEquiv d q w).2 i))

/-- The derivatives of the stretched times. -/
def stretchFactor (u : ℝ) (w : EuclideanSpace ℝ (Fin (d + q))) (i : Fin d) : ℝ :=
  deriv (stretchCoord u) ((coordEquiv d q w).2 i)

/-- Stretching is smooth. -/
theorem contDiff_stretchTimes : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin (d + q)) × ℝ =>
    stretchTimes p.2 p.1 := by
  have h := (coordEquiv d q).contDiff (n := ∞) |>.comp (contDiff_fst (F := ℝ) (𝕜 := ℝ))
  refine (coordEquiv d q).symm.contDiff.comp (h.fst.prodMk (contDiff_pi.2 fun i => ?_))
  have hi : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin (d + q)) × ℝ => (coordEquiv d q p.1).2 i :=
    (contDiff_apply ℝ ℝ i).comp h.snd
  exact ((contDiff_const.sub contDiff_snd).mul (Real.contDiff_sinh.comp (hi.div_const 2))).add
    (contDiff_snd.mul hi)

/-- The derivative of stretching. -/
theorem hasFDerivAt_stretchTimes (u : ℝ) (w : EuclideanSpace ℝ (Fin (d + q))) :
    HasFDerivAt (stretchTimes u) (scaleTimes d q (stretchFactor u w)) w := by
  refine (coordEquiv d q).symm.hasFDerivAt.comp w ?_
  refine HasFDerivAt.comp (g := fun z : (Fin q → ℝ) × (Fin d → ℝ) =>
    (z.1, fun i => stretchCoord u (z.2 i))) w ?_ (coordEquiv d q).hasFDerivAt
  refine hasFDerivAt_fst.prodMk (hasFDerivAt_pi.2 fun i => ?_)
  exact HasDerivAt.comp_hasFDerivAt (f := fun z : (Fin q → ℝ) × (Fin d → ℝ) => z.2 i)
    (coordEquiv d q w) (hasDerivAt_stretchCoord u _).differentiableAt.hasDerivAt
      ((ContinuousLinearMap.proj i).comp
        (ContinuousLinearMap.snd ℝ (Fin q → ℝ) (Fin d → ℝ))).hasFDerivAt

/-- At parameter `1` nothing is stretched. -/
theorem stretchTimes_one (w : EuclideanSpace ℝ (Fin (d + q))) : stretchTimes 1 w = w := by
  simp [stretchTimes, stretchCoord]

/-- At parameter `1` the factors are `1`. -/
theorem stretchFactor_one (w : EuclideanSpace ℝ (Fin (d + q))) : stretchFactor 1 w = 1 :=
  funext fun i => (hasDerivAt_stretchCoord 1 _).deriv.trans (by simp)

/-- The factors are positive. -/
theorem stretchFactor_pos (u : I) (w : EuclideanSpace ℝ (Fin (d + q))) (i : Fin d) :
    0 < stretchFactor u w i :=
  deriv_stretchCoord_pos u _

/-- A further height is not stretched. -/
theorem stretchTimes_inclSucc (u : ℝ) (w : EuclideanSpace ℝ (Fin (d + q))) :
    stretchTimes (q := q + 1) u (inclSucc (d + q) w) = inclSucc (d + q) (stretchTimes u w) := by
  refine (coordEquiv d (q + 1)).injective ?_
  simp only [stretchTimes, ContinuousLinearEquiv.apply_symm_apply, coordEquiv_inclSucc]

variable {X : Type} [TopologicalSpace X] {θ : C(X, TopCat.infiniteGrassmannian d)}

/-- A member with stretched times. -/
def stretchMember (u : ℝ) (μ : Member (Stages.kind θ (d + q))) : Member (Stages.kind θ (d + q)) :=
  fun w => (μ (stretchTimes u w)).map ((Stages.kind θ (d + q)).map
    (scaleTimes d q (stretchFactor u w)⁻¹))

/-- Stretching moves families to families over the interval. -/
theorem isFamily_stretchMember {P : Type} [TopologicalSpace P]
    {v : P → Member (Stages.kind θ (d + q))} (hv : IsFamily (Stages.kind θ (d + q)) d univ v) :
    IsFamily (Stages.kind θ (d + q)) d univ fun p : P × I => stretchMember p.2 (v p.1) := by
  let g : EuclideanSpace ℝ (Fin (d + q)) × (P × I) → EuclideanSpace ℝ (Fin (d + q)) :=
    fun p => stretchTimes p.2.2 p.1
  have hg : IsSmoothAlongFibres g univ := IsSmoothAlongFibres.of_contDiff_param
    contDiff_stretchTimes (continuous_subtype_val.comp continuous_snd) univ
  have hne (p : EuclideanSpace ℝ (Fin (d + q)) × (P × I)) (i : Fin d) :
      stretchFactor p.2.2 p.1 i ≠ 0 := (stretchFactor_pos _ _ _).ne'
  have hd (p) : fibreDeriv g p = scaleTimesEquiv d q (hne p) :=
    (hasFDerivAt_stretchTimes (p.2.2 : ℝ) p.1).fderiv
  refine IsFamily.of_isFamilyOn (fun _ => subset_univ _) fun _ _ _ =>
    ⟨univ, isOpen_univ, trivial, (hv.isFamilyOn isOpen_univ (univ_prod_univ).ge).pullback
      isOpen_univ isOpen_univ continuous_fst hg (fun p _ => ?_) (mapsTo_univ _ _) fun p _ => ?_⟩
  · rw [hd]
    exact (scaleTimesEquiv d q (hne p)).bijective
  · rw [pullValue, hd, ContinuousLinearMap.inverse_equiv]
    rfl

/-- At parameter `1` nothing is stretched. -/
theorem stretchMember_one (μ : Member (Stages.kind θ (d + q))) : stretchMember 1 μ = μ := by
  funext w
  have h : scaleTimes d q (1 : Fin d → ℝ)⁻¹ = .id ℝ _ := by
    ext1 w
    simp [scaleTimes_apply]
  rw [stretchMember, stretchTimes_one, stretchFactor_one, h]
  exact (congrArg (fun f => Option.map f (μ w)) (funext (Stages.kind θ (d + q)).map_id)).trans
    Option.map_id'

/-- The last coordinate of a point, no height, is not stretched. -/
theorem stretchTimes_last (u : ℝ) (w : EuclideanSpace ℝ (Fin (d + (q + 1)))) :
    stretchTimes u w (Fin.last (d + q)) = w (Fin.last (d + q)) :=
  congrFun (congrArg Prod.fst ((coordEquiv d (q + 1)).apply_symm_apply _)) (Fin.last q)

/-- Stretching commutes with stabilisation. -/
theorem stretchMember_stabilise (u : ℝ) (μ : Member (Stages.kind θ (d + q))) :
    stretchMember (q := q + 1) u (Stages.stabilise θ (d + q) μ) =
      Stages.stabilise θ (d + q) (stretchMember u μ) := by
  funext w
  by_cases hw : inclSucc (d + q) (projSucc (d + q) w) = w
  · obtain ⟨x, rfl⟩ : ∃ x, inclSucc (d + q) x = w := ⟨_, hw⟩
    have hx : stretchFactor (q := q + 1) u (inclSucc (d + q) x) = stretchFactor u x :=
      funext fun i => by simp only [stretchFactor, coordEquiv_inclSucc]
    rw [Stages.stabilise, pushMember_apply_incl projSucc_inclSucc, stretchMember,
      stretchTimes_inclSucc, pushMember_apply_incl projSucc_inclSucc, hx, stretchMember]
    cases μ (stretchTimes u x) with
    | none => rfl
    | some y => exact congrArg some (Prod.ext rfl (funext fun j => scaleTimes_inclSucc d q _ _))
  · let w' : EuclideanSpace ℝ (Fin (d + q + 1)) := stretchTimes (d := d) (q := q + 1) u w
    have hw' : inclSucc (d + q) (projSucc (d + q) w') ≠ w' := fun h => hw <| by
      ext i
      induction i using Fin.lastCases with
      | last =>
        rw [inclSucc_last]
        exact (inclSucc_last _).symm.trans ((congrArg (· (Fin.last (d + q))) h).trans
          (stretchTimes_last u w))
      | cast i => simp [projSucc]
    have h : Stages.stabilise θ (d + q) μ w' = none := if_neg hw'
    exact (congrArg (Option.map _) h).trans (if_neg hw : Stages.stabilise θ (d + q) _ w = none).symm

/-- Translations along the heights keep the times. -/
theorem coordEquiv_sub_axis (j : Fin q) (c : ℝ) (w : EuclideanSpace ℝ (Fin (d + q))) :
    (coordEquiv d q (w - c • Stages.axis (Fin.natAdd d j))).2 = (coordEquiv d q w).2 := by
  have h : (coordEquiv d q (Stages.axis (Fin.natAdd d j))).2 = 0 := funext fun i =>
    (PiLp.single_apply 2 _ _ _ _).trans (if_neg fun h =>
      (i.2.trans_le (Nat.le_add_right d j)).ne (congrArg Fin.val h))
  rw [map_sub, map_smul, Prod.snd_sub, Prod.smul_snd, h, smul_zero, sub_zero]

/-- Stretching commutes with translations along the heights. -/
theorem stretchTimes_sub_axis (u : ℝ) (j : Fin q) (c : ℝ) (w : EuclideanSpace ℝ (Fin (d + q))) :
    stretchTimes u (w - c • Stages.axis (Fin.natAdd d j)) =
      stretchTimes u w - c • Stages.axis (Fin.natAdd d j) := by
  refine (coordEquiv d q).injective (Prod.ext ?_ ?_)
  · simp [stretchTimes]
  · refine Eq.trans ?_ (coordEquiv_sub_axis j c _).symm
    simp only [stretchTimes, ContinuousLinearEquiv.apply_symm_apply, coordEquiv_sub_axis]

/-- Stretching commutes with scanning along the heights. -/
theorem stretchMember_scan (u : ℝ) (j : Fin q) (t : I) (μ : Member (Stages.kind θ (d + q))) :
    stretchMember u (Stages.scan (Stages.axis (Fin.natAdd d j)) t μ) =
      Stages.scan (Stages.axis (Fin.natAdd d j)) t (stretchMember u μ) := by
  unfold Stages.scan
  split_ifs
  · funext w
    change Option.map _ (μ (_ - _)) = Option.map _ (μ (stretchTimes u (w - _)))
    rw [stretchTimes_sub_axis]
    unfold stretchFactor
    rw [coordEquiv_sub_axis]
  · rfl

/-- Stretching commutes with the steps. -/
theorem stretchMember_stepMember (u : ℝ) (t : I) (μ : Member (Stages.kind θ (d + q))) :
    stretchMember (q := q + 1) u (stepMember θ (d + q) t μ) =
      stepMember θ (d + q) t (stretchMember u μ) :=
  (stretchMember_scan u (Fin.last q) t _).trans (congrArg _ (stretchMember_stabilise u μ))

/-- Stretching commutes with recolouring. -/
theorem recolour_stretchMember {m m' : ℕ} (α : @Quiver.Hom HigherCat.SegalGamma _ m m') (u : ℝ)
    (μ : Member (Stages.kind (colours θ m) (d + q))) :
    recolour θ α (stretchMember u μ) = stretchMember u (recolour θ α μ) := by
  funext w
  change (Option.map _ (μ (stretchTimes u w))).bind _ = Option.map _ ((μ (stretchTimes u w)).bind _)
  cases μ (stretchTimes u w) with
  | none => rfl
  | some y =>
    change Option.map _ (colourMap α y.1) = Option.map _ (Option.map _ (colourMap α y.1))
    cases colourMap α y.1 <;> rfl

variable (θ)

/-- The homotopy of loops on a stage. -/
def stretchStage (q : ℕ) : closedStage θ q ⊗ Δ[1] ⟶ closedStage θ q where
  app _ := ↾fun z =>
    let u := FamilyClass.intervalPoint.comp (FamilyClass.simplexMap z.2)
    ⟨fun s y => stretchMember (u s) (z.1.1 s y),
      (isFamily_stretchMember z.1.2.1).comp ((ContinuousMap.id _).prodMk (u.comp .fst)),
      fun s _ hy => congrArg (stretchMember (u s : ℝ)) (z.1.2.2 s _ hy)⟩
  naturality _ _ α := ConcreteCategory.hom_ext _ _ fun z => Subtype.ext <| funext fun s =>
    funext fun _ => congrArg (fun t => stretchMember (FamilyClass.intervalPoint t) _)
      (FamilyClass.simplexMap_map α z.2 s)

/-- The homotopies of the stages. -/
def stretchLadder : closedLadder θ ⋙ tensorRight Δ[1] ⟶ closedLadder θ :=
  NatTrans.ofSequence (stretchStage θ) fun q => by
    refine (congrArg (fun f => f ▷ Δ[1] ≫ stretchStage θ (q + 1))
      (closedLadder_map_succ θ q)).trans (Eq.trans ?_
        (congrArg (stretchStage θ q ≫ ·) (closedLadder_map_succ θ q)).symm)
    ext L x
    exact Subtype.ext (funext fun s => funext fun y => stretchMember_stepMember _ (y 0) _)

/-- The homotopy of the Γ-space of loops of closed manifolds that ends at the identity. -/
def stretchGamma : loopGamma θ ⋙ tensorRight Δ[1] ⟶ loopGamma θ where
  app m := colimHomotopy (stretchLadder (colours θ m))
  naturality _ _ α := colimMap_colimHomotopy fun q => by
    ext L x
    exact Subtype.ext (funext fun s => funext fun y => (recolour_stretchMember α _ _).symm)

/-- The homotopy ends at the identity. -/
theorem ι₁_stretchGamma (m : HigherCat.SegalGamma) : SSet.ι₁ ≫ (stretchGamma θ).app m = 𝟙 _ := by
  refine (ι₁_colimHomotopy (φ := 𝟙 _) fun q => ?_).trans (Limits.colim.map_id _)
  ext L x
  refine Subtype.ext (funext fun s => funext fun y => ?_)
  exact (congrArg (fun u : I => stretchMember u _) ((FamilyClass.intervalPoint_simplexMap_const 1 L
    s).trans (if_neg one_ne_zero))).trans (stretchMember_one _)

end Links5.SubmanifoldSpace
