/-
The inner product on the levels of a spherical C*-planar algebra, and the adjoints of the maps of
annular Temperley–Lieb tangles.
-/
import Canon.Lemmas.PlanarAlgebra.AnnularTL.Levels
import Canon.Lemmas.PlanarAlgebra.AnnularMap
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The inner product at the boundaries of the annular category

At every boundary `a` the form `Z(y* x)` is the right trace of `star y * x` in the level of `a`,
divided by one loop for each string that stands on the left of `a` in that level.  So it is an
inner product in a C*-planar algebra, and in a spherical one the annulus turned inside out acts
as the adjoint.

## Main results

* `Presentation.IsPlanar.levelForm_eq`: the form by the right trace, in a planar *-algebra.
* `Presentation.IsCStar.levelForm_pos`, `Presentation.IsCStar.levelForm_conj`.
* `Presentation.IsCStar.levelForm_annularMap`: the adjoint.
* `Presentation.IsPlanar.finrank_levelSpace_empty`: the two empty boundaries have dimension one.
-/

universe u v w

namespace PlanarAlgebraB

open AnnularTL

variable {L : ℕ → Type u}

namespace Presentation

section Field

variable {K : Type w} [Field K] {P : ℕ → Type v} [∀ k, Ring (P k)] [∀ k, Algebra K (P k)]
  {incl : ∀ k, P k →ₐ[K] P (k + 1)} {Φ : Presentation K L P incl}

/-- Presenting at a boundary takes products to products. -/
theorem levelMap_mul (Φ : Presentation K L P incl) (a : ShadedObj)
    (y z : MonoidAlgebra K (TangleB L (markShade a) a.weight a.weight)) :
    Φ.levelMap a (y * z) = Φ.levelMap a y * Φ.levelMap a z := by
  rcases a with (_ | _) | k
  · exact map_mul (Φ.toFun 0) y z
  · have hmul : ∀ T T' : TangleB L true 0 0,
        (T * T').addStrandLeft = T.addStrandLeft * T'.addStrandLeft := by
      intro T T'
      obtain ⟨t, ht, rfl⟩ := T.exists_ofWord
      obtain ⟨t', ht', rfl⟩ := T'.exists_ofWord
      exact TangleB.ofWord_congr List.map_append _ _
    exact (congrArg (Φ.toFun 1) (MonoidAlgebra.mapDomain_mul
      (⟨TangleB.addStrandLeft, hmul⟩ : TangleB L true 0 0 →ₙ* TangleB L false 1 1) y z)).trans
        (map_mul (Φ.toFun 1) _ _)
  · exact map_mul (Φ.toFun k) y z

/-- The right trace of the unit at one string is the loop parameter. -/
theorem rightTrace_one_one (Φ : Presentation K L P incl) :
    Φ.rightTrace 1 1 = Φ.loopParameter false := by
  rw [← Φ.toFun_of_one 1, rightTrace_toFun_of]
  rfl

/-- In a planar algebra the right trace commutes with scalars. -/
theorem IsPlanar.rightTrace_algebraMap (hΦ : Φ.IsPlanar) (k : ℕ) (c : K) :
    Φ.rightTrace k (algebraMap K (P k) c) = c * Φ.rightTrace k 1 := by
  have h : Φ.toFun k (c • 1) = algebraMap K (P k) c := by
    rw [map_smul, map_one, Algebra.algebraMap_eq_smul_one]
  rw [← h, ← map_one (Φ.toFun k), rightTrace_toFun_eq_closure, rightTrace_toFun_eq_closure,
    MonoidAlgebra.mapDomain_smul, IsPlanar.partitionFunction_smul hΦ]

/-- The closure of a combination at a boundary has the value of the right trace of what it
presents, divided by one loop for each string on the left. -/
theorem IsPlanar.partitionFunction_closureRight_eq (hΦ : Φ.IsPlanar) (a : ShadedObj)
    (y : MonoidAlgebra K (TangleB L (markShade a) a.weight a.weight)) :
    Φ.partitionFunction (markShade a) (MonoidAlgebra.mapDomain (TangleB.closureRight a.weight) y) =
      (Φ.loopParameter false)⁻¹ ^ padOffset a * Φ.rightTrace (levelIndex a) (Φ.levelMap a y) := by
  rcases a with (_ | _) | k
  · exact ((one_mul _).symm.trans (congrArg (· * _) (pow_zero _).symm)).trans
      (congrArg (_ * ·) (Φ.rightTrace_toFun 0 y).symm)
  · have e : ∀ z : MonoidAlgebra K (TangleB L true 0 0),
        Φ.partitionFunction true (MonoidAlgebra.mapDomain (TangleB.closureRight 0) z) =
          (Φ.loopParameter false)⁻¹ ^ 1 *
            Φ.rightTrace 1 (Φ.toFun 1 (MonoidAlgebra.mapDomain TangleB.addStrandLeft z)) := by
      intro z
      rw [IsPlanar.toFun_one hΦ z, IsPlanar.rightTrace_algebraMap hΦ, rightTrace_one_one,
        show (TangleB.closureRight 0 : TangleB L true 0 0 → TangleB L true 0 0) = id from rfl,
        pow_one, mul_comm (Φ.partitionFunction true z), ← mul_assoc,
        inv_mul_cancel₀ (IsPlanar.loopParameter_ne_zero hΦ false), one_mul]
      refine congrArg (Φ.partitionFunction true) ?_
      ext
      simp
    exact e y
  · exact ((one_mul _).symm.trans (congrArg (· * _) (pow_zero _).symm)).trans
      (congrArg (_ * ·) (Φ.rightTrace_toFun k y).symm)

/-- In a planar algebra the spaces of the two empty boundaries have dimension one. -/
theorem IsPlanar.finrank_levelSpace_empty (hΦ : Φ.IsPlanar) (s : Bool) :
    Module.finrank K (Φ.levelSpace (.empty s)) = 1 := by
  cases s
  · have h : Φ.levelSpace (.empty false) = ⊤ := LinearMap.range_eq_top.2 (Φ.surjective 0)
    rw [h, finrank_top]
    exact hΦ.1
  · have : Nontrivial (P 1) := nontrivial_of_ne _ _ hΦ.2.2.2
    have e1 : Φ.toFun 1 (MonoidAlgebra.mapDomain TangleB.addStrandLeft
        (1 : MonoidAlgebra K (TangleB L true 0 0))) = 1 := by
      rw [MonoidAlgebra.one_def, MonoidAlgebra.mapDomain_single]
      exact Φ.toFun_of_one 1
    let f : MonoidAlgebra K (TangleB L true 0 0) →ₗ[K] P 1 :=
      (Φ.toFun 1).toLinearMap ∘ₗ MonoidAlgebra.mapDomainLinearMap K K TangleB.addStrandLeft
    have h : LinearMap.range f = K ∙ (1 : P 1) := by
      refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).2 ⟨1, e1⟩)
      rintro x ⟨y, rfl⟩
      refine Submodule.mem_span_singleton.2 ⟨Φ.partitionFunction true y, ?_⟩
      exact (Algebra.algebraMap_eq_smul_one _).symm.trans (IsPlanar.toFun_one hΦ y).symm
    show Module.finrank K (LinearMap.range f) = 1
    rw [h]
    exact finrank_span_singleton one_ne_zero

end Field

section CStar

variable {𝕜 : Type w} [RCLike 𝕜] [∀ k, InvolutiveStar (L k)] {P : ℕ → Type v}
  [∀ k, Ring (P k)] [∀ k, StarRing (P k)] [∀ k, Algebra 𝕜 (P k)] [∀ k, StarModule 𝕜 (P k)]
  {incl : ∀ k, P k →ₐ[𝕜] P (k + 1)} {Φ : Presentation 𝕜 L P incl} {a b : ShadedObj}

omit [∀ k, StarModule 𝕜 (P k)] in
/-- If the presenting map respects adjoints, so does presenting at a boundary. -/
theorem levelMap_starCombination_of_star
    (hstar : ∀ (k : ℕ) (y : MonoidAlgebra 𝕜 (TangleB L false k k)),
      Φ.toFun k (TangleB.starCombination y) = star (Φ.toFun k y))
    (a : ShadedObj) (y : MonoidAlgebra 𝕜 (TangleB L (markShade a) a.weight a.weight)) :
    Φ.levelMap a (TangleB.starCombination y) = star (Φ.levelMap a y) := by
  rcases a with (_ | _) | k
  · exact hstar 0 y
  · have hadd : ∀ T : TangleB L true 0 0, T.addStrandLeft.star = T.star.addStrandLeft := by
      intro T
      obtain ⟨t, ht, rfl⟩ := T.exists_ofWord
      exact TangleB.ofWord_congr (starWord_map_shift 1 t) _ _
    exact (congrArg (Φ.toFun 1) (TangleB.starCombination_mapDomain (𝕜 := 𝕜)
      (TangleB.addStrandLeft : TangleB L true 0 0 → TangleB L false 1 1) TangleB.addStrandLeft
      hadd y).symm).trans (hstar 1 _)
  · exact hstar k y

/-- Presenting at a boundary of a C*-planar algebra takes adjoints to adjoints. -/
theorem IsCStar.levelMap_starCombination (hc : Φ.IsCStar) (a : ShadedObj)
    (y : MonoidAlgebra 𝕜 (TangleB L (markShade a) a.weight a.weight)) :
    Φ.levelMap a (TangleB.starCombination y) = star (Φ.levelMap a y) :=
  levelMap_starCombination_of_star hc.2.2.2.1 a y

omit [∀ k, StarModule 𝕜 (P k)] in
/-- In a planar *-algebra the form at a boundary is the right trace of `star y * x`, divided by one
loop for each string on the left: no positivity or non-degeneracy enters. -/
theorem IsPlanar.levelForm_eq (hΦ : Φ.IsPlanar)
    (hstar : ∀ (k : ℕ) (y : MonoidAlgebra 𝕜 (TangleB L false k k)),
      Φ.toFun k (TangleB.starCombination y) = star (Φ.toFun k y))
    (x y : Φ.levelSpace a) :
    Φ.levelForm x y = (Φ.loopParameter false)⁻¹ ^ padOffset a *
      Φ.rightTrace (levelIndex a) (star (y : P (levelIndex a)) * x) := by
  unfold levelForm
  rw [IsPlanar.partitionFunction_closureRight_eq hΦ, levelMap_mul,
    levelMap_starCombination_of_star hstar, Φ.levelMap_levelLift, Φ.levelMap_levelLift]

omit [∀ k, StarModule 𝕜 (P k)] in
/-- In a planar *-algebra the form at a boundary is computed from any presenting combinations. -/
theorem IsPlanar.levelForm_levelMap (hΦ : Φ.IsPlanar)
    (hstar : ∀ (k : ℕ) (y : MonoidAlgebra 𝕜 (TangleB L false k k)),
      Φ.toFun k (TangleB.starCombination y) = star (Φ.toFun k y))
    (f g : MonoidAlgebra 𝕜 (TangleB L (markShade a) a.weight a.weight)) :
    Φ.levelForm ⟨Φ.levelMap a f, Φ.levelMap_mem a f⟩ ⟨Φ.levelMap a g, Φ.levelMap_mem a g⟩ =
      Φ.partitionFunction (markShade a) (MonoidAlgebra.mapDomain (TangleB.closure a.weight)
        (TangleB.starCombination g * f)) := by
  rw [IsPlanar.levelForm_eq hΦ hstar, ← TangleB.closureRight_eq,
    IsPlanar.partitionFunction_closureRight_eq hΦ, levelMap_mul,
    levelMap_starCombination_of_star hstar]

/-- The form at a boundary is the right trace of `star y * x`, divided by one loop for each string
on the left. -/
theorem IsCStar.levelForm_eq (hc : Φ.IsCStar) (x y : Φ.levelSpace a) :
    Φ.levelForm x y = (Φ.loopParameter false)⁻¹ ^ padOffset a *
      Φ.rightTrace (levelIndex a) (star (y : P (levelIndex a)) * x) :=
  IsPlanar.levelForm_eq hc.1 hc.2.2.2.1 x y

/-- The form at a boundary computed from presenting combinations. -/
theorem IsCStar.levelForm_levelMap (hc : Φ.IsCStar)
    (f g : MonoidAlgebra 𝕜 (TangleB L (markShade a) a.weight a.weight)) :
    Φ.levelForm ⟨Φ.levelMap a f, Φ.levelMap_mem a f⟩ ⟨Φ.levelMap a g, Φ.levelMap_mem a g⟩ =
      Φ.partitionFunction (markShade a) (MonoidAlgebra.mapDomain (TangleB.closure a.weight)
        (TangleB.starCombination g * f)) :=
  IsPlanar.levelForm_levelMap hc.1 hc.2.2.2.1 f g

/-- The form at a boundary is linear in its first argument. -/
theorem IsCStar.isLinearMap_levelForm (hc : Φ.IsCStar) (y : Φ.levelSpace a) :
    IsLinearMap 𝕜 fun x => Φ.levelForm x y := by
  constructor
  · intro x x'
    simp only [IsCStar.levelForm_eq hc, Submodule.coe_add, mul_add,
      IsPlanar.rightTrace_add hc.1]
  · intro c x
    simp only [IsCStar.levelForm_eq hc, Submodule.coe_smul, mul_smul_comm,
      IsPlanar.rightTrace_smul hc.1, smul_eq_mul, mul_left_comm]

/-- The inverse powers of the loop parameter of a C*-planar algebra are positive real numbers. -/
theorem IsCStar.exists_inv_loopParameter_pow (hc : Φ.IsCStar) (n : ℕ) :
    ∃ r : ℝ, 0 < r ∧ (Φ.loopParameter false)⁻¹ ^ n = (r : 𝕜) := by
  obtain ⟨δ, hδ0, hδ⟩ := IsCStar.loopParameter_pos hc false
  refine ⟨δ⁻¹ ^ n, pow_pos (inv_pos.2 hδ0) n, ?_⟩
  rw [hδ]
  push_cast
  rfl

/-- The form at a boundary is Hermitian. -/
theorem IsCStar.levelForm_conj (hc : Φ.IsCStar) (x y : Φ.levelSpace a) :
    Φ.levelForm y x = star (Φ.levelForm x y) := by
  obtain ⟨r, -, hr⟩ := IsCStar.exists_inv_loopParameter_pow hc (padOffset a)
  rw [IsCStar.levelForm_eq hc, IsCStar.levelForm_eq hc, hr, star_mul', RCLike.star_def,
    RCLike.conj_ofReal, ← IsCStar.rightTrace_star hc, star_mul, star_star]

/-- The form at a boundary is positive definite. -/
theorem IsCStar.levelForm_pos (hc : Φ.IsCStar) (x : Φ.levelSpace a) (hx : x ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ Φ.levelForm x x = (r : 𝕜) := by
  obtain ⟨r, hr0, hr⟩ := IsCStar.exists_inv_loopParameter_pow hc (padOffset a)
  obtain ⟨t, ht0, ht⟩ := IsCStar.rightTrace_star_mul_self hc (levelIndex a) (x : P (levelIndex a))
  refine ⟨r * t, mul_pos hr0 (ht0.lt_of_ne fun h => hx (Subtype.ext ?_)), ?_⟩
  · exact IsCStar.eq_zero_of_rightTrace_star_mul_self hc _ _
      (by rw [ht, ← h, RCLike.ofReal_zero])
  · rw [IsCStar.levelForm_eq hc, hr, ht, RCLike.ofReal_mul]

/-- **In a spherical C*-planar algebra the annulus turned inside out acts as the adjoint.** -/
theorem IsCStar.levelForm_annularMap (hc : Φ.IsCStar) (hs : Φ.IsSpherical)
    (T : AnnularTLTangle a b) (x : Φ.levelSpace a) (y : Φ.levelSpace b) :
    Φ.levelForm (Φ.annularMap T x) y = Φ.levelForm x (Φ.annularMap T.adjoint y) := by
  obtain ⟨f, rfl⟩ := Φ.exists_levelMap_eq x
  obtain ⟨g, rfl⟩ := Φ.exists_levelMap_eq y
  rw [Φ.annularMap_levelMap, Φ.annularMap_levelMap,
    IsCStar.levelForm_levelMap hc, IsCStar.levelForm_levelMap hc,
    TangleB.starCombination_mapDomain (T.adjoint.insert)
      (fun Y => (T.adjoint.insert Y.star).star) fun Y => by rw [TangleB.star_star]]
  generalize TangleB.starCombination g = g'
  have hz : ∀ (s : Bool), Φ.partitionFunction s (0 : MonoidAlgebra 𝕜 (TangleB L s 0 0)) = 0 := by
    intro s
    have h := IsPlanar.partitionFunction_smul hc.1 s (0 : 𝕜)
      (0 : MonoidAlgebra 𝕜 (TangleB L s 0 0))
    rwa [zero_smul, zero_mul] at h
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp only [MonoidAlgebra.mapDomain_zero, mul_zero, hz]
  | add f₁ f₂ h₁ h₂ =>
    simp only [MonoidAlgebra.mapDomain_add, mul_add, IsPlanar.partitionFunction_add hc.1, h₁, h₂]
  | single X d =>
    induction g' using MonoidAlgebra.induction_linear with
    | zero => simp only [MonoidAlgebra.mapDomain_zero, zero_mul, hz]
    | add g₁ g₂ h₁ h₂ =>
      simp only [MonoidAlgebra.mapDomain_add, add_mul, IsPlanar.partitionFunction_add hc.1, h₁, h₂]
    | single Y d' =>
      have e : ∀ (s : Bool) (S : TangleB L s 0 0),
          MonoidAlgebra.single S (d' * d) = (d' * d) • MonoidAlgebra.of 𝕜 _ S := fun _ _ => by
        rw [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      simp only [MonoidAlgebra.mapDomain_single, MonoidAlgebra.single_mul_single, e,
        IsPlanar.partitionFunction_smul hc.1]
      refine congrArg ((d' * d) * ·) ?_
      obtain ⟨x, hx, rfl⟩ := X.exists_ofWord
      obtain ⟨y, hy, rfl⟩ := Y.exists_ofWord
      have hx' : Valid (shade (markShade b) T.left) a.weight x a.weight :=
        T.shade_left.symm ▸ hx
      have hT := ((T.above_valid.valid (L := L) (markShade b)).append
        (hx'.shift T.right)).append (T.below_valid.valid (L := L) (markShade b))
      have hl : Valid (markShade b) b.weight (y ++ (plainWord T.above ++
          (x.map (Slice.shift T.left) ++ plainWord T.below))) b.weight := by
        rw [← List.append_assoc (plainWord T.above)]
        exact hy.append hT
      have e₁ : starWord (plainWord T.adjoint.above ++ (starWord y).map (Slice.shift T.left) ++
            plainWord T.adjoint.below : List (Slice L)) =
          (nestCaps T.right).map (Slice.shift a.weight) ++ (nestCaps T.left ++
            ((plainWord T.below ++ (y ++ plainWord T.above)).map (Slice.shift T.left) ++
              (nestCups T.left ++ (nestCups T.right).map (Slice.shift a.weight)))) := by
        show starWord (plainWord (plainCaps a.weight T.right ++
            (plainCaps 0 T.left ++ plainShift T.left (plainStar T.above))) ++ _ ++
          plainWord (plainShift T.left (plainStar T.below) ++
            (plainCups 0 T.left ++ plainCups a.weight T.right))) = _
        simp only [plainWord_append, plainWord_plainShift, plainWord_plainCaps,
          plainWord_plainCups, plainWord_plainStar, starWord_append, starWord_map_shift]
        rw [show ((List.range T.right).map Slice.cap : List (Slice L)) = nestCaps T.right from rfl,
          show ((List.range T.left).map Slice.cap : List (Slice L)) = nestCaps T.left from rfl,
          show ((List.range T.right).reverse.map Slice.cup : List (Slice L)) = nestCups T.right
            from rfl,
          show ((List.range T.left).reverse.map Slice.cup : List (Slice L)) = nestCups T.left
            from rfl]
        simp only [starWord_nestCaps, starWord_nestCups, starWord_involutive, map_shift_zero,
          List.map_append, List.append_assoc]
      have hy' : Valid (shade (markShade a) T.adjoint.left) b.weight (starWord y) b.weight :=
        T.adjoint.shade_left.symm ▸ hy.star
      have hA := ((T.adjoint.above_valid.valid (L := L) (markShade a)).append
        (hy'.shift T.adjoint.right)).append (T.adjoint.below_valid.valid (L := L) (markShade a))
      have hA' : Valid (markShade a) a.weight (plainWord T.adjoint.above ++
          (starWord y).map (Slice.shift T.left) ++ plainWord T.adjoint.below) a.weight := hA
      have hr := (e₁ ▸ hA'.star).append hx
      refine (Φ.partitionFunction_closure_ofWord_congr rfl rfl
        (congrArg (y ++ ·) (List.append_assoc _ _ _)) (hy.append hT) hl).trans ?_
      refine (hs.partitionFunction_closure_context (T.above_valid.valid _)
        (T.below_valid.valid _) hx' hy hl (T.shade_left.symm ▸ hr)).trans ?_
      exact Φ.partitionFunction_closure_ofWord_congr T.shade_left rfl
        (congrArg (· ++ x) e₁.symm) _ (hA'.star.append hx)

end CStar

end Presentation

end PlanarAlgebraB
