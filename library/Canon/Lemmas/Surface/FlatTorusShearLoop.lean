/-
Shears of the flat torus on the fundamental group.
-/
import Canon.Lemmas.FundamentalGroup.Torus
import Canon.Lemmas.Surface.FlatTorusNegLoop
import Canon.Lemmas.Surface.MapOfEqConj
import Mathlib.GroupTheory.NoncommCoprod

/-!
# Shears of the flat torus in coordinates of the fundamental group

The two winding numbers identify the fundamental group of the flat torus at the base point with
`ℤ × ℤ`.  A diffeomorphism fixing the base point whose mapping class is that of the matrix with
rows `(1, n)` and `(0, 1)` acts by `(p, q) ↦ (p + n q, q)`.  Some marking sends the standard
generators to `(1, 0)` and `(0, 1)`.
-/

open scoped Manifold ContDiff Real
open Manifold FlatConnection

noncomputable section

namespace Surface.FlatTorusShear

open FlatTorusNeg (base)

/-- The two winding numbers on the fundamental group of the flat torus at the base point. -/
def coord : FundamentalGroup (FlatTorus 2) base →* Multiplicative ℤ × Multiplicative ℤ :=
  (FundamentalGroup.torusEquiv (Circle.exp 0) (Circle.exp 0)).toMonoidHom.comp
    (FundamentalGroup.mapOfEq
      (FlatTorus.circleProd.toHomeomorph : C(FlatTorus 2, Circle × Circle))
      (show FlatTorus.circleProd base = _ from FlatTorus.circleProd.apply_symm_apply _))

/-- The loop with winding numbers `p` and `q`. -/
def loop (p q : ℤ) : Path base base :=
  (FundamentalGroup.torusLoop 0 0 p q).map FlatTorus.circleProd.symm.continuous

/-- The winding numbers of the loop. -/
theorem coord_loop (p q : ℤ) :
    coord (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (loop p q))) =
      (Multiplicative.ofAdd p, Multiplicative.ofAdd q) := by
  rw [← FundamentalGroup.torusEquiv_torusLoop 0 0 p q]
  refine congrArg (FundamentalGroup.torusEquiv (Circle.exp 0) (Circle.exp 0)) ?_
  erw [FundamentalGroup.mapOfEq_apply]
  simp only [FundamentalGroup.fromPath, ← Path.Homotopic.Quotient.mk_map,
    ← Path.Homotopic.Quotient.mk_cast]
  exact congrArg Path.Homotopic.Quotient.mk
    (Path.ext (funext fun t => FlatTorus.circleProd.apply_symm_apply _))

/-- The winding numbers determine the element of the fundamental group. -/
theorem coord_injective : Function.Injective coord := by
  refine (FundamentalGroup.torusEquiv (Circle.exp 0) (Circle.exp 0)).injective.comp ?_
  refine Function.LeftInverse.injective (g := FundamentalGroup.mapOfEq
    (FlatTorus.circleProd.toHomeomorph.symm : C(Circle × Circle, FlatTorus 2))
    (show FlatTorus.circleProd.symm _ = base from rfl)) fun P => ?_
  erw [FlatTorusNeg.mapOfEq_mapOfEq, FundamentalGroup.mapOfEq_apply]
  obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective P
  simp only [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
  exact congrArg Path.Homotopic.Quotient.mk
    (Path.ext (funext fun t => FlatTorus.circleProd.symm_apply_apply _))

/-- The matrix with rows `(1, n)` and `(0, 1)`. -/
def shear (n : ℤ) : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![1, n; 0, 1], by simp⟩

/-- A shear fixes the base point. -/
theorem flatSL_shear_base (n : ℤ) :
    ((flatSL (shear n) : diffeoGroup (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2))) :
      FlatTorus 2 ≃ₜ FlatTorus 2) base = base := by
  rw [coe_flatSL, conjHomeo_apply, base]
  change FlatTorus.circleProd.symm ((Torus.slDiffeo torusOrientation (shear n) :
    Circle × Circle ≃ₜ Circle × Circle)
      (FlatTorus.circleProd (FlatTorus.circleProd.symm _))) = _
  rw [FlatTorus.circleProd.apply_symm_apply, Torus.slDiffeo_apply]
  simp [shear]

/-- A diffeomorphism fixing the base point in the class of a shear shears the winding numbers. -/
theorem coord_mapOfEq (n : ℤ)
    {f : diffeoGroup (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2))}
    (hf : (f : FlatTorus 2 ≃ₜ FlatTorus 2) base = base)
    (hc : (QuotientGroup.mk f : Mod (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2))) =
      flatModHom (shear n))
    (P : FundamentalGroup (FlatTorus 2) base) :
    coord (FundamentalGroup.mapOfEq
        ((f : FlatTorus 2 ≃ₜ FlatTorus 2) : C(FlatTorus 2, FlatTorus 2)) hf P) =
      ((coord P).1 * (coord P).2 ^ n, (coord P).2) := by
  obtain ⟨F, -, hs, hF₀, hF₁⟩ :=
    Mod.mk_eq_mk_iff.1 ((flatModHom_apply (shear n)).symm.trans hc.symm)
  let H : (((flatSL (shear n) : diffeoGroup (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2))) :
      FlatTorus 2 ≃ₜ FlatTorus 2) : C(FlatTorus 2, FlatTorus 2)).Homotopy
        ((f : FlatTorus 2 ≃ₜ FlatTorus 2) : C(FlatTorus 2, FlatTorus 2)) :=
    { toFun := fun p => F p.1 p.2
      continuous_toFun := hs.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      map_zero_left := fun x => congrArg (fun e : FlatTorus 2 ≃ₜ FlatTorus 2 => e x) hF₀
      map_one_left := fun x => congrArg (fun e : FlatTorus 2 ≃ₜ FlatTorus 2 => e x) hF₁ }
  obtain ⟨ε, hε⟩ := MapOfEq.exists_mapOfEq_eq_conj H (flatSL_shear_base n) hf
  rw [show coord (FundamentalGroup.mapOfEq _ hf P) =
      coord (FundamentalGroup.mapOfEq _ (flatSL_shear_base n) P) by
    rw [hε, map_mul, map_mul, map_inv, mul_inv_cancel_comm]]
  obtain ⟨⟨p, q⟩, hP⟩ : ∃ c : ℤ × ℤ,
      coord P = (Multiplicative.ofAdd c.1, Multiplicative.ofAdd c.2) :=
    ⟨((coord P).1.toAdd, (coord P).2.toAdd), rfl⟩
  obtain rfl : P = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (loop p q)) :=
    coord_injective (hP.trans (coord_loop p q).symm)
  rw [hP, FundamentalGroup.mapOfEq_apply]
  have hloop : ((loop p q).map ((((flatSL (shear n) :
      diffeoGroup (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2))) :
        FlatTorus 2 ≃ₜ FlatTorus 2) : C(FlatTorus 2, FlatTorus 2))).continuous).cast
      (flatSL_shear_base n).symm (flatSL_shear_base n).symm = loop (p + n * q) q := by
    refine Path.ext (funext fun t => ?_)
    change ((flatSL (shear n) : diffeoGroup (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2))) :
      FlatTorus 2 ≃ₜ FlatTorus 2) (FlatTorus.circleProd.symm _) = FlatTorus.circleProd.symm _
    rw [coe_flatSL, conjHomeo_apply]
    change FlatTorus.circleProd.symm ((Torus.slDiffeo torusOrientation (shear n) :
      Circle × Circle ≃ₜ Circle × Circle)
        (FlatTorus.circleProd (FlatTorus.circleProd.symm _))) = _
    rw [FlatTorus.circleProd.apply_symm_apply, Torus.slDiffeo_apply,
      FundamentalGroup.torusLoop_apply, FundamentalGroup.torusLoop_apply]
    simp only [shear, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, zpow_one, zpow_zero,
      one_mul, ← Circle.exp_intCast_mul, ← Circle.exp_add]
    congr 3
    push_cast
    ring
  simp only [FundamentalGroup.fromPath, ← Path.Homotopic.Quotient.mk_map,
    ← Path.Homotopic.Quotient.mk_cast]
  rw [hloop]
  refine (coord_loop (p + n * q) q).trans ?_
  refine Prod.ext (Multiplicative.toAdd.injective ?_) rfl
  simp [toAdd_zpow, mul_comm]

/-- The two generators of the surface group of genus one commute. -/
theorem commute_generators :
    Commute (PresentedGroup.of ((0 : Fin 1), (0 : Fin 2)) :
        PresentedGroup {FreeGroup.mk (surfaceWord 1)})
      (PresentedGroup.of ((0 : Fin 1), (1 : Fin 2))) := by
  let r : FreeGroup (Fin 1 × Fin 2) := FreeGroup.of (0, 0) * FreeGroup.of (0, 1) *
    (FreeGroup.of (0, 0))⁻¹ * (FreeGroup.of (0, 1))⁻¹
  have hr : r = FreeGroup.mk (surfaceWord 1) := rfl
  have h := PresentedGroup.one_of_mem (Set.mem_singleton_iff.2 hr)
  rw [← commutatorElement_eq_one_iff_commute, commutatorElement_def]
  simpa only [r, map_mul, map_inv, PresentedGroup.of] using h

/-- Some marking has winding numbers `(1, 0)` and `(0, 1)` at the standard generators. -/
theorem exists_marking_coord :
    ∃ m : FundamentalGroup (FlatTorus 2) base ≃* PresentedGroup {FreeGroup.mk (surfaceWord 1)},
      coord (m.symm (PresentedGroup.of (0, 0))) = (Multiplicative.ofAdd 1, 1) ∧
        coord (m.symm (PresentedGroup.of (0, 1))) = (1, Multiplicative.ofAdd 1) := by
  let a : PresentedGroup {FreeGroup.mk (surfaceWord 1)} := PresentedGroup.of (0, 0)
  let b : PresentedGroup {FreeGroup.mk (surfaceWord 1)} := PresentedGroup.of (0, 1)
  let ψ : Multiplicative ℤ × Multiplicative ℤ →* PresentedGroup {FreeGroup.mk (surfaceWord 1)} :=
    MonoidHom.noncommCoprod (zpowersHom _ a) (zpowersHom _ b) fun m n =>
      commute_generators.zpow_zpow _ _
  have hψ : ∀ m n : Multiplicative ℤ, ψ (m, n) = a ^ m.toAdd * b ^ n.toAdd := fun m n => rfl
  let J : PresentedGroup {FreeGroup.mk (surfaceWord 1)} →*
      Multiplicative ℤ × Multiplicative ℤ :=
    PresentedGroup.toGroup (f := fun x : Fin 1 × Fin 2 =>
      if x.2 = 0 then (Multiplicative.ofAdd 1, 1) else (1, Multiplicative.ofAdd 1))
      (by rintro r rfl; simp [surfaceWord, FreeGroup.lift_mk, List.finRange_succ])
  have hJψ : J.comp ψ = MonoidHom.id _ := by
    refine MonoidHom.ext fun x => ?_
    obtain ⟨m, n⟩ := x
    refine Prod.ext (Multiplicative.toAdd.injective ?_) (Multiplicative.toAdd.injective ?_) <;>
      simp [hψ, J, a, b]
  have hψJ : ψ.comp J = MonoidHom.id _ := by
    refine PresentedGroup.ext fun x => ?_
    obtain ⟨i, j⟩ := x
    fin_cases i
    fin_cases j <;> simp [hψ, J, a, b]
  let c : FundamentalGroup (FlatTorus 2) base ≃* Multiplicative ℤ × Multiplicative ℤ :=
    MulEquiv.ofBijective coord ⟨coord_injective, fun x =>
      ⟨_, coord_loop x.1.toAdd x.2.toAdd⟩⟩
  refine ⟨c.trans (MonoidHom.toMulEquiv ψ J hJψ hψJ), ?_, ?_⟩ <;>
  · refine (c.apply_symm_apply _).trans ?_
    simp [J]

end Surface.FlatTorusShear

end
