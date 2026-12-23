/-
The elliptic involution of the flat torus and the fundamental group.
-/
import Canon.Geometry.Manifold.FlatConnection.Moduli
import Canon.Lemmas.Surface.FlatTorusClass
import Canon.Lemmas.Surface.StandardGroup
import Canon.Lemmas.Topology.CircleClass
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Canon.Topology.FibersOverCircle

/-!
# The map `q ↦ -q` of the flat torus on loops

The matrix `-1` of `SL(2, ℤ)` fixes the point of the flat torus with circle coordinates `(1, 1)`
and reverses the loop along the first circle, so on the fundamental group there it is not a
conjugation.  The fundamental group there has a marking by the surface group of genus one.
-/

open scoped Manifold ContDiff Real
open Manifold

noncomputable section

namespace Surface.FlatTorusNeg

/-- The point of the flat torus with both circle coordinates `1`. -/
def base : FlatTorus 2 :=
  FlatTorus.circleProd.symm (Circle.exp 0, Circle.exp 0)

/-- The homeomorphism of the matrix `-1` inverts both circle coordinates. -/
theorem flatSL_neg_one_symm (q : Circle × Circle) :
    ((flatSL (-1) : diffeoGroup (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2))) :
      FlatTorus 2 ≃ₜ FlatTorus 2) (FlatTorus.circleProd.symm q) =
      FlatTorus.circleProd.symm q⁻¹ := by
  rw [coe_flatSL, conjHomeo_apply, coe_slDiffeo_neg_one]
  change FlatTorus.circleProd.symm (FlatTorus.circleProd (FlatTorus.circleProd.symm q))⁻¹ = _
  rw [FlatTorus.circleProd.apply_symm_apply]

/-- The matrix `-1` fixes the base point. -/
theorem flatSL_neg_one_base :
    ((flatSL (-1) : diffeoGroup (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2))) :
      FlatTorus 2 ≃ₜ FlatTorus 2) base = base := by
  rw [base, flatSL_neg_one_symm]
  simp

/-- The loop along the first circle. -/
def loop : Path base base where
  toFun t := FlatTorus.circleProd.symm (Circle.exp (2 * π * t), Circle.exp 0)
  continuous_toFun := FlatTorus.circleProd.symm.continuous.comp (by fun_prop)
  source' := by simp [base]
  target' := by simp [base, Circle.exp_two_pi]

/-- No conjugation agrees with `-1` on the fundamental group. -/
theorem not_mapOfEq_eq_conj (δ : FundamentalGroup (FlatTorus 2) base) :
    ¬ ∀ P, FundamentalGroup.mapOfEq
      (((flatSL (-1) : diffeoGroup (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2))) :
        FlatTorus 2 ≃ₜ FlatTorus 2) : C(FlatTorus 2, FlatTorus 2)) flatSL_neg_one_base P =
      δ * P * δ⁻¹ := by
  intro h
  let c : C(FlatTorus 2, Circle) :=
    ⟨fun q => (FlatTorus.circleProd q).1, continuous_fst.comp FlatTorus.circleProd.continuous⟩
  let χ : FundamentalGroup (FlatTorus 2) base →* Multiplicative ℤ :=
    (Circle.windingNumber (c base)).comp (FundamentalGroup.map c base)
  let P : FundamentalGroup (FlatTorus 2) base :=
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk loop)
  have hP : FundamentalGroup.mapOfEq
      (((flatSL (-1) : diffeoGroup (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2))) :
        FlatTorus 2 ≃ₜ FlatTorus 2) : C(FlatTorus 2, FlatTorus 2)) flatSL_neg_one_base P = P⁻¹ := by
    rw [FundamentalGroup.mapOfEq_apply, FundamentalGroup.inv_def]
    simp only [P, FundamentalGroup.fromPath, ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_cast]
    refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))
    change ((flatSL (-1) : diffeoGroup (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2))) :
      FlatTorus 2 ≃ₜ FlatTorus 2) (FlatTorus.circleProd.symm _) =
        FlatTorus.circleProd.symm _
    rw [flatSL_neg_one_symm]
    refine congrArg _ (Prod.ext ?_ (by simp))
    change (Circle.exp (2 * π * t))⁻¹ = Circle.exp (2 * π * ((unitInterval.symm t : unitInterval)))
    rw [unitInterval.coe_symm_eq, mul_sub, mul_one, Circle.exp_sub, Circle.exp_two_pi, one_div]
  have hχ : χ P⁻¹ = χ P := by
    rw [← hP, h, map_mul, map_mul, map_inv, mul_inv_cancel_comm]
  have hone : χ P = Multiplicative.ofAdd 1 := by
    have hc : c base = Circle.exp 0 := by simp [c, base]
    let γ : Path (c base) (c base) := loop.map c.continuous
    change Circle.windingNumber (c base)
      (FundamentalGroup.map c base
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk loop))) = _
    refine (Circle.ofAdd_round_monodromy_exp _ _).trans ?_
    refine (Circle.fundamentalGroupEquiv_apply_eq_iff γ
      ⟨fun t => 2 * π * t, by fun_prop⟩ (fun t => ?_) 1).2 (by simp)
    simp [γ, c, loop]
  rw [map_inv, hone] at hχ
  exact absurd hχ (by decide)

/-- The matrix `-1` inverts every element of the fundamental group at the base point. -/
theorem mapOfEq_eq_inv (P : FundamentalGroup (FlatTorus 2) base) :
    FundamentalGroup.mapOfEq
      (((flatSL (-1) : diffeoGroup (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2))) :
        FlatTorus 2 ≃ₜ FlatTorus 2) : C(FlatTorus 2, FlatTorus 2)) flatSL_neg_one_base P = P⁻¹ := by
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective P
  let f : C(FlatTorus 2, FlatTorus 2) :=
    (((flatSL (-1) : diffeoGroup (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2))) :
      FlatTorus 2 ≃ₜ FlatTorus 2) : C(FlatTorus 2, FlatTorus 2))
  let r : Path base base :=
    (p.map f.continuous).cast flatSL_neg_one_base.symm flatSL_neg_one_base.symm
  let e := FlatTorus.circleProd
  have he : ∀ a, e.symm a = FlatTorus.circleProd.symm a := fun _ => rfl
  have hb : e base = 1 := by
    change e (e.symm _) = 1
    rw [e.apply_symm_apply, Circle.exp_zero]
    rfl
  have hr : ∀ t, e (r t) = (e (p t))⁻¹ := fun t => by
    have h := flatSL_neg_one_symm (e (p t))
    rw [← he, e.symm_apply_apply] at h
    exact (congrArg e h).trans (e.apply_symm_apply _)
  rw [FundamentalGroup.mapOfEq_apply]
  simp only [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
  refine eq_inv_of_mul_eq_one_right ?_
  rw [FundamentalGroup.mul_def]
  change Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk _)
    (Path.Homotopic.Quotient.mk _) = Path.Homotopic.Quotient.mk (Path.refl base)
  rw [← Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq]
  let K₁ : (r.trans (Path.refl base)).Homotopy r := (Path.Homotopy.transRefl r)
  let K₂ : ((Path.refl base).trans p).Homotopy p := (Path.Homotopy.reflTrans p)
  refine ⟨{ toFun := fun x => e.symm (e (K₁ x) * e (K₂ x))
            continuous_toFun := e.symm.continuous.comp
              ((e.continuous.comp K₁.continuous).mul (e.continuous.comp K₂.continuous))
            map_zero_left := fun t => ?_
            map_one_left := fun t => ?_
            prop' := fun s t ht => ?_ }⟩
  · change e.symm (e (K₁ (0, t)) * e (K₂ (0, t))) = (r.trans p) t
    rw [K₁.apply_zero, K₂.apply_zero]
    change e.symm (e ((r.trans (Path.refl base)) t) * e (((Path.refl base).trans p) t)) = _
    simp only [Path.trans_apply]
    split <;> simp [hb, e.symm_apply_apply]
  · change e.symm (e (K₁ (1, t)) * e (K₂ (1, t))) = base
    rw [K₁.apply_one, K₂.apply_one]
    change e.symm (e (r t) * e (p t)) = base
    rw [hr, inv_mul_cancel, ← hb, e.symm_apply_apply]
  · change e.symm (e (K₁ (s, t)) * e (K₂ (s, t))) = (r.trans p) t
    rw [K₁.eq_fst s ht, K₂.eq_fst s ht]
    change e.symm (e ((r.trans (Path.refl base)) t) * e (((Path.refl base).trans p) t)) = _
    simp only [Path.trans_apply]
    split <;> simp [hb, e.symm_apply_apply]

/-- Induced maps of fundamental groups compose. -/
theorem mapOfEq_mapOfEq {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(X, Y)) (k : C(Y, Z)) {x : X} {y : Y} {z : Z} (hf : f x = y)
    (hk : k y = z) (p : FundamentalGroup X x) :
    FundamentalGroup.mapOfEq k hk (FundamentalGroup.mapOfEq f hf p) =
      FundamentalGroup.mapOfEq (k.comp f) (show k (f x) = z by rw [hf, hk]) p := by
  obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  simp only [FundamentalGroup.mapOfEq_apply, ← Path.Homotopic.Quotient.mk_map,
    ← Path.Homotopic.Quotient.mk_cast]
  refine congrArg Path.Homotopic.Quotient.mk ?_
  ext t
  rfl

/-- A homeomorphism induces an isomorphism of fundamental groups. -/
theorem nonempty_mulEquiv_of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (x : X) : Nonempty (FundamentalGroup X x ≃* FundamentalGroup Y (e x)) := by
  refine ⟨MonoidHom.toMulEquiv (FundamentalGroup.mapOfEq (e : C(X, Y)) rfl)
    (FundamentalGroup.mapOfEq (e.symm : C(Y, X)) (e.symm_apply_apply x)) ?_ ?_⟩
  all_goals refine MonoidHom.ext fun p => ?_
  · rw [MonoidHom.comp_apply, mapOfEq_mapOfEq, FundamentalGroup.mapOfEq_apply]
    obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
    simp only [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast,
      MonoidHom.id_apply]
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => e.symm_apply_apply _))
  · rw [MonoidHom.comp_apply, mapOfEq_mapOfEq, FundamentalGroup.mapOfEq_apply]
    obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
    simp only [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast,
      MonoidHom.id_apply]
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => e.apply_symm_apply _))

/-- The flat torus has a marking at the base point. -/
theorem nonempty_marking :
    Nonempty (FundamentalGroup (FlatTorus 2) base ≃*
      PresentedGroup {FreeGroup.mk (FlatConnection.surfaceWord 1)}) := by
  let e := FlatTorus.circleProd.toHomeomorph.trans torusHomeomorphStandard
  obtain ⟨a⟩ := nonempty_mulEquiv_of_homeomorph e base
  obtain ⟨b⟩ := nonempty_fundamentalGroup_standard_mulEquiv 1 (e base)
  let σ : Fin 1 ⊕ Fin 1 ≃ Fin 1 × Fin 2 :=
    { toFun := Sum.elim (fun i => (i, 0)) fun i => (i, 1)
      invFun := fun x => if x.2 = 0 then .inl x.1 else .inr x.1
      left_inv := fun a => by rcases a with i | i <;> simp
      right_inv := fun x => by obtain ⟨i, j⟩ := x; fin_cases j <;> simp }
  refine ⟨a.trans (b.trans ((PresentedGroup.equivPresentedGroup _ σ).trans ?_))⟩
  refine QuotientGroup.quotientMulEquivOfEq ?_
  rw [Set.image_singleton]
  congr 2

end Surface.FlatTorusNeg

end
