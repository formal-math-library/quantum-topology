/-
The value of a pair of pants times a circle.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricFillPath
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.Pants.Shear
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.SurgeryDrilling
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Transport.Slope
import Canon.Lemmas.SeibergWitten.TorsionSide.PantsValue
import Canon.Lemmas.SeibergWitten.TorsionSide.UnknotValue

/-!
# The value of a pair of pants times a circle

Shears change the class of the fibre to every class which is one on the fibre, and on each end
they are linear changes of the coordinates of the torus.  So where values are natural along such
matchings of ends, the value along one such class, found by filling to a solid torus, gives the
values along all classes which are not zero on the fibre, with their centres, and those of every
piece matched with this one.

## Main definitions

* `SeibergWitten.TorsionSide.Pants.fibreClass`: the class of the winding of the fibre.
* `SeibergWitten.TorsionSide.IsEndMatchingInvariant`: naturality of values along matchings.
* `SeibergWitten.TorsionSide.Pants.shearMatching`: a shear as a matching of the piece.

## Main results

* `SeibergWitten.TorsionSide.Pants.exists_valueAlong_eq`: the values.
* `SeibergWitten.TorsionSide.Pants.exists_band`,
  `SeibergWitten.TorsionSide.Pants.exists_band_of_endMatching`: the values with their centres,
  on the piece and on pieces matched with it.
* `SeibergWitten.TorsionSide.Pants.exists_valueAlong_fibreClass`: the value along the fibre, from
  the solid torus.
-/

open scoped Manifold ContDiff
open Set GroupRing AddMonoidAlgebra SingularHomology
open Manifold3.EightResolution (torusAxisFst torusAxisSnd circleGenerator circleH1Equiv)

noncomputable section

namespace SeibergWitten.TorsionSide

attribute [local instance] TorusSystem.addCommGroupH

/-- The values and the centres are natural along the matchings of `E` with `M` which change the
coordinates of the tori linearly, up to a monomial, whatever the base structures. -/
def IsEndMatchingInvariant {K : Comparison} (J : Valuation (geometricSystem K))
    (Z : Centring (geometricSystem K)) (E M : TorusManifold) : Prop :=
  ∀ F : EndMatching E M, (∃ L, F.IsLinear L) → ∀ (b : K.Base E) (b' : K.Base M) (α : M.H →+ ℤ),
    M.IsAdmissible α → ∃ (s : ℤ) (σ : ℤˣ),
      J.valueAlong (K.piece M b') α = seriesAction (single s (σ : ℤ))
        (J.valueAlong (K.piece E b) (α.comp (TorusManifold.mapH F.map))) ∧
      Z.centre (K.piece M b') α + 2 * s =
        Z.centre (K.piece E b) (α.comp (TorusManifold.mapH F.map))

namespace Pants

/-- The class of the winding of the fibre. -/
def fibreClass : piece.H →+ ℤ :=
  ((AddMonoidHom.snd ℤ ℤ).comp (AddMonoidHom.snd ℤ (ℤ × ℤ))).comp homologyEquiv.toAddMonoidHom

theorem fibreClass_symm (v : ℤ × ℤ × ℤ) : fibreClass (homologyEquiv.symm v) = v.2.2 := by
  simp [fibreClass]

/-- A class which does not vanish on the fibre is admissible. -/
theorem isAdmissible_of_fibre_ne_zero {α : piece.H →+ ℤ}
    (h : α (homologyEquiv.symm (0, 0, 1)) ≠ 0) : piece.IsAdmissible α :=
  isAdmissible_of_ne_zero α (Or.inr h) (Or.inr h) (Or.inr h)

/-! ### Shears on homology -/

/-- A translated circle is homotopic to the circle. -/
private theorem homotopic_mul_left (c : Circle) (g : C(Circle, Circle)) :
    (⟨fun w => c * g w, continuous_const.mul g.continuous⟩ : C(Circle, Circle)).Homotopic g := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective c
  exact ⟨{ toFun := fun p => Circle.exp ((1 - (p.1 : ℝ)) * θ) * g p.2
           continuous_toFun := by fun_prop
           map_zero_left := fun w => by simp
           map_one_left := fun w => by simp }⟩

private theorem map_zpowMap (k : ℤ) :
    integralH1.map (Circle.zpowMap k) circleGenerator = k • circleGenerator := by
  apply circleH1Equiv.injective
  rw [map_zsmul, Manifold3.EightResolution.circleH1Equiv_zpow_generator,
    Manifold3.EightResolution.circleGenerator, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]

private theorem map_torusShear (c : Circle) (k : ℤ) :
    integralH1.map ⟨torusShear c k, (torusShear c k).continuous⟩
        (integralH1.map torusAxisFst circleGenerator) =
      integralH1.map torusAxisFst circleGenerator ∧
    integralH1.map ⟨torusShear c k, (torusShear c k).continuous⟩
        (integralH1.map torusAxisSnd circleGenerator) =
      k • integralH1.map torusAxisFst circleGenerator +
        integralH1.map torusAxisSnd circleGenerator := by
  constructor
  · apply Manifold3.EightResolution.injective_map_fst_prod_map_snd
    simp only [LinearMap.prod_apply, Function.prod_apply, ← integralH1.map_comp_apply]
    refine Prod.ext ?_ ?_
    · refine LinearMap.congr_fun (integralH1.map_eq_of_homotopic ?_) _
      rw [show ContinuousMap.fst.comp ((⟨torusShear c k, (torusShear c k).continuous⟩ :
          C(Torus, Torus)).comp torusAxisFst) =
            ⟨fun w => c * ContinuousMap.id Circle w, by fun_prop⟩ from
          ContinuousMap.ext fun w => by
            show c * w * (1 : Circle) ^ k = c * w
            rw [one_zpow, mul_one]]
      exact homotopic_mul_left c (ContinuousMap.id Circle)
    · exact congrArg (fun f => integralH1.map f circleGenerator) (ContinuousMap.ext fun _ => rfl)
  · apply Manifold3.EightResolution.injective_map_fst_prod_map_snd
    rw [map_add, map_zsmul]
    simp only [LinearMap.prod_apply, Function.prod_apply, ← integralH1.map_comp_apply,
      Prod.smul_mk, Prod.mk_add_mk]
    refine Prod.ext ?_ ?_
    · show integralH1.map _ circleGenerator = k • integralH1.map _ circleGenerator +
        integralH1.map _ circleGenerator
      rw [show ContinuousMap.fst.comp torusAxisFst = ContinuousMap.id Circle from rfl,
        show ContinuousMap.fst.comp torusAxisSnd = ContinuousMap.const Circle 1 from rfl,
        integralH1.map_id, integralH1.map_const, LinearMap.id_apply, LinearMap.zero_apply,
        add_zero, ← map_zpowMap]
      refine LinearMap.congr_fun (integralH1.map_eq_of_homotopic ?_) _
      rw [show ContinuousMap.fst.comp ((⟨torusShear c k, (torusShear c k).continuous⟩ :
          C(Torus, Torus)).comp torusAxisSnd) =
            ⟨fun w => c * Circle.zpowMap k w, by fun_prop⟩ from
          ContinuousMap.ext fun w => by
            show c * 1 * w ^ k = c * w ^ k
            rw [mul_one]]
      exact homotopic_mul_left c (Circle.zpowMap k)
    · show integralH1.map _ circleGenerator = k • integralH1.map _ circleGenerator +
        integralH1.map _ circleGenerator
      rw [show ContinuousMap.snd.comp torusAxisFst = ContinuousMap.const Circle 1 from rfl,
        show ContinuousMap.snd.comp torusAxisSnd = ContinuousMap.id Circle from rfl,
        integralH1.map_const, LinearMap.zero_apply, zsmul_zero, zero_add]
      exact congrArg (fun f => integralH1.map f circleGenerator) (ContinuousMap.ext fun _ => rfl)

variable {F : ℂ → Circle} (hF : ∀ z : ℂ, z ≠ 0 → z ≠ 1 → ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 1) ∞ F z)

/-- **A shear on homology** adds its turns around `0` and `1` to the fibre. -/
theorem mapH_shear_symm {c₀ c₁ : Circle} {k₀ k₁ : ℤ}
    (h0 : ∀ z : ℂ, ‖z‖ < 1 / 2 → z ≠ 0 → F z = c₀ * direction z ^ k₀)
    (h1 : ∀ z : ℂ, ‖z - 1‖ < 1 / 4 → z ≠ 1 → F z = c₁ * direction (z - 1) ^ k₁)
    (v : ℤ × ℤ × ℤ) :
    TorusManifold.mapH ⟨shear hF, (shear hF).continuous⟩ (homologyEquiv.symm v) =
      homologyEquiv.symm (v.1, v.2.1, v.2.2 + k₀ * v.1 + k₁ * v.2.1) := by
  set Φ : C(piece.carrier, piece.carrier) := ⟨shear hF, (shear hF).continuous⟩
  have hend : ∀ (x : Fin 1 ⊕ Fin 2) (c : Circle) (k : ℤ),
      (∀ p, shear hF (piece.torusEnd (endIndex x) p) =
        piece.torusEnd (endIndex x) (torusShear c k p.1, p.2)) →
      ∀ d, TorusManifold.mapH Φ (piece.classMap (integralH1.map (piece.torus (endIndex x)) d)) =
        piece.classMap (integralH1.map (piece.torus (endIndex x))
          (integralH1.map ⟨torusShear c k, (torusShear c k).continuous⟩ d)) := fun x c k h d => by
    rw [TorusManifold.mapH_classMap, ← integralH1.map_comp_apply, ← integralH1.map_comp_apply]
    exact congrArg (fun f => piece.classMap (integralH1.map f d))
      (ContinuousMap.ext fun q => h (q, 0))
  have hone := hend _ _ _ (shear_tubeEnd hF h1)
  have hzero := hend _ _ _ (shear_zeroEnd hF h0)
  have ez : TorusManifold.mapH Φ (homologyEquiv.symm (0, 0, 1)) =
      homologyEquiv.symm (0, 0, 1) := by
    rw [← classMap_tubeEnd_torusAxisFst, hone, (map_torusShear _ _).1]
  have ey : TorusManifold.mapH Φ (homologyEquiv.symm (0, 1, 0)) =
      homologyEquiv.symm (0, 1, k₁) := by
    rw [← classMap_tubeEnd_torusAxisSnd, hone, (map_torusShear _ _).2, map_add, map_zsmul, map_add,
      map_zsmul, classMap_tubeEnd_torusAxisFst, classMap_tubeEnd_torusAxisSnd, ← map_zsmul,
      ← map_add]
    simp
  have ex : TorusManifold.mapH Φ (homologyEquiv.symm (1, 0, 0)) =
      homologyEquiv.symm (1, 0, k₀) := by
    rw [← classMap_zeroEnd_torusAxisSnd, hzero, (map_torusShear _ _).2, map_add, map_zsmul, map_add,
      map_zsmul, classMap_zeroEnd_torusAxisFst, classMap_zeroEnd_torusAxisSnd, ← map_zsmul,
      ← map_add]
    simp
  have hv : v = v.1 • ((1, 0, 0) : ℤ × ℤ × ℤ) + v.2.1 • (0, 1, 0) + v.2.2 • (0, 0, 1) := by
    simp
  conv_lhs => rw [hv]
  simp only [map_add, map_zsmul, ex, ey, ez]
  simp only [← map_zsmul, ← map_add]
  congr 1
  simp
  ring

/-! ### Shears as matchings -/

/-- Two shears of opposite turns undo each other. -/
private theorem torusShear_torusShear_neg (k : ℤ) (q : Torus) :
    torusShear 1 k (torusShear 1 (-k) q) = q := by
  obtain ⟨a, b⟩ := q
  rw [torusShear_apply, torusShear_apply, one_mul, one_mul, zpow_neg, inv_mul_cancel_right]

private theorem farShear_farShear_neg (k : ℤ) (q : Torus) :
    farShear 1 k (farShear 1 (-k) q) = q := by
  obtain ⟨a, b⟩ := q
  rw [farShear_apply, farShear_apply, one_mul, one_mul, zpow_neg, inv_mul_cancel_right]

/-- A shear without translation is an integral matrix. -/
private theorem torusShear_one_eq_slope (k : ℤ) :
    torusShear 1 k = slopeDiffeomorph 1 k 0 1 (by ring) :=
  Diffeomorph.ext fun q => by
    show (1 * q.1 * q.2 ^ k, q.2) = (q.1 ^ (1 : ℤ) * q.2 ^ k, q.1 ^ (0 : ℤ) * q.2 ^ (1 : ℤ))
    simp

private theorem farShear_one_eq_slope (k : ℤ) :
    farShear 1 k = slopeDiffeomorph 1 0 k 1 (by ring) :=
  Diffeomorph.ext fun q => by
    show (q.1, 1 * q.2 * q.1 ^ k) = (q.1 ^ (1 : ℤ) * q.2 ^ (0 : ℤ), q.1 ^ k * q.2 ^ (1 : ℤ))
    simp [mul_comm]

/-- The changes of coordinates of the tori of a shear. -/
def shearTorusMap (k₀ k₁ k : ℤ) (i : Fin piece.numEnds) : TorusDiffeomorph :=
  Sum.elim (fun _ => torusShear 1 (-k₁)) ![torusShear 1 (-k₀), farShear 1 (-k)] (endIndex.symm i)

theorem shearTorusMap_endIndex (k₀ k₁ k : ℤ) (x : Fin 1 ⊕ Fin 2) :
    shearTorusMap k₀ k₁ k (endIndex x) =
      Sum.elim (fun _ => torusShear 1 (-k₁)) ![torusShear 1 (-k₀), farShear 1 (-k)] x := by
  rw [shearTorusMap, Equiv.symm_apply_apply]

variable {V : Set ℂ} {z₀ : ℂ} {k₀ k₁ k : ℤ}
  (h0 : ∀ z : ℂ, ‖z‖ < 1 / 2 → z ≠ 0 → F z = direction z ^ k₀)
  (h1 : ∀ z : ℂ, ‖z - 1‖ < 1 / 4 → z ≠ 1 → F z = direction (z - 1) ^ k₁)
  (hfar : ∀ z : ℂ, 2 < ‖z‖ → F z = direction z ^ k)
  (hV : IsOpen V) (hz₀ : z₀ ∈ V) (hz0 : z₀ ≠ 0) (hz1 : z₀ ≠ 1) (hone : ∀ z ∈ V, F z = 1)

include h0 h1 hfar in
private theorem shear_torusEnd (x : Fin 1 ⊕ Fin 2) (q : Torus) (t : ℝ) :
    shear hF (piece.torusEnd (endIndex x) (shearTorusMap k₀ k₁ k (endIndex x) q, t)) =
      piece.torusEnd (endIndex x) (q, t) := by
  rw [shearTorusMap_endIndex]
  rcases x with x | x
  · obtain rfl : x = 0 := Subsingleton.elim _ _
    rw [Sum.elim_inl, shear_tubeEnd hF fun z hz hz' => (h1 z hz hz').trans (one_mul _).symm,
      torusShear_torusShear_neg]
  obtain rfl | rfl : x = 0 ∨ x = 1 := by omega
  · rw [Sum.elim_inr, Matrix.cons_val_zero,
      shear_zeroEnd hF fun z hz hz' => (h0 z hz hz').trans (one_mul _).symm,
      torusShear_torusShear_neg]
  · rw [Sum.elim_inr, Matrix.cons_val_one, Matrix.cons_val_zero,
      shear_farEnd hF fun z hz => (hfar z hz).trans (one_mul _).symm, farShear_farShear_neg]

/-- **A shear as a matching of the piece with itself**: its turns are powers on the ends and it
is the identity somewhere. -/
def shearMatching : EndMatching piece piece where
  diffeo := shear hF
  preserves := preserves_shear hF hV hz₀ hz0 hz1 hone
  ends := Equiv.refl _
  torusMap := shearTorusMap k₀ k₁ k
  diffeo_torusEnd i q t _ :=
    endIndex.apply_symm_apply i ▸ shear_torusEnd hF h0 h1 hfar (endIndex.symm i) q t

/-- A shear changes the coordinates of the tori linearly. -/
theorem isLinear_shearMatching :
    ∃ L, (shearMatching hF h0 h1 hfar hV hz₀ hz0 hz1 hone).IsLinear L :=
  EndMatching.exists_isLinear_of_slope _ fun i => by
    obtain ⟨x, rfl⟩ := endIndex.surjective i
    show ∃ (p q r s : ℤ) (h : s * p - q * r = 1),
      shearTorusMap k₀ k₁ k (endIndex x) = slopeDiffeomorph p q r s h
    rw [shearTorusMap_endIndex]
    rcases x with x | x <;> fin_cases x
    · exact ⟨1, -k₁, 0, 1, by ring, torusShear_one_eq_slope _⟩
    · exact ⟨1, -k₀, 0, 1, by ring, torusShear_one_eq_slope _⟩
    · exact ⟨1, 0, -k, 1, by ring, farShear_one_eq_slope _⟩

variable {K : Comparison} {J : Valuation (geometricSystem K)} {Z : Centring (geometricSystem K)}

include hF h0 h1 hfar hV hz₀ hz0 hz1 hone in
private theorem exists_value_shear (hinv : IsEndMatchingInvariant J Z piece piece)
    {α β : piece.H →+ ℤ} (hα : α (homologyEquiv.symm (0, 0, 1)) = 1)
    (hβx : β (homologyEquiv.symm (1, 0, 0)) = α (homologyEquiv.symm (1, 0, 0)) + k₀)
    (hβy : β (homologyEquiv.symm (0, 1, 0)) = α (homologyEquiv.symm (0, 1, 0)) + k₁)
    (hβz : β (homologyEquiv.symm (0, 0, 1)) = 1) (b b' : K.Base piece) {e C : ℤ} {ε : ℤˣ}
    (hβ : J.valueAlong (K.piece piece b) β =
        ⇑(single e (ε : ℤ) * (single 1 1 - 1) : AddMonoidAlgebra ℤ ℤ).coeff ∧
      Z.centre (K.piece piece b) β + 2 * e = C) :
    ∃ (e' : ℤ) (ε' : ℤˣ), J.valueAlong (K.piece piece b') α =
        ⇑(single e' (ε' : ℤ) * (single 1 1 - 1) : AddMonoidAlgebra ℤ ℤ).coeff ∧
      Z.centre (K.piece piece b') α + 2 * e' = C := by
  have hsplit : ∀ (f : piece.H →+ ℤ) (v : ℤ × ℤ × ℤ), f (homologyEquiv.symm v) =
      v.1 * f (homologyEquiv.symm (1, 0, 0)) + v.2.1 * f (homologyEquiv.symm (0, 1, 0)) +
        v.2.2 * f (homologyEquiv.symm (0, 0, 1)) := fun f v => by
    conv_lhs => rw [show v = v.1 • ((1, 0, 0) : ℤ × ℤ × ℤ) + v.2.1 • (0, 1, 0) +
      v.2.2 • (0, 0, 1) by simp]
    simp only [map_add, map_zsmul, smul_eq_mul]
  have hcomp : α.comp (TorusManifold.mapH
      (shearMatching hF h0 h1 hfar hV hz₀ hz0 hz1 hone).map) = β := by
    refine AddMonoidHom.ext fun x => ?_
    obtain ⟨v, rfl⟩ := homologyEquiv.symm.surjective x
    show α (TorusManifold.mapH ⟨shear hF, (shear hF).continuous⟩ _) = _
    rw [mapH_shear_symm hF (fun z hz hz' => (h0 z hz hz').trans (one_mul _).symm)
      (fun z hz hz' => (h1 z hz hz').trans (one_mul _).symm), hsplit α, hsplit β, hα, hβx, hβy,
      hβz]
    ring
  obtain ⟨s, σ, hs, hc⟩ := hinv _ (isLinear_shearMatching hF h0 h1 hfar hV hz₀ hz0 hz1 hone)
    b b' α (isAdmissible_of_fibre_ne_zero (by rw [hα]; exact one_ne_zero))
  replace hs := hs.trans (congrArg
    (fun χ : piece.H →+ ℤ => seriesAction (single s (σ : ℤ)) (J.valueAlong (K.piece piece b) χ))
    hcomp)
  replace hc := hc.trans (congrArg (fun χ : piece.H →+ ℤ => Z.centre (K.piece piece b) χ) hcomp)
  refine ⟨s + e, σ * ε, hs.trans ((congrArg _ hβ.1).trans ?_), ?_⟩
  · rw [seriesAction_coeff, Units.val_mul, ← mul_assoc, single_mul_single]
  · have := hβ.2
    rw [← hc] at this
    linarith

/-- The value along every class which is one on the fibre, from that along the fibre. -/
private theorem exists_value_of_fibre_eq_one (hinv : IsEndMatchingInvariant J Z piece piece)
    (b₁ : K.Base piece) {e C : ℤ} {ε : ℤˣ}
    (hbase : J.valueAlong (K.piece piece b₁) fibreClass =
        ⇑(single e (ε : ℤ) * (single 1 1 - 1) : AddMonoidAlgebra ℤ ℤ).coeff ∧
      Z.centre (K.piece piece b₁) fibreClass + 2 * e = C)
    (b : K.Base piece) (ψ : piece.H →+ ℤ) (hψ : ψ (homologyEquiv.symm (0, 0, 1)) = 1) :
    ∃ (e' : ℤ) (ε' : ℤˣ), J.valueAlong (K.piece piece b) ψ =
        ⇑(single e' (ε' : ℤ) * (single 1 1 - 1) : AddMonoidAlgebra ℤ ℤ).coeff ∧
      Z.centre (K.piece piece b) ψ + 2 * e' = C := by
  set m := ψ (homologyEquiv.symm (1, 0, 0)) with hm
  set n := ψ (homologyEquiv.symm (0, 1, 0)) with hn
  let ψ₁ : piece.H →+ ℤ :=
    (AddMonoidHom.mk' (fun v : ℤ × ℤ × ℤ => m * v.1 + v.2.2) fun v w => by
      simp [mul_add]; ring).comp homologyEquiv.toAddMonoidHom
  have hψ₁ : ∀ v, ψ₁ (homologyEquiv.symm v) = m * v.1 + v.2.2 := fun v => by simp [ψ₁]
  -- the turn around zero
  have hA : ∀ z : ℂ, z ≠ 0 → z ≠ 1 →
      ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 1) ∞ (fun z => turnZero z ^ (-m)) z := fun z h _ =>
    (contMDiff_circleZPow _).contMDiffAt.comp z (contMDiffAt_turnZero h)
  obtain ⟨e₁, ε₁, he₁⟩ := exists_value_shear hA (k₀ := -m) (k₁ := 0) (k := -m)
    (fun z hz _ => by
      rw [turnZero_eq_direction]
      have := norm_sub_norm_le (1 : ℂ) z
      rw [norm_one, norm_sub_rev] at this
      linarith)
    (fun z hz _ => by rw [zpow_zero, turnZero_eq_one hz.le, one_zpow])
    (fun z hz => by
      rw [turnZero_eq_direction]
      have := norm_sub_norm_le z 1
      rw [norm_one] at this
      linarith)
    (Metric.isOpen_ball (x := (1 : ℂ)) (ε := 1 / 4)) (z₀ := ((9 / 8 : ℝ) : ℂ))
    (by rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_one, ← Complex.ofReal_sub,
          Complex.norm_real]; norm_num)
    (Complex.ofReal_ne_zero.2 (by norm_num))
    (fun h => by norm_num at h)
    (fun z hz => by
      rw [turnZero_eq_one (by rw [← dist_eq_norm]; exact (Metric.mem_ball.1 hz).le), one_zpow])
    hinv (α := ψ₁) (β := fibreClass) (by rw [hψ₁]; simp)
    (by rw [hψ₁, fibreClass_symm]; simp) (by rw [hψ₁, fibreClass_symm]; simp)
    (by rw [fibreClass_symm]) b₁ b₁ hbase
  -- the turn around one
  have hB : ∀ z : ℂ, z ≠ 0 → z ≠ 1 →
      ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 1) ∞ (fun z => turnOne z ^ (-n)) z := fun z _ h =>
    (contMDiff_circleZPow _).contMDiffAt.comp z (contMDiffAt_turnOne h)
  exact exists_value_shear hB (k₀ := 0) (k₁ := -n) (k := -n)
    (fun z hz _ => by rw [zpow_zero, turnOne_eq_one hz.le, one_zpow])
    (fun z hz hz1 => by rw [turnOne_eq_direction hz.le hz1])
    (fun z hz => by rw [turnOne_eq_direction_far hz.le])
    (Metric.isOpen_ball (x := (0 : ℂ)) (ε := 1 / 2)) (z₀ := ((1 / 4 : ℝ) : ℂ))
    (by rw [Metric.mem_ball, dist_zero_right, Complex.norm_real]; norm_num)
    (Complex.ofReal_ne_zero.2 (by norm_num))
    (fun h => by norm_num at h)
    (fun z hz => by
      rw [turnOne_eq_one (mem_ball_zero_iff.1 hz).le, one_zpow])
    hinv (α := ψ) (β := ψ₁) hψ (by rw [hψ₁, ← hm]; simp) (by rw [hψ₁, ← hn]; simp)
    (by rw [hψ₁]; simp) b₁ b he₁

/-- **The values of the pair of pants times the circle**: where values are natural along
matchings and that along the fibre is a unit times `t - 1`, that along every class not zero on
the fibre is a unit times `t ^ a - 1`, with `a` its value there. -/
theorem exists_valueAlong_eq (hinv : IsEndMatchingInvariant J Z piece piece) (b₁ : K.Base piece)
    {e : ℤ} {ε : ℤˣ}
    (hbase : J.valueAlong (K.piece piece b₁) fibreClass =
      ⇑(single e (ε : ℤ) * (single 1 1 - 1) : AddMonoidAlgebra ℤ ℤ).coeff)
    (b : K.Base piece) (φ : piece.H →+ ℤ) (hφ : φ (homologyEquiv.symm (0, 0, 1)) ≠ 0) :
    ∃ (e' : ℤ) (ε' : ℤˣ), J.valueAlong (K.piece piece b) φ =
      ⇑(single e' (ε' : ℤ) * (single (φ (homologyEquiv.symm (0, 0, 1))) 1 - 1) :
        AddMonoidAlgebra ℤ ℤ).coeff := by
  obtain ⟨p, η, h⟩ := Valuation.exists_valueAlong_eq_of_pants (J := J) (P := K.piece piece b)
    homologyEquiv isAdmissible_of_ne_zero fun ψ hψ =>
      let ⟨e', ε', h, _⟩ := exists_value_of_fibre_eq_one hinv b₁ ⟨hbase, rfl⟩ b ψ hψ
      ⟨e', ε', h⟩
  exact ⟨φ p, η, h φ hφ⟩

/-- **The centred values of the pair of pants times the circle**: with centres linear in the
class, if moreover the centre at the fibre and twice the shift are `-1`, then along every class
not zero on the fibre they and the value there add up to zero. -/
theorem exists_band (hinv : IsEndMatchingInvariant J Z piece piece) (b₁ : K.Base piece)
    {e : ℤ} {ε : ℤˣ}
    (hbase : J.valueAlong (K.piece piece b₁) fibreClass =
      ⇑(single e (ε : ℤ) * (single 1 1 - 1) : AddMonoidAlgebra ℤ ℤ).coeff)
    (hcentre : Z.centre (K.piece piece b₁) fibreClass + 2 * e = -1)
    (b : K.Base piece) {m : piece.H} (hm : ∀ φ, Z.centre (K.piece piece b) φ = φ m)
    (φ : piece.H →+ ℤ) (hφ : φ (homologyEquiv.symm (0, 0, 1)) ≠ 0) :
    ∃ (e' : ℤ) (ε' : ℤˣ), J.valueAlong (K.piece piece b) φ =
      ⇑(single e' (ε' : ℤ) * (single (φ (homologyEquiv.symm (0, 0, 1))) 1 - 1) :
        AddMonoidAlgebra ℤ ℤ).coeff ∧
      Z.centre (K.piece piece b) φ + (2 * e' + φ (homologyEquiv.symm (0, 0, 1))) = 0 :=
  Centring.exists_band_of_pants (P := K.piece piece b) homologyEquiv isAdmissible_of_ne_zero hm
    (fun ψ hψ => exists_value_of_fibre_eq_one hinv b₁ ⟨hbase, hcentre⟩ b ψ hψ) φ hφ

/-- A monomial is cancelled. -/
private theorem eq_seriesAction_of_seriesAction_eq {f g : ℤ → ℤ} {s : ℤ} {σ : ℤˣ}
    (h : f = seriesAction (single s (σ : ℤ)) g) : g = seriesAction (single (-s) (σ : ℤ)) f := by
  rw [h, ← Module.End.mul_apply, ← map_mul, single_mul_single, neg_add_cancel, ← Units.val_mul,
    Int.units_mul_self, Units.val_one, ← AddMonoidAlgebra.one_def, map_one, Module.End.one_apply]

/-- **The values of the pieces matched with the pair of pants times the circle.** -/
theorem exists_valueAlong_eq_of_endMatching {M : TorusManifold} (F : EndMatching M piece)
    (hF : ∃ L, F.IsLinear L) (hinvM : IsEndMatchingInvariant J Z M piece)
    (hinv : IsEndMatchingInvariant J Z piece piece) (b₁ : K.Base piece) {e : ℤ} {ε : ℤˣ}
    (hbase : J.valueAlong (K.piece piece b₁) fibreClass =
      ⇑(single e (ε : ℤ) * (single 1 1 - 1) : AddMonoidAlgebra ℤ ℤ).coeff)
    (b : K.Base M) (φ : M.H →+ ℤ)
    (hφ : φ (F.homologyEquiv.symm (homologyEquiv.symm (0, 0, 1))) ≠ 0) :
    ∃ (e' : ℤ) (ε' : ℤˣ), J.valueAlong (K.piece M b) φ =
      ⇑(single e' (ε' : ℤ) *
        (single (φ (F.homologyEquiv.symm (homologyEquiv.symm (0, 0, 1)))) 1 - 1) :
        AddMonoidAlgebra ℤ ℤ).coeff := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : piece.H →+ ℤ, ψ = φ.comp F.homologyEquiv.symm.toAddMonoidHom := ⟨_, rfl⟩
  have hψφ : ψ.comp (TorusManifold.mapH F.map) = φ := AddMonoidHom.ext fun x => by
    rw [hψ]
    exact congrArg φ (F.homologyEquiv.symm_apply_apply x)
  have hh : ψ (homologyEquiv.symm (0, 0, 1)) =
      φ (F.homologyEquiv.symm (homologyEquiv.symm (0, 0, 1))) := by
    rw [hψ]
    rfl
  obtain ⟨e', ε', hv⟩ := exists_valueAlong_eq hinv b₁ hbase b₁ ψ (hh.symm ▸ hφ)
  obtain ⟨s, σ, hs, -⟩ := hinvM F hF b b₁ ψ (isAdmissible_of_fibre_ne_zero (hh.symm ▸ hφ))
  replace hs := hs.trans (congrArg
    (fun χ : M.H →+ ℤ => seriesAction (single s (σ : ℤ)) (J.valueAlong (K.piece M b) χ)) hψφ)
  refine ⟨-s + e', σ * ε', ?_⟩
  have h := eq_seriesAction_of_seriesAction_eq (hv.symm.trans hs)
  rw [seriesAction_coeff, ← mul_assoc, single_mul_single, ← Units.val_mul, hh] at h
  exact h

/-- **The centred values of the pieces matched with the pair of pants times the circle**, as the
two-holed cable spaces are. -/
theorem exists_band_of_endMatching {M : TorusManifold} (F : EndMatching M piece)
    (hF : ∃ L, F.IsLinear L) (hinvM : IsEndMatchingInvariant J Z M piece)
    (hinv : IsEndMatchingInvariant J Z piece piece) (b₁ : K.Base piece) {e : ℤ} {ε : ℤˣ}
    (hbase : J.valueAlong (K.piece piece b₁) fibreClass =
      ⇑(single e (ε : ℤ) * (single 1 1 - 1) : AddMonoidAlgebra ℤ ℤ).coeff)
    (hcentre : Z.centre (K.piece piece b₁) fibreClass + 2 * e = -1)
    {m : piece.H} (hm : ∀ φ, Z.centre (K.piece piece b₁) φ = φ m)
    (b : K.Base M) (φ : M.H →+ ℤ)
    (hφ : φ (F.homologyEquiv.symm (homologyEquiv.symm (0, 0, 1))) ≠ 0) :
    ∃ (e' : ℤ) (ε' : ℤˣ), J.valueAlong (K.piece M b) φ =
      ⇑(single e' (ε' : ℤ) *
        (single (φ (F.homologyEquiv.symm (homologyEquiv.symm (0, 0, 1)))) 1 - 1) :
        AddMonoidAlgebra ℤ ℤ).coeff ∧
      Z.centre (K.piece M b) φ +
        (2 * e' + φ (F.homologyEquiv.symm (homologyEquiv.symm (0, 0, 1)))) = 0 := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : piece.H →+ ℤ, ψ = φ.comp F.homologyEquiv.symm.toAddMonoidHom := ⟨_, rfl⟩
  have hψφ : ψ.comp (TorusManifold.mapH F.map) = φ := AddMonoidHom.ext fun x => by
    rw [hψ]
    exact congrArg φ (F.homologyEquiv.symm_apply_apply x)
  have hh : ψ (homologyEquiv.symm (0, 0, 1)) =
      φ (F.homologyEquiv.symm (homologyEquiv.symm (0, 0, 1))) := by
    rw [hψ]
    rfl
  obtain ⟨e', ε', hv, hc⟩ := exists_band hinv b₁ hbase hcentre b₁ hm ψ (hh.symm ▸ hφ)
  obtain ⟨s, σ, hs, hsc⟩ := hinvM F hF b b₁ ψ
    (isAdmissible_of_fibre_ne_zero (hh.symm ▸ hφ))
  replace hs := hs.trans (congrArg
    (fun χ : M.H →+ ℤ => seriesAction (single s (σ : ℤ)) (J.valueAlong (K.piece M b) χ)) hψφ)
  replace hsc := hsc.trans (congrArg (fun χ : M.H →+ ℤ => Z.centre (K.piece M b) χ) hψφ)
  rw [hh] at hv hc
  refine ⟨-s + e', σ * ε', ?_, by linarith⟩
  have h := eq_seriesAction_of_seriesAction_eq (hv.symm.trans hs)
  rw [seriesAction_coeff, ← mul_assoc, single_mul_single, ← Units.val_mul] at h
  exact h

/-! ### The value along the fibre -/

/-- The two generators of the homology of the circle are equal. -/
theorem circleGenerator_eq : circleGenerator = integralH1.circleGenerator :=
  circleH1Equiv.injective ((LinearEquiv.apply_symm_apply _ _).trans
    integralH1.circleHomologyOneEquiv_circleGenerator.symm)

private theorem filling_incl : filling.incl = (Drilling.drill tubes).incl :=
  ContinuousMap.ext fun x =>
    (Drilling.drill tubes).incl_step (Drilling.refl tubes.tail) x

private theorem unknot_filling_incl :
    Unknot.filling.incl = (Drilling.drill Unknot.axisTubes).incl :=
  ContinuousMap.ext fun x =>
    (Drilling.drill Unknot.axisTubes).incl_step (Drilling.refl Unknot.axisTubes.tail) x

/-- Through both fillings the class of the meridian is the class of the fibre. -/
private theorem comp_inclH_eq_fibreClass {c : Unknot.piece.H →+ ℤ}
    (hc : c (Unknot.narrowTube.pieceMeridian 0) = 1) :
    (c.comp Unknot.filling.inclH).comp filling.inclH = fibreClass ∧
      c (Unknot.filling.inclH filling.core) = 1 := by
  set d := Drilling.drill tubes with hd
  set dU := Drilling.drill Unknot.axisTubes with hdU
  have hcore : TorusManifold.coreClass (tubes.tube 0) =
      filling.inclH (homologyEquiv.symm (0, 0, 1)) := by
    rw [d.coreClass_tube 0, ← classMap_tubeEnd_torusAxisFst, circleGenerator_eq,
      TorusFilling.inclH, filling_incl]
    rfl
  have hslot : ∀ γ : integralH1 Torus,
      filling.inclH (piece.classMap (integralH1.map (piece.torus (endIndex (Sum.inr 0))) γ)) =
        Unknot.cylinder.classMap
          (integralH1.map (Unknot.cylinder.torus (dU.endEquiv (Sum.inl 0))) γ) := fun γ => by
    rw [TorusFilling.inclH, filling_incl, TorusManifold.mapH_classMap,
      ← integralH1.map_comp_apply]
    exact congrArg (fun f => Unknot.cylinder.classMap (integralH1.map f γ))
      (ContinuousMap.ext fun q => val_torusEnd_endIndex (Sum.inr 0) (q, 0))
  have hy : filling.inclH (homologyEquiv.symm (0, 1, 0)) = 0 := by
    rw [← classMap_tubeEnd_torusAxisSnd, circleGenerator_eq, TorusFilling.inclH, filling_incl]
    exact d.mapH_meridian 0
  have hx : c (Unknot.filling.inclH (filling.inclH (homologyEquiv.symm (1, 0, 0)))) = 0 := by
    rw [← classMap_zeroEnd_torusAxisSnd, circleGenerator_eq, hslot, TorusFilling.inclH,
      unknot_filling_incl]
    exact (congrArg c (dU.mapH_meridian 0)).trans (map_zero c)
  have hz : c (Unknot.filling.inclH (filling.inclH (homologyEquiv.symm (0, 0, 1)))) = 1 := by
    rw [← classMap_zeroEnd_torusAxisFst, circleGenerator_eq, hslot, TorusFilling.inclH,
      unknot_filling_incl, ← hc, ← Unknot.core_filling]
    refine (congrArg c (dU.coreClass_tube 0)).symm.trans ?_
    rw [TorusFilling.core]
    exact congrArg (fun f => c (TorusManifold.coreClass f))
      (Drilling.refl Unknot.axisTubes.tail).incl_comp_firstTube.symm
  refine ⟨AddMonoidHom.ext fun x => ?_, ?_⟩
  · obtain ⟨v, rfl⟩ := homologyEquiv.symm.surjective x
    rw [show v = v.1 • ((1, 0, 0) : ℤ × ℤ × ℤ) + v.2.1 • (0, 1, 0) + v.2.2 • (0, 0, 1) by simp]
    simp only [map_add, map_zsmul, fibreClass_symm, AddMonoidHom.comp_apply, hy, hx, hz, map_zero]
  · rw [show filling.core = filling.inclH (homologyEquiv.symm (0, 0, 1)) from hcore ▸
      (congrArg TorusManifold.coreClass (Drilling.refl tubes.tail).incl_comp_firstTube :)]
    exact hz

/-- **The value along the fibre**: where base structures are found backwards along fillings, the
exterior of the unknot with a solid torus value has above it a base structure of the piece with
value a unit times `t - 1` along the fibre, centred by `-1` when the product between is. -/
theorem exists_valueAlong_fibreClass (hK : K.Restricts) (bV : K.Base Unknot.piece)
    {c : Unknot.piece.H →+ ℤ} (hc : c (Unknot.narrowTube.pieceMeridian 0) = 1) {b : ℤ} {ε : ℤˣ}
    (hsolid : seriesAction (single 1 1 - 1) (J.valueAlong (K.piece Unknot.piece bV) c) =
      ⇑(single b (ε : ℤ) : AddMonoidAlgebra ℤ ℤ).coeff)
    (hcylinder : ∀ (bW : K.Base Unknot.cylinder) (e : ℤ) (η : ℤˣ),
      J.valueAlong (K.piece Unknot.cylinder bW) (c.comp Unknot.filling.inclH) =
        ⇑(single e (η : ℤ) : AddMonoidAlgebra ℤ ℤ).coeff →
      Z.centre (K.piece Unknot.cylinder bW) (c.comp Unknot.filling.inclH) + 2 * e = 0) :
    ∃ (b₁ : K.Base piece) (e : ℤ) (η : ℤˣ),
      J.valueAlong (K.piece piece b₁) fibreClass =
        ⇑(single e (η : ℤ) * (single 1 1 - 1) : AddMonoidAlgebra ℤ ℤ).coeff ∧
      Z.centre (K.piece piece b₁) fibreClass + 2 * e = -1 := by
  have : PathConnectedSpace Unknot.cylinder.carrier :=
    Unknot.bijective_cylinderMap.2.pathConnectedSpace Unknot.cylinderMap.continuous
  obtain ⟨bW, s, σ, hU⟩ := hK Unknot.filling (Drilling.isStandard_filling _ _) bV
  obtain ⟨b₁, s', σ', hP⟩ := hK filling (Drilling.isStandard_filling _ _) bW
  let g : (geometricSystem K).Filling (K.piece Unknot.cylinder bW) (K.piece Unknot.piece bV) :=
    ⟨Unknot.filling, s, σ, hU⟩
  let f : (geometricSystem K).Filling (K.piece piece b₁) (K.piece Unknot.cylinder bW) :=
    ⟨filling, s', σ', hP⟩
  obtain ⟨hφ, hcircle⟩ := comp_inclH_eq_fibreClass hc
  have hadm : piece.IsAdmissible fibreClass :=
    isAdmissible_of_fibre_ne_zero (by rw [fibreClass_symm]; exact one_ne_zero)
  have hW : Unknot.cylinder.IsAdmissible (c.comp Unknot.filling.inclH) :=
    (Unknot.isAdmissible_cylinder c hc).2
  have hcore : c Unknot.filling.core = 1 := by rw [Unknot.core_filling, hc]
  obtain ⟨e, η, he⟩ := Valuation.exists_valueAlong_eq_single_mul_sub_one f g hφ hadm
    (Or.inl hcore) hsolid (Or.inl hcircle)
  obtain ⟨eW, ηW, heW⟩ := Valuation.exists_valueAlong_eq_single_of_fill g rfl hW
    (Or.inl hcore) hsolid
  refine ⟨b₁, e, η, he, ?_⟩
  have h := Centring.centre_add_eq_neg_one_of_fill (J := J) (Z := Z) f
    (c := c.comp Unknot.filling.inclH) (hφ.symm ▸ hadm) (Or.inl hcircle) heW
    (hcylinder bW eW ηW heW) (b' := e) (ε' := η) (hφ.symm ▸ he)
  exact hφ ▸ h

end Pants

end SeibergWitten.TorsionSide

end
