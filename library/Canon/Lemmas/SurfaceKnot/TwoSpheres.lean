/-
Two unit spheres moved towards each other along the vertical axis.
-/
import Canon.Lemmas.SurfaceKnot.ThreeSpheres
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Two round spheres, one of them sliding

The unit sphere about `z • e₂` at height `0` and the unit sphere about `e₂` at height `1` form a
surface-knot.  Its projection is generic unless the spheres touch.  Sliding the lower sphere is
done by shears of `ℝ⁴`, and when it touches the upper one from below at the origin the projection
is, in coordinates, a plane meeting a paraboloid.

## Main results

* `SurfaceKnot.TwoSpheres.isGenericOver_pair`: general position of the projection.
* `SurfaceKnot.TwoSpheres.shadow_lowerCap`, `SurfaceKnot.TwoSpheres.shadow_upperCap`: the
  projection near the point of contact.
-/

noncomputable section

namespace SurfaceKnot

namespace TwoSpheres

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Manifold Module Filter
open ThreeSpheres (S dIncl placed placed_apply offSphere sumOrientation)

attribute [local instance] fact_finrank_euclideanSpace_succ

/-! ### The surface-knot -/

/-- Two spheres. -/
abbrev Two : Type := S ⊕ S

/-- The point of the unit sphere under a point of the two spheres. -/
def pt : Two → S := Sum.elim id id

/-- The centres of the two spheres. -/
def centre (z : ℝ) : Two → EuclideanSpace ℝ (Fin 3)
  | .inl _ => z • EuclideanSpace.single 2 1
  | .inr _ => EuclideanSpace.single 2 1

/-- The two spheres, the lower one about `z • e₂` and the upper one about `e₂`. -/
def pair (z : ℝ) : SurfaceKnot Two where
  orientation := sumOrientation (sphereOrientation 2) (sphereOrientation 2)
  toFun := Sum.elim (fun a => placed (z • EuclideanSpace.single 2 1) 0 a)
    (fun a => placed (EuclideanSpace.single 2 1) 1 a)
  contMDiff := (offSphere _ _).contMDiff.sumElim (offSphere _ _).contMDiff
  injective := by
    have hl : ∀ c h p, (placed c h p) 3 = h := fun c h p => by rw [placed_apply]; rfl
    rintro (a | a) (b | b) e
    all_goals
      have e3 := congrArg (fun w : EuclideanSpace ℝ (Fin 4) => w 3) e
      simp only [Sum.elim_inl, Sum.elim_inr, hl] at e3
    any_goals norm_num at e3
    · exact congrArg Sum.inl ((offSphere _ _).injective e)
    · exact congrArg Sum.inr ((offSphere _ _).injective e)
  mfderiv_injective := by
    have h0 := (offSphere (z • EuclideanSpace.single 2 1) 0).contMDiff
    have h1 := (offSphere (EuclideanSpace.single 2 1) 1).contMDiff
    have d := (h0.sumElim h1).mdifferentiable (by simp)
    have dl : ∀ b : S, MDifferentiableAt (𝓡 2) (𝓡 2) (Sum.inl : S → Two) b :=
      (ContMDiff.inl (n := ∞)).mdifferentiable (by simp)
    have dr : ∀ b : S, MDifferentiableAt (𝓡 2) (𝓡 2) (Sum.inr : S → Two) b :=
      (ContMDiff.inr (n := ∞)).mdifferentiable (by simp)
    rintro (a | a)
    · have e := mfderiv_comp (I := 𝓡 2) a (d (Sum.inl a)) (dl a)
      rw [mfderiv_sumInl (p := (Sum.inl a : Two))] at e
      exact fun u w huw => (offSphere _ _).mfderiv_injective a
        (((DFunLike.congr_fun e u).trans huw).trans (DFunLike.congr_fun e w).symm)
    · have e := mfderiv_comp (I := 𝓡 2) a (d (Sum.inr a)) (dr a)
      rw [mfderiv_sumInr] at e
      exact fun u w huw => (offSphere _ _).mfderiv_injective a
        (((DFunLike.congr_fun e u).trans huw).trans (DFunLike.congr_fun e w).symm)

/-- A surface-knot with the orientation and the map of two spheres is that pair of spheres. -/
theorem eq_pair {L : SurfaceKnot Two} {z : ℝ} (ho : L.orientation = (pair z).orientation)
    (hf : L.toFun = (pair z).toFun) : L = pair z := by
  obtain ⟨o, f, _, _, _⟩ := L
  change o = _ at ho
  change f = _ at hf
  subst ho hf
  rfl

/-- The projection of the two spheres. -/
theorem shadow_pair (z : ℝ) (a : Two) : (pair z).shadow a = centre z a + (pt a).1 := by
  rw [shadow, show ∀ p : EuclideanSpace ℝ (Fin 4), projection p = !₂[p 0, p 1, p 2] from
    fun p => by ext i; fin_cases i <;> rfl]
  rcases a with a | a <;> ext i <;> fin_cases i <;> simp [pair, placed_apply, centre, pt]

/-- The differential of the projection of the two spheres. -/
theorem shadowDeriv_pair (z : ℝ) (a : Two) (v : EuclideanSpace ℝ (Fin 2)) :
    (pair z).shadowDeriv a v = dIncl (pt a) v := by
  have key : ∀ (c : EuclideanSpace ℝ (Fin 3)) (x : S) (w : EuclideanSpace ℝ (Fin 2)),
      w = extChartAt (𝓡 2) x x →
      fderiv ℝ (fun y => c + ((extChartAt (𝓡 2) x).symm y).1) w v = dIncl x v := by
    rintro c x w rfl
    rw [fderiv_const_add, show dIncl x = mvfderiv (𝓡 2) Subtype.val x from rfl,
      (mdifferentiableAt_coe_sphere (n := 2) x).mvfderiv]
    simp [writtenInExtChartAt, chartAt_self_eq, fderivWithin_univ, Function.comp_def]
  rcases a with a | a
  · have e : (pair z).localShadow (Sum.inl a) = fun y =>
        centre z (Sum.inl a) + ((extChartAt (𝓡 2) a).symm y).1 := funext fun y => by
      show (pair z).shadow _ = _
      rw [ThreeSpheres.extChartAt_symm_inl, shadow_pair]
      rfl
    rw [shadowDeriv, e]
    exact key _ _ _ (ThreeSpheres.extChartAt_inl a a)
  · have e : (pair z).localShadow (Sum.inr a) = fun y =>
        centre z (Sum.inr a) + ((extChartAt (𝓡 2) a).symm y).1 := funext fun y => by
      show (pair z).shadow _ = _
      rw [ThreeSpheres.extChartAt_symm_inr, shadow_pair]
      rfl
    rw [shadowDeriv, e]
    exact key _ _ _ (ThreeSpheres.extChartAt_inr a a)

/-- The projection of the two spheres is an immersion. -/
theorem injective_shadowDeriv_pair (z : ℝ) (a : Two) :
    Function.Injective ((pair z).shadowDeriv a) := fun u v h => by
  rw [shadowDeriv_pair, shadowDeriv_pair] at h
  exact injective_mvfderiv_subtypeVal_sphere (pt a) h

/-- The normal at a point of the two spheres is a multiple, not zero, of the point. -/
theorem exists_normal_pair (z : ℝ) (a : Two) :
    ∃ l : ℝ, l ≠ 0 ∧ (pair z).normal a = l • (pt a).1 := by
  set w := (pair z).normal a with hw
  have hdot : ∀ v, ⟪w, dIncl (pt a) v⟫ = 0 := by
    intro v
    have hv : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
      ext i; fin_cases i <;> simp
    rw [hv, map_add, map_smul, map_smul, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, hw, normal, shadowDeriv_pair, shadowDeriv_pair,
      real_inner_smul_left, real_inner_smul_left]
    generalize dIncl (pt a) (EuclideanSpace.single 0 1) = p
    generalize dIncl (pt a) (EuclideanSpace.single 1 1) = q
    split_ifs <;> simp [PiLp.inner_apply, Fin.sum_univ_three, cross_apply] <;> ring
  have hmem : w ∈ (ℝ ∙ (pt a).1) := by
    rw [← Submodule.orthogonal_orthogonal (ℝ ∙ (pt a).1), Submodule.mem_orthogonal]
    intro u hu
    rw [← range_mvfderiv_subtypeVal (n := 2) (pt a)] at hu
    obtain ⟨v, rfl⟩ := hu
    rw [real_inner_comm]
    exact hdot v
  obtain ⟨l, hl⟩ := Submodule.mem_span_singleton.1 hmem
  refine ⟨l, fun h0 => ?_, hl.symm⟩
  rw [h0, zero_smul] at hl
  have e : w = 0 := hl.symm
  rw [hw, normal, smul_eq_zero, EmbeddingLike.map_eq_zero_iff] at e
  replace e := e.resolve_left (by split_ifs <;> norm_num)
  refine (crossProduct_ne_zero_iff_linearIndependent.2 ?_) e
  refine LinearIndependent.pair_iff.2 fun r t hrt => ?_
  have h1 : r • EuclideanSpace.single 0 (1 : ℝ) + t • EuclideanSpace.single 1 (1 : ℝ) =
      (0 : EuclideanSpace ℝ (Fin 2)) := injective_shadowDeriv_pair z a <| by
    rw [map_add, map_smul, map_smul, map_zero]
    ext i
    exact congrFun hrt i
  have h' := fun i => congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z i) h1
  exact ⟨by simpa using h' 0, by simpa using h' 1⟩

/-- The two spheres meet each point of three-space at most once each. -/
theorem isLeft_ne (z : ℝ) {a b : Two} (h : (pair z).shadow a = (pair z).shadow b) (hab : a ≠ b) :
    a.isLeft ≠ b.isLeft := by
  rw [shadow_pair, shadow_pair] at h
  rcases a with a | a <;> rcases b with b | b
  · exact absurd (congrArg Sum.inl (Subtype.ext (add_left_cancel h))) hab
  · simp
  · simp
  · exact absurd (congrArg Sum.inr (Subtype.ext (add_left_cancel h))) hab

/-- The projection of the two spheres is in general position over a point, unless this is the
point of contact. -/
theorem isGenericOver_pair {z : ℝ} (h3 : z < 1) {y : EuclideanSpace ℝ (Fin 3)}
    (hy : z ≠ -1 ∨ y ≠ 0) : (pair z).IsGenericOver y where
  immersed_or_umbrella a _ := .inl (injective_shadowDeriv_pair z a)
  branch_alone a _ _ _ h := absurd (injective_shadowDeriv_pair z a) h
  double a b hab ha hb := by
    have key : ∀ p q : S, (pair z).shadow (.inl p) = y → (pair z).shadow (.inr q) = y →
        LinearIndependent ℝ ![p.1, q.1] := by
      intro p q hp hq
      rw [shadow_pair] at hp hq
      have hd : p.1 - q.1 = (1 - z) • EuclideanSpace.single 2 1 := by
        have e := hp.trans hq.symm
        simp only [centre, pt, Sum.elim_inl, Sum.elim_inr, id_eq] at e
        rw [sub_smul, one_smul, sub_eq_sub_iff_add_eq_add, add_comm, e]
      rw [linearIndependent_fin2]
      refine ⟨fun e => ?_, fun r e => ?_⟩
      · have := norm_eq_of_mem_sphere q
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at e
        simp [e] at this
      · simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at e
        have hr : |r| = 1 := by
          have := congrArg norm e
          rwa [norm_smul, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, mul_one,
            Real.norm_eq_abs] at this
        rw [← e] at hd
        rcases (abs_eq one_pos.le).1 hr with rfl | rfl
        · rw [one_smul, sub_self] at hd
          have := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 2) hd
          simp at this
          linarith
        · have hn := congrArg norm hd
          rw [show (-1 : ℝ) • q.1 - q.1 = (-2 : ℝ) • q.1 by module, norm_smul, norm_smul,
            norm_eq_of_mem_sphere, PiLp.norm_single] at hn
          simp only [Real.norm_eq_abs, abs_one, mul_one] at hn
          rw [abs_of_pos (by linarith : (0 : ℝ) < 1 - z)] at hn
          norm_num at hn
          have hz : z = -1 := by linarith
          refine (hy.resolve_left (not_not.2 hz)) ?_
          have hq1 : q.1 = -EuclideanSpace.single 2 1 := by
            subst hz
            have h2 : (-2 : ℝ) • q.1 = (2 : ℝ) • EuclideanSpace.single 2 1 := by
              rw [show (-2 : ℝ) • q.1 = (-1 : ℝ) • q.1 - q.1 by module, hd]
              norm_num
            calc q.1 = (-1 / 2 : ℝ) • ((-2 : ℝ) • q.1) := by module
              _ = (-1 / 2 : ℝ) • ((2 : ℝ) • EuclideanSpace.single 2 1) := by rw [h2]
              _ = -EuclideanSpace.single 2 1 := by module
          rw [← hq]
          simp [centre, pt, hq1]
    have hne := isLeft_ne z (ha.trans hb.symm) hab
    obtain ⟨l, hl, hla⟩ := exists_normal_pair z a
    obtain ⟨m, hm, hmb⟩ := exists_normal_pair z b
    have hind : LinearIndependent ℝ ![(pt a).1, (pt b).1] := by
      rcases a with a | a <;> rcases b with b | b
      · simp at hne
      · exact key a b ha hb
      · exact LinearIndependent.pair_symm_iff.1 (key b a hb ha)
      · simp at hne
    rw [hla, hmb, LinearIndependent.pair_iff]
    intro r t e
    rw [smul_smul, smul_smul] at e
    obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 hind _ _ e
    exact ⟨(mul_eq_zero.1 h1).resolve_right hl, (mul_eq_zero.1 h2).resolve_right hm⟩
  triple a b c hab hbc hac ha hb hc := by
    have h1 := isLeft_ne z (ha.trans hb.symm) hab
    have h2 := isLeft_ne z (hb.trans hc.symm) hbc
    have h3 := isLeft_ne z (ha.trans hc.symm) hac
    revert h1 h2 h3
    cases a.isLeft <;> cases b.isLeft <;> cases c.isLeft <;> simp
  no_quadruple p hp h := by
    have h1 := isLeft_ne z ((h 0).trans (h 1).symm) (hp.ne (by decide))
    have h2 := isLeft_ne z ((h 1).trans (h 2).symm) (hp.ne (by decide))
    have h3 := isLeft_ne z ((h 0).trans (h 2).symm) (hp.ne (by decide))
    revert h1 h2 h3
    cases (p 0).isLeft <;> cases (p 1).isLeft <;> cases (p 2).isLeft <;> simp

/-- The projection of two spheres that do not touch is generic. -/
theorem hasGenericProjection_pair {z : ℝ} (h3 : z < 1) (h : z ≠ -1) :
    (pair z).HasGenericProjection := fun _ => isGenericOver_pair h3 (.inl h)

/-! ### Sliding the lower sphere -/

/-- The shear of `ℝ⁴` that lifts the hyperplane of height `h` by `(1 - h) r`. -/
def shear (r : ℝ) : EuclideanSpace ℝ (Fin 4) ≃ₘ⟮𝓡 4, 𝓡 4⟯ EuclideanSpace ℝ (Fin 4) where
  toFun x := x + (r * (1 - x 3)) • EuclideanSpace.single 2 1
  invFun x := x - (r * (1 - x 3)) • EuclideanSpace.single 2 1
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  contMDiff_toFun := by
    have : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 4) =>
        x + (r * (1 - x 3)) • EuclideanSpace.single (2 : Fin 4) (1 : ℝ) := by fun_prop
    exact this.contMDiff
  contMDiff_invFun := by
    have : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 4) =>
        x - (r * (1 - x 3)) • EuclideanSpace.single (2 : Fin 4) (1 : ℝ) := by fun_prop
    exact this.contMDiff

/-- The shear, written out. -/
theorem shear_apply (r : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    shear r x = x + (r * (1 - x 3)) • EuclideanSpace.single 2 1 := rfl

/-- The shear by nothing is the identity. -/
theorem shear_zero : shear 0 = Diffeomorph.refl (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞ :=
  Diffeomorph.ext fun x => by simp [shear_apply]

/-- Shears depend smoothly on their parameter. -/
theorem contDiff_shear {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 4) => shear (f p.1) p.2 := by
  simp only [shear_apply]
  fun_prop

/-- A shear slides the lower sphere and fixes the upper one. -/
theorem shear_comp_pair (r z : ℝ) : shear r ∘ (pair z).toFun = (pair (z + r)).toFun := by
  funext a
  rcases a with a | a <;> ext i <;> fin_cases i <;>
    simp [shear_apply, pair, placed_apply]
  ring

/-! ### The two caps at the point of contact -/

/-- A point of the unit sphere near `σ • e₂`, from stereographic coordinates. -/
def chartPoint (σ : ℝ) (hσ : σ ^ 2 = 1) (q : EuclideanSpace ℝ (Fin 2)) : S :=
  ⟨(1 + (q 0 ^ 2 + q 1 ^ 2) / 4)⁻¹ • !₂[q 0, q 1, σ * (1 - (q 0 ^ 2 + q 1 ^ 2) / 4)], by
    have hpos : 0 < 1 + (q 0 ^ 2 + q 1 ^ 2) / 4 := by positivity
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one,
      Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    field_simp
    linear_combination (4 - (q 0 ^ 2 + q 1 ^ 2)) ^ 2 * hσ⟩

/-- The coordinates of the plane that turn the sphere near a pole into the graph of a quadratic
function. -/
def stretch (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (√(1 - (p 0 ^ 2 + p 1 ^ 2) / 4))⁻¹ • p

/-- Stereographic coordinates are smooth. -/
theorem contMDiff_chartPoint (σ : ℝ) (hσ : σ ^ 2 = 1) :
    ContMDiff (𝓡 2) (𝓡 2) ∞ (chartPoint σ hσ) := by
  refine ContMDiff.codRestrict_sphere (n := 2) ?_ _
  refine ContDiff.contMDiff ?_
  have hden : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 2) => 1 + (q 0 ^ 2 + q 1 ^ 2) / 4 := by
    fun_prop
  refine (hden.inv fun q => ?_).smul ?_
  · positivity
  · refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;> simp <;> fun_prop

/-- The stretched coordinates are smooth near the origin. -/
theorem contDiffAt_stretch : ContDiffAt ℝ ∞ stretch 0 := by
  refine ContDiffAt.smul (ContDiffAt.inv (ContDiffAt.sqrt ?_ (by simp)) (by simp)) contDiffAt_id
  fun_prop

/-- Near the origin, the stretched point of the sphere lies over `√(1 - |p|²/4) • p`, at the
height `σ (1 - |p|²/2)`. -/
theorem chartPoint_stretch (σ : ℝ) (hσ : σ ^ 2 = 1) :
    ∀ᶠ p in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), (chartPoint σ hσ (stretch p)).1 =
      !₂[√(1 - (p 0 ^ 2 + p 1 ^ 2) / 4) * p 0, √(1 - (p 0 ^ 2 + p 1 ^ 2) / 4) * p 1,
        σ * (1 - (p 0 ^ 2 + p 1 ^ 2) / 2)] := by
  have ho : IsOpen {p : EuclideanSpace ℝ (Fin 2) | 0 < 1 - (p 0 ^ 2 + p 1 ^ 2) / 4} :=
    isOpen_lt continuous_const (by fun_prop)
  filter_upwards [ho.mem_nhds (show (0 : EuclideanSpace ℝ (Fin 2)) ∈ _ by simp)] with p hp
  have hpos : 0 < √(1 - (p 0 ^ 2 + p 1 ^ 2) / 4) := Real.sqrt_pos.2 hp
  have hs := Real.sq_sqrt hp.le
  simp only [chartPoint, stretch, PiLp.smul_apply, smul_eq_mul]
  set c := √(1 - (p 0 ^ 2 + p 1 ^ 2) / 4)
  have hk : (1 + ((c⁻¹ * p 0) ^ 2 + (c⁻¹ * p 1) ^ 2) / 4)⁻¹ = c ^ 2 := by
    refine inv_eq_of_mul_eq_one_left ?_
    field_simp
    linear_combination 4 * hs
  rw [hk]
  have e0 : c ^ 2 * (c⁻¹ * p 0) = c * p 0 := by field_simp
  have e1 : c ^ 2 * (c⁻¹ * p 1) = c * p 1 := by field_simp
  have e2 : c ^ 2 * (σ * (1 - ((c⁻¹ * p 0) ^ 2 + (c⁻¹ * p 1) ^ 2) / 4)) =
      σ * (1 - (p 0 ^ 2 + p 1 ^ 2) / 2) := by
    field_simp
    linear_combination 8 * σ * hs
  ext i
  fin_cases i
  · simpa using e0
  · simpa using e1
  · simpa using e2

/-- The cap of the lower sphere about its highest point. -/
def lowerCap (sp : ℝ × EuclideanSpace ℝ (Fin 2)) : Two :=
  .inl (chartPoint 1 (by norm_num) (stretch sp.2))

/-- The cap of the upper sphere about its lowest point. -/
def upperCap (sp : ℝ × EuclideanSpace ℝ (Fin 2)) : Two :=
  .inr (chartPoint (-1) (by norm_num) (stretch sp.2))

/-- The lower cap is smooth at the point of contact. -/
theorem contMDiffAt_lowerCap (s : ℝ) :
    ContMDiffAt (𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2))) (𝓡 2) ∞ lowerCap (s, 0) :=
  ContMDiff.inl.contMDiffAt.comp _ ((contMDiff_chartPoint _ _).contMDiffAt.comp _
    (contDiffAt_stretch.comp (s, (0 : EuclideanSpace ℝ (Fin 2))) contDiffAt_snd).contMDiffAt)

/-- The upper cap is smooth at the point of contact. -/
theorem contMDiffAt_upperCap (s : ℝ) :
    ContMDiffAt (𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2))) (𝓡 2) ∞ upperCap (s, 0) :=
  ContMDiff.inr.contMDiffAt.comp _ ((contMDiff_chartPoint _ _).contMDiffAt.comp _
    (contDiffAt_stretch.comp (s, (0 : EuclideanSpace ℝ (Fin 2))) contDiffAt_snd).contMDiffAt)

/-- The change of coordinates of three-space at the point of contact, for the lower sphere about
`z • e₂`. -/
def contactChart (z : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[√(1 - (v 0 ^ 2 + v 1 ^ 2) / 4) * v 0, √(1 - (v 0 ^ 2 + v 1 ^ 2) / 4) * v 1,
    v 2 + (z + 1) - (v 0 ^ 2 + v 1 ^ 2) / 2]

/-- The change of coordinates takes the origin to the origin when the spheres touch. -/
theorem contactChart_zero : contactChart (-1) 0 = 0 := by
  ext i; fin_cases i <;> simp [contactChart]

/-- The change of coordinates is smooth, also in the position of the sphere. -/
theorem contDiffAt_contactChart {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (s : ℝ) :
    ContDiffAt ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => contactChart (g q.1) q.2) (s, 0) := by
  refine contDiffAt_euclidean.2 fun i => ?_
  have hs : ContDiffAt ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 3) =>
      √(1 - (q.2 0 ^ 2 + q.2 1 ^ 2) / 4)) (s, 0) :=
    ContDiffAt.sqrt (by fun_prop) (by simp)
  fin_cases i <;> simp only [contactChart] <;> simp
  · exact hs.mul (by fun_prop)
  · exact hs.mul (by fun_prop)
  · fun_prop

/-- The change of coordinates has the identity as derivative at the origin. -/
theorem hasFDerivAt_contactChart (z : ℝ) :
    HasFDerivAt (contactChart z) (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) 0 := by
  have hc : DifferentiableAt ℝ (fun v : EuclideanSpace ℝ (Fin 3) =>
      √(1 - (v 0 ^ 2 + v 1 ^ 2) / 4)) 0 :=
    DifferentiableAt.sqrt (by fun_prop) (by simp)
  have hp : ∀ i : Fin 3, HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) => v i)
      (EuclideanSpace.proj (𝕜 := ℝ) i) 0 := fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  refine (hasFDerivWithinAt_univ (𝕜 := ℝ)).1 (hasFDerivWithinAt_euclidean.2 fun i => ?_)
  rw [hasFDerivWithinAt_univ, ContinuousLinearMap.comp_id]
  fin_cases i
  · show HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) =>
      √(1 - (v 0 ^ 2 + v 1 ^ 2) / 4) * v 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) 0
    simpa using hc.hasFDerivAt.fun_mul (hp 0)
  · show HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) =>
      √(1 - (v 0 ^ 2 + v 1 ^ 2) / 4) * v 1) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) 0
    simpa using hc.hasFDerivAt.fun_mul (hp 1)
  · show HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) =>
      v 2 + (z + 1) - (v 0 ^ 2 + v 1 ^ 2) / 2) (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) 0
    have h := ((hp 2).add_const (z + 1)).fun_sub
      ((((hp 0).fun_mul (hp 0)).fun_add ((hp 1).fun_mul (hp 1))).const_mul (1 / 2 : ℝ))
    simpa [div_eq_inv_mul, ← pow_two] using h

/-- The differential of the change of coordinates at the origin is bijective. -/
theorem bijective_fderiv_contactChart (z : ℝ) :
    Function.Bijective (fderiv ℝ (contactChart z) 0) := by
  rw [(hasFDerivAt_contactChart z).fderiv]
  exact Function.bijective_id

/-- The projection of the lower cap is a plane in the coordinates at the point of contact. -/
theorem shadow_lowerCap :
    ∀ᶠ p in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), ∀ z s,
      (pair z).shadow (lowerCap (s, p)) = contactChart z !₂[p 0, p 1, 0] := by
  filter_upwards [chartPoint_stretch 1 (by norm_num)] with p hp z s
  rw [shadow_pair]
  simp only [lowerCap, centre, pt, Sum.elim_inl, id_eq, hp]
  ext i; fin_cases i <;> simp [contactChart]
  ring

/-- The projection of the upper cap is a paraboloid in the coordinates at the point of contact. -/
theorem shadow_upperCap :
    ∀ᶠ p in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), ∀ z s,
      (pair z).shadow (upperCap (s, p)) =
        contactChart z !₂[p 0, p 1, p 0 ^ 2 + p 1 ^ 2 + -(z + 1)] := by
  filter_upwards [chartPoint_stretch (-1) (by norm_num)] with p hp z s
  rw [shadow_pair]
  simp only [upperCap, centre, pt, Sum.elim_inr, id_eq, hp]
  ext i; fin_cases i <;> simp [contactChart]
  ring

/-- A map of the plane into the two spheres whose projection, followed by the two horizontal
coordinates, has the identity as derivative at the origin has bijective differential there. -/
theorem bijective_mfderiv_cap (φ : EuclideanSpace ℝ (Fin 2) → Two)
    (hφ : MDifferentiableAt (𝓡 2) (𝓡 2) φ 0)
    (h : ∀ᶠ p in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)),
      ((pair (-1)).shadow (φ p)) 0 = √(1 - (p 0 ^ 2 + p 1 ^ 2) / 4) * p 0 ∧
      ((pair (-1)).shadow (φ p)) 1 = √(1 - (p 0 ^ 2 + p 1 ^ 2) / 4) * p 1) :
    Function.Bijective (mfderiv (𝓡 2) (𝓡 2) φ 0) := by
  let L : Two → EuclideanSpace ℝ (Fin 2) := fun a =>
    !₂[((pair (-1)).shadow a) 0, ((pair (-1)).shadow a) 1]
  have hL : MDifferentiableAt (𝓡 2) (𝓡 2) L (φ 0) := by
    have e : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 4) =>
        (!₂[x 0, x 1] : EuclideanSpace ℝ (Fin 2)) := by
      refine contDiff_euclidean.2 fun i => ?_
      fin_cases i <;> simp <;> fun_prop
    exact ((e.contMDiff.comp (pair (-1)).contMDiff).mdifferentiable (by simp)).mdifferentiableAt
  have hid : HasFDerivAt (L ∘ φ) (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) 0 := by
    have hc : DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin 2) =>
        √(1 - (p 0 ^ 2 + p 1 ^ 2) / 4)) 0 :=
      DifferentiableAt.sqrt (by fun_prop) (by simp)
    have h' := hc.hasFDerivAt.smul (hasFDerivAt_id (𝕜 := ℝ) (0 : EuclideanSpace ℝ (Fin 2)))
    simp at h'
    refine h'.congr_of_eventuallyEq ?_
    filter_upwards [h] with p hp
    ext i; fin_cases i <;> simp [L, hp.1, hp.2]
  have e := mfderiv_comp (0 : EuclideanSpace ℝ (Fin 2)) hL hφ
  rw [mfderiv_eq_fderiv, hid.fderiv] at e
  have hinj : Function.Injective (mfderiv (𝓡 2) (𝓡 2) φ 0) := fun u w huw =>
    (DFunLike.congr_fun e u).trans ((congrArg _ huw).trans (DFunLike.congr_fun e w).symm)
  have hsurj : ∀ A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      Function.Injective A → Function.Surjective A := fun A hA =>
    (LinearMap.injective_iff_surjective (f := A.toLinearMap)).1 hA
  exact ⟨hinj, hsurj _ hinj⟩

/-- Two spheres touch over the origin in one point each. -/
theorem shadow_pair_eq_zero_iff (b : Two) :
    (pair (-1)).shadow b = 0 ↔ b = lowerCap (1 / 2, 0) ∨ b = upperCap (1 / 2, 0) := by
  have hl := (chartPoint_stretch 1 (by norm_num)).self_of_nhds
  have hu := (chartPoint_stretch (-1) (by norm_num)).self_of_nhds
  rw [shadow_pair]
  constructor
  · intro h
    rcases b with b | b
    · refine .inl (congrArg Sum.inl (Subtype.ext ?_))
      rw [hl]
      simp only [centre, pt, Sum.elim_inl, id_eq] at h
      rw [eq_neg_of_add_eq_zero_right h]
      ext i; fin_cases i <;> simp
    · refine .inr (congrArg Sum.inr (Subtype.ext ?_))
      rw [hu]
      simp only [centre, pt, Sum.elim_inr, id_eq] at h
      rw [eq_neg_of_add_eq_zero_right h]
      ext i; fin_cases i <;> simp
  · rintro (rfl | rfl) <;> simp only [lowerCap, upperCap, centre, pt, Sum.elim_inl, Sum.elim_inr,
      id_eq, hl, hu] <;> ext i <;> fin_cases i <;> simp

/-- A sphere sliding past the moment of contact with the other one: at that moment one point of
each sphere lies over the origin, and near these the projection is, after changes of the time and
of the coordinates that are regular there, a plane and a paraboloid moved vertically. -/
theorem exists_contact {z : ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (h1 : z + f (1 / 2) = -1)
    (h2 : deriv f (1 / 2) ≠ 0) :
    ∃ (a : Fin 2 → Two) (τ : ℝ → ℝ) (φ : Fin 2 → ℝ × EuclideanSpace ℝ (Fin 2) → Two)
      (Φ : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      Function.Injective a ∧ (∀ b, (pair (z + f (1 / 2))).shadow b = 0 ↔ ∃ i, a i = b) ∧
      τ (1 / 2) = 0 ∧ ContDiffAt ℝ ∞ τ (1 / 2) ∧ deriv τ (1 / 2) ≠ 0 ∧
      Φ (1 / 2, 0) = 0 ∧ ContDiffAt ℝ ∞ Φ (1 / 2, 0) ∧
      Function.Bijective (fderiv ℝ (fun q => Φ (1 / 2, q)) 0) ∧
      ∀ i, φ i (1 / 2, 0) = a i ∧
        ContMDiffAt (𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2))) (𝓡 2) ∞ (φ i) (1 / 2, 0) ∧
        Function.Bijective (mfderiv (𝓡 2) (𝓡 2) (fun p => φ i (1 / 2, p)) 0) ∧
        ∀ᶠ sp in 𝓝 ((1 / 2 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))),
          (pair (z + f sp.1)).shadow (φ i sp) =
            Φ (sp.1, (![fun (_ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) =>
                (!₂[p 0, p 1, 0] : EuclideanSpace ℝ (Fin 3)),
              fun t p => !₂[p 0, p 1, p 0 ^ 2 + p 1 ^ 2 + t]] : Fin 2 → _) i (τ sp.1) sp.2) := by
  let φ : Fin 2 → ℝ × EuclideanSpace ℝ (Fin 2) → Two := ![lowerCap, upperCap]
  refine ⟨fun i => φ i (1 / 2, 0), fun s => -(z + f s + 1), φ,
    fun q => contactChart (z + f q.1) q.2, ?_, fun b => ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun i => ?_⟩
  · simp [Function.Injective, Fin.forall_fin_two, φ, lowerCap, upperCap]
  · simp only [h1, shadow_pair_eq_zero_iff]
    rw [Fin.exists_fin_two]
    simp [φ, eq_comm]
  · simp only [h1]; norm_num
  · exact ((contDiffAt_const.add hf.contDiffAt).add contDiffAt_const).neg
  · simpa [deriv.neg'] using h2
  · simp only [h1]; exact contactChart_zero
  · exact contDiffAt_contactChart (contDiff_const.add hf) _
  · simp only [h1]; exact bijective_fderiv_contactChart _
  · have hin : ContMDiffAt (𝓡 2) (𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2))) ∞
        (fun p : EuclideanSpace ℝ (Fin 2) => ((1 / 2 : ℝ), p)) 0 :=
      (contDiffAt_const.prodMk contDiffAt_id).contMDiffAt
    have hev : Tendsto (fun sp : ℝ × EuclideanSpace ℝ (Fin 2) => sp.2)
        (𝓝 ((1 / 2 : ℝ), (0 : EuclideanSpace ℝ (Fin 2)))) (𝓝 0) :=
      continuous_snd.tendsto _
    fin_cases i
    · refine ⟨rfl, contMDiffAt_lowerCap _, bijective_mfderiv_cap _
        (((contMDiffAt_lowerCap _).comp 0 hin).mdifferentiableAt (by simp)) ?_, ?_⟩
      · filter_upwards [shadow_lowerCap] with p hp
        simp [φ, hp (-1), contactChart]
      · filter_upwards [hev.eventually shadow_lowerCap] with sp hp
        exact hp (z + f sp.1) sp.1
    · refine ⟨rfl, contMDiffAt_upperCap _, bijective_mfderiv_cap _
        (((contMDiffAt_upperCap _).comp 0 hin).mdifferentiableAt (by simp)) ?_, ?_⟩
      · filter_upwards [shadow_upperCap] with p hp
        simp [φ, hp (-1), contactChart]
      · filter_upwards [hev.eventually shadow_upperCap] with sp hp
        exact hp (z + f sp.1) sp.1

end TwoSpheres

end SurfaceKnot

end
