/-
Four-space with a singular plane.
-/
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Tactic
import Canon.Lemmas.InstantonFloer.Webs.FlatModel

/-!
# A singular plane in four-space

The chart `(x, z) ↦ (x, z²)` presents four-space as a bifold whose singular set is a plane; the
local group turns `z` by a half turn, and the flat metric of the chart is a metric of the bifold.
-/

noncomputable section

namespace FarTopology.Excision

open scoped Manifold ContDiff Matrix Topology
open Set Filter

namespace PlaneModel

open InstantonWeb InstantonWeb.FlatModel

/-- The singular plane. -/
abbrev plane : Set (Coord 4) := {p | p 2 = 0 ∧ p 3 = 0}

/-- A point of four-space. -/
def pt (a b c d : ℝ) : Coord 4 := WithLp.toLp 2 ![a, b, c, d]

@[simp] theorem pt_0 (a b c d : ℝ) : pt a b c d 0 = a := rfl
@[simp] theorem pt_1 (a b c d : ℝ) : pt a b c d 1 = b := rfl
@[simp] theorem pt_2 (a b c d : ℝ) : pt a b c d 2 = c := rfl
@[simp] theorem pt_3 (a b c d : ℝ) : pt a b c d 3 = d := rfl

/-- Four-space as a plane times the complex plane. -/
def toPlane : Coord 4 ≃ₜ (ℝ × ℝ) × ℂ where
  toFun x := ((x 0, x 1), Complex.equivRealProdCLM.symm (x 2, x 3))
  invFun p := pt p.1.1 p.1.2 p.2.re p.2.im
  left_inv x := coord_ext fun k => by
    fin_cases k <;> simp [Complex.equivRealProdCLM_symm_apply]
  right_inv p := by simp [Complex.equivRealProdCLM_symm_apply]
  continuous_toFun := ((PiLp.continuous_apply 2 _ 0).prodMk (PiLp.continuous_apply 2 _ 1)).prodMk
    (Complex.equivRealProdCLM.symm.continuous.comp
      ((PiLp.continuous_apply 2 _ 2).prodMk (PiLp.continuous_apply 2 _ 3)))
  continuous_invFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
    fin_cases k
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd.comp continuous_fst
    · exact Complex.continuous_re.comp continuous_snd
    · exact Complex.continuous_im.comp continuous_snd

/-- The branched double covering. -/
def square (x : Coord 4) : Coord 4 :=
  pt (x 0) (x 1) (x 2 ^ 2 - x 3 ^ 2) (2 * x 2 * x 3)

theorem square_eq : square = toPlane.symm ∘ Prod.map id (· ^ 2) ∘ toPlane := by
  funext x
  refine coord_ext fun k => ?_
  fin_cases k <;>
    simp [square, toPlane, Complex.equivRealProdCLM_symm_apply, pow_two]
  ring

/-- The half turn about the plane. -/
def turn : Fin 4 → ℤˣ := ![1, 1, -1, -1]

theorem mem_signGroup_iff {s : Fin 4 → ℤˣ} :
    s ∈ signGroup ({2, 3} : Finset (Fin 4)) ↔ s = 1 ∨ s = turn := by
  simp only [signGroup, mem_ofPred_eq, turn]
  revert s
  decide

theorem square_eq_iff (x y : Coord 4) :
    square x = square y ↔ y = x ∨ y = signAct turn x := by
  constructor
  · intro h
    rw [square_eq] at h
    have h' := Prod.ext_iff.1 (toPlane.symm.injective h)
    have h1 : (x 0, x 1) = (y 0, y 1) := h'.1
    simp only [Prod.mk.injEq] at h1
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (h'.2 : (toPlane x).2 ^ 2 = (toPlane y).2 ^ 2) with e | e
    · exact Or.inl (toPlane.injective (Prod.ext h'.1 e)).symm
    · have e1 := congrArg Complex.re e
      have e2 := congrArg Complex.im e
      simp [Complex.equivRealProdCLM_symm_apply] at e1 e2
      refine Or.inr (coord_ext fun k => ?_)
      fin_cases k <;> simp [turn] <;> linarith [h1.1, h1.2]
  · rintro (rfl | rfl)
    · rfl
    · exact coord_ext fun k => by fin_cases k <;> simp [square, turn]

theorem isFree_iff (x : Coord 4) : IsFree ({2, 3} : Finset (Fin 4)) x ↔ ¬ (x 2 = 0 ∧ x 3 = 0) := by
  constructor
  · rintro h ⟨h2, h3⟩
    have e := h turn (mem_signGroup_iff.2 (Or.inr rfl)) (coord_ext fun k => by
      fin_cases k <;> simp [turn, h2, h3])
    exact absurd (congrFun e 2) (by decide)
  · intro h s hs he
    rcases mem_signGroup_iff.1 hs with rfl | rfl
    · rfl
    · have a := congrArg (fun y : Coord 4 => y 2) he
      have b := congrArg (fun y : Coord 4 => y 3) he
      simp [turn] at a b
      exact absurd ⟨by linarith, by linarith⟩ h

theorem contDiff_square : ContDiff ℝ ∞ square := by
  have c : ∀ k : Fin 4, ContDiff ℝ ∞ fun x : Coord 4 => x k := fun k =>
    contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 4 => ℝ) (i := k)
  refine contDiff_euclidean.2 fun k => ?_
  fin_cases k
  · exact c 0
  · exact c 1
  · exact ((c 2).pow 2).sub ((c 3).pow 2)
  · exact (contDiff_const.mul (c 2)).mul (c 3)

theorem fderiv_square (x v : Coord 4) :
    fderiv ℝ square x v = pt (v 0) (v 1) (2 * x 2 * v 2 - 2 * x 3 * v 3)
      (2 * x 3 * v 2 + 2 * x 2 * v 3) := by
  have c : ∀ k : Fin 4, HasFDerivAt (fun x : Coord 4 => x k)
      (EuclideanSpace.proj k : Coord 4 →L[ℝ] ℝ) x := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt
  have hd := (contDiff_square.differentiable (by simp) x).hasFDerivAt
  have key : ∀ k, fderiv ℝ (fun y => square y k) x v = fderiv ℝ square x v k := fun k =>
    DFunLike.congr_fun (((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp x hd).fderiv) v
  refine coord_ext fun k => ?_
  rw [← key k]
  fin_cases k
  · have e : HasFDerivAt (fun y => square y 0) (EuclideanSpace.proj 0 : Coord 4 →L[ℝ] ℝ) x := c 0
    simp [e.fderiv]
  · have e : HasFDerivAt (fun y => square y 1) (EuclideanSpace.proj 1 : Coord 4 →L[ℝ] ℝ) x := c 1
    simp [e.fderiv]
  · have e : HasFDerivAt (fun y => square y 2) _ x := ((c 2).pow 2).sub ((c 3).pow 2)
    simp [e.fderiv]
  · have e : HasFDerivAt (fun y => square y 3) _ x := ((c 2).const_mul 2).mul (c 3)
    simp [e.fderiv]
    ring

/-- Four-space with a singular plane. -/
def planeAtlas : BifoldAtlas 4 𝓘(ℝ, Coord 4) (Coord 4) plane where
  Index := Unit
  axes _ := {2, 3}
  card_axes _ := by decide
  domain _ := univ
  isOpen_domain _ := isOpen_univ
  stable_domain _ _ _ _ _ := mem_univ _
  chart _ := square
  continuousOn_chart _ := contDiff_square.continuous.continuousOn
  isOpen_image _ U hU _ := by
    rw [square_eq]
    exact toPlane.symm.isOpenMap.comp
      ((IsOpenMap.id.prodMap (Complex.isOpenQuotientMap_pow 2).isOpenMap).comp toPlane.isOpenMap)
      U hU
  chart_eq_iff _ x _ y _ := by
    rw [square_eq_iff]
    constructor
    · rintro (h | h)
      · exact ⟨1, one_mem_signGroup _, by simp [h]⟩
      · exact ⟨turn, mem_signGroup_iff.2 (Or.inr rfl), h⟩
    · rintro ⟨s, hs, rfl⟩
      rcases mem_signGroup_iff.1 hs with rfl | rfl
      · simp
      · exact Or.inr rfl
  chart_mem_iff _ x _ := by
    rw [isFree_iff, not_not]
    simp only [mem_ofPred_eq, square, pt_2, pt_3]
    constructor
    · rintro ⟨h1, h2⟩
      have : (x 2 ^ 2 + x 3 ^ 2) ^ 2 = 0 := by
        linear_combination (x 2 ^ 2 - x 3 ^ 2) * h1 + 2 * x 2 * x 3 * h2
      have h0 := (pow_eq_zero_iff two_ne_zero).1 this
      constructor <;> nlinarith [sq_nonneg (x 2), sq_nonneg (x 3)]
    · rintro ⟨h1, h2⟩
      simp [h1, h2]
  exists_chart p := by
    obtain ⟨z, hz⟩ := (Complex.isOpenQuotientMap_pow 2).surjective (toPlane p).2
    refine ⟨(), toPlane.symm ((toPlane p).1, z), mem_univ _, ?_⟩
    rw [square_eq]
    simp only [Function.comp_apply, Homeomorph.apply_symm_apply, Prod.map_apply, id]
    rw [show z ^ 2 = (toPlane p).2 from hz]
    exact toPlane.symm_apply_apply p
  contMDiffAt_chart _ x _ _ := contMDiffAt_iff_contDiffAt.2 contDiff_square.contDiffAt
  bijective_mfderiv _ x _ hx := by
    rw [mfderiv_eq_fderiv]
    change Function.Bijective (fderiv ℝ square x)
    have inj : Function.Injective (fderiv ℝ square x) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      rw [fderiv_square] at hv
      have e0 := congrArg (fun y : Coord 4 => y 0) hv
      have e4 := congrArg (fun y : Coord 4 => y 1) hv
      have e1 := congrArg (fun y : Coord 4 => y 2) hv
      have e2 := congrArg (fun y : Coord 4 => y 3) hv
      simp at e0 e1 e2 e4
      have hne : x 2 ^ 2 + x 3 ^ 2 ≠ 0 := fun h => (isFree_iff x).1 hx
        ⟨by nlinarith [sq_nonneg (x 2), sq_nonneg (x 3)],
          by nlinarith [sq_nonneg (x 2), sq_nonneg (x 3)]⟩
      have f1 : (x 2 ^ 2 + x 3 ^ 2) * v 2 = 0 := by
        linear_combination (x 2 / 2) * e1 + (x 3 / 2) * e2
      have f2 : (x 2 ^ 2 + x 3 ^ 2) * v 3 = 0 := by
        linear_combination (-x 3 / 2) * e1 + (x 2 / 2) * e2
      refine coord_ext fun k => ?_
      fin_cases k
      · simpa using e0
      · simpa using e4
      · simpa using (mul_eq_zero.1 f1).resolve_left hne
      · simpa using (mul_eq_zero.1 f2).resolve_left hne
    exact ⟨inj, (fderiv ℝ square x).toLinearMap.injective_iff_surjective.1 inj⟩
  exists_lift _ _ x _ y _ h := by
    rcases (square_eq_iff x y).1 h with e | e
    · exact ⟨univ, id, isOpen_univ, mem_univ _, subset_rfl, e.symm, fun _ _ => mem_univ _,
        contDiffOn_id, fun _ _ => rfl⟩
    · refine ⟨univ, signAct turn, isOpen_univ, mem_univ _, subset_rfl, e.symm,
        fun _ _ => mem_univ _, ?_, fun r _ => ((square_eq_iff r _).2 (Or.inr rfl)).symm⟩
      exact contDiffOn_euclidean.2 fun k => contDiffOn_const.mul
        ((contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 4 => ℝ) (i := k)).contDiffOn)

/-- The Jacobian matrix of the half turn. -/
theorem jacobian_turn (x : Coord 4) :
    jacobian (signAct turn) x = Matrix.diagonal ![1, 1, -1, -1] := by
  let L : Coord 4 →L[ℝ] Coord 4 :=
    (EuclideanSpace.proj (0 : Fin 4)).smulRight (pt 1 0 0 0) +
      (EuclideanSpace.proj (1 : Fin 4)).smulRight (pt 0 1 0 0) -
      (EuclideanSpace.proj (2 : Fin 4)).smulRight (pt 0 0 1 0) -
      (EuclideanSpace.proj (3 : Fin 4)).smulRight (pt 0 0 0 1)
  have hL : signAct turn = (L : Coord 4 → Coord 4) := funext fun y => coord_ext fun k => by
    fin_cases k <;> simp [L, turn]
  ext a b
  rw [jacobian, hL, Matrix.of_apply, L.fderiv]
  fin_cases a <;> fin_cases b <;> simp [L, Matrix.diagonal]

/-- A closed condition on matrices that holds for the identity and the half turn holds for the
Jacobian matrices of all changes of charts, also at the points of the plane. -/
theorem jacobian_lift_mem {P : Set (Matrix (Fin 4) (Fin 4) ℝ)} (hP : IsClosed P) (h1 : 1 ∈ P)
    (ht : Matrix.diagonal ![1, 1, -1, -1] ∈ P) {U : Set (Coord 4)} {ψ : Coord 4 → Coord 4}
    (hl : planeAtlas.IsLift () () U ψ) {r : Coord 4} (hr : r ∈ U) : jacobian ψ r ∈ P := by
  obtain ⟨hU, -, -, hψ, hc⟩ := hl
  have hj : ContinuousOn (jacobian ψ) U := continuousOn_pi.2 fun a => continuousOn_pi.2 fun b =>
    (PiLp.continuous_apply 2 _ a).comp_continuousOn
      ((hψ.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply continuousOn_const)
  have hct : Continuous fun y : Coord 4 => signAct turn y := by
    simp only [signAct]
    exact (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun k => continuous_const.mul (PiLp.continuous_apply 2 _ k))
  have hfree : ∀ q ∈ U, ¬ (q 2 = 0 ∧ q 3 = 0) → jacobian ψ q ∈ P := by
    intro q hq hf
    have hne : signAct turn q ≠ q := fun e => hf
      ⟨by have := congrArg (fun y : Coord 4 => y 2) e; simp [turn] at this; linarith,
        by have := congrArg (fun y : Coord 4 => y 3) e; simp [turn] at this; linarith⟩
    have hs : ∀ p ∈ U, ψ p = p ∨ ψ p = signAct turn p := fun p hp =>
      (square_eq_iff p (ψ p)).1 (hc p hp).symm
    have hψc : ContinuousAt ψ q := hψ.continuousOn.continuousAt (hU.mem_nhds hq)
    rcases hs q hq with e | e
    · have he : ψ =ᶠ[𝓝 q] id := by
        filter_upwards [(hψc.sub hct.continuousAt).eventually_ne
          (sub_ne_zero.2 fun h => hne (h.symm.trans e)), hU.mem_nhds hq] with p hp hpU
        exact (hs p hpU).resolve_right fun h => hp (sub_eq_zero.2 h)
      have : jacobian ψ q = 1 := by
        ext a b; simp [jacobian, he.fderiv_eq, Matrix.one_apply]
      rwa [this]
    · have he : ψ =ᶠ[𝓝 q] signAct turn := by
        filter_upwards [(hψc.sub continuousAt_id).eventually_ne
          (sub_ne_zero.2 fun h => hne (e.symm.trans h)), hU.mem_nhds hq] with p hp hpU
        exact (hs p hpU).resolve_left fun h => hp (sub_eq_zero.2 h)
      have : jacobian ψ q = jacobian (signAct turn) q := by
        ext a b; simp [jacobian, he.fderiv_eq]
      rwa [this, jacobian_turn]
  by_cases hp : r 2 = 0 ∧ r 3 = 0
  · have hg : Continuous fun t : ℝ => pt (r 0) (r 1) t 0 := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
      fin_cases k <;> simp <;> fun_prop
    have h0 : pt (r 0) (r 1) 0 0 = r := coord_ext fun k => by fin_cases k <;> simp [hp.1, hp.2]
    have hlim : Tendsto (fun t : ℝ => pt (r 0) (r 1) t 0) (𝓝[≠] 0) (𝓝 r) := by
      simpa only [h0] using (hg.tendsto 0).mono_left nhdsWithin_le_nhds
    refine hP.mem_of_tendsto ((hj.continuousAt (hU.mem_nhds hr)).tendsto.comp hlim) ?_
    filter_upwards [hlim.eventually (hU.mem_nhds hr), self_mem_nhdsWithin] with t htU htne
    exact hfree _ htU fun h => htne (by simpa using h.1)
  · exact hfree r hr hp

/-- The flat metric, for which the half turn is an isometry. -/
def planeMetric : BifoldMetric planeAtlas where
  gram _ _ := 1
  contDiffOn_gram _ _ _ := contDiffOn_const
  posDef_gram _ _ _ := Matrix.PosDef.one
  gram_lift i j U ψ hl r hr := by
    refine jacobian_lift_mem (P := {A | Aᵀ * 1 * A = 1}) (isClosed_eq (by fun_prop) continuous_const)
      (by simp) ?_ hl hr
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

end PlaneModel

end FarTopology.Excision

end
