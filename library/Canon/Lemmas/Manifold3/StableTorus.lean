/-
A stable Hamiltonian structure on the three-torus whose two-form is not exact.
-/
import Canon.Lemmas.EmbeddedContact.TorusForm
import Canon.Lemmas.Manifold3.OrbitSetClass
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# The vertical circles of the three-torus

On the torus `ℝ³ / ℤ³` the one-form `dz` and the two-form `dx ∧ dy` are closed, and `dx ∧ dy` is not
exact.  The vector field with `dz(v) = 1` in the kernel of `dx ∧ dy` is the vertical one, and its
closed integral curves are the vertical circles.

## Main results

* `Manifold3.StableTorus.extDeriv_const`: the two forms are closed.
* `Manifold3.StableTorus.extDeriv_ne_areaForm`: the two-form is not exact.
* `Manifold3.StableTorus.isKernelOrbit_iff`: the closed integral curves are the vertical circles.
* `Manifold3.StableTorus.winding_of_hasOrbitSetClass`: the classes of these circles.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter MeasureTheory

noncomputable section

namespace Manifold3.StableTorus

open Manifold (FlatTorus)
open EmbeddedContact.TorusForm (T3 TorusH1 height coe_height_proj hasMFDerivAt_line)
open RadialForm (Space3 dx dx_apply)

/-- The one-form `dz`. -/
def heightForm : (q : T3) → TangentSpace (𝓡 3) q [⋀^Fin 1]→L[ℝ] ℝ := fun _ =>
  show Space3 [⋀^Fin 1]→L[ℝ] ℝ from dx 2

/-- The two-form `dx ∧ dy`. -/
def areaForm : (q : T3) → TangentSpace (𝓡 3) q [⋀^Fin 2]→L[ℝ] ℝ := fun _ =>
  show Space3 [⋀^Fin 2]→L[ℝ] ℝ from ContinuousAlternatingMap.alternatizeUncurryFin
    ((EuclideanSpace.proj (0 : Fin 3) : Space3 →L[ℝ] ℝ).smulRight (dx 1))

/-- The value of the two-form. -/
theorem areaForm_apply (q : T3) (u v : Space3) : areaForm q ![u, v] = u 0 * v 1 - u 1 * v 0 := by
  have h : (ContinuousAlternatingMap.alternatizeUncurryFin
      ((EuclideanSpace.proj (0 : Fin 3) : Space3 →L[ℝ] ℝ).smulRight (dx 1)) :
        Space3 [⋀^Fin 2]→L[ℝ] ℝ) ![u, v] = u 0 * v 1 - u 1 * v 0 := by
    simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_succ,
      Fin.removeNth_apply, dx_apply]
    ring
  exact h

/-- The exterior derivative of a constant form on the torus is zero. -/
theorem extDeriv_const {k : ℕ} (c : Space3 [⋀^Fin k]→L[ℝ] ℝ) :
    Manifold.extDeriv (𝓡 3) (fun q : T3 => (show TangentSpace (𝓡 3) q [⋀^Fin k]→L[ℝ] ℝ from c)) =
      0 := by
  funext q
  obtain ⟨p, rfl⟩ := FlatTorus.proj_surjective q
  refine (congrFun (FlatTorus.pullback_extDeriv _) p).trans ?_
  have h : FlatTorus.pullback (fun q : T3 => (show TangentSpace (𝓡 3) q [⋀^Fin k]→L[ℝ] ℝ from c)) =
    fun _ => c := rfl
  rw [h, extDeriv, fderiv_fun_const]
  exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ Space3 ℝ).map_zero

/-- **The two-form is not exact**: the integral of `dβ` over the horizontal square is zero. -/
theorem extDeriv_ne_areaForm {β : (q : T3) → TangentSpace (𝓡 3) q [⋀^Fin 1]→L[ℝ] ℝ}
    (hβ : Manifold.IsSmoothForm (𝓡 3) β) : Manifold.extDeriv (𝓡 3) β ≠ areaForm := by
  intro h
  let b : Space3 → Space3 [⋀^Fin 1]→L[ℝ] ℝ := FlatTorus.pullback β
  have hb : ContDiff ℝ ∞ b := (FlatTorus.isSmoothForm_iff β).1 hβ
  let e (i : Fin 3) : Space3 := EuclideanSpace.single i 1
  have hper (i : Fin 3) (p : Space3) : b (p + e i) = b p :=
    congrArg (fun q : T3 => (show Space3 [⋀^Fin 1]→L[ℝ] ℝ from β q))
      (FlatTorus.proj_add_single_one p i)
  let E : ℝ × ℝ →L[ℝ] Space3 := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (e 0) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (e 1)
  have hE (x y : ℝ) : E (x, y) = x • e 0 + y • e 1 := rfl
  let D (i : Fin 3) (z : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousAlternatingMap.apply ℝ Space3 ℝ ![e i]).comp ((fderiv ℝ b (E z)).comp E)
  have hd (i : Fin 3) (z : ℝ × ℝ) : HasFDerivAt (fun z => b (E z) ![e i]) (D i z) z :=
    (ContinuousAlternatingMap.apply ℝ Space3 ℝ ![e i]).hasFDerivAt.comp z
      (((hb.differentiable (by simp)) (E z)).hasFDerivAt.comp z E.hasFDerivAt)
  have hone (z : ℝ × ℝ) : D 1 z (1, 0) + (-D 0 z) (0, 1) = 1 := by
    have h1 := congrArg (fun θ : Space3 [⋀^Fin 2]→L[ℝ] ℝ => θ ![e 0, e 1])
      ((congrFun (FlatTorus.pullback_extDeriv β) (E z)).symm.trans
        (congrFun h (FlatTorus.proj (E z))))
    simp only [← extDerivWithin_univ] at h1
    rw [Manifold.extDerivWithin_apply_pair, fderivWithin_univ] at h1
    have e0 : E (1, 0) = e 0 := by rw [hE, one_smul, zero_smul, add_zero]
    have e1 : E (0, 1) = e 1 := by rw [hE, one_smul, zero_smul, zero_add]
    show fderiv ℝ b (E z) (E (1, 0)) ![e 1] + -fderiv ℝ b (E z) (E (0, 1)) ![e 0] = 1
    rw [e0, e1, ← sub_eq_add_neg]
    exact (h1.trans (areaForm_apply _ _ _)).trans (by simp [e])
  have key := integral2_divergence_prod_of_hasFDerivAt_off_countable
    (fun z => b (E z) ![e 1]) (fun z => -b (E z) ![e 0]) (D 1) (fun z => -D 0 z) 0 0 1 1 ∅
    countable_empty (fun z _ => (hd 1 z).continuousAt.continuousWithinAt)
    (fun z _ => (hd 0 z).fun_neg.continuousAt.continuousWithinAt) (fun z _ => hd 1 z)
    (fun z _ => (hd 0 z).fun_neg) (by
      simp only [hone]
      exact continuousOn_const.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc))
  have h1 (x : ℝ) : b (E (x, 1)) = b (E (x, 0)) := by
    rw [hE, hE, one_smul, zero_smul, add_zero, hper]
  have h2 (y : ℝ) : b (E (1, y)) = b (E (0, y)) := by
    rw [hE, hE, one_smul, zero_smul, zero_add, add_comm, hper]
  simp only [hone, h1, h2] at key
  simp at key

/-- A curve in the torus with constant velocity is a line. -/
theorem eq_add_proj {γ : ℝ → T3} {v : Space3} (hγ : MDifferentiable 𝓘(ℝ, ℝ) (𝓡 3) γ)
    (hv : ∀ t, (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t (1 : ℝ) : Space3) = v) (t : ℝ) :
    γ t = γ 0 + FlatTorus.proj (t • v) := by
  funext i
  let c : ℂ := 2 * π * v i * Complex.I
  let f (s : ℝ) : ℂ := AddCircle.toCircle (γ s i)
  have hf (s : ℝ) : HasDerivAt f (f s * c) s := by
    have h := (hγ s).hasMFDerivAt.2
    rw [modelWithCornersSelf_coe, range_id] at h
    have h1 : HasDerivAt (fun r => extChartAt (𝓡 3) (γ s) (γ r)) v s := by
      have h2 : HasFDerivAt (fun r => extChartAt (𝓡 3) (γ s) (γ r))
        (show ℝ →L[ℝ] Space3 from mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ s) s := hasFDerivWithinAt_univ.1 h
      exact h2.hasDerivAt.congr_deriv (hv s)
    have h3 : HasDerivAt (fun r => (extChartAt (𝓡 3) (γ s) (γ r)) i) (v i) s :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt s h1
    have h4 : ∀ᶠ r in 𝓝 s,
        f r = Complex.exp (2 * π * (extChartAt (𝓡 3) (γ s) (γ r)) i * Complex.I) := by
      filter_upwards [(hγ s).continuousAt.preimage_mem_nhds
        (extChartAt_source_mem_nhds (I := 𝓡 3) (γ s))] with r hr
      have e := congrFun (FlatTorus.proj_extChartAt (γ s) hr) i
      show ((AddCircle.toCircle (γ r i) : Circle) : ℂ) = _
      rw [← e]
      show ((AddCircle.toCircle (((extChartAt (𝓡 3) (γ s) (γ r)) i : ℝ) : UnitAddCircle) :
        Circle) : ℂ) = _
      rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]
      simp
    have h5 := ((h3.ofReal_comp.const_mul (2 * π : ℂ)).mul_const Complex.I).cexp
    refine (h5.congr_of_eventuallyEq h4).congr_deriv ?_
    rw [h4.self_of_nhds]
  have hg (s : ℝ) : HasDerivAt (fun r : ℝ => f r * Complex.exp (-(r * c))) 0 s := by
    refine ((hf s).mul ((hasDerivAt_id s).ofReal_comp.mul_const c).neg.cexp).congr_deriv ?_
    simp
    ring
  have hc : f t * Complex.exp (-(t * c)) = f 0 := by
    simpa using is_const_of_deriv_eq_zero (fun s => (hg s).differentiableAt) (fun s => (hg s).deriv)
      t 0
  refine AddCircle.injective_toCircle one_ne_zero (Subtype.ext ?_)
  show f t = ((AddCircle.toCircle (γ 0 i + (((t • v) i : ℝ) : UnitAddCircle)) : Circle) : ℂ)
  rw [AddCircle.toCircle_add, AddCircle.toCircle_apply_mk, Circle.coe_mul, Circle.coe_exp]
  show f t = f 0 * _
  rw [← hc, mul_assoc, ← Complex.exp_add]
  simp [c]
  ring_nf
  simp

/-- The vertical unit vector. -/
abbrev up : Space3 := EuclideanSpace.single 2 1

/-- The vertical unit vector is the only one on which `dz` is one and that lies in the kernel of
`dx ∧ dy`. -/
theorem eq_up_iff (q : T3) (v : Space3) :
    (heightForm q (fun _ => v) = 1 ∧ ∀ w : Space3, areaForm q ![v, w] = 0) ↔ v = up := by
  have h2 : heightForm q (fun _ => v) = v 2 := rfl
  simp only [areaForm_apply, h2]
  constructor
  · rintro ⟨hz, h⟩
    ext i
    fin_cases i
    · simpa using h (EuclideanSpace.single 1 1)
    · simpa using h (EuclideanSpace.single 0 1)
    · simpa using hz
  · rintro rfl
    simp

/-- A line whose direction has whole coordinates, the last of them one, closes up after time one and
not earlier. -/
theorem periodic_and_injOn {v : Space3} (hv : ∀ i, ∃ n : ℤ, v i = n) (h2 : v 2 = 1) (p : Space3) :
    Function.Periodic (fun t : ℝ => FlatTorus.proj (p + t • v)) 1 ∧
      InjOn (fun t : ℝ => FlatTorus.proj (p + t • v)) (Ico 0 1) := by
  refine ⟨fun t => FlatTorus.proj_eq_proj_iff.2 fun i => ?_, fun a ha b hb hab => ?_⟩
  · obtain ⟨n, hn⟩ := hv i
    exact ⟨-n, by simp [hn]; ring⟩
  · obtain ⟨n, hn⟩ := FlatTorus.proj_eq_proj_iff.1 hab 2
    have hn' : b - a = n := by simpa [h2] using hn
    have h1 : (-1 : ℝ) < n := by rw [← hn']; linarith [ha.2, hb.1]
    have h3 : (n : ℝ) < 1 := by rw [← hn']; linarith [ha.1, hb.2]
    have h0 : n = 0 := by
      have h1' : (-1 : ℤ) < n := by exact_mod_cast h1
      have h3' : n < 1 := by exact_mod_cast h3
      omega
    rw [h0, Int.cast_zero, sub_eq_zero] at hn'
    exact hn'.symm

/-- **The closed integral curves are the vertical circles**, traversed upwards in time one. -/
theorem isKernelOrbit_iff {γ : ℝ → T3} {T : ℝ} :
    IsKernelOrbit heightForm areaForm γ T ↔
      T = 1 ∧ ∃ p, γ = fun t => FlatTorus.proj (p + t • up) := by
  have hup (p : Space3) := periodic_and_injOn (v := up)
    (fun i => ⟨if i = 2 then 1 else 0, by fin_cases i <;> simp⟩) (by simp) p
  constructor
  · rintro ⟨hT, ⟨hd, hv⟩, hper, hinj⟩
    obtain ⟨p, hp⟩ := FlatTorus.proj_surjective (γ 0)
    obtain rfl : γ = fun t => FlatTorus.proj (p + t • up) := funext fun t => by
      rw [eq_add_proj hd (fun t => (eq_up_iff (γ t) _).1 (hv t)) t, ← hp, FlatTorus.proj_add]
    refine ⟨le_antisymm (not_lt.1 fun h => zero_ne_one (α := ℝ) ?_) (not_lt.1 fun h => hT.ne ?_),
      p, rfl⟩
    · exact hinj ⟨le_rfl, hT⟩ ⟨zero_le_one, h⟩ (by simpa using ((hup p).1 0).symm)
    · exact (hup p).2 ⟨le_rfl, one_pos⟩ ⟨hT.le, h⟩ (by simpa using (hper 0).symm)
  · rintro ⟨rfl, p, rfl⟩
    have hd (t : ℝ) := hasMFDerivAt_line p up t
    refine ⟨one_pos, ⟨fun t => (hd t).mdifferentiableAt, fun t => (eq_up_iff _ _).2 ?_⟩, hup p⟩
    rw [(hd t).mfderiv]
    exact one_smul ℝ up

/-- The class of vertical circles turns in the third direction as many times as the circles have
multiplicities in all. -/
theorem winding_of_hasOrbitSetClass {w : TorusH1 →+ ℤ}
    (hw : AlgebraicTopology.IsWindingHom (fun q : T3 => (height q : ℂ)) w) {m : Set T3 →₀ ℤ}
    {Γ : TorusH1} (h : HasOrbitSetClass heightForm m Γ areaForm) : w Γ = m.sum fun _ k => k := by
  refine h.winding_eq hw fun {γ T} hγ => ?_
  obtain ⟨rfl, p, rfl⟩ := isKernelOrbit_iff.1 hγ
  exact ⟨p 2, fun t => (coe_height_proj _).trans (by simp)⟩

/-- The line in the direction `(1, 0, 1)`, which closes up after time one. -/
def slantedLine (t : ℝ) : T3 := FlatTorus.proj (0 + t • (EuclideanSpace.single 0 1 + up : Space3))

/-- The slanted line is a closed Reeb orbit of `dz`, as `dz` is one on it and closed. -/
theorem isReebOrbit_slantedLine : IsReebOrbit heightForm slantedLine 1 := by
  have hd (t : ℝ) := hasMFDerivAt_line 0 (EuclideanSpace.single 0 1 + up : Space3) t
  refine ⟨one_pos, ⟨fun t => (hd t).mdifferentiableAt, fun t => ⟨?_, fun w => ?_⟩⟩,
    periodic_and_injOn (fun i => ⟨if i = 1 then 0 else 1, by fin_cases i <;> simp⟩) (by simp) 0⟩
  · exact (congrArg (fun L : ℝ →L[ℝ] Space3 => L 1 2) (hd t).mfderiv).trans
      ((congrArg (fun v : Space3 => v 2) (one_smul ℝ _)).trans (by simp))
  · exact congrArg (fun θ : Space3 [⋀^Fin 2]→L[ℝ] ℝ => θ ![_, w])
      (congrFun (extDeriv_const (dx 2)) (slantedLine t))

/-- The slanted line is no vertical circle. -/
theorem range_ne_range_slantedLine {γ : ℝ → T3} {T : ℝ}
    (h : IsKernelOrbit heightForm areaForm γ T) : range γ ≠ range slantedLine := by
  obtain ⟨rfl, p, rfl⟩ := isKernelOrbit_iff.1 h
  intro h
  have key (s : ℝ) : ∃ n : ℤ, s - p 0 = n := by
    obtain ⟨t, ht⟩ := h.symm.subset (mem_range_self s)
    simpa using FlatTorus.proj_eq_proj_iff.1 ht 0
  obtain ⟨a, ha⟩ := key 0
  obtain ⟨b, hb⟩ := key (1 / 2)
  have h2 : (2 * (b - a) : ℝ) = 1 := by rw [← ha, ← hb]; ring
  have h3 : 2 * (b - a) = 1 := by exact_mod_cast h2
  omega

end Manifold3.StableTorus

end
