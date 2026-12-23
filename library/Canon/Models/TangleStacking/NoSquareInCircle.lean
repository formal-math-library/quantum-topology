import Canon.Models.TangleStacking.StackingUnique

open Set Topology
open scoped unitInterval

noncomputable section

namespace TangleStacking

/-- `½ + c / 4` lies in `[0, 1]` for `c ∈ [-1, 1]`. -/
theorem half_add_quarter_mem {c : ℝ} (h1 : -1 ≤ c) (h2 : c ≤ 1) : (1 / 2 + c / 4 : ℝ) ∈ I :=
  ⟨by linarith, by linarith⟩

/-- The loop of radius `¼` about the centre of the square. -/
def centreLoop (θ : ℝ) : I × I :=
  (⟨1 / 2 + Real.cos θ / 4, half_add_quarter_mem (Real.neg_one_le_cos θ) (Real.cos_le_one θ)⟩,
    ⟨1 / 2 + Real.sin θ / 4, half_add_quarter_mem (Real.neg_one_le_sin θ) (Real.sin_le_one θ)⟩)

/-- The loop about the centre is continuous. -/
theorem continuous_centreLoop : Continuous centreLoop :=
  ((continuous_const.add (Real.continuous_cos.div_const 4)).subtype_mk _).prodMk
    ((continuous_const.add (Real.continuous_sin.div_const 4)).subtype_mk _)

/-- The loop about the centre closes up after one turn. -/
theorem centreLoop_two_pi : centreLoop (2 * Real.pi) = centreLoop 0 := by
  simp only [centreLoop, Real.cos_two_pi, Real.sin_two_pi, Real.cos_zero, Real.sin_zero]

/-- Antipodal points of the loop about the centre are distinct. -/
theorem centreLoop_ne_add_pi (θ : ℝ) : centreLoop θ ≠ centreLoop (θ + Real.pi) := by
  intro h
  have h1 := congrArg (fun p : I × I => (p.1 : ℝ)) h
  have h2 := congrArg (fun p : I × I => (p.2 : ℝ)) h
  simp only [centreLoop, Real.cos_add_pi, Real.sin_add_pi] at h1 h2
  have hc : Real.cos θ = 0 := by linarith
  have hs : Real.sin θ = 0 := by linarith
  have := Real.sin_sq_add_cos_sq θ
  rw [hc, hs] at this
  norm_num at this

/-- No continuous map of the square into `ℝ` is injective. -/
theorem not_injective_square_real {g : I × I → ℝ} (hg : Continuous g) :
    ¬ Function.Injective g := by
  intro hi
  set F : ℝ → ℝ := fun θ => g (centreLoop θ) with hFdef
  have hF : Continuous F := hg.comp continuous_centreLoop
  set D : ℝ → ℝ := fun θ => F θ - F (θ + Real.pi) with hDdef
  have hD : Continuous D := hF.sub (hF.comp (continuous_id.add continuous_const))
  have hDpi : D Real.pi = - D 0 := by
    simp only [hDdef, hFdef, zero_add, show Real.pi + Real.pi = 2 * Real.pi by ring,
      centreLoop_two_pi]
    ring
  have hmem : (0 : ℝ) ∈ uIcc (D 0) (D Real.pi) := by
    rw [hDpi, mem_uIcc]
    rcases le_total 0 (D 0) with h | h
    · right
      constructor <;> linarith
    · left
      constructor <;> linarith
  obtain ⟨θ, -, hθ⟩ := intermediate_value_uIcc hD.continuousOn hmem
  have hθ' : g (centreLoop θ) = g (centreLoop (θ + Real.pi)) := by
    have : F θ - F (θ + Real.pi) = 0 := hθ
    simp only [hFdef] at this
    linarith
  exact centreLoop_ne_add_pi θ (hi hθ')

/-- No continuous map of the square into the circle is injective. -/
theorem not_injective_square_circle {g : I × I → Circle} (hg : Continuous g) :
    ¬ Function.Injective g := by
  intro hi
  let f : C(ℝ × ℝ, Circle) :=
    ⟨fun q => g (projIcc 0 1 zero_le_one q.1, projIcc 0 1 zero_le_one q.2),
      hg.comp ((continuous_projIcc.comp continuous_fst).prodMk
        (continuous_projIcc.comp continuous_snd))⟩
  obtain ⟨e₀, he₀⟩ := Circle.exp_surjective (f (0, 0))
  obtain ⟨L, ⟨-, hL⟩, -⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f (0, 0) e₀ he₀
  have hlift : ∀ p : I × I, Circle.exp (L ((p.1 : ℝ), (p.2 : ℝ))) = g p := by
    intro p
    have h := congrFun hL ((p.1 : ℝ), (p.2 : ℝ))
    simp only [Function.comp_apply] at h
    rw [h]
    show g (projIcc 0 1 zero_le_one (p.1 : ℝ), projIcc 0 1 zero_le_one (p.2 : ℝ)) = g p
    rw [projIcc_val, projIcc_val]
  refine not_injective_square_real (g := fun p : I × I => L ((p.1 : ℝ), (p.2 : ℝ)))
    (L.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))) fun p q hpq => hi ?_
  rw [← hlift p, ← hlift q]
  exact congrArg Circle.exp hpq

end TangleStacking
