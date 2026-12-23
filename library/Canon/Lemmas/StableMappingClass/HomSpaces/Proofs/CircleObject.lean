import Canon.Lemmas.CobordismProgram.ChangeOfBundle
import Canon.Lemmas.CobordismProgram.ObjectModel
import Canon.Lemmas.StableMappingClass.ComplexLines.Theta
import Canon.Lemmas.StableMappingClass.PositiveBoundary.Category
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# A circle with a structure of complex lines at every time

The framed unit circle becomes an object of the cobordism category of complex lines when the frame
is read in the first complex line of `ℂ^∞`.

## Main results

* `StableMappingClass.HomSpaces.exists_circleObj`
-/

open Bundle Set HigherBord CobordismProgram
open StableMappingClass.PositiveBoundary (slice mem_slice_iff)

noncomputable section

namespace StableMappingClass.HomSpaces

/-- The plane of the first two coordinates as the image of `ℝ^2`. -/
def firstPlane : (Fin 2 → ℝ) →ₗ[ℝ] (ℕ →₀ ℝ) where
  toFun u := Finsupp.single 0 (u 0) + Finsupp.single 1 (u 1)
  map_add' u v := by
    simp only [Pi.add_apply, Finsupp.single_add]
    abel
  map_smul' c u := by simp [Finsupp.smul_single]

/-- The two coordinates determine the vector. -/
theorem firstPlane_injective : Function.Injective firstPlane := fun u v h => by
  funext i
  have h0 := DFunLike.congr_fun h 0
  have h1 := DFunLike.congr_fun h 1
  fin_cases i
  · simpa [firstPlane] using h0
  · simpa [firstPlane] using h1

/-- Multiplication by `i` on the first plane. -/
theorem complexJ_firstPlane (u : Fin 2 → ℝ) :
    complexJ (firstPlane u) = firstPlane ![-u 1, u 0] := by
  ext n
  rw [complexJ_apply]
  match n with
  | 0 => simp [firstPlane, pairIndex, pairSign]
  | 1 => simp [firstPlane, pairIndex, pairSign]
  | n + 2 =>
    have h : pairIndex (n + 2) ≠ 0 ∧ pairIndex (n + 2) ≠ 1 := by
      rw [pairIndex]
      split_ifs with h
      · omega
      · refine ⟨by omega, fun e => h ?_⟩
        rw [show n = 0 by omega]
        decide
    simp [firstPlane, h.1, h.2]

/-- The first complex line of `ℂ^∞`. -/
def firstLine : ComplexLine :=
  ⟨⟨LinearMap.range firstPlane,
    (LinearEquiv.ofInjective _ firstPlane_injective).rank_eq.symm.trans (by simp)⟩,
    fun _ ⟨u, hu⟩ => ⟨_, (complexJ_firstPlane u).symm.trans (congrArg complexJ hu)⟩⟩

/-- A frame read in the first complex line. -/
def frameToLine (q : TotalSpace (Fin 2 → ℝ) (Bundle.Trivial PUnit.{1} (Fin 2 → ℝ))) :
    TotalSpace ComplexModel ComplexFibre :=
  ⟨firstLine, LinearEquiv.ofInjective _ firstPlane_injective q.snd⟩

/-- Reading frames in the first line is continuous. -/
theorem continuous_frameToLine : Continuous frameToLine := by
  have h : Continuous fun q : TotalSpace (Fin 2 → ℝ) (Bundle.Trivial PUnit.{1} (Fin 2 → ℝ)) =>
      (q.snd : Fin 2 → ℝ) :=
    continuous_snd.comp (Bundle.Trivial.homeomorphProd PUnit.{1} (Fin 2 → ℝ)).continuous
  have h0 := (continuous_apply (0 : Fin 2)).comp h
  have h1 := (continuous_apply (1 : Fin 2)).comp h
  refine continuous_induced_rng.2 (continuous_const.prodMk (continuous_pi fun i => ?_))
  show Continuous fun q : TotalSpace (Fin 2 → ℝ) (Bundle.Trivial PUnit.{1} (Fin 2 → ℝ)) =>
    (firstPlane q.snd : ℕ →₀ ℝ) i
  simp only [firstPlane, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.add_apply,
    Finsupp.single_apply]
  split_ifs
  all_goals first
    | exact h0.add h1
    | exact h0.add continuous_const
    | exact continuous_const.add h1
    | fun_prop

/-- The circle is connected. -/
theorem isConnected_unitCircle : IsConnected unitCircle := by
  have h : unitCircle = range fun θ : ℝ => ![Real.cos θ, Real.sin θ] := by
    ext p
    refine ⟨fun hp => ⟨Complex.arg ⟨p 0, p 1⟩, ?_⟩, ?_⟩
    · have hn : ‖(⟨p 0, p 1⟩ : ℂ)‖ = 1 := by
        rw [Complex.norm_def, Complex.normSq_mk, ← sq, ← sq,
          show p 0 ^ 2 + p 1 ^ 2 = 1 from hp, Real.sqrt_one]
      have hne : (⟨p 0, p 1⟩ : ℂ) ≠ 0 := fun e => by simp [e] at hn
      funext i
      fin_cases i
      · simp [Complex.cos_arg hne, hn]
      · simp [Complex.sin_arg, hn]
    · rintro ⟨θ, rfl⟩
      exact Real.cos_sq_add_sin_sq θ
  rw [h]
  exact isConnected_range (by fun_prop)

/-- **At every time there is an object whose slice there is a circle.** -/
theorem exists_circleObj (t : ℝ) :
    ∃ V : CobObj ComplexModel ComplexFibre 2 0, (∀ s, V.time s = t) ∧
      ∀ s, IsConnected (slice V.cylinder s ∩ {p | p.2 = V.time s}) := by
  obtain ⟨A, hA, hcyl⟩ := exists_cobObj_unitCircle t
  refine ⟨A.changeBundle continuous_frameToLine fun _ =>
    ⟨firstLine, LinearEquiv.ofInjective _ firstPlane_injective, fun _ => rfl⟩, hA, fun s => ?_⟩
  have hc : Continuous fun p : Fin 2 → ℝ => (extendZero 2 p, t) := by
    refine (continuous_pi fun i => ?_).prodMk continuous_const
    by_cases h : i < 2
    · simp only [extendZero, h, dite_true]
      exact continuous_apply _
    · simp only [extendZero, h, dite_false]
      exact continuous_const
  convert isConnected_unitCircle.image _ hc.continuousOn using 1
  ext q
  simp only [mem_inter_iff, mem_ofPred_eq, mem_slice_iff, mem_image]
  constructor
  · rintro ⟨⟨_, ⟨z, hz, rfl⟩, h1, -, -⟩, h⟩
    obtain ⟨p, hp, v, -, t', b, e⟩ := (hcyl z).1 hz
    refine ⟨p, hp, Prod.ext (Eq.trans ?_ h1) ((h.trans (hA s)).symm)⟩
    rw [e]
    rfl
  · rintro ⟨p, hp, rfl⟩
    exact ⟨⟨_, ⟨_, (hcyl (((extendZero 2 p, fun _ => t, s), (extendZero 2 0, fun _ => 0)),
        TotalSpace.mk PUnit.unit ![0, p 0 * (0 : Fin 2 → ℝ) 1 - p 1 * (0 : Fin 2 → ℝ) 0])).2
        ⟨p, hp, 0, by simp, t, 0, rfl⟩, rfl⟩, rfl, rfl, rfl⟩, (hA s).symm⟩

end StableMappingClass.HomSpaces
