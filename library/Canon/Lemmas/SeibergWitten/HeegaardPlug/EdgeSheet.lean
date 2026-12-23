/-
Coordinates near the edges of the sheets of a holomorphic disc.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineStructure
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SheetChart
import Canon.Lemmas.SeibergWitten.VortexSurface.GraphChart

/-!
# Sheets near the edges of a disc

Near an edge of a holomorphic disc one point of its tuples lies in a collar of a curve of the
diagram. We give coordinates in which these points are a part of the plane, and the coefficients of
the linearised equation.

## Main result

* `SeibergWitten.HeegaardPlug.exists_isSheetChart_collar`: these coordinates.
-/

open Complex SymmetricProductSpace SeibergWitten.VortexSurface
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The quarter turn as a linear map. -/
private theorem exists_sheetTurn (σ : ℝ) (ν : ℂ → ℂ) : ∃ J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ,
    ∀ x a, J x a = (-σ * I * a.1, quarterTurn (ν x.2) a.2) := by
  let L (ν : ℂ) : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ :=
    { toFun := fun a => (-σ * I * a.1, quarterTurn ν a.2)
      map_add' := fun a b => Prod.ext (by simp; ring) (by simp [quarterTurn]; ring)
      map_smul' := fun r a => Prod.ext (by simp; ring) (by simp [quarterTurn]; ring) }
  exact ⟨fun x => (L (ν x.2)).toContinuousLinearMap, fun _ _ => rfl⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- **Coordinates near the edge of a disc**: a point of the tuples is in the collar `P`. -/
theorem exists_isSheetChart_collar {d : ℕ} {q : ℂ → SymmetricProductSpace S d} {σ δ : ℝ}
    (hσ : |σ| = 1) {P : ℂ → S} {ν : ℂ → ℂ} (hP : ∀ z : ℂ, |z.im| < δ →
      ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ P z ∧ Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z) ∧
        0 < (ν z).im ∧ (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z (ν z)) =
          I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z (1 : ℂ)))
    (hν : ContDiffOn ℝ ∞ ν {z | |z.im| < δ}) {O : Set ℂ} (hO : IsOpen O) {X : ℂ → ℂ}
    (hX : ContDiffOn ℝ ∞ X O) (hXδ : ∀ z ∈ O, |(X z).im| < δ)
    (hXq : ∀ z ∈ O, P (X z) ∈ points (q ⟨1 / 2 + σ * (1 / 2 - z.re), z.im⟩))
    {E : ℂ → ℂ →L[ℝ] ℂ} (hE : ContDiffOn ℝ ∞ E O) (hEi : ∀ z ∈ O, Function.Injective (E z)) :
    let N₀ : Set (ℂ × ℂ) := {x | x.1 ∈ O ∧ |(X x.1 + E x.1 x.2).im| < δ}
    let G₀ (x : ℂ × ℂ) : ℂ × S := (⟨1 / 2 + σ * (1 / 2 - x.1.re), x.1.im⟩, P (X x.1 + E x.1 x.2))
    ∃ J₀ J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ, IsSheetChart q N₀ G₀ J₀ ∧
      (∀ x a, J x a = (-σ * I * a.1, quarterTurn (ν x.2) a.2)) ∧ ∀ z ∈ O, ∀ b : ℂ,
        let T : ℂ × ℂ := (1, fderiv ℝ X z 1)
        let π (x : ℂ × ℂ) : ℂ := x.2 - fderiv ℝ X z x.1
        let j := J (z, X z)
        (show ℂ × ℂ from mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) G₀ (z, 0) ((0 : ℂ), b)) =
          (0, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P (X z) (E z b)) ∧
        E z (curveLead J₀ z b) = quarterTurn (ν (X z)) (E z b) ∧ curveTurn J₀ z b = σ * b ∧
          E z (curveTerm J₀ z b) = π (fderiv ℝ J (z, X z) (0, E z b) T +
            j (0, fderiv ℝ E z 1 b)) - fderiv ℝ E z (j T).1 b := by
  intro N₀ G₀
  obtain ⟨J, hJ⟩ := exists_sheetTurn σ ν
  have hN : IsOpen {x : ℂ × ℂ | |x.2.im| < δ} := isOpen_lt (by fun_prop) (by fun_prop)
  have hJs : ContDiffOn ℝ ∞ J {x : ℂ × ℂ | |x.2.im| < δ} := contDiffOn_clm_apply.2 fun a => by
    simp only [hJ]
    exact contDiffOn_const.prodMk (contDiffOn_quarterTurn (hν.comp contDiff_snd.contDiffOn
      fun x hx => hx) contDiffOn_const fun x hx => (hP _ hx).2.2.1)
  obtain ⟨hN', hS, hSi, J₀, hJ₀, hJS, hc⟩ := exists_graphStructure hN hJs hO hX hE hEi
  have hσ0 : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ, one_mul]
  set S' : ℂ × ℂ → ℂ × ℂ := fun x => (x.1, X x.1 + E x.1 x.2)
  -- the derivative of the coordinates
  let A : ℂ →L[ℝ] ℂ := -σ • ofRealCLM.comp reCLM + I • ofRealCLM.comp imCLM
  have hA (a : ℂ) : A a = -σ * a.re + I * a.im := by simp [A]
  have hA' (z : ℂ) : (⟨1 / 2 + σ * (1 / 2 - z.re), z.im⟩ : ℂ) = (1 / 2 + σ / 2 : ℝ) + A z := by
    rw [hA]
    apply Complex.ext
    · simp
      ring
    · simp
  have hAi : Function.Injective A := fun a b hab => by
    rw [hA, hA] at hab
    have h1 := congrArg re hab
    have h2 := congrArg im hab
    simp at h1 h2
    exact Complex.ext (h1.resolve_right (left_ne_zero_of_mul_eq_one hσ0)) h2
  have hAI (a : ℂ) : A (-σ * I * a) = I * A a := by
    rw [hA, hA]
    apply Complex.ext
    · simp
      linear_combination a.im * hσ0
    · simp
  let Ψ (x : ℂ × ℂ) : ℂ × S := ((1 / 2 + σ / 2 : ℝ) + A x.1, P x.2)
  have hG₀ : G₀ = Ψ ∘ S' := funext fun x => Prod.ext (hA' x.1) rfl
  have hΨ (x : ℂ × ℂ) (hx : |x.2.im| < δ) : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ Ψ x :=
    (contDiff_const.add (A.contDiff.comp contDiff_fst)).contMDiff.contMDiffAt.prodMk
      ((hP _ hx).1.comp x contDiff_snd.contMDiff.contMDiffAt)
  have hΨ' (x : ℂ × ℂ) (hx : |x.2.im| < δ) (a : ℂ × ℂ) :
      (show ℂ × ℂ from mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) Ψ x a) =
        (A a.1, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P x.2 a.2) := by
    have h1 := ((A.hasFDerivAt.comp x hasFDerivAt_fst).const_add
      ((1 / 2 + σ / 2 : ℝ) : ℂ)).hasMFDerivAt.prodMk
        (((hP _ hx).1.mdifferentiableAt (by simp)).hasMFDerivAt.comp x hasFDerivAt_snd.hasMFDerivAt)
    exact congrArg (fun B : ℂ × ℂ →L[ℝ] ℂ × ℂ => B a) h1.mfderiv
  have hG₀' (x : ℂ × ℂ) (hx : x ∈ N₀) (a : ℂ × ℂ) :
      (show ℂ × ℂ from mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) G₀ x a) =
        (A (fderiv ℝ S' x a).1, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P (S' x).2 (fderiv ℝ S' x a).2) := by
    rw [← hΨ' _ hx.2, hG₀, ← mfderiv_eq_fderiv]
    exact mfderiv_comp_apply x ((hΨ _ hx.2).mdifferentiableAt (by simp)) ((hS.differentiableOn
      (by simp)).differentiableAt ((hO.preimage continuous_fst).mem_nhds hx.1)).mdifferentiableAt a
  have hPJ (z : ℂ) (hz : |z.im| < δ) (b : ℂ) :
      (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z (quarterTurn (ν z) b)) =
        I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z b) := by
    obtain ⟨-, -, h0, h1⟩ := hP z hz
    let L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z
    have hL (c : ℂ) : L c = c.re * L 1 + c.im * L I := by
      rw [← real_smul, ← real_smul, ← map_smul, ← map_smul, ← map_add]
      congr 1
      apply Complex.ext <;> simp
    have h2 : L (ν z) = I * L 1 := h1
    have h3 : (ν z).im * L I = I * L 1 - (ν z).re * L 1 := by
      linear_combination h2 - hL (ν z)
    have h4 : ((ν z).im : ℂ) ≠ 0 := ofReal_ne_zero.2 h0.ne'
    have h5 : quarterTurn (ν z) b = b.re • ν z - (b.im / (ν z).im) • ((ν z).re • ν z + 1) := by
      simp [quarterTurn, mul_add]
    change L (quarterTurn (ν z) b) = I * L b
    rw [h5, map_sub, map_smul, map_smul, map_add, map_smul, h2, hL b]
    simp only [real_smul, ofReal_div]
    field_simp
    linear_combination -I * b.im * h3 - b.im * L 1 * I_sq
  refine ⟨J₀, J, ⟨hN', ?_, hJ₀, fun x hx => ?_, fun x hx a => ?_, fun z hz z' hz' h => ?_,
    fun z hz => ?_⟩, hJ, fun z hz b => ?_⟩
  · exact hG₀ ▸ fun x hx => ((hΨ _ hx.2).comp x (hS.contDiffAt
      ((hO.preimage continuous_fst).mem_nhds hx.1)).contMDiffAt).contMDiffWithinAt
  · intro a b hab
    have h1 := (hG₀' x hx a).symm.trans (hab.trans (hG₀' x hx b))
    refine (hSi x hx.1).1 (Prod.ext ?_ ((hP _ hx.2).2.1 (congrArg Prod.snd h1)))
    refine hAi (congrArg Prod.fst h1)
  · refine (hG₀' x hx _).trans ((congrArg (fun y : ℂ × ℂ =>
      (A y.1, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P (S' x).2 y.2)) (hJS x hx a)).trans ?_)
    rw [hG₀' x hx a, hJ]
    exact Prod.ext (hAI _) (hPJ _ hx.2 _)
  · have h1 := congrArg (fun y : ℂ × S => y.1) h
    have h2 : σ * (1 / 2 - z.re) = σ * (1 / 2 - z'.re) := add_left_cancel (congrArg re h1)
    have h3 := congrArg im h1
    exact Complex.ext (by linarith [mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hσ0) h2]) h3
  · have h1 := hXq z hz.1
    simpa [G₀] using h1
  · have hz' : (z, 0) ∈ N₀ := ⟨hz, by simpa using hXδ z hz⟩
    have h1 := hc z hz (hXδ z hz)
    intro T π j
    have h2 (b : ℂ) : j (0, b) = (0, quarterTurn (ν (X z)) b) := by simp [j, hJ]
    have h3 : (j T).1 = -σ * I := by simp [j, hJ, T]
    have h4 : S' (z, 0) = (z, X z) := by simp [S']
    refine ⟨(hG₀' _ hz' _).trans ?_, (h1 b).1.trans ?_, (h1 b).2.1.trans ?_, (h1 b).2.2⟩
    · rw [(hSi _ hz).2, h4, map_zero]
    · change π (j (0, E z b)) - (j T).1.re • E z b = _
      rw [h2, h3]
      simp [π]
    · change -(j T).1.im • b = _
      rw [h3]
      simp

end SeibergWitten.HeegaardPlug
