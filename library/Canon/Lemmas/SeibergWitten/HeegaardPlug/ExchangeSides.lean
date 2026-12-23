/-
The exchange of the handles of an aligned field with another line, seen from one copy.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExchangeUnit
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SheetsAtEdges
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripScales
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveExchange

/-!
# The sides of an exchange in a plug

Two copies of a manifold exchange the fields in the handles of an aligned field. From each copy the
exchange looks the same, up to a sign.

## Main definitions

* `SeibergWitten.HeegaardPlug.AlignedField.barrierPlace`: the place of the barriers on the strip.
* `SeibergWitten.HeegaardPlug.AlignedField.exchangeSide`: the exchange, seen from one copy.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.norm_gradient_exchangeSide_le`,
  `SeibergWitten.HeegaardPlug.AlignedField.abs_deriv_exchangeSide_le`: the exchange is slow.
-/

open Manifold Metric SeibergWitten.VortexSurface Set Topology
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {w d : ℝ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L}
  {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}
  {ε δ μ B : ℝ} (N : AlignedField F A H P ν ε δ μ B) (s : FineScale w d)

/-- **The place where the barriers end.** It is the same on all components of the strip, and far
from the edges. -/
def AlignedField.barrierPlace : ℝ :=
  Classical.epsilon fun x => (∀ j, N.rayPlace s s.right j = x) ∧ μ * s.room ≤ -((1 - 2 * ε) * x)

/-- **The exchange of the handles with another line over `N`**, seen from one copy. The handles are
mixed by the matrix `m`. The fields are turned by the direction of `G`. The sign `τ` is `-1` for the
first copy and `1` for the second one. The other line has the pairs `(A', φ')`. -/
def AlignedField.exchangeSide (m : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) (τ : ℝ)
    (G : ExactField o) (A' φ' : ℝ → ℝ → M → ℍ[ℝ]) : ExchangeSide M g where
  handle i e := N.core (s.right + s.room) (edgeHandle i e)
  mixed e i j := m (edgeHandle i e) (edgeHandle j e) ≠ 0
  cosine y := τ * Real.cos (N.exchangeAngle s y)
  sine y := τ * Real.sin (N.exchangeAngle s y)
  v := N.exchangeUnit G.field
  cosine₁ x := τ * Real.cos (s.stripAngle ((1 - 2 * ε) / μ) (N.barrierPlace s) x)
  sine₁ x := τ * Real.sin (s.stripAngle ((1 - 2 * ε) / μ) (N.barrierPlace s) x)
  unit := -Complex.I
  form' := A'
  spinor' := φ'

omit [IsManifold (𝓡 3) ∞ M] in
/-- The gradient of a function of a function. -/
private theorem pathGradient_comp {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y} {f : M → ℝ}
    {h : ℝ → ℝ} {y : M} (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ) f y) {l : ℝ} (hh : HasDerivAt h l (f y)) :
    pathGradient e (fun _ z => h (f z)) 0 y = l • pathGradient e (fun _ => f) 0 y := by
  have h1 (k : Fin 3) : frameDeriv e k (fun z => h (f z)) y = l * frameDeriv e k f y := by
    have h2 := mfderiv_comp y (I' := 𝓘(ℝ)) (g := h) hh.differentiableAt.mdifferentiableAt hf
    change mfderiv (𝓡 3) 𝓘(ℝ) (h ∘ f) y (e k y) = _
    rw [h2, mfderiv_eq_fderiv, hh.hasFDerivAt.fderiv]
    exact mul_comm (frameDeriv e k f y) l
  refine pathGradient_eq_smul fun w => ?_
  simp only [VortexSurface.pathDeriv, h1, deriv_const, smul_eq_mul]
  ring

variable {m : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ} {τ : ℝ} {G : ExactField o}
  {A' φ' : ℝ → ℝ → M → ℍ[ℝ]}

/-- The handles are disjoint. -/
theorem AlignedField.disjoint_exchangeSide : Pairwise fun a b : Fin g × Bool =>
    Disjoint ((N.exchangeSide s m τ G A' φ').handle a.1 a.2).target
      ((N.exchangeSide s m τ G A' φ').handle b.1 b.2).target := fun a b hab => by
  refine (N.disjoint (i := edgeHandle a.1 a.2) (j := edgeHandle b.1 b.2) fun h => hab ?_).mono
    (inter_subset_left.trans subset_union_left) (inter_subset_left.trans subset_union_left)
  obtain ⟨h1, h2⟩ := edgeHandle_inj.1 h
  exact Prod.ext h1 h2

section

variable [T2Space M] (hB : s.right + s.room ≤ B)
include hB

/-- Off the handles nothing is exchanged. -/
theorem AlignedField.tsupport_exchangeSide_subset :
    tsupport (N.exchangeSide s m τ G A' φ').cosine ⊆
      ⋃ i, ⋃ e, ((N.exchangeSide s m τ G A' φ').handle i e).target := by
  refine (closure_mono (Function.support_mul_subset_right (fun _ => τ) _)).trans
    ((N.tsupport_cos_exchangeAngle_subset s hB).trans (iUnion_subset fun j => ?_))
  cases j with
  | inl i => exact subset_iUnion₂_of_subset i true subset_rfl
  | inr i => exact subset_iUnion₂_of_subset i false subset_rfl

/-- **The exchange is slow on the manifold**: its factors change like the angle. -/
theorem AlignedField.norm_gradient_exchangeSide_le (hτ : |τ| = 1) {K : ℝ} {y : M}
    (h : ‖pathGradient N.frame (fun _ => N.exchangeAngle s) 0 y‖ ≤ K) :
    ‖pathGradient N.frame (fun _ => (N.exchangeSide s m τ G A' φ').cosine) 0 y‖ ≤ K ∧
      ‖pathGradient N.frame (fun _ => (N.exchangeSide s m τ G A' φ').sine) 0 y‖ ≤ K := by
  have h1 := (N.contMDiff_exchangeAngle s hB).mdifferentiable (by simp) y
  have key {f : ℝ → ℝ} {l : ℝ} (hf : HasDerivAt f l (N.exchangeAngle s y)) (hl : |l| ≤ 1) :
      ‖pathGradient N.frame (fun _ z => τ * f (N.exchangeAngle s z)) 0 y‖ ≤ K := by
    rw [pathGradient_comp (h := fun x => τ * f x) h1 (hf.const_mul τ), norm_smul, Real.norm_eq_abs,
      abs_mul, hτ, one_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hl).trans h
  exact ⟨key (Real.hasDerivAt_cos _) (by rw [abs_neg]; exact Real.abs_sin_le_one _),
    key (Real.hasDerivAt_sin _) (Real.abs_cos_le_one _)⟩

end

/-- **The exchange is slow on the strip**: its factors change like the angle. -/
theorem AlignedField.abs_deriv_exchangeSide_le (hτ : |τ| = 1) {K x : ℝ}
    (h : |deriv (s.stripAngle ((1 - 2 * ε) / μ) (N.barrierPlace s)) x| ≤ K) :
    |deriv (N.exchangeSide s m τ G A' φ').cosine₁ x| ≤ K ∧
      |deriv (N.exchangeSide s m τ G A' φ').sine₁ x| ≤ K := by
  have h1 := ((s.contDiff_stripAngle ((1 - 2 * ε) / μ) (N.barrierPlace s)).differentiable (by simp)
    x).hasDerivAt
  have key {f : ℝ → ℝ} {l : ℝ}
      (hf : HasDerivAt f l (s.stripAngle ((1 - 2 * ε) / μ) (N.barrierPlace s) x)) (hl : |l| ≤ 1) :
      |deriv (fun x => τ * f (s.stripAngle ((1 - 2 * ε) / μ) (N.barrierPlace s) x)) x| ≤ K := by
    have h2 : HasDerivAt
        (fun x => τ * f (s.stripAngle ((1 - 2 * ε) / μ) (N.barrierPlace s) x)) _ x :=
      (hf.comp x h1).const_mul τ
    rw [h2.deriv, abs_mul, hτ, one_mul, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hl).trans h
  exact ⟨key (Real.hasDerivAt_cos _) (by rw [abs_neg]; exact Real.abs_sin_le_one _),
    key (Real.hasDerivAt_sin _) (Real.abs_cos_le_one _)⟩

end SeibergWitten.HeegaardPlug
