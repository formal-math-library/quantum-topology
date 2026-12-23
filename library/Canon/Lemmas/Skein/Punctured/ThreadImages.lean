/-
Threading along curves of the once-punctured torus, and their images in a thickened surface.
-/
import Canon.Lemmas.Skein.Punctured.Classify
import Canon.Lemmas.Skein.Punctured.ClassifyIsotopy
import Canon.Lemmas.Skein.ThickenedImages
import Canon.Lemmas.Skein.TwicePuncturedDiscAlgebra

/-!
# Threading along curves of the once-punctured torus and their images

In the skein algebra of the once-punctured torus, threading a polynomial along the vertical band
of constant height over a simple closed curve whose lift advances by `w ≠ 0` is evaluating the
polynomial at the class of the curve of slope `w`.

Let `Θ (x, h) = (Φ x, z x + σ h)` be a smooth, injective, orientation-preserving map from the
thickened punctured torus to a thickened surface, `σ` having positive derivative.  The induced
homomorphism of skein modules sends a polynomial in the class of the curve of slope `w` to the
threading of the polynomial along a vertical band over the image under `Φ` of any curve whose
lift advances by `w`, and the product of polynomials in two such classes to the product of the
two threadings, when the image of the first band lies above the image of the second.

## Main results

* `Skein.Punctured.thread_verticalBand_proj`: threading along a curve of the punctured torus.
* `Skein.Punctured.map_aeval_slopeClass`: the image of a polynomial in the class of a curve.
* `Skein.Punctured.map_aeval_slopeClass_mul`: the image of a product of two such polynomials.
-/

open scoped Manifold ContDiff
open Set Polynomial

namespace Skein.Punctured

/-- The curve of the punctured torus covered by a lifted curve has nowhere vanishing velocity. -/
theorem IsPLoop.mfderiv_proj_ne_zero {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ} (hc : IsPLoop c w) (s : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (fun s => proj (c s)) s ≠ 0 := by
  intro h0
  have h1 := hc.injective_mfderiv_proj s
  rw [h0] at h1
  exact (one_ne_zero : (1 : ℝ) ≠ 0) (h1 rfl)

/-- Two parameters of a lifted curve with the same point of the punctured torus differ by an
integer. -/
theorem IsPLoop.proj_eq_imp {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ} (hc : IsPLoop c w) {s s' : ℝ}
    (h : proj (c s) = proj (c s')) : ∃ k : ℤ, s' = s + k :=
  hc.2.2.2.2 s s' ((proj_eq_proj_iff (hc.2.2.2.1 s) (hc.2.2.2.1 s')).1 h)

/-- The vertical band of constant height over the curve of the punctured torus covered by a
lifted curve is a band. -/
theorem IsPLoop.isBandFamily_verticalBand_proj {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ} (hc : IsPLoop c w)
    (m : ℝ) {r : ℝ} (hr : 0 < r) :
    IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      fun _ : Fin 1 => verticalBand (fun s => proj (c s)) (fun _ => m) r :=
  isBandFamily_verticalBand_const (γ := fun _ : Fin 1 => fun s => proj (c s)) (m := fun _ => m)
    (r := fun _ => r) (fun _ => hr) (fun _ => hc.contMDiff_proj) (fun _ => hc.proj_add_one)
    (fun _ => hc.mfderiv_proj_ne_zero) (fun _ _ _ h => hc.proj_eq_imp h)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (fun _ _ => BoundarylessManifold.isInteriorPoint)

section Thread

variable (o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus)
  {R : Type*} [CommRing R] (A : Rˣ)

/-- **Threading along a curve of the punctured torus.**  Threading a polynomial along the
vertical band of constant height `m` and half-height `r > 0` over the simple closed curve covered
by a lifted curve which advances by `w ≠ 0` is evaluating the polynomial at the class of the
curve of slope `w`. -/
theorem thread_verticalBand_proj {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ} (hc : IsPLoop c w) (hw : w ≠ 0)
    (m : ℝ) {r : ℝ} (hr : 0 < r) (p : R[X]) :
    threadFamily (thickenedOrientation o') A (fun _ : Fin 1 => p)
        (fun _ => verticalBand (fun s => proj (c s)) (fun _ => m) r) =
      aeval (slopeClass o' R A w) p := by
  rw [thread_verticalBand_const o' A hc.contMDiff_proj hc.proj_add_one hc.mfderiv_proj_ne_zero
    (fun _ _ h => hc.proj_eq_imp h) (fun _ => BoundarylessManifold.isInteriorPoint) m hr p,
    ← hc.pClass_eq_slopeClass o' R A hw, pClass, pSet_single]

end Thread

section Image

variable {o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {F' : Type*} [TopologicalSpace F'] [ChartedSpace H' F'] [IsManifold I' ∞ F']
  {o₂ : Manifold.Orientation I' F'} {R : Type*} [CommRing R] {A : Rˣ}
  {Θ : Surface.puncturedTorus × ℝ → F' × ℝ} {Φ : Surface.puncturedTorus → F'}
  {z : Surface.puncturedTorus → ℝ} {σ : ℝ → ℝ}

/-- **The image of a polynomial in the class of a curve of the punctured torus.**  Let
`Θ (x, h) = (Φ x, z x + σ h)` be a smooth, injective, orientation-preserving map from the
thickened punctured torus to a thickened surface, with `σ` smooth of positive derivative, and let
`c` be the lift of a simple closed curve which advances by `w ≠ 0`.  The homomorphism induced by
`Θ` sends a polynomial `p` evaluated at the class of the curve of slope `w` to the threading of
`p` along the vertical band over the curve `Φ ∘ proj ∘ c` with the heights `z ∘ proj ∘ c` plus
the midpoint of `σ (m - r)` and `σ (m + r)`, and half the distance of these two numbers as
half-height, for any `m` and `r > 0`. -/
theorem map_aeval_slopeClass [T2Space F']
    (hΘ : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (I'.prod 𝓘(ℝ, ℝ)) ∞ Θ)
    (hinj : Function.Injective Θ)
    (ho : (thickenedOrientation o').Preserves (thickenedOrientation o₂) Θ)
    (hform : ∀ x h, Θ (x, h) = (Φ x, z x + σ h)) (hσ : ContDiff ℝ ∞ σ)
    (hσ' : ∀ h, 0 < deriv σ h) {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ} (hc : IsPLoop c w) (hw : w ≠ 0)
    (m : ℝ) {r : ℝ} (hr : 0 < r) (p : R[X]) :
    SkeinModule.map (thickenedOrientation o') (thickenedOrientation o₂) R A Θ
        (aeval (slopeClass o' R A w) p) =
      threadFamily (thickenedOrientation o₂) A (fun _ : Fin 1 => p) fun _ =>
        verticalBand (fun s => Φ (proj (c s)))
          (fun s => z (proj (c s)) + (σ (m + r) + σ (m - r)) / 2)
          ((σ (m + r) - σ (m - r)) / 2) := by
  rw [← thread_verticalBand_proj o' A hc hw m hr p]
  exact SkeinModule.map_thread_verticalBand hΘ hinj ho hform hσ hσ'
    (γ := fun _ : Fin 1 => fun s => proj (c s)) (m := fun _ => m) (r := fun _ => r)
    (fun _ => hr) (hc.isBandFamily_verticalBand_proj m hr) _

/-- **The image of a product of polynomials in the classes of two curves of the punctured
torus.**  Let `Θ (x, h) = (Φ x, z x + σ h)` be a smooth, injective, orientation-preserving map
from the thickened punctured torus to a thickened surface, with `σ` smooth of positive
derivative, and let `c`, `c'` be lifts of simple closed curves which advance by `w ≠ 0` and
`w' ≠ 0`.  Take the vertical band over `proj ∘ c` at the heights `[m - r, m + r]` and the one
over `proj ∘ c'` at the lower heights `[m' - r', m' + r']`.  If the image of the first band is
above the image of the second wherever the image curves meet, the homomorphism induced by `Θ`
sends the product of `p` evaluated at the class of slope `w` and `q` evaluated at the class of
slope `w'` to the product of the threading of `p` along the vertical band over `Φ ∘ proj ∘ c`
and the threading of `q` along the vertical band over `Φ ∘ proj ∘ c'`. -/
theorem map_aeval_slopeClass_mul [T2Space F']
    (hΘ : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (I'.prod 𝓘(ℝ, ℝ)) ∞ Θ)
    (hinj : Function.Injective Θ)
    (ho : (thickenedOrientation o').Preserves (thickenedOrientation o₂) Θ)
    (hform : ∀ x h, Θ (x, h) = (Φ x, z x + σ h)) (hσ : ContDiff ℝ ∞ σ)
    (hσ' : ∀ h, 0 < deriv σ h) {c c' : ℝ → ℝ × ℝ} {w w' : ℤ × ℤ} (hc : IsPLoop c w)
    (hc' : IsPLoop c' w') (hw : w ≠ 0) (hw' : w' ≠ 0) {m m' r r' : ℝ} (hr : 0 < r)
    (hr' : 0 < r') (hm : m' + r' < m - r)
    (habove : ∀ s s', Φ (proj (c s)) = Φ (proj (c' s')) →
      z (proj (c' s')) + σ (m' + r') < z (proj (c s)) + σ (m - r)) (p q : R[X]) :
    SkeinModule.map (thickenedOrientation o') (thickenedOrientation o₂) R A Θ
        (aeval (slopeClass o' R A w) p * aeval (slopeClass o' R A w') q) =
      threadFamily (thickenedOrientation o₂) A (fun _ : Fin 1 => p) (fun _ =>
          verticalBand (fun s => Φ (proj (c s)))
            (fun s => z (proj (c s)) + (σ (m + r) + σ (m - r)) / 2)
            ((σ (m + r) - σ (m - r)) / 2)) *
        threadFamily (thickenedOrientation o₂) A (fun _ : Fin 1 => q) fun _ =>
          verticalBand (fun s => Φ (proj (c' s)))
            (fun s => z (proj (c' s)) + (σ (m' + r') + σ (m' - r')) / 2)
            ((σ (m' + r') - σ (m' - r')) / 2) := by
  have hmono : StrictMono σ := strictMono_of_deriv_pos hσ'
  have hb₁ := hc.isBandFamily_verticalBand_proj m hr
  have hb₂ := hc'.isBandFamily_verticalBand_proj m' hr'
  -- upstairs: the product is the threading along the two bands together
  have hup : ∀ (i j : Fin 1) (s t s' t' : ℝ), |t| ≤ 1 → |t'| ≤ 1 →
      (verticalBand (fun s => proj (c s)) (fun _ => m) r (s, t)).1 =
        (verticalBand (fun s => proj (c' s)) (fun _ => m') r' (s', t')).1 →
      (verticalBand (fun s => proj (c' s)) (fun _ => m') r' (s', t')).2 <
        (verticalBand (fun s => proj (c s)) (fun _ => m) r (s, t)).2 := by
    intro _ _ s t s' t' ht ht' _
    rw [abs_le] at ht ht'
    simp only [verticalBand_apply]
    nlinarith [mul_le_mul_of_nonneg_left ht'.2 hr'.le, mul_le_mul_of_nonneg_left ht.1 hr.le]
  have hbb := hb₁.append_of_above hb₂ hup
  rw [← thread_verticalBand_proj o' A hc hw m hr p,
    ← thread_verticalBand_proj o' A hc' hw' m' hr' q, ← thread_append_of_above o' A hb₁ hb₂ hup]
  -- the two bands as one family of vertical bands
  set γ : Fin (1 + 1) → ℝ → Surface.puncturedTorus :=
    Fin.append (fun _ : Fin 1 => fun s => proj (c s)) (fun _ : Fin 1 => fun s => proj (c' s))
    with hγ
  set mm : Fin (1 + 1) → ℝ := Fin.append (fun _ : Fin 1 => m) (fun _ : Fin 1 => m') with hmm
  set rr : Fin (1 + 1) → ℝ := Fin.append (fun _ : Fin 1 => r) (fun _ : Fin 1 => r') with hrr
  have hfam : Fin.append (fun _ : Fin 1 => verticalBand (fun s => proj (c s)) (fun _ => m) r)
      (fun _ : Fin 1 => verticalBand (fun s => proj (c' s)) (fun _ => m') r') =
      fun k => verticalBand (γ k) (fun _ => mm k) (rr k) := by
    funext k
    induction k using Fin.addCases with
    | left i => simp only [hγ, hmm, hrr, Fin.append_left]
    | right j => simp only [hγ, hmm, hrr, Fin.append_right]
  have hrr0 : ∀ k, 0 < rr k := by
    intro k
    induction k using Fin.addCases with
    | left i => simpa only [hrr, Fin.append_left] using hr
    | right j => simpa only [hrr, Fin.append_right] using hr'
  rw [hfam] at hbb ⊢
  rw [SkeinModule.map_thread_verticalBand hΘ hinj ho hform hσ hσ' hrr0 hbb]
  -- downstairs: split the family again
  have hfam' : (fun k => verticalBand (fun s => Φ (γ k s))
      (fun s => z (γ k s) + (σ (mm k + rr k) + σ (mm k - rr k)) / 2)
      ((σ (mm k + rr k) - σ (mm k - rr k)) / 2)) =
      Fin.append (fun _ : Fin 1 => verticalBand (fun s => Φ (proj (c s)))
          (fun s => z (proj (c s)) + (σ (m + r) + σ (m - r)) / 2) ((σ (m + r) - σ (m - r)) / 2))
        (fun _ : Fin 1 => verticalBand (fun s => Φ (proj (c' s)))
          (fun s => z (proj (c' s)) + (σ (m' + r') + σ (m' - r')) / 2)
          ((σ (m' + r') - σ (m' - r')) / 2)) := by
    funext k
    induction k using Fin.addCases with
    | left i => simp only [hγ, hmm, hrr, Fin.append_left]
    | right j => simp only [hγ, hmm, hrr, Fin.append_right]
  rw [hfam']
  refine thread_append_of_above o₂ A
    (isBandFamily_verticalBand_map hΘ hinj ho hform hσ hσ'
      (γ := fun _ : Fin 1 => fun s => proj (c s)) (m := fun _ => m) (r := fun _ => r)
      (fun _ => hr) hb₁)
    (isBandFamily_verticalBand_map hΘ hinj ho hform hσ hσ'
      (γ := fun _ : Fin 1 => fun s => proj (c' s)) (m := fun _ => m') (r := fun _ => r')
      (fun _ => hr') hb₂) ?_ _ _
  intro _ _ s t s' t' ht ht' heq
  have h1 := habove s s' heq
  rw [abs_le] at ht ht'
  have hρ : 0 < (σ (m + r) - σ (m - r)) / 2 :=
    half_pos (sub_pos.2 (hmono (by linarith)))
  have hρ' : 0 < (σ (m' + r') - σ (m' - r')) / 2 :=
    half_pos (sub_pos.2 (hmono (by linarith)))
  simp only [verticalBand_apply]
  nlinarith [mul_le_mul_of_nonneg_left ht'.2 hρ'.le, mul_le_mul_of_nonneg_left ht.1 hρ.le]

end Image

end Skein.Punctured
