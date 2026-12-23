/-
The image of a product with a curve of the once-punctured torus which lies below all others.
-/
import Canon.Lemmas.Skein.TwicePuncturedDisc.PlumbingImages

/-!
# A curve below a link in a thickened surface

The product of the skein algebra of the once-punctured torus stacks one link above the other.  A
map of thickened surfaces which respects the vertical lines need not respect this product, since
the images of two curves can cross over points where the curves do not.  It does so when the image
of the lower curve lies below the image of the upper link over all these points.

## Main results

* `Skein.Punctured.map_thread_mul_aeval_slopeClass`: the image of the product.
-/

open scoped Manifold ContDiff
open Set Polynomial

namespace Skein.Punctured

/-- **The image of a product with a low curve.**  Let `Θ (x, h) = (Φ x, z x + σ h)` be a smooth,
injective, orientation-preserving map from the thickened punctured torus to a thickened surface,
with `σ` smooth of positive derivative.  Let the vertical bands over the curves `proj ∘ c i` at the
heights `[m i - r i, m i + r i]` be a family of bands, and let `c'` be a lift of a simple closed
curve which advances by `w' ≠ 0`, with a vertical band at the lower heights `[m' - r', m' + r']`.
If the images of the bands of the family are above the image of the last band wherever the image
curves meet, the homomorphism induced by `Θ` respects the product of a threading along the family
and a polynomial in the class of slope `w'`. -/
theorem map_thread_mul_aeval_slopeClass
    {o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus}
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {F' : Type*} [TopologicalSpace F'] [ChartedSpace H' F'] [IsManifold I' ∞ F'] [T2Space F']
    {o₂ : Manifold.Orientation I' F'} {R : Type*} [CommRing R] {A : Rˣ}
    {Θ : Surface.puncturedTorus × ℝ → F' × ℝ} {Φ : Surface.puncturedTorus → F'}
    {z : Surface.puncturedTorus → ℝ} {σ : ℝ → ℝ}
    (hΘ : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (I'.prod 𝓘(ℝ, ℝ)) ∞ Θ)
    (hinj : Function.Injective Θ)
    (ho : (thickenedOrientation o').Preserves (thickenedOrientation o₂) Θ)
    (hform : ∀ x h, Θ (x, h) = (Φ x, z x + σ h)) (hσ : ContDiff ℝ ∞ σ)
    (hσ' : ∀ h, 0 < deriv σ h) {n : ℕ} {c : Fin n → ℝ → ℝ × ℝ} {m r : Fin n → ℝ}
    (hr : ∀ i, 0 < r i)
    (hb₁ : IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      fun i => verticalBand (fun s => proj (c i s)) (fun _ => m i) (r i))
    {c' : ℝ → ℝ × ℝ} {w' : ℤ × ℤ} (hc' : IsPLoop c' w') (hw' : w' ≠ 0) {m' r' : ℝ}
    (hr' : 0 < r') (hm : ∀ i, m' + r' < m i - r i)
    (habove : ∀ i s s', Φ (proj (c i s)) = Φ (proj (c' s')) →
      z (proj (c' s')) + σ (m' + r') < z (proj (c i s)) + σ (m i - r i))
    (P : Fin n → R[X]) (q : R[X]) :
    SkeinModule.map (thickenedOrientation o') (thickenedOrientation o₂) R A Θ
        (threadFamily (thickenedOrientation o') A P
            (fun i => verticalBand (fun s => proj (c i s)) (fun _ => m i) (r i)) *
          aeval (slopeClass o' R A w') q) =
      SkeinModule.map (thickenedOrientation o') (thickenedOrientation o₂) R A Θ
          (threadFamily (thickenedOrientation o') A P
            fun i => verticalBand (fun s => proj (c i s)) (fun _ => m i) (r i)) *
        SkeinModule.map (thickenedOrientation o') (thickenedOrientation o₂) R A Θ
          (aeval (slopeClass o' R A w') q) := by
  have hmono : StrictMono σ := strictMono_of_deriv_pos hσ'
  have hb₂ := hc'.isBandFamily_verticalBand_proj m' hr'
  -- upstairs: the product is the threading along all the bands together
  have hup : ∀ (i : Fin n) (j : Fin 1) (s t s' t' : ℝ), |t| ≤ 1 → |t'| ≤ 1 →
      (verticalBand (fun s => proj (c i s)) (fun _ => m i) (r i) (s, t)).1 =
        (verticalBand (fun s => proj (c' s)) (fun _ => m') r' (s', t')).1 →
      (verticalBand (fun s => proj (c' s)) (fun _ => m') r' (s', t')).2 <
        (verticalBand (fun s => proj (c i s)) (fun _ => m i) (r i) (s, t)).2 := by
    intro i _ s t s' t' ht ht' _
    rw [abs_le] at ht ht'
    simp only [verticalBand_apply]
    nlinarith [mul_le_mul_of_nonneg_left ht'.2 hr'.le, mul_le_mul_of_nonneg_left ht.1 (hr i).le,
      hm i]
  have hbb := hb₁.append_of_above hb₂ hup
  rw [← thread_verticalBand_proj o' A hc' hw' m' hr' q, ← thread_append_of_above o' A hb₁ hb₂ hup]
  -- the bands as one family of vertical bands
  set γ : Fin (n + 1) → ℝ → Surface.puncturedTorus :=
    Fin.append (fun i s => proj (c i s)) (fun _ : Fin 1 => fun s => proj (c' s)) with hγ
  set mm : Fin (n + 1) → ℝ := Fin.append m (fun _ : Fin 1 => m') with hmm
  set rr : Fin (n + 1) → ℝ := Fin.append r (fun _ : Fin 1 => r') with hrr
  have hfam : Fin.append (fun i => verticalBand (fun s => proj (c i s)) (fun _ => m i) (r i))
      (fun _ : Fin 1 => verticalBand (fun s => proj (c' s)) (fun _ => m') r') =
      fun k => verticalBand (γ k) (fun _ => mm k) (rr k) := by
    funext k
    induction k using Fin.addCases with
    | left i => simp only [hγ, hmm, hrr, Fin.append_left]
    | right j => simp only [hγ, hmm, hrr, Fin.append_right]
  have hrr0 : ∀ k, 0 < rr k := by
    intro k
    induction k using Fin.addCases with
    | left i => simpa only [hrr, Fin.append_left] using hr i
    | right j => simpa only [hrr, Fin.append_right] using hr'
  rw [hfam] at hbb ⊢
  rw [SkeinModule.map_thread_verticalBand hΘ hinj ho hform hσ hσ' hrr0 hbb,
    SkeinModule.map_thread_verticalBand hΘ hinj ho hform hσ hσ' hr hb₁,
    SkeinModule.map_thread_verticalBand hΘ hinj ho hform hσ hσ'
      (γ := fun _ : Fin 1 => fun s => proj (c' s)) (m := fun _ => m') (r := fun _ => r')
      (fun _ => hr') hb₂]
  -- downstairs: split the family again
  have hfam' : (fun k => verticalBand (fun s => Φ (γ k s))
      (fun s => z (γ k s) + (σ (mm k + rr k) + σ (mm k - rr k)) / 2)
      ((σ (mm k + rr k) - σ (mm k - rr k)) / 2)) =
      Fin.append (fun i => verticalBand (fun s => Φ (proj (c i s)))
          (fun s => z (proj (c i s)) + (σ (m i + r i) + σ (m i - r i)) / 2)
          ((σ (m i + r i) - σ (m i - r i)) / 2))
        (fun _ : Fin 1 => verticalBand (fun s => Φ (proj (c' s)))
          (fun s => z (proj (c' s)) + (σ (m' + r') + σ (m' - r')) / 2)
          ((σ (m' + r') - σ (m' - r')) / 2)) := by
    funext k
    induction k using Fin.addCases with
    | left i => simp only [hγ, hmm, hrr, Fin.append_left]
    | right j => simp only [hγ, hmm, hrr, Fin.append_right]
  rw [hfam']
  refine thread_append_of_above o₂ A
    (isBandFamily_verticalBand_map hΘ hinj ho hform hσ hσ' hr hb₁)
    (isBandFamily_verticalBand_map hΘ hinj ho hform hσ hσ'
      (γ := fun _ : Fin 1 => fun s => proj (c' s)) (m := fun _ => m') (r := fun _ => r')
      (fun _ => hr') hb₂) ?_ _ _
  intro i _ s t s' t' ht ht' heq
  have h1 := habove i s s' heq
  rw [abs_le] at ht ht'
  have hρ : 0 < (σ (m i + r i) - σ (m i - r i)) / 2 :=
    half_pos (sub_pos.2 (hmono (by linarith [hr i])))
  have hρ' : 0 < (σ (m' + r') - σ (m' - r')) / 2 :=
    half_pos (sub_pos.2 (hmono (by linarith)))
  simp only [verticalBand_apply]
  nlinarith [mul_le_mul_of_nonneg_left ht'.2 hρ'.le, mul_le_mul_of_nonneg_left ht.1 hρ.le]

end Skein.Punctured
