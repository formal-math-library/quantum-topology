/-
Images of the curves of the once-punctured torus under a map of thickened surfaces given in the
plane.
-/
import Canon.Lemmas.Skein.Punctured.ThreadImages
import Canon.Lemmas.Skein.TwicePuncturedDisc.Loops
import Canon.Lemmas.Skein.TwicePuncturedDisc.PlumbingDescent

/-!
# Images of the curves of the punctured torus in the thickened twice-punctured disc

Let `F`, `g`, `φ` be data in the plane defining a smooth, injective, orientation-preserving map
`Skein.TwicePuncturedDisc.plumbingMap F g φ` from the thickened once-punctured torus to the
thickened twice-punctured disc.  The induced homomorphism of skein modules sends a polynomial in
the class of the curve of slope `w` to the threading of the polynomial along the vertical band
over the plane curve `F ∘ c`, with the heights `g ∘ c` shifted by a constant, for any lift `c`
of a simple closed curve that advances by `w`; and it sends the product of polynomials in two
such classes to the product of the two threadings when the first band lies above the second.

## Main results

* `Skein.TwicePuncturedDisc.IsPlumbingData.isBandFamily_verticalBand_image`: the vertical band
  over `F ∘ c` is a band.
* `Skein.TwicePuncturedDisc.IsPlumbingData.map_aeval_slopeClass`: the image of a polynomial in
  the class of a curve.
* `Skein.TwicePuncturedDisc.IsPlumbingData.map_aeval_slopeClass_mul`: the image of a product of
  polynomials in the classes of two curves.
-/

open scoped Manifold ContDiff
open Set Polynomial TopologicalSpace

namespace Skein.TwicePuncturedDisc.IsPlumbingData

open Skein.Punctured

variable {F : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {g : ℝ × ℝ → ℝ} {φ : ℝ → ℝ}

/-- At the chosen point of the plane over the point under `q`, the map `F` takes the same value
as at `q`. -/
theorem fst_planeLift_proj (h : IsPlumbingData F g φ) {q : ℝ × ℝ} (hq : q ∉ lattice) :
    F (planeLift (proj q)) = F q :=
  h.fst_eq_of_sub_mem hq ((proj_eq_proj_iff (planeLift_notMem _) hq).1 (proj_planeLift _))

/-- At the chosen point of the plane over the point under `q`, the height `g` takes the same
value as at `q`. -/
theorem snd_planeLift_proj (h : IsPlumbingData F g φ) {q : ℝ × ℝ} (hq : q ∉ lattice) :
    g (planeLift (proj q)) = g q :=
  h.snd_eq_of_sub_mem hq ((proj_eq_proj_iff (planeLift_notMem _) hq).1 (proj_planeLift _))

/-- **The band over the image of a curve.**  For a lift `c` of a simple closed curve of the
punctured torus, the vertical band over the plane curve `F ∘ c` at the heights `g ∘ c` plus the
midpoint of `φ (m - r)` and `φ (m + r)`, with half the distance of these two numbers as
half-height, is a band of the thickened twice-punctured disc: it is the image under
`plumbingMap F g φ` of the vertical band over the curve at the heights `[m - r, m + r]`. -/
theorem isBandFamily_verticalBand_image (h : IsPlumbingData F g φ) {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ}
    (hc : IsPLoop c w) (m : ℝ) {r : ℝ} (hr : 0 < r) :
    IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ)) fun _ : Fin 1 =>
      verticalBand (fun s => toDisc (F (c s)))
        (fun s => g (c s) + (φ (m + r) + φ (m - r)) / 2) ((φ (m + r) - φ (m - r)) / 2) := by
  have key := isBandFamily_verticalBand_map
    (o := Surface.torusOrientation.restrictOpens Surface.puncturedTorus) (o' := orientation)
    h.contMDiff h.injective h.preserves
    (Φ := fun x => toDisc (F (planeLift x))) (z := fun x => g (planeLift x)) (fun _ _ => rfl)
    h.contDiff_height h.deriv_height_pos (γ := fun _ : Fin 1 => fun s => proj (c s))
    (m := fun _ => m) (r := fun _ => r) (fun _ => hr) (hc.isBandFamily_verticalBand_proj m hr)
  simpa only [h.fst_planeLift_proj (hc.2.2.2.1 _), h.snd_planeLift_proj (hc.2.2.2.1 _)] using key

variable {R : Type*} [CommRing R] {A : Rˣ}

/-- **The image of a polynomial in the class of a curve.**  For a lift `c` of a simple closed
curve of the punctured torus which advances by `w ≠ 0`, the homomorphism of skein modules induced
by `plumbingMap F g φ` sends a polynomial `p` evaluated at the class of the curve of slope `w` to
the threading of `p` along the vertical band over the plane curve `F ∘ c`, at the heights
`g ∘ c` plus the midpoint of `φ (m - r)` and `φ (m + r)`, with half the distance of these two
numbers as half-height, for any `m` and `r > 0`. -/
theorem map_aeval_slopeClass (h : IsPlumbingData F g φ) {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ}
    (hc : IsPLoop c w) (hw : w ≠ 0) (m : ℝ) {r : ℝ} (hr : 0 < r) (p : R[X]) :
    SkeinModule.map
        (thickenedOrientation (Surface.torusOrientation.restrictOpens Surface.puncturedTorus))
        (thickenedOrientation orientation) R A (plumbingMap F g φ)
        (aeval (slopeClass (Surface.torusOrientation.restrictOpens Surface.puncturedTorus)
          R A w) p) =
      threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => p) fun _ =>
        verticalBand (fun s => toDisc (F (c s)))
          (fun s => g (c s) + (φ (m + r) + φ (m - r)) / 2) ((φ (m + r) - φ (m - r)) / 2) := by
  have key := Skein.Punctured.map_aeval_slopeClass (R := R) (A := A) h.contMDiff h.injective
    h.preserves (Φ := fun x => toDisc (F (planeLift x))) (z := fun x => g (planeLift x))
    (fun _ _ => rfl) h.contDiff_height h.deriv_height_pos hc hw m hr p
  simpa only [h.fst_planeLift_proj (hc.2.2.2.1 _), h.snd_planeLift_proj (hc.2.2.2.1 _)] using key

/-- **The image of a product of polynomials in the classes of two curves.**  Let `c`, `c'` be
lifts of simple closed curves of the punctured torus which advance by `w ≠ 0` and `w' ≠ 0`, and
take the vertical band over the first at the heights `[m - r, m + r]` and over the second at the
lower heights `[m' - r', m' + r']`.  Suppose that wherever the plane curves `F ∘ c` and `F ∘ c'`
meet, the image of the first band is above the image of the second.  Then the homomorphism
induced by `plumbingMap F g φ` sends the product of `p` evaluated at the class of slope `w` and
`q` evaluated at the class of slope `w'` to the product of the threading of `p` along the
vertical band over `F ∘ c` and the threading of `q` along the vertical band over `F ∘ c'`. -/
theorem map_aeval_slopeClass_mul (h : IsPlumbingData F g φ) {c c' : ℝ → ℝ × ℝ} {w w' : ℤ × ℤ}
    (hc : IsPLoop c w) (hc' : IsPLoop c' w') (hw : w ≠ 0) (hw' : w' ≠ 0) {m m' r r' : ℝ}
    (hr : 0 < r) (hr' : 0 < r') (hm : m' + r' < m - r)
    (habove : ∀ s s', F (c s) = F (c' s') → g (c' s') + φ (m' + r') < g (c s) + φ (m - r))
    (p q : R[X]) :
    SkeinModule.map
        (thickenedOrientation (Surface.torusOrientation.restrictOpens Surface.puncturedTorus))
        (thickenedOrientation orientation) R A (plumbingMap F g φ)
        (aeval (slopeClass (Surface.torusOrientation.restrictOpens Surface.puncturedTorus)
            R A w) p *
          aeval (slopeClass (Surface.torusOrientation.restrictOpens Surface.puncturedTorus)
            R A w') q) =
      threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => p) (fun _ =>
          verticalBand (fun s => toDisc (F (c s)))
            (fun s => g (c s) + (φ (m + r) + φ (m - r)) / 2) ((φ (m + r) - φ (m - r)) / 2)) *
        threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => q) fun _ =>
          verticalBand (fun s => toDisc (F (c' s)))
            (fun s => g (c' s) + (φ (m' + r') + φ (m' - r')) / 2)
            ((φ (m' + r') - φ (m' - r')) / 2) := by
  have key := Skein.Punctured.map_aeval_slopeClass_mul (R := R) (A := A) h.contMDiff h.injective
    h.preserves (Φ := fun x => toDisc (F (planeLift x))) (z := fun x => g (planeLift x))
    (fun _ _ => rfl) h.contDiff_height h.deriv_height_pos hc hc' hw hw' hr hr' hm
    (fun s s' heq => ?_) p q
  · simpa only [h.fst_planeLift_proj (hc.2.2.2.1 _), h.snd_planeLift_proj (hc.2.2.2.1 _),
      h.fst_planeLift_proj (hc'.2.2.2.1 _), h.snd_planeLift_proj (hc'.2.2.2.1 _)] using key
  · simp only [h.fst_planeLift_proj (hc.2.2.2.1 _), h.snd_planeLift_proj (hc.2.2.2.1 _),
      h.fst_planeLift_proj (hc'.2.2.2.1 _), h.snd_planeLift_proj (hc'.2.2.2.1 _)] at heq ⊢
    exact habove s s' (toDisc_injOn (h.mem_interior _ (hc.2.2.2.1 _))
      (h.mem_interior _ (hc'.2.2.2.1 _)) heq)

end Skein.TwicePuncturedDisc.IsPlumbingData
