/-
Threading along graphs over flat ribbons of the once-punctured torus.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.Crossing
import Canon.Lemmas.Skein.ChebyshevFrobenius.GraphRibbon
import Canon.Lemmas.Skein.Punctured.Classify
import Canon.Lemmas.Skein.Punctured.Line

/-!
# Graphs over flat ribbons of the once-punctured torus

A flat ribbon of the once-punctured torus of slope `±w` (`Skein.KCF.IsFlatRibbon`) carries, for
every smooth height of period `1`, a band of the thickened torus: the graph of the height.  For a
primitive `w`, threading a polynomial along such a graph evaluates the polynomial at the class of
the curve of slope `w`, and threading two polynomials along two graphs, the first above the
second wherever the ribbons meet, gives the product of the two values.

## Main results

* `Skein.KCF.IsFlatRibbon.curveClass_core`: the class of the centre line of a flat ribbon.
* `Skein.KCF.IsFlatRibbon.isBandFamily_graph`, `Skein.KCF.IsFlatRibbon.isBandFamily_graph_pair`:
  the graphs are families of bands.
* `Skein.KCF.IsFlatRibbon.thread_graph`, `Skein.KCF.IsFlatRibbon.thread_graph_pair`: the
  threadings along one graph and along two graphs.
-/

open Set Polynomial
open scoped Manifold ContDiff

noncomputable section

namespace Skein.KCF.IsFlatRibbon

variable {τ τ' : ℝ × ℝ → Surface.puncturedTorus} {w w' : ℤ × ℤ} {g g' : ℝ × ℝ → ℝ}

/-- The class of the centre line of a flat ribbon of slope `±w`, with `w` primitive, is the class
of the curve of slope `w`. -/
theorem curveClass_core (o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus)
    (R : Type*) [CommRing R] (A : Rˣ) (hw : IsCoprime w.1 w.2) (hτ : IsFlatRibbon τ w) :
    curveClass o' R A (range fun s : ℝ => τ (s, 0)) = Punctured.slopeClass o' R A w := by
  obtain ⟨-, c, v, hv, hc, hcore⟩ := hτ
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact not_isCoprime_zero_zero hw
  have key : v ≠ 0 → curveClass o' R A (range fun s : ℝ => τ (s, 0)) =
      Punctured.slopeClass o' R A v := fun hv0 => by
    rw [← hc.pClass_eq_slopeClass o' R A hv0, hcore]
    unfold Punctured.pClass
    congr 1
    ext x
    simp [Punctured.pSet]
  rcases hv with rfl | rfl
  · exact key hw0
  · rw [key (neg_ne_zero.2 hw0), Punctured.slopeClass_neg o' R A hw]

/-- The graph of a smooth height of period `1` over a flat ribbon is a band of the thickened
punctured torus. -/
theorem isBandFamily_graph (hτ : IsFlatRibbon τ w) (hg : ContDiff ℝ ∞ g)
    (hper : ∀ s u, g (s + 1, u) = g (s, u)) :
    IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) fun _ : Fin 1 => fun q => (τ q, g q) :=
  isBandFamily_graphRibbon hτ.1 (fun _ => hg) fun _ => hper

/-- The graphs of two smooth heights of period `1` over two flat ribbons, the first above the
second wherever the ribbons meet, form a family of bands of the thickened punctured torus. -/
theorem isBandFamily_graph_pair (hτ : IsFlatRibbon τ w) (hτ' : IsFlatRibbon τ' w')
    (hg : ContDiff ℝ ∞ g) (hg' : ContDiff ℝ ∞ g') (hper : ∀ s u, g (s + 1, u) = g (s, u))
    (hper' : ∀ s u, g' (s + 1, u) = g' (s, u))
    (habove : ∀ p q : ℝ × ℝ, |p.2| ≤ 1 → |q.2| ≤ 1 → τ p = τ' q → g' q < g p) :
    IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      ![fun q => (τ q, g q), fun q => (τ' q, g' q)] :=
  isBandFamily_graphRibbon_pair hτ.1 hτ'.1 hg hg' hper hper' habove

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- **Threading along a graph over a flat ribbon.**  Threading a polynomial along the graph of a
smooth height of period `1` over a flat ribbon of slope `±w`, with `w` primitive, is evaluating
the polynomial at the class of the curve of slope `w`. -/
theorem thread_graph (hw : IsCoprime w.1 w.2) (hτ : IsFlatRibbon τ w) (hg : ContDiff ℝ ∞ g)
    (hper : ∀ s u, g (s + 1, u) = g (s, u)) (p : R[X]) :
    threadFamily (thickenedOrientation torusOr) A (fun _ : Fin 1 => p) (fun _ q => (τ q, g q)) =
      aeval (Punctured.slopeClass torusOr R A w) p := by
  rw [← hτ.curveClass_core torusOr R A hw]
  exact thread_graphRibbon torusOr A hτ.1 hg hper p

/-- **Threading along two graphs over flat ribbons.**  Threading two polynomials along the graphs
of two smooth heights of period `1` over flat ribbons of primitive slopes `±w` and `±w'`, the
first graph above the second wherever the ribbons meet, is the product of the values of the
polynomials at the classes of the curves of slopes `w` and `w'`. -/
theorem thread_graph_pair (hw : IsCoprime w.1 w.2) (hw' : IsCoprime w'.1 w'.2)
    (hτ : IsFlatRibbon τ w) (hτ' : IsFlatRibbon τ' w') (hg : ContDiff ℝ ∞ g)
    (hg' : ContDiff ℝ ∞ g') (hper : ∀ s u, g (s + 1, u) = g (s, u))
    (hper' : ∀ s u, g' (s + 1, u) = g' (s, u))
    (habove : ∀ p q : ℝ × ℝ, |p.2| ≤ 1 → |q.2| ≤ 1 → τ p = τ' q → g' q < g p) (P Q : R[X]) :
    threadFamily (thickenedOrientation torusOr) A ![P, Q]
        ![fun q => (τ q, g q), fun q => (τ' q, g' q)] =
      aeval (Punctured.slopeClass torusOr R A w) P *
        aeval (Punctured.slopeClass torusOr R A w') Q := by
  rw [← hτ.curveClass_core torusOr R A hw, ← hτ'.curveClass_core torusOr R A hw']
  exact thread_graphRibbon_mul torusOr A hτ.1 hτ'.1 hg hg' hper hper' habove P Q

end Skein.KCF.IsFlatRibbon
