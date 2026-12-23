/-
Threading along graph ribbons of a thickened surface.
-/
import Canon.Lemmas.Skein.CableVertical
import Canon.Lemmas.Skein.CurveClassProduct
import Canon.Lemmas.Skein.FlatBand
import Canon.Lemmas.Skein.ThickenedImages
import Canon.Lemmas.Skein.ChebyshevFrobenius.ThreadLink

/-!
# Threading along graph ribbons of a thickened surface

A flat ribbon of a surface `F` is a band `τ : ℝ × ℝ → F` of the surface, one member of a band
family: an embedded annulus of period `1` in the first variable.  The graph ribbon over it with
the height `g` is the band `(s, u) ↦ (τ (s, u), g (s, u))` of the thickened surface `F × ℝ`, for
a smooth function `g` of period `1` in `s`.  Threading a polynomial along a graph ribbon does not
depend on the height: it is the polynomial evaluated at the class of the core of the ribbon in
the skein algebra of the surface.

## Main results

* `Skein.KCF.isBandFamily_graphRibbon`: graph ribbons over a band family of the surface form a
  band family of the thickened surface.
* `Skein.KCF.thread_graphRibbon`: threading along one graph ribbon.
* `Skein.KCF.thread_graphRibbon_mul`: threading along two graph ribbons, the first above the
  second wherever the flat ribbons overlap, is the product of the two threadings.
-/

open scoped Manifold ContDiff Real
open Polynomial Set

noncomputable section

namespace Skein.KCF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- The graph ribbon over the flat ribbon `τ` of the surface `F` with the height `g`: the point
`(s, u)` goes to the point of `F × ℝ` over `τ (s, u)` at the height `g (s, u)`. -/
def graphRibbon (τ : ℝ × ℝ → F) (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : F × ℝ :=
  (τ p, g p)

/-- The differential of a graph ribbon is injective wherever the differential of the flat ribbon
is. -/
theorem injective_mfderiv_graphRibbon {τ : ℝ × ℝ → F} (hτ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ τ)
    {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {p : ℝ × ℝ}
    (hp : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I τ p)) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (graphRibbon τ g) p) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I τ p := hτ.mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) g p :=
    (hg.differentiable (by simp) p).mdifferentiableAt
  have key : mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun q : ℝ × ℝ => (τ q, g q)) p = _ :=
    mfderiv_prodMk h1 h2
  rw [show graphRibbon τ g = fun q : ℝ × ℝ => (τ q, g q) from rfl, key]
  intro (v : ℝ × ℝ) (v' : ℝ × ℝ) hvv'
  exact hp (congrArg Prod.fst hvv')

/-- **Graph ribbons form a band family.**  Graph ribbons over the bands of a band family of the
surface, with smooth heights of period `1` along the bands, form a band family of the thickened
surface. -/
theorem isBandFamily_graphRibbon {n : ℕ} {τ : Fin n → ℝ × ℝ → F} (hτ : IsBandFamily I τ)
    {g : Fin n → ℝ × ℝ → ℝ} (hg : ∀ i, ContDiff ℝ ∞ (g i))
    (hgp : ∀ i s u, g i (s + 1, u) = g i (s, u)) :
    IsBandFamily (I.prod 𝓘(ℝ, ℝ)) fun i => graphRibbon (τ i) (g i) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hτ
  refine ⟨fun i => (h1 i).prodMk (contMDiff_iff_contDiff.2 (hg i)), fun i s t => ?_,
    fun i s t ht => injective_mfderiv_graphRibbon (h1 i) (hg i) (h3 i s t ht),
    fun i j s t s' t' ht ht' he => h4 i j s t s' t' ht ht' (congrArg Prod.fst he),
    fun i s t ht => isInteriorPoint_prod_real_iff.2 (h5 i s t ht)⟩
  simp only [graphRibbon, h2 i s t, hgp i s t]

/-- The pair of two graph ribbons, the first above the second wherever the two flat ribbons
overlap, is a band family of the thickened surface. -/
theorem isBandFamily_graphRibbon_pair {τa τb : ℝ × ℝ → F}
    (hτa : IsBandFamily I fun _ : Fin 1 => τa) (hτb : IsBandFamily I fun _ : Fin 1 => τb)
    {ga gb : ℝ × ℝ → ℝ} (hga : ContDiff ℝ ∞ ga) (hgb : ContDiff ℝ ∞ gb)
    (hgap : ∀ s u, ga (s + 1, u) = ga (s, u)) (hgbp : ∀ s u, gb (s + 1, u) = gb (s, u))
    (habove : ∀ q q' : ℝ × ℝ, |q.2| ≤ 1 → |q'.2| ≤ 1 → τa q = τb q' → gb q' < ga q) :
    IsBandFamily (I.prod 𝓘(ℝ, ℝ)) ![graphRibbon τa ga, graphRibbon τb gb] := by
  have h := (isBandFamily_graphRibbon (g := fun _ => ga) hτa (fun _ => hga)
    fun _ => hgap).append_of_above (isBandFamily_graphRibbon (g := fun _ => gb) hτb
      (fun _ => hgb) fun _ => hgbp) fun _ _ s t s' t' ht ht' e => habove (s, t) (s', t') ht ht' e
  convert h using 1
  ext i : 1
  fin_cases i <;> rfl

variable [FiniteDimensional ℝ E] [IsManifold I ∞ F] (o : Manifold.Orientation I F)
  {R : Type*} [CommRing R] (A : Rˣ)

/-- Threading along a graph ribbon is threading along the flat ribbon under it, at the height
`0`: the heights `(1 - v) g` give an isotopy of bands. -/
theorem thread_graphRibbon_eq_tilt_zero [T2Space F] {τ : ℝ × ℝ → F}
    (hτ : IsBandFamily I fun _ : Fin 1 => τ)
    {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hgp : ∀ s u, g (s + 1, u) = g (s, u)) (p : R[X]) :
    threadFamily (thickenedOrientation o) A (fun _ : Fin 1 => p) (fun _ => graphRibbon τ g) =
      threadFamily (thickenedOrientation o) A (fun _ : Fin 1 => p) (fun _ => tilt τ 0) := by
  have key := thread_const_eq_of_family (thickenedOrientation o) A p
    (F := fun (v : ℝ) (_ : Fin 1) => graphRibbon τ fun q => (1 - v) * g q) (fun _ => ?_)
    (fun v _ => isBandFamily_graphRibbon (g := fun _ q => (1 - v) * g q) hτ
      (fun _ => contDiff_const.mul hg) (fun _ s u => by rw [hgp]))
  · have e0 : (fun _ : Fin 1 => graphRibbon τ fun q => (1 - (0 : ℝ)) * g q) =
        fun _ => graphRibbon τ g := by
      simp
    have e1 : (fun _ : Fin 1 => graphRibbon τ fun q => (1 - (1 : ℝ)) * g q) =
        fun _ => tilt τ 0 := by
      funext _ q
      simp [graphRibbon, tilt]
    rw [← e0, ← e1]
    exact key
  · exact ((hτ.1 0).comp (contMDiff_iff_contDiff.2 contDiff_snd :
      ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun q : ℝ × ℝ × ℝ => q.2)).prodMk
      (contMDiff_iff_contDiff.2 ((contDiff_const.sub contDiff_fst).mul (hg.comp contDiff_snd)))

/-- **Threading along a graph ribbon.**  Threading a polynomial along a graph ribbon over a flat
ribbon of the surface is evaluating the polynomial at the class of the core curve of the ribbon,
whatever the height. -/
theorem thread_graphRibbon [T2Space F] {τ : ℝ × ℝ → F} (hτ : IsBandFamily I fun _ : Fin 1 => τ)
    {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hgp : ∀ s u, g (s + 1, u) = g (s, u)) (p : R[X]) :
    threadFamily (thickenedOrientation o) A (fun _ : Fin 1 => p) (fun _ => graphRibbon τ g) =
      aeval (curveClass o R A (range fun s : ℝ => τ (s, 0))) p := by
  have key := thread_const_eq_of_family (thickenedOrientation o) A p
    (F := fun (u : ℝ) (_ : Fin 1) => tilt τ (u * (π / 2)))
    (fun _ => (contMDiff_tilt (hτ.1 0)).comp (contMDiff_iff_contDiff.2 (by fun_prop) :
      ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ fun q : ℝ × ℝ × ℝ => (q.1 * (π / 2), q.2)))
    (fun u _ => isBandFamily_tilt hτ _)
  have e1 : (fun _ : Fin 1 => tilt τ ((1 : ℝ) * (π / 2))) =
      fun _ => verticalBand (fun s : ℝ => τ (s, 0)) (fun _ => 0) 1 := by
    funext _ q
    simp [tilt, verticalBand]
  rw [thread_graphRibbon_eq_tilt_zero o A hτ hg hgp p]
  simp only [zero_mul] at key
  rw [key, e1, thread_eq_threadSum]
  exact threadSum_mk_cable_verticalBand o R A (hτ.contMDiff_level 0 0) (hτ.periodic_level 0 0)
    (hτ.mfderiv_level_ne_zero 0 (by simp))
    (fun t t' e => (hτ.2.2.2.1 0 0 t 0 t' 0 (by simp) (by simp) e).2.2)
    (fun t => hτ.2.2.2.2 0 t 0 (by simp)) p

/-- **Threading along two graph ribbons.**  Two graph ribbons, the first above the second
wherever the two flat ribbons overlap: threading along the pair is the product of the two
polynomials at the classes of the two core curves, the upper ribbon first. -/
theorem thread_graphRibbon_mul [T2Space F] {τa τb : ℝ × ℝ → F}
    (hτa : IsBandFamily I fun _ : Fin 1 => τa)
    (hτb : IsBandFamily I fun _ : Fin 1 => τb) {ga gb : ℝ × ℝ → ℝ} (hga : ContDiff ℝ ∞ ga)
    (hgb : ContDiff ℝ ∞ gb) (hgap : ∀ s u, ga (s + 1, u) = ga (s, u))
    (hgbp : ∀ s u, gb (s + 1, u) = gb (s, u))
    (habove : ∀ q q' : ℝ × ℝ, |q.2| ≤ 1 → |q'.2| ≤ 1 → τa q = τb q' → gb q' < ga q)
    (P Q : R[X]) :
    threadFamily (thickenedOrientation o) A ![P, Q] ![graphRibbon τa ga, graphRibbon τb gb] =
      aeval (curveClass o R A (range fun s : ℝ => τa (s, 0))) P *
        aeval (curveClass o R A (range fun s : ℝ => τb (s, 0))) Q := by
  have h := thread_append_of_above o A (isBandFamily_graphRibbon (g := fun _ => ga) hτa
    (fun _ => hga) fun _ => hgap) (isBandFamily_graphRibbon (g := fun _ => gb) hτb
      (fun _ => hgb) fun _ => hgbp)
    (fun _ _ s t s' t' ht ht' e => habove (s, t) (s', t') ht ht' e) (fun _ : Fin 1 => P)
    (fun _ : Fin 1 => Q)
  rw [thread_graphRibbon o A hτa hga hgap, thread_graphRibbon o A hτb hgb hgbp] at h
  rw [← h]
  congr 1
  · ext i : 1
    fin_cases i <;> rfl
  · ext i : 1
    fin_cases i <;> rfl

end Skein.KCF
