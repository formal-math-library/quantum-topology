import Canon.Other.Proofs.Lemmas.Knot.Isotopy.FramedExtension

/-!
# Changing one component of a framed link

A smooth family of framed curves that miss the other components gives an isotopy of the framed
links obtained by putting them in the place of one component.
-/

noncomputable section

open scoped ContDiff
open Function

namespace Canon

namespace SpatialFramedLink

variable {F : SpatialFramedLink} {i : Fin F.numComponents}
  {c c' w w' : ℝ → EuclideanSpace ℝ (Fin 3)}

/-- A framed closed curve that can stand in the place of the component `i`. -/
structure FitsAt (F : SpatialFramedLink) (i : Fin F.numComponents)
    (c w : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop where
  smooth : ContDiff ℝ ∞ c
  periodic : Periodic c 1
  deriv_ne_zero : ∀ t, deriv c t ≠ 0
  eq_imp : ∀ s t, c s = c t → ∃ k : ℤ, t = s + k
  ne_curve : ∀ j, j ≠ i → ∀ s t, c s ≠ F.curve j t
  isFraming : IsFraming c w

lemma fitsAt_self (F : SpatialFramedLink) (i : Fin F.numComponents) :
    FitsAt F i (F.curve i) (F.framing i) :=
  ⟨F.smooth i, F.periodic i, F.deriv_ne_zero i, fun s t h => (F.eq_imp i i s t h).2,
    fun j hj s t h => hj (F.eq_imp i j s t h).1.symm, F.isFraming i⟩

/-- The framed link with the component `i` replaced. -/
def replace (h : FitsAt F i c w) : SpatialFramedLink where
  numComponents := F.numComponents
  curve := update F.curve i c
  smooth j := by rcases eq_or_ne j i with rfl | hj <;> simp [*, h.smooth, F.smooth]
  periodic j := by
    rcases eq_or_ne j i with rfl | hj
    · simpa using h.periodic
    · simpa [hj] using F.periodic j
  deriv_ne_zero j t := by
    rcases eq_or_ne j i with rfl | hj <;> simp [*, h.deriv_ne_zero, F.deriv_ne_zero]
  eq_imp j k s t hst := by
    rcases eq_or_ne j i with rfl | hj <;> rcases eq_or_ne k j with rfl | hk
    · exact ⟨rfl, h.eq_imp s t (by simpa using hst)⟩
    · exact absurd (by simpa [hk] using hst) (h.ne_curve k hk s t)
    · exact ⟨rfl, (F.eq_imp k k s t (by simpa [hj] using hst)).2⟩
    · rcases eq_or_ne k i with rfl | hki
      · exact absurd (by simpa [hj] using hst.symm) (h.ne_curve j hj t s)
      · exact F.eq_imp j k s t (by simpa [hj, hki] using hst)
  framing := update F.framing i w
  isFraming j := by rcases eq_or_ne j i with rfl | hj <;> simp [*, h.isFraming, F.isFraming]

lemma replace_curve_self (h : FitsAt F i c w) : (replace h).curve i = c := update_self ..

lemma replace_framing_self (h : FitsAt F i c w) : (replace h).framing i = w := update_self ..

lemma replace_curve_of_ne (h : FitsAt F i c w) {j : Fin F.numComponents} (hj : j ≠ i) :
    (replace h).curve j = F.curve j := update_of_ne hj ..

lemma replace_framing_of_ne (h : FitsAt F i c w) {j : Fin F.numComponents} (hj : j ≠ i) :
    (replace h).framing j = F.framing j := update_of_ne hj ..

/-- Curves that fit throughout a smooth family give replacements that are isotopic, component by
component. -/
theorem isIsotopicVia_replace {C W : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hC : ContDiff ℝ ∞ (uncurry C)) (hW : ContDiff ℝ ∞ (uncurry W))
    (hfit : ∀ u, FitsAt F i (C u) (W u)) (h : FitsAt F i c w) (h' : FitsAt F i c' w')
    (hc : C 0 = c) (hw : W 0 = w) (hc' : C 1 = c') (hw' : W 1 = w') :
    (replace h).IsIsotopicVia (replace h') (Equiv.refl _) := by
  refine isIsotopicVia_of_family (F := replace h) (G := replace h') (Equiv.refl _)
    (H := fun j u => update F.curve i (C u) j) (W := fun j u => update F.framing i (W u) j)
    (fun j => ?_) (fun j => ?_) (fun j u => (replace (hfit u)).periodic j)
    (fun j u => (replace (hfit u)).deriv_ne_zero j) (fun u => (replace (hfit u)).eq_imp)
    (fun j u => (replace (hfit u)).isFraming j) (fun j => ?_) (fun j => ?_) (fun j => ?_)
    fun j => ?_
  · change Fin F.numComponents at j
    rcases eq_or_ne j i with rfl | hj
    · simpa using hC
    · simp only [update_of_ne hj]; exact (F.smooth j).comp contDiff_snd
  · change Fin F.numComponents at j
    rcases eq_or_ne j i with rfl | hj
    · simpa using hW
    · simp only [update_of_ne hj]; exact (F.isFraming j).smooth.comp contDiff_snd
  all_goals simp [replace, hc, hw, hc', hw'] <;> rfl

/-- Curves that fit throughout a smooth family give isotopic replacements. -/
theorem isIsotopic_replace {C W : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hC : ContDiff ℝ ∞ (uncurry C)) (hW : ContDiff ℝ ∞ (uncurry W))
    (hfit : ∀ u, FitsAt F i (C u) (W u)) (h : FitsAt F i c w) (h' : FitsAt F i c' w')
    (hc : C 0 = c) (hw : W 0 = w) (hc' : C 1 = c') (hw' : W 1 = w') :
    (replace h).IsIsotopic (replace h') :=
  ⟨_, isIsotopicVia_replace hC hW hfit h h' hc hw hc' hw'⟩

/-- Replacing the framing by a homotopic one matches each component with itself. -/
theorem isIsotopicVia_replace_framing (h : FitsAt F i c w) (h' : FitsAt F i c w')
    (hw : AreFramingsHomotopic c w w') :
    (replace h).IsIsotopicVia (replace h') (Equiv.refl _) := by
  obtain ⟨W, hW, hfr, hW0, hW1⟩ := hw
  exact isIsotopicVia_replace (C := fun _ => c) (h.smooth.comp contDiff_snd) hW
    (fun u => { h with isFraming := hfr u }) h h' rfl hW0 rfl hW1

/-- Replacing the framing by a homotopic one. -/
theorem isIsotopic_replace_framing (h : FitsAt F i c w) (h' : FitsAt F i c w')
    (hw : AreFramingsHomotopic c w w') : (replace h).IsIsotopic (replace h') :=
  ⟨_, isIsotopicVia_replace_framing h h' hw⟩

/-- A framed link is isotopic to itself with a component replaced by itself, each component
matched with itself. -/
theorem isIsotopicVia_replace_self (F : SpatialFramedLink) (i : Fin F.numComponents) :
    F.IsIsotopicVia (replace (fitsAt_self F i)) (Equiv.refl _) :=
  ⟨.refl, fun _ => .id, fun j t => by
    simp [replace, AmbientIsotopy.refl, CircleReparam.id]; rfl, fun j => by
    simp only [replace, AmbientIsotopy.refl, CircleReparam.id, update_eq_self, fderiv_fun_id,
      ContinuousLinearMap.coe_id', id_eq]
    exact (F.isFraming j).homotopic_refl⟩

/-- A framed link is isotopic to itself with a component replaced by itself. -/
theorem isIsotopic_replace_self (F : SpatialFramedLink) (i : Fin F.numComponents) :
    F.IsIsotopic (replace (fitsAt_self F i)) :=
  ⟨_, isIsotopicVia_replace_self F i⟩

/-- A framed link is isotopic to the one that a smooth family of fitting curves leads to from one
of its components, each component matched with itself. -/
theorem isIsotopicVia_replace_family {C W : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hC : ContDiff ℝ ∞ (uncurry C)) (hW : ContDiff ℝ ∞ (uncurry W))
    (hfit : ∀ u, FitsAt F i (C u) (W u)) (hc : C 0 = F.curve i) (hw : W 0 = F.framing i) :
    F.IsIsotopicVia (replace (hfit 1)) (Equiv.refl _) :=
  (isIsotopicVia_replace_self F i).trans
    (isIsotopicVia_replace hC hW hfit (fitsAt_self F i) (hfit 1) hc hw rfl rfl)

end SpatialFramedLink

end Canon
