/-
The invariant of Murakami, Ohtsuki and Yamada is the quantum sl_N invariant.
-/
import Canon.Lemmas.QuantumInvariant.Proofs.ColouredMOY.DrawnValue
import Canon.Lemmas.QuantumInvariant.Proofs.ColouredMOY.ExteriorModules
import Canon.Lemmas.QuantumInvariant.Proofs.ColouredMOY.SweepValue
import Canon.Lemmas.Tilting.Ribbon.Braided

/-!
# The coloured invariant of Murakami, Ohtsuki and Yamada

The invariant of a drawn diagram with coloured components is the quantum `sl_N` invariant of its
link, the colour `a` standing for the exterior power of degree `a` of the vector representation.

## Main results

* `GlFoam.DrawnDiagram.isLinkValue_iff_colouredMOYInvariant`: the comparison.
-/

open QuantumGroup QuantumInvariant CategoryTheory
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)
open scoped Manifold

namespace GlFoam.DrawnDiagram

/-- **The invariant of Murakami, Ohtsuki and Yamada is the quantum `sl(N)` invariant.**  Let the
diagram `D` be drawn on the projection of the link `L`, its component `i` with the colour `a i`.
The invariant of `D` at `q = s ^ (-N)` is the invariant of Reshetikhin and Turaev of `L` with
framing `0`, whose component `i` carries the `a i`-th exterior power of the vector representation,
up to a power of `s` in the linking numbers. -/
theorem isLinkValue_iff_colouredMOYInvariant {K : Type} [Field K] [CharZero K] {N : ℕ}
    (hN : 2 ≤ N) {s : Kˣ} (hs : ¬ IsOfFinOrder s) {n : ℕ}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {D : DrawnDiagram}
    {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hD : FoamCat.Draws D L h) {a : Fin n → ℕ} (ha : ∀ i, a i ≤ N)
    (hc : ∀ e i θ, FoamCat.planeProj (L i θ) = h (D.tail e) → D.colour e = a i) (x : K) :
    IsLinkValue (glCartan N) s ⟨L.toSphere, 0⟩ (fun i j => if (j : ℕ) + 1 = a i then 1 else 0) x ↔
      LaurentPolynomial.eval₂ (Int.castRingHom K) (s ^ (-(N : ℤ))) (D.colouredMOYInvariant N) =
        x * ∏ i, ∏ j, if i < j then ((s ^ (2 * L.linkingNumber i j *
          if a i = a j then -(a i : ℤ) * (N - a i) * (N + 1) else a i * a j) : Kˣ) : K) else 1 := by
  have hfin : (glCartan N).IsFiniteType := CartanDatum.isFiniteType_typeA _
  have : Fact (glCartan N).IsFiniteType := ⟨hfin⟩
  obtain ⟨w₀, hw₀⟩ := hfin.exists_isLongestWord
  let P := RestrictedUq.typeOne (glCartan N) (s ^ (glCartan N).index)
  let _ := RestrictedUq.braidedCategoryOfIsLongestWord (glCartan N) s P (fun _ h => h) hw₀
  let θ := TensorCat.pivotalTwist P.FullSubcategory pivotalIso pivotalIso_naturality
  have hθ : TensorCat.IsRibbon θ :=
    RestrictedUq.isRibbon_pivotalTwist (glCartan N) s P (fun _ h => h) hw₀
  have hθ' := RestrictedUq.pivotalTwist_hom_app_hom_val (glCartan N) s P w₀ (fun _ => rfl)
  obtain ⟨Q, hQ⟩ := hD.2.1
  obtain ⟨S⟩ := nonempty_halfTimes hD
  obtain ⟨X⟩ := S.nonempty_drawnSweep
  let g : Fin n → Fin n → ℤ := fun i j =>
    if a i = a j then (a i : ℤ) * (N - a i) * (N + 1) else -(a i * a j)
  have hg : ∀ i j, g i j = g j i := fun i j => by
    simp only [g]
    split_ifs <;> simp_all [mul_comm]
  refine (X.isLinkValue_zero_iff_of_eq hθ hs hw₀ (fun _ _ => rfl) hθ' hD
    hQ.isGeneric_toPeriodOne.immersed (fun i => exteriorPower.typeOneModule N s (a i))
    (fun i => exteriorPower.typeOneModule_simple s (ha i)) hg (fun i => ?_)
    (m := LaurentPolynomial.eval₂ (Int.castRingHom K) (s ^ (-(N : ℤ))) (D.colouredMOYInvariant N))
    ?_ x).trans ?_
  · simp only [g, if_true]
    exact (IsKnotValue.scaledCasimir_glCartan (by omega) (ha i)).symm
  · rw [zpow_neg]
    refine X.endScalar_linkValue_eq hθ (fun _ _ => rfl) hθ'
      (fun e => hc e (S.comp e) (2 * Real.pi * S.start (e, false)) ?_)
      (fun i => exteriorPower.typeOneModule_K_twoRho s (by omega)) hg fun i j =>
        exteriorPower.formTensor_crossing s (by omega) hs hw₀ fun _ _ => rfl
    rw [S.planeProj_eq (e, false) _ ⟨le_rfl, (S.start_lt_stop _).le⟩, S.part_start,
      AffineMap.lineMap_apply_zero]
    rfl
  · refine Eq.congr_right (congrArg (x * ·) (Finset.prod_congr rfl fun i _ =>
      Finset.prod_congr rfl fun j _ => ?_))
    simp only [g]
    split_ifs <;> simp

end GlFoam.DrawnDiagram
