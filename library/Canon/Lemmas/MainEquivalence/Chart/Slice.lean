import Canon.Lemmas.MainEquivalence.Chart.ExponentialChart

/-!
# Affine spaces in charts along exponentials

Where the coordinates of weight zero of a chart along exponentials are those of its point, the
bundles are that of the point, glued after the exponentials.

## Main results

* `SatakeTheory.CoarseFunctor.ExponentialChart.nonempty_hom_twist`
-/

noncomputable section

open TensorProduct
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace SatakeTheory.CoarseFunctor.ExponentialChart

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  {T₀ : TwoChartTorsor H C k} {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
  {d n : ℕ}

/-- **The bundles over an affine space in the chart**, through the point of the base. -/
theorem nonempty_hom_twist (V : ExponentialChart T₀ R d n) {φ : V.functions →ₐ[k] S}
    (hφ : ∀ r, φ (algebraMap R V.functions r) = algebraMap k S (V.point r))
    {η : Fin n → nilpotentDerivations T₀.P}
    (hη : ∀ i a, V.toPoint.map ((V.derivation i).1 a) = (η i).1 (V.toPoint.map a))
    {T₁ : TwoChartTorsor H C S} (q : TwoChartTorsor.Hom (Algebra.ofId k S) T₀ T₁) :
    Nonempty (TwoChartTorsor.Hom φ V.bundles (T₁.twist (paramExp q η fun i ↦ φ (V.x i)))) := by
  obtain ⟨g, hg⟩ := V.toTotal.exists_factor (χ := φ) (AlgHom.ext fun r ↦ (hφ r).symm)
    (q.comp V.toPoint)
  have hg (a : V.family.P) : g.map (V.toTotal.map a) = q.map (V.toPoint.map a) :=
    DFunLike.congr_fun (congrArg (fun z ↦ z.2.2) hg) a
  refine ⟨g.twist fun a ↦ apply_expWord_of_forall₂ g.homOverlap ?_ a⟩
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_iff_get]
  refine ⟨by simp, fun j hj hj' a ↦ ?_⟩
  simp only [List.get_eq_getElem, List.getElem_ofFn]
  let i : Fin n := ⟨j, by simpa using hj⟩
  let ε := pushNilpotent V.toTotal.homOverlap (V.derivation i)
  let ε' := pushNilpotent q.homOverlap (η i)
  have hε (a : V.total.P) : g.map (ε.1 a) = ε'.1 (g.map a) := by
    induction a using V.toTotal.homOverlap.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | mul x a =>
      have h₁ : ε.1 (V.toTotal.map a) = V.toTotal.map ((V.derivation i).1 a) :=
        pushNilpotent_apply V.toTotal.homOverlap _ a
      have h₂ : ε'.1 (q.map (V.toPoint.map a)) = q.map ((η i).1 (V.toPoint.map a)) :=
        pushNilpotent_apply q.homOverlap _ _
      show g.map (ε.1 (algebraMap _ V.total.P x * V.toTotal.map a)) =
        ε'.1 (g.map (algebraMap _ V.total.P x * V.toTotal.map a))
      rw [apply_algebraMap_mul ε.2.1, map_mul, map_mul, g.map_algebraMap,
        apply_algebraMap_mul ε'.2.1, h₁, hg, hg, h₂, hη]
  exact congrArg₂ (· * ·) (congrArg _ (by simp)) (hε a)

end SatakeTheory.CoarseFunctor.ExponentialChart
