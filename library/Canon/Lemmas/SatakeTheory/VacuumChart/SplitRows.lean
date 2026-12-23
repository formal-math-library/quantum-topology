import Canon.Lemmas.ClassicalLanglands.LocalFrame.PolynomialRingCoordinates
import Canon.Lemmas.SatakeTheory.VacuumChart.OriginRows
import Canon.Lemmas.SatakeTheory.VacuumChart.TorusLifts
import Canon.Lemmas.SatakeTheory.VacuumChart.TwistRows
import Canon.Lemmas.SatakeTheory.VacuumChart.WeightLift

/-!
# Kodaira–Spencer classes of a split family twisted by exponentials

Torsors of a reductive group are induced from torsors of a torus and twisted by exponentials of
adjoint rows with parameters as coefficients. Where these parameters vanish, the classes of the
coordinates are rows of weight zero and the given rows.

## Main results

* `SatakeTheory.CoarseFunctor.exists_twistRows`: the classes where the coefficients vanish.
* `SatakeTheory.CoarseFunctor.exists_areRowsAt`: the classes at the origin of all parameters.
-/

noncomputable section

open TensorProduct RightComodule DerivedGeometry
open HopfAlgebra (AffineTorsor PointDerivation adjointCoact antipode IsReductive BorelTorus)
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)
open LanglandsSpectral (FamilyAlong)

universe u

namespace SatakeTheory.CoarseFunctor

variable {k H Λ B : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] [CommRing B] [Algebra k B] (hG : IsReductive k H)
  {P : BorelTorus k H Λ} {C : TwoChartCurve k}
  {n : ℕ} {b : Module.Basis (Fin n) k (PointDerivation k H)} {d : Fin n → Fin n → H}
  (hd : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)

include hG in
/-- **The Kodaira–Spencer classes of the family twisted by exponentials** where the coefficients
vanish: those of the coordinates of the torus torsors have weight zero, those of the coefficients
are the given rows. -/
theorem exists_twistRows (hdc : FDComod.IsComatrix (k := k) fun i j ↦ antipode k (d j i))
    {m₀ m : ℕ} {c : CoordinateSystem k B (Fin m₀)} {z : B →ₐ[k] k} {T : TwoChartTorsor H C B}
    {U : TwoChartTorsor (AddMonoidAlgebra k Λ) C B} (r : FamilyAlong P.torus T U)
    {T₀ : TwoChartTorsor H C k} {U₀ : TwoChartTorsor (AddMonoidAlgebra k Λ) C k}
    (r₀ : FamilyAlong P.torus T₀ U₀) {p : TwoChartTorsor.Hom z T T₀} {u : TwoChartTorsor.Hom z U U₀}
    (hpu : r.Commutes r₀ p u) {v : Fin m → T.P.rows fun i j ↦ antipode k (d j i)}
    {T' : TwoChartTorsor H C (MvPolynomial (Fin m) B)}
    (j : TwoChartTorsor.Hom (IsScalarTower.toAlgHom k B (MvPolynomial (Fin m) B)) T T')
    {η : Fin m → nilpotentDerivations T'.P}
    (hη : ∀ i a, (η i).1 (j.map a) = j.map ((adjointDerivation T.P hd (v i)).1 a))
    {ψ : MvPolynomial (Fin m) B →ₐ[k] k} (hψ : ∀ i, ψ (.X i) = 0) {q : TwoChartTorsor.Hom ψ T' T₀}
    (hq : ∀ a, q.map (j.map a) = p.map a)
    {c' : CoordinateSystem k (MvPolynomial (Fin m) B) (Fin (m₀ + m))}
    (hc₀ : ∀ i, c'.coord (.castAdd m i) = .C (c.coord i))
    (hc₁ : ∀ i, c'.coord (.natAdd m₀ i) = .X i) :
    ∃ κ : Fin (m₀ + m) → T₀.P.rows fun i j ↦ antipode k (d j i),
      (∀ i, ∃ e₀ e₁, ExtendChartLifts
        (T'.twist (paramWord (List.ofFn fun i ↦ (.X i, η i)))) (c'.deriv i) e₀ e₁ ∧
          ∀ a, q.map (e₀ a - e₁ a) = (adjointDerivation T₀.P hd (κ i)).1 (q.map a)) ∧
        (∀ i, κ (.castAdd m i) ∈ weightRows r₀.hom _ 0) ∧
          ∀ i, κ (.natAdd m₀ i) = p.homOverlap.mapRows (v i) := by
  choose e₀ e₁ he w hw hw' using fun i ↦ exists_torusLifts hG hd hdc r (c.deriv i)
  refine ⟨Fin.append (fun i ↦ p.homOverlap.mapRows (w i)) fun i ↦ p.homOverlap.mapRows (v i),
    fun i ↦ ?_, fun i ↦ ?_, fun i ↦ by simp⟩
  · induction i using Fin.addCases with
    | left i =>
      obtain ⟨f₀, f₁, hf, hfq⟩ := exists_twistLifts hd j hη hq hψ
        (D' := c'.deriv (.castAdd m i)) (c.apply_algebraMap fun l ↦ by
          classical
          refine (congrArg _ (hc₀ l).symm).trans ?_
          rw [c'.deriv_coord, c.deriv_coord]
          simp) (he i) (hw' i)
      refine ⟨f₀, f₁, hf, fun a ↦ (hfq a).trans ?_⟩
      have h (l) : c'.deriv (.castAdd m i) (.X l) = 0 := by
        classical
        rw [← hc₁, c'.deriv_coord, if_neg (by simp [Fin.ext_iff]; omega)]
      simp only [h, map_zero, zero_smul, Finset.sum_const_zero, add_zero, Fin.append_left]
    | right i =>
      obtain ⟨f₀, f₁, hf, hfq⟩ := exists_twistLifts hd j hη hq hψ
        (D' := c'.deriv (.natAdd m₀ i)) (c.apply_algebraMap (D := 0) fun l ↦ by
          classical
          refine (congrArg _ (hc₀ l).symm).trans ?_
          rw [c'.deriv_coord, if_neg (by simp [Fin.ext_iff]; omega)]
          simp) (.zero T) (w := 0) (by simp)
      refine ⟨f₀, f₁, hf, fun a ↦ (hfq a).trans ?_⟩
      have h (l) : ψ (c'.deriv (.natAdd m₀ i) (.X l)) = if i = l then 1 else 0 := by
        rw [← hc₁, c'.deriv_coord]
        simp [apply_ite ψ]
      simp only [h, map_zero, zero_add, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
        Finset.mem_univ, if_true, Fin.append_right]
  · rw [Fin.append_left]
    exact map_mem_weightRows (u := u.homOverlap) hpu.comp (hw i)

include hG in
/-- **The Kodaira–Spencer classes of the family twisted by exponentials** at the origin: those of
the coordinates of the torus torsors have weight zero, those of the others are the given rows. -/
theorem exists_areRowsAt (hdc : FDComod.IsComatrix (k := k) fun i j ↦ antipode k (d j i))
    {m₀ m : ℕ} {c : CoordinateSystem k B (Fin m₀)} {z : B →ₐ[k] k}
    {T : TwoChartTorsor H C B}
    {U : TwoChartTorsor (AddMonoidAlgebra k Λ) C B} (r : FamilyAlong P.torus T U)
    {T₀ : TwoChartTorsor H C k} {U₀ : TwoChartTorsor (AddMonoidAlgebra k Λ) C k}
    (r₀ : FamilyAlong P.torus T₀ U₀) {p : TwoChartTorsor.Hom z T T₀} {u : TwoChartTorsor.Hom z U U₀}
    (hpu : r.Commutes r₀ p u) {v : Fin m → T.P.rows fun i j ↦ antipode k (d j i)}
    {T' : TwoChartTorsor H C (MvPolynomial (Fin m) B)}
    (j : TwoChartTorsor.Hom (IsScalarTower.toAlgHom k B (MvPolynomial (Fin m) B)) T T')
    {η : Fin m → nilpotentDerivations T'.P}
    (hη : ∀ i a, (η i).1 (j.map a) = j.map ((adjointDerivation T.P hd (v i)).1 a))
    {c' : CoordinateSystem k (MvPolynomial (Fin m) B) (Fin (m₀ + m))}
    (hc₀ : ∀ i, c'.coord (.castAdd m i) = .C (c.coord i))
    (hc₁ : ∀ i, c'.coord (.natAdd m₀ i) = .X i) :
    ∃ (κ : Fin (m₀ + m) → T₀.P.rows fun i j ↦ antipode k (d j i))
        (q : TwoChartTorsor.Hom (MvPolynomial.aevalTower z 0)
          (T'.twist (paramWord (List.ofFn fun i ↦ (.X i, η i)))) T₀),
      (∀ a, q.map (j.map a) = p.map a) ∧ AreRowsAt hd c' q κ ∧
        (∀ i, κ (.castAdd m i) ∈ weightRows r₀.hom _ 0) ∧
          ∀ i, κ (.natAdd m₀ i) = p.homOverlap.mapRows (v i) := by
  obtain ⟨q, hq, hθ⟩ := exists_hom_origin p j η
  obtain ⟨κ, hκ, hκ'⟩ := exists_twistRows hG hd hdc r r₀ hpu j hη
    (MvPolynomial.aevalTower_X z (0 : Fin m → k)) hq hc₀ hc₁
  exact ⟨κ, q.ofTwist hθ, hq, hκ, hκ'⟩

end SatakeTheory.CoarseFunctor

end
