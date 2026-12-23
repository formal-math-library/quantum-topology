import Canon.Lemmas.SatakeTheory.VacuumChart.WordMaps

/-!
# Kodaira–Spencer classes of families twisted by exponentials

A family of torsors is twisted by exponentials of adjoint rows with parameters as coefficients.
Where these parameters vanish, the derivatives along them have the rows as Kodaira–Spencer classes.

## Main results

* `SatakeTheory.CoarseFunctor.exists_twistLifts`
-/

noncomputable section

open TensorProduct RightComodule
open HopfAlgebra (AffineTorsor PointDerivation adjointCoact antipode)
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace SatakeTheory.CoarseFunctor

variable {k H B R : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [CommRing B] [Algebra k B] [CommRing R] [Algebra k R]
  {C : TwoChartCurve k} {n : ℕ} {b : Module.Basis (Fin n) k (PointDerivation k H)}
  {d : Fin n → Fin n → H} (hd : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)

/-- **The Kodaira–Spencer classes of a family twisted by exponentials**, where the coefficients of
the rows vanish. -/
theorem exists_twistLifts {z : B →ₐ[k] k} {T : TwoChartTorsor H C B} {T₀ : TwoChartTorsor H C k}
    {p : TwoChartTorsor.Hom z T T₀} {T' : TwoChartTorsor H C R} {i : B →ₐ[k] R}
    (j : TwoChartTorsor.Hom i T T') {m : ℕ} {v : Fin m → T.P.rows fun i j ↦ antipode k (d j i)}
    {η : Fin m → nilpotentDerivations T'.P}
    (hη : ∀ l a, (η l).1 (j.map a) = j.map ((adjointDerivation T.P hd (v l)).1 a))
    {x : Fin m → R} {ψ : R →ₐ[k] k} {q : TwoChartTorsor.Hom ψ T' T₀}
    (hq : ∀ a, q.map (j.map a) = p.map a) (hx : ∀ l, ψ (x l) = 0) {D : Derivation k B B}
    {D' : Derivation k R R} (hD : ∀ b, D' (i b) = i (D b)) {e₀ e₁ : Module.End k T.P}
    (h : ExtendChartLifts T D e₀ e₁) {w : T.P.rows fun i j ↦ antipode k (d j i)}
    (hw : e₀ - e₁ = (adjointDerivation T.P hd w).1) :
    ∃ e₀' e₁', ExtendChartLifts (T'.twist (paramWord (List.ofFn fun l ↦ (x l, η l)))) D' e₀' e₁' ∧
      ∀ a, q.map (e₀' a - e₁' a) = (adjointDerivation T₀.P hd (p.homOverlap.mapRows w +
        ∑ l, ψ (D' (x l)) • p.homOverlap.mapRows (v l))).1 (q.map a) := by
  obtain ⟨f₀, f₁, hf, h₀, h₁⟩ := h.exists_extend j hD
  obtain ⟨f₁', hf', hr⟩ := hf.exists_twist (paramWord (List.ofFn fun l ↦ (x l, η l)))
  refine ⟨f₀, f₁', hf', fun (a : T'.P) ↦ ?_⟩
  obtain ⟨a, rfl⟩ := ((paramWord (List.ofFn fun l ↦ (x l, η l))).bijective fun _ ↦ rfl).2 a
  have hL : ∀ y ∈ List.ofFn fun l ↦ (x l, η l), ψ y.1 = 0 := fun y hy ↦ by
    obtain ⟨l, rfl⟩ := List.mem_ofFn.1 hy
    exact hx l
  have h₂ := map_paramWord (q := q) hL hf a
  have h₃ := apply_verticalDerivation j.homOverlap q.homOverlap hf.sub_mem
    (adjointDerivation T₀.P hd (p.homOverlap.mapRows w)).2 (fun y ↦ by
      refine Eq.trans (congrArg q.map ((congrArg₂ (· - ·) (h₀ y) (h₁ y)).trans
        (map_sub j.map (e₀ y) (e₁ y)).symm)) ?_
      refine (hq _).trans ((congrArg p.map (LinearMap.congr_fun hw y)).trans ?_)
      exact (apply_adjointDerivation hd p.homOverlap w y).trans (congrArg _ (hq y).symm)) a
  have h₄ (l) := apply_verticalDerivation j.homOverlap q.homOverlap (η l).2.1
    (adjointDerivation T₀.P hd (p.homOverlap.mapRows (v l))).2 (fun y ↦ by
      refine (congrArg q.map (hη l y)).trans ((hq _).trans ?_)
      exact (apply_adjointDerivation hd p.homOverlap (v l) y).trans (congrArg _ (hq y).symm)) a
  have h₅ := (map_sub q.map _ _).trans (congrArg₂ (· - ·) h₂.2 ((congrArg q.map (hr a)).trans
    (map_paramWord (q := q) hL hf (f₁ a)).1))
  refine h₅.trans ?_
  rw [h₂.1, add_sub_right_comm, ← map_sub, List.map_ofFn, List.sum_ofFn]
  let L : (T₀.P.rows fun i j ↦ antipode k (d j i)) →ₗ[k] T₀.P := LinearMap.applyₗ (q.map a) ∘ₗ
    (verticalDerivations T₀.P).subtype ∘ₗ (adjointDerivation T₀.P hd).toLinearMap
  refine Eq.trans ?_ (map_add L _ _).symm
  rw [map_sum]
  refine congrArg₂ (· + ·) h₃ (Finset.sum_congr rfl fun l _ ↦ ?_)
  rw [map_smul, Algebra.smul_def, ← paramHom_algebraMap]
  exact congrArg (paramHom T₀.P _ * ·) (h₄ l)

end SatakeTheory.CoarseFunctor

end
