/-
Families of torsors twisted by exponentials after a change of the base.
-/
import Canon.Lemmas.SatakeTheory.VacuumChart.WordMaps

/-!
# Twisted families after a change of the base

A family of torsors twisted by a word of exponentials, with parameters as coefficients, is
compatible with changes of the base over which the derivations live.

## Main result

* `SatakeTheory.CoarseFunctor.nonempty_hom_twist_map`
-/

noncomputable section

open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace SatakeTheory.CoarseFunctor

variable {k H B B' : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] [CommRing B]
  [Algebra k B] [CommRing B'] [Algebra k B'] {C : TwoChartCurve k}

/-- **Families twisted by exponentials** are compatible with maps of the bases. -/
theorem nonempty_hom_twist_map {φ : B →ₐ[k] B'} {T : TwoChartTorsor H C B}
    {T' : TwoChartTorsor H C B'} (p : TwoChartTorsor.Hom φ T T') {m : ℕ}
    {δ : Fin m → nilpotentDerivations T.P} {δ' : Fin m → nilpotentDerivations T'.P}
    (hδ : ∀ i a, p.map ((δ i).1 a) = (δ' i).1 (p.map a))
    {E : TwoChartTorsor H C (MvPolynomial (Fin m) B)}
    (i : TwoChartTorsor.Hom (IsScalarTower.toAlgHom k B (MvPolynomial (Fin m) B)) T E)
    {ξ : Fin m → nilpotentDerivations E.P} (hξ : ∀ l a, (ξ l).1 (i.map a) = i.map ((δ l).1 a))
    {E' : TwoChartTorsor H C (MvPolynomial (Fin m) B')}
    (j : TwoChartTorsor.Hom (IsScalarTower.toAlgHom k B' (MvPolynomial (Fin m) B')) T' E')
    {η : Fin m → nilpotentDerivations E'.P} (hη : ∀ l a, (η l).1 (j.map a) = j.map ((δ' l).1 a)) :
    Nonempty (TwoChartTorsor.Hom (MvPolynomial.mapAlgHom φ)
      (E.twist (paramWord (List.ofFn fun i ↦ (.X i, ξ i))))
      (E'.twist (paramWord (List.ofFn fun i ↦ (.X i, η i))))) := by
  obtain ⟨g, hg⟩ := i.exists_factor (χ := MvPolynomial.mapAlgHom φ)
    (AlgHom.ext fun b ↦ (MvPolynomial.map_C (φ : B →+* B') b).symm) (j.comp p)
  simp only [TwoChartTorsor.Hom.maps, Prod.mk.injEq] at hg
  have hg (a) : g.map (i.map a) = j.map (p.map a) := DFunLike.congr_fun hg.2.2 a
  refine ⟨g.mapTwist (map_paramWord_ofFn (s := 0) g (fun i ↦ MvPolynomial.map_X _ i)
    (fun i ↦ i.elim0) fun l ↦ apply_verticalDerivation i.homOverlap g.homOverlap (ξ _).2.1
      (η l).2.1 fun a ↦ ?_)⟩
  refine (congrArg g.map (hξ _ a)).trans ((hg _).trans ((congrArg j.map (hδ l a)).trans ?_))
  exact (hη l _).symm.trans (congrArg (η l).1 (hg a).symm)

end SatakeTheory.CoarseFunctor
