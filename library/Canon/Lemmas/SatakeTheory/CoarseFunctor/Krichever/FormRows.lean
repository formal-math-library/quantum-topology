import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.ColumnForms

/-!
# Taylor coefficients of linear forms

Over a chart of a curve the linear forms on the sections of the bundle of a dual representation are
products with vectors of series.  The coefficients of these series are the Taylor coefficients of
the sections of the bundle of the representation.

## Main results

* `SatakeTheory.CoarseFunctor.IsTorsorExpansion.injective_and_range_value`
-/

noncomputable section

universe u

open HopfAlgebra LaurentSeries Matrix RightComodule TensorProduct

attribute [local instance 2000] HahnSeries.instAlgebra

namespace SatakeTheory.CoarseFunctor

variable {k H R A : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  [CommRing A] [Algebra k A] {e : A →ₐ[k] k⸨X⸩} {h : k⸨X⸩} {P : AffineTorsor k H (R ⊗[k] A)}
  {δ : Derivation k P.A P.A} {ε : P.A →ₐ[k] R⸨X⸩ ⊗[k] H} {d : ℕ} {c : Fin d → Fin d → H}
  {μ : H →ₗ[k] k}

/-- **Linear forms are given by their Taylor coefficients**: let the forms `g` on the bundle of the
dual of a representation over a chart be the products with series whose coefficients are `v g`.
Then the families `v g` are the Taylor coefficients of the sections of the bundle of the
representation, and every one belongs to one form. -/
theorem IsTorsorExpansion.injective_and_range_value (hP : IsTorsorExpansion e h δ ε)
    (hμ : IsNormalizedIntegral μ) (hc : FDComod.IsComatrix (k := k) c)
    (hgen : Algebra.adjoin k (Set.range fun p : Fin d × Fin d => c p.1 p.2) = ⊤)
    {B S : Subalgebra k k⸨X⸩} (hBS : B ≤ S) {T : Subalgebra (functionsOver R B) (R⸨X⸩ ⊗[k] H)}
    (hT : IsTorsorOrder T) (hε : Set.range ε = chartFunctions S T) {G : Type*}
    {p : G → columnSections (fun i j => antipode k (c j i)) P → R ⊗[k] A} {v : G → Fin d × ℕ → R}
    (hp : ∀ g u, expandOver R e (p g u) =
      ∑ i, HahnSeries.ofPowerSeries ℤ R (PowerSeries.mk fun n => v g (i, n)) * columnSeries ε u i)
    (hG : ∀ l : columnSections (fun i j => antipode k (c j i)) P →ₗ[R ⊗[k] A] R ⊗[k] A,
      ∃! g, ∀ u, p g u = l u) :
    Function.Injective v ∧ Set.range v = (regularSections S c T).map (taylorCoeff R d) := by
  let y (g : G) (i : Fin d) := HahnSeries.ofPowerSeries ℤ R (PowerSeries.mk fun n => v g (i, n))
  have hy (g) : ∀ i, colCoord k c (y g) i ∈ Set.range ε :=
    hP.mem_range_of_form hμ hc fun u => ⟨p g u, hp g u⟩
  have hv (g) : taylorCoeff R d (y g) = v g := funext fun q =>
    (HahnSeries.ofPowerSeries_apply_coeff _ _).trans (PowerSeries.coeff_mk _ _)
  refine ⟨fun g g' hg => ?_, Set.Subset.antisymm ?_ ?_⟩
  · obtain ⟨l, hl⟩ := hP.exists_form hc (hy g)
    exact (hG l).unique (fun u => hP.injective_expandOver ((hp g u).trans (hl u).symm)) fun u =>
      hP.injective_expandOver ((hp g' u).trans (hg ▸ (hl u).symm))
  · rintro _ ⟨g, rfl⟩
    exact ⟨y g, (mem_regularSections_iff hμ hc hgen hBS hT hε hc).2 (hy g), hv g⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨l, hl⟩ := hP.exists_form hc ((mem_regularSections_iff hμ hc hgen hBS hT hε hc).1 hz)
    obtain ⟨g, hg, -⟩ := hG l
    refine ⟨g, (hv g).symm.trans (congrArg _ (hP.ext_form hμ hc fun u => ?_))⟩
    exact (hp g u).symm.trans ((congrArg _ (hg u)).trans (hl u))

end SatakeTheory.CoarseFunctor

end
