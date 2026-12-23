/-
The family of flags through a point has small fibres.
-/
import Canon.Lemmas.StatementNotions.GenusOne.FibreDimension
import Canon.Lemmas.StatementNotions.GenusOne.LinearForms
import Canon.Lemmas.StatementNotions.GenusOne.SmallFibres

/-!
# The family of flags has small fibres

Lemmas only.  Over every prime `p` of the functions on a split reductive group there are `e + 1`
linear forms in the coordinates of the flag without a common zero, where `e = 0` or `2 e + 1` is at
most the height of `p`.

## Main results

* `StatementNotions.GenusOne.hasSmallFibres_of_flag`
-/

noncomputable section

open HopfAlgebra

universe u

namespace StatementNotions.GenusOne

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Finite ι] [Module.Finite ℤ X]

/-- **The family of flags through a point has small fibres.**  Let `G` be a split reductive group
with functions `H` and `c` a representation with a basis of weights `χ` and the highest weight `i₀`.
Over a field `K` above `H` let the general point of `G` be `g y g⁻¹` with `y` in the Borel subgroup,
and let `x` be the coordinates of the line of `g`, up to a factor. -/
theorem hasSmallFibres_of_flag [Algebra.FiniteType k H] (D : CellDatum k H ι X Y) [D.P.IsReduced]
    (hD : Function.Surjective D.torus) (b : D.P.Base) {r : Y}
    (hr : ∀ i, b.IsPos i → 0 < D.P.root' i r) {N : ℕ} {c : Fin N → Fin N → H}
    (hc : FDComod.IsComatrix (k := k) c) {χ : Fin N → X}
    (hχ : ∀ i j, D.torus (c i j) = if i = j then AddMonoidAlgebra.single (χ i) 1 else 0)
    {i₀ : Fin N} (hi₀ : ∀ i ≠ i₀, D.P.toLinearMap (χ i) r < D.P.toLinearMap (χ i₀) r)
    {K : Type u} [Field K] [Algebra k K] [Algebra H K] [IsScalarTower k H K]
    {g y : HopfAlgebra.Points k H K} (hy : y ∈ D.borel b K)
    (hg : ∀ f, (g * y * g⁻¹).toAlgHom f = algebraMap H K f) {x : Fin N → K} {s : K}
    (hx : ∀ i, x i = s * g.toAlgHom (c i i₀)) : HasSmallFibres H x := by
  intro p _
  have : Module.IsReflexive ℤ X := .of_isPerfPair D.P.toLinearMap
  have : Module.Free ℤ X := Module.free_of_finite_type_torsion_free'
  have : UniqueSums X :=
    (Module.Free.chooseBasis ℤ X).repr.toAddEquiv.uniqueSums_iff.mpr inferInstance
  have : IsDomain H := D.cell.1.isDomain
  obtain ⟨n, V, σ, hV, hσ, hVc, hVχ, hJ⟩ := exists_weightRep_of_comatrix hc hχ
  obtain ⟨d, hd⟩ := Algebra.FiniteType.exists_natCast_eq_ringKrullDim k (A := H ⧸ p)
  obtain ⟨l, hl⟩ := Algebra.FiniteType.exists_natCast_eq_ringKrullDim k (A := H)
  obtain ⟨h, hh, hhl⟩ : ∃ h : ℕ, p.height = h ∧ h + d = l := by
    have hdim := Algebra.FiniteType.height_add_ringKrullDim_quotient k p
    rw [hd, hl] at hdim
    have : IsNoetherianRing H := Algebra.FiniteType.isNoetherianRing k H
    obtain ⟨h, hh⟩ := ENat.ne_top_iff_exists.1 (p.height_ne_top (Ideal.IsPrime.ne_top ‹_›))
    rw [← hh] at hdim
    exact ⟨h, hh.symm, by exact_mod_cast hdim⟩
  have hxV (a : Fin N) : x a = s * V.mat g (σ a) (σ i₀) := by
    rw [hx, V.mat_apply, hVc]
    rfl
  have hVi : ∀ i ∈ Set.range σ, i ≠ σ i₀ → V.exps r i < V.exps r (σ i₀) := by
    rintro _ ⟨i, rfl⟩ hi
    rw [WeightRep.exps, WeightRep.exps, hVχ, hVχ]
    exact hi₀ i fun h => hi (h ▸ rfl)
  obtain ⟨z, hz, hza⟩ := exists_linear_forms (k := k) (x := x) p ((h - 1) / 2)
    fun i hi q hq hqp => by
      subst hqp
      let A := Algebra.adjoin H (Set.range fun j => x j / x i)
      have : Algebra.FiniteType H A := .adjoin_of_finite (Set.finite_range _)
      have : Algebra.FiniteType k A := .trans ‹Algebra.FiniteType k H› this
      obtain ⟨e, he⟩ := Algebra.FiniteType.exists_natCast_eq_ringKrullDim k (A := A ⧸ q)
      have hor := ringKrullDim_le_or hD V hV b hr hJ ⟨i₀, rfl⟩ hVi hy hg (fun _ h => h) hxV hi q
      rw [hd, hl, he] at hor
      rw [hd, he]
      norm_cast at hor ⊢
      omega
  refine ⟨_, z, ?_, fun j => Submodule.span_le_restrictScalars k H _ (hz j), hza⟩
  rw [hh]
  norm_cast
  omega

end StatementNotions.GenusOne

end
