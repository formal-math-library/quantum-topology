import Canon.Lemmas.LanglandsStatement.Whittaker.UnramifiedLine
import Canon.Lemmas.SatakeTheory.VacuumChart.RowDeformation

/-!
# Maps of a family to the trivial deformation of a member

## Main results

* `SatakeTheory.CoarseFunctor.sum_smul_mem_range_cech_of_hom`: they move the coordinates by vectors
  with Kodaira–Spencer class zero.
* `SatakeTheory.CoarseFunctor.isUnramifiedAt_of_deformation`: a family is unramified at the member if
  they take functions to constants.
-/

noncomputable section

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack
open HopfAlgebra (AffineTorsor PointDerivation adjointCoact antipode)
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)
open LanglandsSpectral (chartFamilies ChartFamily)

universe u

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}

/-- **Trivial deformations have Kodaira–Spencer class zero**: if a family maps to the trivial
deformation of a member, the class of the movement of the coordinates is zero. -/
theorem sum_smul_mem_range_cech_of_hom [Algebra.FiniteType k H] {R : Type u} [CommRing R]
    [Algebra k R] {n m : ℕ} {b : Module.Basis (Fin n) k (PointDerivation k H)}
    {d : Fin n → Fin n → H} {hd : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j}
    (c : CoordinateSystem k R (Fin m)) {T : TwoChartTorsor H C R} {T₀ : TwoChartTorsor H C k}
    {z : R →ₐ[k] k} (p : TwoChartTorsor.Hom z T T₀)
    {κ : Fin m → T₀.P.rows fun i j ↦ antipode k (d j i)}
    (hp : ∀ i, ∃ e₀ e₁, ExtendChartLifts T (c.deriv i) e₀ e₁ ∧
      ∀ a, p.map (e₀ a - e₁ a) = (adjointDerivation T₀.P hd (κ i)).1 (p.map a))
    {E : TwoChartTorsor H C (DualNumber k)}
    {s : TwoChartTorsor.Hom (TrivSqZeroExt.inlAlgHom k k k) T₀ E}
    {q : TwoChartTorsor.Hom (TrivSqZeroExt.fstHom k k k) E T₀}
    (hqs : (q.comp s).Agrees (TwoChartTorsor.Hom.id T₀)) {φ : R →ₐ[k] DualNumber k}
    (F : TwoChartTorsor.Hom φ T E) (hF : (q.comp F).Agrees p) :
    ∑ l, (φ (c.coord l)).snd • κ l ∈ LinearMap.range (T₀.cech _ 0) := by
  obtain ⟨δ₀, δ₁, δ, h₀, h₁, h₂, e₀, e₁⟩ := exists_isTorsorDerivation_of_twist
    (Prod.ext hqs.2.1 (Prod.ext hqs.2.2.1 hqs.2.2.2)) (η := 0) (θ := AffineTorsor.Hom.id E.P)
    (fun a ↦ by simp) { F with } (DFunLike.congr_fun hF.2.1) (DFunLike.congr_fun hF.2.2.1)
    (DFunLike.congr_fun hF.2.2.2)
  have hz (x) : (φ x).fst = z x := DFunLike.congr_fun hF.1 x
  have h := sub_sum_mem_range_cech hd c p hp (v := 0) (fun x y ↦ by
    show (φ (x * y)).snd = z x * (φ y).snd + z y * (φ x).snd
    rw [map_mul, TrivSqZeroExt.snd_mul, hz, hz]
    simp [mul_comm]) h₀ h₁ h₂ e₀ (by simpa using e₁)
  simpa using h

/-- **A family is unramified at a member** if its maps to the trivial deformation of the member over
the dual numbers take functions to constants. -/
theorem isUnramifiedAt_of_deformation {T₀ : TwoChartTorsor H C k} {w : ChartFamily H C}
    {g : w ⟶ (⟨.of k k, T₀⟩ : ChartFamily H C)}
    (h : ∀ (E : TwoChartTorsor H C (DualNumber k))
      (s : TwoChartTorsor.Hom (TrivSqZeroExt.inlAlgHom k k k) T₀ E)
      (q : TwoChartTorsor.Hom (TrivSqZeroExt.fstHom k k k) E T₀),
      (q.comp s).Agrees (TwoChartTorsor.Hom.id T₀) → ∀ (φ : w.base →ₐ[k] DualNumber k)
        (F : TwoChartTorsor.Hom φ w.family E), (q.comp F).Agrees g.map → ∀ x, (φ x).snd = 0) :
    IsUnramifiedAt (X := chartFamilies H C) g := by
  refine isUnramifiedAt_of_dualNumber (X := chartFamilies H C)
    (y := (⟨.of k k, T₀⟩ : ChartFamily H C)) (Field.toIsField k)
    fun (t : ChartFamily H C) i r e hir hi hr f hf ↦ ?_
  obtain ⟨E, ⟨ε⟩⟩ := t.family.exists_hom e.symm.toAlgHom
  obtain ⟨q, hq⟩ := ε.exists_agrees_factor (χ := TrivSqZeroExt.fstHom k k k) (χ' := r.base.hom)
    (AlgHom.ext fun x ↦ by
      obtain ⟨x, rfl⟩ := e.surjective x
      exact (congrArg TrivSqZeroExt.fst (e.symm_apply_apply x)).trans (hr x).symm) r.map
  have ha {w : ChartFamily H C} {f g : w ⟶ ⟨.of k k, T₀⟩} (h : f = g) : f.map.Agrees g.map :=
    h ▸ TwoChartTorsor.Hom.agrees_rfl _
  have h₀ := (hq.comp_right f.map).trans (ha hf)
  have h₁ := h E ((ε.comp i.map).copy (AlgHom.ext fun a ↦ (e.symm_apply_eq.2 (hi a)).symm)) q
    ⟨AlgHom.ext fun _ ↦ rfl, ((hq.comp_right i.map).trans (ha hir)).2⟩ _ (ε.comp f.map) h₀
  ext x
  have h₂ : e.symm (f.base.hom x) = .inl (g.base.hom x) :=
    TrivSqZeroExt.ext (DFunLike.congr_fun h₀.1 x) (h₁ x)
  exact (e.symm_apply_eq.1 h₂).trans (hi _).symm

end SatakeTheory.CoarseFunctor
