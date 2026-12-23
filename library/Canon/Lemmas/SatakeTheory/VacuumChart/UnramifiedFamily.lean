import Canon.Lemmas.SatakeTheory.VacuumChart.DeepReduction
import Canon.Lemmas.SatakeTheory.VacuumChart.DualNumberMaps
import Canon.Lemmas.SatakeTheory.VacuumChart.SplitRows
import Canon.Lemmas.SatakeTheory.VacuumChart.TrivialDeformation

/-!
# The charts at the induced torsors are unramified

The induced torsors of a family of torsors of a torus with positive degrees at the positive roots,
and their twists by exponentials, are a family that is unramified at the induced torsors: the
exponentials have independent classes, and the torsors of the torus are determined.

## Main results

* `SatakeTheory.CoarseFunctor.DeepFamily.isUnramifiedAt`: **the family is unramified**.
-/

noncomputable section

open CategoryTheory RightComodule
open HopfAlgebra (PointDerivation adjointCoact adjointComodule BorelTorus IsReductive)
open ClassicalLanglands.BunG DerivedGeometry.ClassicalPrestack
open ClassicalLanglands.Picard (TwoChartCurve)
open LanglandsSpectral (FamilyAlong chartFamilies ChartFamily)

universe u

namespace SatakeTheory.CoarseFunctor.DeepFamily

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] [IsAddTorsionFree Λ] (hG : IsReductive k H) {C : TwoChartCurve k}
  {P : BorelTorus k H Λ} {n : ℕ} {b : Module.Basis (Fin n) k (PointDerivation k H)}
  {d : Fin n → Fin n → H} {hd : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j}
  (D : DeepFamily C P hd) {T₀ : TwoChartTorsor H C k}
  (g : D.family ⟶ (⟨.of k k, T₀⟩ : ChartFamily H C))
  (hg : ∀ i, g.base.hom (.X i : MvPolynomial (Fin D.rank) D.Base) = 0)

include hG hg in
/-- The coefficients of the exponentials do not move in the trivial deformation of an induced
torsor. -/
theorem apply_X_eq_zero {E : TwoChartTorsor H C (DualNumber k)}
    {s : TwoChartTorsor.Hom (TrivSqZeroExt.inlAlgHom k k k) T₀ E}
    {q : TwoChartTorsor.Hom (TrivSqZeroExt.fstHom k k k) E T₀}
    (hqs : (q.comp s).Agrees (TwoChartTorsor.Hom.id T₀))
    {φ : MvPolynomial (Fin D.rank) D.Base →ₐ[k] DualNumber k}
    (F : TwoChartTorsor.Hom φ D.family.family E) (hF : (q.comp F).Agrees g.map) (i : Fin D.rank) :
    φ (.X i) = 0 := by
  obtain ⟨q₀, -, -, hq₀⟩ := exists_hom_of_twist (fun p hp ↦ by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hp
    exact hg i) g.map
  obtain ⟨U₀, ⟨u⟩⟩ := D.torus.exists_hom (g.base.hom.comp
    (IsScalarTower.toAlgHom k D.Base (MvPolynomial (Fin D.rank) D.Base)))
  obtain ⟨r₀, hr₀⟩ := D.reduction.exists_familyAlong_hom (q₀.comp D.inclusion) u
  obtain ⟨c, hc₀, hc₁⟩ := D.coordinates.exists_mvPolynomial D.rank
  have hdc := (isComatrix_of_coact (M := adjointComodule k H) hd).transpose_antipode
  obtain ⟨κ, hκ, hκ₀, hκ₁⟩ := exists_twistRows hG hd hdc D.reduction r₀ hr₀ D.inclusion D.field_map
    hg (q := q₀) (fun _ ↦ rfl) hc₀ hc₁
  have h := sum_smul_mem_range_cech_of_hom c g.map (hq₀ ▸ hκ) hqs F hF
  have hr (l) := map_mem_weightRows (f := (q₀.comp D.inclusion).homOverlap) (u := u.homOverlap)
    (r' := r₀.hom) hr₀.comp (D.row_mem l)
  have hw (l) : κ l ∈ weightRows r₀.hom _ (Fin.append 0 D.weight l) := by
    induction l using Fin.addCases with
    | left l => simpa using hκ₀ l
    | right l =>
      rw [hκ₁, Fin.append_right]
      exact hr l
  classical
  have h₀ := sub_mem h (sum_filter_mem_range_cech r₀ hdc hw h 0)
  rw [Finset.sum_filter, Fin.sum_univ_add, Fin.sum_univ_add] at h₀
  simp only [Fin.append_left, Fin.append_right, D.weight_ne_zero, Pi.zero_apply, if_true, if_false,
    Finset.sum_const_zero, add_zero, add_sub_cancel_left, hκ₁, hc₁] at h₀
  have h₁ := eq_zero_of_sum_mem_range_cech r₀ hdc (p := fun ψ ↦ -ψ ∈ P.positiveRoots)
    D.neg_weight_mem hr (D.existsUnique_sub_sum_mem _ r₀ _ u hr₀) h₀
  exact TrivSqZeroExt.ext ((DFunLike.congr_fun hF.1 _).trans (hg i)) (congrFun h₁ i)

include hG hg in
/-- **The family is unramified at the induced torsors.** -/
theorem isUnramifiedAt : IsUnramifiedAt (X := chartFamilies H C) g := by
  refine isUnramifiedAt_of_deformation fun E s q hqs φ F hF x ↦ ?_
  let f : D.family ⟶ ⟨.of k (DualNumber k), E⟩ := ⟨CommAlgCat.ofHom φ, F⟩
  let i : (⟨.of k k, T₀⟩ : ChartFamily H C) ⟶ ⟨.of k (DualNumber k), E⟩ := ⟨CommAlgCat.ofHom _, s⟩
  have h := D.base_eq_of_hasNoMaps hG (f := f) (g := g ≫ i)
    (D.apply_X_eq_zero hG g hg hqs F hF) (fun j ↦ (congrArg i.base.hom (hg j)).trans (map_zero _))
    fun U V ⟨u⟩ ⟨v⟩ χ ψ h ↦ by
      obtain ⟨U₀, ⟨u₀⟩⟩ := U.exists_hom (TrivSqZeroExt.fstHom k k k)
      obtain ⟨V₀, ⟨v₀⟩⟩ := V.exists_hom (TrivSqZeroExt.fstHom k k k)
      exact .of_dualNumber .refl (fun _ ↦ rfl) u₀ v₀
        (D.hasNoMaps k _ _ U₀ V₀ ⟨u₀.comp u⟩ ⟨v₀.comp v⟩ χ ψ h)
  exact congrArg (fun f ↦ (f.hom x).snd) h

end SatakeTheory.CoarseFunctor.DeepFamily
