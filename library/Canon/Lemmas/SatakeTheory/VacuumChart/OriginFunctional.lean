import Canon.Lemmas.DerivedGeometry.Covectors.Chart
import Canon.Lemmas.SatakeTheory.VacuumChart.GerbeFields
import Canon.Lemmas.SatakeTheory.VacuumChart.SimpleFunctional

/-!
# Covectors at the origin of a chart

A covector of the gerbe of square roots at the origin of a chart is a functional on the first
cohomology of the adjoint bundle.

## Main result

* `SatakeTheory.CoarseFunctor.AreOriginRows.exists_functional`
-/

noncomputable section

open CategoryTheory AlgebraicGeometry ClassicalLanglands ClassicalLanglands.BunG
open DerivedGeometry.ClassicalPrestack LanglandsStatement
open HopfAlgebra (PointDerivation adjointCoact antipode)
open ClassicalLanglands.Picard (TwoChartCover)
open SatakeTheory.CoarseFunctor.Presentation (Restriction)

universe u

namespace SatakeTheory.CoarseFunctor

/-- A functional that vanishes on a subspace has any values on a family of vectors that respect the
relations modulo the subspace. -/
private theorem exists_linearMap_of_forall {k V ι : Type*} [Field k] [AddCommGroup V] [Module k V]
    [Fintype ι] {N : Submodule k V} {κ : ι → V} {x : ι → k}
    (h : ∀ a : ι → k, ∑ l, a l • κ l ∈ N → ∑ l, a l * x l = 0) :
    ∃ θ : V →ₗ[k] k, (∀ v ∈ N, θ v = 0) ∧ ∀ l, θ (κ l) = x l := by
  classical
  let K : (ι → k) →ₗ[k] V ⧸ N := N.mkQ ∘ₗ Fintype.linearCombination k κ
  obtain ⟨θ, hθ⟩ : Fintype.linearCombination k x ∈ LinearMap.range K.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    exact fun a ha ↦ h a ((Submodule.Quotient.mk_eq_zero N).1 ha)
  refine ⟨θ ∘ₗ N.mkQ, fun v hv ↦ ?_, fun l ↦ ?_⟩
  · exact (congrArg θ ((Submodule.Quotient.mk_eq_zero N).2 hv)).trans (map_zero θ)
  · simpa [K, Fintype.linearCombination_apply_single] using LinearMap.congr_fun hθ (Pi.single l 1)

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {L : StackLine (bunStack X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))}
  {a : (squareRootGerbe L).obj} {n : ℕ} {S : SliceChart (squareRootGerbe L) a n}
  {A : Restriction (H := H) C S.point.point} {r : ℕ}
  {b : Module.Basis (Fin r) k (PointDerivation k H)} {d : Fin r → Fin r → H}
  {hd : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j}
  {T₀ : TwoChartTorsor H C.toTwoChartCurve k} {κ : Fin n → T₀.P.rows fun i j ↦ antipode k (d j i)}

/-- **Covectors at the origin of a chart** are functionals on the first cohomology of the adjoint
bundle. -/
theorem AreOriginRows.exists_functional (h : AreOriginRows hd S.coordinates A.family κ)
    {y : (squareRootGerbe L).obj}
    (hy : Function.Bijective (algebraMap k ((squareRootGerbe L).p.obj y))) (ζ : Covector y)
    (g : S.point ⟶ y) (hg : ∀ l, ((squareRootGerbe L).p.map g).hom (S.coordinates.coord l) = 0) :
    ∃ θ : (T₀.P.rows fun i j ↦ antipode k (d j i)) →ₗ[k] k, (∀ x, θ (T₀.cech _ 0 x) = 0) ∧
      ∀ l, algebraMap k _ (θ (κ l)) = ζ.coordinates S.coordinates g l := by
  obtain ⟨z, p, hz, hp⟩ := h
  have hz' : Function.Surjective z := fun x ↦ ⟨algebraMap k _ x, z.commutes x⟩
  let ι := AlgEquiv.ofBijective (Algebra.ofId k ((squareRootGerbe L).p.obj y)) hy
  have hgz (r) : ((squareRootGerbe L).p.map g).hom r = ι (z r) := by
    have h₁ : ι.symm.toAlgHom.comp ((squareRootGerbe L).p.map g).hom = z :=
      S.existsUnique_origin.unique (fun i ↦ (congrArg ι.symm (hg i)).trans (map_zero _)) hz
    rw [← h₁]
    exact (ι.apply_symm_apply _).symm
  -- the values are zero on the classes that are zero
  have key (a : Fin n → k) (ha : ∑ l, a l • κ l ∈ LinearMap.range (T₀.cech _ 0)) :
      ∑ l, a l * ι.symm (ζ.coordinates S.coordinates g l) = 0 := by
    obtain ⟨x, hx⟩ := ha
    choose f₀ f₁ hf hκ using hp
    let m (l : Fin n) := algebraMap k ((squareRootGerbe L).p.obj S.point) (a l)
    have hE := ExtendChartLifts.sum Finset.univ fun l ↦ (hf l).smul (m l)
    have hm (l) : z (m l) = a l := z.commutes (a l)
    have hc (l) : (∑ j, m j • S.coordinates.deriv j) (S.coordinates.coord l) = m l := by
      classical
      refine (congrFun (map_sum Derivation.coeFnAddMonoidHom (fun j ↦ m j • S.coordinates.deriv j)
        Finset.univ) _).trans ?_
      simp
    obtain ⟨x', hx'⟩ := hE.exists_sum_add_cech p fun i ↦ ⟨_, _, hf i, hκ i⟩
    simp only [hc, hm, ← hx, ← map_add (T₀.cech _ 0)] at hx'
    obtain ⟨D, e, he, hD, -⟩ := (isSubmersive_of_squareRootGerbe A
      S.hasInfinitesimalLifting).exists_extension hd hz' p hE hx'
    have h₁ := ζ.sum_eq_zero_of_isVertical S.coordinates g he.isVertical
    refine ι.injective ?_
    rw [map_zero, ← h₁, map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_mul, ι.apply_symm_apply, hgz, ← hm l, ← hc l]
    exact congrArg (ι · * _) (hD _).symm
  obtain ⟨θ, hθ, hκ⟩ := exists_linearMap_of_forall key
  exact ⟨θ, fun x ↦ hθ _ ⟨x, rfl⟩, fun l ↦ (congrArg ι (hκ l)).trans (ι.apply_symm_apply _)⟩

end SatakeTheory.CoarseFunctor

end
