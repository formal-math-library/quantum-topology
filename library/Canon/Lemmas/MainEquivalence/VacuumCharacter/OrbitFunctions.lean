import Canon.Lemmas.MainEquivalence.Chart.RootCoordinates
import Canon.MainEquivalence.OrbitLoop

/-!
# The universal loop of a Whittaker orbit from functions on a chart

The parameters of the universal loop of an orbit are Laurent polynomials in the uniformiser. So the
loop comes from a point with values in any algebra over which the uniformiser is a unit. We compute
the coordinate of a simple root at this point.

## Main results

* `HopfAlgebra.CellDatum.map_unitProduct`: the point.
* `LanglandsStatement.IsSimpleRootCoordinate.pointHom_act`,
  `LanglandsStatement.IsSimpleRootCoordinate.exists_hasRootValue`: the coordinate.
-/

noncomputable section

universe u

open HopfAlgebra PositiveGradedBialgebra
open Multiplicative (ofAdd)
open scoped TensorProduct

namespace HopfAlgebra.CellDatum

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι : Type u}
  {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y) (b : D.P.Base)
  {m : ι → ℤ} {ν : Y} {A T : Type u} [CommRing A] [Algebra k A] [CommRing T] [Algebra k T]

variable (α : MvPolynomial (D.OrbitIndex b m ν) A →ₐ[k] T) (s : Tˣ)

open Classical in
/-- The terms of the parameter of a root with numbers in a set, as in `orbitParameter`, with a unit
in place of the uniformiser. -/
def unitParameter (p : ℕ → Prop) [DecidablePred p] (i : ι) : T :=
  if h : b.IsPos i then ∑ j : Fin _, if p j then
    α (.X ⟨⟨i, h⟩, j⟩) * (s ^ ((j : ℤ) - m i) : Tˣ) else 0 else 0

/-- The parameters vanish where the coordinates do. -/
theorem unitParameter_mem_span (p : ℕ → Prop) [DecidablePred p] (i : ι) :
    D.unitParameter b α s p i ∈ Ideal.span (Set.range (α ∘ MvPolynomial.X)) := by
  rw [unitParameter]
  split_ifs with h
  · refine Ideal.sum_mem _ fun j _ ↦ ?_
    split_ifs
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨_, rfl⟩)
    · exact zero_mem _
  · exact zero_mem _

/-- The whole parameter. -/
theorem unitParameter_add (i : {i // b.IsPos i}) :
    D.unitParameter b α s (· = 0) i + D.unitParameter b α s (· ≠ 0) i =
      ∑ j : Fin _, α (.X ⟨i, j⟩) * (s ^ ((j : ℤ) - m i) : Tˣ) := by
  rw [unitParameter, unitParameter, dif_pos i.2, dif_pos i.2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : (j : ℕ) = 0 <;> simp [hj]

variable {α s} {l : T →ₐ[k] LaurentSeries (MvPolynomial (D.OrbitIndex b m ν) A)}
  (hα : ∀ a, l (α a) = HahnSeries.C a) (hs : l s = HahnSeries.single 1 1)

include hα hs in
/-- The Laurent series of the parameters. -/
theorem map_unitParameter (p : ℕ → Prop) [DecidablePred p] (i : {i // b.IsPos i}) :
    l (D.unitParameter b α s p i) = D.orbitParameter b m ν A p i := by
  have hz (e : ℤ) : l (s ^ e : Tˣ) = HahnSeries.single e 1 := by
    let σ : Multiplicative ℤ →* LaurentSeries (MvPolynomial (D.OrbitIndex b m ν) A) :=
      { toFun e := HahnSeries.single e.toAdd 1
        map_one' := rfl
        map_mul' e e' := by simp [HahnSeries.single_mul_single] }
    have h : (l : T →* _).comp ((Units.coeHom T).comp (zpowersHom Tˣ s)) = σ :=
      MonoidHom.ext_mint (by simpa [σ] using hs)
    exact DFunLike.congr_fun h (ofAdd e)
  rw [unitParameter, dif_pos i.2, map_sum, orbitParameter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs
  · rw [map_mul, hα, hz, HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]
  · exact map_zero l

include hα hs in
/-- **The universal loop of an orbit** comes from a point over an algebra with a unit in place of
the uniformiser. -/
theorem map_unitProduct (hpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i) :
    pointsMap k H l ((D.lpos.map fun i ↦ D.x i (D.unitParameter b α s (· = 0) i)).prod *
      (D.lpos.map fun i ↦ D.x i (D.unitParameter b α s (· ≠ 0) i)).prod) =
        D.orbitLoop b m ν A := by
  have h (p : ℕ → Prop) [DecidablePred p] :
      pointsMap k H l (D.lpos.map fun i ↦ D.x i (D.unitParameter b α s p i)).prod =
        D.rootProduct b (D.orbitParameter b m ν A p) := by
    rw [map_list_prod, List.map_map, rootProduct]
    refine congrArg List.prod (List.map_congr_left fun i hi ↦ ?_)
    have hi' := (hpos i).1 hi
    rw [dif_pos hi', Function.comp_apply, D.map_x]
    exact congrArg _ (D.map_unitParameter b hα hs p ⟨i, hi'⟩)
  rw [map_mul, h (· = 0), h (· ≠ 0), orbitLoop]

end HopfAlgebra.CellDatum

/-- A function `a` on the Borel subgroup is `κ` times the parameter of the root `i` on the products
of root elements, one for each positive root. -/
def HopfAlgebra.CellDatum.HasRootValue {k H Λ ι : Type u} [Field k] [IsAlgClosed k] [CommRing H]
    [HopfAlgebra k H] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {Y : Type*}
    [AddCommGroup Y] (D : CellDatum k H ι Λ Y) (P : Pinning k H Λ) (a : H ⧸ P.borel) (i : ι)
    (κ : k) : Prop :=
  ∀ ⦃R : Type u⦄ [CommRing R] [Algebra k R] (r : ι → R) (n : Points k (H ⧸ P.radical) R),
    subgroupPoints P.radical n = (D.lpos.map fun j ↦ D.x j (r j)).prod →
      pointHom n (P.radicalRestriction a) = κ • r i

namespace LanglandsStatement.IsSimpleRootCoordinate

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {P : Pinning k H Λ} {α : Λ} {ξ a : H ⧸ P.borel}
  (h : IsSimpleRootCoordinate P α ξ a) (hG : IsReductive k H)

include h hG

/-- Conjugation by the torus scales the coordinate of a simple root. -/
theorem pointHom_act {R : Type u} [CommRing R] [Algebra k R] (t : Multiplicative Λ →* R)
    (n : Points k (H ⧸ P.radical) R) :
    pointHom ((CharacterAction.conjugation P.isNormalised_radical).act t n)
        (P.radicalRestriction a) = t (ofAdd α) * pointHom n (P.radicalRestriction a) := by
  let ι (n : Points k (H ⧸ P.radical) R) : Points k (H ⧸ P.borel) R :=
    Points.ofAlgHom k _ ((pointHom n).comp (P.radicalRestriction : H ⧸ P.borel →ₐ[k] _))
  let T : Points k (H ⧸ P.borel) R := Points.ofAlgHom k _ ((AddMonoidAlgebra.lift k R Λ t).comp
    (P.torusRestriction : H ⧸ P.borel →ₐ[k] AddMonoidAlgebra k Λ))
  have e : ι ((CharacterAction.conjugation P.isNormalised_radical).act t n) * T = T * ι n := by
    refine subgroupPoints_injective P.borel ?_
    have h₁ (n) : subgroupPoints P.borel (ι n) = subgroupPoints P.radical n := Units.ext rfl
    have h₂ : subgroupPoints P.borel T = torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ) t :=
      Units.ext rfl
    rw [map_mul, map_mul, h₁, h₁, h₂, CharacterAction.subgroupPoints_act, inv_mul_cancel_right]
  have := congrArg (pointHom · a) e
  simp only [h.pointHom_mul] at this
  have h₁ (n) : pointHom (ι n) ξ = 1 :=
    (congrArg (pointHom n) (h.radicalRestriction_eq_one hG)).trans (map_one _)
  have h₂ : pointHom T ξ = t (ofAdd α) :=
    (congrArg (AddMonoidAlgebra.lift k R Λ t) h.character_torus).trans (by simp)
  have h₃ : pointHom T a = 0 :=
    (congrArg (AddMonoidAlgebra.lift k R Λ t) h.coordinate_torus).trans (map_zero _)
  rw [h₁, h₂, h₃, mul_zero, zero_add, add_zero] at this
  exact this

/-- **The coordinate at a product of root elements**, one for each positive root. -/
theorem exists_hasRootValue {ι Y : Type u} [AddCommGroup Y] {D : CellDatum k H ι Λ Y}
    (hD : D.torus = P.torus) (hpos : ∀ i ∈ D.lpos, D.P.root i ∈ P.positiveRoots) {i : ι}
    (hi : i ∈ D.lpos) (hα : D.P.root i = α) : ∃ κ : k, κ ≠ 0 ∧ D.HasRootValue P a i κ := by
  obtain ⟨c, hc, hv⟩ := h.exists_pointHom_ofFn hG hD
  refine ⟨c i, (hc i (hpos i hi)).2 hα, fun R _ _ r n hn ↦ ?_⟩
  obtain ⟨t, rfl⟩ := List.get_of_mem hi
  refine (hv (i := D.lpos.get) (x := fun t ↦ r (D.lpos.get t)) (fun t ↦ hpos _ (List.get_mem _ t))
    (hn.trans (congrArg List.prod (List.ofFn_getElem_eq_map _ _).symm))).trans
      (Finset.sum_eq_single t (fun t' _ ht ↦ ?_) fun h ↦ absurd (Finset.mem_univ t) h)
  have hc' : c (D.lpos.get t') = 0 := by
    by_contra h0
    exact ht ((List.nodup_iff_injective_get.1 D.lpos_nodup) (D.P.root.injective
      (((hc _ (hpos _ (List.get_mem _ t'))).1 h0).trans hα.symm)))
  rw [hc', zero_smul]

end LanglandsStatement.IsSimpleRootCoordinate

end
