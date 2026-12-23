import Canon.ClassicalLanglands.DModule.Linear
import Canon.Lemmas.LanglandsStatement.ExtensionByZero.Stratification
import Canon.Lemmas.SatakeTheory.SchubertCells.CoordinateCell
import Canon.Lemmas.SatakeTheory.SchubertCells.EvenStrata

/-!
# Local de Rham cohomology of a union of cells

Let finitely many strata be given on a smooth scheme, each a coordinate subspace in an affine open
with polynomial coordinates. Then the local de Rham cohomology `Ext^q(O_Z, O)` of a closed union
`Z` of them lives in even degrees, has as dimension in degree `2 m` the number of its cells of
codimension `m`, and that of a smaller closed union injects into it.

## Main results

* `SatakeTheory.isPrime_span_coord`: coordinate subspaces of affine space are integral.
* `SatakeTheory.IsCellChart`: a subset is a coordinate subspace of a polynomial chart.
* `SatakeTheory.finrank_ext_cells`: the count of cells.
* `SatakeTheory.injective_ext_cells`: smaller closed unions inject.
-/

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands LanglandsStatement Semipurity

noncomputable section

namespace SatakeTheory

attribute [local instance] sectionsAlgebra SheafOfModules.hasExt

/-- The ideal of a coordinate subspace of affine space is prime. -/
theorem isPrime_span_X {σ R : Type*} [CommRing R] [IsDomain R] (s : Set σ) :
    (Ideal.span (MvPolynomial.X '' s : Set (MvPolynomial σ R))).IsPrime := by
  classical
  let f : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
    MvPolynomial.aeval fun i => if i ∈ s then 0 else MvPolynomial.X i
  suffices h : Ideal.span (MvPolynomial.X '' s : Set (MvPolynomial σ R)) = RingHom.ker f from
    h ▸ RingHom.ker_isPrime f
  have hle : Ideal.span (MvPolynomial.X '' s : Set (MvPolynomial σ R)) ≤ RingHom.ker f :=
    Ideal.span_le.2 <| by
      rintro _ ⟨i, hi, rfl⟩
      simp [f, hi]
  let J : Ideal (MvPolynomial σ R) := Ideal.span (MvPolynomial.X '' s)
  have heq : Ideal.Quotient.mkₐ R J = (Ideal.Quotient.mkₐ R J).comp f :=
    MvPolynomial.algHom_ext fun i => by
      by_cases hi : i ∈ s
      · simpa [f, hi, Ideal.Quotient.eq_zero_iff_mem, J] using
          Ideal.subset_span (Set.mem_image_of_mem MvPolynomial.X hi)
      · simp [f, hi]
  have hsub : ∀ p, p - f p ∈ J := fun p => Ideal.Quotient.eq.1 (DFunLike.congr_fun heq p)
  refine le_antisymm hle fun p (hp : f p = 0) => ?_
  simpa [hp] using hsub p

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}

omit [CharZero k] in
/-- The coordinates cut out an integral subspace of a polynomial chart. -/
theorem isPrime_span_coord {U : X.left.Opens} {n m : ℕ}
    (c : CoordinateSystem k Γ(X.left, U) (Fin n))
    (hpoly : Function.Bijective
      (MvPolynomial.aeval c.coord : MvPolynomial (Fin n) k →ₐ[k] Γ(X.left, U)))
    (e : Fin m → Fin n) : (Ideal.span (Set.range fun j => c.coord (e j))).IsPrime := by
  have := isPrime_span_X (R := k) (Set.range e)
  let A := AlgEquiv.ofBijective _ hpoly
  have h := Ideal.map_isPrime_of_equiv A.toRingEquiv
    (I := Ideal.span (MvPolynomial.X '' Set.range e : Set (MvPolynomial (Fin n) k)))
  rw [Ideal.map_span, ← Set.range_comp, ← Set.range_comp] at h
  convert h using 3
  funext j
  exact (MvPolynomial.aeval_X c.coord (e j)).symm

variable (X) in
/-- A subset is the zero locus of `m` of the coordinates of an affine open whose functions are the
polynomials in them. -/
def IsCellChart (Y : Set X.left) (m : ℕ) : Prop :=
  ∃ (U : X.left.Opens) (_ : IsAffineOpen U) (n : ℕ) (c : CoordinateSystem k Γ(X.left, U) (Fin n))
    (_ : Function.Bijective
      (MvPolynomial.aeval c.coord : MvPolynomial (Fin n) k →ₐ[k] Γ(X.left, U)))
    (e : Fin m ↪ Fin n), Y = (U : Set X.left) \ ⋃ j, ↑(X.left.basicOpen (c.coord (e j)))

variable [Smooth X.hom]

/-- A cell has local de Rham cohomology in twice its codimension only, and there a line. -/
theorem IsCellChart.ext_eq [IsAlgClosed k] {Y : Set X.left} {m : ℕ} (h : IsCellChart X Y m)
    (hY : IsLocallyClosed Y) (q : ℕ) :
    (q ≠ 2 * m →
      Subsingleton (Ext.{u} ((extendByZero hY).obj (structureModule X)) (structureModule X) q)) ∧
    FiniteDimensional k (Ext.{u} ((extendByZero hY).obj (structureModule X)) (structureModule X) q) ∧
    Module.finrank k (Ext.{u} ((extendByZero hY).obj (structureModule X)) (structureModule X) q) =
      if q = 2 * m then 1 else 0 := by
  obtain ⟨U, hU, n, c, hpoly, e, hYeq⟩ := h
  have : HasExt.{u} (ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj (op U))) :=
    CategoryTheory.hasExt_of_enoughProjectives _
  have : IsNoetherianRing Γ(X.left, U) :=
    isNoetherianRing_of_ringEquiv (MvPolynomial (Fin n) k)
      (AlgEquiv.ofBijective _ hpoly).toRingEquiv
  refine ⟨fun hq => subsingleton_ext_cell_of_ne hU c hpoly e hY hYeq hq, ?_⟩
  by_cases hq : q = 2 * m
  · subst hq
    obtain ⟨E⟩ := nonempty_linearEquiv_coordinateSubspace hU c e hY hYeq
      (isPrime_span_coord c hpoly e)
    exact ⟨Module.Finite.equiv E.symm, by rw [E.finrank_eq, Module.finrank_self, if_pos rfl]⟩
  · have := subsingleton_ext_cell_of_ne hU c hpoly e hY hYeq hq
    exact ⟨inferInstance, by rw [Module.finrank_zero_of_subsingleton, if_neg hq]⟩

variable [IsAlgClosed k] {Λ : Type*} [PartialOrder Λ] [Finite Λ] (S : Strata X.left.toPresheafedSpace.carrier Λ)
  {m : Λ → ℕ} (hm : ∀ a, IsCellChart X (S.stratum a) (m a))

include hm in
/-- The local de Rham cohomology of a closed union of cells: odd degrees vanish, and the dimension
in each degree is the number of cells of half that codimension. -/
theorem finrank_ext_cells (C : LowerSet Λ) (q : ℕ) :
    FiniteDimensional k (Ext.{u} ((extendByZero (S.isClosed_closedUnion C).isLocallyClosed).obj
      (structureModule X)) (structureModule X) q) ∧
    (Odd q → Subsingleton (Ext.{u} ((extendByZero (S.isClosed_closedUnion C).isLocallyClosed).obj
      (structureModule X)) (structureModule X) q)) ∧
    Module.finrank k (Ext.{u} ((extendByZero (S.isClosed_closedUnion C).isLocallyClosed).obj
      (structureModule X)) (structureModule X) q) = Nat.card {a // a ∈ C ∧ q = 2 * m a} := by
  classical
  let T := S.toExtStratification (structureModule X)
  have hconc : ∀ a q, q ≠ 2 * m a → Subsingleton (Ext (T.stratumObj a) (structureModule X) q) :=
    fun a q hq => ((hm a).ext_eq (S.isLocallyClosed a) q).1 hq
  have (a : Λ) (q : ℕ) : FiniteDimensional k (Ext (T.stratumObj a) (structureModule X) q) :=
    ((hm a).ext_eq (S.isLocallyClosed a) q).2.1
  obtain ⟨hfin, hdim⟩ := T.finrank_ext_eq_sum (k := k) (structureModule X) hconc C q
  refine ⟨hfin, fun hq => T.subsingleton_closedObj_of_parity (structureModule X) 0 C
    (fun a _ => T.subsingleton_stratum_of_odd (structureModule X) hconc a) q hq, hdim.trans ?_⟩
  refine (Finset.sum_congr rfl fun a _ =>
    ((hm a).ext_eq (S.isLocallyClosed a) q).2.2).trans ?_
  rw [Finset.sum_boole, Nat.cast_id]
  exact (Nat.card_eq_finsetCard _).symm.trans
    (Nat.card_congr (Equiv.subtypeEquivRight fun a => by simp))

include hm in
/-- The local de Rham cohomology of a smaller closed union of cells injects into that of a
larger one. -/
theorem injective_ext_cells {C D : LowerSet Λ} (hlt : D < C) (q : ℕ) :
    Function.Injective fun β : Ext.{u} ((extendByZero (S.isClosed_closedUnion D).isLocallyClosed).obj
      (structureModule X)) (structureModule X) q =>
      (Ext.mk₀ (S.restr (structureModule X) hlt.le)).comp β (zero_add q) :=
  (S.toExtStratification (structureModule X)).injective_restr_of_parity (structureModule X) 0 C
    (fun a _ => ExtStratification.subsingleton_stratum_of_odd _ _
      (fun a q hq => ((hm a).ext_eq (S.isLocallyClosed a) q).1 hq) a) hlt q

end SatakeTheory
