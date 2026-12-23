import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.SplitStructure.Relation
import Canon.Lemmas.ClassicalLanglands.Schubert.SplitLoop.Loops
import Canon.Lemmas.MainEquivalence.CasselmanShalika.LoopLines
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Root points and torus points as lines of loops

For a series `r` the loops `x_i(c r)`, and for a coweight `y` and a power series `f` without
constant term the loops `y(c (1 + (c - 1) f))`, are lines of loops through the unit.  So they move
maximal irreducible subsets of stable sets of points of the affine Grassmannian into themselves.

## Main results

* `HopfAlgebra.CellDatum.x_mul_mem_closure`: root points.
* `HopfAlgebra.CellDatum.coweightArc_mul_mem`: torus points.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped Polynomial LaurentPolynomial

namespace HopfAlgebra.CellDatum

attribute [local instance] zariskiTopologyPoints

variable {k : Type u} [Field k]

/-- The value of a polynomial at `c` as a map of algebras. -/
private def evalHom (c : k) : CommAlgCat.of k k[X] ⟶ CommAlgCat.of k k :=
  CommAlgCat.ofHom (Polynomial.aeval c)

private theorem finite_evalHom (f : k[X]) (hf : f ≠ 0) : {c | evalHom c f = 0}.Finite :=
  (Polynomial.finite_setOfPred_isRoot hf).subset fun c hc => by
    rw [Set.mem_ofPred_eq, Polynomial.IsRoot.def, ← Polynomial.coe_aeval_eq_eval]
    exact hc

/-- The value of a Laurent polynomial at a unit `c` as a map of algebras. -/
private def evalUnitHom (c : kˣ) : CommAlgCat.of k k[T;T⁻¹] ⟶ CommAlgCat.of k k :=
  CommAlgCat.ofHom { LaurentPolynomial.eval₂ (RingHom.id k) c with
    commutes' := fun r => LaurentPolynomial.eval₂_C _ _ r }

private theorem finite_evalUnitHom (f : k[T;T⁻¹]) (hf : f ≠ 0) :
    {c | evalUnitHom c f = 0}.Finite := by
  obtain ⟨n, p, hp⟩ := f.exists_T_pow
  have hp0 : p ≠ 0 := by
    rintro rfl
    rw [map_zero, eq_comm, (LaurentPolynomial.isUnit_T n).mul_left_eq_zero] at hp
    exact hf hp
  refine ((Polynomial.finite_setOfPred_isRoot hp0).preimage
    (Units.val_injective.injOn)).subset fun c hc => ?_
  have h := congrArg (LaurentPolynomial.eval₂ (RingHom.id k) c) hp
  rw [LaurentPolynomial.eval₂_toLaurent, map_mul,
    show LaurentPolynomial.eval₂ (RingHom.id k) c f = 0 from hc, zero_mul] at h
  rwa [Set.mem_preimage, Set.mem_ofPred_eq, Polynomial.IsRoot.def, Polynomial.eval]

/-- The family `c ↦ c (1 + (c - 1) f)` over the Laurent polynomials. -/
private def torusFamily (f : PowerSeries k) : PowerSeries k[T;T⁻¹] :=
  (LaurentPolynomial.T 1 : k[T;T⁻¹]) • (1 + (LaurentPolynomial.T 1 - 1 : k[T;T⁻¹]) •
    PowerSeries.mapAlgHom (Algebra.ofId k k[T;T⁻¹]) f)

private theorem isUnit_torusFamily {f : PowerSeries k} (hf : PowerSeries.constantCoeff f = 0) :
    IsUnit (torusFamily f) := by
  refine PowerSeries.isUnit_iff_constantCoeff.2 ?_
  have : PowerSeries.constantCoeff (torusFamily f) = LaurentPolynomial.T 1 := by
    rw [torusFamily, PowerSeries.constantCoeff_smul, map_add, PowerSeries.constantCoeff_smul,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply (PowerSeries.mapAlgHom _ f),
      PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hf]
    simp
  rw [this]
  exact LaurentPolynomial.isUnit_T 1

private theorem map_torusFamily (f : PowerSeries k) (c : kˣ) :
    PowerSeries.mapAlgHom (evalUnitHom c).hom (torusFamily f) =
      (c : k) • (1 + ((c : k) - 1) • f) := by
  ext n
  have hT : (evalUnitHom c).hom (LaurentPolynomial.T 1) = c := by
    refine (LaurentPolynomial.eval₂_T (RingHom.id k) c 1).trans (by simp)
  have h1 : ∀ g : PowerSeries k[T;T⁻¹], PowerSeries.coeff n
      (PowerSeries.mapAlgHom (evalUnitHom c).hom g) = (evalUnitHom c).hom (PowerSeries.coeff n g) :=
    fun g => by rw [PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map]; rfl
  have h2 : (evalUnitHom c).hom (PowerSeries.coeff n
      (PowerSeries.mapAlgHom (Algebra.ofId k k[T;T⁻¹]) f)) = PowerSeries.coeff n f := by
    rw [PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map]
    exact (evalUnitHom c).hom.commutes _
  rw [h1, torusFamily]
  simp only [map_smul, map_add, smul_eq_mul, map_mul, map_sub, map_one, hT, h2,
    PowerSeries.coeff_one]
  split_ifs <;> simp

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {ι X Y : Type*} [AddCommGroup X]
  [AddCommGroup Y] (D : CellDatum k H ι X Y)

/-- The family `c ↦ x_i(c r)`. -/
private def rootLine (i : ι) (r : LaurentSeries k) : LoopGroup k H k[X] :=
  D.x i ((Polynomial.X : k[X]) • LaurentSeries.mapCoeffAlgHom (Algebra.ofId k k[X]) r)

private theorem loopBaseChange_rootLine (i : ι) (r : LaurentSeries k) (c : k) :
    loopBaseChange (evalHom c) (D.rootLine i r) = D.x i (c • r) := by
  refine (D.map_x _ i _).trans (congrArg (D.x i) (HahnSeries.ext (funext fun n => ?_)))
  change (Polynomial.aeval c) (Polynomial.X * Polynomial.C (r.coeff n)) = c * r.coeff n
  rw [map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
  rfl

/-- The loop of a coweight at an invertible power series. -/
def coweightArc (y : Y) (v : (PowerSeries k)ˣ) : LoopGroup k H k :=
  D.tor (cocharacterPoint (D.P.toLinearMap.flip y)
    (Units.map (LaurentSeries.ofPowerSeriesAlgHom k k : PowerSeries k →* LaurentSeries k) v))

/-- The family `c ↦ y(c (1 + (c - 1) f))`. -/
private def torusLine (y : Y) {f : PowerSeries k} (hf : PowerSeries.constantCoeff f = 0) :
    LoopGroup k H k[T;T⁻¹] :=
  D.tor (cocharacterPoint (D.P.toLinearMap.flip y) (Units.map
    (LaurentSeries.ofPowerSeriesAlgHom k k[T;T⁻¹] : PowerSeries k[T;T⁻¹] →* _)
      (isUnit_torusFamily hf).unit))

private theorem loopBaseChange_torusLine (y : Y) {f : PowerSeries k}
    (hf : PowerSeries.constantCoeff f = 0) (c : kˣ) (v : (PowerSeries k)ˣ)
    (hv : (v : PowerSeries k) = (c : k) • (1 + ((c : k) - 1) • f)) :
    loopBaseChange (evalUnitHom c) (D.torusLine y hf) = D.coweightArc y v := by
  refine (D.map_tor _ _).trans (congrArg D.tor ?_)
  rw [comp_cocharacterPoint]
  congr 1
  ext : 1
  refine (DFunLike.congr_fun (ofPowerSeriesAlgHom_mapAlgHom k (evalUnitHom c))
    (torusFamily f)).trans (congrArg (LaurentSeries.ofPowerSeriesAlgHom k k) ?_)
  rw [hv, ← map_torusFamily]
  rfl

variable [IsAlgClosed k] {A Z : Set ((loopQuotient k H).obj (CommAlgCat.of k k))}
  (hZ : Maximal (fun W => W ⊆ A ∧ IsIrreducible W) Z)
include hZ

/-- **Root points move a maximal irreducible subset into its closure.** -/
theorem x_mul_mem_closure {i : ι} {r : LaurentSeries k}
    (hA : ∀ g : LoopGroup k H k, loopQuotientPoint k H (CommAlgCat.of k k) g ∈ Z →
      {c : k | loopQuotientPoint k H (CommAlgCat.of k k) (D.x i (c • r) * g) ∉ A}.Finite)
    {g : LoopGroup k H k} (hg : loopQuotientPoint k H (CommAlgCat.of k k) g ∈ Z) :
    loopQuotientPoint k H (CommAlgCat.of k k) (D.x i r * g) ∈ closure Z := by
  have h := loop_mul_mem_closure_of_line (H := H) (ev := evalHom (k := k)) finite_evalHom
    (D.rootLine i r) hZ (o := 0) (by rw [loopBaseChange_rootLine, zero_smul, D.x_zero])
    (fun g hg => (hA g hg).subset fun c hc => by
      rw [Set.mem_ofPred_eq, loopBaseChange_rootLine] at hc
      exact hc) 1 hg
  rwa [loopBaseChange_rootLine, one_smul] at h

/-- **Torus points keep a maximal irreducible subset of a stable set.** -/
theorem coweightArc_mul_mem (y : Y)
    (hA : ∀ v g, loopQuotientPoint k H (CommAlgCat.of k k) g ∈ A →
      loopQuotientPoint k H (CommAlgCat.of k k) (D.coweightArc y v * g) ∈ A)
    {v : (PowerSeries k)ˣ} (hv : PowerSeries.constantCoeff (v : PowerSeries k) ≠ 1)
    {g : LoopGroup k H k} (hg : loopQuotientPoint k H (CommAlgCat.of k k) g ∈ Z) :
    loopQuotientPoint k H (CommAlgCat.of k k) (D.coweightArc y v * g) ∈ Z := by
  obtain ⟨c, hc⟩ := PowerSeries.isUnit_constantCoeff _ v.isUnit
  rw [← hc] at hv
  set f : PowerSeries k := ((c : k) - 1)⁻¹ • ((c : k)⁻¹ • (v : PowerSeries k) - 1) with hfdef
  have hf : PowerSeries.constantCoeff f = 0 := by
    rw [hfdef, PowerSeries.constantCoeff_smul, map_sub, PowerSeries.constantCoeff_smul, ← hc]
    simp
  have hvf : (v : PowerSeries k) = (c : k) • (1 + ((c : k) - 1) • f) := by
    rw [hfdef, smul_inv_smul₀ (sub_ne_zero.2 hv), add_sub_cancel, smul_inv_smul₀ c.ne_zero]
  have hL : ∀ e, ∃ w, loopBaseChange (evalUnitHom e) (D.torusLine y hf) = D.coweightArc y w :=
    fun e => ⟨Units.map (PowerSeries.mapAlgHom (evalUnitHom e).hom).toRingHom.toMonoidHom
      (isUnit_torusFamily hf).unit, D.loopBaseChange_torusLine y hf e _ (map_torusFamily f e)⟩
  have : Infinite kˣ := (unitsEquivNeZero (G₀ := k)).infinite_iff.2
    (Set.infinite_coe_iff.2 (Set.finite_singleton (0 : k)).infinite_compl)
  have h1 : D.coweightArc y 1 = 1 := by
    rw [coweightArc, map_one, ← torusPoint_one D.torus, tor]
    congr 1
    ext x
    simp [cocharacterPoint]
  have h := loop_mul_mem_of_line (H := H) (ev := evalUnitHom (k := k)) finite_evalUnitHom
    (D.torusLine y hf) hZ (o := 1) ?_ (fun g hg => ?_) (c := c) hg ?_
  · rwa [D.loopBaseChange_torusLine y hf c v hvf] at h
  · rw [D.loopBaseChange_torusLine y hf 1 1 (by simp), h1]
  · convert Set.finite_empty
    refine Set.eq_empty_of_forall_notMem fun e he => he ?_
    obtain ⟨w, hw⟩ := hL e
    rw [hw]
    exact hA w g (hZ.prop.1 hg)
  · obtain ⟨w, hw⟩ := hL c
    rw [hw]
    exact hA w g (hZ.prop.1 hg)

end HopfAlgebra.CellDatum
