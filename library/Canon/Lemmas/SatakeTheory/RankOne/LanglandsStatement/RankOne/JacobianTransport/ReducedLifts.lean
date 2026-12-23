import Canon.Lemmas.DerivedGeometry.ReducedPoints.RanIndexContractible
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.Descent.PointsInOpen

/-!
# Lifts of points over reduced quotients

A point of a smooth separated scheme over the reduced quotient of an algebra, of finite type or
not, lifts to the algebra: it comes from the reduced quotient of a subalgebra of finite type.

## Main results

* `DerivedGeometry.ReductionPoint.exists_lift_of_reduction`: the lift.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace SatakeTheory.RankOne.DerivedGeometry.ReductionPoint

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- **A point over a reduced quotient lifts to the algebra.** -/
theorem exists_lift_of_reduction [Smooth X.hom] [IsSeparated X.hom] (R : CommAlgCat.{u} k)
    (x : (algSpec (CommRingCat.of k)).obj (op ((CommAlgCat.nilradicalReduction k).obj R)) ⟶ X) :
    ∃ l : (algSpec (CommRingCat.of k)).obj (op R) ⟶ X, reductionInclusion R ≫ l = x := by
  obtain ⟨S, s, hs⟩ := ReducedPoints.exists_algebraPoints_descends X
    ((CommAlgCat.nilradicalReduction k).obj R) x
  obtain ⟨t, ht⟩ := S.2
  choose lifts hlifts using fun a : t => Ideal.Quotient.mk_surjective (I := nilradical R) a.1
  let R₀ : Subalgebra k R := Algebra.adjoin k (Set.range lifts)
  let π : R →ₐ[k] (R ⧸ nilradical R) := Ideal.Quotient.mkₐ k (nilradical R)
  have hmap : R₀.map π = S.1 := by
    rw [AlgHom.map_adjoin, ← ht, ← Set.range_comp]
    refine congrArg _ (Set.ext fun a => ?_)
    simp only [Set.mem_range, Function.comp_apply, π, Ideal.Quotient.mkₐ_eq_mk, hlifts]
    exact ⟨fun ⟨b, hb⟩ => hb ▸ b.2, fun ha => ⟨⟨a, ha⟩, rfl⟩⟩
  let q : R₀ →ₐ[k] S.1 := (π.comp R₀.val).codRestrict S.1 fun r => by
    rw [← hmap]; exact ⟨r, r.2, rfl⟩
  have hq : Function.Surjective q := fun a => by
    obtain ⟨r, hr, hra⟩ := (hmap.symm ▸ a.2 : a.1 ∈ R₀.map π)
    exact ⟨⟨r, hr⟩, Subtype.ext hra⟩
  have hker : ∀ r, q r = 0 ↔ r ∈ nilradical R₀ := fun r => by
    rw [mem_nilradical, ← IsNilpotent.map_iff (f := R₀.val) Subtype.val_injective,
      ← mem_nilradical, ← Ideal.Quotient.eq_zero_iff_mem]
    exact Subtype.ext_iff
  let qb : (R₀ ⧸ nilradical R₀) →ₐ[k] S.1 :=
    Ideal.Quotient.liftₐ (nilradical R₀) q fun r hr => (hker r).2 hr
  have hqb : Function.Bijective qb := by
    refine ⟨(injective_iff_map_eq_zero qb).2 fun r hr => ?_, fun a => ?_⟩
    · obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
      exact Ideal.Quotient.eq_zero_iff_mem.2 ((hker r).1 hr)
    · obtain ⟨r, rfl⟩ := hq a
      exact ⟨Ideal.Quotient.mk _ r, rfl⟩
  let e := AlgEquiv.ofBijective qb hqb
  let B : CommAlgCat.{u} k := CommAlgCat.of k R₀
  let ι : B ⟶ R := CommAlgCat.ofHom R₀.val
  let e' : (ReducedPoints.diagram _).obj S ⟶ (CommAlgCat.nilradicalReduction k).obj B :=
    CommAlgCat.ofHom e.symm.toAlgHom
  have hft : Algebra.FiniteType k B :=
    (Subalgebra.fg_iff_finiteType R₀).1 (Subalgebra.fg_def.2 ⟨_, Set.finite_range lifts, rfl⟩)
  obtain ⟨l, hl⟩ := exists_lift (X := X)
    ⟨⟨B, hft⟩, (algSpec (CommRingCat.of k)).map e'.op ≫ s⟩
  refine ⟨(algSpec (CommRingCat.of k)).map ι.op ≫ l, ?_⟩
  have he : e' ≫ (CommAlgCat.nilradicalReduction k).map ι = (ReducedPoints.cocone _).ι.app S := by
    refine CommAlgCat.hom_ext (AlgHom.ext fun a => ?_)
    obtain ⟨r, rfl⟩ := hq a
    have hr : e.symm (q r) = Ideal.Quotient.mk _ r := by
      rw [AlgEquiv.symm_apply_eq]
      rfl
    change ((CommAlgCat.nilradicalReduction k).map ι).hom (e.symm (q r)) = _
    rw [hr]
    rfl
  rw [← Category.assoc, ← reductionInclusion_naturality, Category.assoc]
  refine (congrArg (_ ≫ ·) hl).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine Eq.trans (congrArg (fun g => g ≫ (show (algSpec (CommRingCat.of k)).obj
    (op ((ReducedPoints.diagram _).obj S)) ⟶ X from s)) ?_) hs
  refine ((algSpec (CommRingCat.of k)).map_comp _ _).symm.trans ?_
  exact congrArg (fun g => (algSpec (CommRingCat.of k)).map (Quiver.Hom.op g)) he

end SatakeTheory.RankOne.DerivedGeometry.ReductionPoint

end
