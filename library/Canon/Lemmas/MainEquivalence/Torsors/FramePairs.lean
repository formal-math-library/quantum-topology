import Canon.Lemmas.MainEquivalence.CurveClasses.BorelApproximation
import Canon.Lemmas.MainEquivalence.Regular.ChartFunctions
import Canon.Lemmas.MainEquivalence.Regular.RootDifferentials
import Canon.Lemmas.MainEquivalence.Torsors.RationalPlaces
import Canon.Lemmas.MainEquivalence.Torsors.TorusPairs
import Canon.Lemmas.FurtherProofs.SemistableCriterion.DedekindCharts
import Canon.MainEquivalence.MovedFrame

/-!
# Frames for split pairs

Every divisor with values in the coweights of a torus is the divisor of a torus bundle, glued on two
charts of the curve by functions without zeros or poles on the overlap. The differentials of a split
pair with this divisor are then linear forms on the cocycles of the simple roots.

## Main results

* `LanglandsStatement.TorusFrame.exists_cover_hom`
* `LanglandsStatement.TorusFrame.exists_divisor_eq`
* `LanglandsStatement.TorusFrame.exists_isPair`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicSet ClassicalLanglands CurveField HopfAlgebra
  SatakeTheory.MainEquivalence TensorProduct KaehlerDifferential
open ClassicalLanglands.Picard (TwoChartCover)
open Multiplicative (ofAdd)

namespace LanglandsStatement.TorusFrame

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (P : BorelTorus k H Λ)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- The two charts of a rational function. -/
theorem exists_cover_coord {t : FunctionField X} (ht : Transcendental k t) :
    ∃ C : TwoChartCover X.hom, ∀ y : Place k (FunctionField X),
      (FunctionField.ofOverlap C (C.toTwoChartCurve.coord k) ∈ y.ring ↔ t ∈ y.ring) ∧
      ((FunctionField.ofOverlap C (C.toTwoChartCurve.coord k))⁻¹ ∈ y.ring ↔ t⁻¹ ∈ y.ring) := by
  have := CurveBridge.isIntegral X.hom
  obtain ⟨C, h₀, h₁⟩ := Picard.exists_twoChartCover_regular_iff X.hom ht
  refine ⟨C, fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := FunctionField.exists_place_eq y
  exact ⟨(coord_mem_ring_iff C x).1.trans (h₀ ⟨_, isClosed_singleton_ratPointImage x⟩),
    (coord_mem_ring_iff C x).2.trans (h₁ ⟨_, isClosed_singleton_ratPointImage x⟩)⟩

/-- **Charts for functions of given orders**: a divisor with values in the coweights of a torus is
that of a point of the torus over the overlap of two charts. -/
theorem exists_cover_hom (d : Place k (FunctionField X) →₀ (Λ →+ ℤ)) :
    ∃ (C : TwoChartCover X.hom) (γ : Multiplicative Λ →* C.toTwoChartCurve.A),
      ∀ y : Place k (FunctionField X),
        (FunctionField.ofOverlap C (C.toTwoChartCurve.coord k) ∈ y.ring → d y = 0) ∧
        (FunctionField.ofOverlap C (C.toTwoChartCurve.coord k) ∉ y.ring → ∀ m, d y m =
          -ord y (FunctionField.ofOverlap C (1 ⊗ₜ γ (ofAdd m)))) := by
  classical
  let b := Module.Free.chooseBasis ℤ Λ
  choose f hf using fun j ↦ exists_forall_ord_eq (k := k) (K := FunctionField X)
    d.support.finite_toSet fun y ↦ -d y (b j)
  let γ : Multiplicative Λ →* (FunctionField X)ˣ :=
    AddMonoidHom.toMultiplicativeLeft (b.constr ℤ fun j ↦ Additive.ofMul (f j)).toAddMonoidHom
  have hγ (j) : γ (ofAdd (b j)) = f j := congrArg Additive.toMul (b.constr_basis ℤ _ j)
  have ho (y : Place k (FunctionField X)) (g : Λ →+ ℤ)
      (h : ∀ j, ord y (f j : FunctionField X) = g (b j)) (m) :
      ord y (γ (ofAdd m) : FunctionField X) = g m := by
    let o : Λ →+ ℤ := .mk' (fun m ↦ ord y (γ (ofAdd m) : FunctionField X)) fun m n ↦ by
      rw [ofAdd_add, map_mul, Units.val_mul, ord_mul y (Units.ne_zero _) (Units.ne_zero _)]
    have ho : o = g := AddMonoidHom.toIntLinearMap_injective (b.ext fun j ↦
      (congrArg (fun u : (FunctionField X)ˣ ↦ ord y (u : FunctionField X)) (hγ j)).trans (h j))
    exact DFunLike.congr_fun ho m
  -- the other zeros and poles
  let S : Set (Place k (FunctionField X)) := ⋃ j, {y | ord y (f j : FunctionField X) ≠ 0}
  have hS : S.Finite := Set.finite_iUnion fun j ↦ finite_setOf_ord_ne_zero (k := k) _
  have hS' {y} (hy : y ∉ S) (m) : ord y (γ (ofAdd m) : FunctionField X) = 0 :=
    ho y 0 (fun j ↦ by_contra fun h ↦ hy (Set.mem_iUnion.2 ⟨j, h⟩)) m
  obtain ⟨u, hu⟩ := exists_transcendental (k := k) (K := FunctionField X)
  obtain ⟨a, -⟩ := exists_notMem_ring hu
  obtain ⟨t, ht⟩ := exists_forall_ord_eq ((d.support.finite_toSet.union hS).union
    (Set.finite_singleton a)) fun y ↦ if y ∈ d.support then -1 else 1
  have htr : Transcendental k (t : FunctionField X) := fun h ↦ by
    obtain ⟨c, hc⟩ := minpoly.degree_eq_one_iff.1 (IsAlgClosed.degree_eq_one_of_irreducible k
      (minpoly.irreducible h.isIntegral))
    have := ht a (Or.inr rfl)
    rw [← hc, CurveField.ord_algebraMap] at this
    split_ifs at this
    all_goals omega
  obtain ⟨C, hC⟩ := exists_cover_coord htr
  have := C.isDedekindDomain₀ k
  have := C.isDedekindDomain₁ k
  have hψ := isFunctionField_ofOverlap C
  let i : C.toTwoChartCurve.A →ₐ[k] FunctionField X :=
    (FunctionField.ofOverlap C).comp Algebra.TensorProduct.includeRight
  have hi : Function.Injective i := hψ.injective.comp
    (Algebra.TensorProduct.lid k C.toTwoChartCurve.A).symm.injective
  have hr (m) : (γ m : FunctionField X) ∈ i.range := by
    obtain ⟨z, hz⟩ := (hψ.mem_range_iff (γ m : FunctionField X)).2 fun y h h' ↦ by
      rw [(hC y).1, mem_ring_iff _ t.ne_zero] at h
      rw [(hC y).2, mem_ring_iff _ (inv_ne_zero t.ne_zero), ord_inv] at h'
      have h₁ : y ∉ S := fun hy ↦ by
        have := ht y (Or.inl (Or.inr hy))
        split_ifs at this
        all_goals omega
      exact (mem_ring_iff _ (γ m).ne_zero).2 (hS' h₁ m.toAdd).ge
    obtain ⟨z, rfl⟩ := (Algebra.TensorProduct.lid k C.toTwoChartCurve.A).symm.surjective z
    exact ⟨z, hz⟩
  let γ' : Multiplicative Λ →* C.toTwoChartCurve.A :=
    ((AlgEquiv.ofInjective i hi).symm : i.range →* C.toTwoChartCurve.A).comp
      (((Units.coeHom _).comp γ).codRestrict i.range hr)
  have hγ' (m) : FunctionField.ofOverlap C (1 ⊗ₜ γ' m) = γ m :=
    congrArg Subtype.val ((AlgEquiv.ofInjective i hi).apply_symm_apply ⟨γ m, hr m⟩)
  refine ⟨C, γ', fun y ↦ ⟨fun hy ↦ ?_, fun hy m ↦ ?_⟩⟩
  · by_contra hd
    have := ht y (Or.inl (Or.inl (Finsupp.mem_support_iff.2 hd)))
    rw [if_pos (Finsupp.mem_support_iff.2 hd)] at this
    have := (mem_ring_iff _ t.ne_zero).1 ((hC y).1.1 hy)
    omega
  · rw [hγ']
    by_cases hd : y ∈ d.support
    · exact neg_eq_iff_eq_neg.1 (ho y (-d y) (fun j ↦ hf j y hd) m).symm
    · have h₂ : ord y (t : FunctionField X) < 0 := not_le.1 fun h ↦
        hy ((hC y).1.2 ((mem_ring_iff _ t.ne_zero).2 h))
      have h₃ : y ∉ S := fun h ↦ by
        have := ht y (Or.inl (Or.inr h))
        rw [if_neg hd] at this
        omega
      rw [hS' h₃, Finsupp.notMem_support_iff.1 hd]
      rfl

/-- **Torus bundles with a given divisor.** -/
theorem exists_divisor_eq (d : Place k (FunctionField X) →₀ (Λ →+ ℤ)) :
    ∃ (F : SchemeTorsor P.torusGroup X) (w : TorusFrame F), ∀ y : Place k (FunctionField X),
      (FunctionField.ofOverlap w.cover (w.curve.coord k) ∈ y.ring → d y = 0) ∧
      (FunctionField.ofOverlap w.cover (w.curve.coord k) ∉ y.ring → ∀ m, d y m =
        -ord y (FunctionField.ofOverlap w.cover (1 ⊗ₜ w.point (ofAdd m)))) :=
  have ⟨C, γ, h⟩ := exists_cover_hom d
  ⟨_, ofPoint P C γ, h⟩

variable {P} [CharZero k] [Algebra.FiniteType k H] {F : SchemeTorsor P.torusGroup X}
  {w : TorusFrame F} {ι Y : Type u} [Fintype ι] [AddCommGroup Y] {D : CellDatum k H ι Λ Y}
  {b : D.P.Base}

/-- **The linear forms of a split pair** of a torus bundle. -/
theorem exists_isPair {p : RootPair X D b}
    (hp : ∀ y : Place k (FunctionField X),
      (FunctionField.ofOverlap w.cover (w.curve.coord k) ∈ y.ring → p.divisor y = 0) ∧
      (FunctionField.ofOverlap w.cover (w.curve.coord k) ∉ y.ring → ∀ m, p.divisor y m =
        -ord y (FunctionField.ofOverlap w.cover (1 ⊗ₜ w.point (ofAdd m))))) :
    ∃ l : ι → Module.Dual k w.curve.A, w.IsPair l p ∧
      (∀ j, w.coboundaries (D.P.root j) ≤ LinearMap.ker (l j)) ∧ ∀ j, l j ≠ 0 ↔ j ∈ b.support := by
  classical
  have := w.cover.isDedekindDomain₀ k
  have := w.cover.isDedekindDomain₁ k
  have hψ := isFunctionField_ofOverlap w.cover
  let η (i : ι) : Ω[FunctionField X⁄k] := if hi : i ∈ b.support then p.form ⟨i, hi⟩ else 0
  have hη (i : b.support) : η i = p.form i := dif_pos i.2
  have hη' (i) (hi : i ∉ b.support) : η i = 0 := dif_neg hi
  obtain ⟨l, hl, -⟩ := D.exists_forall_eq_finsum_placeResidue b
    (FunctionField.ofOverlap w.cover) η
  refine ⟨-l, ⟨fun hy ↦ (hp _).1 hy, fun hy ↦ (hp _).2 hy, fun i a ↦ ?_⟩, fun j a ha ↦ ?_,
    fun j ↦ ?_⟩
  · exact (neg_neg (l i a)).trans (hη i ▸ hl i a)
  · refine neg_eq_zero.2 ((hl j a).trans (hψ.finsum_placeResidue_eq_zero (fun y hy ↦ ?_)
      (fun y hy ↦ ?_) ha))
    · by_cases hj : j ∈ b.support
      · have h := p.nonneg ⟨j, hj⟩ y
        rw [(hp y).1 hy] at h
        rw [← one_smul (FunctionField X) (η j), hη ⟨j, hj⟩, smul_mem_regularForms_iff y
          (p.form_ne_zero _), mem_ordGE, ord_one]
        exact Or.inr (by simpa using h)
      · exact hη' j hj ▸ zero_mem _
    · by_cases hj : j ∈ b.support
      · have h := p.nonneg ⟨j, hj⟩ y
        rw [hη ⟨j, hj⟩, smul_mem_regularForms_iff y (p.form_ne_zero _), mem_ordGE]
        rw [map_neg, (hp y).2 hy, neg_neg, formDivisor_apply] at h
        exact Or.inr (neg_le_iff_add_nonneg'.2 h)
      · rw [hη' j hj, smul_zero]
        exact zero_mem _
  · rw [Pi.neg_apply, neg_ne_zero]
    refine ⟨fun h ↦ by_contra fun hj ↦ h (LinearMap.ext fun a ↦ ?_), fun hj h ↦ ?_⟩
    · rw [hl, hη' j hj]
      simp
    · refine p.form_ne_zero ⟨j, hj⟩ (hη ⟨j, hj⟩ ▸ hψ.eq_zero_of_finsum_placeResidue fun a ↦ ?_)
      obtain ⟨a, rfl⟩ := (Algebra.TensorProduct.lid k w.curve.A).symm.surjective a
      exact (hl j a).symm.trans (h ▸ rfl)

end LanglandsStatement.TorusFrame
