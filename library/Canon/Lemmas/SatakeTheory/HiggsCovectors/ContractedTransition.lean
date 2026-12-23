import Canon.Lemmas.SatakeTheory.ArcOrbits.NearArcs
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.ChartCover
import Canon.Lemmas.SatakeTheory.Parabolic.ContractionFamily

/-!
# Contraction of a Borel subgroup to its torus

A cocharacter contracts a point of a Borel subgroup to its part in the torus.  This gives a family
of transitions between two charts of a curve.

## Main results

* `SatakeTheory.MainEquivalence.exists_contractedPoint`
* `SatakeTheory.MainEquivalence.exists_contractedTransition`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra SatakeTheory.CoarseFunctor
open ClassicalLanglands.Picard (TwoChartCover)

namespace SatakeTheory.MainEquivalence

section

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {D : TwoChartCover X.hom}
  {R R' : CommAlgCat.{u} k}

/-- Parameters are natural. -/
theorem overlapMap_overlapConst (φ : R ⟶ R') (r : R) :
    (overlapMap D φ).hom ((overlapConst D R).hom r) = (overlapConst D R').hom (φ.hom r) :=
  congr($(BunUnipotent.chartRight_map φ).hom r)

/-- Functions without parameters do not change at a point of the parameters. -/
theorem overlapMap_comp_eq_id (ψ : .of k k ⟶ R) (p : R ⟶ .of k k) :
    overlapMap D ψ ≫ overlapMap D p = 𝟙 _ := by
  rw [← Functor.map_comp, show ψ ≫ p = 𝟙 _ from CommAlgCat.hom_ext (Subsingleton.elim _ _)]
  exact CategoryTheory.Functor.map_id _ _

end

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (Q : BorelTorus k H Λ) (hH : IsReductive k H) {l : Λ →+ ℤ}

include hH in
/-- **The contraction of a point of a Borel subgroup** by a function `x`: where `x` vanishes it is a
point of the torus, and where `x` is invertible it is conjugate to the given point. -/
theorem exists_contractedPoint (hl : ∀ β ∈ Q.positiveRoots, 0 < l β) {A : Type u} [CommRing A]
    [Algebra k A] {g : Points k H A} (hg : ∀ f ∈ Q.borel, g.toAlgHom f = 0) :
    ∃ t : Points k H A, (∀ f, Q.torus f = 0 → t.toAlgHom f = 0) ∧
      (∀ f ∈ Q.radical, (t⁻¹ * g).toAlgHom f = 0) ∧
      ∀ {B : Type u} [CommRing B] [Algebra k B] (ψ : A →ₐ[k] B) (x : B), ∃ g' : Points k H B,
        (∀ {B' : Type u} [CommRing B'] [Algebra k B'] (f : B →ₐ[k] B'), f x = 0 →
          pointsMap k H f g' = pointsMap k H (f.comp ψ) t) ∧
        ∀ {B' : Type u} [CommRing B'] [Algebra k B'] (f : B →ₐ[k] B') (τ : Multiplicative Λ →* B'),
          (∀ β (n : ℕ), n = l β → τ (.ofAdd β) * f x ^ n = 1) →
            torusPoint (Q.torus : H →ₐ[k] AddMonoidAlgebra k Λ) τ * pointsMap k H f g' =
              pointsMap k H (f.comp ψ) g *
                torusPoint (Q.torus : H →ₐ[k] AddMonoidAlgebra k Λ) τ := by
  classical
  obtain ⟨ι, _, C, b, F, htor, -, -, _, -, hlpos, -, hrad, -, hpos⟩ := Q.exists_cellDatum hH
  obtain ⟨t, a, rfl, ha⟩ := BorelTorus.exists_cellPt_eq hH F htor hlpos hrad hg
  have h0 {R : Type u} [CommRing R] [Algebra k R] (t : Multiplicative Λ →* R) :
      C.cellPt t 0 = C.tor t := cellPoint_zero C.isRootHom t
  have hpos' (i) : i ∈ C.lneg ∨ 0 < l (C.P.root i) := by
    rw [C.mem_lneg_iff, hlpos, ← imp_iff_not_or]
    exact fun hi => hl _ (hpos.superset ⟨i, hi, rfl⟩)
  refine ⟨C.tor t, fun f hf => ?_, fun f hf => ?_, fun ψ x => ?_⟩
  · rw [← htor] at hf
    exact (congrArg (AddMonoidAlgebra.lift k A Λ t) hf).trans (map_zero _)
  · have : Q.radical.IsHopfIdeal k := Q.isUnipotentRadical.1.2.1.1
    have h1 : (C.tor t)⁻¹ * C.cellPt t a = (C.lpos.map fun i => C.x i (a i)).prod := by
      rw [CellDatum.cellPt, cellPoint, List.prod_eq_one, one_mul]
      · exact inv_mul_cancel_left _ _
      · intro p hp
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
        rw [ha i hi]
        exact (C.isRootHom i).rootPoint_zero
    obtain ⟨n, hn⟩ : (C.lpos.map fun i => C.x i (a i)).prod ∈ (subgroupPoints Q.radical).range := by
      refine Subgroup.list_prod_mem _ fun p hp => ?_
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
      exact exists_subgroupPoints_eq Q.radical fun c hc =>
        C.x_apply_eq_zero F htor b ((hlpos i).1 hi) (a i) (hrad ▸ hc)
    rw [h1, ← hn]
    exact subgroupPoints_vanish _ _ hf
  refine ⟨C.cellPt ((ψ : A →* _).comp t) fun i => x ^ (l (C.P.root i)).toNat * ψ (a i),
    fun f hf => ?_, fun f τ hτ => ?_⟩
  · rw [C.map_cellPt, C.map_tor, ← h0]
    refine congrArg (C.cellPt _) (funext fun i => ?_)
    rw [map_mul, map_pow, hf]
    obtain hi | hi := hpos' i
    · rw [ha i hi, map_zero, map_zero, mul_zero]
      rfl
    · rw [zero_pow (by omega), zero_mul]
      rfl
  · rw [← htor]
    refine mul_inv_eq_iff_eq_mul.1 ?_
    rw [C.map_cellPt, C.map_cellPt]
    refine (C.tor_cellPt τ _ _).trans (congrArg (C.cellPt _) (funext fun i => ?_))
    obtain hi | hi := hpos' i
    · rw [ha i hi, map_zero, map_zero, mul_zero, map_zero, mul_zero]
    · rw [map_mul, map_pow, ← mul_assoc, hτ _ _ (Int.toNat_of_nonneg hi.le), one_mul]
      rfl

include hH in
/-- **The contraction of a transition** in a Borel subgroup by a parameter `x`: where `x` vanishes
it is the part of the transition in the torus, and where `x` is invertible it is conjugate to it. -/
theorem exists_contractedTransition (hl : ∀ β ∈ Q.positiveRoots, l β < 0)
    {X : Over (Spec (CommRingCat.of k))} {D : TwoChartCover X.hom}
    {g : Points k H (overlapAlg D (.of k k))} (hg : ∀ f ∈ Q.borel, g.toAlgHom f = 0) :
    ∃ t : Points k H (overlapAlg D (.of k k)), (∀ f, Q.torus f = 0 → t.toAlgHom f = 0) ∧
      (∀ f ∈ Q.radical, (t⁻¹ * g).toAlgHom f = 0) ∧
      ∀ {R : CommAlgCat.{u} k} (ψ : .of k k ⟶ R) (x : R), ∃ g' : Points k H (overlapAlg D R),
        (∀ p : R ⟶ .of k k, p.hom x = 0 → pointsMap k H (overlapMap D p).hom g' = t) ∧
        ∀ {E : CommAlgCat.{u} k} (φ : R ⟶ E) (v : Eˣ), v = φ.hom x →
          torusPoint (Q.torus : H →ₐ[k] AddMonoidAlgebra k Λ) (((overlapConst D E).hom :
            E →* overlapAlg D E).comp (Parabolic.cocharacterUnit l v)) *
              pointsMap k H (overlapMap D φ).hom g' =
            pointsMap k H (overlapMap D (ψ ≫ φ)).hom g *
              torusPoint (Q.torus : H →ₐ[k] AddMonoidAlgebra k Λ) (((overlapConst D E).hom :
                E →* overlapAlg D E).comp (Parabolic.cocharacterUnit l v)) := by
  obtain ⟨t, ht, ht', hc⟩ := exists_contractedPoint Q hH (l := -l)
    (fun β hβ => neg_pos.2 (hl β hβ)) hg
  refine ⟨t, ht, ht', fun {R} ψ x => ?_⟩
  obtain ⟨g', hg₀, hg'⟩ := hc (overlapMap D ψ).hom ((overlapConst D R).hom x)
  refine ⟨g', fun p hp => ?_, fun {E} φ v hv => ?_⟩
  · refine (hg₀ _ (by rw [overlapMap_overlapConst, hp, map_zero])).trans ?_
    exact congrArg (fun f => pointsMap k H f.hom t) (overlapMap_comp_eq_id ψ p)
  · rw [show overlapMap D (ψ ≫ φ) = overlapMap D ψ ≫ overlapMap D φ from Functor.map_comp _ _ _]
    refine hg' _ _ fun β n hn => ?_
    have h : ((v ^ l β : Eˣ) : E) * (v : E) ^ n = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_add, hn,
        AddMonoidHom.neg_apply, add_neg_cancel, zpow_zero, Units.val_one]
    rw [overlapMap_overlapConst, ← hv, ← map_pow]
    exact (map_mul (overlapConst D E).hom _ _).symm.trans ((congrArg _ h).trans (map_one _))

end SatakeTheory.MainEquivalence

end
