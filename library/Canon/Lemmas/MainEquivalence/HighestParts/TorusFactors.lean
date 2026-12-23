import Canon.Lemmas.MainEquivalence.CasselmanShalika.SeparatingWeights
import Canon.Lemmas.MainEquivalence.HighestParts.SchubertPoles

/-!
# Factors of points of a torus

Let `G` be a connected reductive group with maximal torus `T`, let `A` be a semilocal algebra in an
algebra `K`, and let `t`, `t'` be points of `T` over `K`.  Suppose that `t t'` is the product of two
points `g`, `g'` of `G`, and that `g` and `g'` have at most the poles of `t` and `t'` in the
irreducible representations.  Then `g` is `t` up to a point of `G` over `A`.

One representation of regular highest weight shows that `g` is a point of `T` up to a point over
`A`.  The highest weight vectors of all representations compare this point with `t`.

## Main results

* `MainEquivalence.exists_ker_torus_le_fixedIdeal`: the centraliser of a regular cocharacter.
* `MainEquivalence.exists_point_isUnit_apply`: translates of a vector with an invertible coordinate.
* `MainEquivalence.exists_mul_pointsMap_eq_torusPoint`: the factors.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra PositiveGradedBialgebra SatakeTheory.Parabolic
open SatakeTheory.MainEquivalence (exists_forall_coroot_nonneg)
open scoped TensorProduct

namespace MainEquivalence

section Torus

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {X : Type u}
  [AddCommGroup X] {φ : H →ₐc[k] AddMonoidAlgebra k X} {R : Type u} [CommRing R] [Algebra k R]

/-- A point that satisfies the equations of a torus is a point of the torus. -/
theorem exists_torusPoint_eq_of_forall (hφ : Function.Surjective φ) {g : Points k H R}
    (hg : ∀ a, φ a = 0 → pointHom g a = 0) :
    ∃ s : Multiplicative X →* R, torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X) s = g := by
  let f := AlgHom.liftOfSurjective (φ : H →ₐ[k] AddMonoidAlgebra k X) hφ (pointHom g) hg
  refine ⟨(f : AddMonoidAlgebra k X →* R).comp (AddMonoidAlgebra.of k X),
    Units.ext (WithConv.ext (AlgHom.ext fun a => ?_))⟩
  have e : AddMonoidAlgebra.lift k R X
      ((f : AddMonoidAlgebra k X →* R).comp (AddMonoidAlgebra.of k X)) = f :=
    algHom_ext_single fun x => by simp
  change AddMonoidAlgebra.lift k R X _ (φ a) = pointHom g a
  rw [e]
  exact AlgHom.liftOfSurjective_apply (φ : H →ₐ[k] AddMonoidAlgebra k X) hφ (pointHom g) hg a

/-- The matrix coefficients of a point of a torus. -/
theorem pointHom_torusPoint_coeffMap {V : FDComod k H} {χ : X} {v : V}
    (hv : v ∈ FDComod.weightSpace φ V χ) (ξ : V →ₗ[k] k) (t : Multiplicative X →* R) :
    pointHom (torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X) t) (FDComod.coeffMap V ξ v) =
      algebraMap k R (ξ v) * t (.ofAdd χ) := by
  have h := FDComod.pointHom_mul_torusPoint V hv ξ (1 : Points k H R) t
  rwa [one_mul, pointHom_one, FDComod.counit_coeffMap] at h

end Torus

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]

/-- **Translates with an invertible coordinate.**  A linear map from an irreducible representation
to a semilocal algebra that does not vanish at the residue fields takes a unit as value at a
translate of any given vector. -/
theorem exists_point_isUnit_apply {V : FDComod k H} [Simple V] {A : Type u} [CommRing A]
    [Algebra k A] [Finite (MaximalSpectrum A)] {α : V →ₗ[k] A}
    (hα : ∀ p : MaximalSpectrum A, ∃ w, α w ∉ p.asIdeal) {v : V} (hv : v ≠ 0) :
    ∃ γ : H →ₐ[k] k, IsUnit (α (FDComod.act γ.toLinearMap V v)) := by
  have := Fintype.ofFinite (MaximalSpectrum A)
  have : IsDomain H := isDomain_of_connectedSpace k H
  have key (p : MaximalSpectrum A) : ∃ c : V →ₗ[k] k, V.coeffMap c v ≠ 0 ∧
      ∀ w, α w ∈ p.asIdeal → c w = 0 := by
    obtain ⟨w, hw⟩ := hα p
    let q : A →ₐ[k] A ⧸ p.asIdeal := Ideal.Quotient.mkₐ k _
    obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_eq_one k (x := q (α w))
      fun h => hw (Ideal.Quotient.eq_zero_iff_mem.1 h)
    obtain ⟨γ, hγ⟩ := exists_point_apply_act_ne_zero (c := ψ ∘ₗ q.toLinearMap ∘ₗ α) hψ hv
    refine ⟨ψ ∘ₗ q.toLinearMap ∘ₗ α, fun h => hγ ?_, fun w hw => ?_⟩
    · rw [FDComod.apply_act, h, map_zero]
    · change ψ (q (α w)) = 0
      rw [show q (α w) = 0 from Ideal.Quotient.eq_zero_iff_mem.2 hw, map_zero]
  choose c hc hc' using key
  obtain ⟨γ, hγ⟩ : ∃ γ : H →ₐ[k] k, γ (∏ p, V.coeffMap (c p) v) ≠ 0 := by
    by_contra! h
    exact Finset.prod_ne_zero_iff.2 (fun p _ => hc p) (OpenOrbit.eq_zero_of_forall_point _ h)
  refine ⟨γ, ?_⟩
  by_contra h
  obtain ⟨p, hp, hp'⟩ := exists_max_ideal_of_mem_nonunits h
  rw [map_prod] at hγ
  refine Finset.prod_ne_zero_iff.1 hγ ⟨p, hp⟩ (Finset.mem_univ _) ?_
  rw [← AlgHom.toLinearMap_apply, ← FDComod.apply_act]
  exact hc' _ _ hp'

variable {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (hH : IsReductive k H) (B : BorelTorus k H X)

include hH

/-- **The centraliser of a regular cocharacter is the torus.** -/
theorem exists_ker_torus_le_fixedIdeal : ∃ l : X →+ ℤ, (∀ α ∈ B.positiveRoots, 0 < l α) ∧
    ∀ a, B.torus a = 0 → a ∈ fixedIdeal (innerAction B.torus) l := by
  obtain ⟨ι, _, R, -, _, ⟨D⟩⟩ := hH.exists_rootDecomposition B.torus_surjective fun _ =>
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero B.torus_surjective B.isMaximalTorus hH
  obtain ⟨b, -, -, hpos, -⟩ := D.exists_triangularFrame_borelLie
  obtain ⟨l, hl⟩ := exists_regular b
  refine ⟨l, ?_, fun a ha => ?_⟩
  · rintro _ h
    obtain ⟨i, hi, rfl⟩ := hpos ▸ h
    exact (hl i).1.1 hi
  · rw [eq_generatedIdeal_idealLie (k := k) (fixedIdeal (innerAction B.torus) l)]
    refine ker_le_generatedIdeal B.torus ?_ ha
    rw [toSubmodule_idealLie_fixed D, ← range_torusLieHom]
    refine sup_le le_rfl (Submodule.span_le.2 ?_)
    rintro _ ⟨i, hi, rfl⟩
    exact absurd hi (hl i).2

/-- Each weight is a difference of highest weights. -/
theorem exists_isDominantWeight_add (x : X) :
    ∃ y, B.IsDominantWeight y ∧ B.IsDominantWeight (y + x) := by
  obtain ⟨ι, _, R, -, _, ⟨D⟩⟩ := hH.exists_rootDecomposition B.torus_surjective fun _ =>
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero B.torus_surjective B.isMaximalTorus hH
  obtain ⟨b, -, hb, hpos, -⟩ := D.exists_triangularFrame_borelLie
  obtain ⟨s, hs⟩ := exists_forall_coroot_nonneg b 0
  obtain ⟨t, ht⟩ := exists_forall_coroot_nonneg b x
  refine ⟨_, (BorelTorus.isDominantWeight_iff hb hpos).2 fun i hi => ?_,
    (BorelTorus.isDominantWeight_iff hb hpos).2 (ht _ (le_max_right s t))⟩
  exact (hs _ (le_max_left s t) i hi).trans_eq (by rw [add_zero])

variable {A K : Type u} [CommRing A] [Algebra k A] [Finite (MaximalSpectrum A)] [CommRing K]
  [Algebra k K] {j : A →ₐ[k] K} (hj : Function.Injective j) {t t' : Multiplicative X →* K}
  {g : Points k H K}
  (hg : ∀ {V : FDComod.{u, u} k H} {χ : X}, Simple V → B.IsHighestWeight V χ →
    ∀ (η : V →ₗ[k] k) (w : V), ∃ a,
      t (.ofAdd (-χ)) * pointHom g (FDComod.coeffMap V η w) = j a)
  (hg' : ∀ {V : FDComod.{u, u} k H} {χ : X}, Simple V → B.IsHighestWeight V χ →
    ∀ (η : V →ₗ[k] k) (w : V), ∃ a, t' (.ofAdd (-χ)) *
      pointHom (g⁻¹ * torusPoint (B.torus : H →ₐ[k] AddMonoidAlgebra k X) (t * t'))
        (FDComod.coeffMap V η w) = j a)

include hj hg hg'

/-- Factors with small poles of a point of the torus lie in the torus, up to integral points. -/
theorem exists_torusPoint_eq_mul : ∃ (s : Multiplicative X →* K) (n : Points k H A),
    torusPoint (B.torus : H →ₐ[k] AddMonoidAlgebra k X) s = g * pointsMap k H j n := by
  obtain ⟨l, hl, hker⟩ := exists_ker_torus_le_fixedIdeal hH B
  have hl' : B.IsDominant l := fun α hα => (hl α hα).le
  obtain ⟨ι, _, R, -, _, ⟨D⟩⟩ := hH.exists_rootDecomposition B.torus_surjective fun _ =>
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero B.torus_surjective B.isMaximalTorus hH
  obtain ⟨χ, hχ, -, -, hlχ⟩ := exists_isDominantWeight_of_isDominant hH B hl'
  obtain ⟨V, hV, hVχ⟩ := BorelTorus.exists_simple_isHighestWeight D hχ
  obtain ⟨v, ξ, hv, hξv, hξ, hlt⟩ := exists_highestCoordinate hH B hl' hlχ hVχ
  let m : Points k H K := torusPoint (B.torus : H →ₐ[k] AddMonoidAlgebra k X) (t * t')
  have hu : t (.ofAdd (-χ)) * t' (.ofAdd (-χ)) * pointHom m (FDComod.coeffMap V ξ v) = j 1 := by
    rw [pointHom_torusPoint_coeffMap (hv ▸ Submodule.mem_span_singleton_self v), hξv, map_one,
      one_mul, ← MonoidHom.mul_apply, ← map_mul, ← ofAdd_add, neg_add_cancel, ofAdd_zero, map_one,
      map_one]
  choose y hy using fun w => hg hV hVχ ξ w
  choose z hz using fun η => hg' hV hVχ η v
  let α : V →ₗ[k] A :=
    { toFun := y
      map_add' := fun w w' => hj (by rw [map_add, ← hy, ← hy, ← hy, map_add, map_add, mul_add])
      map_smul' := fun c w => hj (by
        rw [← hy, map_smul, map_smul, mul_smul_comm, hy, RingHom.id_apply, map_smul]) }
  obtain ⟨γ, hγ⟩ := exists_point_isUnit_apply (α := α) (v := v) (fun p => by
    by_contra! h
    refine p.isMaximal.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
    have h1 : (1 : A) = ∑ i, y (Module.finBasis k V i) * z ((Module.finBasis k V).coord i) := by
      refine hj ?_
      rw [← hu, ← mul_inv_cancel_left g m, pointHom_mul_coeffMap_eq_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, ← hy, ← hz, mul_mul_mul_comm]
    rw [h1]
    exact sum_mem fun i _ => Ideal.mul_mem_right _ _ (h _)) fun h => by simp [h] at hξv
  obtain ⟨n, hn⟩ := exists_mul_mem_levi hH B hl' hlχ hv hξv hξ hlt hVχ hj (g := g) (m := m)
    (fun a ha => (congrArg (AddMonoidAlgebra.lift k K X (t * t'))
      (apply_eq_zero_of_mem_fixedIdeal B.torus l ha)).trans (map_zero _))
    (hg hV hVχ) (hg' hV hVχ) ⟨1, isUnit_one, hu⟩
    (γ := Points.ofAlgHom k H ((Algebra.ofId k _).comp γ)) ⟨_, hγ, by
      have h : V.coact v = ∑ i, Module.finBasis k V i ⊗ₜ[k]
          FDComod.coeffMap V ((Module.finBasis k V).coord i) v :=
        (FDComod.sum_basis_tmul_coordTensor _ _).symm
      have hw : FDComod.act γ.toLinearMap V v = ∑ i,
          γ (FDComod.coeffMap V ((Module.finBasis k V).coord i) v) • Module.finBasis k V i := by
        simp [FDComod.act_apply, h]
      have hγ' (x : H) : pointHom (pointsMap k H j (Points.ofAlgHom k H
          ((Algebra.ofId k A).comp γ))) x = algebraMap k K (γ x) := j.commutes _
      rw [pointHom_mul_coeffMap_eq_sum, hw, map_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, map_smul, Algebra.smul_def, hγ', ← show _ = j (α _) from hy _]
      ring⟩
  obtain ⟨s, hs⟩ := exists_torusPoint_eq_of_forall B.torus_surjective fun a ha =>
    hn a (hker a ha)
  exact ⟨s, n, hs⟩

/-- **Factors with small poles of a point of the torus** are points of the torus, up to integral
ones. -/
theorem exists_mul_pointsMap_eq_torusPoint : ∃ n : Points k H A,
    g * pointsMap k H j n = torusPoint (B.torus : H →ₐ[k] AddMonoidAlgebra k X) t := by
  obtain ⟨ι, _, R, -, _, ⟨D⟩⟩ := hH.exists_rootDecomposition B.torus_surjective fun _ =>
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero B.torus_surjective B.isMaximalTorus hH
  obtain ⟨s, n, hs⟩ := exists_torusPoint_eq_mul hH B hj hg hg'
  have hone (t : Multiplicative X →* K) (x : X) : t (.ofAdd (-x)) * t (.ofAdd x) = 1 := by
    rw [← map_mul, ← ofAdd_add, neg_add_cancel, ofAdd_zero, map_one]
  have e : pointsMap k H j n⁻¹ *
      (g⁻¹ * torusPoint (B.torus : H →ₐ[k] AddMonoidAlgebra k X) (t * t')) =
        torusPoint (B.torus : H →ₐ[k] AddMonoidAlgebra k X) (s.comp invMonoidHom * (t * t')) := by
    have h : torusPoint (B.torus : H →ₐ[k] AddMonoidAlgebra k X) (s.comp invMonoidHom) *
        torusPoint (B.torus : H →ₐ[k] AddMonoidAlgebra k X) s = 1 := by
      rw [← torusPoint_mul, ← torusPoint_one B.torus]
      exact congrArg _ (MonoidHom.ext fun x => hone s x.toAdd)
    rw [torusPoint_mul _ (s.comp invMonoidHom), eq_inv_of_mul_eq_one_left h, map_inv, ← mul_assoc,
      ← mul_inv_rev, ← hs]
  have key {χ : X} (hχ : B.IsDominantWeight χ) : (∃ a, s (.ofAdd χ) * t (.ofAdd (-χ)) = j a) ∧
      ∃ a, s (.ofAdd (-χ)) * t (.ofAdd χ) = j a := by
    obtain ⟨V, hV, hVχ⟩ := BorelTorus.exists_simple_isHighestWeight D hχ
    obtain ⟨L, hL, hLχ⟩ := id hVχ
    obtain ⟨v, hv, hv0⟩ := L.exists_mem_ne_zero_of_ne_bot (Submodule.one_le_finrank_iff.1 hL.1.ge)
    obtain ⟨ξ, hξ⟩ := Module.Projective.exists_dual_eq_one k hv0
    obtain ⟨a, ha⟩ := exists_pointHom_coeffMap_mul_eq (hg hV hVχ) n ξ v
    obtain ⟨b, hb⟩ := exists_pointHom_mul_coeffMap_eq (hg' hV hVχ) n⁻¹ ξ v
    rw [← hs, pointHom_torusPoint_coeffMap (hLχ hv), hξ, map_one, one_mul, mul_comm] at ha
    rw [e, pointHom_torusPoint_coeffMap (hLχ hv), hξ, map_one, one_mul] at hb
    refine ⟨⟨a, ha⟩, b, hb ▸ ?_⟩
    change s (.ofAdd (-χ)) * t (.ofAdd χ) = t' (.ofAdd (-χ)) * (s (.ofAdd (-χ)) *
      (t (.ofAdd χ) * t' (.ofAdd χ)))
    linear_combination -(s (.ofAdd (-χ)) * t (.ofAdd χ)) * hone t' χ
  -- the points `s` and `t` of the torus agree up to a point over `A`
  have hf (x : Multiplicative X) : ∃ a, s x⁻¹ * t x = j a := by
    obtain ⟨y, hy, hxy⟩ := exists_isDominantWeight_add hH B x.toAdd
    obtain ⟨a, ha⟩ := (key hy).1
    obtain ⟨b, hb⟩ := (key hxy).2
    have h₁ : s (.ofAdd (-(y + x.toAdd))) = s (.ofAdd (-y)) * s x⁻¹ := by
      rw [← map_mul, neg_add]
      rfl
    have h₂ : t (.ofAdd (y + x.toAdd)) = t (.ofAdd y) * t x := map_mul t (.ofAdd y) x
    refine ⟨a * b, ?_⟩
    rw [map_mul, ← ha, ← hb, h₁, h₂]
    linear_combination -(s x⁻¹ * t x) * (t (.ofAdd (-y)) * t (.ofAdd y)) * hone s y -
      (s x⁻¹ * t x) * hone t y
  choose a ha using hf
  let f : Multiplicative X →* A :=
    { toFun := a
      map_one' := hj (by rw [← ha, inv_one, map_one, map_one, map_one, one_mul])
      map_mul' := fun x y => hj (by
        rw [map_mul, ← ha, ← ha, ← ha, mul_inv, map_mul, map_mul, mul_mul_mul_comm]) }
  refine ⟨n * torusPoint (B.torus : H →ₐ[k] AddMonoidAlgebra k X) f, ?_⟩
  rw [map_mul, pointsMap_torusPoint, ← mul_assoc, ← hs, ← torusPoint_mul]
  refine congrArg _ (MonoidHom.ext fun x => ?_)
  change s x * j (a x) = t x
  rw [← ha, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]

end MainEquivalence

end
