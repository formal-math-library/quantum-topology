/-
Commuting pairs of points over a local algebra.
-/
import Canon.Lemmas.StatementNotions.CommutingPairs.Jordan
import Canon.Lemmas.StatementNotions.CommutingPairs.Logarithm
import Canon.Lemmas.StatementNotions.CommutingPairs.Rigidity
import Canon.Lemmas.StatementNotions.CommutingPairs.TangentBracket

/-!
# Normal form of a commuting pair

Two commuting points of an affine group over a local algebra of finite dimension are conjugate to
`s exp a` and `t exp b`, where `s` and `t` are commuting semisimple complex points, and `a` and `b`
are commuting tangent vectors with coefficients that `s` and `t` fix.

## Main results

* `StatementNotions.CommutingPairs.exists_normalForm`
-/

noncomputable section

open AffineGroup HopfAlgebra TensorProduct

namespace StatementNotions.CommutingPairs

variable {N : ℕ} {H : Type} [CommRing H] [HopfAlgebra ℂ H] {c : Fin N → Fin N → H}
  (hc : FDComod.IsComatrix (k := ℂ) c)
  (hgen : Algebra.adjoin ℂ (Set.range fun p : Fin N × Fin N ↦ c p.1 p.2) = ⊤)
  {R : Type} [CommRing R] [Algebra ℂ R]

include hc in
/-- The conjugates of a unipotent point are unipotent. -/
theorem isNilpotent_conj {u : Points ℂ H R} (hu : IsNilpotent (pointMatrix c u - 1))
    (g : Points ℂ H R) : IsNilpotent (pointMatrix c (g * u * g⁻¹) - 1) := by
  have h : pointMatrix c g * pointMatrix c g⁻¹ = 1 := by
    rw [← pointMatrix_mul hc, mul_inv_cancel, pointMatrix_one hc]
  let U : (Matrix (Fin N) (Fin N) R)ˣ := ⟨_, _, h, mul_eq_one_comm.1 h⟩
  obtain ⟨n, hn⟩ := hu
  refine ⟨n, ?_⟩
  rw [show pointMatrix c (g * u * g⁻¹) - 1 = U * (pointMatrix c u - 1) * U⁻¹ by
    rw [pointMatrix_mul hc, pointMatrix_mul hc, mul_sub, sub_mul, mul_one, U.mul_inv]; rfl,
    U.conj_pow, hn, mul_zero, zero_mul]

/-- Tangent vectors with coefficients that two points fix come from the tangent vectors that they
fix. -/
theorem exists_lTensor_eq {s t : Points ℂ H ℂ} {a : R ⊗[ℂ] PointDerivation ℂ H}
    (hs : (PointDerivation.adjoint s.hom).lTensor R a = a)
    (ht : (PointDerivation.adjoint t.hom).lTensor R a = a) :
    ∃ b : R ⊗[ℂ] fixedLie s t, (fixedLie s t).toSubmodule.subtype.lTensor R b = a := by
  let f (s : Points ℂ H ℂ) : PointDerivation ℂ H →ₗ[ℂ] PointDerivation ℂ H :=
    PointDerivation.adjoint s.hom - LinearMap.id
  have hf (s : Points ℂ H ℂ) (hs : (PointDerivation.adjoint s.hom).lTensor R a = a) :
      (f s).lTensor R a = 0 := by
    rw [LinearMap.lTensor_sub, LinearMap.sub_apply, hs, LinearMap.lTensor_id, LinearMap.id_apply,
      sub_self]
  refine (Module.Flat.lTensor_exact R (f := (fixedLie s t).toSubmodule.subtype)
    (g := (f s).prod (f t)) (fun ξ ↦ ?_) a).1 ?_
  · refine (Prod.mk_eq_zero.trans (and_congr sub_eq_zero sub_eq_zero)).trans ?_
    exact ⟨fun h ↦ ⟨⟨ξ, h⟩, rfl⟩, fun ⟨η, hη⟩ ↦ hη ▸ η.2⟩
  · rw [show (f s).prod (f t) = LinearMap.inl ℂ _ _ ∘ₗ f s + LinearMap.inr ℂ _ _ ∘ₗ f t by
      ext <;> simp, LinearMap.lTensor_add, LinearMap.add_apply, LinearMap.lTensor_comp_apply,
      LinearMap.lTensor_comp_apply, hf s hs, hf t ht, map_zero, map_zero, add_zero]

include hc hgen in
/-- **Normal form of a commuting pair** over a local algebra: it is conjugate to `s exp a` and
`t exp b` for complex semisimple points `s` and `t` and commuting `a` and `b` that these fix. -/
theorem exists_normalForm [Module.Finite ℂ R] [IsLocalRing R] {x y : Points ℂ H R}
    (hxy : Commute x y) :
    ∃ (g : Points ℂ H R) (s t : Points ℂ H ℂ) (a b : R ⊗[ℂ] fixedLie s t) (n : ℕ),
      Commute s t ∧ IsSemisimpleMatrix (pointMatrix c s) ∧ IsSemisimpleMatrix (pointMatrix c t) ∧
      ⁅a, b⁆ = 0 ∧
      pointMatrix c (g * x * g⁻¹) = (pointMatrix c s).map (algebraMap ℂ R) *
        ∑ i ∈ Finset.range n, (i.factorial : ℂ)⁻¹ •
          tangentMatrix c ((fixedLie s t).toSubmodule.subtype.lTensor R a) ^ i ∧
      pointMatrix c (g * y * g⁻¹) = (pointMatrix c t).map (algebraMap ℂ R) *
        ∑ i ∈ Finset.range n, (i.factorial : ℂ)⁻¹ •
          tangentMatrix c ((fixedLie s t).toSubmodule.subtype.lTensor R b) ^ i := by
  obtain ⟨s', u, hx, hs', hu, hsu⟩ := exists_jordan hc hgen x
  obtain ⟨t', v, hy, ht', hv, htv⟩ := exists_jordan hc hgen y
  obtain ⟨h1, h2⟩ := hsu y hxy.symm
  obtain ⟨h3, h4⟩ := htv s' h1.symm
  obtain ⟨h5, h6⟩ := htv u h2.symm
  have h7 := (hsu s' (hsu x (.refl x)).1.symm).2
  have h8 := (htv t' (htv y (.refl y)).1.symm).2
  obtain ⟨g, s, t, hst, hs, ht, es, et⟩ := exists_conj_eq_const hc hgen h3 hs' ht'
  obtain ⟨a, n, han, ha, ha'⟩ := exists_logarithm hc hgen _ (isNilpotent_conj hc hu g)
  obtain ⟨b, m, hbm, hb, hb'⟩ := exists_logarithm hc hgen _ (isNilpotent_conj hc hv g)
  have key {p q : Points ℂ H R} (h : Commute p q) :
      Commute (pointMatrix c (g * p * g⁻¹)) (pointMatrix c (g * q * g⁻¹)) := by
    rw [Commute, SemiconjBy, ← pointMatrix_mul hc, ← pointMatrix_mul hc]
    exact congrArg _ (by simpa using congrArg (fun r ↦ g * r * g⁻¹) h.eq)
  have key' (s : Points ℂ H ℂ) {a : R ⊗[ℂ] PointDerivation ℂ H}
      (h : Commute (pointMatrix c (Points.map (Algebra.ofId ℂ R) s)) (tangentMatrix c a)) :
      (PointDerivation.adjoint s.hom).lTensor R a = a := by
    refine tangentMatrix_injective hgen ((tangentMatrix_adjoint hc s a).trans ?_)
    change pointMatrix c (Points.map (Algebra.ofId ℂ R) s) * tangentMatrix c a *
      pointMatrix c (Points.map (Algebra.ofId ℂ R) s⁻¹) = _
    rw [h.eq, mul_assoc, ← pointMatrix_mul hc, ← map_mul, mul_inv_cancel, map_one,
      pointMatrix_one hc, mul_one]
  obtain ⟨a, rfl⟩ := exists_lTensor_eq (key' s (es ▸ ha' _ (key h7)))
    (key' t (et ▸ ha' _ (key h5.symm)))
  obtain ⟨b, rfl⟩ := exists_lTensor_eq (key' s (es ▸ hb' _ (key h4))) (key' t (et ▸ hb' _ (key h8)))
  have hsum {A : Matrix (Fin N) (Fin N) R} {n : ℕ} (hA : A ^ n = 0) {l : ℕ} (hl : n ≤ l) :
      ∑ i ∈ Finset.range n, (i.factorial : ℂ)⁻¹ • A ^ i =
        ∑ i ∈ Finset.range l, (i.factorial : ℂ)⁻¹ • A ^ i :=
    Finset.sum_subset (Finset.range_mono hl) fun i _ hi ↦ by
      rw [pow_eq_zero_of_le (not_lt.1 (mt Finset.mem_range.2 hi)) hA, smul_zero]
  have hmul {x s' u : Points ℂ H R} {s : Points ℂ H ℂ} (hx : x = s' * u)
      (es : g * s' * g⁻¹ = Points.map (Algebra.ofId ℂ R) s) : pointMatrix c (g * x * g⁻¹) =
        (pointMatrix c s).map (algebraMap ℂ R) * pointMatrix c (g * u * g⁻¹) := by
    change _ = pointMatrix c (Points.map (Algebra.ofId ℂ R) s) * _
    rw [← es, ← pointMatrix_mul hc, hx]
    group
  refine ⟨g, s, t, a, b, max n m, hst, hs, ht, ?_, ?_, ?_⟩
  · refine Module.Flat.lTensor_preserves_injective_linearMap _
      (fixedLie s t).toSubmodule.injective_subtype (tangentMatrix_injective hgen ?_)
    refine (congrArg _ ((LieAlgebra.ExtendScalars.map (AlgHom.id ℂ R) (fixedLie s t).incl).map_lie
      a b)).trans ((tangentMatrix_lie hc _ _).trans ?_)
    rw [map_zero, tangentMatrix_eq 0, map_zero, map_zero]
    exact sub_eq_zero.2 (hb' _ (ha' _ (key h6.symm)).symm).eq
  · rw [hmul hx es, ha, hsum han (le_max_left n m)]
  · rw [hmul hy et, hb, hsum hbm (le_max_right n m)]

end StatementNotions.CommutingPairs

end
