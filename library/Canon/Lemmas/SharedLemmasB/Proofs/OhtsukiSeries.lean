import Canon.Bridge.Proofs.Casson.Transfer
import Canon.WRT.OhtsukiSeriesValue
import Canon.WRT.PerturbativeInvariant.Proofs.UnimodularOddColours
import Canon.WRT.PerturbativeInvariant.Proofs.Uniqueness
import Canon.WRT.Unified.Proofs.Integrality
import Canon.WRT.Unified.Proofs.OhtsukiSeries

/-!
# The two Ohtsuki series of an integral homology sphere

`WRT.IsRationalOhtsukiSeries` asks congruences of the `SO(3)` invariant of a rational homology
sphere at large primes, for a series with rational coefficients. `WRT.ohtsukiSeries` is the series
with integer coefficients that takes the `SU(2)` invariants of an integral homology sphere as its
values at the roots of unity of odd prime power order. On integral homology spheres they are one
series: the sphere is surgery on an algebraically split link with framings `±1`, and for such a link
the two invariants agree at odd levels.

## Main results

* `SharedLemmasB.isPSUValue_two_iff_isValue`: the two invariants at odd levels.
* `SharedLemmasB.isOhtsukiSeries_ohtsukiSeries`: the series with integer coefficients exists.
* `SharedLemmasB.isRationalOhtsukiSeries_iff_eq`: the agreement of the series.
-/

noncomputable section

open Metric
open scoped Manifold ContDiff

namespace SharedLemmasB

open Canon WRT

/-- **The invariants at odd levels.** On an integral homology sphere the invariant of `SO(3)` at an
odd `p` has the values of the invariant of `SU(2)` at the same root of unity. -/
theorem isPSUValue_two_iff_isValue (M : BordismB.ClosedOrientedManifold 3)
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier) {p : ℕ} (ho : Odd p) (h3 : 3 ≤ p)
    {A : ℂˣ} (hA : IsPrimitiveRoot (A : ℂ) (4 * p))
    (hA4 : (A : ℂ) ^ 4 = Complex.exp (2 * Real.pi * Complex.I / p)) (s : ℂ) :
    IsPSUValue 2 p M.carrier M.orientation s ↔ IsValue p A M.carrier M.orientation s := by
  set T := Canon.OrientedHomologySphere.ofData M.carrier M.orientation hM
  have hRHS : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier := by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hM
    exact ⟨h1, h2, h3, h4, h5, Finite.of_subsingleton⟩
  have hΦ : M.orientation.Preserves (Manifold.Orientation.ofOther T.orientation)
      (Diffeomorph.refl (𝓡 3) M.carrier ∞) := by
    change M.orientation.Preserves (Manifold.Orientation.ofOther M.orientation.toOther) _
    rw [Manifold.Orientation.ofOther_toOther]
    exact M.orientation.preserves_diffeomorph_refl
  obtain ⟨F, w, hw, hdiag, hF⟩ :=
    T.toClosedOrientedManifold.exists_isPresentedBy_diagonal_units T.isIntegralHomologySphere
  set wu : Fin F.numComponents → ℤˣ := fun i => (Int.isUnit_iff.2 (hw i)).unit
  have hwu : F.linkingMatrix = Matrix.diagonal fun i => (wu i : ℤ) := by
    rw [hdiag]; rfl
  obtain ⟨D, hD⟩ := F.exists_representsFramed
  obtain ⟨κ, hlk, -⟩ :=
    hD.exists_evalAt_coloredBracket_eq (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit
  have hu : D.doubledLinkingMatrix = Matrix.diagonal fun i => 2 * ((wu (κ i) : ℤˣ) : ℤ) :=
    Matrix.ext fun i j => by
      rw [hlk, hwu]
      rcases eq_or_ne i j with rfl | h
      · simp
      · simp [Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ (κ.injective.ne h)]
  obtain ⟨c, hc, hdiv, -⟩ := F.exists_cyclotomicExpansion_of_diagonal wu hwu hD hu
  have h0 : F.linkingMatrix.det ≠ 0 := by
    rw [hwu, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun i _ => (wu i).ne_zero
  obtain ⟨a, ha, ha4⟩ := exists_primitiveRoot_pow_four_eq_exp ho h3
  have hA' : IsPrimitiveRoot ((-A : ℂˣ) : ℂ) (4 * p) := by
    rw [Units.val_neg]
    exact isPrimitiveRoot_neg_of_four_mul (by omega) hA
  have hval : D.oddColourValue p a = D.wrtValue p (-A) := by
    have hu4 : a ^ 4 = (-A) ^ 4 := Units.ext (by simp [ha4, hA4, Even.neg_pow (by decide : Even 4)])
    rw [LinkDiagram.oddColourValue_congr D p hu4,
      ← LinkDiagram.wrtValue_eq_oddColourValue hA' h3 ho hu (hc _) hdiv]
  have hW : T.toClosedOrientedManifold.IsWRTInvariant p (-A) (D.wrtValue p (-A)) :=
    ⟨⟨by omega, hA'⟩, F, hF, by rw [if_neg (by omega)]; exact ⟨D, hD, rfl⟩⟩
  rw [hRHS.isPSUValue_two_iff_oddColourValue ⟨_, hΦ⟩ h0 hF ho h3 ha ha4 hD s, hval,
    isValue_iff_isWRTInvariant_of_diffeomorph
      (exists_isSurgery_and_isWRTInvariant_of_isLinkValue (by omega) hA) (by omega)
      (Kirby.exists_isSurgery_of_isIntegralHomologySphere _ _ hM) hΦ]
  exact ⟨fun h => h ▸ hW, fun h => h.unique hW⟩

/-- The series `ohtsukiSeries` of an integral homology sphere is an Ohtsuki series: the sphere has
one, and at each root of unity the invariant has one value. -/
theorem isOhtsukiSeries_ohtsukiSeries (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) :
    IsOhtsukiSeries M o (ohtsukiSeries M o) := by
  obtain ⟨-, ⟨x, -, hx⟩, -⟩ := map_eq_map_taylor_of_isOhtsukiSeries_proved M o hM
  have hex : ∃ y : PowerSeries ℤ, ∀ (p e : ℕ) (A : ℂˣ), p.Prime → Odd p → e ≠ 0 →
      IsPrimitiveRoot (A : ℂ) (4 * p ^ e) → ∃ t, (∀ s, IsValue (p ^ e) A M o s ↔ s = t) ∧
        IsOhtsukiSeries.HasAdicValue y ((A : ℂ) ^ 4) t := by
    refine ⟨x, fun p e A hp ho he hA => ?_⟩
    obtain ⟨t, ht, hxt⟩ := hx p e A hp ho he hA
    have hpe : 0 < p ^ e := pow_pos hp.pos e
    have h4 : IsPrimitiveRoot ((A : ℂ) ^ 4) (p ^ e) := hA.pow (by omega) rfl
    obtain ⟨t', -, ht'⟩ := exists_mem_adjoin_forall_isValue_iff_proved M o hM _
      (isOfFinOrder_iff_pow_eq_one.2 ⟨_, hpe, h4.pow_eq_one⟩) A rfl (by rwa [← h4.eq_orderOf])
    rw [← h4.eq_orderOf] at ht'
    obtain rfl := (ht' t).1 ht
    exact ⟨t, ht', hxt⟩
  have hspec := hex.choose_spec
  have e : ohtsukiSeries M o = hex.choose := by
    rw [ohtsukiSeries, if_pos hM, ohtsukiSeries.ofValues, dif_pos hex]
  refine ⟨hM, fun p k A hp ho hk hA => ?_⟩
  obtain ⟨t, ht, hxt⟩ := hspec p k A hp ho hk hA
  exact ⟨t, (ht t).2 rfl, e ▸ hxt⟩

/-- **One Ohtsuki series.** On an integral homology sphere the series with the congruences of the
`SO(3)` invariant is the series `ohtsukiSeries`, read with rational coefficients. -/
theorem isRationalOhtsukiSeries_iff_eq (M : BordismB.ClosedOrientedManifold 3)
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier) (x : PowerSeries ℚ) :
    IsRationalOhtsukiSeries M.carrier M.orientation x ↔
      x = (ohtsukiSeries M.carrier M.orientation).map (Int.castRingHom ℚ) := by
  have hRHS : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier := by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hM
    exact ⟨h1, h2, h3, h4, h5, Finite.of_subsingleton⟩
  have hh : Manifold3.firstHomologyOrder M.carrier = 1 := by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hM
    exact Nat.card_unique
  have hy : IsRationalOhtsukiSeries M.carrier M.orientation
      ((ohtsukiSeries M.carrier M.orientation).map (Int.castRingHom ℚ)) := by
    refine ⟨hRHS, 2, fun p hp ho hlt => ?_⟩
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
    let A : ℂˣ := Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / (4 * p)))
      (Complex.exp_ne_zero _)
    have hA : IsPrimitiveRoot (A : ℂ) (4 * p) := by
      simpa [A] using Complex.isPrimitiveRoot_exp (4 * p) (mul_ne_zero (by norm_num) hp.ne_zero)
    have hA4 : (A : ℂ) ^ 4 = Complex.exp (2 * Real.pi * Complex.I / p) := by
      simp only [A, Units.val_mk0, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      field_simp
    obtain ⟨t, ht, hc⟩ := (isOhtsukiSeries_ohtsukiSeries M.carrier M.orientation hM).2 p 1 A hp ho
      one_ne_zero (by rwa [pow_one])
    rw [pow_one] at ht
    obtain ⟨t', -, ht'⟩ := (exists_isRationalOhtsukiSeries_proved M hRHS).1 p hp ho
    obtain rfl := (ht' t).1 ((isPSUValue_two_iff_isValue M hM ho (by omega) hA hA4 t).2 ht)
    refine ⟨t, ht', ?_⟩
    obtain ⟨c, hcm, e⟩ := hc ((p - 1) / 2)
    rw [hA4] at hcm e
    refine ⟨fun i _ => by simp [hp.ne_one], 1, (Nat.prime_iff_prime_int.1 hp).not_dvd_one, c, hcm,
      ?_⟩
    simpa [hh] using e
  refine ⟨fun hx => ?_, fun h => h ▸ hy⟩
  exact PowerSeries.ext ((isRationalOhtsukiSeries_unique_proved M hRHS).2.1 _ _ hx hy)

end SharedLemmasB

end
