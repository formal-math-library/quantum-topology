import Canon.Lemmas.ClassicalLanglands.CurveBridge.AffineSections
import Canon.Lemmas.SatakeTheory.PairAtlas.PointedCover
import Mathlib.RingTheory.Unramified.Field

/-!
# The coordinate of two charts at a point

On the second chart the coordinate generates the ideal of the point: the functions modulo the
coordinate are the constants.

## Main results

* `SatakeTheory.PointedCover.exists_dvd_sub`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement ClassicalLanglands.CurveBridge

namespace SatakeTheory.PointedCover

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {x : testScheme (.of k k) ⟶ X}
  (D : PointedCover x)

/-- The powers of the coordinate at the characters that are not negative. -/
theorem power_apply_of_nonneg {Λ : Type u} [AddCommGroup Λ] {l : Λ →+ ℤ} {χ : Λ} (h : 0 ≤ l χ) :
    D.power l (Multiplicative.ofAdd χ) = D.a₁ D.coordinate ^ (l χ).toNat := by
  change ((D.isUnit_coordinate.unit ^ l χ : (D.R)ˣ) : D.R) = _
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h
  rw [hn, zpow_natCast, Int.toNat_natCast]
  rfl

/-- The coordinate is not invertible on the second chart. -/
theorem not_isUnit : ¬ IsUnit (M := D.R₁) D.coordinate := fun h ↦ by
  obtain ⟨p⟩ : Nonempty (Spec (CommRingCat.of k)) := inferInstance
  have hp : x.left p ∈ D.U₁ := D.le_preimage trivial
  refine (D.notMem_basicOpen_iff _ hp).2 ⟨p, rfl⟩ ?_
  rwa [X.left.basicOpen_of_isUnit h]

/-- The coordinate lies in one prime ideal. -/
theorem eq_of_coordinate_mem {p q : PrimeSpectrum D.R₁} {s : D.R₁} (hs : s = D.coordinate)
    (hp : s ∈ p.asIdeal) (hq : s ∈ q.asIdeal) : p = q := by
  subst hs
  have h (p : PrimeSpectrum D.R₁) (hp : D.coordinate ∈ p.asIdeal) :
      D.isAffineOpen₁.fromSpec p ∈ Set.range x.left := by
    refine (D.notMem_basicOpen_iff _ (D.isAffineOpen₁.range_fromSpec.le ⟨p, rfl⟩)).1 fun h ↦ ?_
    have h' : p ∈ D.isAffineOpen₁.fromSpec ⁻¹ᵁ X.left.basicOpen D.coordinate := h
    rw [D.isAffineOpen₁.fromSpec_preimage_basicOpen] at h'
    exact h' hp
  obtain ⟨y, hy⟩ := h p hp
  obtain ⟨z, hz⟩ := h q hq
  have : Subsingleton (testScheme (.of k k)).left :=
    inferInstanceAs (Subsingleton (PrimeSpectrum k))
  exact D.isAffineOpen₁.fromSpec.isOpenEmbedding.injective
    (hy.symm.trans ((congrArg _ (Subsingleton.elim y z)).trans hz))

variable [IsSmoothProjectiveCurve X.hom]

/-- The coordinate is no zero divisor on the second chart. -/
theorem isLeftRegular : IsLeftRegular (R := D.R₁) D.coordinate := by
  have : IsIntegral X.left := isIntegral X.hom
  have := D.nonempty_inf
  have : Nonempty D.U₁ := this.map fun p ↦ ⟨p.1, p.2.2⟩
  have : IsDomain D.R₁ := inferInstanceAs (IsDomain Γ(X.left, D.U₁))
  have : Nontrivial D.R := inferInstanceAs (Nontrivial Γ(X.left, D.U₀ ⊓ D.U₁))
  exact mul_right_injective₀ fun h ↦ D.isUnit_coordinate.ne_zero
    ((congrArg D.a₁ h).trans (map_zero D.a₁.hom))

/-- **The functions modulo the coordinate are constants.** -/
theorem exists_dvd_sub [IsAlgClosed k] (r : D.R₁) :
    ∃ c : k, Dvd.dvd (α := D.R₁) D.coordinate (r - algebraMap k D.R₁ c) := by
  let s : D.R₁ := D.coordinate
  let I : Ideal D.R₁ := Ideal.span {s}
  have hI : Ideal.Quotient.mk I s = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  have : Nontrivial (D.R₁ ⧸ I) :=
    Ideal.Quotient.nontrivial_iff.2 fun h ↦ D.not_isUnit (Ideal.span_singleton_eq_top.1 h)
  have : IsLocalRing (D.R₁ ⧸ I) := by
    obtain ⟨M, hM⟩ := Ideal.exists_maximal (D.R₁ ⧸ I)
    have h (M : Ideal (D.R₁ ⧸ I)) : s ∈ M.comap (Ideal.Quotient.mk I) := by
      rw [Ideal.mem_comap, hI]
      exact M.zero_mem
    exact .of_unique_max_ideal ⟨M, hM, fun N hN ↦
      Ideal.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective
        (congrArg PrimeSpectrum.asIdeal (D.eq_of_coordinate_mem (s := s) rfl
          (p := ⟨N.comap (Ideal.Quotient.mk I), hN.isPrime.comap _⟩)
          (q := ⟨M.comap (Ideal.Quotient.mk I), hM.isPrime.comap _⟩) (h N) (h M)))⟩
  have : Algebra.FiniteType k D.R₁ := finiteType_constants X.hom D.isAffineOpen₁
  have : Algebra.FormallyUnramified k (D.R₁ ⧸ I) := by
    let δ := KaehlerDifferential.D k (D.R₁ ⧸ I)
    let _ : Module Γ(X.left, D.U₁) Ω[(D.R₁ ⧸ I)⁄k] :=
      Module.compHom _ (Ideal.Quotient.mk I : D.R₁ →+* D.R₁ ⧸ I)
    have h (a : D.R₁) : δ (Ideal.Quotient.mk I a) = 0 := D.isCoordinate.eq_zero
      (d := δ.toLinearMap.toAddMonoidHom.comp (Ideal.Quotient.mk I).toAddMonoidHom)
      (fun a b ↦ (congrArg δ (map_mul (Ideal.Quotient.mk I) a b)).trans (δ.leibniz _ _))
      (fun c ↦ δ.map_algebraMap c) ((congrArg δ hI).trans (map_zero δ)) a
    refine ⟨subsingleton_of_forall_eq 0 fun a ↦ ?_⟩
    refine (Submodule.mem_bot (D.R₁ ⧸ I)).1 (Submodule.span_le.2 ?_
      ((KaehlerDifferential.span_range_derivation k (D.R₁ ⧸ I)).ge (Submodule.mem_top (x := a))))
    rintro _ ⟨b, rfl⟩
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact h b
  obtain ⟨c, hc⟩ := (Algebra.FormallyUnramified.bijective_of_isAlgClosed_of_isLocalRing k
    (D.R₁ ⧸ I)).2 (Ideal.Quotient.mk I r)
  exact ⟨c, Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 hc.symm)⟩

end SatakeTheory.PointedCover
