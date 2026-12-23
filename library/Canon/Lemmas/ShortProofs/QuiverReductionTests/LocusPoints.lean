/-
Multiplicative quiver varieties: which are empty, and the points of stable representations.
-/
import Canon.Lemmas.ShortProofs.QuiverReduction.SemiInvariantImage
import Canon.Lemmas.ShortProofs.QuiverReductionTests.SheafPoints
import Canon.Lemmas.ShortProofs.QuiverSheaf.QuantumAlgebra
import Canon.Lemmas.ShortProofs.QuiverStability.LocusSemiInvariant
import Mathlib.RingTheory.Localization.InvSubmonoid

/-!
# The points of a multiplicative quiver variety

The variety for the character `θ` is empty over an empty fibre and unless `θ · d = 0`, and it is a
point if one element of degree one generates.  The point of a representation of the fibre lies in
the stable locus exactly when the representation is stable.

## Main results

* `ShortProofs.QuiverReductionTests.proj_isPoint`: one generator.
* `ShortProofs.QuiverReductionTests.sum_mul_eq_zero`: the condition on the character.
* `ShortProofs.QuiverReductionTests.pointOf_mem_locus_iff`: stable representations.
-/

noncomputable section

open QuantumGroup AlgebraicGeometry ReductiveDatum QuiverFrobenius

namespace ShortProofs.QuiverReductionTests

section General

variable {Q : SourceTargetQuiver.{0, 0}} {d : Q.I₀ → ℕ} {Z : Type*} [CommRing Z] [Algebra ℂ Z]
  {σ : GlModuleAlgebra d Z} {I : Ideal Z} {θ : Q.I₀ → ℤ}

/-- Over an empty fibre the spectrum is empty. -/
theorem ne_top_of_nonempty (h : Nonempty (Proj (σ.semiInvariantGrading I θ))) : I ≠ ⊤ :=
  fun hI => (QuiverReduction.isEmpty_proj fun _ _ _ _ => hI ▸ Submodule.mem_top).false h.some

/-- **If one element `t` of degree one generates, the spectrum is one point**, provided that `t`
does not vanish at some point of the fibre. -/
theorem proj_isPoint (t : σ.semiInvariants I θ 1)
    (ht : ∀ k, ∀ z ∈ σ.semiInvariants I θ k, ∃ c : ℂ, z - c • t.1 ^ k ∈ I) (x : Z →ₐ[ℂ] ℂ)
    (hx : ∀ z ∈ I, x z = 0) (hxt : x t ≠ 0) :
    Subsingleton (Proj (σ.semiInvariantGrading I θ)) ∧
      Nonempty (Proj (σ.semiInvariantGrading I θ)) ∧ basicLocus t = ⊤ := by
  let T := σ.homogeneous I θ 1 t
  have hcomp : ∀ (s : σ.semiInvariantAlgebra I θ) (k : ℕ),
      ∃ c : ℂ, (DirectSum.decompose (σ.semiInvariantGrading I θ) s k :
        σ.semiInvariantAlgebra I θ) = c • T ^ k := by
    intro s k
    obtain ⟨z, hz, hzk⟩ := s.2 k
    obtain ⟨c, hc⟩ := ht k z hz
    refine ⟨c, Subtype.ext ((coe_decompose σ _ _ s k).trans ?_)⟩
    rw [← hzk]
    refine (congrArg (Polynomial.monomial k) (Ideal.Quotient.eq.2 hc)).trans ?_
    change Polynomial.monomial k (Ideal.Quotient.mkₐ ℂ I (c • t.1 ^ k)) = c • (T.1 ^ k)
    rw [map_smul, ← Polynomial.smul_monomial, map_pow]
    refine congrArg (c • ·) ((?_ : _ = _).trans (Polynomial.monomial_pow _ _ _).symm)
    rw [one_mul]
    rfl
  -- a relevant homogeneous prime omits `T`, so contains no other homogeneous element than zero
  have htop : ∀ P : ProjectiveSpectrum (σ.semiInvariantGrading I θ), T ∉ P.asHomogeneousIdeal := by
    classical
    intro P hP
    refine P.not_irrelevant_le (QuiverReduction.irrelevant_le _ fun k hk z => ?_)
    obtain ⟨c, hc⟩ := hcomp (σ.homogeneous I θ k z) k
    rw [DirectSum.decompose_of_mem_same _ (σ.homogeneous_mem I θ k z)] at hc
    rw [hc]
    exact Submodule.smul_of_tower_mem _ c (Ideal.pow_mem_of_mem _ hP k hk)
  refine ⟨⟨fun P P' => ?_⟩, ⟨pointOf x hx one_pos t hxt⟩, top_le_iff.1 fun P _ => htop P⟩
  have key : ∀ (R : ProjectiveSpectrum (σ.semiInvariantGrading I θ)) (s),
      s ∈ R.asHomogeneousIdeal.toIdeal ↔ s = 0 := by
    classical
    intro R s
    refine ⟨fun hs => ?_, fun hs => hs ▸ Ideal.zero_mem _⟩
    rw [← DirectSum.sum_support_decompose (σ.semiInvariantGrading I θ) s]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hk := R.asHomogeneousIdeal.isHomogeneous k hs
    obtain ⟨c, hc⟩ := hcomp s k
    rw [hc] at hk ⊢
    rcases eq_or_ne c 0 with rfl | hc0
    · exact zero_smul _ _
    · rw [Algebra.smul_def] at hk
      exact absurd (R.isPrime.mem_of_pow_mem k
        ((Ideal.unit_mul_mem_iff_mem _ ((isUnit_iff_ne_zero.2 hc0).map _)).1 hk)) (htop R)
  exact ProjectiveSpectrum.ext (HomogeneousIdeal.ext (Ideal.ext fun s =>
    (key P s).trans (key P' s).symm))

/-- Sums of elements of the Lie algebras at the vertices act as derivations. -/
theorem sum_act_mul [Fintype Q.I₀] (σ : GlModuleAlgebra d Z)
    (X : ∀ v, (gl (d v)).lieAlgebra ℂ) (a b : Z) :
    (∑ v, (σ.atVertex v).act (envelopingAlgebra.ι _ ℂ (X v))) (a * b) =
      a * (∑ v, (σ.atVertex v).act (envelopingAlgebra.ι _ ℂ (X v))) b +
        (∑ v, (σ.atVertex v).act (envelopingAlgebra.ι _ ℂ (X v))) a * b := by
  simp only [LinearMap.sum_apply, GlModuleAlgebra.atVertex_act_ι_mul, Finset.mul_sum,
    Finset.sum_mul, Finset.sum_add_distrib]
  exact add_comm _ _

/-- The identity matrix at the vertex `v`, in the Lie algebra. -/
abbrev scalarAt (d : Q.I₀ → ℕ) (v : Q.I₀) : (gl (d v)).lieAlgebra ℂ :=
  lieAlgebra.h (gl (d v)) ℂ (QuiverReduction.totalCoweight d v)

/-- If the scalars act trivially, a semi-invariant of positive degree is zero on the fibre unless
`θ · d = 0`. -/
theorem mem_of_scalars_trivial [Fintype Q.I₀] {z : Z} {m : ℕ} (hm : 0 < m)
    (hz : z ∈ σ.semiInvariants I θ m) (hθ : ∑ v, θ v * (d v : ℤ) ≠ 0)
    (h0 : (∑ v, (σ.atVertex v).act (envelopingAlgebra.ι _ ℂ (scalarAt d v))) z = 0) : z ∈ I := by
  have hs : ∑ v, ((σ.atVertex v).act (envelopingAlgebra.ι _ ℂ (scalarAt d v)) z -
      ((m : ℂ) * ((θ v * (d v : ℤ) : ℤ) : ℂ)) • z) ∈ I := Ideal.sum_mem _ fun v _ => by
    have h := (hz v).1 (QuiverReduction.totalCoweight d v)
    have e : QuiverReduction.totalCoweight d v (fun _ => θ v) = θ v * (d v : ℤ) := by
      simp [QuiverReduction.totalCoweight, mul_comm]
    rwa [e] at h
  rw [LinearMap.sum_apply] at h0
  rw [Finset.sum_sub_distrib, h0, zero_sub, neg_mem_iff, ← Finset.sum_smul, ← Finset.mul_sum,
    ← Int.cast_sum] at hs
  have hc : (m : ℂ) * ((∑ v, θ v * (d v : ℤ) : ℤ) : ℂ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 hm.ne') (Int.cast_ne_zero.2 hθ)
  have h := Submodule.smul_of_tower_mem I ((m : ℂ) * ((∑ v, θ v * (d v : ℤ) : ℤ) : ℂ))⁻¹ hs
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h

end General

variable {Q : SourceTargetQuiver.{0, 0}} [Fintype Q.I₁] {d : Q.I₀ → ℕ}

/-- `O(M_fr(Q, d)°)` is of finite type. -/
instance finiteType_framedLocusRing : Algebra.FiniteType ℂ (FramedLocusRing ℂ Q d) :=
  have := IsLocalization.finiteType_of_monoid_fg (Submonoid.powers (locusDeterminant ℂ Q d))
    (Localization.Away (locusDeterminant ℂ Q d))
  Algebra.FiniteType.trans (S := MvPolynomial (Q.Entry d) ℂ)
    (A := Localization.Away (locusDeterminant ℂ Q d)) inferInstance this

variable [DecidableEq Q.I₀] [Fintype Q.I₀] [LinearOrder Q.I₁] {g : Q.I₀ → ℂ} {θ : Q.I₀ → ℤ}

/-- **The variety is empty unless `θ · d = 0`.** -/
theorem sum_mul_eq_zero (h : Nonempty (multiplicativeQuiverVariety Q d g θ)) :
    ∑ v, θ v * (d v : ℤ) = 0 := by
  by_contra hθ
  refine (QuiverReduction.isEmpty_proj fun m hm z hz =>
    mem_of_scalars_trivial hm hz hθ ?_).false h.some
  refine locusChart_injective ?_
  rw [map_zero, LinearMap.sum_apply, map_sum]
  refine (Finset.sum_congr rfl fun v _ => locusChart_equivariant v _ z).trans ?_
  refine (LinearMap.sum_apply _ _ _).symm.trans ?_
  refine QuiverReduction.derivation_eq_zero (AlgHom.id ℂ (FramedCoordinateRing ℂ Q d))
    (∑ v, QuiverReduction.euler v) (sum_act_mul _ (scalarAt d)) (fun x i j => ?_) (locusChart z)
  simp only [LinearMap.sum_apply, QuiverReduction.euler_gen]
  rw [← Finset.sum_smul]
  simp [← Int.cast_sum, Finset.sum_sub_distrib]

/-- **The point of a representation lies in the stable locus exactly when it is stable.** -/
theorem pointOf_mem_locus_iff (x : FramedLocusRing ℂ Q d →ₐ[ℂ] ℂ)
    (hx : ∀ z ∈ FramedLocusRing.fibreIdeal ℂ Q d g, x z = 0) {m : ℕ} (hm : 0 < m)
    (f : (FramedLocusRing.action Q d).semiInvariants (FramedLocusRing.fibreIdeal ℂ Q d g) θ m)
    (hf : x f ≠ 0) :
    pointOf x hx hm f hf ∈ stableLocus Q d g θ ↔ FramedLocusRing.IsStablePoint θ x := by
  constructor
  · intro h
    obtain ⟨n, h⟩ := TopologicalSpace.Opens.mem_iSup.1 h
    obtain ⟨f', h⟩ := TopologicalSpace.Opens.mem_iSup.1 h
    obtain ⟨-, h⟩ := TopologicalSpace.Opens.mem_iSup.1 h
    obtain ⟨hf', h⟩ := TopologicalSpace.Opens.mem_iSup.1 h
    exact hf' x hx ((pointOf_mem_basicLocus_iff x hx hm f hf f').1 h)
  · intro hs
    obtain ⟨n, hn, f', hf', hxf', hall⟩ := QuiverStability.exists_locus_semiInvariant _ θ x hs
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨n, TopologicalSpace.Opens.mem_iSup.2 ⟨⟨f', hf'⟩,
      TopologicalSpace.Opens.mem_iSup.2 ⟨hn, TopologicalSpace.Opens.mem_iSup.2
        ⟨fun y _ hy => hall y hy,
          (pointOf_mem_basicLocus_iff x hx hm f hf ⟨f', hf'⟩).2 hxf'⟩⟩⟩⟩

end ShortProofs.QuiverReductionTests

end
