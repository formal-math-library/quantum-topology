/-
The points of a multiplicative quiver variety given by representations.
-/
import Canon.Lemmas.ShortProofs.QuiverReduction.FrobeniusVariety
import Canon.Lemmas.ShortProofs.QuiverStability.LieSemiInvariant
import Canon.Lemmas.Unicity.Density

/-!
# Representations as points of the multiplicative quiver variety

A point of the fibre at which some semi-invariant of positive degree does not vanish gives a point
of `Proj S`, the kernel of the evaluation of `S`.  It lies in `D(f)` exactly when `f` does not
vanish at it, and in the stable locus exactly when it is stable.

## Main results

* `ShortProofs.QuiverReductionTests.mem_radical_of_forall_eval_eq_zero`: there are enough points.
* `ShortProofs.QuiverReductionTests.pointOf_mem_basicLocus_iff`: membership in `D(f)`.
* `ShortProofs.QuiverReductionTests.basicLocus_eq_bot_iff`: when `D(f)` is empty.
* `ShortProofs.QuiverReductionTests.pointOf_eq_iff`: when two representations give one point.
* `ShortProofs.QuiverReductionTests.pointOf_mem_stableLocus_iff`: membership in the stable locus.
-/

noncomputable section

open QuantumGroup AlgebraicGeometry
open scoped Polynomial

namespace ShortProofs.QuiverReductionTests

universe u v

/-- A function vanishing at every point of `Z / I` is nilpotent on it. -/
theorem mem_radical_of_forall_eval_eq_zero {Z : Type*} [CommRing Z] [Algebra ℂ Z]
    [Algebra.FiniteType ℂ Z] (I : Ideal Z) {z : Z}
    (h : ∀ x : Z →ₐ[ℂ] ℂ, (∀ y ∈ I, x y = 0) → x z = 0) : z ∈ I.radical := by
  have : Algebra.FiniteType ℂ (Z ⧸ I.radical) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ _) (Ideal.Quotient.mkₐ_surjective ℂ _)
  have : IsReduced (Z ⧸ I.radical) :=
    (Ideal.isRadical_iff_quotient_reduced _).1 I.radical_isRadical
  by_contra hz
  obtain ⟨x, hx⟩ := Unicity.exists_algHom_apply_ne_zero (k := ℂ)
    (c := Ideal.Quotient.mk I.radical z) fun e => hz (Ideal.Quotient.eq_zero_iff_mem.1 e)
  exact hx (h (x.comp (Ideal.Quotient.mkₐ ℂ _)) fun y hy => by
    simp [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.le_radical hy)])

variable {Q : SourceTargetQuiver.{u, v}} {d : Q.I₀ → ℕ}

section Graded

variable {Z : Type*} [CommRing Z] [Algebra ℂ Z] (σ : GlModuleAlgebra d Z) (I : Ideal Z)
  (θ : Q.I₀ → ℤ)

/-- The component of degree `i` of an element of `S` is its coefficient in degree `i`. -/
theorem coe_decompose (p : σ.semiInvariantAlgebra I θ) (i : ℕ) :
    ((DirectSum.decompose (σ.semiInvariantGrading I θ) p i : σ.semiInvariantAlgebra I θ) :
        (Z ⧸ I)[X]) = Polynomial.monomial i ((p : (Z ⧸ I)[X]).coeff i) := by
  classical
  refine Polynomial.ext fun n => ?_
  rw [Polynomial.coeff_monomial]
  rcases eq_or_ne i n with rfl | hn
  · rw [if_pos rfl]
    conv_rhs => rw [← DirectSum.sum_support_decompose (σ.semiInvariantGrading I θ) p]
    rw [AddSubmonoidClass.coe_finsetSum, Polynomial.finsetSum_coeff]
    symm
    refine Finset.sum_eq_single i (fun j _ hj => ?_) fun h => ?_
    · exact (DirectSum.decompose (σ.semiInvariantGrading I θ) p j).2 i hj.symm
    · rw [DFinsupp.notMem_support_iff] at h
      rw [h]
      simp
  · rw [if_neg hn]
    exact (DirectSum.decompose (σ.semiInvariantGrading I θ) p i).2 n hn.symm

/-- The evaluation of `S` at a point of `Z / I`. -/
def evalPoint (x : Z →ₐ[ℂ] ℂ) (hx : ∀ z ∈ I, x z = 0) :
    σ.semiInvariantAlgebra I θ →ₐ[ℂ] ℂ[X] :=
  (Polynomial.mapAlgHom (Ideal.Quotient.liftₐ I x hx)).comp (σ.semiInvariantAlgebra I θ).val

theorem coeff_evalPoint (x : Z →ₐ[ℂ] ℂ) (hx : ∀ z ∈ I, x z = 0)
    (p : σ.semiInvariantAlgebra I θ) (n : ℕ) :
    (evalPoint σ I θ x hx p).coeff n =
      Ideal.Quotient.liftₐ I x hx ((p : (Z ⧸ I)[X]).coeff n) :=
  Polynomial.coeff_map _ _

theorem evalPoint_homogeneous (x : Z →ₐ[ℂ] ℂ) (hx : ∀ z ∈ I, x z = 0) (m : ℕ)
    (f : σ.semiInvariants I θ m) :
    evalPoint σ I θ x hx (σ.homogeneous I θ m f) = Polynomial.monomial m (x f) :=
  (Polynomial.map_monomial _).trans rfl

end Graded

section Points

variable {Z : Type*} [CommRing Z] [Algebra ℂ Z] {σ : GlModuleAlgebra d Z} {I : Ideal Z}
  {θ : Q.I₀ → ℤ}

/-- The point of `Proj S` of a point of the fibre at which some semi-invariant of positive degree
does not vanish. -/
def pointOf (x : Z →ₐ[ℂ] ℂ) (hx : ∀ z ∈ I, x z = 0) {m : ℕ} (hm : 0 < m)
    (f : σ.semiInvariants I θ m) (hf : x f ≠ 0) : Proj (σ.semiInvariantGrading I θ) :=
  ({asHomogeneousIdeal :=
      { toSubmodule := RingHom.ker (evalPoint σ I θ x hx)
        is_homogeneous' := fun i p hp => by
          rw [RingHom.mem_ker] at hp ⊢
          refine Polynomial.ext fun n => ?_
          rw [coeff_evalPoint, coe_decompose, Polynomial.coeff_monomial, Polynomial.coeff_zero]
          split_ifs with h
          · subst h
            rw [← coeff_evalPoint σ _ θ x hx, hp, Polynomial.coeff_zero]
          · exact map_zero _ }
    isPrime := RingHom.ker_isPrime _
    not_irrelevant_le := fun h => hf (by
      have h' := h ((HomogeneousIdeal.mem_irrelevant_iff _
        (σ.homogeneous _ θ m f)).2 ((GradedRing.proj_apply _ _ _).trans
          (DirectSum.decompose_of_mem_ne _ (σ.homogeneous_mem _ θ m f) hm.ne')))
      exact Polynomial.monomial_eq_zero_iff _ _ |>.1
        ((evalPoint_homogeneous σ _ θ x hx m f).symm.trans (RingHom.mem_ker.1 h'))) } :
    ProjectiveSpectrum (σ.semiInvariantGrading I θ))

/-- The point of a representation lies in `D(g)` exactly when `g` does not vanish at it. -/
theorem pointOf_mem_basicLocus_iff (x : Z →ₐ[ℂ] ℂ) (hx : ∀ z ∈ I, x z = 0) {m : ℕ} (hm : 0 < m)
    (f : σ.semiInvariants I θ m) (hf : x f ≠ 0) {n : ℕ} (g : σ.semiInvariants I θ n) :
    pointOf x hx hm f hf ∈ basicLocus g ↔ x g ≠ 0 := by
  refine (Proj.mem_basicOpen _ _ _).trans (not_congr ?_)
  rw [show x g = 0 ↔ Polynomial.monomial n (x g) = 0 from
    (Polynomial.monomial_eq_zero_iff _ _).symm, ← evalPoint_homogeneous σ I θ x hx n g]
  rfl

/-- A basic open set is empty exactly when its function vanishes at every point of the fibre. -/
theorem basicLocus_eq_bot_iff [Algebra.FiniteType ℂ Z] {m : ℕ} (hm : 0 < m)
    (f : σ.semiInvariants I θ m) :
    basicLocus f = ⊥ ↔ ∀ x : Z →ₐ[ℂ] ℂ, (∀ z ∈ I, x z = 0) → x f = 0 := by
  refine ⟨fun h x hx => ?_, fun h => bot_unique fun P hP => ?_⟩
  · by_contra hf
    exact h.le ((pointOf_mem_basicLocus_iff x hx hm f hf f).2 hf)
  · obtain ⟨N, hN⟩ := mem_radical_of_forall_eval_eq_zero I h
    have h0 : σ.homogeneous I θ m f ^ N = 0 := Subtype.ext <| by
      change Polynomial.monomial m (Ideal.Quotient.mk I f.1) ^ N = 0
      rw [Polynomial.monomial_pow, ← map_pow, Ideal.Quotient.eq_zero_iff_mem.2 hN, map_zero]
    exact (Proj.mem_basicOpen _ _ _).1 hP
      ((P : ProjectiveSpectrum _).isPrime.mem_of_pow_mem N (h0 ▸ Ideal.zero_mem _))

/-- Two representations give the same point exactly when the same semi-invariants vanish at
them. -/
theorem pointOf_eq_iff {x y : Z →ₐ[ℂ] ℂ} {hx : ∀ z ∈ I, x z = 0} {hy : ∀ z ∈ I, y z = 0} {m n : ℕ}
    {hm : 0 < m} {hn : 0 < n} {f : σ.semiInvariants I θ m} {g : σ.semiInvariants I θ n}
    {hf : x f ≠ 0} {hg : y g ≠ 0} : pointOf x hx hm f hf = pointOf y hy hn g hg ↔
      ∀ k, ∀ z ∈ σ.semiInvariants I θ k, x z = 0 ↔ y z = 0 := by
  constructor
  · intro h k z hz
    have h' := pointOf_mem_basicLocus_iff x hx hm f hf ⟨z, hz⟩
    rw [h, pointOf_mem_basicLocus_iff y hy hn g hg ⟨z, hz⟩] at h'
    exact not_iff_not.1 h'.symm
  · intro h
    refine ProjectiveSpectrum.ext (HomogeneousIdeal.ext (Ideal.ext fun p => ?_))
    refine Polynomial.ext_iff.trans (Iff.trans ?_ Polynomial.ext_iff.symm)
    refine forall_congr' fun k => ?_
    obtain ⟨z, hz, hzk⟩ := p.2 k
    rw [Polynomial.coeff_zero, coeff_evalPoint, coeff_evalPoint, ← hzk]
    exact h k z hz

end Points

variable [DecidableEq Q.I₀] [Fintype Q.I₁] [LinearOrder Q.I₁] {ℓ : ℕ} {ξ : Q.I₀ → ℂˣ}
  {θ : Q.I₀ → ℤ}

/-- **The point of a representation lies in the stable locus exactly when it is stable.** -/
theorem pointOf_mem_stableLocus_iff [Fintype Q.I₀] (x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ)
    (hx : ∀ z ∈ reductionFibre ℓ ξ, x z = 0) {m : ℕ} (hm : 0 < m)
    (f : (FramedCoordinateRing.action Q d).semiInvariants (reductionFibre ℓ ξ) θ m)
    (hf : x f ≠ 0) :
    pointOf x hx hm f hf ∈ frobeniusStableLocus Q d
        (fun v => (ξ v : ℂ) ^ ℓ) θ ↔ FramedCoordinateRing.IsStablePoint θ x := by
  simp only [frobeniusStableLocus, TopologicalSpace.Opens.mem_iSup]
  constructor
  · rintro ⟨n, g, -, hg, hmem⟩
    exact hg x hx ((pointOf_mem_basicLocus_iff x hx hm f hf g).1 hmem)
  · intro hs
    obtain ⟨n, hn, g, hg, hxg, hall⟩ :=
      QuiverStability.exists_semiInvariant_ne_zero_forall_isStablePoint (reductionFibre ℓ ξ) θ x hs
    exact ⟨n, ⟨g, hg⟩, hn, fun y _ hy => hall y hy,
      (pointOf_mem_basicLocus_iff x hx hm f hf ⟨g, hg⟩).2 hxg⟩

end ShortProofs.QuiverReductionTests

end
