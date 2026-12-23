/-
Open orbits: an orbit map whose tangent map is surjective has an open image, and pairwise
disjoint open sets of points of a noetherian algebra are finite in number.
-/
import Mathlib.Algebra.DualNumber
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.FinitePresentation
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Jacobson.Artinian
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Spectrum.Prime.Chevalley

/-!
# Open orbits in affine algebraic geometry

Let `k` be an algebraically closed field.  A point of a `k`-algebra `A` is an algebra
homomorphism `A →ₐ[k] k`; for `A` of finite type these are the points of the affine variety
with coordinate ring `A`.  An algebra homomorphism `φ : A →ₐ[k] B` carries the points `h` of
`B` to the points `h ∘ φ` of `A`.  When `B` is the coordinate ring of an algebraic group, `e`
its unit and `φ` the orbit map of the point `x = e ∘ φ`, the points `h ∘ φ` are the orbit of
`x`.

The results of this file say that the orbit contains a nonempty open set when the tangent
map of the orbit map is surjective, and that such orbits are finite in number.  Tangent
vectors are point derivations, or points in the dual numbers `k[ε]`.

## Main statements

* `OpenOrbit.exists_section`: if `B` is formally smooth and the tangent map of `φ` at `e` is
  surjective, the projections of `A` onto its quotients by the powers of the maximal ideal of
  `x` factor through `φ`.
* `OpenOrbit.exists_annihilator_of_sections`: then some `s` with `x s = 1` annihilates the
  kernel of `φ` (Krull's intersection theorem).
* `OpenOrbit.exists_forall_eq_comp_of_ne_zero_of_derivation`,
  `OpenOrbit.exists_forall_eq_comp_of_ne_zero`: if moreover `B` is a domain, the points
  `h ∘ φ` contain a nonempty basic open set (Chevalley's theorem and the Nullstellensatz).
* `OpenOrbit.exists_finset_forall_eq_comp`: a family of such orbit maps, whose orbits are
  equal when they meet, has finitely many orbits.
-/

open PrimeSpectrum

namespace OpenOrbit

variable {k A B : Type*} [Field k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

/-- Two points with comparable kernels are equal. -/
theorem eq_of_ker_le {y z : A →ₐ[k] k} (h : RingHom.ker y ≤ RingHom.ker z) : y = z := by
  ext a
  have h1 : a - algebraMap k A (y a) ∈ RingHom.ker y := by
    simp [RingHom.mem_ker]
  have h2 := h h1
  simp only [RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self,
    RingHom.id_apply] at h2
  exact (sub_eq_zero.mp h2).symm

/-- The kernel of a point is a maximal ideal. -/
theorem ker_isMaximal (y : A →ₐ[k] k) : (RingHom.ker y).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective y fun c => ⟨algebraMap k A c, by simp⟩

/-- Over an algebraically closed field each maximal ideal of an algebra of finite type is the
kernel of a point. -/
theorem exists_ker_eq [IsAlgClosed k] [Algebra.FiniteType k A] (M : Ideal A) [M.IsMaximal] :
    ∃ y : A →ₐ[k] k, RingHom.ker y = M := by
  let _ : Field (A ⧸ M) := Ideal.Quotient.field M
  have : Module.Finite k (A ⧸ M) := finite_of_finite_type_of_isJacobsonRing k (A ⧸ M)
  have hb : Function.Bijective (algebraMap k (A ⧸ M)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let e : k ≃ₐ[k] (A ⧸ M) := AlgEquiv.ofBijective (Algebra.ofId k (A ⧸ M)) hb
  refine ⟨(e.symm : (A ⧸ M) →ₐ[k] k).comp (Ideal.Quotient.mkₐ k M), ?_⟩
  ext a
  simp only [RingHom.mem_ker, AlgHom.coe_comp, Function.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  constructor
  · intro h
    have := congrArg e h
    simpa using this
  · intro h
    rw [h]; simp

/-- The quotient of an algebra of finite type by a power of the maximal ideal of a point is
finite dimensional. -/
theorem finite_quotient_ker_pow [Algebra.FiniteType k A] (x : A →ₐ[k] k) (n : ℕ) :
    Module.Finite k (A ⧸ RingHom.ker x ^ n) := by
  set m := RingHom.ker x with hm
  have hmax : m.IsMaximal := ker_isMaximal x
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have hdim : Ring.KrullDimLE 0 (A ⧸ m ^ n) := by
    rw [Ring.krullDimLE_zero_iff]
    intro I hI
    have hq : (I.comap (Ideal.Quotient.mk (m ^ n))).IsPrime := Ideal.comap_isPrime _ _
    have hle : m ^ n ≤ I.comap (Ideal.Quotient.mk (m ^ n)) := by
      intro a ha
      rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr ha]
      exact I.zero_mem
    have hmq : m = I.comap (Ideal.Quotient.mk (m ^ n)) :=
      hmax.eq_of_le hq.ne_top (hq.le_of_pow_le hle)
    have hI' : I = m.map (Ideal.Quotient.mk (m ^ n)) :=
      (Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective I).symm.trans
        (congrArg (Ideal.map (Ideal.Quotient.mk (m ^ n))) hmq.symm)
    rcases Ideal.map_eq_top_or_isMaximal_of_surjective (Ideal.Quotient.mk (m ^ n))
      Ideal.Quotient.mk_surjective hmax with h | h
    · exact absurd (hI'.trans h) hI.ne_top
    · rwa [hI']
  have : IsArtinianRing (A ⧸ m ^ n) :=
    isArtinianRing_iff_isNoetherianRing_krullDimLE_zero.mpr ⟨inferInstance, hdim⟩
  exact Module.finite_of_isArtinianRing k (A ⧸ m ^ n)

variable (φ : A →ₐ[k] B) (e : B →ₐ[k] k)

/-- If every point derivation at `x = e ∘ φ` lifts along `φ` to a point derivation at `e`, so
does every derivation at `x` with values in a finite dimensional vector space. -/
theorem exists_derivation_lift
    (hT : ∀ d : A →ₗ[k] k, (∀ a b, d (a * b) = e (φ a) * d b + e (φ b) * d a) →
      ∃ δ : B →ₗ[k] k, (∀ b b', δ (b * b') = e b * δ b' + e b' * δ b) ∧
        ∀ a, δ (φ a) = d a)
    {J : Type*} [AddCommGroup J] [Module k J] [Module.Finite k J] (D : A →ₗ[k] J)
    (hD : ∀ a b, D (a * b) = e (φ a) • D b + e (φ b) • D a) :
    ∃ δ : B →ₗ[k] J, (∀ b b', δ (b * b') = e b • δ b' + e b' • δ b) ∧
      ∀ a, δ (φ a) = D a := by
  classical
  let bas := Module.finBasis k J
  have h : ∀ i, ∃ δ : B →ₗ[k] k, (∀ b b', δ (b * b') = e b * δ b' + e b' * δ b) ∧
      ∀ a, δ (φ a) = bas.coord i (D a) := by
    intro i
    refine hT ((bas.coord i).comp D) ?_
    intro a b
    simp [hD]
  choose δ hδ1 hδ2 using h
  refine ⟨∑ i, (δ i).smulRight (bas i), ?_, ?_⟩
  · intro b b'
    simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, hδ1, add_smul, mul_smul,
      Finset.sum_add_distrib, Finset.smul_sum]
  · intro a
    simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, hδ2]
    exact bas.sum_repr (D a)

/-- The point of `A ⧸ m ^ (n + 1)` induced by a point `x` with kernel `m`. -/
noncomputable def residue (x : A →ₐ[k] k) (n : ℕ) :
    A ⧸ RingHom.ker x ^ (n + 1) →ₐ[k] k :=
  Ideal.Quotient.liftₐ _ x fun _ ha => Ideal.pow_le_self n.succ_ne_zero ha

/-- The induced point of `A ⧸ m ^ (n + 1)` takes the class of `a` to `x a`. -/
@[simp]
theorem residue_mk (x : A →ₐ[k] k) (n : ℕ) (a : A) :
    residue x n (Ideal.Quotient.mk _ a) = x a := rfl

/-- Formal sections of the orbit map.  If `B` is formally smooth and point derivations at
`x = e ∘ φ` lift to point derivations at `e`, then for every `n` the projection of `A` onto
`A ⧸ m ^ (n + 1)`, `m` the maximal ideal of `x`, factors through `φ`. -/
theorem exists_section [Algebra.FiniteType k A] [Algebra.FormallySmooth k B]
    (hT : ∀ d : A →ₗ[k] k, (∀ a b, d (a * b) = e (φ a) * d b + e (φ b) * d a) →
      ∃ δ : B →ₗ[k] k, (∀ b b', δ (b * b') = e b * δ b' + e b' * δ b) ∧
        ∀ a, δ (φ a) = d a)
    (n : ℕ) :
    ∃ σ : B →ₐ[k] A ⧸ RingHom.ker (e.comp φ) ^ (n + 1),
      σ.comp φ = Ideal.Quotient.mkₐ k _ ∧ (residue (e.comp φ) n).comp σ = e := by
  set x := e.comp φ with hx
  set m := RingHom.ker x with hm
  induction n with
  | zero =>
    refine ⟨(Algebra.ofId k _).comp e, ?_, ?_⟩
    · ext a
      simp only [AlgHom.coe_comp, Function.comp_apply, Algebra.ofId_apply,
        Ideal.Quotient.mkₐ_eq_mk]
      rw [← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq, zero_add, pow_one]
      simp [RingHom.mem_ker, hx]
    · ext b
      simp [Algebra.ofId_apply]
  | succ n ih =>
    obtain ⟨σ, hσ1, hσ2⟩ := ih
    have hle : m ^ (n + 1 + 1) ≤ m ^ (n + 1) := Ideal.pow_le_pow_right (Nat.le_succ _)
    let g : A ⧸ m ^ (n + 1 + 1) →ₐ[k] A ⧸ m ^ (n + 1) := Ideal.Quotient.factorₐ k hle
    have hg : Function.Surjective g := Ideal.Quotient.factor_surjective hle
    -- elements of the kernel of `g`
    have hker : ∀ j, g j = 0 → ∃ c ∈ m ^ (n + 1), Ideal.Quotient.mk _ c = j := by
      intro j hj
      obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective j
      exact ⟨c, Ideal.Quotient.eq_zero_iff_mem.mp hj, rfl⟩
    have hres : ∀ s, residue x n (g s) = residue x (n + 1) s := by
      intro s
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective s
      rw [Ideal.Quotient.factorₐ_apply_mk, residue_mk, residue_mk]
    -- multiplication on the kernel of `g` is through the residue
    have hmul : ∀ s j, g j = 0 → s * j = residue x (n + 1) s • j := by
      intro s j hj
      obtain ⟨c, hc, rfl⟩ := hker j hj
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective s
      rw [residue_mk, Algebra.smul_def, ← sub_eq_zero, ← sub_mul,
        ← Ideal.Quotient.mk_algebraMap, ← map_sub, ← map_mul, Ideal.Quotient.eq_zero_iff_mem,
        pow_succ']
      refine Ideal.mul_mem_mul ?_ hc
      simp [RingHom.mem_ker]
    have hnil : IsNilpotent (RingHom.ker (g : A ⧸ m ^ (n + 1 + 1) →+* A ⧸ m ^ (n + 1))) := by
      refine ⟨2, ?_⟩
      rw [Ideal.zero_eq_bot, eq_bot_iff, pow_two, Ideal.mul_le]
      intro j hj j' hj'
      rw [RingHom.mem_ker] at hj hj'
      have h0 : residue x (n + 1) j = 0 := by rw [← hres, show g j = 0 from hj, map_zero]
      rw [Ideal.mem_bot, hmul j j' hj', h0, zero_smul]
    let σ₀ : B →ₐ[k] A ⧸ m ^ (n + 1 + 1) :=
      Algebra.FormallySmooth.liftOfSurjective σ g hg hnil
    have hσ₀ : ∀ b, g (σ₀ b) = σ b :=
      Algebra.FormallySmooth.liftOfSurjective_apply σ g hg hnil
    have hσ₀e : ∀ b, residue x (n + 1) (σ₀ b) = e b := by
      intro b
      rw [← hres, hσ₀]
      exact AlgHom.congr_fun hσ2 b
    -- the defect, a derivation with values in the kernel of `g`
    let J : Submodule k (A ⧸ m ^ (n + 1 + 1)) := LinearMap.ker g.toLinearMap
    have : Module.Finite k (A ⧸ m ^ (n + 1 + 1)) := finite_quotient_ker_pow x _
    let D₀ : A →ₗ[k] A ⧸ m ^ (n + 1 + 1) :=
      (Ideal.Quotient.mkₐ k (m ^ (n + 1 + 1))).toLinearMap - (σ₀.comp φ).toLinearMap
    have hD₀ : ∀ a, D₀ a ∈ J := by
      intro a
      change g (Ideal.Quotient.mk _ a - σ₀ (φ a)) = 0
      rw [map_sub, hσ₀, sub_eq_zero]
      exact (AlgHom.congr_fun hσ1 a).symm
    let D : A →ₗ[k] J := D₀.codRestrict J hD₀
    have hD : ∀ a b, D (a * b) = e (φ a) • D b + e (φ b) • D a := by
      intro a b
      apply Subtype.ext
      change D₀ (a * b) = e (φ a) • D₀ b + e (φ b) • D₀ a
      have h1 : D₀ (a * b) = D₀ a * Ideal.Quotient.mk _ b + σ₀ (φ a) * D₀ b := by
        change Ideal.Quotient.mk _ (a * b) - σ₀ (φ (a * b)) =
          (Ideal.Quotient.mk _ a - σ₀ (φ a)) * Ideal.Quotient.mk _ b +
            σ₀ (φ a) * (Ideal.Quotient.mk _ b - σ₀ (φ b))
        rw [map_mul, map_mul, map_mul]
        ring
      rw [h1, mul_comm (D₀ a), hmul _ _ (hD₀ a), hmul _ _ (hD₀ b), hσ₀e, residue_mk]
      exact add_comm _ _
    obtain ⟨δ, hδ1, hδ2⟩ := exists_derivation_lift φ e hT D hD
    have hδg : ∀ b, g (δ b : A ⧸ m ^ (n + 1 + 1)) = 0 := fun b => (δ b).2
    have hδ0 : ∀ b, residue x (n + 1) (δ b : A ⧸ m ^ (n + 1 + 1)) = 0 := by
      intro b
      rw [← hres, hδg, map_zero]
    have hδone : δ 1 = 0 := by
      have h := hδ1 1 1
      simp only [mul_one, map_one, one_smul] at h
      simpa using h
    let τ : B →ₗ[k] A ⧸ m ^ (n + 1 + 1) := σ₀.toLinearMap + J.subtype.comp δ
    have hτ : ∀ b, τ b = σ₀ b + (δ b : A ⧸ m ^ (n + 1 + 1)) := fun b => rfl
    refine ⟨AlgHom.ofLinearMap τ ?_ ?_, ?_, ?_⟩
    · rw [hτ, hδone]; simp
    · intro b b'
      rw [hτ, hτ, hτ, hδ1, map_mul]
      have e1 : σ₀ b * (δ b' : A ⧸ m ^ (n + 1 + 1)) =
          e b • (δ b' : A ⧸ m ^ (n + 1 + 1)) := by
        rw [hmul _ _ (hδg b'), hσ₀e]
      have e2 : (δ b : A ⧸ m ^ (n + 1 + 1)) * σ₀ b' =
          e b' • (δ b : A ⧸ m ^ (n + 1 + 1)) := by
        rw [mul_comm, hmul _ _ (hδg b), hσ₀e]
      have e3 : (δ b : A ⧸ m ^ (n + 1 + 1)) * (δ b' : A ⧸ m ^ (n + 1 + 1)) = 0 := by
        rw [hmul _ _ (hδg b'), hδ0, zero_smul]
      simp only [Submodule.coe_add, Submodule.coe_smul]
      rw [add_mul, mul_add, mul_add, e1, e2, e3]
      abel
    · ext a
      change τ (φ a) = Ideal.Quotient.mk _ a
      rw [hτ, hδ2]
      change σ₀ (φ a) + (Ideal.Quotient.mk _ a - σ₀ (φ a)) = _
      abel
    · ext b
      change residue x (n + 1) (τ b) = e b
      rw [hτ, map_add, hσ₀e, hδ0, add_zero]

/-- Krull's intersection theorem for the orbit map: if the projections of `A` onto its
quotients by the powers of the maximal ideal of the point `x` all factor through `φ`, then
some `s` with `x s = 1` annihilates the kernel of `φ`. -/
theorem exists_annihilator_of_sections [Algebra.FiniteType k A] (x : A →ₐ[k] k)
    (hσ : ∀ n : ℕ, ∃ σ : B →ₐ[k] A ⧸ RingHom.ker x ^ (n + 1),
      σ.comp φ = Ideal.Quotient.mkₐ k _) :
    ∃ s : A, x s = 1 ∧ ∀ a, φ a = 0 → s * a = 0 := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  set m := RingHom.ker x with hm
  -- each element of the kernel is killed by some `s` with `x s = 1`
  have h1 : ∀ a, φ a = 0 → ∃ s : A, x s = 1 ∧ s * a = 0 := by
    intro a ha
    have hmem : a ∈ ⨅ i : ℕ, m ^ i • (⊤ : Submodule A A) := by
      simp only [Submodule.mem_iInf, smul_eq_mul, Ideal.mul_top]
      intro i
      rcases i with _ | n
      · simp
      · obtain ⟨σ, hσ'⟩ := hσ n
        have h := AlgHom.congr_fun hσ' a
        simp only [AlgHom.coe_comp, Function.comp_apply, ha, map_zero,
          Ideal.Quotient.mkₐ_eq_mk] at h
        exact Ideal.Quotient.eq_zero_iff_mem.mp h.symm
    obtain ⟨r, hr⟩ := (Ideal.mem_iInf_smul_pow_eq_bot_iff m a).mp hmem
    refine ⟨1 - r, ?_, ?_⟩
    · have : x (r : A) = 0 := r.2
      simp [this]
    · rw [sub_mul, one_mul, sub_eq_zero]
      exact hr.symm
  obtain ⟨S, hS⟩ := (isNoetherianRing_iff_ideal_fg A).mp inferInstance (RingHom.ker φ)
  classical
  choose! t ht1 ht2 using h1
  have hSφ : ∀ g ∈ S, φ g = 0 := fun g hg =>
    RingHom.mem_ker.mp (hS ▸ Ideal.subset_span hg : g ∈ RingHom.ker (φ : A →+* B))
  refine ⟨∏ g ∈ S, t g, ?_, fun a ha => ?_⟩
  · rw [map_prod]
    exact Finset.prod_eq_one fun g hg => ht1 g (hSφ g hg)
  · have ha' : a ∈ Ideal.span (S : Set A) := hS ▸ (show a ∈ RingHom.ker (φ : A →+* B) from ha)
    refine Submodule.span_induction (p := fun a _ => (∏ g ∈ S, t g) * a = 0)
      (fun g hg => ?_) (mul_zero _) (fun a b _ _ iha ihb => ?_) (fun c a _ iha => ?_) ha'
    · rw [← Finset.mul_prod_erase S t hg, mul_right_comm, ht2 g (hSφ g hg), zero_mul]
    · rw [mul_add, iha, ihb, add_zero]
    · rw [smul_eq_mul, mul_left_comm, iha, mul_zero]

/-- Chevalley's theorem for the orbit map: when `B` is a domain, some `f` outside the kernel
`P` of `φ` is such that every prime containing `P` and not containing `f` is a contraction
of a prime of `B`. -/
theorem exists_basicOpen_subset_range_comap [Algebra.FiniteType k A] [Algebra.FiniteType k B]
    [IsDomain B] :
    ∃ f : A, φ f ≠ 0 ∧ ∀ q : PrimeSpectrum A, RingHom.ker φ ≤ q.asIdeal →
      f ∉ q.asIdeal → q ∈ Set.range (comap (φ : A →+* B)) := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have hfp : (φ : A →+* B).FinitePresentation := by
    let _ : Algebra A B := (φ : A →+* B).toAlgebra
    have : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq fun c => (φ.commutes c).symm
    have : Algebra.FiniteType A B := Algebra.FiniteType.of_restrictScalars_finiteType k A B
    exact Algebra.FinitePresentation.of_finiteType.mp this
  obtain ⟨S, hS⟩ := exists_constructibleSetData_iff.mpr (isConstructible_range_comap hfp)
  have hη : comap (φ : A →+* B) ⟨⊥, Ideal.isPrime_bot⟩ ∈ S.toSet :=
    hS ▸ Set.mem_range_self _
  simp only [ConstructibleSetData.toSet, Set.mem_iUnion, exists_prop] at hη
  obtain ⟨C, hC, hηC⟩ := hη
  refine ⟨C.f, ?_, ?_⟩
  · intro h0
    apply hηC.2
    rw [mem_zeroLocus, Set.singleton_subset_iff]
    change C.f ∈ Ideal.comap (φ : A →+* B) ⊥
    rw [Ideal.mem_comap, Ideal.mem_bot]
    exact h0
  · intro q hq hf
    rw [← hS]
    simp only [ConstructibleSetData.toSet, Set.mem_iUnion, exists_prop]
    refine ⟨C, hC, ?_, ?_⟩
    · rw [mem_zeroLocus]
      refine fun a ha => hq ?_
      have := hηC.1
      rw [mem_zeroLocus] at this
      have h2 := this ha
      change a ∈ Ideal.comap (φ : A →+* B) ⊥ at h2
      rwa [Ideal.mem_comap, Ideal.mem_bot] at h2
    · rw [mem_zeroLocus, Set.singleton_subset_iff]
      exact hf

/-- A point whose kernel is a contraction of a prime of `B` lies in the image of the points
of `B`. -/
theorem exists_eq_comp_of_mem_range_comap [IsAlgClosed k] [Algebra.FiniteType k B]
    (z : A →ₐ[k] k)
    (hz : (⟨RingHom.ker z, (ker_isMaximal z).isPrime⟩ : PrimeSpectrum A) ∈
      Set.range (comap (φ : A →+* B))) :
    ∃ h : B →ₐ[k] k, z = h.comp φ := by
  obtain ⟨Q, hQ⟩ := hz
  obtain ⟨N, hN, hQN⟩ := Ideal.exists_le_maximal Q.asIdeal Q.2.ne_top
  obtain ⟨h, hh⟩ := exists_ker_eq (k := k) N
  refine ⟨h, eq_of_ker_le ?_⟩
  intro a ha
  have h1 : a ∈ (comap (φ : A →+* B) Q).asIdeal := by rw [hQ]; exact ha
  have h2 : φ a ∈ N := hQN h1
  rw [← hh] at h2
  exact h2

/-- An element of a reduced algebra of finite type over an algebraically closed field that
vanishes at all points is zero. -/
theorem eq_zero_of_forall_point [IsAlgClosed k] [Algebra.FiniteType k B] [IsReduced B] (b : B)
    (h : ∀ y : B →ₐ[k] k, y b = 0) : b = 0 := by
  have : IsJacobsonRing B := isJacobsonRing_of_finiteType (A := k)
  have hrad : (⊥ : Ideal B).IsRadical := by
    intro a ha
    obtain ⟨n, hn⟩ := ha
    exact Ideal.mem_bot.mpr (IsReduced.eq_zero a ⟨n, Ideal.mem_bot.mp hn⟩)
  have hmem : b ∈ (⊥ : Ideal B).jacobson := by
    rw [Ideal.jacobson, Ideal.mem_sInf]
    rintro N ⟨-, hN⟩
    obtain ⟨y, hy⟩ := exists_ker_eq (k := k) N
    rw [← hy]
    exact h y
  rw [IsJacobsonRing.out ‹_› hrad] at hmem
  exact Ideal.mem_bot.mp hmem

/-- **Open orbits.**  Let `k` be algebraically closed, `A` and `B` algebras of finite type,
`B` a formally smooth domain, `φ : A → B` (the orbit map of the point `x = e ∘ φ`) and `e`
a point of `B`.  Suppose that every point derivation at `x` lifts along `φ` to a point
derivation at `e`.  Then the points of the form `h ∘ φ` contain a nonempty basic open set:
some `c` which does not vanish at all points is such that every point `z` of `A` with
`z c ≠ 0` is of the form `h ∘ φ`. -/
theorem exists_forall_eq_comp_of_ne_zero_of_derivation [IsAlgClosed k]
    [Algebra.FiniteType k A] [Algebra.FiniteType k B] [IsDomain B] [Algebra.FormallySmooth k B]
    (hT : ∀ d : A →ₗ[k] k, (∀ a b, d (a * b) = e (φ a) * d b + e (φ b) * d a) →
      ∃ δ : B →ₗ[k] k, (∀ b b', δ (b * b') = e b * δ b' + e b' * δ b) ∧
        ∀ a, δ (φ a) = d a) :
    ∃ c : A, (∃ y : A →ₐ[k] k, y c ≠ 0) ∧
      ∀ z : A →ₐ[k] k, z c ≠ 0 → ∃ h : B →ₐ[k] k, z = h.comp φ := by
  obtain ⟨s, hs1, hs2⟩ := exists_annihilator_of_sections φ (e.comp φ) fun n =>
    (exists_section φ e hT n).imp fun σ hσ => hσ.1
  obtain ⟨f, hf, hfq⟩ := exists_basicOpen_subset_range_comap φ
  have hsφ : φ s ≠ 0 := by
    intro h0
    have h1 : (e.comp φ) (s * s) = 0 := by rw [hs2 s h0, map_zero]
    rw [map_mul, hs1, mul_one] at h1
    exact one_ne_zero h1
  refine ⟨s * f, ?_, ?_⟩
  · -- a point outside the zero set of `s * f`
    have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k)
    have hP : (RingHom.ker (φ : A →+* B)).IsPrime := RingHom.ker_isPrime _
    have hsf : s * f ∉ RingHom.ker (φ : A →+* B) := by
      rw [RingHom.mem_ker]
      change φ (s * f) ≠ 0
      rw [map_mul]
      exact mul_ne_zero hsφ hf
    rw [← IsJacobsonRing.out ‹_› hP.isRadical, Ideal.jacobson, Ideal.mem_sInf] at hsf
    push Not at hsf
    obtain ⟨M, ⟨-, hM⟩, hsfM⟩ := hsf
    obtain ⟨y, hy⟩ := exists_ker_eq (k := k) M
    refine ⟨y, fun h0 => hsfM ?_⟩
    rw [← hy]
    exact h0
  · -- every point outside the zero set of `s * f` is in the orbit
    intro z hz
    rw [map_mul] at hz
    refine exists_eq_comp_of_mem_range_comap φ z (hfq _ ?_ ?_)
    · intro a ha
      have h1 : z (s * a) = 0 := by rw [hs2 a ha, map_zero]
      rw [map_mul] at h1
      exact (mul_eq_zero.mp h1).resolve_left (left_ne_zero_of_mul hz)
    · exact fun h0 => right_ne_zero_of_mul hz h0

/-- The form of `OpenOrbit.exists_forall_eq_comp_of_ne_zero_of_derivation` with tangent
vectors as points in the dual numbers: every point of `A` in the dual numbers over
`x = e ∘ φ` is the image of a point of `B` in the dual numbers over `e`. -/
theorem exists_forall_eq_comp_of_ne_zero [IsAlgClosed k] [Algebra.FiniteType k A]
    [Algebra.FiniteType k B] [IsDomain B] [Algebra.FormallySmooth k B]
    (hT : ∀ ξ : A →ₐ[k] DualNumber k, (TrivSqZeroExt.fstHom k k k).comp ξ = e.comp φ →
      ∃ γ : B →ₐ[k] DualNumber k,
        (TrivSqZeroExt.fstHom k k k).comp γ = e ∧ γ.comp φ = ξ) :
    ∃ c : A, (∃ y : A →ₐ[k] k, y c ≠ 0) ∧
      ∀ z : A →ₐ[k] k, z c ≠ 0 → ∃ h : B →ₐ[k] k, z = h.comp φ := by
  refine exists_forall_eq_comp_of_ne_zero_of_derivation φ e fun d hd => ?_
  have hd1 : d 1 = 0 := by
    have h := hd 1 1
    simp only [mul_one, map_one, one_mul] at h
    simpa using h
  let ξ : A →ₐ[k] DualNumber k := AlgHom.ofLinearMap
    ((TrivSqZeroExt.inlAlgHom k k k).toLinearMap.comp (e.comp φ).toLinearMap +
      (TrivSqZeroExt.inrHom k k).comp d)
    (by
      apply TrivSqZeroExt.ext <;> simp [hd1])
    (fun a b => by
      apply TrivSqZeroExt.ext
      · simp
      · simp [hd a b, add_comm, mul_comm])
  obtain ⟨γ, hγ1, hγ2⟩ := hT ξ (by
    ext a
    simp [ξ])
  have hγe : ∀ b, TrivSqZeroExt.fst (γ b) = e b := fun b => AlgHom.congr_fun hγ1 b
  refine ⟨(TrivSqZeroExt.sndHom k k).comp γ.toLinearMap, fun b b' => ?_, fun a => ?_⟩
  · simp [hγe, mul_comm]
  · have h := AlgHom.congr_fun hγ2 a
    simp only [AlgHom.coe_comp, Function.comp_apply] at h
    simp [h, ξ]

/-- **Finitely many open sets.**  In a noetherian algebra `A` let each set `O i` of a family
of sets of points contain a nonempty basic open set: some `c` which does not vanish at all
points is such that all points `z` with `z c ≠ 0` lie in `O i`.  Then there are finitely
many indices such that every `O i` meets the set of one of them. -/
theorem exists_finset_forall_inter_nonempty [IsNoetherianRing A] {ι : Type*}
    (O : ι → Set (A →ₐ[k] k))
    (hopen : ∀ i, ∃ c : A, (∃ y : A →ₐ[k] k, y c ≠ 0) ∧
      ∀ z : A →ₐ[k] k, z c ≠ 0 → z ∈ O i) :
    ∃ s : Finset ι, ∀ i, ∃ j ∈ s, (O i ∩ O j).Nonempty := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨∅, fun i => (hι.false i).elim⟩
  choose c hy hc using hopen
  choose y hy using hy
  obtain ⟨T, hTU, hT⟩ := Submodule.fg_span_iff_fg_span_finset_subset (Set.range c) |>.mp
    ((isNoetherianRing_iff_ideal_fg A).mp inferInstance (Ideal.span (Set.range c)))
  choose! d hd using fun t (ht : t ∈ Set.range c) => ht
  refine ⟨T.image d, fun i => ?_⟩
  have hcT : c i ∈ Ideal.span (T : Set A) := by
    have h0 : c i ∈ Submodule.span A (Set.range c) := Submodule.subset_span ⟨i, rfl⟩
    rw [hT] at h0
    exact h0
  have hex : ∃ t ∈ T, y i t ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hle : Ideal.span (T : Set A) ≤ RingHom.ker (y i) :=
      Ideal.span_le.mpr fun t ht => hcon t ht
    exact hy i (hle hcT)
  obtain ⟨t, ht, hyt⟩ := hex
  refine ⟨d t, Finset.mem_image_of_mem d ht, y i, hc i (y i) (hy i), hc (d t) (y i) ?_⟩
  rwa [hd t (hTU ht)]

/-- **Finitely many orbits.**  Let `k` be algebraically closed, `A` and `B` algebras of
finite type, `B` a formally smooth domain with a point `e`.  Let `φ i : A → B` be a family of orbit
maps, of the points `e ∘ φ i` of `A`, such that every point of `A` in the dual numbers over
`e ∘ φ i` is the image under `φ i` of a point of `B` in the dual numbers over `e` (the
tangent map of the orbit map is surjective), and such that two orbits with a common point
`h ∘ φ i = h' ∘ φ j` are equal, in that `e ∘ φ i` is of the form `h'' ∘ φ j`.  Then finitely
many orbits contain all the points `e ∘ φ i`. -/
theorem exists_finset_forall_eq_comp [IsAlgClosed k] [Algebra.FiniteType k A]
    [Algebra.FiniteType k B] [IsDomain B] [Algebra.FormallySmooth k B] (e : B →ₐ[k] k)
    {ι : Type*} (φ : ι → A →ₐ[k] B)
    (hT : ∀ i, ∀ ξ : A →ₐ[k] DualNumber k,
      (TrivSqZeroExt.fstHom k k k).comp ξ = e.comp (φ i) →
      ∃ γ : B →ₐ[k] DualNumber k,
        (TrivSqZeroExt.fstHom k k k).comp γ = e ∧ γ.comp (φ i) = ξ)
    (hE : ∀ i j, ∀ h h' : B →ₐ[k] k, h.comp (φ i) = h'.comp (φ j) →
      ∃ h'' : B →ₐ[k] k, e.comp (φ i) = h''.comp (φ j)) :
    ∃ s : Finset ι, ∀ i, ∃ j ∈ s, ∃ h : B →ₐ[k] k, e.comp (φ i) = h.comp (φ j) := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  obtain ⟨s, hs⟩ := exists_finset_forall_inter_nonempty
    (fun i => {z : A →ₐ[k] k | ∃ h : B →ₐ[k] k, z = h.comp (φ i)})
    fun i => exists_forall_eq_comp_of_ne_zero (φ i) e (hT i)
  refine ⟨s, fun i => ?_⟩
  obtain ⟨j, hj, z, ⟨h, hz⟩, ⟨h', hz'⟩⟩ := hs i
  exact ⟨j, hj, hE i j h h' (hz.symm.trans hz')⟩

end OpenOrbit
