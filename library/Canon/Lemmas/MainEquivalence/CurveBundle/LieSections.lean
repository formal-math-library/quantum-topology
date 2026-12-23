/-
Sections of bundles of Lie algebras on a curve of genus at least two.
-/
import Canon.Lemmas.MainEquivalence.CurveBundle.ConstantRoots
import Canon.Lemmas.MainEquivalence.CurveBundle.SelfDual
import Canon.Lemmas.MainEquivalence.CurveBundle.Weights
import Canon.Lemmas.FurtherProofs.SemistableCriterion.Restrict
import Mathlib.Algebra.Lie.CartanExists
import Mathlib.Algebra.Lie.InvariantForm
import Mathlib.Algebra.Lie.Weights.Basic

/-!
# Sections of bundles of Lie algebras

On a curve of genus at least two, a self-dual bundle of Lie algebras has more forms that are
orthogonal to its own deformations than sections, unless it has no sections.

The proof counts dimensions.  A Cartan subalgebra of the Lie algebra of sections splits the bundle
into weight spaces with constant weights.  On the nonzero ones a general section is invertible, so
every form there is a bracket, and Riemann-Roch gives enough of these.  If all weights are zero, all
sections are nilpotent, and their products with two scalar forms are too many.

## Main results

* `CurveField.exists_isProj_of_skew`: the Fitting decomposition of a skew endomorphism.
* `CurveField.H0_eq_bot`: a bundle of Lie algebras with few orthogonal forms has no sections.
-/

open AlgebraicSet KaehlerDifferential Module Polynomial

namespace CurveField

section Skew

variable {k K V : Type*} [Field k] [Field K] [Algebra k K] [AddCommGroup V] [Module k V]
  [Module K V] [IsScalarTower k K V]
  {L : Place k K → Submodule k V} {B : LinearMap.BilinForm K V}

/-- A direct summand of a self-dual bundle with orthogonal complement is self-dual. -/
theorem IsSelfDual.restrict (h : IsSelfDual L B) {W : Submodule K V} {π : End K V}
    (hπ : LinearMap.IsProj W π) (hπL : ∀ x, ∀ v ∈ L x, π v ∈ L x)
    (hW : ∀ v ∈ W, ∀ u, B v (π u) = B v u) :
    IsSelfDual (CurveField.restrict L W) (B.restrict W) := fun x v => by
  rw [mem_restrict, h]
  refine ⟨fun h1 u hu => h1 u hu, fun h1 u hu => ?_⟩
  rw [← hW v v.2]
  exact h1 ⟨π u, hπ.map_mem u⟩ (hπL x u hu)

variable [FiniteDimensional K V]

/-- An endomorphism that is skew for a nondegenerate form has trace zero. -/
theorem trace_eq_zero_of_skew [CharZero K] (hB : B.Nondegenerate) {T : End K V}
    (hT : ∀ u v, B (T u) v = -B u (T v)) : LinearMap.trace K V T = 0 := by
  have h1 : (B.toDual hB).conj T = -Dual.transpose T := by
    ext f v
    obtain ⟨u, rfl⟩ := (B.toDual hB).surjective f
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    exact hT u v
  have h2 : LinearMap.trace K (Dual K V) (-Dual.transpose T) = -LinearMap.trace K V T :=
    (map_neg _ _).trans (congrArg Neg.neg (LinearMap.trace_transpose' T))
  rw [← h1, LinearMap.trace_conj'] at h2
  exact self_eq_neg.1 h2

variable [IsAlgClosed k] [IsCurveField k K]

/-- **The Fitting decomposition of a skew endomorphism of a bundle.** -/
theorem exists_isProj_of_skew (hL : IsLatticeFamily L) {T : End K V}
    (hTL : ∀ x, ∀ v ∈ L x, T v ∈ L x) (hT : ∀ u v, B (T u) v = -B u (T v)) :
    ∃ (π R : End K V), (∀ x, ∀ v ∈ L x, π v ∈ L x) ∧ (∀ x, ∀ v ∈ L x, R v ∈ L x) ∧
      LinearMap.IsProj (LinearMap.range π) π ∧ R * T = π ∧
      LinearMap.ker π = T.maxGenEigenspace 0 ∧
      ∀ v ∈ LinearMap.range π, ∀ u, B v (π u) = B v u := by
  obtain ⟨p, hp⟩ := exists_fitting hL hTL
  have h1 (v : V) : aeval T (p * X) (aeval T (p * X) v) = aeval T (p * X) v := by
    have h2 := (hp _).1 (hp v).2
    rwa [map_sub, sub_eq_zero, eq_comm] at h2
  refine ⟨aeval T (p * X), aeval T p, fun x v => aeval_mem (hTL x) _,
    fun x v => aeval_mem (hTL x) _, ⟨fun v => ⟨v, rfl⟩, ?_⟩, by rw [map_mul, aeval_X], ?_, ?_⟩
  · rintro _ ⟨v, rfl⟩
    exact h1 v
  · refine le_antisymm (fun v hv => ?_) fun v hv => (hp v).1 hv
    have h2 := (hp v).2
    rwa [LinearMap.mem_ker.1 hv, sub_zero] at h2
  · have h2 (n : ℕ) : ∀ u v, (T ^ n) u = 0 → B (aeval T (p * X) v) u = 0 := by
      induction n with
      | zero => exact fun u v hu => by rw [show u = 0 from hu, map_zero]
      | succ n ih =>
        intro u v hu
        have h3 : aeval T (p * X) v = T (aeval T (p * X) (aeval T p v)) := by
          have h4 : aeval T (p * X * (p * X)) v = aeval T (X * (p * X * p)) v := by
            rw [show p * X * (p * X) = X * (p * X * p) by ring]
          rw [map_mul, map_mul (aeval T) X, map_mul (aeval T) (p * X) p, aeval_X] at h4
          exact (h1 v).symm.trans h4
        rw [h3, hT, ih _ _ (by rwa [pow_succ] at hu), neg_zero]
    rintro _ ⟨v, rfl⟩ u
    obtain ⟨n, hn⟩ := (End.mem_maxGenEigenspace _ _ _).1 (hp u).2
    rw [zero_smul, sub_zero] at hn
    have h3 := h2 n _ v hn
    rwa [map_sub, sub_eq_zero, eq_comm] at h3

end Skew

variable {k K V : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [CharZero k]
  [IsCurveField k K] [LieRing V] [LieAlgebra K V] [Module k V] [IsScalarTower k K V]
  [FiniteDimensional K V] {L : Place k K → Submodule k V} {B : LinearMap.BilinForm K V}

omit [LieRing V] [LieAlgebra K V] in
/-- The sections of the dual family are finite-dimensional. -/
theorem finiteDimensional_dualForms {V : Type*} [AddCommGroup V] [Module K V] [Module k V]
    [IsScalarTower k K V] {L : Place k K → Submodule k V} (hL : IsLatticeFamily L) :
    FiniteDimensional k (dualForms L) := by
  have := hL.isFiniteFamily.2
  exact Module.Finite.equiv (LinearEquiv.ofBijective _ (bijective_dualityPairing hL)).symm

/-- **The dimension count.** The forms with values in the part where a section acts invertibly, and
the multiples of nilpotent sections by a scalar form, are independent. -/
theorem le_finrank_add (hL : IsLatticeFamily L) (hself : IsSelfDual L B) (hB : B.Nondegenerate)
    (hsymm : B.IsSymm) (hinv : B.lieInvariant V) (hlie : ∀ x, ∀ u ∈ L x, ∀ v ∈ L x, ⁅u, v⁆ ∈ L x)
    {C : Submodule k (V →ₗ[K] Ω[K⁄k])} (hCL : C ≤ dualForms L)
    (h1 : ∀ s ∈ H0 L, ∀ φ ∈ dualForms L, φ ∘ₗ LieAlgebra.ad K V s ∈ C)
    (h2 : ∀ s ∈ H0 L, IsNilpotent (LieAlgebra.ad K V s) →
      ∀ φ ∈ dualForms (regular : Place k K → Submodule k K), φ ∘ₗ B s ∈ C)
    (hg : genus k K ≠ 0) {s : V} (hs : s ∈ H0 L) {u N : Submodule k V} (hu : u ≤ H0 L)
    (hus : ∀ v ∈ u,
      v ∈ (LieAlgebra.ad K V s).maxGenEigenspace 0 ∧ IsNilpotent (LieAlgebra.ad K V v))
    (hN : ∀ v ∈ H0 L, v ∈ (LieAlgebra.ad K V s).maxGenEigenspace 0 → v ∈ N)
    [FiniteDimensional k N] :
    (finrank k u : ℤ) + finrank k (H0 L) +
      (finrank K V - finrank K ((LieAlgebra.ad K V s).maxGenEigenspace 0)) * (genus k K - 1) ≤
      finrank k C + finrank k N := by
  obtain ⟨π, R, hπL, hRL, hπ, hRT, hker, horth⟩ := exists_isProj_of_skew hL (B := B)
    (T := LieAlgebra.ad K V s) (fun x v hv => hlie x _ (mem_H0.1 hs x) v hv) (hinv s)
  have hL' := hL.restrict (LinearMap.range π)
  have hself' := hself.restrict hπ hπL horth
  have hB' : (B.restrict (LinearMap.range π)).Nondegenerate :=
    ((hsymm.restrict _).isRefl.nondegenerate_iff_separatingLeft).2 fun v hv =>
      Subtype.ext (hB.1 v fun u => by rw [← horth v v.2]; exact hv ⟨π u, u, rfl⟩)
  have hchi := hself'.chi_eq hL' hB'
  have := hL.isFiniteFamily.1
  have := hL'.isFiniteFamily.1
  have hrank := π.finrank_range_add_finrank_ker
  rw [hker] at hrank
  -- the sections
  have hsec : finrank k (H0 L) ≤
      finrank k N + finrank k (H0 (CurveField.restrict L (LinearMap.range π))) := by
    let θ : H0 L →ₗ[k] H0 (CurveField.restrict L (LinearMap.range π)) :=
      LinearMap.codRestrict _ ((π.rangeRestrict.restrictScalars k).domRestrict _) fun v =>
        mem_H0.2 fun x => hπL x _ (mem_H0.1 v.2 x)
    have h3 : (LinearMap.ker θ).map (H0 L).subtype ≤ N := by
      rintro _ ⟨v, hv, rfl⟩
      refine hN v v.2 (hker ▸ ?_)
      exact congrArg (fun w => ((w : LinearMap.range π) : V)) (congrArg Subtype.val hv)
    have h4 := θ.finrank_range_add_finrank_ker
    have h5 := Submodule.finrank_mono h3
    rw [Submodule.finrank_map_subtype_eq] at h5
    have h6 := Submodule.finrank_le (LinearMap.range θ)
    omega
  have hform : finrank k u + finrank k (dualForms (CurveField.restrict L (LinearMap.range π))) ≤
      finrank k C := by
    have h3 := finrank_dualForms (isLatticeFamily_regular (k := k) (K := K))
    have := Module.nontrivial_of_finrank_pos (R := k) ((Nat.pos_of_ne_zero hg).trans_eq h3.symm)
    obtain ⟨φ, hφ⟩ := exists_ne (0 : dualForms (regular : Place k K → Submodule k K))
    have hπ' (v : V) (hv : v ∈ LinearMap.range π) : π.rangeRestrict v = ⟨v, hv⟩ :=
      Subtype.ext (hπ.map_id v hv)
    let Ψ : u × dualForms (CurveField.restrict L (LinearMap.range π)) →ₗ[k] C :=
      { toFun := fun a => ⟨φ.1 ∘ₗ B a.1 + a.2.1 ∘ₗ π.rangeRestrict, by
          refine add_mem (h2 _ (hu a.1.2) (hus _ a.1.2).2 _ φ.2) ?_
          have h4 : a.2.1 ∘ₗ π.rangeRestrict =
              (a.2.1 ∘ₗ π.rangeRestrict ∘ₗ R) ∘ₗ LieAlgebra.ad K V s := LinearMap.ext fun v => by
            have h5 : R ⁅s, v⁆ = π v := LinearMap.congr_fun hRT v
            change _ = a.2.1 (π.rangeRestrict (R ⁅s, v⁆))
            rw [h5, hπ' _ ⟨v, rfl⟩]
            rfl
          rw [h4]
          exact h1 s hs _ fun x v hv => a.2.2 x _ (hπL x _ (hRL x v hv))⟩
        map_add' := fun a b => Subtype.ext (LinearMap.ext fun v => by
          simp
          abel)
        map_smul' := fun c a => Subtype.ext (LinearMap.ext fun v => by
          simp) }
    have h3 : Function.Injective Ψ := by
      refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
      have h4 (v : V) : φ.1 (B a.1 v) + a.2.1 (π.rangeRestrict v) = 0 :=
        LinearMap.congr_fun (congrArg Subtype.val ha) v
      have h5 : a.2 = 0 := Subtype.ext (LinearMap.ext fun v => by
        have h6 : B a.1 v = 0 := by
          have h7 : π a.1 = 0 := LinearMap.mem_ker.1 (by rw [hker]; exact (hus _ a.1.2).1)
          rw [hsymm.eq, ← horth v v.2, h7, map_zero]
        have h7 := h4 v
        rwa [h6, map_zero, zero_add, hπ' _ v.2] at h7)
      refine Prod.ext (Subtype.ext (hB.1 _ fun v => ?_)) h5
      have h6 := h4 v
      rw [h5, ZeroMemClass.coe_zero, LinearMap.zero_apply, add_zero, ← mul_one (B a.1 v),
        ← smul_eq_mul, map_smul] at h6
      exact (smul_eq_zero.1 h6).resolve_right fun h7 => hφ (Subtype.ext (LinearMap.ext_ring h7))
    have := finiteDimensional_dualForms hL
    have := finiteDimensional_dualForms hL'
    have := Submodule.finiteDimensional_of_le hCL
    have := Submodule.finiteDimensional_of_le hu
    rw [← finrank_prod]
    exact LinearMap.finrank_le_finrank_of_injective h3
  rw [finrank_dualForms hL'] at hform
  rw [chi] at hchi
  rw [← hrank]
  push_cast
  linarith

omit [FiniteDimensional K V] in
/-- If all sections are nilpotent, their products with two scalar forms are too many. -/
theorem H0_eq_bot_of_isNilpotent (hL : IsLatticeFamily L) (hB : B.Nondegenerate)
    {C : Submodule k (V →ₗ[K] Ω[K⁄k])} (hCL : C ≤ dualForms L)
    (h2 : ∀ s ∈ H0 L, ∀ φ ∈ dualForms (regular : Place k K → Submodule k K), φ ∘ₗ B s ∈ C)
    (hC : finrank k C ≤ finrank k (H0 L)) (hg : 2 ≤ genus k K) : H0 L = ⊥ := by
  have := finiteDimensional_dualForms hL
  have := Submodule.finiteDimensional_of_le hCL
  have := hL.isFiniteFamily.1
  let F (φ : dualForms (regular : Place k K → Submodule k K)) : H0 L →ₗ[k] C :=
    { toFun := fun s => ⟨φ.1 ∘ₗ B s, h2 s s.2 φ φ.2⟩
      map_add' := fun a b => Subtype.ext (LinearMap.ext fun v => by simp)
      map_smul' := fun c a => Subtype.ext (LinearMap.ext fun v => by simp) }
  have hF {φ : dualForms (regular : Place k K → Submodule k K)} (hφ : φ ≠ 0) :
      Function.Injective (F φ) := (injective_iff_map_eq_zero _).2 fun s hs =>
    Subtype.ext (hB.1 _ fun v => by
      have h6 : φ.1 (B s v) = 0 := LinearMap.congr_fun (congrArg Subtype.val hs) v
      rw [← mul_one (B s v), ← smul_eq_mul, map_smul] at h6
      exact (smul_eq_zero.1 h6).resolve_right fun h7 => hφ (Subtype.ext (LinearMap.ext_ring h7)))
  have h3 := finrank_dualForms (isLatticeFamily_regular (k := k) (K := K))
  have h4 : 1 < finrank k (dualForms (regular : Place k K → Submodule k K)) := hg.trans_eq h3.symm
  have := Module.nontrivial_of_finrank_pos (R := k) (zero_lt_one.trans h4)
  obtain ⟨φ, hφ⟩ := exists_ne (0 : dualForms (regular : Place k K → Submodule k K))
  obtain ⟨ψ, hψ⟩ := exists_linearIndependent_pair_of_one_lt_finrank h4 hφ
  by_contra h5
  have := (Submodule.nontrivial_iff_ne_bot).2 h5
  have h6 : finrank k (H0 L) = finrank k C :=
    le_antisymm (LinearMap.finrank_le_finrank_of_injective (hF hφ)) hC
  let e := LinearEquiv.ofInjectiveOfFinrankEq (F φ) (hF hφ) h6
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (e.symm.toLinearMap ∘ₗ F ψ)
  obtain ⟨s, hs, hs0⟩ := hc.exists_hasEigenvector
  have h7 : F ψ s = c • F φ s := by
    rw [← map_smul, ← (End.mem_eigenspace_iff.1 hs)]
    exact (e.apply_symm_apply _).symm
  refine hs0 (hF (φ := ψ - c • φ) (fun h8 => ?_) ?_)
  · refine one_ne_zero (LinearIndependent.pair_iff.1 hψ (-c) 1 ?_).2
    rw [one_smul, neg_smul, ← sub_eq_neg_add, h8]
  · rw [map_zero]
    exact Subtype.ext (LinearMap.ext fun v =>
      sub_eq_zero.2 (LinearMap.congr_fun (congrArg Subtype.val h7) v))

/-- **A bundle of Lie algebras with few orthogonal forms has no sections.** The bundle is its own
dual for an invariant form, the genus is at least two, and a space of forms with values in the
bundle, not larger than the space of sections, contains the brackets of sections with forms and the
products of nilpotent sections with scalar forms. -/
theorem H0_eq_bot (hL : IsLatticeFamily L) (hself : IsSelfDual L B) (hB : B.Nondegenerate)
    (hsymm : B.IsSymm) (hinv : B.lieInvariant V) (hlie : ∀ x, ∀ u ∈ L x, ∀ v ∈ L x, ⁅u, v⁆ ∈ L x)
    {C : Submodule k (V →ₗ[K] Ω[K⁄k])} (hCL : C ≤ dualForms L)
    (h1 : ∀ s ∈ H0 L, ∀ φ ∈ dualForms L, φ ∘ₗ LieAlgebra.ad K V s ∈ C)
    (h2 : ∀ s ∈ H0 L, IsNilpotent (LieAlgebra.ad K V s) →
      ∀ η : Ω[K⁄k], (∀ x, η ∈ regularForms x) → (B s).smulRight η ∈ C)
    (hC : finrank k C ≤ finrank k (H0 L)) (hg : 2 ≤ genus k K) : H0 L = ⊥ := by
  replace h2 (s : V) (hs : s ∈ H0 L) (hn : IsNilpotent (LieAlgebra.ad K V s))
      (φ : K →ₗ[K] Ω[K⁄k]) (hφ : φ ∈ dualForms regular) : φ ∘ₗ B s ∈ C := by
    have h3 : φ ∘ₗ B s = (B s).smulRight (φ 1) := LinearMap.ext fun v => by
      rw [LinearMap.smulRight_apply, ← map_smul, smul_eq_mul, mul_one]
      rfl
    exact h3 ▸ h2 s hs hn _ fun x => hφ x 1 (one_mem x.ring)
  have := charZero_of_injective_algebraMap (algebraMap k K).injective
  let _ : LieAlgebra k V :=
    { lie_smul := fun c u v => by
        rw [← algebraMap_smul K c v, lie_smul, algebraMap_smul] }
  let A : LieSubalgebra k V :=
    { H0 L with
      lie_mem' := fun {u v} hu hv => mem_H0.2 fun x => hlie x u (mem_H0.1 hu x) v (mem_H0.1 hv x) }
  have : FiniteDimensional k A := hL.isFiniteFamily.1
  obtain ⟨a, ha⟩ := LieAlgebra.exists_isCartanSubalgebra_engel k A
  have hA (b c : A) (n : ℕ) : (((LieAlgebra.ad k A b) ^ n) c : V) =
      ((LieAlgebra.ad K V b) ^ n) c := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih]
      rfl
  let N := LieSubalgebra.engel k a
  obtain ⟨n, hn⟩ := LieModule.exists_forall_pow_toEnd_eq_zero k N N
  have hN (b c : N) : ((LieAlgebra.ad K V (b : A)) ^ n) (c : A) = 0 := by
    have h3 (m : ℕ) : (((LieModule.toEnd k N N b ^ m) c : A) : V) =
        ((LieAlgebra.ad K V (b : A)) ^ m) (c : A) := by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih]
        rfl
    rw [← h3, hn]
    rfl
  let f : N →ₗ[k] End K V :=
    { toFun := fun b => LieAlgebra.ad K V (b : A)
      map_add' := fun b c => map_add (LieAlgebra.ad K V) _ _
      map_smul' := fun c b => LinearMap.ext fun v => smul_lie c ((b : A) : V) v }
  have hfL (b : N) (x : Place k K) (v : V) (hv : v ∈ L x) : f b v ∈ L x :=
    hlie x _ (mem_H0.1 b.1.2 x) v hv
  have hmem (b c : N) : ((c : A) : V) ∈ (f b).maxGenEigenspace 0 :=
    (End.mem_maxGenEigenspace _ _ _).2 ⟨n, by rw [zero_smul, sub_zero]; exact hN b c⟩
  obtain ⟨b, u, hb, hu, hbu⟩ := Module.End.exists_generic_of_forall_mapsTo f
    (fun i j μ v hv => by
      have h3 := LieModule.lie_mem_maxGenEigenspace_toEnd (hmem j i) hv
      rwa [zero_add] at h3)
    (fun i => iSup_maxGenEigenspace_eq_top hL (hfL i))
    (fun i μ hμ => mem_range_of_hasEigenvalue hL (hfL i) hμ)
    (fun i => trace_eq_zero_of_skew hB (hinv _))
  have hengel (v : V) (hv : v ∈ H0 L) (h3 : v ∈ (LieAlgebra.ad K V a).maxGenEigenspace 0) :
      (⟨v, hv⟩ : A) ∈ N := by
    obtain ⟨m, hm⟩ := (End.mem_maxGenEigenspace _ _ _).1 h3
    rw [zero_smul, sub_zero] at hm
    exact (LieSubalgebra.mem_engel_iff _ _ _).2 ⟨m, Subtype.ext ((hA _ _ _).trans hm)⟩
  rcases hbu with rfl | hbu
  · refine H0_eq_bot_of_isNilpotent hL hB hCL (fun s hs => h2 s hs ?_) hC hg
    obtain ⟨m, hm⟩ := hu ⟨a, LieSubalgebra.self_mem_engel k a⟩ Submodule.mem_top
    refine hu ⟨_, hengel s hs ((End.mem_maxGenEigenspace _ _ _).2 ⟨m, ?_⟩)⟩ Submodule.mem_top
    rw [zero_smul, sub_zero]
    exact LinearMap.congr_fun hm s
  · let ι : N →ₗ[k] V := A.subtype ∘ₗ N.subtype
    have hι : Function.Injective ι := Subtype.val_injective.comp Subtype.val_injective
    have h3 := le_finrank_add hL hself hB hsymm hinv hlie hCL h1 h2 (by omega) b.1.2
      (u := u.map ι) (N := LinearMap.range ι) ?_ ?_ ?_
    · rw [← (Submodule.equivMapOfInjective ι hι u).finrank_eq,
        LinearMap.finrank_range_of_inj hι] at h3
      have h4 := Submodule.finrank_le ((f b).maxGenEigenspace 0)
      have h5 : (finrank K ((f b).maxGenEigenspace 0) : ℤ) ≤ finrank K V := by exact_mod_cast h4
      have h6 : (finrank k N : ℤ) + finrank K ((f b).maxGenEigenspace 0) <
        finrank k u + finrank K V := by exact_mod_cast hbu
      have h7 : (finrank k C : ℤ) ≤ finrank k (H0 L) := by exact_mod_cast hC
      have h8 : (2 : ℤ) ≤ genus k K := by exact_mod_cast hg
      change _ + ((finrank K V : ℤ) - finrank K ((f b).maxGenEigenspace 0)) * _ ≤ _ at h3
      nlinarith
    · rintro _ ⟨c, -, rfl⟩
      exact c.1.2
    · rintro _ ⟨c, hc, rfl⟩
      exact ⟨hmem b c, hu c hc⟩
    · exact fun v hv h4 => ⟨⟨_, hengel v hv (hb ⟨a, LieSubalgebra.self_mem_engel k a⟩ h4)⟩, rfl⟩

end CurveField
