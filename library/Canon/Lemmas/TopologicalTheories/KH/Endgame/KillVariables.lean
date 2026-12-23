/-
Homology of a polynomial matrix with variables put to zero.
-/
import Canon.Lemmas.Dowlin.PolyOp
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Putting variables to zero at most doubles homology

Let a square-zero matrix of polynomials over a field act on vectors of polynomials.  Putting one
more variable to zero gives a short exact sequence of complexes, so it at most doubles a finite
dimension of the homology, without any grading.  Putting all variables to zero gives the matrix
of constant terms.

## Main results

* `FarTopology.KH.nonempty_homology_congr`: conjugate endomorphisms.
* `FarTopology.KH.finite_homology_of_exact`: the short exact sequence.
* `FarTopology.KH.finrank_constant_le`: all variables against some of them.
-/

open MvPolynomial Finset

namespace FarTopology.KH

variable {K : Type*} [Field K]

/-- The cycles of an endomorphism modulo its boundaries. -/
abbrev Homology {V : Type*} [AddCommGroup V] [Module K V] (d : V →ₗ[K] V) :=
  LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)

/-- Conjugate endomorphisms have the same homology. -/
theorem nonempty_homology_congr {V W : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {d : V →ₗ[K] V} {d' : W →ₗ[K] W} (e : V ≃ₗ[K] W)
    (h : ∀ v, e (d v) = d' (e v)) : Nonempty (Homology d ≃ₗ[K] Homology d') := by
  have hk : (LinearMap.ker d).map e.toLinearMap = LinearMap.ker d' := by
    ext r
    rw [Submodule.mem_map_equiv, LinearMap.mem_ker, LinearMap.mem_ker, ← e.map_eq_zero_iff, h,
      e.apply_symm_apply]
  refine ⟨Submodule.Quotient.equiv _ _
    ((Submodule.equivMapOfInjective _ e.injective _).trans (LinearEquiv.ofEq _ _ hk)) ?_⟩
  ext ⟨r, hr⟩
  constructor
  · rintro ⟨v, ⟨w, hw⟩, hvr⟩
    exact ⟨e w, (h w).symm.trans ((congrArg e hw).trans (congrArg Subtype.val hvr))⟩
  · rintro ⟨r', hr'⟩
    obtain ⟨v, hv, rfl⟩ := hk.ge hr
    refine ⟨⟨v, hv⟩, ⟨e.symm r', e.injective ?_⟩, Subtype.ext rfl⟩
    rw [h, e.apply_symm_apply]
    exact hr'

section Exact

variable {A B : Type*} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
  {dA : A →ₗ[K] A} {dB : B →ₗ[K] B}

/-- **A short exact sequence of a complex with itself** bounds the homology of the quotient by
twice that of the complex. -/
theorem finite_homology_of_exact (f : A →ₗ[K] A) (π : A →ₗ[K] B)
    (hf : Function.Injective f) (hπ : Function.Surjective π)
    (hker : LinearMap.ker π = LinearMap.range f)
    (hfd : ∀ a, dA (f a) = f (dA a)) (hπd : ∀ a, π (dA a) = dB (π a))
    (hd : ∀ a, dA (dA a) = 0)
    [Module.Finite K (Homology dA)] :
    Module.Finite K (Homology dB) ∧
      Module.finrank K (Homology dB) ≤ 2 * Module.finrank K (Homology dA) := by
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hf)
  obtain ⟨s, hs⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hπ)
  have hg' : ∀ a, g (f a) = a := LinearMap.congr_fun hg
  have hs' : ∀ b, π (s b) = b := LinearMap.congr_fun hs
  have hfg : ∀ a, π a = 0 → f (g a) = a := fun a ha => by
    obtain ⟨c, rfl⟩ := hker.le (LinearMap.mem_ker.2 ha)
    rw [hg']
  have hlift : ∀ b : LinearMap.ker dB, f (g (dA (s b))) = dA (s b) := fun b =>
    hfg _ (by rw [hπd, hs']; exact b.2)
  -- the connecting map
  let δ : LinearMap.ker dB →ₗ[K]
      LinearMap.ker dA ⧸ (LinearMap.range dA).submoduleOf (LinearMap.ker dA) :=
    Submodule.mkQ _ ∘ₗ ((g ∘ₗ dA ∘ₗ s ∘ₗ (LinearMap.ker dB).subtype).codRestrict _ fun b =>
      LinearMap.mem_ker.2 (hf (by rw [← hfd, LinearMap.comp_apply, LinearMap.comp_apply,
        LinearMap.comp_apply, Submodule.subtype_apply, hlift, hd, map_zero])))
  set R := (LinearMap.range dB).submoduleOf (LinearMap.ker dB) with hR
  let χ : (LinearMap.ker dA ⧸ (LinearMap.range dA).submoduleOf (LinearMap.ker dA)) →ₗ[K]
      LinearMap.ker dB ⧸ R :=
    Submodule.mapQ _ _ (π.restrict fun a ha => by
      rw [LinearMap.mem_ker, ← hπd, LinearMap.mem_ker.1 ha, map_zero]) (by
      rintro a ⟨c, hc⟩
      exact ⟨π c, (hπd c).symm.trans (congrArg π hc)⟩)
  have hRδ : R ≤ LinearMap.ker δ := by
    rintro ⟨_, hb⟩ ⟨c, rfl⟩
    refine LinearMap.mem_ker.2 ((Submodule.Quotient.mk_eq_zero _).2 ?_)
    have h0 : π (s (dB c) - dA (s c)) = 0 := by rw [map_sub, hs', hπd, hs', sub_self]
    refine ⟨g (s (dB c) - dA (s c)), ?_⟩
    show dA (g (s (dB c) - dA (s c))) = g (dA (s (dB c)))
    refine hf ?_
    rw [← hfd, hfg _ h0, map_sub, hd, sub_zero, hlift ⟨_, hb⟩]
  let δ' := R.liftQ δ hRδ
  have hχ : LinearMap.ker δ' ≤ LinearMap.range χ := by
    intro x hx
    obtain ⟨b, rfl⟩ := R.mkQ_surjective x
    obtain ⟨c, hc⟩ := (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.mem_ker.1 hx)
    refine ⟨Submodule.mkQ _ ⟨s b - f c, LinearMap.mem_ker.2 ?_⟩, congrArg R.mkQ (Subtype.ext ?_)⟩
    · have hc' : dA c = g (dA (s b)) := hc
      rw [map_sub, hfd, hc', hlift, sub_self]
    · show π (s b - f c) = b
      rw [map_sub, hs', LinearMap.mem_ker.1 (hker.ge ⟨c, rfl⟩), sub_zero]
  have hχfin : Module.Finite K (LinearMap.range χ) := Module.Finite.range χ
  have hkfin : Module.Finite K (LinearMap.ker δ') := Submodule.finiteDimensional_of_le hχ
  have hqfin : Module.Finite K ((LinearMap.ker dB ⧸ R) ⧸ LinearMap.ker δ') :=
    Module.Finite.equiv δ'.quotKerEquivRange.symm
  have hfin : Module.Finite K (LinearMap.ker dB ⧸ R) :=
    Module.Finite.of_submodule_quotient (LinearMap.ker δ')
  refine ⟨hfin, ?_⟩
  have h1 := δ'.finrank_range_add_finrank_ker
  have h2 := (LinearMap.range δ').finrank_le
  have h3 := (Submodule.finrank_mono hχ).trans (LinearMap.finrank_range_le χ)
  rw [two_mul]
  exact h1.ge.trans (Nat.add_le_add h2 h3)

end Exact

variable {U σ : Type*} [DecidableEq U] [Fintype σ]

/-- The vectors of polynomials free of the variables in `Z`. -/
noncomputable def freeVectors (K : Type*) [Field K] (σ : Type*) (Z : Finset U) :
    Submodule K (σ → MvPolynomial U K) where
  carrier := {v | ∀ x, killHom Z (v x) = v x}
  add_mem' hv hw x := by simp [hv x, hw x]
  zero_mem' x := by simp
  smul_mem' a v hv x := by
    rw [Pi.smul_apply, smul_eq_C_mul, map_mul, hv x,
      show killHom Z (MvPolynomial.C a) = MvPolynomial.C a from aeval_C ..]

omit [Fintype σ] in
/-- Putting a variable to zero kills exactly its multiples. -/
theorem killHom_singleton_eq_zero_iff (j : U) (P : MvPolynomial U K) :
    killHom {j} P = 0 ↔ X j ∣ P := by
  classical
  refine ⟨fun h => ?_, fun ⟨Q, hQ⟩ => by rw [hQ, map_mul]; simp [killHom]⟩
  rw [X_dvd_iff_modMonomial_eq_zero]
  refine MvPolynomial.ext _ _ fun e => ?_
  by_cases he : Finsupp.single j 1 ≤ e
  · rw [coeff_modMonomial_of_le _ he, coeff_zero]
  · rw [coeff_modMonomial_of_not_le _ he, coeff_zero]
    have hcoeff : coeff e (killHom {j} P) = coeff e P := by
      rw [Finsupp.single_le_iff, not_le, Nat.lt_one_iff] at he
      clear h
      induction P using MvPolynomial.induction_on' with
      | monomial f c =>
        rw [killHom_monomial]
        split_ifs with hf
        · rfl
        · rw [coeff_monomial, if_neg, coeff_zero]
          rintro rfl
          exact hf (by simpa using he)
      | add p q hp hq => rw [map_add, coeff_add, coeff_add, hp, hq]
    rw [← hcoeff, h, coeff_zero]

/-- The complex with the variables of `Z` put to zero. -/
noncomputable def freeMap (M : Matrix σ σ (MvPolynomial U K)) (Z : Finset U) :
    freeVectors K σ Z →ₗ[K] freeVectors K σ Z :=
  ((M.map (killHom Z)).vecMulLinear.restrictScalars K).restrict fun v hv x => by
    simp only [LinearMap.restrictScalars_apply, Matrix.vecMulLinear_apply]
    rw [RingHom.map_vecMul, show killHom Z ∘ v = v from funext hv]
    refine congrArg (fun N => Matrix.vecMul v N x) (Matrix.ext fun a b => ?_)
    rw [Matrix.map_apply, Matrix.map_apply, killHom_killHom, Finset.union_idempotent]

/-- The value of `freeMap`. -/
theorem coe_freeMap (M : Matrix σ σ (MvPolynomial U K)) (Z : Finset U) (v : freeVectors K σ Z) :
    (freeMap M Z v : σ → MvPolynomial U K) = Matrix.vecMul (v : σ → _) (M.map (killHom Z)) :=
  rfl

/-- The complex squares to zero. -/
theorem freeMap_freeMap {M : Matrix σ σ (MvPolynomial U K)} (hM : M * M = 0) (Z : Finset U)
    (v : freeVectors K σ Z) : freeMap M Z (freeMap M Z v) = 0 :=
  Subtype.ext (by
    rw [coe_freeMap, coe_freeMap, Matrix.vecMul_vecMul, ← Matrix.map_mul, hM,
      Matrix.map_zero _ (map_zero _), Matrix.vecMul_zero, Submodule.coe_zero])

/-- **One more variable at most doubles the homology.** -/
theorem finrank_freeMap_insert_le {M : Matrix σ σ (MvPolynomial U K)} (hM : M * M = 0)
    {Z : Finset U} {j : U} (hj : j ∉ Z)
    [Module.Finite K (Homology (freeMap M Z))] :
    Module.Finite K (Homology (freeMap M (insert j Z))) ∧
      Module.finrank K (Homology (freeMap M (insert j Z))) ≤
        2 * Module.finrank K (Homology (freeMap M Z)) := by
  have hX : killHom Z (X j : MvPolynomial U K) = X j := by simp [killHom, hj]
  have hins : ∀ P : MvPolynomial U K, killHom (insert j Z) P = killHom {j} (killHom Z P) :=
    fun P => by rw [killHom_killHom, Finset.union_comm, ← Finset.insert_eq]
  let f : freeVectors K σ Z →ₗ[K] freeVectors K σ Z :=
    (((X j : MvPolynomial U K) • LinearMap.id :
      (σ → MvPolynomial U K) →ₗ[MvPolynomial U K] _).restrictScalars K).restrict fun v hv x => by
        simp [hX, hv x]
  let π₀ : (σ → MvPolynomial U K) →ₗ[K] (σ → MvPolynomial U K) :=
    { toFun := fun v x => killHom {j} (v x)
      map_add' := fun v w => funext fun x => map_add _ _ _
      map_smul' := fun a v => funext fun x => by
        simp [killHom, smul_eq_C_mul] }
  let π : freeVectors K σ Z →ₗ[K] freeVectors K σ (insert j Z) :=
    (π₀ ∘ₗ (freeVectors K σ Z).subtype).codRestrict _ fun v x => by
      show killHom (insert j Z) (killHom {j} (v.1 x)) = killHom {j} (v.1 x)
      rw [hins, killHom_killHom {j} Z, Finset.union_comm, ← killHom_killHom Z {j},
        v.2 x, killHom_killHom, Finset.union_idempotent]
  have hπ : ∀ v x, (π v).1 x = killHom {j} (v.1 x) := fun v x => rfl
  have hf : ∀ v x, (f v).1 x = X j * v.1 x := fun v x => rfl
  refine finite_homology_of_exact f π (fun v w h => ?_) (fun w => ?_) ?_ (fun v => ?_) (fun v => ?_)
    (freeMap_freeMap hM Z)
  · refine Subtype.ext (funext fun x => mul_left_cancel₀ (X_ne_zero j) ?_)
    rw [← hf, ← hf, h]
  · have hw : ∀ x, killHom Z (w.1 x) = w.1 x ∧ killHom {j} (w.1 x) = w.1 x := fun x => by
      constructor
      · conv_lhs => rw [← w.2 x, killHom_killHom, Finset.insert_union, Finset.union_idempotent]
        exact w.2 x
      · conv_lhs => rw [← w.2 x, killHom_killHom,
          Finset.union_eq_left.2 (Finset.singleton_subset_iff.2 (Finset.mem_insert_self j Z))]
        exact w.2 x
    exact ⟨⟨w.1, fun x => (hw x).1⟩, Subtype.ext (funext fun x => (hw x).2)⟩
  · refine le_antisymm (fun v hv => ?_) ?_
    · choose u hu using fun x => (killHom_singleton_eq_zero_iff j _).1
        (congrFun (congrArg Subtype.val (LinearMap.mem_ker.1 hv)) x)
      refine ⟨⟨u, fun x => mul_left_cancel₀ (X_ne_zero j) ?_⟩,
        Subtype.ext (funext fun x => (hu x).symm)⟩
      have hu' : v.1 x = X j * u x := hu x
      have h := v.2 x
      rwa [hu', map_mul, hX] at h
    · rintro _ ⟨v, rfl⟩
      refine LinearMap.mem_ker.2 (Subtype.ext (funext fun x => ?_))
      rw [hπ, hf, Submodule.coe_zero, Pi.zero_apply]
      exact (killHom_singleton_eq_zero_iff j _).2 (dvd_mul_right _ _)
  · refine Subtype.ext ?_
    rw [coe_freeMap]
    show Matrix.vecMul ((X j : MvPolynomial U K) • v.1) _ = (X j : MvPolynomial U K) • _
    rw [Matrix.smul_vecMul]
    rfl
  · refine Subtype.ext (funext fun x => ?_)
    rw [hπ, coe_freeMap, coe_freeMap, RingHom.map_vecMul]
    refine congrArg (fun N => Matrix.vecMul _ N x) (Matrix.ext fun a b => ?_)
    rw [Matrix.map_apply, Matrix.map_apply, Matrix.map_apply, hins]

/-- **All variables against some.**  With every variable put to zero the homology of the matrix
of constant terms is at most `2` to the number of the other variables times that with the
variables of `Z` put to zero. -/
theorem finrank_constant_le [Fintype U] {M : Matrix σ σ (MvPolynomial U K)} (hM : M * M = 0)
    (Z : Finset U)
    [hfin : Module.Finite K (Homology (freeMap M Z))] :
    Module.finrank K (Homology (M.map constantCoeff).vecMulLinear) ≤
      2 ^ (Fintype.card U - Z.card) * Module.finrank K (Homology (freeMap M Z)) := by
  have step : ∀ T : Finset U, Disjoint Z T →
      Module.Finite K (Homology (freeMap M (Z ∪ T))) ∧
      Module.finrank K (Homology (freeMap M (Z ∪ T))) ≤
        2 ^ T.card * Module.finrank K (Homology (freeMap M Z)) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      rw [Finset.union_empty, Finset.card_empty, pow_zero, one_mul]
      exact ⟨hfin, le_rfl⟩
    | insert j T hjT ih =>
      intro hdis
      rw [Finset.disjoint_insert_right] at hdis
      obtain ⟨h1, h2⟩ := ih hdis.2
      have hj : j ∉ Z ∪ T := by simp [hdis.1, hjT]
      have := h1
      obtain ⟨h3, h4⟩ := finrank_freeMap_insert_le (K := K) hM hj
      rw [Finset.union_insert, Finset.card_insert_of_notMem hjT, pow_succ', mul_assoc]
      exact ⟨h3, h4.trans (Nat.mul_le_mul_left 2 h2)⟩
  obtain ⟨hu, hle⟩ := step Zᶜ disjoint_compl_right
  rw [Finset.union_compl] at hle
  rw [Finset.card_compl] at hle
  refine le_trans (le_of_eq ?_) hle
  -- vectors free of every variable are vectors of constants
  have hC : ∀ P : MvPolynomial U K, killHom univ P = MvPolynomial.C (constantCoeff P) := by
    intro P
    induction P using MvPolynomial.induction_on' with
    | monomial e c =>
      rw [killHom_monomial, constantCoeff_monomial]
      by_cases he : e = 0
      · subst he; simp
      · rw [if_neg he, map_zero, if_neg]
        exact fun h => he (Finsupp.ext fun i => h i (mem_univ i))
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  let e : freeVectors K σ (univ : Finset U) ≃ₗ[K] (σ → K) :=
    { toFun := fun v x => constantCoeff (v.1 x)
      invFun := fun r => ⟨fun x => MvPolynomial.C (r x), fun x => by rw [hC, constantCoeff_C]⟩
      left_inv := fun v => Subtype.ext (funext fun x => ((hC _).symm.trans (v.2 x)))
      right_inv := fun r => funext fun x => constantCoeff_C _ _
      map_add' := fun v w => funext fun x => map_add _ _ _
      map_smul' := fun a v => funext fun x => by simp [smul_eq_C_mul] }
  have he : ∀ v, e (freeMap M univ v) = (M.map constantCoeff).vecMulLinear (e v) := fun v =>
    funext fun x => by
      show constantCoeff ((freeMap M univ v).1 x) = _
      rw [coe_freeMap, RingHom.map_vecMul, Matrix.vecMulLinear_apply]
      refine congrArg (fun N => Matrix.vecMul _ N x) (Matrix.ext fun a b => ?_)
      rw [Matrix.map_apply, Matrix.map_apply, Matrix.map_apply, hC, constantCoeff_C]
  exact (nonempty_homology_congr e he).some.finrank_eq.symm

end FarTopology.KH
