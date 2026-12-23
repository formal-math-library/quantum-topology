import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.FiniteStability
import Mathlib.Analysis.Complex.Polynomial.Basic
import Canon.Other.Proofs.Lemmas.Algebra.AffinePoints

/-!
# The rank of a reduced affine algebra over the line from the number of its points

A reduced complex algebra of finite type with an element `x` that has at most `n` points over all
but finitely many values of `x` is spanned by `n` elements over `ℂ[x]`, up to a factor in `ℂ[x]`.
In a family of more elements without relation the points with values in the algebraic closure of
`ℂ(x)` separate a square, and a complex specialisation of those gives more points.

## Main results

* `Canon.exists_span_of_point_count`
-/

noncomputable section

open Polynomial TensorProduct

namespace Canon

/-- A non-nilpotent element of an algebra of finite type over a field has a nonzero value at a point
with values in a given algebraically closed extension. -/
theorem exists_algHom_apply_ne_zero_of_isAlgClosed {k L Z : Type*} [Field k] [Field L]
    [Algebra k L] [IsAlgClosed L] [CommRing Z] [Algebra k Z] [Algebra.FiniteType k Z] {z : Z}
    (hz : ¬IsNilpotent z) : ∃ τ : Z →ₐ[k] L, τ z ≠ 0 := by
  have : IsJacobsonRing Z := isJacobsonRing_of_finiteType (A := k)
  obtain ⟨m, hm, hzm⟩ : ∃ m : Ideal Z, m.IsMaximal ∧ z ∉ m := by
    by_contra! h
    refine hz (mem_nilradical.1 ?_)
    rw [nilradical, Ideal.zero_eq_bot, Ideal.radical_eq_jacobson]
    exact (Submodule.mem_sInf).2 fun J hJ => h J hJ.2
  let : Field (Z ⧸ m) := Ideal.Quotient.field m
  have : Module.Finite k (Z ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (Z ⧸ m)
  have : Algebra.IsAlgebraic k (Z ⧸ m) := Algebra.IsAlgebraic.of_finite k _
  refine ⟨(IsAlgClosed.lift : Z ⧸ m →ₐ[k] L).comp (Ideal.Quotient.mkₐ k m), fun h => hzm ?_⟩
  rw [AlgHom.comp_apply, map_eq_zero] at h
  exact Ideal.Quotient.eq_zero_iff_mem.1 h

variable {C : Type*} [CommRing C] [Algebra ℂ C] [Algebra ℂ[X] C]
  [IsScalarTower ℂ ℂ[X] C]

/-- The algebraic closure of `ℂ(x)`. -/
abbrev RationalClosure : Type := AlgebraicClosure (RatFunc ℂ)

variable [IsReduced C] [Algebra.FiniteType ℂ C]

/-- An element without annihilator in `ℂ[x]` has a nonzero value at some point with values in the
algebraic closure of `ℂ(x)`. -/
theorem exists_point_ne_zero {f : C} (hf : ∀ p : ℂ[X], p ≠ 0 → p • f ≠ 0) :
    ∃ ψ : C →ₐ[ℂ[X]] RationalClosure, ψ f ≠ 0 := by
  have : Algebra.FiniteType ℂ[X] C := Algebra.FiniteType.of_restrictScalars_finiteType ℂ ℂ[X] C
  have hz : ¬IsNilpotent ((1 : RatFunc ℂ) ⊗ₜ[ℂ[X]] f) := by
    rintro ⟨k, hk⟩
    rw [Algebra.TensorProduct.tmul_pow, one_pow] at hk
    obtain ⟨p, hp⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℂ[X])
      (TensorProduct.mk ℂ[X] (RatFunc ℂ) C 1)).1 hk
    rw [Submonoid.smul_def] at hp
    have hp0 : (p : ℂ[X]) ≠ 0 := nonZeroDivisors.ne_zero p.2
    refine hf p hp0 (IsNilpotent.eq_zero ⟨k + 1, ?_⟩)
    rw [smul_pow, pow_succ (p : ℂ[X]), pow_succ f, mul_smul, ← smul_mul_assoc, hp, zero_mul,
      smul_zero]
  obtain ⟨τ, hτ⟩ :=
    exists_algHom_apply_ne_zero_of_isAlgClosed (k := RatFunc ℂ) (L := RationalClosure) hz
  exact ⟨(τ.restrictScalars ℂ[X]).comp Algebra.TensorProduct.includeRight, hτ⟩

/-- Elements without relation over `ℂ[x]` have no relation over the algebraic closure of `ℂ(x)`
at all points with values there. -/
theorem linearIndependent_points {ι : Type*} [Fintype ι] {f : ι → C}
    (hf : ∀ p : ι → ℂ[X], ∀ q : ℂ[X], q ≠ 0 → q • ∑ i, p i • f i = 0 → p = 0) :
    LinearIndependent RationalClosure fun (i : ι) (ψ : C →ₐ[ℂ[X]] RationalClosure) => ψ (f i) := by
  classical
  rw [linearIndependent_iff']
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro c hc i hi
    by_contra hci
    -- the normalised relation
    set d := fun j => (c i)⁻¹ * c j with hd
    have hdi : d i = 1 := inv_mul_cancel₀ hci
    have hrel : ∀ ψ : C →ₐ[ℂ[X]] RationalClosure, ∑ j ∈ s, d j * ψ (f j) = 0 := fun ψ => by
      have h := congrFun hc ψ
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
      simp only [hd, mul_assoc, ← Finset.mul_sum, h, mul_zero]
    have hfix : ∀ (σ : RationalClosure ≃ₐ[RatFunc ℂ] RationalClosure), ∀ j ∈ s, σ (d j) = d j := by
      intro σ j hj
      rcases eq_or_ne j i with rfl | hji
      · rw [hdi, map_one]
      refine sub_eq_zero.1 (ih (s.erase i) (Finset.erase_ssubset hi) (fun j => σ (d j) - d j) ?_ j
        (Finset.mem_erase.2 ⟨hji, hj⟩))
      ext ψ
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [Finset.sum_erase _ (by simp [hdi])]
      have h := congrArg σ (hrel
        (((σ.restrictScalars ℂ[X]).symm : RationalClosure →ₐ[ℂ[X]] RationalClosure).comp ψ))
      simp only [map_sum, map_mul, map_zero, AlgHom.comp_apply] at h
      simp only [sub_mul, Finset.sum_sub_distrib, hrel, sub_zero]
      simpa using h
    have hK : ∀ j ∈ s, ∃ a : RatFunc ℂ, algebraMap _ RationalClosure a = d j := fun j hj =>
      (InfiniteGalois.mem_range_algebraMap_iff_fixed (d j)).2 fun σ => hfix σ j hj
    choose! a ha using hK
    obtain ⟨q, hq⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors ℂ[X]) s a
    choose! z hz using hq
    set g := ∑ j ∈ s, z j • f j
    have hg : ∃ p : ℂ[X], p ≠ 0 ∧ p • g = 0 := by
      by_contra! hg
      obtain ⟨ψ, hψ⟩ := exists_point_ne_zero hg
      refine hψ ?_
      rw [map_sum, ← mul_zero (algebraMap ℂ[X] RationalClosure (q : ℂ[X])), ← hrel ψ,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [map_smul, Algebra.smul_def,
        IsScalarTower.algebraMap_apply ℂ[X] (RatFunc ℂ) RationalClosure, hz j hj,
        Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, ha j hj, mul_assoc]
    obtain ⟨p, hp, hpg⟩ := hg
    have h0 := congrFun (hf (fun j => if j ∈ s then z j else 0) p hp (by
      simpa [ite_smul, Finset.sum_ite_mem] using hpg)) i
    simp only [hi, if_true, Pi.zero_apply] at h0
    have := hz i hi
    rw [h0, map_zero, Algebra.smul_def, eq_comm, mul_eq_zero] at this
    rcases this with h | h
    · exact nonZeroDivisors.ne_zero q.2 (RatFunc.algebraMap_injective ℂ (h.trans (map_zero _).symm))
    · exact one_ne_zero (α := RationalClosure) (by rw [← hdi, ← ha i hi, h, map_zero])

/-- A family without relation over `ℂ[x]` has as many points as members over some value of `x`
outside any given finite set. -/
theorem exists_points_of_forall_eq_zero {m : ℕ} {f : Fin m → C}
    (hf : ∀ p : Fin m → ℂ[X], ∀ q : ℂ[X], q ≠ 0 → q • ∑ i, p i • f i = 0 → p = 0) (S : Finset ℂ) :
    ∃ x₀ ∉ S, ∃ φ : Fin m → C →ₐ[ℂ] ℂ, Function.Injective φ ∧
      ∀ j, φ j (algebraMap ℂ[X] C X) = x₀ := by
  classical
  set v : (C →ₐ[ℂ[X]] RationalClosure) → Fin m → RationalClosure := fun ψ i => ψ (f i)
  have htop : Submodule.span RationalClosure (Set.range v) = ⊤ := by
    by_contra hne
    obtain ⟨l, hl0, hl⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    refine hl0 (LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_)
    have hli := Fintype.linearIndependent_iff.1 (linearIndependent_points hf)
      (fun i => l (Pi.single i 1)) (funext fun ψ => ?_) i
    · simpa using hli
    have hψ : l (v ψ) = 0 := hl (Submodule.subset_span ⟨ψ, rfl⟩)
    rw [pi_eq_sum_univ' (v ψ), map_sum] at hψ
    simpa [v, mul_comm] using hψ
  obtain ⟨w, hw, -, hwi⟩ := Submodule.exists_fun_fin_finrank_span_eq RationalClosure (Set.range v)
  have hfin :
      Module.finrank RationalClosure (Submodule.span RationalClosure (Set.range v)) = m := by
    rw [htop, finrank_top, Module.finrank_fin_fun]
  choose ψ hψ using fun j => hw j
  set ψ' : Fin m → C →ₐ[ℂ[X]] RationalClosure := fun j => ψ (j.cast hfin.symm)
  have hdet : (Matrix.of fun j i => ψ' j (f i)).det ≠ 0 := by
    refine IsUnit.ne_zero ((Matrix.isUnit_iff_isUnit_det _).1
      (Matrix.linearIndependent_rows_iff_isUnit.1 ?_))
    have e : (Matrix.of fun j i => ψ' j (f i)).row = w ∘ Fin.cast hfin.symm :=
      funext fun j => hψ _
    rw [e]
    exact hwi.comp _ (Fin.cast_injective _)
  set ψ₀ := fun j => (ψ' j).restrictScalars ℂ
  set T : Subalgebra ℂ RationalClosure := (Finset.univ.sup fun j => (ψ₀ j).range) ⊔
    (aeval (R := ℂ) (algebraMap ℂ[X] RationalClosure X)).range
  have hT : T.FG := by
    refine Subalgebra.FG.sup ?_ ?_
    · refine Finset.sup_induction Subalgebra.fg_bot (fun _ h _ h' => h.sup h') fun j _ => ?_
      rw [← Algebra.map_top]
      exact Algebra.FiniteType.out.map _
    · rw [← Algebra.map_top]
      exact Algebra.FiniteType.out.map _
  have : Algebra.FiniteType ℂ T := (Subalgebra.fg_iff_finiteType T).1 hT
  have hmem : ∀ j a, ψ₀ j a ∈ T := fun j a =>
    le_sup_left (α := Subalgebra ℂ RationalClosure)
      ((Finset.le_sup (f := fun j => (ψ₀ j).range) (Finset.mem_univ j)) ⟨a, rfl⟩)
  let φ := fun j => (ψ₀ j).codRestrict T (hmem j)
  let x : T := ⟨algebraMap ℂ[X] RationalClosure X,
    le_sup_right (α := Subalgebra ℂ RationalClosure) ⟨X, aeval_X _⟩⟩
  have hx : ∀ j, φ j (algebraMap ℂ[X] C X) = x := fun j => Subtype.ext ((ψ' j).commutes X)
  set z : T := (Matrix.of fun j i => φ j (f i)).det * ∏ s ∈ S, (x - algebraMap ℂ T s)
  have hz : z ≠ 0 := by
    refine mul_ne_zero (fun h => hdet ?_) (Finset.prod_ne_zero_iff.2 fun s _ h => ?_)
    · have h' := congrArg T.val h
      rw [AlgHom.map_det, map_zero] at h'
      exact h'
    · have h' := congrArg T.val h
      rw [map_sub, map_zero, AlgHom.commutes, sub_eq_zero,
        IsScalarTower.algebraMap_apply ℂ ℂ[X] RationalClosure s] at h'
      change algebraMap ℂ[X] RationalClosure X = _ at h'
      rw [IsScalarTower.algebraMap_apply ℂ[X] (RatFunc ℂ) RationalClosure,
        IsScalarTower.algebraMap_apply ℂ[X] (RatFunc ℂ) RationalClosure] at h'
      exact Polynomial.X_ne_C s
        (RatFunc.algebraMap_injective ℂ ((algebraMap (RatFunc ℂ) RationalClosure).injective h'))
  obtain ⟨τ, hτ⟩ := exists_algHom_ne_zero (k := ℂ) hz
  rw [map_mul, mul_ne_zero_iff] at hτ
  refine ⟨τ x, fun h => hτ.2 ?_, fun j => τ.comp (φ j), fun j j' h => ?_, fun j => ?_⟩
  · rw [map_prod]
    exact Finset.prod_eq_zero h (by simp)
  · by_contra hne
    refine hτ.1 ?_
    rw [AlgHom.map_det]
    exact Matrix.det_zero_of_row_eq hne (funext fun i => AlgHom.congr_fun h (f i))
  · simp [hx]

/-- A reduced algebra of finite type with at most `n` points over all but finitely many values of
`x` is spanned by `n` elements over `ℂ[x]`, up to a factor in `ℂ[x]`. -/
theorem exists_span_of_point_count {n : ℕ} (S : Finset ℂ)
    (hn : ∀ x₀ ∉ S, ∀ φ : Fin (n + 1) → C →ₐ[ℂ] ℂ, (∀ j, φ j (algebraMap ℂ[X] C X) = x₀) →
      ¬Function.Injective φ) :
    ∃ g : Fin n → C, ∀ f : C, ∃ p : ℂ[X], p ≠ 0 ∧
      p • f ∈ Submodule.span ℂ[X] (Set.range g) := by
  classical
  let Indep := fun m => ∃ g : Fin m → C, ∀ p : Fin m → ℂ[X], ∀ q : ℂ[X], q ≠ 0 →
    q • ∑ i, p i • g i = 0 → p = 0
  have hle : ∀ m, Indep m → m ≤ n := by
    rintro m ⟨g, hg⟩
    by_contra! h
    obtain ⟨x₀, hx₀, φ, hinj, hφ⟩ := exists_points_of_forall_eq_zero hg S
    exact hn x₀ hx₀ (φ ∘ Fin.castLE h) (fun j => hφ _) (hinj.comp (Fin.castLE_injective _))
  have h0 : Indep 0 := ⟨Fin.elim0, fun p _ _ _ => funext fun i => i.elim0⟩
  set m := Nat.findGreatest Indep n
  obtain ⟨g, hg⟩ : Indep m := Nat.findGreatest_spec (P := Indep) (Nat.zero_le n) h0
  have hnot : ¬Indep (m + 1) := fun h =>
    Nat.findGreatest_is_greatest (P := Indep) (Nat.lt_succ_self m) (hle _ h) h
  refine ⟨fun i => if h : (i : ℕ) < m then g ⟨i, h⟩ else 0, fun f => ?_⟩
  have hspan : ∀ i : Fin m, g i ∈ Submodule.span ℂ[X]
      (Set.range fun i : Fin n => if h : (i : ℕ) < m then g ⟨i, h⟩ else 0) := fun i =>
    Submodule.subset_span ⟨i.castLE (Nat.findGreatest_le n),
      dif_pos (show ((i.castLE (Nat.findGreatest_le n) : Fin n) : ℕ) < m from i.2)⟩
  simp only [Indep, not_exists, not_forall] at hnot
  obtain ⟨p, q, hq, hsum, hp⟩ := hnot (Fin.cons f g)
  rw [Fin.sum_univ_succ] at hsum
  simp only [Fin.cons_zero, Fin.cons_succ, smul_add, smul_smul, Finset.smul_sum] at hsum
  by_cases h : p 0 = 0
  · refine absurd (funext (Fin.cases h fun i => congrFun (hg (fun i => p i.succ) q hq ?_) i)) hp
    simpa [h, Finset.smul_sum, smul_smul] using hsum
  · refine ⟨q * p 0, mul_ne_zero hq h, ?_⟩
    rw [eq_neg_of_add_eq_zero_left hsum]
    exact neg_mem (sum_mem fun i _ => Submodule.smul_mem _ _ (hspan i))

end Canon
