/-
Finiteness of the part of degree zero of a graded algebra, tested on formal arcs.
-/
import Canon.Lemmas.MainEquivalence.Separated.FiniteOfArcs
import Mathlib.Data.Finsupp.PWO
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# The part of degree zero of a graded algebra

An algebra of finite type that is graded by a finitely generated free abelian group has a part of
degree zero of finite type, and every point of this part over a field extends to the algebra.  So
formal arcs in the algebra detect whether the part of degree zero is finite.

In geometric terms a torus acts on an affine scheme, and the part of degree zero consists of the
functions on the quotient.

## Main results

* `GradedAlgebra.finiteType_gradeZero`
* `GradedAlgebra.exists_ringHom_extends`
* `MainEquivalence.finite_gradeZero_of_arcs`
-/

universe u

open DirectSum
open scoped PowerSeries LaurentSeries

namespace GradedAlgebra

/-- Positive and negative parts of a sum of integers. -/
private theorem toNat_add_exists (n m : ℤ) : ∃ c : ℕ, n.toNat + m.toNat = (n + m).toNat + c ∧
    (-n).toNat + (-m).toNat = (-(n + m)).toNat + c :=
  ⟨n.toNat + m.toNat - (n + m).toNat, by omega, by omega⟩

variable {B C Λ : Type*} [CommRing B] [CommRing C] [Algebra B C] [AddCommGroup Λ] [DecidableEq Λ]
  (𝒜 : Λ → Submodule B C) [GradedAlgebra 𝒜]

/-- The part of degree zero of a graded algebra of finite type is of finite type. -/
theorem finiteType_gradeZero [Algebra.FiniteType B C] :
    Algebra.FiniteType B (SetLike.GradeZero.subalgebra 𝒜) := by
  classical
  obtain ⟨t, ht⟩ := Algebra.FiniteType.out (R := B) (A := C)
  let ι := Σ x : t, (decompose 𝒜 (x : C)).support
  let x (i : ι) : C := decompose 𝒜 (i.1 : C) i.2
  let d (i : ι) : Λ := i.2
  let deg : (ι →₀ ℕ) →+ Λ := Finsupp.liftAddHom fun i => (smulAddHom ℕ Λ).flip (d i)
  let mon (m : ι →₀ ℕ) : C := m.prod fun i n => x i ^ n
  have hmon (m : ι →₀ ℕ) : mon m ∈ 𝒜 (deg m) :=
    SetLike.prod_pow_mem_graded 𝒜 d x m fun i _ => (decompose 𝒜 (i.1 : C) i.2).2
  obtain ⟨F, hF⟩ := AddSubmonoid.fg_of_subtractive (P := AddMonoidHom.mker deg) fun m hm n hmn => by
    rw [AddMonoidHom.mem_mker] at hm hmn ⊢
    rwa [map_add, hm, zero_add] at hmn
  let S := Algebra.adjoin B (mon '' F)
  have hS (m : ι →₀ ℕ) (hm : m ∈ AddSubmonoid.closure (F : Set (ι →₀ ℕ))) : mon m ∈ S := by
    induction hm using AddSubmonoid.closure_induction with
    | mem m hm => exact Algebra.subset_adjoin ⟨m, hm, rfl⟩
    | zero => simp [mon]
    | add m n _ _ hm hn =>
      have h : mon (m + n) = mon m * mon n :=
        Finsupp.prod_add_index' (fun i => pow_zero (x i)) fun i => pow_add (x i)
      exact h ▸ S.mul_mem hm hn
  have hproj (p : MvPolynomial ι B) : (decompose 𝒜 (MvPolynomial.aeval x p) 0 : C) ∈ S := by
    induction p using MvPolynomial.induction_on' with
    | monomial m b =>
      rw [MvPolynomial.aeval_monomial, ← Algebra.smul_def, decompose_smul]
      refine S.smul_mem ?_ b
      by_cases h : deg m = 0
      · rw [decompose_of_mem_same 𝒜 (h ▸ hmon m)]
        exact hS m (hF ▸ h)
      · exact decompose_of_mem_ne 𝒜 (hmon m) h ▸ S.zero_mem
    | add p q hp hq =>
      rw [map_add, decompose_add]
      exact S.add_mem hp hq
  refine (Subalgebra.fg_iff_finiteType _).1 (Subalgebra.fg_def.2 ⟨_, F.finite_toSet.image mon,
    le_antisymm (Algebra.adjoin_le ?_) fun c hc => ?_⟩)
  · rintro _ ⟨m, hm, rfl⟩
    have h : m ∈ AddMonoidHom.mker deg := hF ▸ AddSubmonoid.subset_closure hm
    have h' := hmon m
    rwa [h] at h'
  · obtain ⟨p, hp⟩ : c ∈ (MvPolynomial.aeval x : MvPolynomial ι B →ₐ[B] C).range := by
      have hc' : c ∈ Algebra.adjoin B (t : Set C) := ht ▸ Algebra.mem_top
      refine Algebra.adjoin_le (fun y hy => ?_) hc'
      rw [← sum_support_decompose 𝒜 y]
      exact sum_mem fun n hn => ⟨MvPolynomial.X ⟨⟨y, hy⟩, n, hn⟩, MvPolynomial.aeval_X x _⟩
    have h := hproj p
    rwa [show MvPolynomial.aeval x p = c from hp, decompose_of_mem_same 𝒜 hc] at h

/-- **Points of the part of degree zero over a field extend** to a graded algebra. -/
theorem exists_ringHom_extends [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {L : Type*} [Field L]
    (φ : C →+ L) (h₁ : φ 1 = 1) (hmul : ∀ a ∈ 𝒜 0, ∀ b ∈ 𝒜 0, φ (a * b) = φ a * φ b) :
    ∃ g : C →+* L, ∀ c ∈ 𝒜 0, g c = φ c := by
  classical
  -- the degrees of the elements that do not vanish
  let H₀ : AddSubgroup Λ :=
    { carrier := {l | ∃ u ∈ 𝒜 l, ∃ v ∈ 𝒜 (-l), φ (u * v) ≠ 0}
      zero_mem' := ⟨1, SetLike.GradedOne.one_mem, 1, by simpa using SetLike.GradedOne.one_mem,
        by simp [h₁]⟩
      add_mem' := by
        rintro l m ⟨u, hu, v, hv, h⟩ ⟨u', hu', v', hv', h'⟩
        refine ⟨u * u', SetLike.mul_mem_graded hu hu', v * v', ?_, ?_⟩
        · rw [neg_add]
          exact SetLike.mul_mem_graded hv hv'
        · rw [mul_mul_mul_comm, hmul]
          · exact mul_ne_zero h h'
          · simpa using SetLike.mul_mem_graded hu hv
          · simpa using SetLike.mul_mem_graded hu' hv'
      neg_mem' := by
        rintro l ⟨u, hu, v, hv, h⟩
        exact ⟨v, hv, u, by rwa [neg_neg], by rwa [mul_comm]⟩ }
  let H := AddSubgroup.toIntSubmodule H₀
  let ι := Module.Free.ChooseBasisIndex ℤ H
  let b : Module.Basis ι ℤ H := Module.Free.chooseBasis ℤ H
  choose u hu v hv huv using fun i => (b i).2
  have huv₀ (i : ι) : u i * v i ∈ 𝒜 0 := by simpa using SetLike.mul_mem_graded (hu i) (hv i)
  let w (i : ι) : SetLike.GradeZero.subalgebra 𝒜 := ⟨u i * v i, huv₀ i⟩
  let φ₀ : SetLike.GradeZero.subalgebra 𝒜 →* L :=
    ⟨⟨fun x => φ x, h₁⟩, fun x y => hmul x x.2 y y.2⟩
  let W (n : ι → ℤ) : C := ∏ i, v i ^ (n i).toNat * u i ^ (-n i).toNat
  let a (n : ι → ℤ) : L := ∏ i, φ₀ (w i) ^ (n i).toNat
  have ha (n : ι → ℤ) : a n ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (huv i)
  have hW (l : H) : W (b.repr l) ∈ 𝒜 (-(l : Λ)) := by
    have h := SetLike.prod_mem_graded 𝒜 (F := Finset.univ)
      (fun i => (b.repr l i).toNat • -(b i : Λ) + (-b.repr l i).toNat • (b i : Λ))
      (fun i => v i ^ (b.repr l i).toNat * u i ^ (-b.repr l i).toNat)
      fun i _ => SetLike.mul_mem_graded (SetLike.pow_mem_graded _ (hv i))
        (SetLike.pow_mem_graded _ (hu i))
    convert h using 2
    have h' (n : ℤ) (x : Λ) : n.toNat • -x + (-n).toNat • x = -(n • x) := by
      conv_rhs => rw [← Int.toNat_sub_toNat_neg n, sub_smul, natCast_zsmul, natCast_zsmul]
      rw [smul_neg, neg_sub, neg_add_eq_sub]
    simp only [h', Finset.sum_neg_distrib, neg_inj]
    have hl := congrArg Subtype.val (b.sum_repr l)
    rw [Submodule.coe_sum] at hl
    exact hl.symm
  have hWW (n m : ι → ℤ) : ∃ x : SetLike.GradeZero.subalgebra 𝒜, W n * W m = W (n + m) * x ∧
      a n * a m = a (n + m) * φ₀ x := by
    choose K hK hK' using fun i => toNat_add_exists (n i) (m i)
    refine ⟨∏ i, w i ^ K i, ?_, ?_⟩
    · have h : ((∏ i, w i ^ K i : SetLike.GradeZero.subalgebra 𝒜) : C) =
          ∏ i, (u i * v i) ^ K i := by simp [w]
      rw [h, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [mul_mul_mul_comm, ← pow_add, ← pow_add, hK, hK', pow_add, pow_add, mul_pow,
        mul_comm (u i ^ K i), mul_mul_mul_comm]
      rfl
    · rw [map_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← pow_add, hK, pow_add, map_pow]
      rfl
  let f (l : Λ) : 𝒜 l →+ L :=
    if h : l ∈ H then
      { toFun := fun c => φ (c * W (b.repr ⟨l, h⟩)) / a (b.repr ⟨l, h⟩)
        map_zero' := by simp
        map_add' := fun c d => by simp [add_mul, add_div] }
    else 0
  have hf (l : H) (c : 𝒜 l) : f l c = φ (c * W (b.repr l)) / a (b.repr l) := by
    simp [f]
  have hf' (l : Λ) (hl : l ∉ H) (c : 𝒜 l) : f l c = 0 := by
    simp [f, hl]
  have hf0 (c : 𝒜 0) : f 0 c = φ c := by
    refine (hf 0 c).trans ?_
    simp [W, a]
  have hone : f 0 (GradedMonoid.GOne.one (A := fun l => 𝒜 l)) = 1 := (hf0 _).trans h₁
  have hfmul {l m : Λ} (c : 𝒜 l) (d : 𝒜 m) :
      f (l + m) (GradedMonoid.GMul.mul (A := fun l => 𝒜 l) c d) = f l c * f m d := by
    by_cases hl : l ∈ H
    · by_cases hm : m ∈ H
      · obtain ⟨x, hx, hx'⟩ := hWW (b.repr ⟨l, hl⟩) (b.repr ⟨m, hm⟩)
        have h := hf (⟨l, hl⟩ + ⟨m, hm⟩) (GradedMonoid.GMul.mul (A := fun l => 𝒜 l) c d)
        refine h.trans ?_
        have hc : (c * W (b.repr ⟨l, hl⟩) : C) ∈ 𝒜 0 := by
          simpa using SetLike.mul_mem_graded c.2 (hW ⟨l, hl⟩)
        have hd : (d * W (b.repr ⟨m, hm⟩) : C) ∈ 𝒜 0 := by
          simpa using SetLike.mul_mem_graded d.2 (hW ⟨m, hm⟩)
        rw [hf ⟨l, hl⟩ c, hf ⟨m, hm⟩ d, div_mul_div_comm, hx', ← hmul _ hc _ hd, mul_mul_mul_comm,
          hx, ← mul_assoc]
        have hr : ⇑(b.repr (⟨l, hl⟩ + ⟨m, hm⟩)) = b.repr ⟨l, hl⟩ + b.repr ⟨m, hm⟩ := by
          rw [map_add, Finsupp.coe_add]
        have hx0 : φ₀ x ≠ 0 := right_ne_zero_of_mul (hx' ▸ mul_ne_zero (ha _) (ha _))
        have hcd : (c * d * W (b.repr (⟨l, hl⟩ + ⟨m, hm⟩)) : C) ∈ 𝒜 0 := by
          simpa using SetLike.mul_mem_graded (SetLike.mul_mem_graded c.2 d.2)
            (hW (⟨l, hl⟩ + ⟨m, hm⟩))
        rw [← hr, hmul _ hcd _ x.2]
        exact (mul_div_mul_right _ _ hx0).symm
      · rw [hf' m hm, mul_zero, hf' _ fun h => hm ((H.add_mem_iff_right hl).1 h)]
    · rw [hf' l hl, zero_mul]
      by_cases h : l + m ∈ H
      · rw [hf ⟨_, h⟩]
        have h0 := not_not.1 fun h' => hl ⟨c, c.2, d * W (b.repr ⟨_, h⟩), by
          simpa using SetLike.mul_mem_graded d.2 (hW ⟨_, h⟩), h'⟩
        rw [← mul_assoc] at h0
        exact div_eq_zero_iff.2 (.inl h0)
      · exact hf' _ h _
  let g := (DirectSum.toSemiring f hone hfmul).comp (decomposeRingEquiv 𝒜).toRingHom
  refine ⟨g, fun c hc => ?_⟩
  have h : decomposeRingEquiv 𝒜 c = DirectSum.of (fun i => 𝒜 i) 0 ⟨c, hc⟩ := decompose_of_mem 𝒜 hc
  change DirectSum.toSemiring f hone hfmul (decomposeRingEquiv 𝒜 c) = _
  rw [h, DirectSum.toSemiring_of]
  exact hf0 ⟨c, hc⟩

end GradedAlgebra

namespace MainEquivalence

variable (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] {B C : Type u} [CommRing B]
  [CommRing C] [Algebra K B] [Algebra K C] [Algebra B C] [IsScalarTower K B C]
  [Algebra.FiniteType K B] [Algebra.FiniteType B C] {Λ : Type*} [AddCommGroup Λ] [DecidableEq Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (𝒜 : Λ → Submodule B C) [GradedAlgebra 𝒜]

/-- **Formal arcs detect finiteness of the part of degree zero** of a graded algebra of finite
type. -/
theorem finite_gradeZero_of_arcs
    (h : ∀ (f : B →ₐ[K] K⟦X⟧) (g : C →ₐ[K] K⸨X⸩),
      (∀ b, g (algebraMap B C b) = algebraMap K⟦X⟧ K⸨X⸩ (f b)) →
        ∀ c ∈ 𝒜 0, g c ∈ Set.range (algebraMap K⟦X⟧ K⸨X⸩)) :
    Module.Finite B (SetLike.GradeZero.subalgebra 𝒜) := by
  have := GradedAlgebra.finiteType_gradeZero 𝒜
  refine finite_of_arcs K fun f g hfg c => ?_
  let π : C →+ SetLike.GradeZero.subalgebra 𝒜 :=
    { toFun := fun c => decompose 𝒜 c 0
      map_zero' := by rw [decompose_zero]; rfl
      map_add' := fun c d => by rw [decompose_add]; rfl }
  have hπ (c : C) (hc : c ∈ 𝒜 0) : π c = ⟨c, hc⟩ := Subtype.ext (decompose_of_mem_same 𝒜 hc)
  obtain ⟨G, hG⟩ := GradedAlgebra.exists_ringHom_extends 𝒜 ((g : _ →+ K⸨X⸩).comp π)
    ((congrArg g (hπ 1 SetLike.GradedOne.one_mem)).trans (map_one g)) fun a ha b hb => by
      have hab : a * b ∈ 𝒜 0 := by simpa using SetLike.mul_mem_graded ha hb
      refine (congrArg g (hπ _ hab)).trans ((map_mul g ⟨a, ha⟩ ⟨b, hb⟩).trans ?_)
      exact congrArg₂ (fun x y => g x * g y) (hπ a ha).symm (hπ b hb).symm
  have hG' (c : SetLike.GradeZero.subalgebra 𝒜) : G c = g c :=
    (hG c c.2).trans (congrArg g (hπ c c.2))
  let G' : C →ₐ[K] K⸨X⸩ :=
    { G with commutes' := fun r => (hG' (algebraMap K _ r)).trans (g.commutes r) }
  exact (hG' c).symm ▸ h f G' (fun b => (hG' (algebraMap B _ b)).trans (hfg b)) c c.2

end MainEquivalence
