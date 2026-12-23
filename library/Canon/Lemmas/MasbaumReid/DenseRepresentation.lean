/-
Finite quotients from a dense projective unitary representation.
-/
import Canon.Lemmas.MasbaumReid.FiniteReduction
import Canon.Lemmas.MasbaumReid.PadicLift
import Canon.Lemmas.MasbaumReid.SpecialLinearCriterion
import Canon.Lemmas.MasbaumReid.UnitaryConjugationSpan
import Mathlib.GroupTheory.Finiteness
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup

/-!
# Quotients `PSL(n, F_q)` of a group with a dense representation

A finitely generated perfect group with a dense homomorphism into the projective unitary group
`U(n)/center`, `n ≥ 2`, maps onto `PSL(n, F_q)` for infinitely many primes `q`.  The finitely many
entries that certify density are reduced modulo `q`.

## Main results

* `MasbaumReid.infinite_setOf_surjective_psl`: the theorem.
-/

noncomputable section

open Matrix Finset ComplexConjugate
open scoped commutatorElement

namespace MasbaumReid

variable {n : ℕ}

/-- A central unitary matrix is scalar. -/
theorem exists_eq_smul_one (hn : 2 ≤ n) {Z : Matrix.unitaryGroup (Fin n) ℂ}
    (hZ : Z ∈ Subgroup.center (Matrix.unitaryGroup (Fin n) ℂ)) :
    ∃ c : ℂ, (Z : CMat n) = c • 1 := by
  have hcomm : ∀ U : Matrix.unitaryGroup (Fin n) ℂ, (U : CMat n) * Z = Z * U := fun U =>
    congrArg Subtype.val (Subgroup.mem_center_iff.1 hZ U)
  let i0 : Fin n := ⟨0, by omega⟩
  refine ⟨(Z : CMat n) i0 i0, Matrix.ext fun a b => ?_⟩
  by_cases hab : a = b
  · subst hab
    rcases eq_or_ne a i0 with rfl | ha
    · simp
    have h := congrFun (congrFun (hcomm ⟨_, rotation_mem ha.symm⟩) i0) a
    have hoff : ∀ x y : Fin n, x ≠ y → (Z : CMat n) x y = 0 := by
      intro x y hxy
      have h := congrFun (congrFun (hcomm (phase x (-1) (by simp))) x) y
      simp [phase, Matrix.diagonal_mul, Matrix.mul_diagonal, hxy.symm] at h
      linear_combination (-1 / 2 : ℂ) * h
    rw [Matrix.mul_apply, Matrix.mul_apply, sum_eq_single a, sum_eq_single i0] at h
    · simp [rotation, ha] at h
      simp
      linear_combination (5 / 4 : ℂ) * h
    · intro c _ hc; rw [hoff _ _ hc.symm, zero_mul]
    · simp
    · intro c _ hc; rw [hoff _ _ hc, mul_zero]
    · simp
  · have h := congrFun (congrFun (hcomm (phase a (-1) (by simp))) a) b
    simp [phase, Matrix.diagonal_mul, Matrix.mul_diagonal, Ne.symm hab] at h
    simp [hab]
    linear_combination (-1 / 2 : ℂ) * h

/-- The classes of finitely many unitary matrices are not dense. -/
theorem infinite_range_of_dense {M : Type*} [Group M] (hn : 2 ≤ n)
    (ρ : M →* Matrix.unitaryGroup (Fin n) ℂ ⧸
      Subgroup.center (Matrix.unitaryGroup (Fin n) ℂ))
    (hd : Dense ((QuotientGroup.mk : Matrix.unitaryGroup (Fin n) ℂ → _) ⁻¹' Set.range ρ)) :
    (Set.range ρ).Infinite := by
  intro hfin
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1]
  let f : Matrix.unitaryGroup (Fin n) ℂ → ℂ := fun U =>
    conjMap U (Matrix.single i0 i1 (1 : ℂ)) i0 i1
  have hf : ∀ U V : Matrix.unitaryGroup (Fin n) ℂ,
      (QuotientGroup.mk U : _ ⧸ Subgroup.center (Matrix.unitaryGroup (Fin n) ℂ)) =
        QuotientGroup.mk V → f U = f V := by
    intro U V h
    have hZ := QuotientGroup.eq.1 h
    have e : V = U * (U⁻¹ * V) := (mul_inv_cancel_left U V).symm
    obtain ⟨c, hc⟩ := exists_eq_smul_one hn hZ
    have hc1 : c * conj c = 1 := by
      have := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.1 (U⁻¹ * V).2) i0) i0
      rw [hc] at this
      rw [mul_comm]
      simpa [star_eq_conjTranspose, Matrix.conjTranspose_smul] using this
    simp only [f, conjMap_apply]
    rw [e, Matrix.UnitaryGroup.mul_val, hc]
    simp [mul_comm c, star_smul]
    rw [show ∀ x : ℂ, conj c * (x * c) = x from fun x => by linear_combination x * hc1]
  have himg : (f '' ((QuotientGroup.mk : Matrix.unitaryGroup (Fin n) ℂ → _) ⁻¹'
      Set.range ρ)).Finite
      := by
    refine (hfin.image fun y => f y.out).subset ?_
    rintro _ ⟨U, hU, rfl⟩
    exact ⟨_, hU, hf _ _ (Quotient.out_eq _)⟩
  have hcont : Continuous f := by
    simp only [f, conjMap_apply]
    exact ((continuous_subtype_val.matrix_mul continuous_const).matrix_mul
      (continuous_star.comp continuous_subtype_val)).matrix_elem i0 i1
  have hsub := hcont.range_subset_closure_image_dense hd
  rw [himg.isClosed.closure_eq] at hsub
  refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ =>
    f (phase i0 (((m : ℂ) + Complex.I) / ((m : ℂ) - Complex.I)) ?_)) ?_
    (fun m => hsub ⟨_, rfl⟩) himg
  · have h1 : (m : ℂ) + Complex.I ≠ 0 := fun h => by simpa using congrArg Complex.im h
    have h2 : (m : ℂ) - Complex.I ≠ 0 := fun h => by simpa using congrArg Complex.im h
    rw [map_div₀, map_add, map_sub, Complex.conj_natCast, Complex.conj_I, ← sub_eq_add_neg,
      sub_neg_eq_add]
    field_simp
  · intro m m' h
    have h2 : ∀ k : ℕ, (k : ℂ) - Complex.I ≠ 0 :=  fun k h => by
      simpa using congrArg Complex.im h
    simp only [f, conjMap_phase_apply, Matrix.single_apply_same, if_pos, if_neg h01.symm,
      mul_one] at h
    rw [div_eq_div_iff (h2 m) (h2 m')] at h
    have := congrArg Complex.im h
    simp at this
    exact_mod_cast show (m : ℝ) = m' by linarith

/-- The unitary matrices with entries in a subring, conjugates included. -/
def entriesSubgroup (R : Subring ℂ) : Subgroup (Matrix.unitaryGroup (Fin n) ℂ) where
  carrier := {U | (∀ i j, (U : CMat n) i j ∈ R) ∧ ∀ i j, conj ((U : CMat n) i j) ∈ R}
  one_mem' := by
    constructor <;> intro i j <;> by_cases h : i = j <;>
      simp [h, R.one_mem, R.zero_mem]
  mul_mem' := fun {U V} hU hV => by
    constructor <;> intro i j <;> simp only [Matrix.UnitaryGroup.mul_val, Matrix.mul_apply, map_sum,
      map_mul]
    · exact sum_mem fun k _ => R.mul_mem (hU.1 i k) (hV.1 k j)
    · exact sum_mem fun k _ => R.mul_mem (hU.2 i k) (hV.2 k j)
  inv_mem' := fun {U} hU => by
    constructor <;> intro i j
    · exact hU.2 j i
    · simpa [Matrix.UnitaryGroup.inv_val, star_eq_conjTranspose] using hU.1 j i

/-- Reduction of such matrices modulo a homomorphism. -/
def reduceHom (R : Subring ℂ) {F : Type*} [CommRing F] (φ : R →+* F) :
    entriesSubgroup (n := n) R →* GL (Fin n) F :=
  MonoidHom.toHomUnits
    { toFun := fun U => Matrix.of fun i j =>
        φ ⟨((U : Matrix.unitaryGroup (Fin n) ℂ) : CMat n) i j, U.2.1 i j⟩
      map_one' := Matrix.ext fun i j => by
        by_cases h : i = j
        · subst h
          simp only [Matrix.of_apply, Matrix.one_apply_eq, OneMemClass.coe_one]
          exact φ.map_one
        · simp only [Matrix.of_apply, Matrix.one_apply_ne h, OneMemClass.coe_one]
          exact φ.map_zero
      map_mul' := fun U V => Matrix.ext fun i j => by
        simp only [Matrix.of_apply, Matrix.mul_apply, ← map_mul, ← map_sum]
        congr 1
        refine Subtype.ext ?_
        rw [AddSubmonoidClass.coe_finsetSum]
        simp [Matrix.mul_apply] }

/-- The value of the reduction. -/
theorem reduceHom_apply {R : Subring ℂ} {F : Type*} [CommRing F] (φ : R →+* F)
    (U : entriesSubgroup (n := n) R) (i j : Fin n) :
    (reduceHom R φ U : Matrix (Fin n) (Fin n) F) i j =
      φ ⟨((U : Matrix.unitaryGroup (Fin n) ℂ) : CMat n) i j, U.2.1 i j⟩ := rfl

/-- Reduction keeps scalars. -/
theorem reduceHom_mem_center {R : Subring ℂ} {F : Type*} [CommRing F] (φ : R →+* F)
    (hn : 2 ≤ n) {Z : entriesSubgroup (n := n) R}
    (hZ : (Z : Matrix.unitaryGroup (Fin n) ℂ) ∈ Subgroup.center _) :
    reduceHom R φ Z ∈ Subgroup.center (GL (Fin n) F) := by
  obtain ⟨c, hc⟩ := exists_eq_smul_one hn hZ
  let i0 : Fin n := ⟨0, by omega⟩
  refine GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.2
    ⟨(reduceHom R φ Z : Matrix (Fin n) (Fin n) F) i0 i0, Matrix.ext fun i j => ?_⟩
  by_cases h : i = j
  · subst h
    rw [Matrix.scalar_apply, Matrix.diagonal_apply_eq, reduceHom_apply, reduceHom_apply]
    congr 1
    exact Subtype.ext (by simp [hc])
  · rw [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ h, reduceHom_apply, ← φ.map_zero]
    congr 1
    exact Subtype.ext (by simp [hc, h])

/-- Matrices which are not proportional have a minor. -/
theorem exists_minor_ne_zero {P Q : CMat n} (hQ : Q ≠ 0) (h : ∀ c : ℂ, P ≠ c • Q) :
    ∃ i j k l, P i j * Q k l - P k l * Q i j ≠ 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨k, l, hkl⟩ : ∃ k l, Q k l ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hQ (Matrix.ext hc)
  refine h (P k l / Q k l) (Matrix.ext fun i j => ?_)
  rw [Matrix.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hkl]
  linear_combination hne i j k l

/-- The finitely many numbers that certify density. -/
theorem exists_certificate {M : Type*} [Group M] (hn : 2 ≤ n)
    (ρ : M →* Matrix.unitaryGroup (Fin n) ℂ ⧸
      Subgroup.center (Matrix.unitaryGroup (Fin n) ℂ))
    (hfg : Group.FG M) (hd : DenseRange ρ) (C : ℕ) :
    ∃ (t : Finset ℂ) (P : M → entriesSubgroup (n := n) (Subring.closure (t : Set ℂ))),
      (n : ℂ)⁻¹ ∈ t ∧
      (∀ x, QuotientGroup.mk (P x : Matrix.unitaryGroup (Fin n) ℂ) = ρ x) ∧
      (∃ T : Finset M, C < T.card ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ∃ i j k l,
        ((P x : Matrix.unitaryGroup (Fin n) ℂ) : CMat n) i j *
          ((P y : Matrix.unitaryGroup (Fin n) ℂ) : CMat n) k l -
        ((P x : Matrix.unitaryGroup (Fin n) ℂ) : CMat n) k l *
          ((P y : Matrix.unitaryGroup (Fin n) ℂ) : CMat n) i j ≠ 0 ∧
        (((P x : Matrix.unitaryGroup (Fin n) ℂ) : CMat n) i j *
          ((P y : Matrix.unitaryGroup (Fin n) ℂ) : CMat n) k l -
        ((P x : Matrix.unitaryGroup (Fin n) ℂ) : CMat n) k l *
          ((P y : Matrix.unitaryGroup (Fin n) ℂ) : CMat n) i j)⁻¹ ∈ t) ∧
      ∀ k l i j : Fin n, ∃ (s : Finset M) (c : M → ℂ), (∀ x ∈ s, c x ∈ t) ∧
        ∀ X : CMat n,
        ∑ x ∈ s, c x • (((P x : Matrix.unitaryGroup (Fin n) ℂ) : CMat n) * X *
          star ((P x : Matrix.unitaryGroup (Fin n) ℂ) : CMat n)) =
            tracelessPart n X k l • tracelessPart n (Matrix.single i j 1) := by
  classical
  obtain ⟨σ, hσ⟩ := hfg.out
  choose u hu using fun x => QuotientGroup.mk_surjective (ρ x)
  let Γ : Subgroup (Matrix.unitaryGroup (Fin n) ℂ) := Subgroup.closure (u '' σ)
  have hΓ : ρ.range ≤ Γ.map (QuotientGroup.mk' _) := by
    rw [MonoidHom.range_eq_map, ← hσ, MonoidHom.map_closure, MonoidHom.map_closure,
      Set.image_image]
    exact Subgroup.closure_mono (by rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hx, hu x⟩)
  choose P hPΓ hP using fun x => hΓ ⟨x, rfl⟩
  -- a dense set of lifts and the witnesses
  set S := (QuotientGroup.mk : Matrix.unitaryGroup (Fin n) ℂ → _) ⁻¹' Set.range ρ with hS
  have hdense : Dense S := hd.preimage QuotientGroup.isOpenQuotientMap_mk.isOpenMap
  obtain ⟨Y, hY, hYc⟩ := (infinite_range_of_dense hn ρ hdense).exists_subset_card_eq (C + 1)
  choose pre hpre using fun y : Y => hY y.2
  let T : Finset M := univ.image pre
  have hinj : Function.Injective pre := fun a b h =>
    Subtype.ext ((hpre a).symm.trans ((congrArg ρ h).trans (hpre b)))
  have hTρ : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ρ x ≠ ρ y := by
    intro x hx y hy hxy h
    obtain ⟨a, -, rfl⟩ := mem_image.1 hx
    obtain ⟨b, -, rfl⟩ := mem_image.1 hy
    exact hxy (congrArg pre (Subtype.ext ((hpre a).symm.trans (h.trans (hpre b)))))
  have hminor : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ∃ i j k l,
      (P x : CMat n) i j * (P y : CMat n) k l - (P x : CMat n) k l * (P y : CMat n) i j ≠ 0 := by
    intro x hx y hy hxy
    refine exists_minor_ne_zero (fun h0 => ?_) fun c hc => hTρ x hx y hy hxy ?_
    · have := Matrix.mem_unitaryGroup_iff.1 (P y).2
      rw [h0, zero_mul] at this
      have := congrFun (congrFun this ⟨0, by omega⟩) ⟨0, by omega⟩
      simp at this
    · rw [← hP, ← hP, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq,
        Subgroup.mem_center_iff]
      intro U
      refine Subtype.ext ?_
      have : (((P x)⁻¹ * P y : Matrix.unitaryGroup (Fin n) ℂ) : CMat n) = conj c • 1 := by
        rw [Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.inv_val, hc, star_smul,
          smul_mul_assoc, Matrix.mem_unitaryGroup_iff'.1 (P y).2]
        rfl
      simp only [Matrix.UnitaryGroup.mul_val] at this ⊢
      rw [this]
      simp
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  choose! mi mj mk ml hm using hminor
  choose cf hcf hcfeq using fun p : (Fin n × Fin n) × (Fin n × Fin n) =>
    exists_sum_conj_eq hn hdense p.1.1 p.1.2 p.2.1 p.2.2
  choose! back hback using fun (U : Matrix.unitaryGroup (Fin n) ℂ) (hU : U ∈ S) =>
    (Set.mem_preimage.1 hU : _ ∈ Set.range ρ)
  let coef : (Fin n × Fin n) × (Fin n × Fin n) → M → ℂ := fun p x =>
    ∑ U ∈ (cf p).support.filter (fun U => back U = x), cf p U
  -- the ring
  let t : Finset ℂ := insert (n : ℂ)⁻¹
    ((σ.biUnion fun g => univ.biUnion fun p : Fin n × Fin n =>
      {(u g : CMat n) p.1 p.2, conj ((u g : CMat n) p.1 p.2)}) ∪
    (T ×ˢ T).image (fun a => ((P a.1 : CMat n) (mi a.1 a.2) (mj a.1 a.2) *
      (P a.2 : CMat n) (mk a.1 a.2) (ml a.1 a.2) - (P a.1 : CMat n) (mk a.1 a.2) (ml a.1 a.2) *
        (P a.2 : CMat n) (mi a.1 a.2) (mj a.1 a.2))⁻¹) ∪
    univ.biUnion fun p => ((cf p).support.image back).image (coef p))
  have hentries : Γ ≤ entriesSubgroup (Subring.closure (t : Set ℂ)) := by
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨g, hg, rfl⟩
    constructor <;> intro i j <;> refine Subring.subset_closure ?_ <;>
      simp only [t, coe_insert, coe_union, coe_biUnion, mem_coe, coe_univ, Set.mem_insert_iff,
        Set.mem_union, Set.mem_iUnion] <;>
      refine Or.inr (Or.inl (Or.inl ⟨g, hg, (i, j), trivial, ?_⟩)) <;> simp
  refine ⟨t, fun x => ⟨P x, hentries (hPΓ x)⟩, mem_insert_self _ _, hP,
    ⟨T, ?_, ?_⟩, ?_⟩
  · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_coe, hYc]
    omega
  · intro x hx y hy hxy
    refine ⟨_, _, _, _, hm x hx y hy hxy, mem_insert_of_mem
      (mem_union_left _ (mem_union_right _ ?_))⟩
    exact mem_image.2 ⟨(x, y), mem_product.2 ⟨hx, hy⟩, rfl⟩
  · intro k l i j
    refine ⟨(cf ((k, l), (i, j))).support.image back, coef ((k, l), (i, j)), fun x hx =>
      mem_insert_of_mem (mem_union_right _ (mem_biUnion.2 ⟨_, mem_univ _,
        mem_image_of_mem _ hx⟩)), fun X => ?_⟩
    rw [← hcfeq ((k, l), (i, j)) X, ← sum_fiberwise_of_maps_to
      (g := back) (t := (cf ((k, l), (i, j))).support.image back) fun U hU => mem_image_of_mem _ hU]
    refine sum_congr rfl fun x _ => ?_
    simp only [coef, sum_smul]
    refine sum_congr rfl fun U hU => ?_
    congr 1
    obtain ⟨hUs, rfl⟩ := mem_filter.1 hU
    have hb : (QuotientGroup.mk (P (back U)) : _ ⧸ Subgroup.center _) = QuotientGroup.mk U :=
      (hP _).trans (hback U (hcf _ hUs))
    obtain ⟨c, hc⟩ := exists_eq_smul_one hn (QuotientGroup.eq.1 hb)
    have hc1 := Matrix.mem_unitaryGroup_iff.1 ((P (back U))⁻¹ * U).2
    rw [show (U : CMat n) = (P (back U) : CMat n) * (((P (back U))⁻¹ * U :
      Matrix.unitaryGroup (Fin n) ℂ) : CMat n) by
        rw [← Matrix.UnitaryGroup.mul_val, mul_inv_cancel_left], hc, star_mul]
    rw [hc] at hc1
    calc (P (back U) : CMat n) * X * star (P (back U) : CMat n) =
          (P (back U) : CMat n) * X * ((c • 1 : CMat n) * star (c • 1 : CMat n)) *
            star (P (back U) : CMat n) := by rw [hc1, mul_one]
      _ = _ := by simp [smul_smul, mul_assoc, star_smul]

/-- **Quotients from density.** -/
theorem infinite_setOf_surjective_psl {M : Type*} [Group M] (hn : 2 ≤ n)
    (ρ : M →* Matrix.unitaryGroup (Fin n) ℂ ⧸
      Subgroup.center (Matrix.unitaryGroup (Fin n) ℂ))
    (hperf : commutator M = ⊤) (hfg : Group.FG M) (hd : DenseRange ρ) :
    {q : ℕ | q.Prime ∧ ∃ f : M →* Matrix.ProjectiveSpecialLinearGroup (Fin n) (ZMod q),
      Function.Surjective f}.Infinite := by
  classical
  obtain ⟨C, hC⟩ := exists_specialLinear_criterion n hn
  obtain ⟨t, P, hnt, hP, ⟨T, hTC, hT⟩, hspan⟩ := exists_certificate hn ρ hfg hd C
  refine ((infinite_setOf_nonempty_ringHom_zmod t).sdiff (Set.finite_Iic C)).mono ?_
  rintro q ⟨⟨hqp, ⟨φ⟩⟩, hqC⟩
  have : Fact q.Prime := ⟨hqp⟩
  refine ⟨hqp, ?_⟩
  let R := Subring.closure (t : Set ℂ)
  let red := reduceHom (n := n) R φ
  let Z := Subgroup.center (GL (Fin n) (ZMod q))
  -- the projective representation modulo q
  have hPmul : ∀ x y, (QuotientGroup.mk (red (P (x * y))) : GL (Fin n) (ZMod q) ⧸ Z) =
      QuotientGroup.mk (red (P x)) * QuotientGroup.mk (red (P y)) := fun x y => by
    rw [← QuotientGroup.mk_mul, ← map_mul, QuotientGroup.eq, ← map_inv, ← map_mul]
    refine reduceHom_mem_center φ hn (QuotientGroup.eq.1 ?_)
    rw [Subgroup.coe_mul, QuotientGroup.mk_mul, hP, hP, hP, map_mul]
  let ψ : M →* GL (Fin n) (ZMod q) ⧸ Z :=
    MonoidHom.mk' (fun x => QuotientGroup.mk (red (P x))) hPmul
  -- it lands in the special linear group
  have hSL : ∀ x, ∃ g : SpecialLinearGroup (Fin n) (ZMod q),
      (QuotientGroup.mk (SpecialLinearGroup.toGL g) : _ ⧸ Z) = ψ x := by
    intro x
    have hle : ψ.range ≤ (SpecialLinearGroup.toGL.range).map (QuotientGroup.mk' Z) := by
      rw [MonoidHom.range_eq_map, ← hperf, commutator_def, Subgroup.map_commutator]
      refine (Subgroup.commutator_mono le_top le_top).trans ?_
      rw [← Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective Z),
        ← Subgroup.map_commutator]
      refine Subgroup.map_mono ?_
      rw [Subgroup.commutator_le]
      intro a _ b _
      refine ⟨⟨((⁅a, b⁆ : GL (Fin n) (ZMod q)) : Matrix (Fin n) (Fin n) (ZMod q)), ?_⟩,
        Units.ext rfl⟩
      have := map_commutatorElement (GeneralLinearGroup.det (n := Fin n) (R := ZMod q)) a b
      rw [commutatorElement_eq_one_iff_commute.2
        (Commute.all (GeneralLinearGroup.det a) (GeneralLinearGroup.det b))] at this
      exact congrArg Units.val this
    obtain ⟨_, ⟨g, rfl⟩, hg⟩ := hle ⟨x, rfl⟩
    exact ⟨g, hg⟩
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  choose lift hlift using hSL
  have hinjGL : ∀ g h : SpecialLinearGroup (Fin n) (ZMod q),
      (QuotientGroup.mk (SpecialLinearGroup.toGL g) : _ ⧸ Z) =
        QuotientGroup.mk (SpecialLinearGroup.toGL h) →
      (QuotientGroup.mk g : _ ⧸ Subgroup.center (SpecialLinearGroup (Fin n) (ZMod q))) =
        QuotientGroup.mk h := fun g h hgh => by
    rw [QuotientGroup.eq] at hgh ⊢
    rwa [← map_inv, ← map_mul, SpecialLinearGroup.toGL_mem_center_iff] at hgh
  let f : M →* Matrix.ProjectiveSpecialLinearGroup (Fin n) (ZMod q) :=
    MonoidHom.mk' (fun x => QuotientGroup.mk (lift x)) fun x y => by
      refine hinjGL _ (lift x * lift y) ?_
      rw [hlift, map_mul, map_mul, QuotientGroup.mk_mul, hlift, hlift]
  refine ⟨f, ?_⟩
  let G : Subgroup (SpecialLinearGroup (Fin n) (ZMod q)) := f.range.comap (QuotientGroup.mk' _)
  have hGmem : ∀ x, lift x ∈ G := fun x => ⟨x, rfl⟩
  have hscal : ∀ x, ∃ z : ZMod q, z ≠ 0 ∧ (red (P x) : Matrix (Fin n) (Fin n) (ZMod q)) =
      z • (lift x : Matrix (Fin n) (Fin n) (ZMod q)) := fun x => by
    obtain ⟨z, hz⟩ := GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.1
      (QuotientGroup.eq.1 (hlift x))
    have e : (red (P x) : Matrix (Fin n) (Fin n) (ZMod q)) =
        (lift x : Matrix (Fin n) (Fin n) (ZMod q)) * Matrix.scalar (Fin n) z := by
      rw [hz]
      exact congrArg Units.val
        (mul_inv_cancel_left (SpecialLinearGroup.toGL (lift x)) (red (P x))).symm
    refine ⟨z, fun h0 => (red (P x)).ne_zero ?_, ?_⟩
    · rw [e, h0, map_zero, mul_zero]
    · rw [e, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, mul_smul_comm, mul_one]
  -- the reduced identities
  let ψ' : Matrix (Fin n) (Fin n) R →+* CMat n := R.subtype.mapMatrix
  have hψ' : Function.Injective ψ' := fun A B h => Matrix.ext fun a b =>
    Subtype.ext (congrFun (congrFun h a) b)
  have hconj : ∀ x, ∃ A B : Matrix (Fin n) (Fin n) R,
      ψ' A = ((P x : Matrix.unitaryGroup (Fin n) ℂ) : CMat n) ∧
      ψ' B = star ((P x : Matrix.unitaryGroup (Fin n) ℂ) : CMat n) ∧
      ∀ X : Matrix (Fin n) (Fin n) (ZMod q), φ.mapMatrix A * X * φ.mapMatrix B =
        (lift x : Matrix (Fin n) (Fin n) (ZMod q)) * X *
          ((lift x)⁻¹ : SpecialLinearGroup (Fin n) (ZMod q)) := fun x => by
    refine ⟨Matrix.of fun a b => ⟨_, (P x).2.1 a b⟩,
      Matrix.of fun a b => ⟨_, (P x)⁻¹.2.1 a b⟩,
      rfl, rfl, fun X => ?_⟩
    change (red (P x) : Matrix (Fin n) (Fin n) (ZMod q)) * X *
      (red (P x)⁻¹ : Matrix (Fin n) (Fin n) (ZMod q)) = _
    obtain ⟨z, hz0, hz⟩ := hscal x
    have hinv : (red (P x)⁻¹ : Matrix (Fin n) (Fin n) (ZMod q)) = z⁻¹ •
        (((lift x)⁻¹ : SpecialLinearGroup (Fin n) (ZMod q)) :
          Matrix (Fin n) (Fin n) (ZMod q)) := by
      rw [map_inv, Units.inv_eq_of_mul_eq_one_right]
      rw [hz, smul_mul_smul_comm, mul_inv_cancel₀ hz0, one_smul, ← SpecialLinearGroup.coe_mul,
        mul_inv_cancel, SpecialLinearGroup.coe_one]
    rw [hinv, hz, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul, mul_comm,
      mul_inv_cancel₀ hz0, one_smul]
  choose A B hA hB hAB using hconj
  have hG : G = ⊤ := by
    refine hC q (by simpa using hqC) G (fun hdvd => exists_injective_complex_of_coprime hdvd
      (SpecialLinearGroup.toGL.comp G.subtype)
      (SpecialLinearGroup.toGL_injective.comp G.subtype_injective)) ?_ ?_
    · intro X hXtr hX Y hY
      set W := Submodule.span (ZMod q) {Z |
        ∃ g ∈ G, Z = (g : Matrix (Fin n) (Fin n) (ZMod q)) * X *
        ((g⁻¹ : SpecialLinearGroup (Fin n) (ZMod q)) : Matrix (Fin n) (Fin n) (ZMod q))}
      obtain ⟨k, l, hkl⟩ : ∃ k l, X k l ≠ 0 := by
        by_contra hc
        push Not at hc
        exact hX (Matrix.ext hc)
      let d : R := ⟨_, Subring.subset_closure (mem_coe.2 hnt)⟩
      have key : ∀ i j, X k l • (Matrix.single i j (1 : ZMod q) -
          φ d • (if i = j then 1 else 0) • (1 : Matrix (Fin n) (Fin n) (ZMod q))) ∈ W := by
        intro i j
        obtain ⟨s, c, hc, hid⟩ := hspan k l i j
        let X₀ : Matrix (Fin n) (Fin n) R := X.map fun a => ((a.val : ℕ) : R)
        let E : Matrix (Fin n) (Fin n) R :=
          Matrix.single i j 1 - d • (if i = j then (1 : R) else 0) • 1
        let cR : M → R := fun x => if h : c x ∈ R then ⟨c x, h⟩ else 0
        have hR : ∑ x ∈ s, cR x • (A x * X₀ * B x) =
            (X₀ k l - d * X₀.trace * (if k = l then 1 else 0)) • E := by
          refine hψ' ?_
          have hsm : ∀ (r : R) (Q : Matrix (Fin n) (Fin n) R), ψ' (r • Q) =
              (r : ℂ) • ψ' Q :=
            fun r Q => Matrix.ext fun a b => rfl
          rw [map_sum, hsm]
          simp only [hsm, map_mul, hA, hB]
          convert hid (ψ' X₀) using 1
          · refine sum_congr rfl fun x hx => ?_
            rw [show (cR x : ℂ) = c x by
              simp only [cR]; rw [dif_pos (show c x ∈ R from
                Subring.subset_closure (mem_coe.2 (hc x hx)))]]
          · congr 1
            · simp [tracelessPart, ψ', d, Matrix.trace, Matrix.one_apply]
              split_ifs <;> simp
            · ext a b
              by_cases hij : i = j <;>
                simp [tracelessPart, ψ', E, d, hij, Matrix.single_apply, Matrix.one_apply] <;>
                split_ifs <;> simp
        have hX₀ : φ.mapMatrix X₀ = X := Matrix.ext fun a b => by simp [X₀]
        have h := congrArg φ.mapMatrix hR
        have hsm : ∀ (r : R) (Q : Matrix (Fin n) (Fin n) R),
            φ.mapMatrix (r • Q) = φ r • φ.mapMatrix Q :=
          fun r Q => Matrix.ext fun a b => φ.map_mul _ _
        simp only [map_sum, hsm, map_mul, map_sub, hX₀] at h
        have htr : φ X₀.trace = 0 := by
          rw [← hXtr, ← hX₀, RingHom.mapMatrix_apply]
          simp [Matrix.trace, map_sum]
        rw [htr, mul_zero, zero_mul, sub_zero, show φ (X₀ k l) = X k l from
          congrFun (congrFun hX₀ k) l] at h
        have hE : φ.mapMatrix E = Matrix.single i j (1 : ZMod q) -
            φ d • (if i = j then 1 else 0) • (1 : Matrix (Fin n) (Fin n) (ZMod q)) := by
          ext a b
          by_cases hij : i = j <;>
            simp [E, hij, Matrix.single_apply, Matrix.one_apply, apply_ite φ, Matrix.map_apply]
        rw [← hE, ← h]
        exact sum_mem fun x _ => Submodule.smul_mem _ _
          (Submodule.subset_span ⟨_, hGmem x, hAB x X⟩)
      have hsum : ∑ i, ∑ j, Y i j • (Matrix.single i j (1 : ZMod q) -
          φ d • (if i = j then 1 else 0) • (1 : Matrix (Fin n) (Fin n) (ZMod q))) = Y := by
        simp only [smul_sub, sum_sub_distrib, Matrix.smul_single, smul_eq_mul, mul_one,
          ← Matrix.matrix_eq_sum_single]
        rw [show ∑ i, ∑ j, Y i j • φ d • (if i = j then 1 else 0) •
            (1 : Matrix (Fin n) (Fin n) (ZMod q)) = (φ d * Y.trace) • 1 by
          simp [Matrix.trace, smul_smul, mul_comm]; rw [← sum_smul, ← sum_mul],
          hY, mul_zero, zero_smul,
          sub_zero]
      rw [← hsum]
      refine sum_mem fun i _ => sum_mem fun j _ => Submodule.smul_mem _ _ ?_
      have := Submodule.smul_mem W (X k l)⁻¹ (key i j)
      rwa [smul_smul, inv_mul_cancel₀ hkl, one_smul] at this
    · refine ⟨T.image fun x => (⟨lift x, hGmem x⟩ : G), ?_, ?_⟩
      · rw [card_image_of_injOn]
        · exact hTC
        intro x hx y hy hxy
        by_contra hne
        obtain ⟨i, j, k, l, hm0, hmt⟩ := hT x hx y hy hne
        obtain ⟨a, -, ha⟩ := hscal x
        obtain ⟨b, -, hb⟩ := hscal y
        have h1 : φ (⟨_, Subring.subset_closure (mem_coe.2 hmt)⟩ *
            (⟨_, (P x).2.1 i j⟩ * ⟨_, (P y).2.1 k l⟩ -
              ⟨_, (P x).2.1 k l⟩ * ⟨_, (P y).2.1 i j⟩)) =
              1 := (congrArg φ (Subtype.ext (inv_mul_cancel₀ hm0))).trans φ.map_one
        replace h1 : φ ⟨_, Subring.subset_closure (mem_coe.2 hmt)⟩ *
            ((red (P x) : Matrix (Fin n) (Fin n) (ZMod q)) i j *
              (red (P y) : Matrix (Fin n) (Fin n) (ZMod q)) k l -
            (red (P x) : Matrix (Fin n) (Fin n) (ZMod q)) k l *
              (red (P y) : Matrix (Fin n) (Fin n) (ZMod q)) i j) = 1 := by
          simp only [red, reduceHom_apply, ← map_mul, ← map_sub]
          exact h1
        simp only [Subtype.mk.injEq] at hxy
        simp only [ha, hb, hxy,
          Matrix.smul_apply, smul_eq_mul] at h1
        exact one_ne_zero (h1.symm.trans (by ring))
      · simp only [mem_image, forall_exists_index, and_imp]
        rintro _ x hx rfl _ y hy rfl c hc
        by_contra hne
        obtain ⟨i, j, k, l, hm0, hmt⟩ := hT x hx y hy (fun h => hne (by rw [h]))
        obtain ⟨a, -, ha⟩ := hscal x
        obtain ⟨b, -, hb⟩ := hscal y
        have h1 : φ (⟨_, Subring.subset_closure (mem_coe.2 hmt)⟩ *
            (⟨_, (P x).2.1 i j⟩ * ⟨_, (P y).2.1 k l⟩ -
              ⟨_, (P x).2.1 k l⟩ * ⟨_, (P y).2.1 i j⟩)) =
              1 := (congrArg φ (Subtype.ext (inv_mul_cancel₀ hm0))).trans φ.map_one
        replace h1 : φ ⟨_, Subring.subset_closure (mem_coe.2 hmt)⟩ *
            ((red (P x) : Matrix (Fin n) (Fin n) (ZMod q)) i j *
              (red (P y) : Matrix (Fin n) (Fin n) (ZMod q)) k l -
            (red (P x) : Matrix (Fin n) (Fin n) (ZMod q)) k l *
              (red (P y) : Matrix (Fin n) (Fin n) (ZMod q)) i j) = 1 := by
          simp only [red, reduceHom_apply, ← map_mul, ← map_sub]
          exact h1
        have hc' : (lift x : Matrix (Fin n) (Fin n) (ZMod q)) =
            c • (lift y : Matrix (Fin n) (Fin n) (ZMod q)) := hc
        simp only [ha, hb, hc',
          Matrix.smul_apply, smul_eq_mul] at h1
        exact one_ne_zero (h1.symm.trans (by ring))
  intro y
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
  have : g ∈ G := hG ▸ Subgroup.mem_top g
  exact this

end MasbaumReid
