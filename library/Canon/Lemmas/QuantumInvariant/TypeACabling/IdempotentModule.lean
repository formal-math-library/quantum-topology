/-
The idempotents of Aiston and Morton project the tensor powers of the vector module onto simple
highest weight modules.
-/
import Canon.Lemmas.QuantumInvariant.ClassicalLimit
import Canon.Lemmas.QuantumInvariant.TorusKnot.Decomposition
import Canon.Lemmas.QuantumInvariant.TorusKnot.TensorPowerRep
import Canon.Lemmas.QuantumInvariant.TypeACabling.VectorCharacter
import Canon.Lemmas.RootSystem.TypeASchur
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# The idempotent of a diagram on the tensor power of the vector module

Let `μ` have `m` cells and at most `n + 1` rows, and let `y` be the class of the element of Aiston
and Morton.  The operator `Z` of `α⁻¹ y` is an idempotent that commutes with the quantum group.
Its trace on every weight space is the coefficient of the Schur polynomial of `μ`, which is the
Weyl character of the weight `λ` of `μ`; as Weyl characters are independent, the singular vectors
in the range of `Z` form one line, of weight `λ`.  By complete reducibility the range is the
simple module of highest weight `λ`.

## Main results

* `QuantumInvariant.exists_simple_of_singularVectors`: a module with one singular line is simple.
* `QuantumInvariant.exists_idempotentModule`: the range of the idempotent.
-/

open Finset

namespace QuantumInvariant

open IsLinkValue QuantumGroup CartanDatum

section Retract

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {K : Type*} [Field K]
  {s : Kˣ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K}

/-- In a module with one line of singular weight vectors every non-zero vector generates. -/
theorem exists_mulVec_eq_of_singular_line (h2 : (2 : K) ≠ 0) (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) (hW : ⨆ μ, weightVectors C s ρ μ = ⊤)
    {z₀ : ι → K} (hline : ∀ μ z, IsWeightVector C s ρ μ z → IsSingular C s ρ z →
      ∃ r : K, z = r • z₀)
    {y : ι → K} (hy : y ≠ 0) (t : ι → K) : ∃ u, (ρ u).mulVec y = t := by
  obtain ⟨e, he⟩ : ∃ e : (ι → K) ≃ₗ[K] RepModule (columnRep ρ), e = RepModule.of (columnRep ρ) :=
    ⟨_, rfl⟩
  have hact : ∀ u (z : ι → K), u • e z = e ((ρ u).mulVec z) := fun u z => by
    rw [he, RepModule.smul_of, columnRep_apply]
  set R := Uq K (s ^ C.index) (RootDatum.rootLattice C)
  have hss := isSemisimpleModule_repModule_columnRep ρ h2 hC hq
  let P : Submodule R (RepModule (columnRep ρ)) := Submodule.span R {e y}
  obtain ⟨Q, hPQ⟩ := exists_isCompl P
  -- a submodule that contains the singular line is the whole module
  have htop : ∀ N : Submodule R (RepModule (columnRep ρ)), e z₀ ∈ N → ∀ z, e z ∈ N := by
    intro N hN z
    have h : (N.restrictScalars K).comap e.toLinearMap = ⊤ := by
      refine eq_top_of_forall_isSingular_mem h2 hC hq hW (fun u x hx => ?_) fun μ z hz hs => ?_
      · rw [Submodule.mem_comap, LinearEquiv.coe_toLinearMap, ← hact]
        exact N.smul_mem u hx
      · obtain ⟨r, rfl⟩ := hline μ z hz hs
        rw [Submodule.mem_comap, LinearEquiv.coe_toLinearMap, map_smul]
        exact (N.restrictScalars K).smul_mem r hN
    exact Submodule.mem_comap.1 (h ▸ Submodule.mem_top : z ∈ (N.restrictScalars K).comap
      e.toLinearMap)
  -- the two components of a singular vector are singular
  have hz₀P : e z₀ ∈ P := by
    by_contra hnot
    have hall : ∀ μ z, IsWeightVector C s ρ μ z → IsSingular C s ρ z → e z ∈ Q := by
      intro μ z hz hs
      have hzmem : e z ∈ P ⊔ Q := hPQ.sup_eq_top ▸ Submodule.mem_top
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hzmem
      obtain ⟨a', rfl⟩ := e.surjective a
      obtain ⟨b', rfl⟩ := e.surjective b
      have huniq : ∀ (u : R) (r : K), (ρ u).mulVec z = r • z → (ρ u).mulVec a' = r • a' := by
        intro u r hur
        have h1 : e ((ρ u).mulVec a' - r • a') = e (r • b' - (ρ u).mulVec b') := by
          have h := congrArg e hur
          rw [map_smul, ← hact, ← hab, smul_add, hact, hact, smul_add] at h
          rw [map_sub, map_sub, map_smul, map_smul, sub_eq_sub_iff_add_eq_add, h, add_comm]
        have h2 : e ((ρ u).mulVec a' - r • a') ∈ P ⊓ Q := by
          refine Submodule.mem_inf.2 ⟨?_, h1 ▸ ?_⟩
          · rw [map_sub, map_smul, ← hact]
            exact (P.restrictScalars K).sub_mem (P.smul_mem u ha)
              ((P.restrictScalars K).smul_mem r ha)
          · rw [map_sub, map_smul, ← hact]
            exact (Q.restrictScalars K).sub_mem ((Q.restrictScalars K).smul_mem r hb)
              (Q.smul_mem u hb)
        rw [hPQ.inf_eq_bot, Submodule.mem_bot, LinearEquiv.map_eq_zero_iff, sub_eq_zero] at h2
        exact h2
      obtain ⟨r, hr⟩ := hline μ a' (fun i => huniq _ _ (hz i))
        fun i => by simpa using huniq _ 0 ((hs i).trans (zero_smul K z).symm)
      have hr0 : r = 0 := by
        by_contra hne
        refine hnot ?_
        have h := (P.restrictScalars K).smul_mem r⁻¹ ha
        rwa [← map_smul, hr, smul_smul, inv_mul_cancel₀ hne, one_smul] at h
      rw [hr, hr0, zero_smul, map_zero, zero_add] at hab
      exact hab ▸ hb
    have hQ : (Q.restrictScalars K).comap e.toLinearMap = ⊤ :=
      eq_top_of_forall_isSingular_mem h2 hC hq hW (fun u x hx => by
        rw [Submodule.mem_comap, LinearEquiv.coe_toLinearMap, ← hact]
        exact Q.smul_mem u hx) fun μ z hz hs => hall μ z hz hs
    have hyQ : e y ∈ Q := Submodule.mem_comap.1 (hQ ▸ Submodule.mem_top :
      y ∈ (Q.restrictScalars K).comap e.toLinearMap)
    have h0 : e y ∈ P ⊓ Q := ⟨Submodule.mem_span_singleton_self _, hyQ⟩
    rw [hPQ.inf_eq_bot, Submodule.mem_bot, LinearEquiv.map_eq_zero_iff] at h0
    exact hy h0
  obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.1 (htop P hz₀P t)
  exact ⟨u, e.injective ((hact u y).symm.trans hu)⟩

/-- **A module with one singular line is simple**, for a summand cut out by an idempotent `Z` that
commutes with the action. -/
theorem exists_simple_of_singularVectors (h2 : (2 : K) ≠ 0) (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) (hW : ⨆ μ, weightVectors C s ρ μ = ⊤)
    {Z : Matrix ι ι K} (hZZ : Z * Z = Z) (hZ : ∀ u, Commute Z (ρ u)) {lam : I → ℤ} {z₀ : ι → K}
    (hz₀ : z₀ ≠ 0) (hz₀Z : Z.mulVec z₀ = z₀) (hz₀w : IsWeightVector C s ρ lam z₀)
    (hz₀s : IsSingular C s ρ z₀)
    (hline : ∀ μ z, IsWeightVector C s ρ μ z → IsSingular C s ρ z → Z.mulVec z = z →
      ∃ r : K, z = r • z₀) :
    ∃ (d : ℕ) (ρ' : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K]
        Matrix (Fin d) (Fin d) K) (A : Matrix ι (Fin d) K) (B : Matrix (Fin d) ι K),
      IsHighestWeightSum C s ρ' (fun _ => lam) ∧ B * A = 1 ∧ A * B = Z ∧
      ∀ u, ρ u * A = A * ρ' u ∧ B * ρ u = ρ' u * B := by
  classical
  let R : Submodule K (ι → K) := LinearMap.range (Matrix.toLin' Z)
  let b := Module.finBasis K R
  have hR : ∀ v : R, Z.mulVec (v : ι → K) = v := by
    rintro ⟨v, w, rfl⟩
    show Z.mulVec (Matrix.toLin' Z w) = Matrix.toLin' Z w
    rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, hZZ]
  let A : Matrix ι (Fin (Module.finrank K R)) K :=
    LinearMap.toMatrix' (R.subtype ∘ₗ b.equivFun.symm.toLinearMap)
  let B : Matrix (Fin (Module.finrank K R)) ι K :=
    LinearMap.toMatrix' (b.equivFun.toLinearMap ∘ₗ (Matrix.toLin' Z).rangeRestrict)
  have hA : ∀ x, A.mulVec x = ((b.equivFun.symm x : R) : ι → K) := fun x => by
    rw [LinearMap.toMatrix'_mulVec]
    rfl
  have hB : ∀ v, B.mulVec v = b.equivFun ((Matrix.toLin' Z).rangeRestrict v) := fun v => by
    rw [LinearMap.toMatrix'_mulVec]
    rfl
  have hBA : B * A = 1 := matrix_ext_of_mulVec fun x => by
    rw [← Matrix.mulVec_mulVec, hA, hB, Matrix.one_mulVec]
    refine (congrArg b.equivFun ?_).trans (b.equivFun.apply_symm_apply x)
    exact Subtype.ext ((Matrix.toLin'_apply _ _).trans (hR _))
  have hAB : A * B = Z := matrix_ext_of_mulVec fun v => by
    rw [← Matrix.mulVec_mulVec, hB, hA, LinearEquiv.symm_apply_apply]
    rfl
  have hZA : Z * A = A := by rw [← hAB, Matrix.mul_assoc, hBA, Matrix.mul_one]
  have hBZ : B * Z = B := by rw [← hAB, ← Matrix.mul_assoc, hBA, Matrix.one_mul]
  let ρ' : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K]
      Matrix (Fin (Module.finrank K R)) (Fin (Module.finrank K R)) K :=
    AlgHom.ofLinearMap
      { toFun := fun u => B * ρ u * A
        map_add' := fun u v => by rw [map_add, Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun r u => by
          rw [map_smul, Matrix.mul_smul, Matrix.smul_mul]
          rfl }
      (by show B * ρ 1 * A = 1; rw [map_one, Matrix.mul_one, hBA])
      (fun u v => by
        show B * ρ (u * v) * A = B * ρ u * A * (B * ρ v * A)
        calc B * ρ (u * v) * A = B * ρ u * (ρ v * (Z * A)) := by
              rw [hZA, map_mul]; simp only [Matrix.mul_assoc]
          _ = B * ρ u * (Z * (ρ v * A)) := by
              rw [← Matrix.mul_assoc (ρ v), ← (hZ v).eq]; simp only [Matrix.mul_assoc]
          _ = _ := by rw [← hAB]; simp only [Matrix.mul_assoc])
  have hρ' : ∀ u, ρ' u = B * ρ u * A := fun _ => rfl
  have hint : ∀ u, ρ u * A = A * ρ' u ∧ B * ρ u = ρ' u * B := fun u => by
    constructor
    · rw [hρ', ← Matrix.mul_assoc, ← Matrix.mul_assoc, hAB, (hZ u).eq, Matrix.mul_assoc _ Z, hZA]
    · rw [hρ', Matrix.mul_assoc, hAB, Matrix.mul_assoc, ← (hZ u).eq, ← Matrix.mul_assoc, hBZ]
  have hAinj : ∀ p q, A.mulVec p = A.mulVec q → p = q := fun p q h => by
    have h' := congrArg B.mulVec h
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec,
      Matrix.one_mulVec] at h'
  have hAact : ∀ u p, (ρ u).mulVec (A.mulVec p) = A.mulVec ((ρ' u).mulVec p) := fun u p => by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, (hint u).1]
  have hBact : ∀ u v, (ρ' u).mulVec (B.mulVec v) = B.mulVec ((ρ u).mulVec v) := fun u v => by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, (hint u).2]
  have hW' : ⨆ μ, weightVectors C s ρ' μ = ⊤ := by
    rw [eq_top_iff]
    intro p _
    have hp : A.mulVec p ∈ ⨆ μ, weightVectors C s ρ μ := hW ▸ Submodule.mem_top
    have key : ∀ v ∈ ⨆ μ, weightVectors C s ρ μ,
        B.mulVec v ∈ ⨆ μ, weightVectors C s ρ' μ := by
      intro v hv
      induction hv using Submodule.iSup_induction' with
      | mem μ v hv =>
        exact Submodule.mem_iSup_of_mem μ fun i => by
          rw [hBact, hv i, Matrix.mulVec_smul]
      | zero => rw [Matrix.mulVec_zero]; exact Submodule.zero_mem _
      | add v w _ _ hv hw => rw [Matrix.mulVec_add]; exact Submodule.add_mem _ hv hw
    have h := key _ hp
    rwa [Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec] at h
  have hline' : ∀ μ p, IsWeightVector C s ρ' μ p → IsSingular C s ρ' p →
      ∃ r : K, p = r • B.mulVec z₀ := by
    intro μ p hp hs
    obtain ⟨r, hr⟩ := hline μ (A.mulVec p) (fun i => by rw [hAact, hp i, Matrix.mulVec_smul])
      (fun i => by rw [hAact, hs i, Matrix.mulVec_zero]) (by rw [Matrix.mulVec_mulVec, hZA])
    refine ⟨r, ?_⟩
    rw [← Matrix.mulVec_smul, ← hr, Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec]
  refine ⟨_, ρ', A, B, ⟨fun u a b h => absurd rfl h, fun _ => ⟨⟨B.mulVec z₀, fun h => hz₀ ?_,
    fun b h => absurd rfl h, fun i => by rw [hBact, hz₀w i, Matrix.mulVec_smul],
    fun i => by rw [hBact, hz₀s i, Matrix.mulVec_zero]⟩,
    fun y hy _ t _ => exists_mulVec_eq_of_singular_line h2 hC hq hW' hline' hy t⟩⟩,
    hBA, hAB, hint⟩
  rw [← hz₀Z, ← hAB, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]

/-- For an idempotent that commutes with the action, the traces on the singular vectors are the
dimensions of the spaces of singular vectors that it fixes. -/
theorem singularTrace_eq_finrank {Z : Matrix ι ι K} (hZZ : Z * Z = Z)
    (hZ : ∀ u, Commute Z (ρ u)) (μ : I → ℤ) :
    singularTrace C s ρ μ Z = (Module.finrank K ↥(singularVectors C s ρ μ ⊓
      LinearMap.range (Matrix.toLin' Z)) : K) := by
  have h : ∀ x ∈ singularVectors C s ρ μ, Matrix.toLin' Z x ∈ singularVectors C s ρ μ :=
    fun x hx => by rw [Matrix.toLin'_apply]; exact mulVec_mem_singularVectors hZ hx
  rw [singularTrace_eq_trace_restrict h]
  have hp : LinearMap.IsProj
      ((singularVectors C s ρ μ ⊓ LinearMap.range (Matrix.toLin' Z)).comap
        (singularVectors C s ρ μ).subtype) ((Matrix.toLin' Z).restrict h) := by
    constructor
    · exact fun x => Submodule.mem_comap.2 ⟨h x x.2, x.1, rfl⟩
    · intro x hx
      obtain ⟨-, w, hw⟩ := Submodule.mem_comap.1 hx
      refine Subtype.ext ?_
      show Matrix.toLin' Z (x : ι → K) = x
      rw [show (x : ι → K) = Matrix.toLin' Z w from hw.symm, ← LinearMap.comp_apply,
        ← Matrix.toLin'_mul, hZZ]
  have : ∀ T : Submodule K ↥(singularVectors C s ρ μ), Module.Free K T :=
    fun T => Module.Free.of_divisionRing K T
  rw [hp.trace, (Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq]

end Retract

section Vector

variable {K : Type*} [Field K] {n : ℕ} (t : Kˣ)
  (ρ : Uq K (t ^ (typeA n).index) (RootDatum.rootLattice (typeA n)) →ₐ[K]
    Matrix (Fin (n + 1)) (Fin (n + 1)) K)

/-- The weight of a basis word of the tensor power of the vector module. -/
def wordWeight {m : ℕ} (g : Fin m → Fin (n + 1)) : Fin n → ℤ :=
  ∑ j, typeAWeight n (Pi.single (g j) 1)

/-- A basis word is a vector of its weight. -/
theorem isWeightVector_word
    (hK : ∀ i, ρ (Uq.K K _ _ (Finsupp.single i 1)) = Matrix.diagonal fun j =>
      (((t ^ (typeA n).index) ^
        (if j = i.castSucc then (1 : ℤ) else if j = i.succ then -1 else 0) : Kˣ) : K))
    {m : ℕ} (g : Fin m → Fin (n + 1)) :
    IsWeightVector (typeA n) t (tensorPowRep (typeA n) t ρ m) (wordWeight g) (Pi.single g 1) := by
  intro i
  have hd : ((typeA n).d i : ℤ) = 1 := rfl
  rw [tensorPowRep_K, hd, one_mul, hK]
  funext f
  rw [Matrix.mulVec_single_one, Matrix.col_apply, powOp_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hfg : f = g
  · subst hfg
    rw [Pi.single_eq_same, mul_one]
    simp only [Matrix.diagonal_apply_eq, ← Units.coe_prod]
    rw [prod_zpow_eq_zpow_sum]
    congr 2
    simp only [wordWeight, Finset.sum_apply, typeAWeight_apply, Pi.single_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hne : (i.castSucc : Fin (n + 1)) ≠ i.succ := (Fin.castSucc_lt_succ (i := i)).ne
    rcases eq_or_ne (f j) i.castSucc with h1 | h1
    · simp [h1, hne.symm]
    · rcases eq_or_ne (f j) i.succ with h2 | h2
      · simp [h2, hne, hne.symm]
      · simp [h1, h1.symm, h2, h2.symm]
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 hfg
    rw [Pi.single_eq_of_ne hfg, mul_zero]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (Matrix.diagonal_apply_ne _ hj)

/-- The tensor power is the sum of its weight spaces, the basis words being weight vectors. -/
theorem iSup_weightVectors_word
    (hK : ∀ i, ρ (Uq.K K _ _ (Finsupp.single i 1)) = Matrix.diagonal fun j =>
      (((t ^ (typeA n).index) ^
        (if j = i.castSucc then (1 : ℤ) else if j = i.succ then -1 else 0) : Kˣ) : K))
    (m : ℕ) : ⨆ ν, weightVectors (typeA n) t (tensorPowRep (typeA n) t ρ m) ν = ⊤ := by
  rw [eq_top_iff, ← (Pi.basisFun K (Fin m → Fin (n + 1))).span_eq, Submodule.span_le]
  rintro _ ⟨g, rfl⟩
  rw [Pi.basisFun_apply]
  exact Submodule.mem_iSup_of_mem _ (isWeightVector_word t ρ hK g)

/-- The trace on a weight space is the sum of the diagonal entries at the words of that weight. -/
theorem trace_weightProj_mul_word
    (hK : ∀ i, ρ (Uq.K K _ _ (Finsupp.single i 1)) = Matrix.diagonal fun j =>
      (((t ^ (typeA n).index) ^
        (if j = i.castSucc then (1 : ℤ) else if j = i.succ then -1 else 0) : Kˣ) : K))
    (hq : ∀ k : ℕ, k ≠ 0 → (t ^ (typeA n).index) ^ k ≠ 1) {m : ℕ}
    (M : Matrix (Fin m → Fin (n + 1)) (Fin m → Fin (n + 1)) K) (ν : Fin n → ℤ) :
    Matrix.trace (weightProj (typeA n) t (tensorPowRep (typeA n) t ρ m) ν * M) =
      ∑ g, if wordWeight g = ν then M g g else 0 := by
  have hW := iSup_weightVectors_word t ρ hK m
  refine Finset.sum_congr rfl fun g _ => ?_
  have hrow : ∀ f, weightProj (typeA n) t (tensorPowRep (typeA n) t ρ m) ν g f =
      if f = g ∧ wordWeight g = ν then 1 else 0 := fun f => by
    have hv : (weightProj (typeA n) t (tensorPowRep (typeA n) t ρ m) ν).mulVec (Pi.single f 1) g =
        (if wordWeight f = ν then (Pi.single f 1 : (Fin m → Fin (n + 1)) → K) else 0) g := by
      split_ifs with hν
      · rw [weightProj_mulVec_of_mem hq hW (hν ▸ isWeightVector_word t ρ hK f)]
      · rw [weightProj_mulVec_of_mem_of_ne hq hW (isWeightVector_word t ρ hK f) hν]
    rw [Matrix.mulVec_single_one, Matrix.col_apply] at hv
    rw [hv]
    split_ifs <;> simp_all [Pi.single_apply, eq_comm]
  rw [Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_eq_single g fun f hf => by
    rw [hrow, if_neg fun h => hf h.1, zero_mul], hrow]
  by_cases hg : wordWeight g = ν
  · rw [if_pos ⟨rfl, hg⟩, one_mul, if_pos hg]
  · rw [if_neg fun h => hg h.2, zero_mul, if_neg hg]

variable (ht : Transcendental ℤ (t : K))
  (hE : ∀ i, ρ (Uq.E K _ _ i) = Matrix.single i.castSucc i.succ 1)
  (hF : ∀ i, ρ (Uq.F K _ _ i) = Matrix.single i.succ i.castSucc 1)
  (hK : ∀ i, ρ (Uq.K K _ _ (Finsupp.single i 1)) = Matrix.diagonal fun j =>
    (((t ^ (typeA n).index) ^
      (if j = i.castSucc then (1 : ℤ) else if j = i.succ then -1 else 0) : Kˣ) : K))

include ht in
/-- A transcendental unit has infinite order. -/
theorem not_isOfFinOrder_of_transcendental : ¬ IsOfFinOrder t := fun h => by
  obtain ⟨k, hk, he⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  refine ht ⟨Polynomial.X ^ k - 1, Polynomial.X_pow_sub_C_ne_zero hk 1, ?_⟩
  rw [map_sub, map_pow, Polynomial.aeval_X, map_one, ← Units.val_pow_eq_pow_val, he,
    Units.val_one, sub_self]

include hE hF hK in
/-- The action of the Hecke algebra commutes with the quantum group. -/
theorem commute_vectorAct (ht0 : ¬ IsOfFinOrder t)
    (hybe : siteOp (n := 3) 0 (vectorCrossing t (n := n)) *
        siteOp (n := 3) 1 (vectorCrossing t) * siteOp (n := 3) 0 (vectorCrossing t) =
      siteOp (n := 3) 1 (vectorCrossing t) * siteOp (n := 3) 0 (vectorCrossing t) *
        siteOp (n := 3) 1 (vectorCrossing t))
    {m : ℕ} (w : HeckeAlgebraB K (((hS t n * hS t n : Kˣ) : K) - 1)
      ((hS t n * hS t n : Kˣ) : K) m)
    (u : Uq K (t ^ (typeA n).index) (RootDatum.rootLattice (typeA n))) :
    Commute (vectorAct t hybe m w) (tensorPowRep (typeA n) t ρ m u) := by
  obtain ⟨hcE, hcF, hcK, -⟩ := isBraiding_vectorCrossing t ρ ht0 hE hF hK
  induction w using HeckeAlgebraB.induction_on with
  | scalar r => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_left r _
  | gen i =>
    rw [vectorAct, heckeAct_T]
    refine Commute.smul_left ?_ _
    refine IsIntertwiner.commute_tensorPowRep ?_ u
    rw [siteOp_eq_pair]
    exact isIntertwiner_pair hcE hcF hcK _ _ rfl
  | add a b ha hb => rw [map_add]; exact ha.add_left hb
  | mul a b ha hb => rw [map_mul]; exact ha.mul_left hb

include ht hE hF hK in
/-- **The idempotent of a diagram projects the tensor power of the vector module onto the simple
module of the highest weight of the diagram.** -/
theorem exists_idempotentModule [CharZero K] (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ n + 1) {m : ℕ}
    (h : μ.cells.card = m) :
    let y := Homfly.braidSkeinClass ((hX t : Kˣ) : K)⁻¹
      (((hS t n : Kˣ) : K) - ((hS t n : Kˣ) : K)⁻¹) m (Homfly.aistonMortonAt (hX t) (hS t n) μ h)
    ∃ α : K, α ≠ 0 ∧ y * y = α • y ∧
      ∃ (d : ℕ) (ρμ : Uq K (t ^ (typeA n).index) (RootDatum.rootLattice (typeA n)) →ₐ[K]
          Matrix (Fin d) (Fin d) K) (A : Matrix (Fin m → Fin (n + 1)) (Fin d) K)
        (B : Matrix (Fin d) (Fin m → Fin (n + 1)) K),
        0 < d ∧ IsHighestWeightSum (typeA n) t ρμ
          (fun _ i => (μ.rowLen i : ℤ) - (μ.rowLen (i + 1) : ℤ)) ∧
        B * A = 1 ∧
        A * B = α⁻¹ • (skeinOp (vectorCrossing t) (isUnit_det_vectorCrossing t)
          (vectorCrossing_yangBaxter t ρ (not_isOfFinOrder_of_transcendental t ht) hE hF hK)
          (vectorCrossing_skein t) m y).unop ∧
        ∀ u, tensorPowRep (typeA n) t ρ m u * A = A * ρμ u ∧
          B * tensorPowRep (typeA n) t ρ m u = ρμ u * B := by
  classical
  intro y
  have ht0 := not_isOfFinOrder_of_transcendental t ht
  have hybe := vectorCrossing_yangBaxter t ρ ht0 hE hF hK
  have hq : ∀ k : ℕ, k ≠ 0 → (t ^ (typeA n).index) ^ k ≠ 1 :=
    fun k hk => pow_index_pow_ne_one (typeA n) t (isFiniteType_typeA n) ht0 k hk
  have hs : Transcendental ℤ ((hS t n : Kˣ) : K) := by
    rw [hS, Units.val_pow_eq_pow_val]
    exact ht.pow (Nat.succ_pos n)
  obtain ⟨hadm, -⟩ := Homfly.admissible_and_injective_eval₂ hs
  obtain ⟨P, α, E, hP, hα, -, hEE, he, htr⟩ := Homfly.exists_quasiIdempotent (hX t) (hS t n)
    (z := ((hS t n : Kˣ) : K) - (((hS t n)⁻¹ : Kˣ) : K)) rfl hs hadm μ h
  -- the class in the two forms of the parameters
  have hyy : y * y = α • y := by
    have key : ∀ (a z : K), a = (((hX t)⁻¹ : Kˣ) : K) →
        z = ((hS t n : Kˣ) : K) - (((hS t n)⁻¹ : Kˣ) : K) →
        Homfly.braidSkeinClass a z m (Homfly.aistonMortonAt (hX t) (hS t n) μ h) *
            Homfly.braidSkeinClass a z m (Homfly.aistonMortonAt (hX t) (hS t n) μ h) =
          α • Homfly.braidSkeinClass a z m (Homfly.aistonMortonAt (hX t) (hS t n) μ h) := by
      rintro a z rfl rfl
      rw [← he, ← map_mul, ← HeckeAlgebraB.rev_mul, hEE, map_smul, map_smul]
    exact key _ _ (Units.val_inv_eq_inv_val _).symm (by rw [Units.val_inv_eq_inv_val])
  refine ⟨α, hα, hyy, ?_⟩
  have hop : (skeinOp (vectorCrossing t) (isUnit_det_vectorCrossing t) hybe
      (vectorCrossing_skein t) m y).unop = vectorAct t hybe m E := by
    rw [vectorAct, heckeAct_eq, he, ← skeinOp_skeinClass]
  rw [hop, ← map_smul]
  set Z := vectorAct t hybe m (α⁻¹ • E) with hZdef
  have hZZ : Z * Z = Z := by
    rw [hZdef, ← map_mul, smul_mul_smul_comm, hEE, smul_smul]
    congr 2
    field_simp
  have hZc : ∀ u, Commute Z (tensorPowRep (typeA n) t ρ m u) :=
    fun u => commute_vectorAct t ρ hE hF hK ht0 hybe _ u
  have hW := iSup_weightVectors_word t ρ hK m
  let lam : Fin n → ℤ := fun i => (μ.rowLen i : ℤ) - (μ.rowLen (i + 1) : ℤ)
  have hlam : lam = typeAWeight n fun i => ((μ.rowSeq (n + 1) i : ℕ) : ℤ) :=
    funext fun i => rfl
  have hdom : (typeA n).IsDominant lam := fun i => by
    have := μ.rowLen_anti i (i + 1) (Nat.le_succ _)
    simp only [lam]
    omega
  -- the trace on a weight space is a coefficient of the Weyl character
  let cast : AddMonoidAlgebra ℤ (Fin n → ℤ) →+* AddMonoidAlgebra K (Fin n → ℤ) :=
    AddMonoidAlgebra.mapRingHom _ (Int.castRingHom K)
  have htraceZ : ∀ ν, Matrix.trace (weightProj (typeA n) t (tensorPowRep (typeA n) t ρ m) ν * Z) =
      (((typeA n).weylCharacter lam).coeff ν : K) := by
    intro ν
    let e : Fin (n + 1) → AddMonoidAlgebra K (Fin n → ℤ) :=
      fun j => AddMonoidAlgebra.single (typeAWeight n (Pi.single j 1)) 1
    have hfam := isTraceFamily_vectorWeightTrace t hybe e
    have h1 : vectorWeightTrace t hybe e m (α⁻¹ • E) = cast ((typeA n).weylCharacter lam) := by
      rw [map_smul, htr _ (hfam.map_mul_comm m), smul_smul, inv_mul_cancel₀ hα, one_smul,
        vectorWeightTrace_matUnit t hybe e hadm P (hP.symm ▸ hμ : P.shape.colLen 0 ≤ n + 1), hP,
        hlam, weylCharacter_typeAWeight_eq_jtDet (μ.antitone_rowSeq _), JacobiTrudi.map_jtDet]
      congr 1
      funext k
      rw [JacobiTrudi.map_completeHom]
      congr 1
      funext j
      simp [cast, e, typeAExp]
    have h2 := congrArg (fun a : AddMonoidAlgebra K (Fin n → ℤ) => a.coeff ν) h1
    have hprod : ∀ g : Fin m → Fin (n + 1), ∏ j, e (g j) =
        AddMonoidAlgebra.single (wordWeight g) 1 := fun g => by
      rw [wordWeight]
      induction (Finset.univ : Finset (Fin m)) using Finset.induction with
      | empty => simp [AddMonoidAlgebra.one_def]
      | insert j S hj ih =>
        rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, AddMonoidAlgebra.single_mul_single,
          one_mul]
    simp only [wordWeightTrace_apply, hprod, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
      AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at h2
    have hcast : (cast ((typeA n).weylCharacter lam)).coeff ν =
        (((typeA n).weylCharacter lam).coeff ν : K) := by
      simp [cast]
    rw [← hcast, ← h2, trace_weightProj_mul_word t ρ hK hq, hZdef]
  -- the singular vectors fixed by `Z`
  obtain ⟨S, hSdom, hSbot, hSsum⟩ := exists_trace_weightProj_mul
    (ρ := tensorPowRep (typeA n) t ρ m) two_ne_zero (isFiniteType_typeA n) hq hW
  let V : (Fin n → ℤ) → Submodule K ((Fin m → Fin (n + 1)) → K) := fun ν =>
    singularVectors (typeA n) t (tensorPowRep (typeA n) t ρ m) ν ⊓
      LinearMap.range (Matrix.toLin' Z)
  let r : (Fin n → ℤ) → ℕ := fun ν => Module.finrank K ↥(V ν)
  let T := insert lam S
  have hrT : ∀ ν, r ν = if ν = lam then 1 else 0 := by
    have hchar : ∑ ν ∈ T, ((r ν : ℤ) - if ν = lam then 1 else 0) •
        (typeA n).weylCharacter ν = 0 := by
      ext η
      simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_smul,
        Finsupp.smul_apply, smul_eq_mul, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, sub_mul,
        Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', T,
        Finset.mem_insert_self, if_true]
      have h0 := (htraceZ η).symm.trans (hSsum Z hZc η)
      have h1 : (∑ ν ∈ S, singularTrace (typeA n) t (tensorPowRep (typeA n) t ρ m) ν Z *
          (((typeA n).weylCharacter ν).coeff η : K)) =
          ∑ ν ∈ insert lam S, singularTrace (typeA n) t (tensorPowRep (typeA n) t ρ m) ν Z *
            (((typeA n).weylCharacter ν).coeff η : K) := by
        refine Finset.sum_subset (Finset.subset_insert _ _) fun ν _ hν => ?_
        rw [singularTrace, hSbot ν hν, traceOn_bot, zero_mul]
      rw [h1] at h0
      simp only [singularTrace_eq_finrank hZZ hZc] at h0
      rw [sub_eq_zero]
      exact_mod_cast h0.symm
    intro ν
    by_cases hν : ν ∈ T
    · have h := (isFiniteType_typeA n).eq_zero_of_sum_smul_weylCharacter_eq_zero T
        (fun z hz => by
          rcases Finset.mem_insert.1 hz with hzl | hzS
          · rw [hzl]; exact hdom
          · exact hSdom z hzS) _ hchar hν
      rw [sub_eq_zero] at h
      split_ifs at h ⊢ with h'
      · exact_mod_cast h
      · exact_mod_cast h
    · rw [if_neg fun e : ν = lam => hν (by rw [e]; exact Finset.mem_insert_self _ _)]
      have : V ν = ⊥ := by
        simp only [V]
        rw [hSbot ν fun e => hν (Finset.mem_insert_of_mem e), bot_inf_eq]
      show Module.finrank K ↥(V ν) = 0
      rw [this, finrank_bot]
  obtain ⟨⟨z₀, hz₀mem⟩, hz₀ne, hz₀gen⟩ := finrank_eq_one_iff'.1 ((hrT lam).trans (if_pos rfl))
  obtain ⟨hz₀sing, hz₀R⟩ := Submodule.mem_inf.1 hz₀mem
  have hfix : ∀ v ∈ LinearMap.range (Matrix.toLin' Z), Z.mulVec v = v := by
    rintro _ ⟨w, rfl⟩
    rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, hZZ]
  obtain ⟨d, ρμ, A, B, hhw, hBA, hAB, hint⟩ := exists_simple_of_singularVectors
    (ρ := tensorPowRep (typeA n) t ρ m) two_ne_zero (isFiniteType_typeA n) hq hW hZZ hZc
    (lam := lam) (z₀ := z₀) (fun e => hz₀ne (Subtype.ext e)) (hfix _ hz₀R)
    (mem_singularVectors.1 hz₀sing).1 (mem_singularVectors.1 hz₀sing).2 (by
      intro ν z hz hs hzZ
      have hzV : z ∈ V ν := Submodule.mem_inf.2
        ⟨mem_singularVectors.2 ⟨hz, hs⟩, z, (Matrix.toLin'_apply _ _).trans hzZ⟩
      by_cases hν : ν = lam
      · subst hν
        obtain ⟨c, hc⟩ := hz₀gen ⟨z, hzV⟩
        exact ⟨c, (congrArg Subtype.val hc).symm⟩
      · have h0 : V ν = ⊥ := Submodule.finrank_eq_zero.1 ((hrT ν).trans (if_neg hν))
        rw [h0, Submodule.mem_bot] at hzV
        exact ⟨0, by rw [hzV, zero_smul]⟩)
  refine ⟨d, ρμ, A, B, Nat.pos_of_ne_zero fun hd => hz₀ne (Subtype.ext ?_), hhw, hBA, hAB, hint⟩
  subst hd
  show z₀ = 0
  rw [← hfix _ hz₀R, ← hAB, Subsingleton.elim B 0, Matrix.mul_zero, Matrix.zero_mulVec]

end Vector

end QuantumInvariant
