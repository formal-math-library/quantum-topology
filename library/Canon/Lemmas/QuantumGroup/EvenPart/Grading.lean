/-
The even part of a quantum group as the part of degree zero of a grading.
-/
import Canon.Lemmas.QuantumGroup.Presentation
import Canon.QuantumGroup.EvenPart
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.LinearAlgebra.FreeModule.ModN

/-!
# The grading of a quantum group by the lattice modulo `2`

The algebra `U_q(𝔤)` has a unique grading by the lattice of the `K μ` modulo `2` in which `K μ` has
the degree of `μ`, `F i` has the degree of the root `α_i`, and `E i` has degree `0`.  The even part
is its part of degree `0`, and the part of degree `μ` is the translate of the even part by `K μ`.

## Main results

* `QuantumGroup.Uq.existsUnique_grading_modN`: there is exactly one such grading.
* `QuantumGroup.Uq.toSubmodule_evenPart_eq`: the even part is the part of degree `0`.
* `QuantumGroup.Uq.mem_grading_modN_iff`: the other parts are translates of the even part.
-/

open AddMonoidAlgebra

namespace QuantumGroup.Uq

variable {I Λ : Type*} [AddCommGroup Λ] {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I}
  {R : LatticeDatum C Λ}

/-- The element `K μ` is even when `μ` is a multiple of `2`. -/
theorem K_mem_evenPart {μ : Λ} (hμ : ModN.mkQ 2 μ = 0) : K k q R μ ∈ evenPart k q R := by
  obtain ⟨ν, rfl⟩ := (Submodule.Quotient.mk_eq_zero _).1 hμ
  refine Algebra.subset_adjoin (Or.inr ⟨ν, ?_⟩)
  change K k q R ν ^ 2 = K k q R (((2 : ℕ) : ℤ) • ν)
  rw [natCast_zsmul, K_nsmul]

/-- Conjugation by `K μ` preserves the even part. -/
theorem K_mul_mul_K_neg_mem_evenPart (μ : Λ) {x : Uq k q R} (hx : x ∈ evenPart k q R) :
    K k q R μ * x * K k q R (-μ) ∈ evenPart k q R := by
  have h {a : k} {x : Uq k q R} (hx : x ∈ evenPart k q R)
      (h : K k q R μ * x = a • (x * K k q R μ)) :
      K k q R μ * x * K k q R (-μ) ∈ evenPart k q R := by
    rw [h, smul_mul_assoc, mul_assoc, K_mul_K_neg, mul_one]
    exact Subalgebra.smul_mem _ hx a
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    refine (?_ : ∃ a : k, K k q R μ * x = a • (x * K k q R μ)).elim fun a =>
      h (Algebra.subset_adjoin hx)
    obtain (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨ν, rfl⟩ := hx
    · exact ⟨_, K_mul_E μ i⟩
    · refine ⟨((q ^ (-R.pairing i μ) : kˣ) : k), ?_⟩
      rw [← mul_assoc, K_mul_F, smul_mul_assoc, mul_assoc, K_comm, ← mul_assoc]
    · refine ⟨1, ?_⟩
      rw [one_smul]
      exact Commute.pow_right (K_comm μ ν) 2
  | algebraMap r => exact h (a := 1) (Subalgebra.algebraMap_mem _ r) (by
      rw [one_smul, Algebra.commutes])
  | add x y _ _ hx hy => simpa only [mul_add, add_mul] using add_mem hx hy
  | mul x y _ _ hx hy =>
    have := mul_mem hx hy
    rwa [mul_assoc (K k q R μ * x), ← mul_assoc _ (K k q R μ * y), ← mul_assoc _ (K k q R μ),
      K_neg_mul_K, one_mul, ← mul_assoc, mul_assoc _ x y] at this

/-- The algebra is the sum of the parts of a family of submodules that is closed under products and
contains the generators. -/
theorem iSup_eq_top_of_gradedMonoid {ι : Type*} [DecidableEq ι] [AddMonoid ι]
    (S : ι → Submodule k (Uq k q R)) [SetLike.GradedMonoid S] (hE : ∀ i, ∃ c, E k q R i ∈ S c)
    (hF : ∀ i, ∃ c, F k q R i ∈ S c) (hK : ∀ μ, ∃ c, K k q R μ ∈ S c) : ⨆ c, S c = ⊤ := by
  have h {x : Uq k q R} : (∃ c, x ∈ S c) → x ∈ (DirectSum.coeAlgHom S).range := fun ⟨c, hx⟩ =>
    ⟨DirectSum.of (fun c => S c) c ⟨x, hx⟩, DirectSum.coeAlgHom_of S c ⟨x, hx⟩⟩
  rw [Submodule.iSup_eq_toSubmodule_range, Algebra.toSubmodule_eq_top, eq_top_iff,
    ← adjoin_generators, Algebra.adjoin_le_iff]
  rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨μ, rfl⟩)
  exacts [h (hE i), h (hF i), h (hK μ)]

/-- A homomorphism from `U_q(𝔤)` to the group algebra over `U_q(𝔤)` of the lattice modulo `2` marks
the generators with their degrees. -/
theorem exists_algHom_single :
    ∃ δ : Uq k q R →ₐ[k] AddMonoidAlgebra (Uq k q R) (ModN Λ 2),
      (∀ i, δ (E k q R i) = single 0 (E k q R i)) ∧
      (∀ i, δ (F k q R i) = single (ModN.mkQ 2 (R.root i)) (F k q R i)) ∧
      ∀ μ, δ (K k q R μ) = single (ModN.mkQ 2 μ) (K k q R μ) := by
  have hS {v : kˣ} {n : ℕ} {x y : Uq k q R} (a b : ModN Λ 2) (h : qSerre k v n x y = 0) :
      qSerre k v n (single a x) (single b y) = 0 := by
    suffices qSerre k v n (single a x) (single b y) = single (n • a + b) (qSerre k v n x y) by
      rw [this, h, single_zero]
    refine (Finset.sum_congr rfl fun l hl => ?_).trans (map_sum (lsingle (R := k) _) _ _).symm
    have hl : n - l + l = n := Nat.sub_add_cancel (Finset.mem_range_succ_iff.1 hl)
    rw [single_pow, single_pow, single_mul_single, single_mul_single, smul_single, lsingle_apply,
      add_right_comm, ← add_nsmul, hl]
  refine ⟨Uq.lift (fun i => single 0 (E k q R i)) (fun i => single _ (F k q R i))
    (fun μ => single _ (K k q R μ)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, fun i => lift_E .., fun i => lift_F ..,
    fun μ => lift_K ..⟩
  · rw [map_zero, K_zero, one_def]
  · intro μ ν
    rw [single_mul_single, K_mul_K, map_add]
  · intro μ i
    rw [single_mul_single, single_mul_single, K_mul_E, smul_single, add_comm]
  · intro μ i
    rw [single_mul_single, single_mul_single, K_mul_F, smul_single, add_comm]
  · intro i
    have h : ModN.mkQ 2 (-R.root i) = ModN.mkQ 2 (R.root i) := by
      rw [map_neg, ZModModule.neg_eq_self]
    rw [single_mul_single, single_mul_single, add_zero, zero_add, h, ← single_sub, ← single_sub,
      E_mul_F_sub, smul_single]
  · intro i j h
    rw [single_mul_single, single_mul_single, E_mul_F_comm h, add_comm]
  · exact fun i j h => hS _ _ (qSerre_E h)
  · exact fun i j h => hS _ _ (qSerre_F h)

variable [DecidableEq (ModN Λ 2)]

/-- **The parts of the grading.**  Let `U_q(𝔤)` be graded by the lattice modulo `2` so that `K μ`
has the degree of `μ`, `F i` has the degree of the root `α_i`, and `E i` has degree `0`.  Then the
part of the degree of `μ` is the translate of the even part by `K μ`. -/
theorem mem_grading_modN_iff {𝒜 : ModN Λ 2 → Submodule k (Uq k q R)} [SetLike.GradedMonoid 𝒜]
    (h : DirectSum.IsInternal 𝒜) (hE : ∀ i, E k q R i ∈ 𝒜 0)
    (hF : ∀ i, F k q R i ∈ 𝒜 (ModN.mkQ 2 (R.root i))) (hK : ∀ μ, K k q R μ ∈ 𝒜 (ModN.mkQ 2 μ))
    {μ : Λ} {x : Uq k q R} :
    x ∈ 𝒜 (ModN.mkQ 2 μ) ↔ K k q R (-μ) * x ∈ evenPart k q R := by
  have hmk : Function.Surjective (ModN.mkQ (G := Λ) 2) := Submodule.mkQ_surjective _
  have hself (c : ModN Λ 2) : c + c = 0 := by
    rw [← two_nsmul, ZModModule.char_nsmul_eq_zero]
  have hev : evenPart k q R ≤ SetLike.GradeZero.subalgebra 𝒜 := by
    refine Algebra.adjoin_le ?_
    rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨ν, rfl⟩)
    · exact hE i
    · have := SetLike.mul_mem_graded (hF i) (hK (R.root i))
      rwa [hself] at this
    · have := SetLike.mul_mem_graded (hK ν) (hK ν)
      rwa [hself, ← sq] at this
  have hle {μ : Λ} {x : Uq k q R} (hx : K k q R (-μ) * x ∈ evenPart k q R) :
      x ∈ 𝒜 (ModN.mkQ 2 μ) := by
    have := SetLike.mul_mem_graded (hK μ) (hev hx)
    rwa [← mul_assoc, K_mul_K_neg, one_mul, add_zero] at this
  refine ⟨fun hx => ?_, hle⟩
  let T (c : ModN Λ 2) : Submodule k (Uq k q R) := ⨅ μ : {μ : Λ // ModN.mkQ 2 μ = c},
    (Subalgebra.toSubmodule (evenPart k q R)).comap (LinearMap.mulLeft k (K k q R (-μ)))
  have hT {c : ModN Λ 2} {x : Uq k q R} :
      x ∈ T c ↔ ∀ μ, ModN.mkQ 2 μ = c → K k q R (-μ) * x ∈ evenPart k q R := by
    simp [T, Submodule.mem_iInf]
  have : SetLike.GradedMonoid T :=
    { one_mem := hT.2 fun μ hμ => by
        rw [mul_one]
        exact K_mem_evenPart (by rw [map_neg, hμ, neg_zero])
      mul_mem := fun c d x y hx hy => hT.2 fun μ hμ => by
        obtain ⟨ν, rfl⟩ := hmk d
        have h1 := hT.1 hx (μ - ν) (by rw [map_sub, hμ, add_sub_cancel_right])
        have h2 := mul_mem (K_mul_mul_K_neg_mem_evenPart (-ν) h1) (hT.1 hy ν rfl)
        rwa [mul_assoc _ (K k q R (- -ν)), ← mul_assoc (K k q R (- -ν)), K_neg_mul_K, one_mul,
          ← mul_assoc (K k q R (-ν)), K_mul_K, neg_sub, neg_add_eq_sub, sub_sub_cancel_left,
          mul_assoc] at h2 }
  have htop := iSup_eq_top_of_gradedMonoid T (fun i => ⟨0, hT.2 fun μ hμ => ?_⟩)
    (fun i => ⟨ModN.mkQ 2 (R.root i), hT.2 fun μ hμ => ?_⟩)
    fun ν => ⟨ModN.mkQ 2 ν, hT.2 fun μ hμ => ?_⟩
  · have hTle (c : ModN Λ 2) : T c ≤ 𝒜 c := by
      obtain ⟨μ, rfl⟩ := hmk c
      exact fun x hx => hle (hT.1 hx μ rfl)
    refine hT.1 ((?_ : 𝒜 (ModN.mkQ 2 μ) ≤ T (ModN.mkQ 2 μ)) hx) μ rfl
    rw [← top_inf_eq (𝒜 _), ← htop, iSup_split_single _ (ModN.mkQ 2 μ),
      sup_inf_assoc_of_le _ (hTle _)]
    exact sup_le le_rfl ((inf_le_inf_right _ (iSup₂_mono fun d _ => hTle d)).trans
      ((h.submodule_iSupIndep _).symm.le_bot.trans bot_le))
  · exact mul_mem (K_mem_evenPart (by rw [map_neg, hμ, neg_zero]))
      (Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, rfl⟩)))
  · have h1 : K k q R (-μ - R.root i) ∈ evenPart k q R :=
      K_mem_evenPart (by rw [map_sub, map_neg, hμ, ← neg_add', hself, neg_zero])
    have h2 : K k q R (R.root i) * F k q R i ∈ evenPart k q R := by
      rw [K_mul_F]
      refine Subalgebra.smul_mem _ ?_ _
      exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))
    have := mul_mem h1 h2
    rwa [← mul_assoc, K_mul_K, sub_add_cancel] at this
  · rw [K_mul_K]
    exact K_mem_evenPart (by rw [map_add, map_neg, hμ, neg_add_cancel])

/-- **The even part** `evenPart k q R` is the part of degree `0` of `U_q(𝔤)`, for the grading by the
lattice modulo `2` in which `K μ` has the degree of `μ`, `F i` has the degree of the root `α_i`, and
`E i` has degree `0`. -/
theorem toSubmodule_evenPart_eq {𝒜 : ModN Λ 2 → Submodule k (Uq k q R)} [SetLike.GradedMonoid 𝒜]
    (h : DirectSum.IsInternal 𝒜) (hE : ∀ i, E k q R i ∈ 𝒜 0)
    (hF : ∀ i, F k q R i ∈ 𝒜 (ModN.mkQ 2 (R.root i)))
    (hK : ∀ μ, K k q R μ ∈ 𝒜 (ModN.mkQ 2 μ)) :
    Subalgebra.toSubmodule (evenPart k q R) = 𝒜 0 := by
  ext x
  rw [← map_zero (ModN.mkQ 2), mem_grading_modN_iff h hE hF hK, neg_zero, K_zero, one_mul]
  rfl

/-- **There is exactly one grading** of `U_q(𝔤)` by the lattice modulo `2` in which `K μ` has the
degree of `μ`, `F i` has the degree of the root `α_i`, and `E i` has degree `0`. -/
theorem existsUnique_grading_modN :
    ∃! 𝒜 : ModN Λ 2 → Submodule k (Uq k q R), SetLike.GradedMonoid 𝒜 ∧ DirectSum.IsInternal 𝒜 ∧
      (∀ i, E k q R i ∈ 𝒜 0) ∧ (∀ i, F k q R i ∈ 𝒜 (ModN.mkQ 2 (R.root i))) ∧
        ∀ μ, K k q R μ ∈ 𝒜 (ModN.mkQ 2 μ) := by
  obtain ⟨δ, hE, hF, hK⟩ := exists_algHom_single (k := k) (q := q) (R := R)
  let 𝒜 (c : ModN Λ 2) : Submodule k (Uq k q R) :=
    LinearMap.eqLocus δ.toLinearMap (lsingle c)
  have h : SetLike.GradedMonoid 𝒜 :=
    { one_mem := (map_one δ).trans one_def
      mul_mem := fun c d x y hx hy => by
        change δ (x * y) = single (c + d) (x * y)
        rw [map_mul, ← single_mul_single]
        exact congrArg₂ _ hx hy }
  have hi : DirectSum.IsInternal 𝒜 := by
    refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun c => ?_)
      (iSup_eq_top_of_gradedMonoid 𝒜 (fun i => ⟨_, hE i⟩) (fun i => ⟨_, hF i⟩) fun μ => ⟨_, hK μ⟩)
    have hle : ⨆ (d) (_ : d ≠ c), 𝒜 d ≤ LinearMap.ker
        ((Finsupp.lapply c ∘ₗ (coeffLinearEquiv k).toLinearMap) ∘ₗ δ.toLinearMap) := by
      refine iSup₂_le fun d hd x hx => ?_
      have hx : δ x = single d x := hx
      simp [hx, hd]
    refine Submodule.disjoint_def.2 fun x hx hx' => ?_
    have hx : δ x = single c x := hx
    simpa [hx] using hle hx'
  refine ⟨𝒜, ⟨h, hi, hE, hF, hK⟩, fun 𝒜' ⟨_, h', hE', hF', hK'⟩ => ?_⟩
  ext c x
  obtain ⟨μ, rfl⟩ : ∃ μ, ModN.mkQ 2 μ = c := Submodule.mkQ_surjective _ c
  rw [mem_grading_modN_iff h' hE' hF' hK', mem_grading_modN_iff hi hE hF hK]

end QuantumGroup.Uq
