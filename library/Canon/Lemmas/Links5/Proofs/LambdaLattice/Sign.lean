import Canon.Lemmas.Links5.Proofs.LambdaLattice.Projections

/-!
# The comparison with an internal endomorphism object is unitary up to a scalar
-/

universe v u

namespace Links5

open TensorCat CategoryTheory MonoidalCategory MonoidalLeftAction DaggerCategory
open Canon (tensorPow)
open Canon.Subfactor.StandardLambdaLattice (insertLast)

/-- Two orthogonal projections on which a positive functional has opposite signs do not both have a
non-zero value. -/
theorem mul_mul_eq_zero_of_projections {D : Type*} [Category* D] [Preadditive D] [Linear ℂ D]
    [DaggerCategory D] (hpos : ∀ {Y Z : D} (f : Y ⟶ Z), dagger f ≫ f = 0 → f = 0) {Z Y : D}
    (hZ : 𝟙 Z ≠ 0) {j : Z ⟶ Y} {P Q : Y ⟶ Y} (hP : dagger P = P) (hQ : dagger Q = Q)
    (hPP : P ≫ P = P) (hQQ : Q ≫ Q = Q) (hPQ : P ≫ Q = 0) (hQP : Q ≫ P = 0) {p q : ℝ} (hp : 0 ≤ p)
    (hq : 0 ≤ q) {s : ℂ} (hs : j ≫ P ≫ dagger j = -(s * p) • 𝟙 Z)
    (hs' : j ≫ Q ≫ dagger j = (s * q) • 𝟙 Z) : s * p * q = 0 := by
  obtain ⟨x, hx, hx'⟩ : ∃ x : ℂ, x * x = p ∧ starRingEnd ℂ x = x :=
    ⟨√p, by rw [← Complex.ofReal_mul, Real.mul_self_sqrt hp], Complex.conj_ofReal _⟩
  obtain ⟨y, hy, hy'⟩ : ∃ y : ℂ, y * y = q ∧ starRingEnd ℂ y = y :=
    ⟨√q, by rw [← Complex.ofReal_mul, Real.mul_self_sqrt hq], Complex.conj_ofReal _⟩
  have h1 : dagger (y • (j ≫ P) + x • (j ≫ Q)) = y • (P ≫ dagger j) + x • (Q ≫ dagger j) := by
    rw [map_add, map_smulₛₗ, map_smulₛₗ, dagger_comp, dagger_comp, hP, hQ, hx', hy']
  have h2 : (y • (j ≫ P) + x • (j ≫ Q)) ≫ (y • (P ≫ dagger j) + x • (Q ≫ dagger j)) = 0 := by
    simp only [Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul,
      Category.assoc, reassoc_of% hPP, reassoc_of% hQQ, reassoc_of% hPQ, reassoc_of% hQP, hs, hs',
      Limits.zero_comp, Limits.comp_zero, smul_zero, add_zero, zero_add, smul_smul]
    rw [← add_smul, ← mul_assoc, ← mul_assoc, hx, hy, show q * -(s * p) + p * (s * q) = 0 by ring,
      zero_smul]
  have h3 : y • (P ≫ dagger j) + x • (Q ≫ dagger j) = 0 :=
    hpos _ (by rw [← h1, dagger_dagger, h1, h2])
  have h4 := congrArg (fun f => j ≫ P ≫ f) h3
  simp only [Preadditive.comp_add, Linear.comp_smul, reassoc_of% hPP, reassoc_of% hPQ, hs,
    Limits.zero_comp, Limits.comp_zero, smul_zero, add_zero, smul_smul] at h4
  have h5 := (smul_eq_zero.1 h4).resolve_right hZ
  rw [← hy, ← mul_assoc, show s * p * y = -(y * -(s * p)) by ring, h5, neg_zero, zero_mul]

section Maps

variable {𝔄 : Type*} [Ring 𝔄] [Algebra ℂ 𝔄] {D : Type*} [Category* D] [Preadditive D] [Linear ℂ D]
  {Z W : D} (φ : End Z →ₐ[ℂ] 𝔄)

theorem map_comp_smul (f : Z ⟶ W) (g : W ⟶ Z) (a : ℂ) : φ (f ≫ (a • g)) = a • φ (f ≫ g) :=
  (congrArg φ (Linear.comp_smul _ _ _ _ _ _)).trans (map_smul φ a _)

/-- Compression by `j† j` gives the scalar `j f j†`. -/
theorem map_dagger_comp_mul_mul [DaggerCategory D] {j : W ⟶ Z} {f : Z ⟶ Z} {s : ℂ}
    (h : j ≫ f ≫ dagger j = s • 𝟙 W) :
    φ (dagger j ≫ j) * φ f * φ (dagger j ≫ j) = s • φ (dagger j ≫ j) := by
  rw [← map_mul, ← map_mul, ← map_smul]
  refine congrArg φ ?_
  change (dagger j ≫ j) ≫ f ≫ dagger j ≫ j = s • (dagger j ≫ j)
  rw [Category.assoc, reassoc_of% h, Linear.smul_comp, Category.id_comp, Linear.comp_smul]

end Maps

/-- A self-adjoint `K` that twists the first Jones projection, with `φ K` in the second row and a
scalar as its square, is a scalar. -/
theorem eq_smul_or_eq_neg_smul {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
    (L : LambdaLattice 𝔄) {D : Type*} [Category* D] [Preadditive D] [Linear ℂ D] [DaggerCategory D]
    (hpos : ∀ {Y Z : D} (f : Y ⟶ Z), dagger f ≫ f = 0 → f = 0) {Z Y : D} (hZ : 𝟙 Z ≠ 0)
    {φ : End Y →ₐ[ℂ] 𝔄} (hφ : Function.Injective φ) {j : Z ⟶ Y} {K : Y ⟶ Y} (hK : dagger K = K)
    (hK' : star (φ K) = φ K) (hk : φ K ∈ L.alg 1 2) {σ t : ℂ} (hσ : starRingEnd ℂ σ = σ)
    (hσ0 : σ ≠ 0) (ht : t ≠ 0) (hkk : φ K * φ K = σ ^ 2 • 1)
    (h₁ : L.e 1 = t⁻¹ • (φ (dagger j ≫ j) * φ K))
    (hj : ∀ f : Y ⟶ Y, φ f ∈ L.alg 1 2 → ∃ s : ℂ, j ≫ f ≫ dagger j = s • 𝟙 Z) :
    K = σ • 𝟙 Y ∨ K = -σ • 𝟙 Y := by
  have hmul : ∀ f g : End Y, φ (g ≫ f) = φ f * φ g := map_mul φ
  have hKK : K ≫ K = σ ^ 2 • 𝟙 Y := hφ ((hmul K K).trans (hkk.trans
    ((congrArg (σ ^ 2 • ·) (map_one φ).symm).trans (map_smul φ _ _).symm)))
  have key : ∀ ε : ℂ, ε * ε = 1 → starRingEnd ℂ ε = ε → ∃ p : ℝ, 0 ≤ p ∧
      j ≫ ((2 : ℂ)⁻¹ • (𝟙 Y + (ε * σ⁻¹) • K)) ≫ dagger j = (ε * (t * σ⁻¹) * p) • 𝟙 Z ∧
        (p = 0 → K = -(ε * σ) • 𝟙 Y) := by
    intro ε hε hε'
    obtain ⟨a, ha⟩ : ∃ a, a = ε * σ⁻¹ := ⟨_, rfl⟩
    have ha1 : a * σ ^ 2 = ε * σ := by rw [ha]; field_simp
    have ha2 : ε * σ * a = 1 := by rw [ha, ← hε]; field_simp
    have ha3 : starRingEnd ℂ a = a := by rw [ha, map_mul, map_inv₀, hε', hσ]
    rw [← ha]
    set P := (2 : ℂ)⁻¹ • (𝟙 Y + a • K) with hP
    have h2 : φ P = (2 : ℂ)⁻¹ • (1 + a • φ K) :=
      (map_smul φ _ _).trans (congrArg ((2 : ℂ)⁻¹ • ·) ((map_add φ _ _).trans
        (congrArg₂ (· + ·) (map_one φ) (map_smul φ _ _))))
    have h3 : φ P ∈ L.alg 1 2 := by
      rw [h2]
      exact SMulMemClass.smul_mem _ (add_mem (one_mem _) (SMulMemClass.smul_mem _ hk))
    have h5 : φ K * φ P = (ε * σ) • φ P := by
      rw [h2, mul_smul_comm, mul_add, mul_one, mul_smul_comm, hkk]
      match_scalars
      · linear_combination (-2⁻¹ : ℂ) * ha2
      · linear_combination (2⁻¹ : ℂ) * ha1
    have h4 : star (φ P) * φ P = φ P := by
      nth_rw 1 [h2]
      rw [star_smul, star_add, star_one, star_smul, hK', smul_mul_assoc, add_mul, one_mul,
        smul_mul_assoc, h5, smul_smul, ← starRingEnd_apply, ← starRingEnd_apply, ha3, mul_comm a,
        ha2, one_smul, ← two_smul ℂ, smul_smul, map_inv₀, Complex.conj_ofNat,
        inv_mul_cancel₀ two_ne_zero, one_smul]
    obtain ⟨s, hs⟩ := hj P h3
    obtain ⟨p, hp, hp'⟩ := L.exists_tr_star_mul_self (φ P)
    have h6 := tr_eq_of_twist L h₁ h3 (s := ε * σ * s) (by
      rw [h5, mul_smul_comm, smul_mul_assoc, map_dagger_comp_mul_mul φ hs, smul_smul])
    refine ⟨p, hp, ?_, fun h0 => ?_⟩
    · rw [hs, ← hp', h4, h6]
      congr 1
      rw [show ε * (t * σ⁻¹) * (t⁻¹ * (ε * σ * s)) = ε * ε * (t * t⁻¹) * (σ * σ⁻¹) * s by ring, hε,
        mul_inv_cancel₀ ht, mul_inv_cancel₀ hσ0, one_mul, one_mul, one_mul]
    · have h7 : φ P = 0 := L.eq_zero_of_tr_star_mul_self (by rw [hp', h0, Complex.ofReal_zero])
      have h8 : P = 0 := hφ (h7.trans (map_zero φ).symm)
      have h9 := (smul_eq_zero.1 h8).resolve_left (by norm_num)
      rw [neg_smul, eq_neg_iff_add_eq_zero, ← smul_zero (ε * σ), ← h9, smul_add, smul_smul, ha2,
        one_smul, add_comm]
  obtain ⟨p, hp, hp', hp0⟩ := key (-1) (by norm_num) (by rw [map_neg, map_one])
  obtain ⟨q, hq, hq', hq0⟩ := key 1 (one_mul 1) (map_one _)
  have hcomp : ∀ a a' : ℂ, ((2 : ℂ)⁻¹ • (𝟙 Y + a • K)) ≫ ((2 : ℂ)⁻¹ • (𝟙 Y + a' • K)) =
      (4 : ℂ)⁻¹ • ((1 + a * a' * σ ^ 2) • 𝟙 Y + (a + a') • K) := by
    intro a a'
    simp only [Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul,
      Category.comp_id, Category.id_comp, hKK]
    module
  have hdag : ∀ a : ℂ, starRingEnd ℂ a = a → dagger ((2 : ℂ)⁻¹ • (𝟙 Y + a • K)) =
      (2 : ℂ)⁻¹ • (𝟙 Y + a • K) := by
    intro a ha
    rw [map_smulₛₗ, map_add, map_smulₛₗ, dagger_id, hK, ha, map_inv₀, Complex.conj_ofNat]
  have hσ1 : σ⁻¹ * σ⁻¹ * σ ^ 2 = 1 := by field_simp
  have hσ2 : starRingEnd ℂ σ⁻¹ = σ⁻¹ := by rw [map_inv₀, hσ]
  have h0 := mul_mul_eq_zero_of_projections hpos hZ (j := j) (s := t * σ⁻¹)
    (hdag (-1 * σ⁻¹) (by rw [map_mul, hσ2, map_neg, map_one]))
    (hdag (1 * σ⁻¹) (by rw [map_mul, hσ2, map_one]))
    (by rw [hcomp, show 1 + -1 * σ⁻¹ * (-1 * σ⁻¹) * σ ^ 2 = 2 by linear_combination hσ1]; module)
    (by rw [hcomp, show 1 + 1 * σ⁻¹ * (1 * σ⁻¹) * σ ^ 2 = 2 by linear_combination hσ1]; module)
    (by rw [hcomp, show 1 + -1 * σ⁻¹ * (1 * σ⁻¹) * σ ^ 2 = 0 by linear_combination -hσ1]; module)
    (by rw [hcomp, show 1 + 1 * σ⁻¹ * (-1 * σ⁻¹) * σ ^ 2 = 0 by linear_combination -hσ1]; module)
    hp hq (by rw [hp', neg_one_mul, neg_mul]) (by rw [hq', one_mul])
  rcases mul_eq_zero.1 h0 with h1 | h1
  · refine Or.inl ((hp0 (Complex.ofReal_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left
      (mul_ne_zero ht (inv_ne_zero hσ0))))).trans ?_)
    rw [neg_one_mul, neg_neg]
  · refine Or.inr ((hq0 (Complex.ofReal_eq_zero.1 h1)).trans ?_)
    rw [one_mul]

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄} {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [MonoidalCategory C] [DaggerCategory C] {M : Type u} [Category.{v} M] [Preadditive M]
  [Linear ℂ M] [MonoidalLeftAction C M] [DaggerCategory M] [ActionLinear ℂ C M] {X : M}
  {conj : M ⥤ C} [conj.LeftLinear C] {U : Canon.UnitaryModuleStructure C M}
  {rbar : 𝟭 C ⟶ actionRight C X ⋙ conj} {r : 𝟭 M ⟶ conj ⋙ actionRight C X} {d : ℝ}

/-- The two scalars of an element of `A 1 2` agree. -/
theorem IsRowModel.exists_smul {φ : ∀ n, End (evenObj C X conj n) →ₐ[ℂ] 𝔄}
    {φ' : ∀ n, End (evenObj C X conj n ⊙ₗ X) →ₐ[ℂ] 𝔄} (h : IsRowModel L (dagger (r.app X)) φ φ')
    (hS : IsStandardSolution C X conj rbar r d)
    (hs : IsSolution X conj (fun c => rbar.app c) (fun m => r.app m) d) (hU : HasDaggers U)
    (hd : d ≠ 0) {f : evenObj C X conj 1 ⟶ evenObj C X conj 1} (hf : φ 1 f ∈ L.alg 1 2) :
    ∃ s : ℂ, (rbar.app (𝟙_ C) : 𝟙_ C ⟶ evenObj C X conj 1) ≫ f ≫
        dagger (rbar.app (𝟙_ C) : 𝟙_ C ⟶ evenObj C X conj 1) = s • 𝟙 (𝟙_ C) ∧
      (r.app (𝟙_ C ⊙ₗ X) : 𝟙_ C ⊙ₗ X ⟶ evenObj C X conj 1 ⊙ₗ X) ≫ f ⊵ₗ X ≫
        dagger (r.app (𝟙_ C ⊙ₗ X) : 𝟙_ C ⊙ₗ X ⟶ evenObj C X conj 1 ⊙ₗ X) =
          s • 𝟙 (𝟙_ C ⊙ₗ X) := by
  obtain ⟨η, hη, rfl⟩ := h.exists_natTrans (rbar := rbar) (r := r)
    (s := fun m => dagger (r.app m)) (hs.isSplitPair hU hd) hf
  obtain ⟨s, hs₁, hs₂⟩ := exists_smul_of_natTrans hS hs hU η hη
  exact ⟨s, hs₁ (𝟙_ C), hs₂ (𝟙_ C ⊙ₗ X)⟩

variable {A : C} {e : ((actionRight C X).op ⋙ yoneda.obj X).RepresentableBy A}
  {b : conj.obj X ≅ A} {t c : ℂ} {ψ : ∀ n, End (tensorPow A n) →ₐ[ℂ] 𝔄}
  {ψ' : ∀ n, End (tensorPow A n ⊙ₗ X) →ₐ[ℂ] 𝔄}

namespace IsPowerModel

variable (h : IsPowerModel L U e t c ψ ψ') (hS : IsStandardSolution C X conj rbar r d)
  (hs : IsSolution X conj (fun c => rbar.app c) (fun m => r.app m) d) (hU : HasDaggers U)
  (hd : d ≠ 0) (hb : IsComparison e b fun m => r.app m)

omit [ActionLinear ℂ C M] in
include h in
/-- The squared norm of the unit is real. -/
theorem conj_eq (hU : HasDaggers U) (h1 : 𝟙 (𝟙_ C) ≠ 0) : starRingEnd ℂ t = t := by
  have h2 := h.insertLast_comp 0
  rw [hU.dagger_eq] at h2
  have h3 := congrArg dagger h2
  rw [dagger_comp, dagger_dagger, h2, map_smulₛₗ, dagger_id] at h3
  have h4 : (t - starRingEnd ℂ t) • 𝟙 (𝟙_ C) = 0 := by
    rw [sub_smul, sub_eq_zero]
    exact h3
  exact (sub_eq_zero.1 ((smul_eq_zero.1 h4).resolve_right h1)).symm

include h hS hs hU hd hb in
/-- The failure `k` of the comparison to be unitary lies in the second row, and its square is a
scalar. -/
theorem mem_alg_and_smul_mul_self :
    evenMap b ψ 1 ((evenPower b 1).hom ≫ dagger (evenPower b 1).hom) ∈ L.alg 1 2 ∧
      c • (evenMap b ψ 1 ((evenPower b 1).hom ≫ dagger (evenPower b 1).hom) *
        evenMap b ψ 1 ((evenPower b 1).hom ≫ dagger (evenPower b 1).hom)) = t • 1 := by
  have hm := h.isRowModel hs hU hb
  have h₁ := h.e_one_eq hs hU hb
  have h₂ := h.e_two_eq hs hU hb
  have hk' : evenMap b ψ 1 ((evenPower b 1).hom ≫ dagger (evenPower b 1).hom) *
      evenMap b ψ 1 (dagger (evenPower b 1).inv ≫ (evenPower b 1).inv) = 1 := by
    rw [← map_mul, ← map_one (evenMap b ψ 1)]
    refine congrArg (evenMap b ψ 1) ?_
    change (dagger (evenPower b 1).inv ≫ (evenPower b 1).inv) ≫
      (evenPower b 1).hom ≫ dagger (evenPower b 1).hom = 𝟙 _
    rw [Category.assoc, Iso.inv_hom_id_assoc, ← dagger_comp, Iso.hom_inv_id, dagger_id]
  have hJ : oddMap b ψ' 1 (dagger (r.app (𝟙_ C ⊙ₗ X)) ≫ r.app (𝟙_ C ⊙ₗ X) :
      evenObj C X conj 1 ⊙ₗ X ⟶ evenObj C X conj 1 ⊙ₗ X) ∈ L.alg 1 3 := by
    have h1 := SMulMemClass.smul_mem (d : ℂ) (hm.map_mem_alg_one (rbar := rbar) (r := r)
      (s := fun m => dagger (r.app m)) (hs.isSplitPair hU hd))
    have h2 := map_comp_smul (oddMap b ψ' 1) (dagger (r.app (𝟙_ C ⊙ₗ X)) :
      evenObj C X conj 1 ⊙ₗ X ⟶ 𝟙_ C ⊙ₗ X) (r.app (𝟙_ C ⊙ₗ X)) (d : ℂ)⁻¹
    have h3 := h2 ▸ h1
    rwa [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hd), one_smul] at h3
  have hk := mem_alg_one_two_of_twist L ((hm.mem_alg_zero 1 _).2 ⟨_, rfl⟩) hk' hJ h₂
  refine ⟨hk, smul_mul_self_of_twist L h.ne_zero.1 h.ne_zero.2 hk hk' h₁ h₂ fun x hx => ?_⟩
  obtain ⟨f, rfl⟩ := (hm.mem_alg_zero 1 x).1 (L.alg_mono _ _ _ _ (Nat.zero_le 1) le_rfl hx)
  obtain ⟨s, hs₁, hs₂⟩ := hm.exists_smul hS hs hU hd hx
  refine ⟨s, map_dagger_comp_mul_mul (evenMap b ψ 1) hs₁, ?_⟩
  rw [← hm.map_action]
  exact map_dagger_comp_mul_mul (oddMap b ψ' 1) hs₂

omit [ActionLinear ℂ C M] in
include h in
theorem star_evenMap (hU : HasDaggers U) :
    star (evenMap b ψ 1 ((evenPower b 1).hom ≫ dagger (evenPower b 1).hom)) =
      evenMap b ψ 1 ((evenPower b 1).hom ≫ dagger (evenPower b 1).hom) := by
  have h1 : evenMap b ψ 1 ((evenPower b 1).hom ≫ dagger (evenPower b 1).hom) =
      ψ 1 (dagger (evenPower b 1).hom ≫ (evenPower b 1).hom) := by
    rw [← evenMap_isoConj (b := b)]
    refine congrArg (evenMap b ψ 1) ?_
    change _ = (evenPower b 1).hom ≫ (dagger (evenPower b 1).hom ≫ (evenPower b 1).hom) ≫
      (evenPower b 1).inv
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [h1, ← h.map_dagger, hU.dagger_eq, dagger_comp, dagger_dagger]

include h hS hs hU hd hb in
/-- The comparison with an internal endomorphism object is unitary up to a real scalar. -/
theorem exists_eq_smul (h1 : 𝟙 (𝟙_ C) ≠ 0) : ∃ β : ℂ, β ≠ 0 ∧ starRingEnd ℂ β = β ∧
    (evenPower b 1).hom ≫ dagger (evenPower b 1).hom = β • 𝟙 (evenObj C X conj 1) := by
  obtain ⟨hk, hkk⟩ := h.mem_alg_and_smul_mul_self hS hs hU hd hb
  have hm := h.isRowModel hs hU hb
  obtain ⟨ht, hc⟩ := h.ne_zero
  have hL : (L.modulus : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 L.modulus_pos.ne'
  have hσ : starRingEnd ℂ (t / L.modulus) = t / L.modulus := by
    rw [map_div₀, h.conj_eq hU h1, Complex.conj_ofReal]
  have hσ0 : t / L.modulus ≠ 0 := div_ne_zero ht hL
  have h2 : (t / L.modulus) ^ 2 = c⁻¹ * t := by
    rw [div_pow, ← h.mul_eq]
    field_simp
  have h3 := eq_smul_or_eq_neg_smul L (D := C) (φ := evenMap b ψ 1) (Z := 𝟙_ C)
    (fun f hf => U.eq_zero_of_dagger_comp_self f (by rwa [hU.dagger_eq])) h1 (hm.injective 1)
    (j := rbar.app (𝟙_ C)) (by rw [dagger_comp, dagger_dagger]) (h.star_evenMap hU) hk hσ hσ0 ht
    (by rw [h2, mul_smul, ← hkk, smul_smul, inv_mul_cancel₀ hc, one_smul]) (h.e_one_eq hs hU hb)
    fun f hf => (hm.exists_smul hS hs hU hd hf).imp fun s hs => hs.1
  rcases h3 with h3 | h3
  · exact ⟨_, hσ0, hσ, h3⟩
  · exact ⟨_, neg_ne_zero.2 hσ0, by rw [map_neg, hσ], h3⟩

end IsPowerModel

end Links5
