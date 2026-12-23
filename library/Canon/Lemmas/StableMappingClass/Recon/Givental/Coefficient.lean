/-
Coefficients of classes on smooth curves with two points in large genus.
-/
import Canon.Lemmas.StableMappingClass.Recon.Assembly.SmoothGraph
import Canon.Lemmas.StableMappingClass.Recon.Givental.KappaParts

/-!
# Coefficients of `ψ₁^a ψ₂^b`

In large genus the classes of low degree on the smooth curves with two points are uniquely
polynomials in the `κ_j` and the two cotangent classes, so the coefficient of `ψ₁^a ψ₂^b` modulo
the classes `κ_j`, `j ≥ 1`, is a linear functional; `κ₀` is a number.  On an action on a
topological theory it is the value at `R⁻¹_a` and `R⁻¹_b`.

## Main definitions

* `StableMappingClass.Recon.IsStableCoefficient M G z N φ`: such functionals up to degree `N`.

## Main results

* `StableMappingClass.Recon.IsStableCoefficient.apply_psiClass_pow`: their values on monomials.
* `StableMappingClass.Recon.IsStableCoefficient.apply_action`: their values on an action.
-/

open DirectSum AlgebraicTopology Finset ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable (M : ModuliIntersectionData.{1})

/-- Functionals taking the coefficient of `ψ₁^a ψ₂^b`, `a + b ≤ N`, on the smooth curves of
genus `G` with two points, with `κ₀` the number `z`. -/
structure IsStableCoefficient (G : ℕ) (z : ℂ) (N : ℕ)
    (φ : ℕ → ℕ → ComplexCohomology (M.space G 2) →ₗ[ℂ] ℂ) : Prop where
  /-- The degrees are within the stable range. -/
  lt : N < 3 * G
  /-- They factor through the smooth curves. -/
  map_eq_zero : ∀ a b, a + b ≤ N → ∀ x,
    ComplexCohomology.pullback (smoothInclusion M G 2) x = 0 → φ a b x = 0
  /-- They see only the degree of the monomial. -/
  apply_degreePart : ∀ a b, a + b ≤ N → ∀ x,
    φ a b (degreePart (M.space G 2) (2 * (a + b)) x) = φ a b x
  /-- The coefficient of one. -/
  apply_one : φ 0 0 1 = 1
  /-- The first class `ψ` raises the first exponent. -/
  psi_zero_mul : ∀ a b, a + 1 + b ≤ N → ∀ x,
    φ (a + 1) b (M.psiClass (0 : Fin 2) * x) = φ a b x
  /-- The second class `ψ` raises the second exponent. -/
  psi_one_mul : ∀ a b, a + (b + 1) ≤ N → ∀ x,
    φ a (b + 1) (M.psiClass (1 : Fin 2) * x) = φ a b x
  /-- A multiple of `ψ₁` has no monomial free of it. -/
  psi_zero_mul_eq_zero : ∀ b, b ≤ N → ∀ x, φ 0 b (M.psiClass (0 : Fin 2) * x) = 0
  /-- A multiple of `ψ₂` has no monomial free of it. -/
  psi_one_mul_eq_zero : ∀ a, a ≤ N → ∀ x, φ a 0 (M.psiClass (1 : Fin 2) * x) = 0
  /-- Multiples of `κ_j`, `j ≥ 1`, have coefficient zero. -/
  kappa_mul : ∀ a b, a + b ≤ N → ∀ j, 1 ≤ j → ∀ x, φ a b (kappaClass M j G 2 * x) = 0
  /-- The class `κ₀` multiplies by `z`. -/
  kappa_zero_mul : ∀ a b, a + b ≤ N → ∀ x, φ a b (kappaClass M 0 G 2 * x) = z * φ a b x

namespace IsStableCoefficient

variable {M} {G : ℕ} {z : ℂ} {N : ℕ} {φ : ℕ → ℕ → ComplexCohomology (M.space G 2) →ₗ[ℂ] ℂ}
  (hφ : IsStableCoefficient M G z N φ)

include hφ

/-- A functional sees the restriction to the smooth curves alone. -/
theorem congr {a b : ℕ} (h : a + b ≤ N) {x y : ComplexCohomology (M.space G 2)}
    (hxy : ComplexCohomology.pullback (smoothInclusion M G 2) x =
      ComplexCohomology.pullback (smoothInclusion M G 2) y) : φ a b x = φ a b y := by
  rw [← sub_eq_zero, ← map_sub]
  exact hφ.map_eq_zero a b h _ (by rw [map_sub, hxy, sub_self])

/-- **The values on monomials.** -/
theorem apply_psiClass_pow (a' b' : ℕ) : ∀ a b, a + b ≤ N →
    φ a b (M.psiClass (0 : Fin 2) ^ a' * M.psiClass (1 : Fin 2) ^ b') =
      if a = a' ∧ b = b' then 1 else 0 := by
  induction a' with
  | zero =>
    simp only [pow_zero, one_mul]
    induction b' with
    | zero =>
      intro a b h
      rw [pow_zero]
      split_ifs with hab
      · rw [hab.1, hab.2, hφ.apply_one]
      · rw [← hφ.apply_degreePart a b h, isPureDegree_one.degreePart_eq, if_neg (by omega),
          map_zero]
    | succ b' ih =>
      intro a b h
      rw [pow_succ']
      rcases b with _ | b
      · rw [hφ.psi_one_mul_eq_zero a (by omega), if_neg (by omega)]
      · rw [hφ.psi_one_mul a b (by omega), ih a b (by omega)]
        exact if_congr (by omega) rfl rfl
  | succ a' ih =>
    intro a b h
    rw [pow_succ', mul_assoc]
    rcases a with _ | a
    · rw [hφ.psi_zero_mul_eq_zero b (by omega), if_neg (by omega)]
    · rw [hφ.psi_zero_mul a b (by omega), ih a b (by omega)]
      exact if_congr (by omega) rfl rfl

/-- The products of classes `κ` of positive index are killed, times any class. -/
theorem apply_kappaSpan_mul {a b d : ℕ} (h : a + b ≤ N) (hd : 1 ≤ d)
    {x : ComplexCohomology (M.space G 2)} (hx : x ∈ kappaSpan M G 2 d)
    (y : ComplexCohomology (M.space G 2)) : φ a b (x * y) = 0 := by
  induction hx using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨l, hl, hs, rfl⟩ := hw
    rcases l with _ | ⟨j, l⟩
    · simp at hs; omega
    · rw [List.map_cons, List.prod_cons, mul_assoc]
      exact hφ.kappa_mul a b h j (hl j List.mem_cons_self) _
  | zero => rw [zero_mul, map_zero]
  | add u w _ _ hu hw => rw [add_mul, map_add, hu, hw, add_zero]
  | smul c u _ hu => rw [smul_mul_assoc, map_smul, hu, smul_zero]

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {F : UnitalCohFT M V}
  (hM : M.IsDeligneMumford) (hF : PsiGluingFacts M) (hG : ForgetFacts M)
  (H : IntersectionFacts M) (pt : M.space 0 3)
  (hpush : ∀ (g n : ℕ) (h : 2 < 2 * g + n) (α : ComplexCohomology (M.space g (n + 1))),
    ∃ β, IsPushforward (M.forget h) (M.integral g (n + 1)) (M.integral g n) α β)
  {R : RMatrix F.pairing} {Θ Ω : M.ClassFamily V}

include hM hF hG H pt hpush

/-- **The coefficients of an action.** -/
theorem apply_action (f : Frame F)
    (hΘ : M.IsTranslation (R.translationCoeff F.unit) (fun g n => ⇑(F.degreeZero.omega g n)) Θ)
    (hΩ : M.IsRMatrixAction F.pairing_nondegenerate R Θ Ω) {a b : ℕ} (h : a + b ≤ N)
    (u : Fin 2 → V) :
    φ a b (Ω G 2 u) = f.tqftValue G ![R.invCoeff a (u 0), R.invCoeff b (u 1)] := by
  have hlt := hφ.lt
  have hst : 2 < 2 * G + 2 := by omega
  rw [hφ.congr h (H.pullback_action hΩ hst u), map_sum]
  let c₀ : Fin 2 → Fin (3 * G + 2 - 2) := ![⟨a, by omega⟩, ⟨b, by omega⟩]
  have hpsi : ∀ c : Fin 2 → Fin (3 * G + 2 - 2), (psiProduct M (g := G) fun i => (c i : ℕ)) =
      M.psiClass (0 : Fin 2) ^ (c 0 : ℕ) * M.psiClass (1 : Fin 2) ^ (c 1 : ℕ) := fun c => by
    simp [psiProduct, List.ofFn_succ]
  rw [Fintype.sum_eq_single c₀]
  · rw [← hφ.apply_degreePart a b h, degreePart_mul_of_isPureDegree (isPureDegree_psiProduct M _),
      if_pos (by simp [c₀, Fin.sum_univ_two]; omega),
      show 2 * (a + b) - ∑ i, (c₀ i : ℕ) * 2 = 0 by simp [c₀, Fin.sum_univ_two]; omega,
      degreePart_translation_zero H f (fun j hj => translationCoeff_of_lt_two R F.unit hj) hΘ hst,
      smul_mul_assoc, one_mul, map_smul, hpsi, hφ.apply_psiClass_pow _ _ a b h,
      if_pos ⟨rfl, rfl⟩, smul_eq_mul, mul_one]
    refine congrArg (f.tqftValue G) (funext fun i => ?_)
    fin_cases i <;> rfl
  · intro c hc
    rw [← hφ.apply_degreePart a b h, degreePart_mul_of_isPureDegree (isPureDegree_psiProduct M _)]
    split_ifs with hle
    · simp only [Fin.sum_univ_two] at hle ⊢
      rcases Nat.lt_or_ge ((c 0 : ℕ) + c 1) (a + b) with hlt' | hge
      · rw [show 2 * (a + b) - ((c 0 : ℕ) * 2 + c 1 * 2) = 2 * (a + b - (c 0 + c 1)) by omega]
        exact hφ.apply_kappaSpan_mul h (by omega)
          (degreePart_translation_mem_kappaSpan hM hF hG H pt hpush
            (fun j hj => translationCoeff_of_lt_two R F.unit hj) hΘ f hst _ _) _
      · rw [show 2 * (a + b) - ((c 0 : ℕ) * 2 + c 1 * 2) = 0 by omega,
          degreePart_translation_zero H f (fun j hj => translationCoeff_of_lt_two R F.unit hj)
            hΘ hst,
          smul_mul_assoc, one_mul, map_smul, hpsi, hφ.apply_psiClass_pow _ _ a b h, if_neg,
          smul_zero]
        rintro ⟨h0, h1⟩
        exact hc (funext fun i => Fin.ext (by fin_cases i <;> simp [c₀, h0, h1]))
    · exact map_zero _

end IsStableCoefficient

end StableMappingClass.Recon
