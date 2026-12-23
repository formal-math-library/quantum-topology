/-
Homogeneity and the first difference of two R-matrices.
-/
import Canon.Lemmas.Supplements.UnitalCohFT.ForgetPush
import Canon.Lemmas.StableMappingClass.Recon.Givental.Section
import Canon.Lemmas.StableMappingClass.Recon.Givental.Strata

/-!
# Homogeneity

For a homogeneous action on a semisimple topological theory the coefficient of `ψ₁^k` on the
smooth curves of large genus with two points gives one equation for each `k`.  At one idempotent
twice, two actions whose first difference at `z^k` is diagonal give `k` times that difference
zero.

## Main results

* `StableMappingClass.Recon.IsStableCoefficient.homogeneity_eq`: the equation.
* `StableMappingClass.Recon.IsStableCoefficient.coord_invCoeff_eq`: no diagonal difference.
-/

open DirectSum AlgebraicTopology Finset ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

/-- The part of degree `2k` of half the degree times a class is `k` times the part. -/
theorem degreePart_halfDegree {X : Type 1} [TopologicalSpace X] (k : ℕ) (x : ComplexCohomology X) :
    degreePart X (2 * k) (ComplexCohomology.halfDegree X x) =
      (k : ℂ) • degreePart X (2 * k) x := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, smul_add]
  | of l a =>
    rw [← DirectSum.lof_eq_of ℂ]
    have ha : IsPureDegree l (ComplexCohomology.of l a) := ⟨a, rfl⟩
    rw [show ComplexCohomology.halfDegree X (ComplexCohomology.of l a) =
        ((l : ℂ) / 2) • ComplexCohomology.of l a by
      rw [ComplexCohomology.halfDegree, ComplexCohomology.of, DirectSum.toModule_lof]; rfl,
      map_smul, ha.degreePart_eq]
    by_cases hl : 2 * k = l
    · rw [if_pos hl, show (l : ℂ) / 2 = k by rw [← hl]; push_cast; ring]
    · simp [if_neg hl]

variable {V : Type} [AddCommGroup V] [Module ℂ V]

variable [FiniteDimensional ℂ V] {M : ModuliIntersectionData.{1}} {G : ℕ} {z : ℂ} {N : ℕ}
  {φ : ℕ → ℕ → ComplexCohomology (M.space G 2) →ₗ[ℂ] ℂ} (hφ : IsStableCoefficient M G z N φ)
  (H : IntersectionFacts M) (hM : M.IsDeligneMumford) (hF : PsiGluingFacts M) (hG : ForgetFacts M)
  (hS : StrataFacts M) (pt : M.space 0 3) {F X : UnitalCohFT M V} (f : Frame F)

/-- The left side of the equation, for `S = R⁻¹` at the vectors `v`, `w` and `r`. -/
def homogeneityValue (f : Frame F) (G : ℕ) (z : ℂ) (S : ℕ → Module.End ℂ V) (T : V) (k : ℕ)
    (v w r : V) : ℂ :=
  f.tqftValue G ![S (k + 1) v, w, r] + f.tqftValue G ![S k v, S 1 w, r] +
      z * f.tqftValue G ![S k v, w, S 1 r] + z * f.tqftValue G (Fin.snoc ![S k v, w, r] T) -
    f.tqftValue G ![S (k + 1) (f.handleVector 0 ![v, r]), w] -
    f.tqftValue G ![S k v, S 1 (f.handleVector 0 ![w, r])]

/-- The vector of two points in coordinates. -/
theorem coord_handleVector_two (x y : V) :
    f.coord (f.handleVector 0 ![x, y]) = f.coord x * f.coord y := funext fun a => by
  simp [Frame.coord_handleVector, Fin.prod_univ_two]

/-- The left side in coordinates. -/
theorem homogeneityValue_eq_sum (S : ℕ → Module.End ℂ V) (T : V) (k : ℕ) (v w r : V) :
    homogeneityValue f G z S T k v w r = ∑ a, f.theta a ^ (1 - (G : ℤ)) *
      (f.coord (S (k + 1) v) a * f.coord w a * f.coord r a +
        f.coord (S k v) a * f.coord (S 1 w) a * f.coord r a +
        z * (f.coord (S k v) a * f.coord w a * f.coord (S 1 r) a) +
        z * (f.coord (S k v) a * f.coord w a * f.coord r a * f.coord T a) -
        f.coord (S (k + 1) (f.handleVector 0 ![v, r])) a * f.coord w a -
        f.coord (S k v) a * f.coord (S 1 (f.handleVector 0 ![w, r])) a) := by
  simp only [homogeneityValue, Frame.tqftValue, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [Fin.prod_univ_castSucc, Fin.snoc]
  ring

/-- The left side at one idempotent twice. -/
theorem homogeneityValue_basis (S : ℕ → Module.End ℂ V) (T : V) (k : ℕ) (r : V) (i : Fin f.rank) :
    homogeneityValue f G z S T k (f.basis i) (f.basis i) r =
      (∑ a, f.theta a ^ (1 - (G : ℤ)) * (f.coord (S k (f.basis i)) a *
          f.coord (S 1 (f.basis i)) a * (f.coord r a - f.coord r i))) +
        z * (f.theta i ^ (1 - (G : ℤ)) * (f.coord (S k (f.basis i)) i *
          (f.coord (S 1 r) i + f.coord r i * f.coord T i))) := by
  have hvec : f.handleVector 0 ![f.basis i, r] = f.coord r i • f.basis i :=
    f.coord.injective <| funext fun a => by
      rw [coord_handleVector_two, map_smul, Pi.mul_apply, Pi.smul_apply, f.coord_basis]
      split_ifs with h <;> simp [h]
  have hz : z * (f.theta i ^ (1 - (G : ℤ)) * (f.coord (S k (f.basis i)) i *
      (f.coord (S 1 r) i + f.coord r i * f.coord T i))) = ∑ a, z * (f.theta a ^ (1 - (G : ℤ)) *
        (f.coord (S k (f.basis i)) a * f.coord (f.basis i) a *
          (f.coord (S 1 r) a + f.coord r a * f.coord T a))) := by
    rw [Fintype.sum_eq_single i fun a ha => by simp [f.coord_basis, ha]]
    simp [f.coord_basis]
  rw [homogeneityValue_eq_sum, hvec, hz, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [map_smul, Pi.smul_apply, smul_eq_mul, f.coord_basis]
  split_ifs with h
  · subst h; ring
  · ring

/-- A map diagonal on the idempotents in coordinates. -/
theorem coord_apply_of_diagonal {D : Module.End ℂ V}
    (hD : ∀ i l, i ≠ l → f.coord (D (f.basis i)) l = 0) (x : V) (l : Fin f.rank) :
    f.coord (D x) l = f.coord x l * f.coord (D (f.basis l)) l := by
  rw [show f.coord (D x) l = ((LinearMap.proj l).comp (f.coord.toLinearMap.comp D)) x from rfl,
    f.map_eq_sum_coord, Fintype.sum_eq_single l fun a ha => by simp [hD a l ha]]
  rfl

variable {R : RMatrix F.pairing} {Θ : M.ClassFamily V}

include hφ H hM hF hG hS pt

/-- **The equation of homogeneity.** -/
theorem IsStableCoefficient.homogeneity_eq
    (hΘ : M.IsTranslation (R.translationCoeff F.unit) (fun g n => ⇑(F.degreeZero.omega g n)) Θ)
    (hΩ : M.IsRMatrixAction F.pairing_nondegenerate R Θ (fun g n => ⇑(X.omega g n)))
    (hsec0 : ∀ u : Fin 3 → V, ComplexCohomology.pullback (sectionMap M (g := G) (m := 1) 0 pt)
      (X.omega G 3 u) = X.omega G 2 ![f.handleVector 0 ![u 0, u 2], u 1])
    (hsec1 : ∀ u : Fin 3 → V, ComplexCohomology.pullback (sectionMap M (g := G) (m := 1) 1 pt)
      (X.omega G 3 u) = X.omega G 2 ![u 0, f.handleVector 0 ![u 1, u 2]])
    {μ : Module.End ℂ V} {d : ℂ} {r : V} (hX : X.IsHomogeneous μ d r) {k : ℕ} (hk : k + 1 ≤ N)
    (v w : V) :
    (k : ℂ) * f.tqftValue G ![R.invCoeff k v, w] +
        homogeneityValue f G z R.invCoeff (R.translationCoeff F.unit 2) k v w r =
      ((G : ℂ) - 1) * d * f.tqftValue G ![R.invCoeff k v, w] +
        f.tqftValue G ![R.invCoeff k (μ v), w] + f.tqftValue G ![R.invCoeff k v, μ w] := by
  have hlt := hφ.lt
  have hst : 2 < 2 * G + 2 := by omega
  obtain ⟨Q, hQ⟩ := exists_isForgetMap H hS.exists_pushforward hst
  have heq := hX G 2 hst ![v, w]
  rw [Supplements.forgetPush_eq (hQ _) fun _ h => H.forget_unique hst h (hQ _)] at heq
  have hu : ∀ i, (Fin.snoc (α := fun _ => V) ![v, w] r : Fin 3 → V) i = ![v, w, r] i :=
    fun i => by fin_cases i <;> rfl
  have hu0 : Function.update ![v, w] 0 (μ (![v, w] 0)) = ![μ v, w] := by
    funext i; fin_cases i <;> simp
  have hu1 : Function.update ![v, w] 1 (μ (![v, w] 1)) = ![v, μ w] := by
    funext i; fin_cases i <;> simp
  have hact : ∀ a b, a + b ≤ N → ∀ u : Fin 2 → V, φ a b (X.omega G 2 u) =
      f.tqftValue G ![R.invCoeff a (u 0), R.invCoeff b (u 1)] := fun a b h u =>
    hφ.apply_action hM hF hG H pt hS.exists_pushforward f hΘ hΩ h u
  rw [Fin.sum_univ_two, hu0, hu1] at heq
  have h1 := congrArg (φ k 0) heq
  rw [map_add, map_add, map_add, map_smul, smul_eq_mul, hact k 0 (by omega), hact k 0 (by omega),
    ← hφ.apply_degreePart k 0 (by omega) (ComplexCohomology.halfDegree _ _), Nat.add_zero,
    degreePart_halfDegree, map_smul, smul_eq_mul,
    show φ k 0 (degreePart (M.space G 2) (2 * k) (X.omega G 2 ![v, w])) =
      φ k 0 (X.omega G 2 ![v, w]) from hφ.apply_degreePart k 0 (by omega) _,
    hact k 0 (by omega), hact k 0 (by omega), funext hu,
    hφ.apply_push_action H hM hF hG hS pt hΘ hΩ f hQ hk, hsec0, hsec1,
    hact (k + 1) 0 (by omega), hact k 1 (by omega)] at h1
  simpa [homogeneityValue, invCoeff_zero, add_assoc] using h1

/-- **Two homogeneous actions have no diagonal first difference.** -/
theorem IsStableCoefficient.coord_invCoeff_eq {X' : UnitalCohFT M V} {R' : RMatrix F.pairing}
    {Θ' : M.ClassFamily V}
    (hΘ : M.IsTranslation (R.translationCoeff F.unit) (fun g n => ⇑(F.degreeZero.omega g n)) Θ)
    (hΩ : M.IsRMatrixAction F.pairing_nondegenerate R Θ (fun g n => ⇑(X.omega g n)))
    (hsec0 : ∀ u : Fin 3 → V, ComplexCohomology.pullback (sectionMap M (g := G) (m := 1) 0 pt)
      (X.omega G 3 u) = X.omega G 2 ![f.handleVector 0 ![u 0, u 2], u 1])
    (hsec1 : ∀ u : Fin 3 → V, ComplexCohomology.pullback (sectionMap M (g := G) (m := 1) 1 pt)
      (X.omega G 3 u) = X.omega G 2 ![u 0, f.handleVector 0 ![u 1, u 2]])
    (hΘ' : M.IsTranslation (R'.translationCoeff F.unit) (fun g n => ⇑(F.degreeZero.omega g n)) Θ')
    (hΩ' : M.IsRMatrixAction F.pairing_nondegenerate R' Θ' (fun g n => ⇑(X'.omega g n)))
    (hsec0' : ∀ u : Fin 3 → V, ComplexCohomology.pullback (sectionMap M (g := G) (m := 1) 0 pt)
      (X'.omega G 3 u) = X'.omega G 2 ![f.handleVector 0 ![u 0, u 2], u 1])
    (hsec1' : ∀ u : Fin 3 → V, ComplexCohomology.pullback (sectionMap M (g := G) (m := 1) 1 pt)
      (X'.omega G 3 u) = X'.omega G 2 ![u 0, f.handleVector 0 ![u 1, u 2]])
    {μ : Module.End ℂ V} {d : ℂ} {r : V} (hX : X.IsHomogeneous μ d r)
    (hX' : X'.IsHomogeneous μ d r) {k : ℕ} (hk : 1 ≤ k) (hkN : k + 1 ≤ N)
    (hR : ∀ j < k, R.invCoeff j = R'.invCoeff j)
    (hdiag : ∀ i l, i ≠ l → f.coord ((R.invCoeff k - R'.invCoeff k) (f.basis i)) l = 0) :
    R.invCoeff k = R'.invCoeff k := by
  refine f.basis.ext fun i => f.coord.injective (funext fun l => ?_)
  by_cases hil : i = l
  swap
  · exact sub_eq_zero.1 (by simpa using hdiag i l hil)
  subst hil
  have h0 := hφ.homogeneity_eq H hM hF hG hS pt f hΘ hΩ hsec0 hsec1 hX (k := 0) (by omega)
    (f.basis i) (f.basis i)
  have h1 := hφ.homogeneity_eq H hM hF hG hS pt f hΘ hΩ hsec0 hsec1 hX hkN
    (f.basis i) (f.basis i)
  have h2 := hφ.homogeneity_eq H hM hF hG hS pt f hΘ' hΩ' hsec0' hsec1' hX' hkN
    (f.basis i) (f.basis i)
  simp only [homogeneityValue_basis, f.tqftValue_two, f.coord_basis, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at h0 h1 h2
  -- the differences in degree one and in degree `k`
  have hone : ∀ a l, a ≠ l → f.coord ((R.invCoeff 1 - R'.invCoeff 1) (f.basis a)) l = 0 := by
    intro a l hal
    rcases hk.eq_or_lt with rfl | hlt
    · exact hdiag a l hal
    · simp [hR 1 hlt]
  have hoff : ∀ a, a ≠ i → f.coord (R'.invCoeff k (f.basis i)) a =
      f.coord (R.invCoeff k (f.basis i)) a := fun a ha =>
    (sub_eq_zero.1 (by simpa using hdiag i a (Ne.symm ha))).symm
  have hoff1 : ∀ a, a ≠ i → f.coord (R'.invCoeff 1 (f.basis i)) a =
      f.coord (R.invCoeff 1 (f.basis i)) a := fun a ha =>
    (sub_eq_zero.1 (by simpa using hone i a (Ne.symm ha))).symm
  have hsum : ∑ a, f.theta a ^ (1 - (G : ℤ)) * (f.coord (R'.invCoeff k (f.basis i)) a *
        f.coord (R'.invCoeff 1 (f.basis i)) a * (f.coord r a - f.coord r i)) =
      ∑ a, f.theta a ^ (1 - (G : ℤ)) * (f.coord (R.invCoeff k (f.basis i)) a *
        f.coord (R.invCoeff 1 (f.basis i)) a * (f.coord r a - f.coord r i)) :=
    Finset.sum_congr rfl fun a _ => by
      by_cases ha : a = i
      · subst ha; simp
      · rw [hoff a ha, hoff1 a ha]
  have hu : f.coord (R'.invCoeff 1 r) i + f.coord r i * f.coord (R'.translationCoeff F.unit 2) i =
      f.coord (R.invCoeff 1 r) i + f.coord r i * f.coord (R.translationCoeff F.unit 2) i := by
    have hr := coord_apply_of_diagonal f hone r i
    have h₁ := coord_apply_of_diagonal f hone F.unit i
    simp only [translationCoeff_two, invCoeff_one, LinearMap.sub_apply, LinearMap.neg_apply,
      map_sub, map_neg, Pi.sub_apply, Pi.neg_apply, f.coord_unit, one_mul] at hr h₁ ⊢
    linear_combination -hr + f.coord r i * h₁
  have hμμ : f.coord (R.invCoeff k (μ (f.basis i))) i - f.coord (R'.invCoeff k (μ (f.basis i))) i =
      f.coord (μ (f.basis i)) i *
        (f.coord (R.invCoeff k (f.basis i)) i - f.coord (R'.invCoeff k (f.basis i)) i) := by
    simpa using coord_apply_of_diagonal f hdiag (μ (f.basis i)) i
  rw [hsum, hu] at h2
  simp only [invCoeff_zero, Module.End.one_apply, f.coord_basis, ite_mul, zero_mul, one_mul,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, Nat.cast_zero] at h0
  have hμsum : (∑ a, f.theta a ^ (1 - (G : ℤ)) * f.coord (R.invCoeff k (f.basis i)) a *
        f.coord (μ (f.basis i)) a) - ∑ a, f.theta a ^ (1 - (G : ℤ)) *
          f.coord (R'.invCoeff k (f.basis i)) a * f.coord (μ (f.basis i)) a =
      f.theta i ^ (1 - (G : ℤ)) * f.coord (μ (f.basis i)) i *
        (f.coord (R.invCoeff k (f.basis i)) i - f.coord (R'.invCoeff k (f.basis i)) i) := by
    rw [← Finset.sum_sub_distrib, Fintype.sum_eq_single i fun a ha => by rw [hoff a ha, sub_self]]
    ring
  have hck : f.theta i ^ (1 - (G : ℤ)) * (k : ℂ) *
      (f.coord (R.invCoeff k (f.basis i)) i - f.coord (R'.invCoeff k (f.basis i)) i) = 0 := by
    linear_combination h1 - h2 + (f.theta i ^ (1 - (G : ℤ))) * hμμ + hμsum -
      (f.coord (R.invCoeff k (f.basis i)) i - f.coord (R'.invCoeff k (f.basis i)) i) * h0
  refine sub_eq_zero.1 ((mul_eq_zero.1 hck).resolve_left (mul_ne_zero ?_ ?_))
  · exact zpow_ne_zero _ (f.theta_ne_zero i)
  · exact_mod_cast Nat.one_le_iff_ne_zero.1 hk

end StableMappingClass.Recon
