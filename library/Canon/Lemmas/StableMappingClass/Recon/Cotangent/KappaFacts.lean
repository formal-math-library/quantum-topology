/-
The facts about the classes `κ` used for the translates.
-/
import Canon.Lemmas.StableMappingClass.Recon.Assembly.Duality
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.KappaGluing
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.SectionLaws
import Canon.Lemmas.StableMappingClass.Recon.Semisimple.Translation

/-!
# The classes `∑ w_j κ_j` on Deligne–Mumford data

On Deligne–Mumford data integrals pair perfectly, push-forwards exist and relabelling keeps
integrals.  So the laws of the cotangent classes under gluing and forgetting give the laws of the
combinations of the classes `κ_j` which are used for the translates of semisimple theories.

## Main results

* `StableMappingClass.Recon.pullback_relabel_kappaPoly`, `pullback_glueSep_kappaPoly`,
  `pullback_glueNonsep_kappaPoly`: the pullbacks.
* `StableMappingClass.Recon.kappaFacts_of_isDeligneMumford`: the facts.
-/

open AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli Polynomial

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}}

/-- `∑ w_j κ_j` commutes with every class. -/
theorem commute_kappaPoly (H : IntegralFacts M)
    (hpair : ∀ g n, 2 < 2 * g + n → ∀ a : ComplexCohomology (M.space g n),
      (∀ c, M.integral g n (a * c) = 0) → a = 0) {g n : ℕ} (w : ℂ[X])
    (x : ComplexCohomology (M.space g n)) : Commute (kappaPoly M g n w) x := by
  induction w using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add_left hq
  | monomial j t =>
    rw [kappaPoly_monomial]
    exact (commute_kappaClass H hpair x).smul_left t

variable (hpush : ∀ (g n : ℕ) (h : 2 < 2 * g + n) (α : ComplexCohomology (M.space g (n + 1))),
    ∃ β, IsPushforward (M.forget h) (M.integral g (n + 1)) (M.integral g n) α β)
  (hpair : ∀ g n, 2 < 2 * g + n → ∀ a : ComplexCohomology (M.space g n),
    (∀ c, M.integral g n (a * c) = 0) → a = 0)

include hpush hpair in
/-- `∑ w_j κ_j` is invariant under relabelling. -/
theorem pullback_relabel_kappaPoly (hF : PsiGluingFacts M) (hR : RelabelFacts M) {g n : ℕ}
    (h : 2 < 2 * g + n) (σ : Equiv.Perm (Fin n)) (w : ℂ[X]) :
    ComplexCohomology.pullback (M.relabel (g := g) σ).hom (kappaPoly M g n w) =
      kappaPoly M g n w := by
  induction w using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | monomial j t =>
    rw [kappaPoly_monomial, map_smul, pullback_relabel_kappaClass hpush hpair hF hR j h]

include hpush in
/-- `∑ w_j κ_j` is additive under separating gluing. -/
theorem pullback_glueSep_kappaPoly (hF : PsiGluingFacts M) (hB : GluingBaseChange M)
    {g n g₁ n₁ g₂ n₂ : ℕ} (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n)
    (hs₁ : 2 < 2 * g₁ + (n₁ + 1)) (hs₂ : 2 < 2 * g₂ + (n₂ + 1)) (w : ℂ[X]) :
    ComplexCohomology.pullback (M.glueSep h h').hom (kappaPoly M g n w) =
      ComplexCohomology.pullback
          (ContinuousMap.fst : C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1), M.space g₁ (n₁ + 1)))
          (kappaPoly M g₁ (n₁ + 1) w) +
        ComplexCohomology.pullback
          (ContinuousMap.snd : C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1), M.space g₂ (n₂ + 1)))
          (kappaPoly M g₂ (n₂ + 1) w) := by
  induction w using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add]
    rw [hp, hq, add_add_add_comm]
  | monomial j t =>
    simp only [kappaPoly_monomial, map_smul]
    rw [pullback_glueSep_kappaClass hpush hF hB j h h' hs₁ hs₂, smul_add]

include hpush hpair in
/-- `∑ w_j κ_j` pulls back to itself along non-separating gluing. -/
theorem pullback_glueNonsep_kappaPoly (hF : PsiGluingFacts M) (hB : GluingBaseChange M)
    {g g' n : ℕ} (h : g' + 1 = g) (hs' : 2 < 2 * g' + (n + 2)) (w : ℂ[X]) :
    ComplexCohomology.pullback (M.glueNonsep (n := n) h).hom (kappaPoly M g n w) =
      kappaPoly M g' (n + 2) w := by
  induction w using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | monomial j t =>
    rw [kappaPoly_monomial, kappaPoly_monomial, map_smul,
      pullback_glueNonsep_kappaClass hpush hpair hF hB j h hs']

omit hpush hpair in
/-- **The facts about the classes `κ`** on Deligne–Mumford data, from those about cotangent
classes and forgetting. -/
theorem kappaFacts_of_isDeligneMumford (hM : M.IsDeligneMumford) (hF : PsiGluingFacts M)
    (hG : ForgetFacts M) (hB : GluingBaseChange M) : KappaFacts M := by
  have hsub := subsingleton_space_zero_three hM
  have hI := integralFacts_of_isDeligneMumford hM
  have hpair : ∀ g n, 2 < 2 * g + n → ∀ a : ComplexCohomology (M.space g n),
      (∀ c, M.integral g n (a * c) = 0) → a = 0 :=
    fun _ _ hs _ ha => eq_zero_of_integral_mul hM hs ha
  have hpush : ∀ (g n : ℕ) (h : 2 < 2 * g + n) (α : ComplexCohomology (M.space g (n + 1))),
      ∃ β, IsPushforward (M.forget h) (M.integral g (n + 1)) (M.integral g n) α β :=
    fun _ _ h α => exists_isPushforward_space hM h _ _ α
  have hR := relabelFacts_of_isDeligneMumford hM
  obtain ⟨e, -⟩ := id hM
  obtain ⟨B, -⟩ := exists_threePointedSphere
  exact ⟨fun _ _ => commute_kappaPoly hI hpair,
    fun _ _ h => isPushforward_markProduct hM hF hG ((e 0 3).symm (.mk B)) hpush hpair h,
    fun _ _ h σ => pullback_relabel_kappaPoly hpush hpair hF hR h σ,
    fun _ _ h => pullback_forget_kappaPoly hM hF hG ((e 0 3).symm (.mk B)) hpush hpair h,
    fun _ _ _ _ _ _ h h' hs₁ hs₂ => pullback_glueSep_kappaPoly hpush hF hB h h' hs₁ hs₂,
    fun _ _ _ h hs => pullback_glueNonsep_kappaPoly hpush hpair hF hB h hs⟩

end StableMappingClass.Recon
