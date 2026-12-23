import Canon.Lemmas.Supplements.UnitalCohFT.EulerSphere
import Canon.Lemmas.Supplements.UnitalCohFT.PushForward
import Canon.Lemmas.StableMappingClass.Recon.Assembly.Classification
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.KappaFacts
import Canon.Lemmas.StableMappingClass.Recon.Detection.NodeEuler
import Canon.Lemmas.StableMappingClass.Recon.Detection.Semisimple
import Canon.Lemmas.StableMappingClass.Recon.Detection.StarClass
import Canon.Lemmas.StableMappingClass.Recon.Semisimple.StableVariations

/-!
# Homogeneity is the recursion of the Euler field

A semisimple theory `R(Tω)` is homogeneous exactly when `μ(1) = 0` and
`[r, R_{k+1}] + (μ - δ/2 + k) R_k = 0` for every `k`.  For the converse, the part of least degree of
the defect of homogeneity is tangent to the underlying topological theory.  In degree zero it is
determined by `M(0, 3)`, and in a positive degree by its coefficients on the smooth curves of large
genus with two points, where the recursion makes it zero.

## Main results

* `Supplements.CohFT.IsVariation.isTangentFamily`: the part of least degree of a variation.
* `Supplements.CohFT.eulerDefect_eq_zero`: the defect vanishes if the recursion holds.
* `Supplements.CohFT.isPushforward_of_recursion`: the equation of homogeneity.
* `Supplements.CohFT.isHomogeneous_iff_recursion`: the characterisation.
-/

open DirectSum AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli
open StableMappingClass StableMappingClass.Recon FurtherTheory.CohFT

noncomputable section

namespace Supplements.CohFT

variable {M : ModuliIntersectionData.{1}} {V : Type} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {F : UnitalCohFT M V}

/-- **The part of least degree of a variation is tangent** to the underlying topological theory. -/
theorem IsVariation.isTangentFamily {E : MultilinearClasses M V} (hE : IsVariation F E)
    (f : Frame F) {q : ℕ} (h : ∀ p < q, ∀ g n, 1 ≤ n → 2 < 2 * g + n → ∀ v,
      degreePart (M.space g n) p (E g n v) = 0) :
    IsTangentFamily F.pairing F.pairing_nondegenerate (fun g _ => f.tqftValue g) q fun g n =>
      (degreePart (M.space g n) q).compMultilinearMap (E g n) where
  isPureDegree g n _ v := isPureDegree_degreePart q _
  relabel g n hs σ v := by
    simp only [LinearMap.compMultilinearMap_apply]
    rw [← degreePart_pullback, hE.relabel g n hs]
  glueNonsep g g' n hg h0 hs m b v := by
    simp only [LinearMap.compMultilinearMap_apply]
    rw [← degreePart_pullback, hE.glueNonsep g g' n hg hs m b, map_sum]
  glueSep g n g₁ n₁ g₂ n₂ hg hn h₁ h₂ m b v := by
    simp only [LinearMap.compMultilinearMap_apply]
    rw [← degreePart_pullback, hE.glueSep g n g₁ n₁ g₂ n₂ hg hn h₁ h₂ m b, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have H := intersectionFacts_of_isDeligneMumford F.isDeligneMumford
    have h1 : ∀ u, degreePart _ 0 (F.omega g₁ (n₁ + 1) u) = f.tqftValue g₁ u • 1 :=
      H.hasTQFTValues f g₁ (n₁ + 1) h₁
    have h2 : ∀ u, degreePart _ 0 (F.omega g₂ (n₂ + 1) u) = f.tqftValue g₂ u • 1 :=
      H.hasTQFTValues f g₂ (n₂ + 1) h₂
    rw [map_add, pairClass, pairClass, degreePart_mul, degreePart_mul,
      Finset.sum_eq_single (q, 0) ?_ ?_, Finset.sum_eq_single (0, q) ?_ ?_]
    · simp only [degreePart_pullback, h1, h2, map_smul, map_one, mul_smul_comm, smul_mul_assoc,
        one_mul, mul_one]
    · rintro ⟨p₁, p₂⟩ hp hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      simp only [ne_eq, Prod.mk.injEq, not_and] at hne
      simp only at hp
      rw [degreePart_pullback (q := p₂), h p₂ (by omega) g₂ (n₂ + 1) (by omega) h₂, map_zero,
        mul_zero]
    · exact fun hmem => absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add q)) hmem
    · rintro ⟨p₁, p₂⟩ hp hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      simp only [ne_eq, Prod.mk.injEq, not_and] at hne
      simp only at hp
      rw [degreePart_pullback (q := p₁), h p₁ (by omega) g₁ (n₁ + 1) (by omega) h₁, map_zero,
        zero_mul]
    · exact fun hmem => absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (add_zero q)) hmem

omit [FiniteDimensional ℂ V] in
/-- **A tangent family of degree zero is determined by `M(0, 3)`**: every curve degenerates to
spheres with three points. -/
theorem eq_zero_of_zero_three {η : LinearMap.BilinForm ℂ V} {hη : η.Nondegenerate}
    {w : ∀ _g n : ℕ, (Fin n → V) → ℂ} {Δ : MultilinearClasses M V}
    (hΔ : IsTangentFamily η hη w 0 Δ) (H : IntersectionFacts M) (h3 : ∀ v, Δ 0 3 v = 0)
    {r : ℕ} (b : Module.Basis (Fin r) ℂ V)
    {g n : ℕ} (hn : 1 ≤ n) (h : 2 < 2 * g + n) (v : Fin n → V) : Δ g n v = 0 := by
  induction hN : 3 * g + n using Nat.strong_induction_on generalizing g n with
  | _ N ih =>
    subst hN
    by_cases h3' : 3 * g + n = 3
    · obtain ⟨rfl, rfl⟩ : g = 0 ∧ n = 3 := by omega
      exact h3 v
    obtain ⟨a, ha⟩ := hΔ.isPureDegree g n h v
    refine eq_of_valueAt_eq ?_ ?_ fun x => ?_
    · exact (hΔ.isPureDegree g n h v).degreePart_eq 0
    · exact map_zero _
    obtain ⟨y, hy, hyx⟩ := H.exists_boundary_joined g n (by omega) x
    rw [map_zero, ← valueAt_congr hyx]
    simp only [ModularGluingData.boundary, Set.mem_union, Set.mem_iUnion, Set.mem_range] at hy
    rcases hy with ⟨g₁, n₁, g₂, n₂, hg, hn', σ, p, rfl⟩ | ⟨g', hg, σ, p, rfl⟩
    · have hs₁ : 2 < 2 * g₁ + (n₁ + 1) := H.stable_of_nonempty g₁ (n₁ + 1) ⟨p.1⟩
      have hs₂ : 2 < 2 * g₂ + (n₂ + 1) := H.stable_of_nonempty g₂ (n₂ + 1) ⟨p.2⟩
      show ComplexCohomology.valueAt ((M.relabel σ).hom ((M.glueSep hg hn').hom p)) _ = _
      rw [← valueAt_pullback (M.relabel σ).hom, hΔ.relabel g n h,
        ← valueAt_pullback (M.glueSep hg hn').hom,
        hΔ.glueSep g n g₁ n₁ g₂ n₂ hg hn' hs₁ hs₂ r b, Finset.sum_eq_zero, map_zero]
      intro i _
      rw [ih _ (by omega) (by omega) hs₁ _ rfl, ih _ (by omega) (by omega) hs₂ _ rfl, map_zero,
        map_zero, smul_zero, smul_zero, add_zero]
    · have hs : 2 < 2 * g' + (n + 2) := H.stable_of_nonempty g' (n + 2) ⟨p⟩
      show ComplexCohomology.valueAt ((M.relabel σ).hom ((M.glueNonsep hg).hom p)) _ = _
      rw [← valueAt_pullback (M.relabel σ).hom, hΔ.relabel g n h,
        ← valueAt_pullback (M.glueNonsep hg).hom,
        hΔ.glueNonsep g g' n hg hn hs r b, Finset.sum_eq_zero, map_zero]
      intro i _
      exact ih _ (by omega) (by omega) hs _ rfl

variable {R : RMatrix F.pairing} {μ : Module.End ℂ V} {δ : ℂ} {r : V} {Θ : M.ClassFamily V}
  (hΘ : M.IsTranslation (R.translationCoeff F.unit) (fun g n => ⇑(F.degreeZero.omega g n)) Θ)
  (hΩ : M.IsRMatrixAction F.pairing_nondegenerate R Θ (fun g n => ⇑(F.omega g n)))

/-- Pull-back to the curves with one point is injective, as `ψ` pushes forward to `2g - 2`. -/
theorem eq_zero_of_pullback_forget_eq_zero (hM : M.IsDeligneMumford) {g : ℕ} (h : 2 < 2 * g + 0)
    {x : ComplexCohomology (M.space g 0)}
    (hx : ComplexCohomology.pullback (M.forget h) x = 0) : x = 0 := by
  have hF := (gluingCalculus_of_isDeligneMumford hM).toPsiGluingFacts
  have h0 := IsPushforward.projection
    (isPushforward_kappaClass M (j := 0) h (exists_isPushforward_space hM h _ _ _)) x
  rw [hx, mul_zero, kappaClass_zero_eq hM hF (forgetFacts_of_isDeligneMumford hM)
    (gluingBaseChange_of_isDeligneMumford hM) h, smul_mul_assoc, one_mul] at h0
  have h1 := IsPushforward.unique
    ((intersectionFacts_of_isDeligneMumford hM).eq_zero_of_integral_mul g 0 h) h0
    (β' := 0) fun y => by rw [zero_mul, zero_mul, map_zero, map_zero]
  refine (smul_eq_zero.1 h1).resolve_left fun hc => ?_
  have : ((2 * g : ℕ) : ℂ) = (2 : ℕ) := by push_cast at hc ⊢; linear_combination hc
  have := Nat.cast_injective this
  omega

/-- Coefficient functionals exist in arbitrarily large genus. -/
theorem exists_isStableCoefficient_ge (hM : M.IsDeligneMumford) (hfree : HasFreeClasses M)
    (N G₁ : ℕ) : ∃ G ≥ G₁, ∃ (z : ℂ) (φ : ℕ → ℕ → ComplexCohomology (M.space G 2) →ₗ[ℂ] ℂ),
      IsStableCoefficient M G z N φ := by
  obtain ⟨G₀, hG₀⟩ := hfree.exists_free N
  let G := max (max G₀ (N + 1)) G₁
  obtain ⟨hinj, hgen⟩ := hG₀ G (by omega) 2 (by omega) (by omega)
  have H := intersectionFacts_of_isDeligneMumford hM
  have hκ := fun j => isPureDegree_kappaClass H.toIntegralFacts H.eq_zero_of_integral_mul j G 2
  obtain ⟨z, hz⟩ := exists_kappa_zero_eq (hκ 0) (hgen 0 (Nat.zero_le _))
  exact ⟨G, by omega, z, exists_isStableCoefficient (by omega) hκ hinj hgen hz⟩

section Coefficient

variable {G : ℕ} {z : ℂ} {N : ℕ} {φ : ℕ → ℕ → ComplexCohomology (M.space G 2) →ₗ[ℂ] ℂ}
  (hφ : IsStableCoefficient M G z N φ)

include hΘ hΩ hφ

/-- The coefficients of the defect. -/
theorem apply_eulerDefect (f : Frame F) {k : ℕ} (hk : k + 1 ≤ N) (v w : V) :
    φ k 0 (eulerDefect F μ δ r G 2 ![v, w]) = (k : ℂ) * f.tqftValue G ![R.invCoeff k v, w] +
        homogeneityValue f G z R.invCoeff (R.translationCoeff F.unit 2) k v w r -
      (((G : ℂ) - 1) * δ * f.tqftValue G ![R.invCoeff k v, w] +
        (f.tqftValue G ![R.invCoeff k (μ v), w] + f.tqftValue G ![R.invCoeff k v, μ w])) := by
  have hM := F.isDeligneMumford
  have Hx := intersectionFacts_of_isDeligneMumford hM
  have hF := (gluingCalculus_of_isDeligneMumford hM).toPsiGluingFacts
  have hG := forgetFacts_of_isDeligneMumford hM
  have hS := strataFacts_of_isDeligneMumford hM
  obtain ⟨pt⟩ := Hx.pathConnectedSpace_zero_three.nonempty
  have := Hx.subsingleton_zero_three
  have hlt := hφ.lt
  have hst : 2 < 2 * G + 2 := by omega
  have hu : ∀ i, (Fin.snoc (α := fun _ => V) ![v, w] r : Fin 3 → V) i = ![v, w, r] i :=
    fun i => by fin_cases i <;> rfl
  have hu0 : Function.update ![v, w] 0 (μ (![v, w] 0)) = ![μ v, w] := by
    funext i; fin_cases i <;> simp
  have hu1 : Function.update ![v, w] 1 (μ (![v, w] 1)) = ![v, μ w] := by
    funext i; fin_cases i <;> simp
  have hact : ∀ a b, a + b ≤ N → ∀ u : Fin 2 → V, φ a b (F.omega G 2 u) =
      f.tqftValue G ![R.invCoeff a (u 0), R.invCoeff b (u 1)] := fun a b h u =>
    hφ.apply_action hM hF hG Hx pt hS.exists_pushforward f hΘ hΩ h u
  rw [eulerDefect_apply, Fin.sum_univ_two, hu0, hu1, map_sub, map_add, map_add, map_add, map_smul,
    smul_eq_mul, hact k 0 (by omega), hact k 0 (by omega),
    ← hφ.apply_degreePart k 0 (by omega) (ComplexCohomology.halfDegree _ _), Nat.add_zero,
    degreePart_halfDegree, map_smul, smul_eq_mul,
    show φ k 0 (degreePart (M.space G 2) (2 * k) (F.omega G 2 ![v, w])) =
      φ k 0 (F.omega G 2 ![v, w]) from hφ.apply_degreePart k 0 (by omega) _,
    hact k 0 (by omega), hact k 0 (by omega), funext hu,
    hφ.apply_push_action Hx hM hF hG hS pt hΘ hΩ f (isForgetMap_forgetPush hM hst) hk,
    pullback_sectionMap_omega_zero f hst pt, pullback_sectionMap_omega_one f hst pt,
    hact (k + 1) 0 (by omega), hact k 1 (by omega)]
  simp [homogeneityValue, invCoeff_zero, add_assoc]

/-- **The coefficient of `ψ₁^k` of the defect** is that of a part of degree zero. -/
theorem apply_eulerDefect_eq (f : Frame F)
    (h1 : ∀ x, μ x = (δ / 2) • x + (F.mul r (R.invCoeff 1 x) - R.invCoeff 1 (F.mul r x))) {k : ℕ}
    {v : V} (hv : (k : ℂ) • R.invCoeff k v + F.mul r (R.invCoeff (k + 1) v) -
        R.invCoeff (k + 1) (F.mul r v) - R.invCoeff k (μ v) + (δ / 2) • R.invCoeff k v = 0)
    (hk : k + 1 ≤ N) (w : V) :
    φ k 0 (eulerDefect F μ δ r G 2 ![v, w]) =
      φ 0 0 (eulerDefect F μ δ r G 2 ![R.invCoeff k v, w]) := by
  have hhv : ∀ x, f.handleVector 0 ![x, r] = F.mul r x := fun x => f.coord.injective <| by
    rw [coord_handleVector_two, coord_mul, mul_comm]
  rw [apply_eulerDefect hΘ hΩ hφ f hk, apply_eulerDefect hΘ hΩ hφ f (by omega), ← sub_eq_zero]
  set y := R.invCoeff k v with hy
  simp only [homogeneityValue_eq_sum, invCoeff_zero, Module.End.one_apply, Nat.cast_zero,
    zero_mul, zero_add, f.tqftValue_two, Finset.mul_sum, ← Finset.sum_add_distrib, hhv, ← hy,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun a _ => ?_
  have hμa : f.coord (μ y) a = δ / 2 * f.coord y a + f.coord r a * f.coord (R.invCoeff 1 y) a -
      f.coord (R.invCoeff 1 (F.mul r y)) a := by
    rw [h1 y]
    simp only [map_add, map_sub, map_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      coord_mul, Pi.mul_apply]
    ring
  have hva := congrFun (congrArg f.coord hv) a
  simp only [map_add, map_sub, map_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    coord_mul, Pi.mul_apply, map_zero, Pi.zero_apply] at hva
  rw [hμa]
  linear_combination f.theta a ^ (1 - (G : ℤ)) * f.coord w a * hva

end Coefficient

section Converse

variable (hfree : HasFreeClasses M) (f : Frame F) (hμ : μ F.unit = 0)
  (hR : ∀ (k : ℕ) (x : V), F.mul r (PowerSeries.coeff (k + 1) R.series x) -
      PowerSeries.coeff (k + 1) R.series (F.mul r x) +
    (μ (PowerSeries.coeff k R.series x) +
      ((k : ℂ) - δ / 2) • PowerSeries.coeff k R.series x) = 0) {g n : ℕ}

include hΘ hΩ hfree f hμ hR

/-- The defect vanishes where there is a marked point. -/
theorem eulerDefect_eq_zero_of_pos (hn : 1 ≤ n) (h : 2 < 2 * g + n) (v : Fin n → V) :
    eulerDefect F μ δ r g n v = 0 := by
  have hM := F.isDeligneMumford
  have Hx := intersectionFacts_of_isDeligneMumford hM
  have C := gluingCalculus_of_isDeligneMumford hM
  have hF := C.toPsiGluingFacts
  have hG := forgetFacts_of_isDeligneMumford hM
  have hB := gluingBaseChange_of_isDeligneMumford hM
  have hst := hasStableVariations_of_facts hM Hx hF hG (kappaFacts_of_isDeligneMumford hM hF hG hB)
    hfree (isNodeDivisible_of_gluingCalculus hM C) f
  have hw := pairing_operator_add_of_recursion hR
  have h1 := apply_of_recursion hR
  have hV := isVariation_eulerDefect F r hw
  refine ext_degreePart fun q => ?_
  rw [map_zero]
  induction q using Nat.strong_induction_on generalizing g n with
  | _ q ih =>
    have hΔ := hV.isTangentFamily f (q := q) fun p hp g n hn h v => ih p hp hn h v
    obtain rfl | hq := Nat.eq_zero_or_pos q
    · refine eq_zero_of_zero_three hΔ Hx (fun v => ?_) f.basis hn h v
      rw [LinearMap.compMultilinearMap_apply, eulerDefect_zero_three hΘ hΩ f hw h1 hμ,
        _root_.zero_apply, map_zero]
    refine detectsTangentFamilies_of_hasStarEulerClasses f hM
      (hasStarEulerClasses_of_gluingCalculus hM C hfree) q _ hΔ ?_ g n hn h v
    obtain ho | he := (Nat.even_or_odd q).symm
    · exact hst.odd _ _ hΔ ho
    obtain ⟨k, rfl⟩ : ∃ k, q = 2 * (k + 1) := by
      obtain ⟨k, hk⟩ := he
      exact ⟨k - 1, by omega⟩
    obtain ⟨δ', -, G₀, hG₀⟩ := hst.even k _ hΔ ⟨2, fun G _ h v => by
      simp only [LinearMap.compMultilinearMap_apply, ← degreePart_pullback]
      rw [eulerDefect_snoc_unit F hμ δ r h]⟩
    have hz : δ' = 0 := LinearMap.ext fun x => by
      obtain ⟨G, hG₁, z, φ, hφ⟩ := exists_isStableCoefficient_ge hM hfree (k + 2) G₀
      have := hφ.lt
      refine eq_zero_of_tqftValue_two f G fun w => ?_
      have hl : φ (k + 1) 0 (degreePart (M.space G 2) (2 * (k + 1))
          (eulerDefect F μ δ r G 2 ![x, w])) = 0 := by
        refine (hφ.apply_degreePart (k + 1) 0 (by omega) _).trans ?_
        rw [apply_eulerDefect_eq hΘ hΩ hφ f h1 (invCoeff_recursion_of_recursion hR (k + 1) x)
          (by omega), ← hφ.apply_degreePart 0 0 (by omega),
          ih _ (by omega) (by norm_num) (by omega), map_zero]
      have e := hφ.congr (a := k + 1) (b := 0) (by omega)
        (hG₀ G hG₁ 2 (by norm_num) ![x, w])
      have e₀ := hφ.apply_psiClass_pow (k + 1) 0 (k + 1) 0 (by omega)
      have e₁ := hφ.apply_psiClass_pow 0 (k + 1) (k + 1) 0 (by omega)
      have e₂ := hφ.kappa_mul (k + 1) 0 (by omega) (k + 1) (by omega) 1
      rw [pow_zero, mul_one, if_pos ⟨rfl, rfl⟩] at e₀
      rw [pow_zero, one_mul, if_neg (by omega)] at e₁
      rw [mul_one] at e₂
      have hu : Function.update ![x, w] 0 (δ' (![x, w] 0)) = ![δ' x, w] := by
        funext i; fin_cases i <;> simp
      rw [LinearMap.compMultilinearMap_apply, hl, firstVariation, map_sub, map_smul, e₂,
        Fin.sum_univ_two, map_add, map_smul, map_smul, e₀, e₁, hu] at e
      simpa using e.symm
    have h0 : ∀ (G : ℕ) {m : ℕ} (v : Fin m → V) i, v i = 0 → f.tqftValue G v = 0 :=
      fun G _ v i hi => Finset.sum_eq_zero fun a _ => mul_eq_zero_of_right _
        (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, map_zero, Pi.zero_apply]))
    refine ⟨G₀, fun G hG m hm v => ?_⟩
    rw [hG₀ G hG m hm v, firstVariation, hz, LinearMap.zero_apply,
      h0 G _ (Fin.last m) (Fin.snoc_last _ _), zero_smul, sub_zero, Finset.sum_eq_zero, map_zero]
    exact fun a _ => by
      rw [LinearMap.zero_apply, h0 G _ a (Function.update_self _ _ _), zero_smul]

/-- **The defect vanishes** if the recursion holds. -/
theorem eulerDefect_eq_zero (h : 2 < 2 * g + n) (v : Fin n → V) :
    eulerDefect F μ δ r g n v = 0 := by
  obtain rfl | hn := Nat.eq_zero_or_pos n
  swap
  · exact eulerDefect_eq_zero_of_pos hΘ hΩ hfree f hμ hR hn h v
  refine eq_zero_of_pullback_forget_eq_zero F.isDeligneMumford h ?_
  rw [← eulerDefect_snoc_unit F hμ δ r h]
  exact eulerDefect_eq_zero_of_pos hΘ hΩ hfree f hμ hR le_rfl (by omega) _

/-- **The equation of homogeneity** if the recursion holds. -/
theorem isPushforward_of_recursion (h : 2 < 2 * g + n) (v : Fin n → V) :
    IsPushforward (M.forget h) (M.integral g (n + 1)) (M.integral g n)
      (F.omega g (n + 1) (Fin.snoc v r)) ((((g : ℂ) - 1) * δ) • F.omega g n v +
        ∑ i, F.omega g n (Function.update v i (μ (v i))) -
          ComplexCohomology.halfDegree (M.space g n) (F.omega g n v)) := by
  have h0 := eulerDefect_eq_zero hΘ hΩ hfree f hμ hR h v
  rw [eulerDefect_apply, sub_eq_zero] at h0
  rw [← h0, add_sub_cancel_left]
  exact isForgetMap_forgetPush F.isDeligneMumford h _

end Converse

include hΘ hΩ

/-- **Homogeneity is the recursion of the Euler field**: a semisimple theory `R(Tω)` is homogeneous
exactly when `μ(1) = 0` and `[r, R_{k+1}] + (μ - δ/2 + k) R_k = 0` for every `k`. -/
theorem isHomogeneous_iff_recursion (hfree : HasFreeClasses M) (hs : F.IsSemisimple) :
    F.IsHomogeneous μ δ r ↔ μ F.unit = 0 ∧
      ∀ (k : ℕ) (x : V), F.mul r (PowerSeries.coeff (k + 1) R.series x) -
          PowerSeries.coeff (k + 1) R.series (F.mul r x) +
        (μ (PowerSeries.coeff k R.series x) +
          ((k : ℂ) - δ / 2) • PowerSeries.coeff k R.series x) = 0 := by
  have hM := F.isDeligneMumford
  have Hx := intersectionFacts_of_isDeligneMumford hM
  obtain ⟨f⟩ := exists_frame Hx.pathConnectedSpace_zero_three hs
  exact ⟨fun hF => ⟨operator_unit_eq_zero hM hF, coeff_recursion hΘ hΩ hM hfree f hF⟩,
    fun ⟨hμ, hR⟩ => isHomogeneous_iff_isPushforward.2 fun _ _ h v =>
      isPushforward_of_recursion hΘ hΩ hfree f hμ hR h v⟩

end Supplements.CohFT
