/-
The term without edges of an action, pushed down by forgetting a third point.
-/
import Canon.Lemmas.StableMappingClass.Recon.Givental.Forget

/-!
# The term without edges

Let `S = R⁻¹`.  The term without edges of an action on `M(G, 3)` at `(v, w, r)` has, pushed down,
the coefficient `ω(S_{k+1}v, w, r) + ω(S_kv, S_1w, r) + κ₀(ω(S_kv, w, S_1r) + ω(S_kv, w, r, T_2))`
of `ψ₁^k`; it has none of the coefficients that the sections see.

## Main definitions

* `StableMappingClass.Recon.edgelessClass M R Θ u`: the term without edges.

## Main results

* `IsStableCoefficient.apply_push_edgelessClass`: the coefficient.
* `IsStableCoefficient.apply_sectionMap_edgelessClass`: none on the sections.
-/

open DirectSum AlgebraicTopology Finset ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- The term without edges of an action on `M(G, 3)`. -/
def edgelessClass (M : ModuliIntersectionData.{1}) {η : LinearMap.BilinForm ℂ V} (R : RMatrix η)
    (Θ : M.ClassFamily V) {G : ℕ} (u : Fin 3 → V) : ComplexCohomology (M.space G 3) :=
  ∑ c : Fin 3 → Fin (3 * G + 3 - 2),
    Θ G 3 (fun a => R.invCoeff (c a) (u a)) * psiProduct M fun a => (c a : ℕ)

variable {M : ModuliIntersectionData.{1}}

/-- A product of three powers. -/
theorem psiProduct_three {G : ℕ} (c : Fin 3 → ℕ) :
    psiProduct M (g := G) c = M.psiClass (0 : Fin 3) ^ c 0 * M.psiClass (1 : Fin 3) ^ c 1 *
      M.psiClass (2 : Fin 3) ^ c 2 := by
  simp [psiProduct, List.ofFn_succ, mul_assoc]

variable {G : ℕ} {hG2 : 2 < 2 * G + 2} {z : ℂ} {N : ℕ}
  {φ : ℕ → ℕ → ComplexCohomology (M.space G 2) →ₗ[ℂ] ℂ} (hφ : IsStableCoefficient M G z N φ)
  {Q : ComplexCohomology (M.space G 3) →ₗ[ℂ] ComplexCohomology (M.space G 2)}
  (H : IntersectionFacts M) (hM : M.IsDeligneMumford) (hF : PsiGluingFacts M) (hG : ForgetFacts M)
  (pt : M.space 0 3)
  (hpush : ∀ (g n : ℕ) (h : 2 < 2 * g + n) (α : ComplexCohomology (M.space g (n + 1))),
    ∃ β, IsPushforward (M.forget h) (M.integral g (n + 1)) (M.integral g n) α β)
  {F : UnitalCohFT M V} {R : RMatrix F.pairing} {Θ : M.ClassFamily V}
  (hΘ : M.IsTranslation (R.translationCoeff F.unit) (fun g n => ⇑(F.degreeZero.omega g n)) Θ)
  (f : Frame F)

include H in
/-- Push-forward by forgetting one point lowers the degree by two. -/
theorem IsForgetMap.degreePart_apply {g n : ℕ} {h : 2 < 2 * g + n}
    {P : ComplexCohomology (M.space g (n + 1)) →ₗ[ℂ] ComplexCohomology (M.space g n)}
    (hP : IsForgetMap M h P) (q : ℕ) (x : ComplexCohomology (M.space g (n + 1))) :
    degreePart (M.space g n) q (P x) = P (degreePart (M.space g (n + 1)) (q + 2) x) := by
  have h1 : IsPushforward (M.forgetMany h 1) (M.integral g (n + 1)) (M.integral g n) x (P x) :=
    hP x
  have h2 : IsPushforward (M.forgetMany h 1) (M.integral g (n + 1)) (M.integral g n)
      (degreePart (M.space g (n + 1)) (q + 2) x) (P (degreePart (M.space g (n + 1)) (q + 2) x)) :=
    hP _
  exact H.pushforward_unique (isPushforward_degreePart H h1 q) h2

include hφ H hM hF hG pt hpush hΘ f

/-- **The coefficient of the term without edges.** -/
theorem IsStableCoefficient.apply_push_edgelessClass (hQ : IsForgetMap M hG2 Q) {k : ℕ}
    (hk : k + 1 ≤ N) (u : Fin 3 → V) :
    φ k 0 (Q (edgelessClass M R Θ u)) =
      f.tqftValue G ![R.invCoeff (k + 1) (u 0), u 1, u 2] +
        f.tqftValue G ![R.invCoeff k (u 0), R.invCoeff 1 (u 1), u 2] +
        z * f.tqftValue G ![R.invCoeff k (u 0), u 1, R.invCoeff 1 (u 2)] +
        z * f.tqftValue G (Fin.snoc ![R.invCoeff k (u 0), u 1, u 2]
          (R.translationCoeff F.unit 2)) := by
  have hlt := hφ.lt
  have hT : ∀ j < 2, R.translationCoeff F.unit j = 0 := fun j hj =>
    translationCoeff_of_lt_two R F.unit hj
  have hst : 2 < 2 * G + 3 := by omega
  let idx : ∀ a b c : ℕ, a + b + c ≤ k + 1 → Fin 3 → Fin (3 * G + 3 - 2) := fun a b c h =>
    ![⟨a, by omega⟩, ⟨b, by omega⟩, ⟨c, by omega⟩]
  let cA := idx (k + 1) 0 0 le_rfl
  let cB := idx k 1 0 le_rfl
  let cC := idx k 0 1 le_rfl
  let cO := idx k 0 0 (by omega)
  have hne : cA ≠ cB ∧ cA ≠ cC ∧ cA ≠ cO ∧ cB ≠ cC ∧ cB ≠ cO ∧ cC ≠ cO := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro e <;>
      have e0 := congrArg Fin.val (congrFun e 0) <;>
      have e1 := congrArg Fin.val (congrFun e 1) <;>
      have e2 := congrArg Fin.val (congrFun e 2) <;>
      simp [cA, cB, cC, cO, idx] at e0 e1 e2
  let term : (Fin 3 → Fin (3 * G + 3 - 2)) → ℂ := fun c =>
    φ k 0 (Q (Θ G 3 (fun a => R.invCoeff (c a) (u a)) * psiProduct M fun a => (c a : ℕ)))
  have hterm : ∀ c : Fin 3 → Fin (3 * G + 3 - 2), term c =
      if (c 0 : ℕ) + c 1 + c 2 = k + 1 then
        f.tqftValue G (fun a => R.invCoeff (c a) (u a)) *
          (if (c 2 : ℕ) = 0 ∧ (c 1 : ℕ) ≤ 1 then 1
            else if (c 2 : ℕ) = 1 ∧ (c 1 : ℕ) = 0 then z else 0)
      else if (c 0 : ℕ) + c 1 + c 2 = k then
        f.tqftValue G (Fin.snoc (fun a => R.invCoeff (c a) (u a)) (R.translationCoeff F.unit 2)) *
          (if (c 1 : ℕ) = 0 ∧ (c 2 : ℕ) = 0 then z else 0)
      else 0 := by
    intro c
    simp only [term]
    rw [← hφ.apply_degreePart k 0 (by omega), hQ.degreePart_apply H,
      degreePart_mul_of_isPureDegree (isPureDegree_psiProduct M _),
      show ∑ a, (c a : ℕ) * 2 = 2 * ((c 0 : ℕ) + c 1 + c 2) by rw [Fin.sum_univ_three]; omega,
      psiProduct_three]
    set s := (c 0 : ℕ) + c 1 + c 2 with hs
    rcases lt_trichotomy s k with hlt' | heq | hgt
    · rw [if_pos (by omega), if_neg (by omega), if_neg (by omega),
        show 2 * (k + 0) + 2 - 2 * s = 2 * (k + 1 - s) by omega]
      exact hφ.apply_push_kappaSpan H hpush hM hF hG pt hQ (by omega) (by omega) _ _ _
        (degreePart_translation_mem_kappaSpan hM hF hG H pt hpush hT hΘ f hst _ _)
    · rw [if_pos (by omega), if_neg (by omega), if_pos heq,
        show 2 * (k + 0) + 2 - 2 * s = 2 by omega,
        degreePart_translation_two hM hF hG H pt hpush hT hΘ f hst (by omega), smul_mul_assoc,
        map_smul, map_smul, smul_eq_mul,
        hφ.apply_push_kappa_one H hpush hM hF hG pt hQ (by omega) _ _ _ heq]
    · rcases Nat.lt_or_ge (k + 1) s with hbig | hle
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), map_zero, map_zero]
      · rw [if_pos (by omega), if_pos (by omega),
          show 2 * (k + 0) + 2 - 2 * s = 0 by omega,
          degreePart_translation_zero H f hT hΘ hst, smul_mul_assoc, one_mul, map_smul, map_smul,
          smul_eq_mul,
          hφ.apply_push_psiClass_pow H hpush hM hF hG pt hQ (by omega) _ _ _ (by omega)]
  rw [edgelessClass, map_sum, map_sum]
  show ∑ c, term c = _
  rw [← Finset.sum_subset (Finset.subset_univ ({cA, cB, cC, cO} : Finset _))]
  · obtain ⟨hAB, hAC, hAO, hBC, hBO, hCO⟩ := hne
    rw [Finset.sum_insert (by simp [hAB, hAC, hAO]), Finset.sum_insert (by simp [hBC, hBO]),
      Finset.sum_insert (by simp [hCO]), Finset.sum_singleton, hterm, hterm, hterm, hterm]
    have ev : ∀ a b c h, (fun i => R.invCoeff (idx a b c h i) (u i)) =
        ![R.invCoeff a (u 0), R.invCoeff b (u 1), R.invCoeff c (u 2)] := fun a b c h =>
      funext fun i => by fin_cases i <;> rfl
    simp only [cA, cB, cC, cO, ev]
    simp [idx, invCoeff_zero]
    ring
  · intro c _ hc
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    rw [hterm]
    have hcase : ∀ a b e h, (c 0 : ℕ) = a → (c 1 : ℕ) = b → (c 2 : ℕ) = e → c = idx a b e h :=
      fun a b e h h0 h1 h2 => funext fun i => Fin.ext (by fin_cases i <;> assumption)
    split_ifs with h1 h2 h3 h4 h5
    · exfalso
      rcases (show (c 1 : ℕ) = 0 ∨ (c 1 : ℕ) = 1 by omega) with hb | hb
      · exact hc.1 (hcase (k + 1) 0 0 le_rfl (by omega) hb h2.1)
      · exact hc.2.1 (hcase k 1 0 le_rfl (by omega) hb h2.1)
    · exact absurd (hcase k 0 1 le_rfl (by omega) h3.2 h3.1) hc.2.2.1
    · exact mul_zero _
    · exact absurd (hcase k 0 0 (by omega) (by omega) h5.1 h5.2) hc.2.2.2
    · exact mul_zero _
    · rfl

omit Q

/-- **The sections do not see the coefficients looked at there.** -/
theorem IsStableCoefficient.apply_sectionMap_edgelessClass (i : Fin 2) {a b : ℕ} (h : a + b ≤ N)
    (hi : if i = 0 then a ≠ 0 else b ≠ 0) (hst2 : 2 < 2 * G + 2) (u : Fin 3 → V) :
    φ a b (ComplexCohomology.pullback (sectionMap M (g := G) (m := 1) i pt)
      (edgelessClass M R Θ u)) = 0 := by
  have := H.subsingleton_zero_three
  have hlt := hφ.lt
  have hT : ∀ j < 2, R.translationCoeff F.unit j = 0 := fun j hj =>
    translationCoeff_of_lt_two R F.unit hj
  have hs := pullback_sectionMap_psiClass_self hF (g := G) (m := 1) hst2 i pt
  have hl := pullback_sectionMap_psiClass_last hF (g := G) (m := 1) hst2 i pt
  have hmem : ∀ {d : ℕ} {x : ComplexCohomology (M.space G 3)}, x ∈ kappaSpan M G 3 d →
      ComplexCohomology.pullback (sectionMap M (g := G) (m := 1) i pt) x ∈ kappaSpan M G 2 d := by
    intro d x hx
    induction hx using Submodule.span_induction with
    | zero => rw [map_zero]; exact zero_mem _
    | add y w _ _ hy hw => rw [map_add]; exact add_mem hy hw
    | smul c y _ hy => rw [map_smul]; exact Submodule.smul_mem _ c hy
    | mem w hw =>
      obtain ⟨l, hl', hsum, rfl⟩ := hw
      refine Submodule.subset_span ⟨l, hl', hsum, ?_⟩
      rw [map_list_prod, List.map_map]
      refine congrArg List.prod (List.map_congr_left fun j hj => ?_)
      have hk := congrArg (ComplexCohomology.pullback (sectionMap M (g := G) (m := 1) i pt))
        (pullback_forget_kappaClass hM hF hG pt hst2 hpush H.eq_zero_of_integral_mul j)
      rw [singularCohomologyRingMap_map, hG.forget_sectionMap G 1 hst2,
        singularCohomologyRingMap_id,
        AlgHom.id_apply, map_sub, map_pow, hl,
        zero_pow (by have := hl' j hj; omega), sub_zero] at hk
      exact hk.symm
  rw [edgelessClass, map_sum, map_sum]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [← hφ.apply_degreePart a b h, degreePart_pullback,
    degreePart_mul_of_isPureDegree (isPureDegree_psiProduct M _)]
  split_ifs with hle
  swap
  · rw [map_zero, map_zero]
  rw [map_mul, show ∑ x, (c x : ℕ) * 2 = 2 * ((c 0 : ℕ) + c 1 + c 2) by
      rw [Fin.sum_univ_three]; omega,
    show 2 * (a + b) - 2 * ((c 0 : ℕ) + c 1 + c 2) = 2 * (a + b - ((c 0 : ℕ) + c 1 + c 2)) by omega]
  rcases Nat.eq_zero_or_pos (a + b - ((c 0 : ℕ) + c 1 + c 2)) with h0 | hpos
  · rw [h0, Nat.mul_zero, degreePart_translation_zero H f hT hΘ (by omega), map_smul, map_one,
      smul_mul_assoc, one_mul, map_smul, psiProduct_three,
      map_mul (ComplexCohomology.pullback _), map_mul (ComplexCohomology.pullback _),
      map_pow (ComplexCohomology.pullback _), map_pow (ComplexCohomology.pullback _),
      map_pow (ComplexCohomology.pullback _), show (2 : Fin 3) = Fin.last 2 from rfl, hl,
      smul_eq_zero]
    refine Or.inr ?_
    rw [Fin.sum_univ_three] at hle
    rcases Nat.eq_zero_or_pos (c (Fin.last 2) : ℕ) with h2 | h2
    swap
    · rw [zero_pow h2.ne', mul_zero, map_zero]
    rw [h2, pow_zero, mul_one]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · have ho := pullback_sectionMap_psiClass_of_ne hF (g := G) (m := 1) hst2
        (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide) pt
      rw [show ComplexCohomology.pullback (sectionMap M (g := G) (m := 1) (0 : Fin 2) pt)
        (M.psiClass (0 : Fin 3)) = 0 from hs, show ComplexCohomology.pullback
          (sectionMap M (g := G) (m := 1) (0 : Fin 2) pt) (M.psiClass (1 : Fin 3)) =
            M.psiClass (1 : Fin 2) from ho]
      rw [if_pos rfl] at hi
      rcases Nat.eq_zero_or_pos (c 0 : ℕ) with hz | hz
      · rw [hz, pow_zero, ← pow_zero (M.psiClass (0 : Fin 2)), hφ.apply_psiClass_pow _ _ a b h,
          if_neg (by omega)]
      · rw [zero_pow hz.ne', zero_mul, map_zero]
    · have ho := pullback_sectionMap_psiClass_of_ne hF (g := G) (m := 1) hst2
        (i := (1 : Fin 2)) (j := (0 : Fin 2)) (by decide) pt
      rw [show ComplexCohomology.pullback (sectionMap M (g := G) (m := 1) (1 : Fin 2) pt)
        (M.psiClass (1 : Fin 3)) = 0 from hs, show ComplexCohomology.pullback
          (sectionMap M (g := G) (m := 1) (1 : Fin 2) pt) (M.psiClass (0 : Fin 3)) =
            M.psiClass (0 : Fin 2) from ho]
      rw [if_neg (by decide)] at hi
      rcases Nat.eq_zero_or_pos (c 1 : ℕ) with hz | hz
      · rw [hz, pow_zero, ← pow_zero (M.psiClass (1 : Fin 2)), hφ.apply_psiClass_pow _ _ a b h,
          if_neg (by omega)]
      · rw [zero_pow hz.ne', mul_zero, map_zero]
  · exact hφ.apply_kappaSpan_mul h hpos
      (hmem (degreePart_translation_mem_kappaSpan hM hF hG H pt hpush hT hΘ f (by omega) _ _)) _

end StableMappingClass.Recon
