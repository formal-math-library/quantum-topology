/-
Sections and push-forwards in one factor of a product.
-/
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Transversal.Product
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Discharge.SectionClass
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Kappa
import Canon.Lemmas.StableMappingClass.Recon.GraphSum.Dilaton

/-!
# Sections and push-forwards in one factor of a product

The self-intersection of the section at the last point, taken in one factor of a product, is
minus the cotangent class there, and a push-forward along a map on which the class of the section
vanishes restricts to zero on it.  Push-forward in one factor commutes with pull-back in the
other, and the integral over a product with a three-pointed sphere is that over the rest.

## Main results

* `pullback_prodMap_sectionMap_of_isPushforward`: the self-intersection.
* `pullback_prodMap_sectionMap_eq_zero`: the vanishing.
* `pullback_labelGlue_sectionClass_eq_zero`: a node between the points of the section.
* `isPushforward_pullback_id_prodMap`: commutation.
* `leftTripleIntegral_prodSwap`, `rightTripleIntegral_pullback_fst`: the integrals.
-/

open DirectSum AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}} {g g₁ g₂ g₃ m₁ m₂ m₃ n₂ : ℕ}

/-- A pull-back along a map with a left inverse reaches every class. -/
theorem exists_pullback_eq_of_leftInverse {X Y : Type 1} [TopologicalSpace X] [TopologicalSpace Y]
    {s : C(X, Y)} {r : C(Y, X)} (h : r.comp s = ContinuousMap.id X) (x : ComplexCohomology X) :
    ComplexCohomology.pullback s (ComplexCohomology.pullback r x) = x := by
  rw [ComplexCohomology.pullback, ComplexCohomology.pullback, singularCohomologyRingMap_map, h,
    singularCohomologyRingMap_id]
  rfl

/-- The class of the section at the last point in a product, with its properties. -/
theorem exists_prodMap_sectionClass (hM : M.IsDeligneMumford) (h₁ : 2 < 2 * g₁ + m₁)
    (h₂ : 2 < 2 * g₂ + (n₂ + 1)) (pt : M.space 0 3) :
    ∃ D : ComplexCohomology (M.space g₂ (n₂ + 2)),
      IsPushforward (sectionMap M (Fin.last n₂) pt) (M.integral g₂ (n₂ + 1))
        (M.integral g₂ (n₂ + 2)) 1 D ∧
      IsPushforward ((ContinuousMap.id (M.space g₁ m₁)).prodMap (sectionMap M (Fin.last n₂) pt))
        (pairIntegral M g₁ m₁ g₂ (n₂ + 1)) (pairIntegral M g₁ m₁ g₂ (n₂ + 2)) 1 (pullSnd D) ∧
      ComplexCohomology.pullback
          ((ContinuousMap.id (M.space g₁ m₁)).prodMap (sectionMap M (Fin.last n₂) pt)) (pullSnd D) =
        -pullSnd (M.psiClass (Fin.last n₂)) ∧
      ∀ x : ComplexCohomology (M.space g₁ m₁ × M.space g₂ (n₂ + 2)), Commute (pullSnd D) x := by
  obtain ⟨D, hD, hψ⟩ := exists_sectionClass hM h₂ (Fin.last n₂) pt
  obtain ⟨T, hT, -⟩ := exists_supported_sectionClass hM h₂ (Fin.last n₂) pt hD
  refine ⟨D, hD, ?_, ?_, fun x => ?_⟩
  · have h := isPushforward_prodMap (finiteDimensional_cohomology_space hM h₁)
      (pairIntegral_cross hM g₁ m₁ g₂ (n₂ + 1)) (pairIntegral_cross hM g₁ m₁ g₂ (n₂ + 2))
      (integral_eq_zero_of_odd hM h₂) (integral_eq_zero_of_odd hM (by omega))
      (isPushforward_id (M.integral g₁ m₁) 1) hD
    simp only [pairClass, map_one, one_mul] at h
    exact h
  · rw [pullback_prodMap_pullSnd, hψ, map_neg, neg_neg]
  · rw [hT]
    exact commute_pullback_of_even _ even_two _ x

/-- **The self-intersection of the section in a product.** -/
theorem pullback_prodMap_sectionMap_of_isPushforward (hM : M.IsDeligneMumford)
    (h₁ : 2 < 2 * g₁ + m₁) (h₂ : 2 < 2 * g₂ + (n₂ + 1)) (pt : M.space 0 3)
    {y : ComplexCohomology (M.space g₁ m₁ × M.space g₂ (n₂ + 1))}
    {γ : ComplexCohomology (M.space g₁ m₁ × M.space g₂ (n₂ + 2))}
    (hγ : IsPushforward ((ContinuousMap.id _).prodMap (sectionMap M (Fin.last n₂) pt))
      (pairIntegral M g₁ m₁ g₂ (n₂ + 1)) (pairIntegral M g₁ m₁ g₂ (n₂ + 2)) y γ) :
    ComplexCohomology.pullback ((ContinuousMap.id _).prodMap (sectionMap M (Fin.last n₂) pt)) γ =
      -(pullSnd (M.psiClass (Fin.last n₂)) * y) := by
  have := subsingleton_space_zero_three hM
  obtain ⟨D, -, hD, hψ, -⟩ := exists_prodMap_sectionClass hM h₁ h₂ pt
  set S := (ContinuousMap.id (M.space g₁ m₁)).prodMap (sectionMap M (g := g₂) (Fin.last n₂) pt)
  have hy : ComplexCohomology.pullback S
      (ComplexCohomology.pullback ((ContinuousMap.id _).prodMap (M.forget h₂)) y) = y := by
    refine exists_pullback_eq_of_leftInverse (ContinuousMap.ext fun x => Prod.ext rfl ?_) y
    exact DFunLike.congr_fun (forget_comp_sectionMap hM h₂ (Fin.last n₂) pt) x.2
  have hp := IsPushforward.projection hD (ComplexCohomology.pullback ((ContinuousMap.id _).prodMap
    (M.forget h₂)) y)
  rw [hy, one_mul] at hp
  rw [IsPushforward.unique (fun _ => eq_zero_of_pairIntegral_mul hM h₁ (by omega)) hγ hp,
    map_mul (ComplexCohomology.pullback S), hψ, hy, neg_mul]

/-- **A push-forward along a map killing the class of the section** restricts to zero on it. -/
theorem pullback_prodMap_sectionMap_eq_zero (hM : M.IsDeligneMumford) (h₁ : 2 < 2 * g₁ + m₁)
    (h₂ : 2 < 2 * g₂ + (n₂ + 1)) (pt : M.space 0 3) {Z : Type 1} [TopologicalSpace Z]
    {f : C(Z, M.space g₁ m₁ × M.space g₂ (n₂ + 2))} {I : ComplexCohomology Z →ₗ[ℂ] ℂ}
    {a : ComplexCohomology Z} {γ : ComplexCohomology (M.space g₁ m₁ × M.space g₂ (n₂ + 2))}
    (hf : ∀ D, IsPushforward (sectionMap M (Fin.last n₂) pt) (M.integral g₂ (n₂ + 1))
      (M.integral g₂ (n₂ + 2)) 1 D → ComplexCohomology.pullback f (pullSnd D) = 0)
    (hγ : IsPushforward f I (pairIntegral M g₁ m₁ g₂ (n₂ + 2)) a γ) :
    ComplexCohomology.pullback ((ContinuousMap.id _).prodMap (sectionMap M (Fin.last n₂) pt)) γ =
      0 := by
  have := subsingleton_space_zero_three hM
  obtain ⟨D, hD₀, hD, -, hc⟩ := exists_prodMap_sectionClass hM h₁ h₂ pt
  have h0 : γ * pullSnd D = 0 :=
    mul_eq_zero_of_pullback_eq_zero (fun _ => eq_zero_of_pairIntegral_mul hM h₁ (by omega)) hγ
      (hf D hD₀)
  refine eq_zero_of_pairIntegral_mul hM h₁ h₂ fun c => ?_
  set S := (ContinuousMap.id (M.space g₁ m₁)).prodMap (sectionMap M (g := g₂) (Fin.last n₂) pt)
  obtain ⟨c', rfl⟩ : ∃ c', ComplexCohomology.pullback S c' = c := by
    refine ⟨_, exists_pullback_eq_of_leftInverse
      (r := (ContinuousMap.id _).prodMap (M.forget h₂)) (ContinuousMap.ext fun x =>
        Prod.ext rfl ?_) c⟩
    exact DFunLike.congr_fun (forget_comp_sectionMap hM h₂ (Fin.last n₂) pt) x.2
  rw [← map_mul (ComplexCohomology.pullback S), ← one_mul (ComplexCohomology.pullback S _), ← hD,
    ← mul_assoc, (hc γ).eq, h0, zero_mul, map_zero]

/-- **A node between the two points of the section**: its class restricts to zero on the curves
with a node which has the new point on a side which stays stable without it. -/
theorem pullback_labelGlue_sectionClass_eq_zero (hM : M.IsDeligneMumford) (hψ : PsiGluingFacts M)
    (hF : ForgetFacts M) (hG : ForgetGlueFacts M) (hg : g₁ + g₂ = g)
    (e : Fin m₁ ⊕ Fin m₂ ≃ Fin (n₂ + 1)) (i : Fin m₁) (hi : e (.inl i) = Fin.last n₂)
    (h₁ : 2 < 2 * g₁ + (m₁ + 1)) (h₂ : 2 < 2 * g₂ + (m₂ + 1)) (pt : M.space 0 3)
    {D : ComplexCohomology (M.space g (n₂ + 2))}
    (hD : IsPushforward (sectionMap M (Fin.last n₂) pt) (M.integral g (n₂ + 1))
      (M.integral g (n₂ + 2)) 1 D) :
    ComplexCohomology.pullback (labelGlue M hg (addPoint e)) D = 0 := by
  have := subsingleton_space_zero_three hM
  have hn := card_labels e
  have hs : 2 < 2 * g + (n₂ + 1) := by omega
  have hL := GluingCalculus.forget_comp_labelGlue_addPoint hG hg e hs h₁ h₂
  set L := labelGlue M hg (addPoint e)
  set R := (M.relabel (g := g₁) (1 : Equiv.Perm (Fin (m₁ + 1)))).hom.prodMap
    (M.relabel (g := g₂) (Equiv.swap (Fin.last m₂).castSucc (Fin.last (m₂ + 1)))).hom with hR'
  have hcast : addPoint e (.inl i) = (Fin.last n₂).castSucc := by
    rw [← hi]; simp [addPoint]; rfl
  have key : ComplexCohomology.pullback R (ComplexCohomology.pullback L D) = 0 := by
    rw [show D = M.psiClass (Fin.last n₂).castSucc -
        ComplexCohomology.pullback (M.forget hs) (M.psiClass (Fin.last n₂)) from
      eq_sub_of_add_eq' (hF.psiClass_castSucc g n₂ hs (Fin.last n₂) pt D hD).symm, map_sub,
      map_sub, sub_eq_zero, ← hcast]
    conv_rhs => rw [singularCohomologyRingMap_map, singularCohomologyRingMap_map,
      ← ContinuousMap.comp_assoc, hL, ← singularCohomologyRingMap_map, ← hi]
    have e₁ : ∀ {k₁ k₂ N : ℕ} (E : Fin k₁ ⊕ Fin k₂ ≃ Fin N) (hk : 2 < 2 * g₁ + (k₁ + 1))
        (hk' : 2 < 2 * g₂ + (k₂ + 1)) (j : Fin k₁),
        ComplexCohomology.pullback (labelGlue M hg E) (M.psiClass (E (.inl j))) =
          ComplexCohomology.pullback (ContinuousMap.fst :
            C(M.space g₁ (k₁ + 1) × M.space g₂ (k₂ + 1), M.space g₁ (k₁ + 1)))
            (M.psiClass j.castSucc) := by
      intro k₁ k₂ N E hk hk' j
      have hN := card_labels E
      rw [labelGlue, ← singularCohomologyRingMap_map, hψ.relabel g N (by omega),
        ← hψ.glueSep_left g N g₁ k₁ g₂ k₂ hg hN hk hk' j]
      refine congrArg _ (congrArg _ ?_)
      rw [Equiv.symm_apply_eq]
      simp [labelPerm]
    rw [e₁ (addPoint e) h₁ (by omega), e₁ e h₁ h₂, hR', M.relabel_one,
      singularCohomologyRingMap_map, singularCohomologyRingMap_map]
    rfl
  have hinv : ∀ x, ComplexCohomology.pullback R (ComplexCohomology.pullback R x) = x := fun x => by
    refine exists_pullback_eq_of_leftInverse (ContinuousMap.ext fun z => Prod.ext ?_ ?_) x
    · simp [hR', M.relabel_one]
    · refine (DFunLike.congr_fun (relabel_hom_comp (M := M) (g := g₂)
        (Equiv.swap (Fin.last m₂).castSucc (Fin.last (m₂ + 1)))
        (Equiv.swap (Fin.last m₂).castSucc (Fin.last (m₂ + 1)))) z.2).trans ?_
      rw [Equiv.swap_mul_self, M.relabel_one]
      rfl
  rw [← hinv (ComplexCohomology.pullback L D), key, map_zero]

/-- **Push-forward in one factor commutes with pull-back in the other.** -/
theorem isPushforward_pullback_id_prodMap (hM : M.IsDeligneMumford) {g₀ n₀ n n' : ℕ}
    (hg : g₀ + g₁ = g) (e : Fin n₀ ⊕ Fin m₁ ≃ Fin m₂) (h₀ : 2 < 2 * g₀ + (n₀ + 1))
    (h₁ : 2 < 2 * g₁ + (m₁ + 1)) (hn : 2 < 2 * g₂ + n) (hn' : 2 < 2 * g₂ + n')
    (h : C(M.space g₂ n', M.space g₂ n))
    {a : ComplexCohomology ((M.space g₀ (n₀ + 1) × M.space g₁ (m₁ + 1)) × M.space g₂ n)}
    {γ : ComplexCohomology (M.space g m₂ × M.space g₂ n)}
    (hγ : IsPushforward ((labelGlue M hg e).prodMap (ContinuousMap.id _))
      (leftTripleIntegral M g₀ (n₀ + 1) g₁ (m₁ + 1) g₂ n) (pairIntegral M g m₂ g₂ n) a γ) :
    IsPushforward ((labelGlue M hg e).prodMap (ContinuousMap.id _))
      (leftTripleIntegral M g₀ (n₀ + 1) g₁ (m₁ + 1) g₂ n') (pairIntegral M g m₂ g₂ n')
      (ComplexCohomology.pullback ((ContinuousMap.id _).prodMap h) a)
      (ComplexCohomology.pullback ((ContinuousMap.id _).prodMap h) γ) := by
  have hm : 2 < 2 * g + m₂ := by have := card_labels e; omega
  obtain ⟨P, hP⟩ := exists_linearPush_pair hM hm hn ((labelGlue M hg e).prodMap
    (ContinuousMap.id (M.space g₂ n))) (leftTripleIntegral M g₀ (n₀ + 1) g₁ (m₁ + 1) g₂ n)
  rw [IsPushforward.unique (fun _ => eq_zero_of_pairIntegral_mul hM hm hn) hγ (hP a)]
  clear hγ
  induction mem_span_pairClass (finiteDimensional_cohomology_pair hM h₀ h₁) a
    using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, v, -, -, -, -, rfl⟩ := hx
    have hu := isPushforward_labelPush_prod hM hg e h₀ h₁ hn u v
    rw [IsPushforward.unique (fun _ => eq_zero_of_pairIntegral_mul hM hm hn) (hP _)
        (show IsPushforward _ _ _ (pairClass u v) _ from hu),
      pullback_prodMap_pairClass, map_mul, pullback_prodMap_pullFst, pullback_prodMap_pullSnd]
    simp only [ComplexCohomology.pullback, singularCohomologyRingMap_id, AlgHom.id_apply]
    exact isPushforward_labelPush_prod hM hg e h₀ h₁ hn' u _
  | zero =>
    rw [map_zero, map_zero, map_zero]
    exact isPushforward_zero
  | add x z _ _ hx hz =>
    rw [map_add, map_add, map_add]
    exact IsPushforward.add hx hz
  | smul t x _ hx =>
    rw [map_smul, map_smul, map_smul]
    exact IsPushforward.smul t hx

/-- **Integration over a triple with the factors exchanged.** -/
theorem leftTripleIntegral_prodSwap (hM : M.IsDeligneMumford) (h₁ : 2 < 2 * g₁ + m₁)
    (h₃ : 2 < 2 * g₃ + m₃)
    (x : ComplexCohomology (M.space g₃ m₃ × (M.space g₁ m₁ × M.space g₂ m₂))) :
    leftTripleIntegral M g₁ m₁ g₂ m₂ g₃ m₃ (ComplexCohomology.pullback ContinuousMap.prodSwap x) =
      rightTripleIntegral M g₃ m₃ g₁ m₁ g₂ m₂ x := by
  refine LinearMap.congr_fun (f := (leftTripleIntegral M g₁ m₁ g₂ m₂ g₃ m₃).comp
    (ComplexCohomology.pullback _).toLinearMap) ?_ x
  refine linearMap_ext_cross (finiteDimensional_cohomology_space hM h₃) fun p q a b => ?_
  rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul,
    show rightTripleIntegral M g₃ m₃ g₁ m₁ g₂ m₂
      (pullFst (ComplexCohomology.of p a) * pullSnd (ComplexCohomology.of q b)) = _ from
      rightTripleIntegral_pairClass hM h₁ _ _]
  have e₁ : ComplexCohomology.pullback
      (ContinuousMap.prodSwap : C((M.space g₁ m₁ × M.space g₂ m₂) × M.space g₃ m₃,
        M.space g₃ m₃ × (M.space g₁ m₁ × M.space g₂ m₂)))
      (pullFst (ComplexCohomology.of p a)) = pullSnd (ComplexCohomology.of p a) :=
    singularCohomologyRingMap_map ℂ _ _ _
  have e₂ : ComplexCohomology.pullback
      (ContinuousMap.prodSwap : C((M.space g₁ m₁ × M.space g₂ m₂) × M.space g₃ m₃,
        M.space g₃ m₃ × (M.space g₁ m₁ × M.space g₂ m₂)))
      (pullSnd (ComplexCohomology.of q b)) = pullFst (ComplexCohomology.of q b) :=
    singularCohomologyRingMap_map ℂ _ _ _
  rw [e₁, e₂]
  rcases Nat.even_or_odd p with hp | hp
  · rw [(commute_pullback_of_even _ hp a _).eq]
    exact (leftTripleIntegral_pairClass hM h₁ _ _).trans (mul_comm _ _)
  · have ha : M.integral g₃ m₃ (ComplexCohomology.of p a) = 0 :=
      integral_eq_zero_of_odd hM h₃ p hp _ ⟨a, rfl⟩
    rw [ha, zero_mul, mul_comm_of_isPureDegree
      (IsPureDegree.pullback (k := p) (x := ComplexCohomology.of p a) (hx := ⟨a, rfl⟩) _)
      (IsPureDegree.pullback (k := q) (x := ComplexCohomology.of q b) (hx := ⟨b, rfl⟩) _),
      map_smul]
    refine mul_eq_zero_of_right _ ?_
    exact (leftTripleIntegral_pairClass hM h₁ _ _).trans (by rw [ha, mul_zero])

/-- **Integration over a product with a three-pointed sphere.** -/
theorem rightTripleIntegral_pullback_fst (hM : M.IsDeligneMumford) (h₁ : 2 < 2 * g₁ + m₁)
    (h₂ : 2 < 2 * g₂ + m₂) (x : ComplexCohomology (M.space g₁ m₁ × M.space g₂ m₂)) :
    rightTripleIntegral M g₁ m₁ g₂ m₂ 0 3 (ComplexCohomology.pullback
      ((ContinuousMap.id _).prodMap ContinuousMap.fst) x) = pairIntegral M g₁ m₁ g₂ m₂ x := by
  refine LinearMap.congr_fun (f := (rightTripleIntegral M g₁ m₁ g₂ m₂ 0 3).comp
    (ComplexCohomology.pullback _).toLinearMap) ?_ x
  refine linearMap_ext_cross (finiteDimensional_cohomology_space hM h₁) fun p q a b => ?_
  have hb : ComplexCohomology.pullback
      (ContinuousMap.fst : C(M.space g₂ m₂ × M.space 0 3, M.space g₂ m₂))
      (ComplexCohomology.of q b) = pairClass (ComplexCohomology.of q b) 1 := by
    rw [pairClass, map_one, mul_one]
  rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, pullback_prodMap_pullFst,
    pullback_prodMap_pullSnd, hb, pairIntegral_cross hM,
    show ComplexCohomology.pullback (ContinuousMap.id (M.space g₁ m₁)) (ComplexCohomology.of p a) =
      ComplexCohomology.of p a from DFunLike.congr_fun (singularCohomologyRingMap_id ℂ) _]
  refine (rightTripleIntegral_pairClass hM h₂ _ _).trans ?_
  refine congrArg (_ * ·) ((pairIntegral_cross hM g₂ m₂ 0 3 _ _).trans ?_)
  rw [(integralFacts_of_isDeligneMumford hM).integral_one, mul_one]

end StableMappingClass.Recon
