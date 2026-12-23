/-
The stable part of a tangent family at a semisimple theory.
-/
import Canon.Lemmas.StableMappingClass.Recon.Bridge.ManyMarks
import Canon.Lemmas.StableMappingClass.Recon.Bridge.SectionSupport
import Canon.Lemmas.StableMappingClass.Recon.Bridge.SmoothLocus
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.SectionLaws
import Canon.Lemmas.StableMappingClass.Recon.Semisimple.SmoothVariation
import Canon.Lemmas.StableMappingClass.Recon.Semisimple.StableNode
import Canon.Lemmas.StableMappingClass.Recon.Semisimple.TangentFamily
import Canon.Lemmas.StableMappingClass.Recon.Semisimple.Translation
import Canon.Lemmas.StableMappingClass.Recon.Stable.Variation

/-!
# The stable part of a tangent family

Where the classes `κ` and `ψ` generate the cohomology of the smooth curves of large genus freely,
a tangent family of odd degree vanishes stably and one of degree `2(k + 1)` has polynomials as
values.  The gluing law and the divisibility at a node make them compatible with gluing to first
order, so on these curves the family is the first variation of an `R`-matrix.

## Main results

* `StableMappingClass.Recon.tangentVanishesStably_of_odd`: odd degrees.
* `StableMappingClass.Recon.eval_node_of_isTangentFamily`: gluing on the polynomials.
* `StableMappingClass.Recon.exists_delta_of_isTangentFamily`: even degrees.
-/

open DirectSum AlgebraicTopology Finset ModuliIntersectionData StableMappingClass.Moduli
  MvPolynomial

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}}

section Evaluation

variable {σ : Type*} {w : σ → ℕ} {j : ℕ} {P : MvPolynomial σ ℂ}

/-- A weighted homogeneous polynomial is read off the variables of weight at most its own. -/
theorem eval_congr_of_isWeightedHomogeneous (hP : IsWeightedHomogeneous w P j) {e e' : σ → ℂ}
    (h : ∀ s, w s ≤ j → e s = e' s) : eval e P = eval e' P := by
  classical
  rw [eval_eq, eval_eq]
  refine Finset.sum_congr rfl fun d hd => congrArg _ (Finset.prod_congr rfl fun s hs => ?_)
  rw [h s]
  rw [← hP (mem_support_iff.1 hd), Finsupp.weight_apply, Finsupp.sum]
  refine le_trans ?_ (Finset.single_le_sum (f := fun s => d s • w s) (fun _ _ => Nat.zero_le _) hs)
  exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hs))

/-- Its scaling. -/
theorem eval_smul_of_isWeightedHomogeneous (hP : IsWeightedHomogeneous w P j) (t : ℂ)
    (e : σ → ℂ) : eval (fun s => t ^ w s * e s) P = t ^ j * eval e P := by
  classical
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [mul_left_comm]
  refine congrArg _ ?_
  rw [← hP (mem_support_iff.1 hd), Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [mul_pow, ← pow_mul, smul_eq_mul, Nat.mul_comm]

end Evaluation

/-- The point with the given values of `κ_1, …, κ_{k+1}` and of the classes `ψ`. -/
def stablePoint {k m : ℕ} (κ : Fin (k + 1) → ℂ) (ψ : Fin m → ℂ) : ℕ ⊕ Fin m → ℂ :=
  Sum.elim (fun i => if h : i < k + 1 then κ ⟨i, h⟩ else 0) ψ

/-- A linear combination of `κ_j` is that class. -/
theorem kappaPoly_monomial_one (g n j : ℕ) :
    kappaPoly M g n (Polynomial.monomial j 1) = kappaClass M j g n := by
  rw [kappaPoly_monomial, one_smul]

section Substitution

/-- The substitution of forgetting the last point. -/
def forgetSubst (m : ℕ) : ℕ ⊕ Fin m → MvPolynomial (ℕ ⊕ Fin (m + 1)) ℂ :=
  Sum.elim (fun i => X (Sum.inl i) - X (Sum.inr (Fin.last m)) ^ (i + 1))
    fun a => X (Sum.inr a.castSucc)

/-- It keeps the weights. -/
theorem isWeightedHomogeneous_forgetSubst (m : ℕ) (s : ℕ ⊕ Fin m) :
    IsWeightedHomogeneous (tautWeight (m + 1)) (forgetSubst m s) (tautWeight m s) := by
  rcases s with i | a
  · refine (weightedHomogeneousSubmodule ℂ _ (i + 1)).sub_mem
      (isWeightedHomogeneous_X ℂ _ (Sum.inl i)) ?_
    simpa [tautWeight] using
      (isWeightedHomogeneous_X ℂ (tautWeight (m + 1)) (Sum.inr (Fin.last m))).pow (i + 1)
  · exact isWeightedHomogeneous_X ℂ _ (Sum.inr a.castSucc)

variable (hM : M.IsDeligneMumford) (H : IntersectionFacts M) (hF : PsiGluingFacts M)
  (hG : ForgetFacts M) (K : KappaFacts M) {g n : ℕ}

include hM H hG K in
/-- Forgetting the last point on the smooth curves is a substitution. -/
theorem pullback_forget_eq_smoothEval (h : 2 < 2 * g + n) {x : ComplexCohomology (M.space g n)}
    {P : MvPolynomial (ℕ ⊕ Fin n) ℂ}
    (hx : ComplexCohomology.pullback (smoothInclusion M g n) x = smoothEval M g n P) :
    ComplexCohomology.pullback (smoothInclusion M g (n + 1))
        (ComplexCohomology.pullback (M.forget h) x) =
      smoothEval M g (n + 1) (bind₁ (forgetSubst n) P) := by
  obtain ⟨pt⟩ := H.nonempty_zero_three
  rw [pullback_smoothInclusion_forget hM h (b := tautEval M g n P) (by rw [hx]; rfl)]
  refine AlgHom.congr_fun (φ₁ := ((ComplexCohomology.pullback (smoothInclusion M g (n + 1))).comp
    (ComplexCohomology.pullback (M.forget h))).comp (tautEval M g n))
    (φ₂ := (smoothEval M g (n + 1)).comp (bind₁ (forgetSubst n)))
    (MvPolynomial.algHom_ext fun s => ?_) P
  simp only [AlgHom.comp_apply, bind₁_X_right, tautEval, evenAeval_X]
  rcases s with i | a
  · rw [tautClass_inl H, ← kappaPoly_monomial_one, K.forget g n h, kappaPoly_monomial_one,
      Polynomial.aeval_monomial, map_one, one_mul, forgetSubst, Sum.elim_inl, map_sub, map_sub,
      map_pow, map_pow, smoothEval_var, smoothEval_var, tautClass_inl H]
    rfl
  · rw [forgetSubst, Sum.elim_inr, smoothEval_var]
    exact pullback_forget_psiClass hM hG pt
      (fun _ _ h i _ hD => pullback_smoothInclusion_sectionClass hM h i pt hD) h a

include H hF K in
/-- Relabelling on the smooth curves is a renaming. -/
theorem pullback_relabel_eq_smoothEval (h : 2 < 2 * g + n) (σ : Equiv.Perm (Fin n))
    {x : ComplexCohomology (M.space g n)} {P : MvPolynomial (ℕ ⊕ Fin n) ℂ}
    (hx : ComplexCohomology.pullback (smoothInclusion M g n) x = smoothEval M g n P) :
    ComplexCohomology.pullback (smoothInclusion M g n)
        (ComplexCohomology.pullback (M.relabel (g := g) σ).hom x) =
      smoothEval M g n (rename (Sum.map id σ.symm) P) := by
  let p : C(((M.toModularGluingData.boundary g n)ᶜ : Set (M.space g n)),
      ((M.toModularGluingData.boundary g n)ᶜ : Set (M.space g n))) :=
    ⟨fun z => ⟨M.relabel (g := g) σ z.1, relabel_notMem_boundary σ z.2⟩,
      ((M.relabel (g := g) σ).hom.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hp : ∀ y, ComplexCohomology.pullback (smoothInclusion M g n)
      (ComplexCohomology.pullback (M.relabel (g := g) σ).hom y) =
      ComplexCohomology.pullback p (ComplexCohomology.pullback (smoothInclusion M g n) y) :=
    fun y => by
      rw [singularCohomologyRingMap_map, singularCohomologyRingMap_map]
      rfl
  rw [hp, hx]
  refine AlgHom.congr_fun (φ₁ := (ComplexCohomology.pullback p).comp (smoothEval M g n))
    (φ₂ := (smoothEval M g n).comp (rename (Sum.map id σ.symm)))
    (MvPolynomial.algHom_ext fun s => ?_) P
  rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, smoothEval_var, smoothEval_var, ← hp]
  rcases s with i | a
  · rw [Sum.map_inl, id, tautClass_inl H, ← kappaPoly_monomial_one, K.relabel g n h σ]
  · exact congrArg _ (hF.relabel g n h σ a)

variable {g₁ g₂ n₁ n₂ : ℕ}

/-- The substitution of a separating node. -/
def nodeSubst (h' : n₁ + n₂ = n) :
    ℕ ⊕ Fin n → MvPolynomial ((ℕ ⊕ Fin (n₁ + 1)) ⊕ (ℕ ⊕ Fin (n₂ + 1))) ℂ :=
  Sum.elim (fun i => X (Sum.inl (Sum.inl i)) + X (Sum.inr (Sum.inl i))) fun a =>
    Fin.addCases (fun b => X (Sum.inl (Sum.inr b.castSucc)))
      (fun b => X (Sum.inr (Sum.inr b.castSucc))) (Fin.cast h'.symm a)

/-- It keeps the weights. -/
theorem isWeightedHomogeneous_nodeSubst (h' : n₁ + n₂ = n) (s : ℕ ⊕ Fin n) :
    IsWeightedHomogeneous (Sum.elim (tautWeight (n₁ + 1)) (tautWeight (n₂ + 1)))
      (nodeSubst h' s) (tautWeight n s) := by
  rcases s with i | a
  · exact (weightedHomogeneousSubmodule ℂ _ (i + 1)).add_mem
      (isWeightedHomogeneous_X ℂ _ (Sum.inl (Sum.inl i)))
      (isWeightedHomogeneous_X ℂ _ (Sum.inr (Sum.inl i)))
  · rw [nodeSubst, Sum.elim_inr]
    refine Fin.addCases (fun b => ?_) (fun b => ?_) (Fin.cast h'.symm a)
    · rw [Fin.addCases_left]
      exact isWeightedHomogeneous_X ℂ _ (Sum.inl (Sum.inr b.castSucc))
    · rw [Fin.addCases_right]
      exact isWeightedHomogeneous_X ℂ _ (Sum.inr (Sum.inr b.castSucc))

include H hF K in
/-- At a separating node of smooth curves the classes are substituted. -/
theorem pullback_node_tautEval (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n)
    (h₁ : 2 < 2 * g₁ + (n₁ + 1)) (h₂ : 2 < 2 * g₂ + (n₂ + 1))
    (P : MvPolynomial (ℕ ⊕ Fin n) ℂ) :
    ComplexCohomology.pullback ((M.glueSep h h').hom.comp
        ((smoothInclusion M g₁ (n₁ + 1)).prodMap (smoothInclusion M g₂ (n₂ + 1))))
        (tautEval M g n P) =
      pairEval M g₁ (n₁ + 1) g₂ (n₂ + 1) (bind₁ (nodeSubst h') P) := by
  refine AlgHom.congr_fun (φ₁ := (ComplexCohomology.pullback ((M.glueSep h h').hom.comp
    ((smoothInclusion M g₁ (n₁ + 1)).prodMap (smoothInclusion M g₂ (n₂ + 1))))).comp
      (tautEval M g n)) (φ₂ := (pairEval M g₁ (n₁ + 1) g₂ (n₂ + 1)).comp (bind₁ (nodeSubst h')))
    (MvPolynomial.algHom_ext fun s => ?_) P
  simp only [AlgHom.comp_apply, bind₁_X_right, tautEval, evenAeval_X]
  rw [← singularCohomologyRingMap_map]
  rcases s with i | a
  · rw [nodeSubst, Sum.elim_inl, map_add, tautClass_inl H, ← kappaPoly_monomial_one,
      K.glueSep g n g₁ n₁ g₂ n₂ h h' h₁ h₂, map_add, kappaPoly_monomial_one,
      kappaPoly_monomial_one]
    simp only [pairEval, evenAeval_X, pairTautClass, Sum.elim_inl, Sum.elim_inr, smoothEval_var,
      tautClass_inl H, singularCohomologyRingMap_map]
    rfl
  · obtain ⟨c, rfl⟩ : ∃ c, Fin.cast h' c = a := ⟨Fin.cast h'.symm a, by simp⟩
    rw [nodeSubst, Sum.elim_inr, show tautClass M g n (Sum.inr (Fin.cast h' c)) =
      M.psiClass (Fin.cast h' c) from rfl, show Fin.cast h'.symm (Fin.cast h' c) = c by simp]
    refine Fin.addCases (fun b => ?_) (fun b => ?_) c
    · rw [Fin.addCases_left, hF.glueSep_left g n g₁ n₁ g₂ n₂ h h' h₁ h₂ b]
      simp only [pairEval, evenAeval_X, pairTautClass, Sum.elim_inl, smoothEval_var,
        singularCohomologyRingMap_map]
      rfl
    · rw [Fin.addCases_right, hF.glueSep_right g n g₁ n₁ g₂ n₂ h h' h₁ h₂ b]
      simp only [pairEval, evenAeval_X, pairTautClass, Sum.elim_inr, smoothEval_var,
        singularCohomologyRingMap_map]
      rfl

end Substitution

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {η : LinearMap.BilinForm ℂ V} {hη : η.Nondegenerate} {F : UnitalCohFT M V}
  {Δ : ∀ g n, MultilinearMap ℂ (fun _ : Fin n => V) (ComplexCohomology (M.space g n))}

omit [FiniteDimensional ℂ V] in
/-- **A tangent family of odd degree vanishes stably.** -/
theorem tangentVanishesStably_of_odd
    (hfree : ∀ j, ∃ G₀, ∀ G, G₀ ≤ G → ∀ m, 1 ≤ m → IsFreeUpTo M G m j)
    {w : ∀ _g n : ℕ, (Fin n → V) → ℂ} {q : ℕ} (hΔ : IsTangentFamily η hη w q Δ) (hq : Odd q) :
    TangentVanishesStably M Δ := by
  obtain ⟨G₀, hG₀⟩ := hfree q
  refine ⟨G₀ + 1, fun G hG m hm v => ?_⟩
  obtain ⟨a, ha⟩ := (hΔ.isPureDegree G m (by omega) v).pullback (smoothInclusion M G m)
  rw [ha, eq_zero_of_isFreelyGeneratedAt_of_odd hq (hG₀ G (by omega) m hm q le_rfl) a, map_zero]

/-- **Gluing read on polynomials**: where the values of a tangent family are polynomials, their
evaluations obey the law of a node modulo `ψ' + ψ''`. -/
theorem eval_node_of_isTangentFamily (H : IntersectionFacts M) (hF : PsiGluingFacts M)
    (K : KappaFacts M) (hdiv : IsNodeDivisible M) (f : Frame F) {k G₀ : ℕ}
    (hΔ : IsTangentFamily F.pairing F.pairing_nondegenerate (fun g _ => f.tqftValue g)
      (2 * (k + 1)) Δ)
    (hfree : ∀ G, G₀ ≤ G → ∀ m, 1 ≤ m → IsFreeUpTo M G m (2 * (k + 1)))
    (P : ∀ _G m, (Fin m → V) → MvPolynomial (ℕ ⊕ Fin m) ℂ)
    (hPhom : ∀ G m v, IsWeightedHomogeneous (tautWeight m) (P G m v) (k + 1))
    (hP : ∀ G m, G₀ + 2 ≤ G → 1 ≤ m → ∀ v, ComplexCohomology.pullback (smoothInclusion M G m)
      (Δ G m v) = smoothEval M G m (P G m v))
    (g₁ g₂ n₁ n₂ m : ℕ) (h : n₁ + n₂ = m) (hm : 1 ≤ m) (hg₁ : G₀ + 2 ≤ g₁) (hg₂ : G₀ + 2 ≤ g₂)
    (κ κ' : Fin (k + 1) → ℂ) (ψ : Fin m → ℂ) (t : ℂ) (v : Fin m → V) :
    eval (stablePoint (κ + κ') ψ) (P (g₁ + g₂) m v) = ∑ i,
      (eval (stablePoint κ (Fin.snoc (fun a => ψ (Fin.cast h (Fin.castAdd n₂ a))) t))
          (P g₁ (n₁ + 1) (Fin.snoc (fun a => v (Fin.cast h (Fin.castAdd n₂ a))) (f.basis i))) *
        f.tqftValue g₂ (Fin.snoc (fun a => v (Fin.cast h (Fin.natAdd n₁ a)))
          (F.pairing.dualBasis F.pairing_nondegenerate f.basis i)) +
      f.tqftValue g₁ (Fin.snoc (fun a => v (Fin.cast h (Fin.castAdd n₂ a))) (f.basis i)) *
        eval (stablePoint κ' (Fin.snoc (fun a => ψ (Fin.cast h (Fin.natAdd n₁ a))) (-t)))
          (P g₂ (n₂ + 1) (Fin.snoc (fun a => v (Fin.cast h (Fin.natAdd n₁ a)))
            (F.pairing.dualBasis F.pairing_nondegenerate f.basis i)))) := by
  classical
  set b := f.basis
  set vl : Fin n₁ → V := fun a => v (Fin.cast h (Fin.castAdd n₂ a))
  set vr : Fin n₂ → V := fun a => v (Fin.cast h (Fin.natAdd n₁ a))
  set d := F.pairing.dualBasis F.pairing_nondegenerate b
  have h₁ : 2 < 2 * g₁ + (n₁ + 1) := by omega
  have h₂ : 2 < 2 * g₂ + (n₂ + 1) := by omega
  have hf₁ := hfree g₁ (by omega) (n₁ + 1) (by omega)
  have hf₂ := hfree g₂ (by omega) (n₂ + 1) (by omega)
  obtain ⟨y, hy⟩ := hdiv _ g₁ g₂ m n₁ n₂ rfl h hm h₁ h₂
    (isInjectiveMulAt_nodeForm (fun n hn => hf₁ n (by omega)) fun n hn => hf₂ n (by omega))
    (2 * (k + 1)) (Δ (g₁ + g₂) m v - tautEval M (g₁ + g₂) m (P (g₁ + g₂) m v))
    (by
      obtain ⟨a, ha⟩ := hΔ.isPureDegree (g₁ + g₂) m (by omega) v
      obtain ⟨c, hc⟩ := isPureDegree_evenAeval _ (isPureDegree_tautClass M (g₁ + g₂) m)
        (hPhom (g₁ + g₂) m v)
      exact ⟨a - c, by rw [ha, tautEval, hc, map_sub]⟩)
    (by rw [map_sub, hP _ m (by omega) hm v, smoothEval, AlgHom.comp_apply, sub_self])
  let R : MvPolynomial ((ℕ ⊕ Fin (n₁ + 1)) ⊕ (ℕ ⊕ Fin (n₂ + 1))) ℂ := ∑ i,
    (f.tqftValue g₂ (Fin.snoc vr (d i)) •
        rename Sum.inl (P g₁ (n₁ + 1) (Fin.snoc vl (b i))) +
      f.tqftValue g₁ (Fin.snoc vl (b i)) •
        rename Sum.inr (P g₂ (n₂ + 1) (Fin.snoc vr (d i))))
  have hRhom : IsWeightedHomogeneous (Sum.elim (tautWeight (n₁ + 1)) (tautWeight (n₂ + 1)))
      (R - bind₁ (nodeSubst h) (P (g₁ + g₂) m v)) (k + 1) :=
    (weightedHomogeneousSubmodule ℂ _ (k + 1)).sub_mem
      (IsWeightedHomogeneous.sum _ _ _ fun i _ =>
        (weightedHomogeneousSubmodule ℂ _ (k + 1)).add_mem
          ((weightedHomogeneousSubmodule ℂ _ (k + 1)).smul_mem _
            (isWeightedHomogeneous_rename (fun _ => rfl) (hPhom _ _ _)))
          ((weightedHomogeneousSubmodule ℂ _ (k + 1)).smul_mem _
            (isWeightedHomogeneous_rename (fun _ => rfl) (hPhom _ _ _))))
      (isWeightedHomogeneous_bind₁ (isWeightedHomogeneous_nodeSubst h) (hPhom _ m v))
  have hRy : pairEval M g₁ (n₁ + 1) g₂ (n₂ + 1)
      (R - bind₁ (nodeSubst h) (P (g₁ + g₂) m v)) =
      pairEval M g₁ (n₁ + 1) g₂ (n₂ + 1) (nodeForm n₁ n₂) * y := by
    rw [pairEval_nodeForm, ← hy, map_sub, map_sub,
      pullback_node_tautEval H hF K rfl h h₁ h₂]
    refine congrArg (· - _) ?_
    rw [← singularCohomologyRingMap_map, hΔ.glueSep _ m g₁ n₁ g₂ n₂ rfl h h₁ h₂ f.rank b v,
      map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [map_add, map_smul, pairEval_inl, pairEval_inr,
      ← hP g₁ (n₁ + 1) (by omega) (by omega), ← hP g₂ (n₂ + 1) (by omega) (by omega),
      singularCohomologyRingMap_map]
    rfl
  have key := eval_eq_zero_of_pairEval_eq_mul hf₁ hf₂ hRhom
    (isWeightedHomogeneous_nodeForm n₁ n₂) hRy
    (e := Sum.elim (stablePoint κ (Fin.snoc (fun a => ψ (Fin.cast h (Fin.castAdd n₂ a))) t))
      (stablePoint κ' (Fin.snoc (fun a => ψ (Fin.cast h (Fin.natAdd n₁ a))) (-t))))
    (by simp [nodeForm, stablePoint])
  rw [map_sub, sub_eq_zero] at key
  refine Eq.trans ?_ (key.symm.trans ?_)
  · refine Eq.trans ?_ (eval₂Hom_bind₁ _ _ _ _).symm
    refine eval_congr_of_isWeightedHomogeneous (hPhom _ m v) fun s _ => ?_
    rcases s with i | a
    · simp only [stablePoint, nodeSubst, Sum.elim_inl]
      by_cases hi : i ≤ k <;> simp [hi]
    · obtain ⟨c, rfl⟩ : ∃ c, Fin.cast h c = a := ⟨Fin.cast h.symm a, by simp⟩
      refine Fin.addCases (fun b => ?_) (fun b => ?_) c <;> simp [nodeSubst, stablePoint]
  · simp only [R, map_sum, map_add, smul_eq_C_mul, map_mul, eval_C, eval_rename,
      Sum.elim_comp_inl, Sum.elim_comp_inr]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- **On the smooth curves of large genus a tangent family is a first variation.** -/
theorem exists_delta_of_isTangentFamily (hM : M.IsDeligneMumford) (H : IntersectionFacts M)
    (hF : PsiGluingFacts M) (hG : ForgetFacts M) (K : KappaFacts M)
    (hfree : ∀ j, ∃ G₀, ∀ G, G₀ ≤ G → ∀ m, 1 ≤ m → IsFreeUpTo M G m j)
    (hdiv : IsNodeDivisible M) (f : Frame F) {k : ℕ}
    (hΔ : IsTangentFamily F.pairing F.pairing_nondegenerate (fun g _ => f.tqftValue g)
      (2 * (k + 1)) Δ)
    (hforget : ∃ G₀, ∀ G, G₀ ≤ G → ∀ (h : 2 < 2 * G + 1) v,
      ComplexCohomology.pullback (smoothInclusion M G 2)
          (ComplexCohomology.pullback (M.forget h) (Δ G 1 v)) =
        ComplexCohomology.pullback (smoothInclusion M G 2) (Δ G 2 (Fin.snoc v F.unit))) :
    ∃ δ : Module.End ℂ V, (∀ u w, F.pairing (δ u) w = (-1) ^ k * F.pairing u (δ w)) ∧
      ∃ G₀, ∀ G, G₀ ≤ G → ∀ m, 1 ≤ m → ∀ v,
        ComplexCohomology.pullback (smoothInclusion M G m) (Δ G m v) =
          ComplexCohomology.pullback (smoothInclusion M G m)
            (firstVariation f δ (k + 1) (kappaClass M (k + 1) G m) v) := by
  classical
  obtain ⟨G₁, hG₁⟩ := hfree (2 * (k + 1))
  obtain ⟨G₂, hG₂⟩ := hforget
  let T : ∀ G m, weightedHomogeneousSubmodule ℂ (tautWeight m) (k + 1) →ₗ[ℂ]
      ComplexCohomology ((M.toModularGluingData.boundary G m)ᶜ : Set (M.space G m)) :=
    fun G m => (smoothEval M G m).toLinearMap.comp (Submodule.subtype _)
  have hT : ∀ G m, G₁ ≤ G → 1 ≤ m → Function.Injective (T G m) := fun G m hG hm =>
    (injective_iff_map_eq_zero _).2 fun P hP => Subtype.ext
      ((free_of_isFreelyGeneratedAt (hG₁ G hG m hm)).1 (k + 1) le_rfl P.1 P.2 hP)
  have hLex : ∀ G m, ∃ L : ComplexCohomology ((M.toModularGluingData.boundary G m)ᶜ :
      Set (M.space G m)) →ₗ[ℂ] weightedHomogeneousSubmodule ℂ (tautWeight m) (k + 1),
      G₁ ≤ G → 1 ≤ m → ∀ P, L (T G m P) = P := fun G m => by
    by_cases h : G₁ ≤ G ∧ 1 ≤ m
    · obtain ⟨L, hL⟩ := (T G m).exists_leftInverse_of_injective
        (LinearMap.ker_eq_bot.2 (hT G m h.1 h.2))
      exact ⟨L, fun _ _ P => LinearMap.congr_fun hL P⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose L hL using hLex
  let P : ∀ G m, MultilinearMap ℂ (fun _ : Fin m => V)
      (weightedHomogeneousSubmodule ℂ (tautWeight m) (k + 1)) := fun G m =>
    (L G m).compMultilinearMap
      ((ComplexCohomology.pullback (smoothInclusion M G m)).toLinearMap.compMultilinearMap (Δ G m))
  let val : ∀ (_G m : ℕ), (Fin (k + 1) → ℂ) → (Fin m → ℂ) →
      MultilinearMap ℂ (fun _ : Fin m => V) ℂ := fun G m κ ψ =>
    ((aeval (stablePoint κ ψ)).toLinearMap.comp (Submodule.subtype _)).compMultilinearMap (P G m)
  have hPhom : ∀ G m v, IsWeightedHomogeneous (tautWeight m) (P G m v).1 (k + 1) :=
    fun G m v => (P G m v).2
  have hP : ∀ G m, G₁ + 2 ≤ G → 1 ≤ m → ∀ v, ComplexCohomology.pullback (smoothInclusion M G m)
      (Δ G m v) = smoothEval M G m (P G m v).1 := fun G m hG hm v => by
    obtain ⟨Q, hQ, hQv⟩ := (free_of_isFreelyGeneratedAt (hG₁ G (by omega) m hm)).2 (k + 1) le_rfl
      _ ((hΔ.isPureDegree G m (by omega) v).pullback (smoothInclusion M G m))
    have e : P G m v = ⟨Q, hQ⟩ := by
      show L G m (ComplexCohomology.pullback (smoothInclusion M G m) (Δ G m v)) = _
      rw [← hQv]
      exact hL G m (by omega) hm ⟨Q, hQ⟩
    rw [e, hQv]
  have huniq : ∀ G m, G₁ + 2 ≤ G → 1 ≤ m → ∀ v Q, IsWeightedHomogeneous (tautWeight m) Q (k + 1) →
      ComplexCohomology.pullback (smoothInclusion M G m) (Δ G m v) = smoothEval M G m Q →
        (P G m v).1 = Q := fun G m hG hm v Q hQ hQv =>
    congrArg Subtype.val (hT G m (by omega) hm (a₁ := P G m v) (a₂ := ⟨Q, hQ⟩)
      ((hP G m hG hm v).symm.trans hQv))
  have hval : ∀ G m κ ψ v, val G m κ ψ v = eval (stablePoint κ ψ) (P G m v).1 :=
    fun G m κ ψ v => by simp [val, aeval_eq_eval]
  set G₀ := G₁ + G₂ + 2 with hG₀
  have hS : IsStableVariation f k G₀ val := by
    refine ⟨fun G m _ _ t κ ψ v => ?_, fun G m hG' hm σ κ ψ v => ?_, fun G hG' κ ψ t v => ?_,
      fun g₁ g₂ n₁ n₂ m h hm hg₁ hg₂ κ κ' ψ t v => ?_⟩
    · rw [hval, hval, ← eval_smul_of_isWeightedHomogeneous (hPhom G m v) t]
      refine eval_congr_of_isWeightedHomogeneous (hPhom G m v) fun s _ => ?_
      rcases s with i | a
      · simp only [stablePoint, tautWeight, Sum.elim_inl]
        split_ifs <;> simp
      · simp [stablePoint, tautWeight]
    · rw [hval, hval, huniq G m (by omega) hm (v ∘ σ) (rename (Sum.map id σ.symm) (P G m v).1)
        (isWeightedHomogeneous_rename (fun s => by cases s <;> rfl) (hPhom G m v))
        (by rw [← hΔ.relabel G m (by omega) σ v]
            exact pullback_relabel_eq_smoothEval H hF K (by omega) σ (hP G m (by omega) hm v)),
        eval_rename]
      refine eval_congr_of_isWeightedHomogeneous (hPhom G m v) fun s _ => ?_
      rcases s with i | a <;> simp [stablePoint]
    · have h : 2 < 2 * G + 1 := by omega
      rw [hval, hval, huniq G 2 (by omega) one_le_two (Fin.snoc v F.unit)
        (bind₁ (forgetSubst 1) (P G 1 v).1)
        (isWeightedHomogeneous_bind₁ (isWeightedHomogeneous_forgetSubst 1) (hPhom G 1 v))
        (by rw [← hG₂ G (by omega) h v]
            exact pullback_forget_eq_smoothEval hM H hG K h (hP G 1 (by omega) le_rfl v)),
        show eval (stablePoint κ (Fin.snoc ψ t)) (bind₁ (forgetSubst 1) (P G 1 v).1) =
          eval (fun s => eval (stablePoint κ (Fin.snoc ψ t)) (forgetSubst 1 s)) (P G 1 v).1 from
            eval₂Hom_bind₁ _ _ _ _]
      refine eval_congr_of_isWeightedHomogeneous (hPhom G 1 v) fun s hs => ?_
      rcases s with i | a
      · simp only [tautWeight, Sum.elim_inl] at hs
        simp [stablePoint, forgetSubst, show i ≤ k by omega, Fin.snoc]
      · simp [stablePoint, forgetSubst]
    · simp only [hval]
      exact eval_node_of_isTangentFamily H hF K hdiv f hΔ hG₁ (fun G m v => (P G m v).1) hPhom hP
        g₁ g₂ n₁ n₂ m h hm (by omega) (by omega) κ κ' ψ t v
  obtain ⟨δ, hsign, hδ⟩ := hS.exists_delta
  refine ⟨δ, hsign, 3 * G₀, fun G hG' m hm v => ?_⟩
  let Q : MvPolynomial (ℕ ⊕ Fin m) ℂ :=
    ∑ a, f.tqftValue G (Function.update v a (δ (v a))) • X (Sum.inr a) ^ (k + 1) -
      f.tqftValue G (Fin.snoc v (δ F.unit)) • X (Sum.inl k)
  have hQhom : IsWeightedHomogeneous (tautWeight m) Q (k + 1) :=
    (weightedHomogeneousSubmodule ℂ _ (k + 1)).sub_mem
      (IsWeightedHomogeneous.sum _ _ _ fun a _ =>
        (weightedHomogeneousSubmodule ℂ _ (k + 1)).smul_mem _
          (by simpa [tautWeight] using
            (isWeightedHomogeneous_X ℂ (tautWeight m) (Sum.inr a)).pow (k + 1)))
      ((weightedHomogeneousSubmodule ℂ _ (k + 1)).smul_mem _
        (isWeightedHomogeneous_X ℂ (tautWeight m) (Sum.inl k)))
  have hPQ : (P G m v).1 = Q := MvPolynomial.funext fun e => by
    have key := hδ G m hG' hm (fun i => e (Sum.inl i)) (fun a => e (Sum.inr a)) v
    rw [hval] at key
    refine (eval_congr_of_isWeightedHomogeneous (hPhom G m v) fun s hs => ?_).trans (key.trans ?_)
    · rcases s with i | a
      · simp only [tautWeight, Sum.elim_inl] at hs
        simp [stablePoint, show i ≤ k by omega]
      · simp [stablePoint]
    · simp [Q, smul_eq_C_mul]
  rw [hP G m (by omega) hm v, hPQ]
  simp only [Q, firstVariation, map_sub, map_sum, map_smul, map_pow, smoothEval_var,
    tautClass_inl H]
  rfl

end StableMappingClass.Recon
