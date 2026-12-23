/-
The actions of the R-matrices on a topological theory as multilinear families.
-/
import Canon.Lemmas.StableMappingClass.Recon.Bridge.ManyMarks
import Canon.Lemmas.StableMappingClass.Recon.Bridge.SectionSupport
import Canon.Lemmas.StableMappingClass.Recon.Connected.SmoothJoined
import Canon.Lemmas.StableMappingClass.Recon.GraphSum.Action
import Canon.Lemmas.StableMappingClass.Recon.GraphSum.Coeff
import Canon.Lemmas.StableMappingClass.Recon.Semisimple.VertexFamily

/-!
# The action families

For an `R`-matrix the sum over the numbers of edges, with the translate at the vertices, is
multilinear in the vectors at the legs and is `R(Tω)`.  On the smooth curves only the term
without edges is left, so its part of degree zero is `ω` and forgetting a point of a curve with
two points inserts the unit.

## Main definitions

* `StableMappingClass.Recon.actionFamily f R`: the family.

## Main results

* `isTranslation_vertexFamily`, `isRMatrixAction_actionFamily`: it is the action.
* `degreePart_zero_actionFamily`: the part of degree zero.
* `pullback_forget_actionFamily`: the forget law on the smooth curves.
-/

open DirectSum AlgebraicTopology Finset ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}} {V : Type} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {F : UnitalCohFT M V} (f : Frame F) (R : RMatrix F.pairing)

/-- The translate at the vertices of `R(Tω)`. -/
def vertexFamily (g n : ℕ) :
    MultilinearMap ℂ (fun _ : Fin n => V) (ComplexCohomology (M.space g n)) :=
  translationFamily f (R.translationCoeff F.unit) g n

/-- **The family `R(Tω)`**, as sums over the numbers of edges. -/
def actionFamily (g n : ℕ) :
    MultilinearMap ℂ (fun _ : Fin n => V) (ComplexCohomology (M.space g n)) :=
  ∑ N ∈ Finset.range (3 * g + n - 2), ∑ p ∈ Fintype.piFinset fun _ => nodeIndex g n f.rank,
    ((MultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).compLinearMap fun a =>
        ((Finsupp.lapply (p a).2).comp f.basis.repr.toLinearMap).comp
          (R.invCoeff (p a).1)).smulRight
      (graphCoeff M (edgeMatrix F.pairing_nondegenerate R f.basis)
        (vertexCoeff M (vertexFamily f R) f.basis) N g n p)

/-- Its values. -/
theorem actionFamily_apply (g n : ℕ) (v : Fin n → V) :
    actionFamily f R g n v =
      actionSum (vertexFamily f R) R f.basis F.pairing_nondegenerate g n v := by
  simp [actionFamily, actionSum, legCoeff]

variable (H : IntersectionFacts M) (K : KappaFacts M)

include H K

/-- The translate at the vertices is the translate. -/
theorem isTranslation_vertexFamily :
    M.IsTranslation (R.translationCoeff F.unit) (fun g n => ⇑(F.degreeZero.omega g n))
      fun g n => ⇑(vertexFamily f R g n) :=
  isTranslation_translationFamily f H K rfl (translationCoeff_of_lt_two R F.unit Nat.one_lt_two)

/-- The translate is natural in the points. -/
theorem pullback_relabel_vertexFamily (g n : ℕ) (h : 2 < 2 * g + n) (σ : Equiv.Perm (Fin n))
    (v : Fin n → V) :
    ComplexCohomology.pullback (M.relabel (g := g) σ).hom (vertexFamily f R g n v) =
      vertexFamily f R g n (v ∘ σ) :=
  (isGluingFamily_translationFamily f H K rfl
    (translationCoeff_of_lt_two R F.unit Nat.one_lt_two)).relabel g n h σ v

/-- The translate is even. -/
theorem isEvenClass_vertexFamily (g n : ℕ) (h : 2 < 2 * g + n) (v : Fin n → V) :
    IsEvenClass (vertexFamily f R g n v) := by
  rw [vertexFamily, translationFamily_apply]
  refine IsEvenClass.sum fun a _ => (IsEvenClass.sum fun m _ => ?_).smul _
  rw [kappaSeries]
  refine IsEvenClass.smul _ (isEvenClass_of_isPushforward H h (fun q hq x hx => ?_) ?_
    (K.push g n h m fun _ => translationPoly f (R.translationCoeff F.unit) (2 * (3 * g + n)) a))
  · refine H.toIntegralFacts.eq_zero (by omega) hx ?_
    rintro rfl
    exact (Nat.not_odd_iff_even.2 (even_two_mul _)) hq
  · refine IsEvenClass.list_prod fun y hy => ?_
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hy
    induction (Polynomial.X * translationPoly f (R.translationCoeff F.unit) (2 * (3 * g + n)) a)
      using Polynomial.induction_on' with
    | add p q hp hq =>
      intro k hk
      rw [map_add, map_add, hp k hk, hq k hk, add_zero]
    | monomial k c =>
      rw [Polynomial.aeval_monomial, ← Algebra.smul_def]
      exact ((isEvenClass_of_isPureDegree even_two
        (⟨M.psi _, rfl⟩ : IsPureDegree 2 (M.psiClass _))).pow k).smul c

variable (G : GraphGlueFacts M) (hψ : PsiGluingFacts M)

include G hψ

/-- **The family is the action.** -/
theorem isRMatrixAction_actionFamily :
    M.IsRMatrixAction F.pairing_nondegenerate R (fun g n => ⇑(vertexFamily f R g n))
      fun g n => ⇑(actionFamily f R g n) :=
  (isRMatrixAction_iff (vertexFamily f R) (fun _ _ _ _ => rfl) R H G hψ
    (fun g n h v => isEvenClass_vertexFamily f R H K g n h v)
    (fun g n h σ v => pullback_relabel_vertexFamily f R H K g n h σ v) f.basis _).2
      fun g n _ v => actionFamily_apply f R g n v

/-- The action is a translate and an action. -/
theorem exists_isTranslation_isRMatrixAction :
    ∃ Θ : M.ClassFamily V,
      M.IsTranslation (R.translationCoeff F.unit) (fun g n => ⇑(F.degreeZero.omega g n)) Θ ∧
        M.IsRMatrixAction F.pairing_nondegenerate R Θ (fun g n => ⇑(actionFamily f R g n)) :=
  ⟨_, isTranslation_vertexFamily f R H K, isRMatrixAction_actionFamily f R H K G hψ⟩

/-- **The part of degree zero.** -/
theorem degreePart_zero_actionFamily (hM : M.IsDeligneMumford) {g n : ℕ} (h : 2 < 2 * g + n)
    (v : Fin n → V) :
    degreePart (M.space g n) 0 (actionFamily f R g n v) = f.tqftValue g v • 1 := by
  rw [← sub_eq_zero]
  refine eq_zero_of_degreeZero_of_smooth hM h ?_ ?_
  · rw [map_sub, map_smul, ComplexCohomology.degreeZero_one, degreePart_zero]
    exact congrArg (· - _)
      ((isPureDegree_degreePart 0 (actionFamily f R g n v)).degreePart_eq 0 |>.trans (if_pos rfl))
  rw [map_sub, sub_eq_zero, ← degreePart_pullback,
    H.pullback_action (isRMatrixAction_actionFamily f R H K G hψ) h, degreePart_pullback, map_sum]
  refine congrArg _ ((Fintype.sum_eq_single (fun _ => ⟨0, by omega⟩) fun k hk => ?_).trans ?_)
  · rw [degreePart_mul_of_isPureDegree (isPureDegree_psiProduct M _), if_neg]
    rw [← Finset.sum_mul]
    intro h0
    exact hk (funext fun a => Fin.ext ((Finset.sum_eq_zero_iff.1
      (by omega : ∑ a, (k a : ℕ) = 0)) a (Finset.mem_univ a)))
  · rw [degreePart_mul_of_isPureDegree (isPureDegree_psiProduct M _)]
    simp only [Finset.sum_const_zero, zero_mul, le_refl, if_true, Nat.sub_zero, invCoeff_zero,
      Module.End.one_apply, psiProduct, pow_zero]
    rw [degreePart_translation_zero H f (fun j hj => translationCoeff_of_lt_two R F.unit hj)
      (isTranslation_vertexFamily f R H K) h, List.prod_eq_one, mul_one]
    intro y hy
    obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hy
    rfl

/-- **The forget law on the smooth curves with two points.** -/
theorem pullback_forget_actionFamily (hM : M.IsDeligneMumford) (hG : ForgetFacts M) (g : ℕ)
    (h : 2 < 2 * g + 1) (v : Fin 1 → V) :
    ComplexCohomology.pullback (smoothInclusion M g 2)
        (ComplexCohomology.pullback (M.forget h) (actionFamily f R g 1 v)) =
      ComplexCohomology.pullback (smoothInclusion M g 2)
        (actionFamily f R g 2 (Fin.snoc v F.unit)) := by
  have hA := isRMatrixAction_actionFamily f R H K G hψ
  have h' : 2 < 2 * g + 2 := by omega
  obtain ⟨pt⟩ := H.nonempty_zero_three
  have hT1 : R.translationCoeff F.unit 1 = 0 := translationCoeff_of_lt_two R F.unit Nat.one_lt_two
  -- a power of `ψ` above the dimension vanishes
  have hext : ∀ (x : ℕ → ComplexCohomology (M.space g 1)),
      ∑ k : Fin (3 * g + 1 - 2), x k * M.psiClass (0 : Fin 1) ^ (k : ℕ) =
        ∑ k : Fin (3 * g + 2 - 2), x k * M.psiClass (0 : Fin 1) ^ (k : ℕ) := fun x => by
    rw [Fin.sum_univ_eq_sum_range (fun k => x k * M.psiClass (g := g) (0 : Fin 1) ^ k),
      Fin.sum_univ_eq_sum_range (fun k => x k * M.psiClass (g := g) (0 : Fin 1) ^ k)]
    refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun k _ hk => ?_
    rw [Finset.mem_range] at hk
    rw [H.eq_zero_of_isPureDegree h (IsPureDegree.pow
      (⟨M.psi _, rfl⟩ : IsPureDegree 2 (M.psiClass (0 : Fin 1))) k) (by omega), mul_zero]
  refine (pullback_smoothInclusion_forget hM h (H.pullback_action hA h v)).trans ?_
  rw [H.pullback_action hA h' (Fin.snoc v F.unit)]
  have hone : ∑ k : Fin 1 → Fin (3 * g + 1 - 2),
      vertexFamily f R g 1 (fun a => R.invCoeff (k a) (v a)) * psiProduct M (fun a => (k a : ℕ)) =
      ∑ k : Fin (3 * g + 1 - 2), vertexFamily f R g 1 (fun a => R.invCoeff (k : ℕ) (v a)) *
        M.psiClass (0 : Fin 1) ^ (k : ℕ) := by
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) _) _ _ fun k => ?_
    simp only [psiProduct, List.ofFn_succ, List.ofFn_zero, List.prod_singleton,
      Equiv.funUnique_apply, Fin.default_eq_zero]
    congr 2
    funext a
    rw [Subsingleton.elim a 0]
  rw [show (∑ k : Fin 1 → Fin (3 * g + 1 - 2), _) = _ from hone,
    hext fun k => vertexFamily f R g 1 fun a => R.invCoeff k (v a)]
  simp only [map_sum, map_mul, map_pow,
    pullback_forget_psiClass hM hG pt (fun _ _ hs i _ hD =>
      pullback_smoothInclusion_sectionClass hM hs i pt hD) h, vertexFamily,
    pullback_forget_translationFamily f H K rfl hT1 h, Finset.sum_mul]
  rw [← Finset.univ.sum_product']
  refine Fintype.sum_equiv (finTwoArrowEquiv _).symm _ _ fun k => ?_
  rw [mul_assoc]
  refine congrArg₂ (· * ·) ?_ ?_
  · refine congrArg _ (congrArg _ (funext fun a => ?_))
    refine Fin.lastCases ?_ (fun b => ?_) a
    · rw [Fin.snoc_last, Fin.snoc_last]
      show _ = R.invCoeff (k.2 : ℕ) F.unit
      simp only [RMatrix.translationCoeff, sub_sub_cancel]
    · obtain rfl := Subsingleton.elim b 0
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      rfl
  · simp only [psiProduct, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
      map_mul, map_pow]
    exact (((isEvenClass_of_isPureDegree even_two (⟨M.psi _, rfl⟩ :
      IsPureDegree 2 (M.psiClass (g := g) (Fin.last 1)))).pullback
        (smoothInclusion M g 2)).pow _).commute _

end StableMappingClass.Recon
