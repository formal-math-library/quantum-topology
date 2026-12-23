/-
The dilaton equation for the actions of the R-matrices.
-/
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.GluingIntegrals
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Discharge.ForgetSquare
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.KappaZero
import Canon.Lemmas.StableMappingClass.Recon.GraphGlue.ProductPush
import Canon.Lemmas.StableMappingClass.Recon.GraphSum.Dilaton
import Canon.Lemmas.StableMappingClass.Recon.Semisimple.ActionFamily

/-!
# The dilaton equation for `R(Tω)`

A point of a vertex of `Tω` carrying `R⁻¹(ψ)1` is the point forgotten: with one more `ψ` it pushes
forward to `κ₀ = 2g - 2 + n` times the vertex.  So the equation holds along the edges, and on a
curve without points it determines the action from the curves with one point.

Route: the forget law of the translate, the projection formula and the recursion on the edges.

## Main results

* `isPushforward_forget_psiClass`: `ψ` at the forgotten point pushes forward to `2g - 2 + n`.
* `isPushforward_prodMap_forget`: cross products along forgetting in one factor.
* `forgetGlueFacts_of_isDeligneMumford`: forgetting the new point commutes with gluing.
* `satisfiesDilaton_vertexFamily`: the equation at a vertex.
* `isPushforward_forget_actionFamily`: the equation for the action without points.
-/

open DirectSum AlgebraicTopology Finset ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}}

/-- **`ψ` at the forgotten point pushes forward to `2g - 2 + n`.** -/
theorem isPushforward_forget_psiClass (hM : M.IsDeligneMumford) (hF : PsiGluingFacts M)
    (hG : ForgetFacts M) (hB : GluingBaseChange M) {g n : ℕ} (h : 2 < 2 * g + n) :
    IsPushforward (M.forget h) (M.integral g (n + 1)) (M.integral g n) (M.psiClass (Fin.last n))
      ((2 * (g : ℂ) - 2 + n) • (1 : ComplexCohomology (M.space g n))) := by
  have := isPushforward_kappaClass (j := 0) M h (exists_isPushforward_space hM h _ _ _)
  rwa [zero_add, pow_one, kappaClass_zero_eq hM hF hG hB h] at this

/-- **Push-forward of a cross product along forgetting in the second factor.** -/
theorem isPushforward_prodMap_forget (hM : M.IsDeligneMumford) {g₁ n₁ g₂ n₂ : ℕ}
    (h₁ : 2 < 2 * g₁ + n₁) (h₂ : 2 < 2 * g₂ + n₂) (a : ComplexCohomology (M.space g₁ n₁))
    {b : ComplexCohomology (M.space g₂ (n₂ + 1))} {b' : ComplexCohomology (M.space g₂ n₂)}
    (hb : IsPushforward (M.forget h₂) (M.integral g₂ (n₂ + 1)) (M.integral g₂ n₂) b b') :
    IsPushforward ((ContinuousMap.id _).prodMap (M.forget h₂)) (pairIntegral M g₁ n₁ g₂ (n₂ + 1))
      (pairIntegral M g₁ n₁ g₂ n₂) (pairClass a b) (pairClass a b') := by
  have hodd : ∀ {g n : ℕ}, 2 < 2 * g + n → ∀ k, Odd k → ∀ y, IsPureDegree k y →
      M.integral g n y = 0 := fun h k hk y hy =>
    (integralFacts_of_isDeligneMumford hM).eq_zero h hy (by
      rintro rfl
      exact (Nat.not_odd_iff_even.2 (even_two_mul _)) hk)
  refine isPushforward_prodMap (fun k => finiteDimensional_cohomology_space hM h₁ k)
    (fun u w => pairIntegral_cross hM _ _ _ _ u w) (fun u w => pairIntegral_cross hM _ _ _ _ u w)
    (hodd (by omega)) (hodd h₂) (fun γ => ?_) hb
  rw [ComplexCohomology.pullback, singularCohomologyRingMap_id]
  rfl

/-- **Forgetting the new point commutes with gluing.** -/
theorem forgetGlueFacts_of_isDeligneMumford (hM : M.IsDeligneMumford) : ForgetGlueFacts M where
  toRelabelFacts := relabelFacts_of_isDeligneMumford hM
  glueSep _ _ _ _ _ _ h h' hs hs₂ _ := forget_comp_glueSepRight _ hM h h' hs hs₂
  glueNonsep _ _ _ h hs hs' := forget_comp_glueNonsepNew _ hM h hs hs'
  pairClass _ _ _ _ h₁ h₂ a _ _ hb := isPushforward_prodMap_forget hM h₁ h₂ a hb

/-- No graph has more edges than the dimension. -/
theorem graphCoeff_eq_zero_of_edges {r : ℕ} (E : ℕ × Fin r → ℕ × Fin r → ℂ)
    (c : ∀ g n, (Fin n → ℕ × Fin r) → ComplexCohomology (M.space g n)) :
    ∀ N g n, 2 < 2 * g + n → 3 * g + n - 2 ≤ N → ∀ p, graphCoeff M E c N g n p = 0 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro g n h hN p
  rcases N with _ | N
  · omega
  rw [graphCoeff_succ, boundaryPush, Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero, smul_zero,
    smul_zero]
  · intro z _
    have := z.2
    rw [edgeLoop, pairSum, Finset.sum_eq_zero, map_zero]
    intro x _
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [ih N (by omega) _ _ (by omega) (by omega), smul_zero]
  · intro s _
    rw [edgePair, pairSum, Finset.sum_eq_zero, map_zero]
    intro x _
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [Finset.sum_eq_zero, smul_zero]
    intro a _
    have := s.genus_eq
    have := s.card_add_card_compl
    have := s.stable_fst
    have := s.stable_snd
    by_cases ha : 3 * s.genusFst + (s.legs.card + 1) - 2 ≤ a
    · rw [ih _ (by omega) _ _ s.stable_fst ha, pairClass, map_zero, zero_mul]
    · rw [ih (N - a) (by omega) _ _ s.stable_snd (by omega), pairClass, map_zero, mul_zero]

/-- Factors which agree next to a class agree in a product next to it. -/
theorem mul_prod_ofFn_congr {A : Type*} [Monoid A] {z : A} (hz : ∀ x, Commute z x) :
    ∀ {n : ℕ} {x y : Fin n → A}, (∀ i, z * x i = z * y i) →
      z * (List.ofFn x).prod = z * (List.ofFn y).prod
  | 0, _, _, _ => rfl
  | n + 1, x, y, h => by
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, ← mul_assoc, h 0, (hz _).eq,
      mul_assoc, mul_prod_ofFn_congr hz fun i => h i.succ, ← mul_assoc, ← (hz _).eq, mul_assoc]

/-- Next to the class at the forgotten point the classes of the others are pulled back. -/
theorem psiClass_mul_psiProduct_snoc (hM : M.IsDeligneMumford) (hF : PsiGluingFacts M)
    (hG : ForgetFacts M) (H : IntersectionFacts M) {g n : ℕ} (h : 2 < 2 * g + n) (k : Fin n → ℕ)
    (j : ℕ) :
    M.psiClass (Fin.last n) * psiProduct M (Fin.snoc k j) =
      M.psiClass (Fin.last n) * (M.psiClass (Fin.last n) ^ j *
        ComplexCohomology.pullback (M.forget h) (psiProduct M k)) := by
  obtain ⟨pt⟩ := H.nonempty_zero_three
  have := subsingleton_space_zero_three hM
  set z : ComplexCohomology (M.space g (n + 1)) := M.psiClass (Fin.last n) with hz
  have hc : ∀ x, Commute z x := commute_psiClass M _
  have key : ∀ i : Fin n, z * M.psiClass i.castSucc =
      z * ComplexCohomology.pullback (M.forget h) (M.psiClass i) := by
    rcases n with _ | m
    · exact fun i => i.elim0
    intro i
    obtain ⟨D, hD, -⟩ := exists_sectionClass hM h i pt
    have h0 := (psiClass_mul_eq_zero hF h (H.eq_zero_of_integral_mul g _ (by omega)) i pt hD).2
    rw [hG.psiClass_castSucc g m h i pt D hD, mul_add, hz, h0, add_zero]
  have hpow : ∀ (i : Fin n) (e : ℕ), z * M.psiClass i.castSucc ^ e =
      z * ComplexCohomology.pullback (M.forget h) (M.psiClass i ^ e) := fun i e => by
    rw [map_pow, ← List.prod_replicate, ← List.prod_replicate, ← List.ofFn_const, ← List.ofFn_const]
    exact mul_prod_ofFn_congr hc fun _ => key i
  rw [psiProduct, psiProduct, List.ofFn_succ', List.concat_eq_append, List.prod_append,
    List.prod_singleton, Fin.snoc_last, ← ((hc _).pow_left j).eq, ← mul_assoc, ← mul_assoc,
    ((Commute.refl z).pow_right j).eq, mul_assoc, mul_assoc, map_list_prod, List.map_ofFn]
  refine congrArg (z ^ j * ·) ?_
  refine mul_prod_ofFn_congr hc fun i => ?_
  rw [Function.comp_apply, Fin.snoc_castSucc]
  exact hpow i _

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {F : UnitalCohFT M V}
  (f : Frame F) (R : RMatrix F.pairing) (hM : M.IsDeligneMumford) (hψ : PsiGluingFacts M)
  (hG : ForgetFacts M) (hB : GluingBaseChange M) (H : IntersectionFacts M) (K : KappaFacts M)

include hM hψ hG hB H K

/-- **The equation at a vertex**: the new point carries `R⁻¹(ψ)1`. -/
theorem satisfiesDilaton_vertexFamily (E : ℕ × Fin f.rank → ℕ × Fin f.rank → ℂ) :
    SatisfiesDilaton M E (vertexCoeff M (vertexFamily f R) f.basis)
      (fun x => f.basis.repr (R.invCoeff x.1 F.unit) x.2) 0 := by
  intro g n h p L hL
  set z : ComplexCohomology (M.space g (n + 1)) := M.psiClass (Fin.last n) with hz
  have hc : ∀ x, Commute z x := commute_psiClass M _
  let w : ℕ → ComplexCohomology (M.space g (n + 1)) := fun k =>
    vertexFamily f R g (n + 1) (Fin.snoc (fun a => f.basis (p a).2) (R.invCoeff k F.unit))
  -- the sum over the vectors at the new point
  have hsum : ∀ k, ∑ i, f.basis.repr (R.invCoeff k F.unit) i •
      vertexCoeff M (vertexFamily f R) f.basis g (n + 1) (Fin.snoc p (k, i)) =
        w k * psiProduct M (Fin.snoc (fun a => (p a).1) k) := fun k => by
    have hsn : ∀ (i : Fin f.rank),
        vertexCoeff M (vertexFamily f R) f.basis g (n + 1) (Fin.snoc p (k, i)) =
          vertexFamily f R g (n + 1) (Fin.snoc (fun a => f.basis (p a).2) (f.basis i)) *
            psiProduct M (Fin.snoc (fun a => (p a).1) k) := fun i => by
      rw [vertexCoeff]
      congr 2 <;> funext a <;> induction a using Fin.lastCases <;> simp
    simp only [hsn, ← smul_mul_assoc, ← Finset.sum_mul]
    refine congrArg (· * _) ?_
    simp only [w]
    conv_rhs => rw [← f.basis.sum_repr (R.invCoeff k F.unit)]
    have hupd : ∀ x : V, vertexFamily f R g (n + 1) (Fin.snoc (fun a => f.basis (p a).2) x) =
        (vertexFamily f R g (n + 1)).toLinearMap (Fin.snoc (fun a => f.basis (p a).2) 0)
          (Fin.last n) x := fun x => by
      rw [MultilinearMap.toLinearMap_apply, Fin.update_snoc_last]
    simp only [hupd, map_sum, map_smul]
  have hT : ∀ k : ℕ, (if k = 0 then F.unit else 0) - R.translationCoeff F.unit (k + 1) =
      R.invCoeff k F.unit := fun k => by
    rw [RMatrix.translationCoeff, sub_sub_cancel]
  -- the powers above the dimension vanish
  have hext : ∑ k ∈ range L, w k * z ^ k = ∑ k : Fin (3 * g + (n + 1) - 2), w k * z ^ (k : ℕ) := by
    rw [Fin.sum_univ_eq_sum_range fun k => w k * z ^ k]
    refine (Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun k _ hk => ?_).symm
    rw [Finset.mem_range] at hk
    rw [H.eq_zero_of_isPureDegree (by omega)
      (IsPureDegree.pow (⟨M.psi _, rfl⟩ : IsPureDegree 2 z) k) (by omega), mul_zero]
  have hfor : ∑ k : Fin (3 * g + (n + 1) - 2), w k * z ^ (k : ℕ) =
      ComplexCohomology.pullback (M.forget h) (vertexFamily f R g n fun a => f.basis (p a).2) := by
    refine Eq.symm ((pullback_forget_translationFamily f H K rfl
      (translationCoeff_of_lt_two R F.unit Nat.one_lt_two) h _).trans ?_)
    simp only [hT]
    rfl
  have key : dilatonCoeff M E (vertexCoeff M (vertexFamily f R) f.basis)
      (fun x => f.basis.repr (R.invCoeff x.1 F.unit) x.2) L 0 g n p =
        z * ComplexCohomology.pullback (M.forget h)
          (vertexCoeff M (vertexFamily f R) f.basis g n p) := by
    simp only [dilatonCoeff, graphCoeff_zero]
    rw [Finset.sum_product]
    simp only [hsum]
    rw [vertexCoeff, map_mul, ← hfor, ← hext, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_assoc, (hc (w k)).eq, mul_assoc, psiClass_mul_psiProduct_snoc hM hψ hG H h,
      ← mul_assoc, ← (hc (w k)).eq, mul_assoc, mul_assoc]
  rw [key, graphCoeff_zero]
  simpa only [smul_mul_assoc, one_mul] using
    (IsPushforward.projection (isPushforward_forget_psiClass hM hψ hG hB h))
      (vertexCoeff M (vertexFamily f R) f.basis g n p)

variable (C : GluingCalculus M)
  (hc : IsVertexClass (vertexCoeff M (vertexFamily f R) f.basis))
  (hE : ∀ x y, edgeMatrix F.pairing_nondegenerate R f.basis x y =
    edgeMatrix F.pairing_nondegenerate R f.basis y x)

include C hc hE

/-- **The dilaton equation for the action without points.** -/
theorem isPushforward_forget_actionFamily (g : ℕ) (h : 2 < 2 * g + 0) (v : Fin 0 → V) :
    IsPushforward (M.forget h) (M.integral g 1) (M.integral g 0)
      (M.psiClass (Fin.last 0) * actionFamily f R g 1 (Fin.snoc v F.unit))
      ((2 * (g : ℂ) - 2) • actionFamily f R g 0 v) := by
  classical
  have hD := C.satisfiesDilaton H (forgetGlueFacts_of_isDeligneMumford hM) hc hE
    (satisfiesDilaton_vertexFamily f R hM hψ hG hB H K
      (edgeMatrix F.pairing_nondegenerate R f.basis))
  let p₀ : Fin 0 → ℕ × Fin f.rank := fun i => i.elim0
  let G : ℕ → ∀ n, (Fin n → ℕ × Fin f.rank) → ComplexCohomology (M.space g n) := fun N =>
    graphCoeff M (edgeMatrix F.pairing_nondegenerate R f.basis)
      (vertexCoeff M (vertexFamily f R) f.basis) N g
  have h1 : ∀ N, ∑ p ∈ Fintype.piFinset fun _ => nodeIndex g 1 f.rank,
      legCoeff R f.basis (Fin.snoc v F.unit : Fin 1 → V) p • G N 1 p =
        ∑ x ∈ Finset.range (3 * g + 1 - 2) ×ˢ univ,
          f.basis.repr (R.invCoeff x.1 F.unit) x.2 • G N 1 (Fin.snoc p₀ x) := fun N => by
    refine Finset.sum_bij' (fun p _ => p 0) (fun x _ => Fin.snoc p₀ x) (fun p hp => ?_)
      (fun x hx => ?_) (fun p _ => ?_) (fun x _ => ?_) (fun p _ => ?_)
    · exact Fintype.mem_piFinset.1 hp 0
    · exact Fintype.mem_piFinset.2 fun a => by
        rwa [Subsingleton.elim (α := Fin 1) a (Fin.last 0), Fin.snoc_last]
    · funext a
      rw [Subsingleton.elim (α := Fin 1) a (Fin.last 0), Fin.snoc_last]
      rfl
    · exact Fin.snoc_last _ _
    · have hp : p = Fin.snoc p₀ (p 0) := funext fun a => by
        rw [Subsingleton.elim (α := Fin 1) a (Fin.last 0), Fin.snoc_last]
        rfl
      rw [← hp]
      rw [legCoeff, Fintype.prod_eq_single (0 : Fin (0 + 1))
        fun a ha => absurd (Subsingleton.elim (α := Fin 1) a 0) ha,
        show (0 : Fin (0 + 1)) = Fin.last 0 from rfl, Fin.snoc_last]
  have h0 : ∀ N, ∑ p ∈ Fintype.piFinset fun _ => nodeIndex g 0 f.rank,
      legCoeff R f.basis v p • G N 0 p = G N 0 p₀ := fun N => by
    rw [Finset.sum_eq_single p₀]
    · simp [legCoeff]
    · exact fun p _ hp => absurd (funext fun a => a.elim0) hp
    · exact fun hp => absurd (Fintype.mem_piFinset.2 fun a => a.elim0) hp
  rw [actionFamily_apply, actionFamily_apply, actionSum, actionSum]
  simp only [G] at h1 h0
  simp only [h1, h0, Finset.mul_sum, Finset.smul_sum]
  rw [Finset.sum_subset (Finset.range_subset_range.2 (by omega : 3 * g + 0 - 2 ≤ 3 * g + 1 - 2))
    fun N _ hN => by
      rw [graphCoeff_eq_zero_of_edges _ _ N g 0 h (by simpa using hN), smul_zero]]
  refine IsPushforward.sum fun N _ => ?_
  have := hD N g 0 h p₀ (3 * g + 1 - 2) (by omega)
  simpa only [dilatonCoeff, Finset.mul_sum, Nat.cast_zero, add_zero] using this

end StableMappingClass.Recon
