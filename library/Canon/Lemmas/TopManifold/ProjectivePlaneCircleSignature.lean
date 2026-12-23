/-
A space whose equivariant signature over the integers differs from its ordinary one.
-/
import Canon.Lemmas.Bordism.FundamentalCycleCollar
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.GordonLitherland.Branched.CupNormalisationWinding
import Canon.Lemmas.TopManifold.ProjectivePlaneCyclicSignature

/-!
# The twisted signature can differ from the ordinary one

In `X = CP² × (ℝ / ℤ)` take the cycle `CP² × 0` and the edge cochain that counts the turns around
the circle.  Over the trivial group the form on this cycle is that of the projective plane, of
signature `1`.  Twisted, a cocycle has on the line a value `v` which moving once around the circle
multiplies by the generator `t`; so `(t - 1) v = 0`, every intersection number vanishes and the
signature is `0`.

## Main results

* `GroupRing.isL2Signature_zero`: the zero matrix has signature `0`.
* `Kirby.ProjectivePlane.exists_isEquivariantL2Signature_zero_and_one`: one chain with
  equivariant signature `0` over the integers and `1` over the trivial group.
-/

open scoped Manifold ContDiff
open CategoryTheory Simplicial Opposite Set Module AlgebraicTopology MeasureTheory SingularSimplex

noncomputable section

namespace GroupRing

/-- The zero matrix has `L²`-signature `0`. -/
theorem isL2Signature_zero {Γ : Type*} [Group Γ] (k : ℕ) :
    IsL2Signature (fun _ _ => 0 : Matrix (Fin k) (Fin k) (MonoidAlgebra ℂ Γ)) 0 := by
  refine ⟨fun i j => by simp [adjointElement], ENNReal.ofReal k • Measure.dirac (0 : ℝ),
    Measure.smul_finite _ ENNReal.ofReal_ne_top, ⟨0, by simp⟩, fun n => ?_, by
      simp [Measure.dirac_apply' _ measurableSet_Ioi, Measure.dirac_apply' _ measurableSet_Iio]⟩
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (Nat.cast_nonneg k),
    show (fun _ _ => 0 : Matrix (Fin k) (Fin k) (MonoidAlgebra ℂ Γ)) =
      (0 : Matrix (Fin k) (Fin k) (MonoidAlgebra ℂ Γ)) from rfl]
  cases n with
  | zero => simp [powerTrace, MonoidAlgebra.one_def]
  | succ m => simp [powerTrace, zero_pow (Nat.succ_ne_zero m)]

/-- The generator of the integers moves every element of the group algebra except `0`. -/
theorem eq_zero_of_single_mul_eq_self {v : MonoidAlgebra ℂ (Multiplicative ℤ)}
    (hv : MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) (1 : ℂ) * v = v) : v = 0 := by
  set t := Multiplicative.ofAdd (1 : ℤ)
  have hstep : ∀ g, v.coeff (t * g) = v.coeff g := fun g => by
    conv_lhs => rw [← hv]
    simp
  by_contra hne
  obtain ⟨g, hg⟩ : ∃ g, v.coeff g ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (by ext g; simpa using h g)
  have hpow : ∀ n : ℕ, t ^ n * g ∈ v.coeff.support := fun n => by
    induction n with
    | zero => simpa using hg
    | succ n ih =>
      rw [Finsupp.mem_support_iff] at ih ⊢
      rwa [pow_succ', mul_assoc, hstep]
  have hi : Function.Injective fun n : ℕ => t ^ n * g := fun a b h => by
    have h' := congrArg Multiplicative.toAdd (mul_right_cancel (h : t ^ a * g = t ^ b * g))
    simpa [t] using h'
  exact (Set.infinite_range_of_injective hi).mono (range_subset_iff.2 hpow)
    v.coeff.support.finite_toSet

end GroupRing

namespace TopManifold.IsEquivariantL2Signature

variable {V W : Type} [TopologicalSpace V] [TopologicalSpace W] {Γ : Type} [Group Γ]

/-- Intersection numbers on the image of a chain are those of the pulled back cochains. -/
theorem equivariantPairing_singularChainPush (a : singularCochain W Γ 1) (f : C(V, W))
    (z : singularChain V 4) (φ ψ : singularCochain W (MonoidAlgebra ℂ Γ) 2) :
    equivariantPairing a (singularChainPush 4 f z) φ ψ =
      equivariantPairing (a ∘ singularSimplexMap 1 f) z (φ ∘ singularSimplexMap 2 f)
        (ψ ∘ singularSimplexMap 2 f) := by
  rw [equivariantPairing, linearCombination_singularChainPush]
  rfl

/-- The twisted coboundary commutes with pulling back. -/
theorem equivariantCoboundary_comp_singularSimplexMap (a : singularCochain W Γ 1) (f : C(V, W))
    {n : ℕ} (φ : singularCochain W (MonoidAlgebra ℂ Γ) n) :
    equivariantCoboundary (a ∘ singularSimplexMap 1 f) (φ ∘ singularSimplexMap n f) =
      equivariantCoboundary a φ ∘ singularSimplexMap (n + 1) f :=
  rfl

end TopManifold.IsEquivariantL2Signature

namespace Kirby.ProjectivePlane

open TopManifold TopManifold.IsEquivariantL2Signature

/-- The product of the projective plane with the circle. -/
private abbrev X := ProjectivePlane × AddCircle (1 : ℝ)

/-- The representative in `[0, 1)`. -/
private def frac (c : AddCircle (1 : ℝ)) : ℝ := (AddCircle.equivIco 1 0 c : ℝ)

private theorem coe_frac (c : AddCircle (1 : ℝ)) : (frac c : AddCircle (1 : ℝ)) = c :=
  (AddCircle.equivIco 1 0).symm_apply_apply c

private theorem frac_coe (u : ℝ) : frac (u : AddCircle (1 : ℝ)) = Int.fract u := by
  rw [frac, AddCircle.coe_equivIco_mk_apply]
  simp

/-- The turns of a singular edge around the circle. -/
private def turns : singularCochain X (Multiplicative ℤ) 1 := fun σ =>
  Multiplicative.ofAdd (AddCircle.windingCochain (fun q : X => q.2) frac σ)

private theorem isGroupCocycle_turns : IsGroupCocycle turns := by
  intro σ
  set w := AddCircle.windingCochain (fun q : X => q.2) frac
  have h := (AddCircle.isVanishingOn_coboundary_windingCochain (D := (univ : Set X))
    one_ne_zero coe_frac (continuous_snd : Continuous fun q : X => q.2).continuousOn) σ
      fun _ => mem_univ _
  have e : ∀ (i j : Fin 3) (hij : i ≤ j) (k : Fin 3),
      (∀ l : Fin 2, k.succAbove l = ![i, j] l) →
      edgeValue turns i j hij σ =
        Multiplicative.ofAdd (w ((TopCat.toSSet.obj (TopCat.of X)).δ k σ)) :=
    fun i j hij k hk => by
    refine congrArg (fun g : ⦋1⦌ ⟶ ⦋2⦌ => turns ((TopCat.toSSet.obj (TopCat.of X)).map g.op σ))
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun l => ?_)))
    rw [show ((SimplexCategory.δ k).toOrderHom l) = k.succAbove l from rfl, hk l]
    fin_cases l <;> rfl
  rw [e 0 1 _ 2 (by decide), e 1 2 _ 0 (by decide), e 0 2 _ 1 (by decide), ← ofAdd_add]
  rw [singularCoboundary_apply, Fin.sum_univ_three] at h
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, neg_one_sq, one_smul,
    neg_one_smul] at h
  exact congrArg _ (by linarith)

private theorem boundary_circleProduct : boundary 4 X = ∅ := by
  refine eq_empty_of_forall_notMem fun q ⟨Φ, hΦ, _⟩ => ?_
  obtain ⟨u, hu⟩ := QuotientAddGroup.mk_surjective q.2
  let c := (AddCircle.openPartialHomeomorphCoe (1 : ℝ) (u - 1 / 2)).symm
  let Ψ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 4) × ℝ) :=
    (chartAt (EuclideanSpace ℝ (Fin 4)) q.1).prod c
  have hq : q ∈ Ψ.source := by
    refine ⟨mem_chart_source _ _, ?_⟩
    show q.2 ∈ (AddCircle.openPartialHomeomorphCoe (1 : ℝ) (u - 1 / 2)).target
    rw [← hu]
    exact (AddCircle.openPartialHomeomorphCoe (1 : ℝ) (u - 1 / 2)).map_source
      ⟨by linarith, by linarith⟩
  have h := Brouwer.finrank_eq_of_mem_source 𝓘(ℝ, EuclideanSpace ℝ (Fin 4) × ℝ) (𝓡∂ 4) Ψ Φ hq hΦ
  simp at h

/-- The chart of the universal cover. -/
private def unrolled : C(ProjectivePlane × ℝ, X) :=
  ⟨fun q => (q.1, (q.2 : AddCircle (1 : ℝ))),
    continuous_fst.prodMk ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_snd)⟩

/-- The slice at `0`. -/
private def slice : C(ProjectivePlane, X) := ⟨fun x => (x, 0), by fun_prop⟩

private theorem turns_slice (σ : (TopCat.toSSet.obj (TopCat.of ProjectivePlane)) _⦋1⦌) :
    turns (singularSimplexMap 1 slice σ) = 1 := by
  have hc : ContinuousOn (fun q : X => frac q.2) (Prod.snd ⁻¹' {0} : Set X) :=
    (continuousOn_const (c := frac 0)).congr fun q (hq : q.2 = 0) => by simp [hq]
  have h := AddCircle.windingCochain_ofPath_eq_zero (D := (Prod.snd ⁻¹' {0} : Set X))
    one_ne_zero coe_frac
    hc (continuous_snd : Continuous fun q : X => q.2).continuousOn
    (edgePath (singularSimplexMap 1 slice σ)) fun _ => rfl
  rw [ofPath_edgePath] at h
  rw [turns, h, ofAdd_zero]

private theorem turns_unrolled (σ : (TopCat.toSSet.obj (TopCat.of (ProjectivePlane × ℝ))) _⦋1⦌) :
    turns (singularSimplexMap 1 unrolled σ) = Multiplicative.ofAdd
      (⌊(toMap σ (stdSimplex.vertex 1)).2⌋ - ⌊(toMap σ (stdSimplex.vertex 0)).2⌋) := by
  let τ := edgePath σ
  have h := AddCircle.mul_windingCochain_ofPath_eq_of_lift
    (Φ := fun q : ProjectivePlane × ℝ => (q.2 : AddCircle (1 : ℝ))) (θ := fun q => q.2)
    (D := univ) one_ne_zero coe_frac continuous_snd.continuousOn (fun _ _ => rfl)
    ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_snd).continuousOn τ fun _ => mem_univ _
  rw [one_mul, frac_coe, frac_coe, Int.self_sub_fract, Int.self_sub_fract,
    ofPath_edgePath] at h
  refine congrArg Multiplicative.ofAdd (?_ : _ = _)
  exact_mod_cast h

/-- A twisted cocycle takes the value zero on the line in the slice. -/
private theorem linearCombination_slice_eq_zero {g : singularChain ProjectivePlane 2}
    (hg : singularChainBoundary ProjectivePlane 2 g = 0)
    {ψ : singularCochain X (MonoidAlgebra ℂ (Multiplicative ℤ)) 2}
    (hψ : equivariantCoboundary turns ψ = 0) :
    Finsupp.linearCombination ℤ (ψ ∘ singularSimplexMap 2 slice) g = 0 := by
  let P := ProjectivePlane × ℝ
  let lift : singularCochain P (MonoidAlgebra ℂ (Multiplicative ℤ)) 2 := fun σ =>
    MonoidAlgebra.single (Multiplicative.ofAdd ⌊(toMap σ (stdSimplex.vertex 0)).2⌋) (1 : ℂ) *
      ψ (singularSimplexMap 2 unrolled σ)
  have hlift : singularCoboundary ℤ P (MonoidAlgebra ℂ (Multiplicative ℤ)) 2 lift = 0 := by
    funext σ
    have h := congrArg (fun r => MonoidAlgebra.single
      (Multiplicative.ofAdd ⌊(toMap σ (stdSimplex.vertex 0)).2⌋) (1 : ℂ) * r)
      (congrFun hψ (singularSimplexMap 3 unrolled σ))
    simp only [equivariantCoboundary, Pi.zero_apply, mul_zero, mul_add, Finset.mul_sum,
      mul_smul_comm, ← mul_assoc, MonoidAlgebra.single_mul_single, one_mul] at h
    rw [singularCoboundary_apply, Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_smul]
    refine Eq.trans ?_ h
    have hv : ∀ (i : Fin 4), toMap ((TopCat.toSSet.obj (TopCat.of P)).δ i σ) (stdSimplex.vertex 0) =
        toMap σ (stdSimplex.vertex (i.succAbove 0)) := fun i => by
      rw [SimplicialObject.δ_def, toMap_map_op_apply, stdSimplex.map_vertex]
      rfl
    refine congrArg₂ (· + ·) ?_ ?_
    · simp only [lift, hv, δ_singularSimplexMap]
      rw [show edgeValue turns 0 1 (Fin.zero_le _) (singularSimplexMap 3 unrolled σ) =
          turns (singularSimplexMap 1 unrolled ((TopCat.toSSet.obj (TopCat.of P)).map
            (SimplexCategory.mkOfLe (n := 3) 0 1 (Fin.zero_le _)).op σ)) from rfl,
        turns_unrolled, ← ofAdd_add, toMap_map_op_apply, stdSimplex.map_vertex,
        toMap_map_op_apply, stdSimplex.map_vertex]
      congr 2
      exact congrArg _ (add_sub_cancel _ _).symm
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [lift, hv, δ_singularSimplexMap, Fin.succ_succAbove_zero]
      rfl
  let H : C(unitInterval × ProjectivePlane, P) := ⟨fun q => (q.2, (q.1 : ℝ)), by fun_prop⟩
  obtain ⟨r, hr, hr0, -⟩ := exists_singularChainBoundary_prismOperator H 2 g
  rw [hr0 hg, sub_zero] at hr
  have hval : ∀ s : unitInterval, (s : ℝ) = 0 ∨ (s : ℝ) = 1 →
      Finsupp.linearCombination ℤ lift (singularChainPush 2 (homotopySlice H s) g) =
        MonoidAlgebra.single (Multiplicative.ofAdd ⌊(s : ℝ)⌋) (1 : ℂ) *
          Finsupp.linearCombination ℤ (ψ ∘ singularSimplexMap 2 slice) g := by
    intro s hs
    have hcomp : unrolled.comp (homotopySlice H s) = slice := by
      refine ContinuousMap.ext fun x => Prod.ext rfl ?_
      show ((s : ℝ) : AddCircle (1 : ℝ)) = 0
      rcases hs with h | h <;> rw [h]
      · rfl
      · exact AddCircle.coe_period 1
    rw [linearCombination_singularChainPush, Finsupp.linearCombination_apply,
      Finsupp.linearCombination_apply, Finsupp.mul_sum]
    refine Finsupp.sum_congr fun σ _ => ?_
    rw [mul_smul_comm]
    show _ • (MonoidAlgebra.single (Multiplicative.ofAdd ⌊(s : ℝ)⌋) (1 : ℂ) *
      ψ (singularSimplexMap 2 (unrolled.comp (homotopySlice H s)) σ)) = _
    rw [hcomp]
    rfl
  have h0 : Finsupp.linearCombination ℤ lift
      (singularChainBoundary P 3 (prismOperator H 2 g)) = 0 := by
    rw [← linearCombination_singularCoboundary_eq (R := ℤ), hlift, Finsupp.linearCombination_zero,
      LinearMap.zero_apply]
  rw [hr, map_sub, hval 1 (Or.inr rfl), hval 0 (Or.inl rfl), sub_eq_zero] at h0
  refine GroupRing.eq_zero_of_single_mul_eq_self ?_
  simpa [← MonoidAlgebra.one_def] using h0

/-- **The twisted signature differs from the ordinary one**: in the product of the projective
plane with the circle the slice has equivariant signature `0` over the integers, for the turns
around the circle, and `1` over the trivial group. -/
theorem exists_isEquivariantL2Signature_zero_and_one :
    ∃ (z : singularChain (ProjectivePlane × AddCircle (1 : ℝ)) 4)
      (a : singularCochain (ProjectivePlane × AddCircle (1 : ℝ)) (Multiplicative ℤ) 1),
      IsGroupCocycle a ∧
        singularChainBoundary (ProjectivePlane × AddCircle (1 : ℝ)) 4 z = 0 ∧
        IsEquivariantL2Signature a z 0 ∧
        IsEquivariantL2Signature (fun _ => (1 : Unit)) z 1 := by
  obtain ⟨o, μ, z, b, hμ, hz4, hb, hbμ, hκ⟩ := exists_isFundamentalCycle_square_pos
  have hzc : singularChainBoundary ProjectivePlane 4 z = 0 := hz4.boundary_eq_zero
  have hg : singularChainBoundary ProjectivePlane 2
      (singularChainPush 2 (line isLinePair_infinity) μ) = 0 := by
    rw [singularChainBoundary_singularChainPush, hμ.boundary_eq_zero, map_zero]
  have ha : turns ∘ singularSimplexMap 1 slice = fun _ => (1 : Multiplicative ℤ) :=
    funext turns_slice
  refine ⟨singularChainPush 4 slice z, turns, isGroupCocycle_turns, ?_,
    ⟨isPolyTorsionFreeAbelian_cyclic, 0, Fin.elim0, fun i => i.elim0, fun l ψ hψ => ?_⟩, ?_⟩
  · rw [singularChainBoundary_singularChainPush, hzc, map_zero]
  · refine (congrArg (GroupRing.IsL2Signature · 0) (funext fun i => funext fun j => ?_)).mpr
      (GroupRing.isL2Signature_zero (0 + l))
    have hco : ∀ i, equivariantCoboundary turns (Fin.append Fin.elim0 ψ i) = 0 := fun i => by
      induction i using Fin.addCases with
      | left i => exact i.elim0
      | right i => simpa using (hψ i).2
    have hp : ∀ i, equivariantCoboundary (fun _ => (1 : Multiplicative ℤ))
        (Fin.append Fin.elim0 ψ i ∘ singularSimplexMap 2 slice) = 0 := fun i => by
      rw [← ha, equivariantCoboundary_comp_singularSimplexMap, hco]
      rfl
    rw [equivariantPairing_singularChainPush, ha,
      equivariantPairing_one hμ hzc hb hbμ (hp i) (hp j),
      linearCombination_slice_eq_zero hg (hco j), mul_zero, smul_zero]
  · obtain ⟨hΓ, k, φ, hφ, h⟩ := isEquivariantL2Signature_unit_one hμ hzc hb hbμ hκ
    let p : C(X, ProjectivePlane) := ⟨Prod.fst, continuous_fst⟩
    refine ⟨hΓ, k, fun i => φ i ∘ singularSimplexMap 2 p, fun i => ⟨?_, ?_⟩, fun l ψ hψ => ?_⟩
    · show _ ∈ relativeCochains ℤ X _ _ 2
      rw [boundary_circleProduct]
      exact mem_relativeCochains_iff_forall.2 fun σ hσ => (hσ (stdSimplex.vertex 0)).elim
    · show equivariantCoboundary ((fun _ => (1 : Unit)) ∘ singularSimplexMap 1 p) _ = 0
      rw [equivariantCoboundary_comp_singularSimplexMap, (hφ i).2]
      rfl
    · have hps : ∀ i, (fun i => φ i ∘ singularSimplexMap 2 p) i ∘ singularSimplexMap 2 slice =
          φ i := fun i => rfl
      have hm := h l (fun i => ψ i ∘ singularSimplexMap 2 slice) fun i => ⟨?_, ?_⟩
      · refine (congrArg (GroupRing.IsL2Signature · 1) (funext fun i => funext fun j => ?_)).mpr hm
        rw [equivariantPairing_singularChainPush]
        congr 1 <;>
        · induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp [hps]
      · show _ ∈ relativeCochains ℤ ProjectivePlane _ _ 2
        rw [boundary_eq_empty_of_chartedSpace]
        exact mem_relativeCochains_iff_forall.2 fun σ hσ => (hσ (stdSimplex.vertex 0)).elim
      · show equivariantCoboundary ((fun _ => (1 : Unit)) ∘ singularSimplexMap 1 slice) _ = 0
        rw [equivariantCoboundary_comp_singularSimplexMap, (hψ i).2]
        rfl

end Kirby.ProjectivePlane
