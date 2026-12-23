/-
Exact forms of degree two on the square of a manifold without first cohomology.
-/
import Canon.Lemmas.Manifold.Propagator.AntisymmetricPrimitive

/-!
# Closed two-forms on the square of a manifold

Let closed one-forms on the compact connected manifold `M` be exact and let `a` be a point.  A
closed two-form on `M × M` that pulls back to zero on `M × {a}` and on `{a} × M` is exact, and if
it is antisymmetric it has an antisymmetric primitive that pulls back to zero on the two slices
and on the diagonal.

## Main results

* `Manifold.exists_extDeriv_eq_square`: the exactness.
* `Manifold.exists_antisymm_primitive_square`: the antisymmetric primitive.
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M]

/-- **Exactness in degree two on the square**: when closed one-forms on `M` are exact, a closed
two-form on `M × M` that pulls back to zero on `M × {a}` and on `{a} × M` is exact. -/
theorem exists_extDeriv_eq_square (a : M)
    (hH1 : ∀ ν : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ, IsSmoothForm I ν →
      extDeriv I ν = 0 → ∃ g, IsSmoothForm I g ∧ extDeriv I g = ν)
    {T : (p : M × M) → TangentSpace (I.prod I) p [⋀^Fin 2]→L[ℝ] ℝ}
    (hT : IsSmoothForm (I.prod I) T) (hTd : extDeriv (I.prod I) T = 0)
    (hTr : pullback I (I.prod I) (fun x : M => (x, a)) T = 0)
    (hTl : pullback I (I.prod I) (fun y : M => (a, y)) T = 0) :
    ∃ β, IsSmoothForm (I.prod I) β ∧ extDeriv (I.prod I) β = T := by
  classical
  obtain ⟨N, U, hUo, hcov, hgood⟩ := exists_contractsToPoints_cover I M
  have g1 : ∀ i, ContractsToPoints I (U i) := fun i => by
    simpa using hgood {i} (Finset.singleton_nonempty i)
  have g2 : ∀ i j, ContractsToPoints I (U i ∩ U j) := fun i j => by
    simpa [Finset.set_biInter_insert] using hgood {i, j} (Finset.insert_nonempty ..)
  have g3 : ∀ i j l, ContractsToPoints I (U i ∩ U j ∩ U l) := fun i j l => by
    simpa [Finset.set_biInter_insert, inter_assoc] using hgood {i, j, l} (Finset.insert_nonempty ..)
  have o2 := fun i j => (hUo i).inter (hUo j)
  have o3 := fun i j l => (o2 i j).inter (hUo l)
  -- primitives over the members and of their differences
  choose θ hθ hθd using fun i => exists_extDeriv_eq_of_slices (hUo i) (g1 i) (hT.isSmoothFormOn _)
    (fun p _ => congrFun hTd p) fun q _ => exists_extDeriv_eq_slice a hT hTd hTr q
  have hθ2 : ∀ i j, IsSmoothFormOn (I.prod I) (univ ×ˢ (U i ∩ U j)) (θ j - θ i) := fun i j =>
    ((hθ j).mono fun p hp => ⟨hp.1, hp.2.2⟩).sub ((hθ i).mono fun p hp => ⟨hp.1, hp.2.1⟩)
  have hθ2d : ∀ i j, ∀ p ∈ univ ×ˢ (U i ∩ U j), extDeriv (I.prod I) (θ j - θ i) p = 0 := by
    intro i j p hp
    rw [((hθ j).mono fun p hp => ⟨hp.1, hp.2.2⟩ : IsSmoothFormOn (I.prod I)
        (univ ×ˢ (U i ∩ U j)) (θ j)).extDeriv_sub ((hθ i).mono fun p hp => ⟨hp.1, hp.2.1⟩) hp,
      hθd j p ⟨hp.1, hp.2.2⟩, hθd i p ⟨hp.1, hp.2.1⟩, sub_self]
  choose φ hφ hφd using fun i j => exists_extDeriv_eq_of_slices (o2 i j) (g2 i j) (hθ2 i j)
    (hθ2d i j) fun q hq => hH1 _ ((hθ2 i j).slice hq) (extDeriv_slice (hθ2 i j) (hθ2d i j) hq)
  -- restriction to the vertical slice at `a`
  have hmaps : ∀ V : Set M, MapsTo (fun y : M => (a, y)) V (univ ×ˢ V) :=
    fun V y hy => ⟨mem_univ _, hy⟩
  set j' := fun y : M => (a, y) with hj'def
  have hres : ∀ {k : ℕ} {V : Set M} {η : (p : M × M) → TangentSpace (I.prod I) p [⋀^Fin k]→L[ℝ] ℝ},
      IsOpen V → IsSmoothFormOn (I.prod I) (univ ×ˢ V) η →
        IsSmoothFormOn I V (pullback I (I.prod I) j' η) ∧ ∀ y ∈ V,
          extDeriv I (pullback I (I.prod I) j' η) y =
            pullback I (I.prod I) j' (extDeriv (I.prod I) η) y :=
    fun hV h => ⟨h.pullback hV (fun y _ => contMDiff_mk_left a y) (hmaps _),
      fun y hy => h.extDeriv_pullback hV (fun y _ => contMDiff_mk_left a y) (hmaps _) hy⟩
  have hlam : ∀ i, ∃ ζ, IsSmoothFormOn I (U i) ζ ∧
      ∀ y ∈ U i, extDeriv I ζ y = pullback I (I.prod I) j' (θ i) y := by
    intro i
    rcases (U i).eq_empty_or_nonempty with he | ⟨q, hq⟩
    · exact ⟨0, isSmoothFormOn_zero, by simp [he]⟩
    obtain ⟨G, hG, h1, h0⟩ := g1 i q hq
    obtain ⟨hs, hd⟩ := hres (hUo i) (hθ i)
    refine exists_extDeriv_eq_of_const (hUo i) hG h1 h0 hs fun y hy => ?_
    rw [hd y hy, ← show pullback I (I.prod I) j' T y = 0 from congrFun hTl y]
    ext v
    rw [pullback_apply, pullback_apply, hθd i _ (hmaps _ hy)]
  choose lam hlam hlamd using hlam
  set r := fun i j => pullback I (I.prod I) j' (φ i j) - (lam j - lam i) with hrdef
  have hr : ∀ i j, IsSmoothFormOn I (U i ∩ U j) (r i j) ∧
      ∀ y ∈ U i ∩ U j, extDeriv I (r i j) y = 0 := by
    intro i j
    obtain ⟨hs, hd⟩ := hres (o2 i j) (hφ i j)
    have hlj := (hlam j).mono (V := U i ∩ U j) inter_subset_right
    have hli := (hlam i).mono (V := U i ∩ U j) inter_subset_left
    refine ⟨hs.sub (hlj.sub hli), fun y hy => ?_⟩
    simp only [hrdef]
    rw [hs.extDeriv_sub (hlj.sub hli) hy, hlj.extDeriv_sub hli hy, hd y hy, hlamd j y hy.2,
      hlamd i y hy.1]
    ext v
    simp only [ContinuousAlternatingMap.sub_apply, pullback_apply, hφd i j _ (hmaps _ hy)]
    exact sub_self _
  -- normalised primitives of the differences form a cocycle
  let b : Fin N → Fin N → ℝ := fun i j =>
    if h : (U i ∩ U j).Nonempty then r i j h.some ![] else 0
  have hb : ∀ i j, ∀ y ∈ U i ∩ U j, r i j y ![] = b i j := by
    intro i j y hy
    have h : (U i ∩ U j).Nonempty := ⟨y, hy⟩
    simp only [b, dif_pos h]
    exact (hr i j).1.eq_of_isPreconnected (o2 i j) (g2 i j).isPreconnected (hr i j).2 hy h.some_mem
  let K : ℝ → (p : M × M) → TangentSpace (I.prod I) p [⋀^Fin 0]→L[ℝ] ℝ := fun x p =>
    ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (I.prod I) p) (Fin 0) x
  have hK : ∀ x W, IsSmoothFormOn (I.prod I) W (K x) := fun x W =>
    (isSmoothForm_constOfIsEmpty_const x).isSmoothFormOn W
  set φ' := fun i j => φ i j - K (b i j) with hφ'def
  have hφ' : ∀ i j, IsSmoothFormOn (I.prod I) (univ ×ˢ (U i ∩ U j)) (φ' i j) :=
    fun i j => (hφ i j).sub (hK _ _)
  have hφ'd : ∀ i j, ∀ p ∈ univ ×ˢ (U i ∩ U j),
      extDeriv (I.prod I) (φ' i j) p = θ j p - θ i p := fun i j p hp => by
    simp only [hφ'def]
    rw [(hφ i j).extDeriv_sub (hK _ _) hp, hφd i j p hp]
    simp only [K, extDeriv_constOfIsEmpty_const, Pi.zero_apply, sub_zero, Pi.sub_apply]
  have hzero : ∀ i j m, ∀ p ∈ univ ×ˢ (U i ∩ U j ∩ U m),
      φ' j m p - φ' i m p + φ' i j p = 0 := by
    intro i j m p hp
    set W := univ ×ˢ (U i ∩ U j ∩ U m) with hWdef
    have ha := (hφ' j m).mono (V := W) fun p hp => ⟨hp.1, hp.2.1.2, hp.2.2⟩
    have hb' := (hφ' i m).mono (V := W) fun p hp => ⟨hp.1, hp.2.1.1, hp.2.2⟩
    have hc := (hφ' i j).mono (V := W) fun p hp => ⟨hp.1, hp.2.1⟩
    have hcl0 : ∀ z ∈ W, extDeriv (I.prod I) (φ' j m - φ' i m + φ' i j) z = 0 := by
      intro z hz
      rw [(ha.sub hb').extDeriv_add hc hz, ha.extDeriv_sub hb' hz,
        hφ'd j m z ⟨hz.1, hz.2.1.2, hz.2.2⟩, hφ'd i m z ⟨hz.1, hz.2.1.1, hz.2.2⟩,
        hφ'd i j z ⟨hz.1, hz.2.1⟩]
      abel
    obtain ⟨x, y⟩ := p
    have heq := ((ha.sub hb').add hc).eq_of_isPreconnected (isOpen_univ.prod (o3 i j m))
      (isPreconnected_univ.prod (g3 i j m).isPreconnected) hcl0 hp
      (show (a, y) ∈ W from ⟨mem_univ _, hp.2⟩)
    ext v
    rw [Subsingleton.elim v ![]]
    refine heq.trans ?_
    obtain ⟨⟨hi, hj⟩, hm⟩ := hp.2
    have e1 := hb j m y ⟨hj, hm⟩
    have e2 := hb i m y ⟨hi, hm⟩
    have e3 := hb i j y ⟨hi, hj⟩
    simp only [hrdef, Pi.sub_apply, ContinuousAlternatingMap.sub_apply] at e1 e2 e3
    have hp' : ∀ i j, pullback I (I.prod I) j' (φ i j) y ![] = φ i j (a, y) ![] :=
      fun i j => congrArg (φ i j (a, y)) (Subsingleton.elim _ _)
    rw [hp'] at e1 e2 e3
    show φ j m (a, y) ![] - b j m - (φ i m (a, y) ![] - b i m) + (φ i j (a, y) ![] - b i j) = 0
    linarith
  -- gluing
  obtain ⟨ρ, hρ, hρs, hρ1, hρU⟩ := exists_weights (I.prod I)
    (U := fun i => (univ ×ˢ U i : Set (M × M))) (fun i => isOpen_univ.prod (hUo i))
    (fun p => (hcov p.2).imp fun i hi => ⟨mem_univ _, hi⟩)
  set h := fun i => weightedSum (I.prod I) ρ fun l => φ' i l with hhdef
  have hh : ∀ i, IsSmoothFormOn (I.prod I) (univ ×ˢ U i) (h i) := fun i =>
    isSmoothFormOn_weightedSum hρ hρs fun l => (hφ' i l).mono fun p hp => ⟨hp.1.1, hp.1.2, hp.2.2⟩
  have hhd : ∀ i j, ∀ p ∈ univ ×ˢ (U i ∩ U j), h i p - h j p = φ' i j p := by
    intro i j p hp
    have e : ∀ l, ρ l p • φ' i l p - ρ l p • φ' j l p = ρ l p • φ' i j p := by
      intro l
      by_cases hl : ρ l p = 0
      · simp [hl]
      · have e := hzero i j l p ⟨hp.1, hp.2, (hρU l p hl).2⟩
        rw [← smul_sub]
        congr 1
        linear_combination (norm := abel) -e
    simp only [hhdef, weightedSum_apply, ← Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl fun l _ => e l, ← Finset.sum_smul, hρ1, one_smul]
  set β' := fun i => θ i + extDeriv (I.prod I) (h i) with hβ'def
  have hO : ∀ i, IsOpen (univ ×ˢ U i : Set (M × M)) := fun i => isOpen_univ.prod (hUo i)
  have hβ' : ∀ i, IsSmoothFormOn (I.prod I) (univ ×ˢ U i) (β' i) := fun i =>
    (hθ i).add ((hh i).extDeriv (hO i))
  have hagree : ∀ i j, ∀ p ∈ univ ×ˢ (U i ∩ U j), β' j p = β' i p := by
    intro i j p hp
    have h1 := (hh i).mono (V := univ ×ˢ (U i ∩ U j)) fun q hq => ⟨hq.1, hq.2.1⟩
    have h2 := (hh j).mono (V := univ ×ˢ (U i ∩ U j)) fun q hq => ⟨hq.1, hq.2.2⟩
    have e : extDeriv (I.prod I) (h i) p - extDeriv (I.prod I) (h j) p = θ j p - θ i p := by
      rw [← h1.extDeriv_sub h2 hp, ← hφ'd i j p hp]
      exact extDeriv_congr_of_eqOn (isOpen_univ.prod (o2 i j)) (fun q hq => hhd i j q hq) hp
    simp only [hβ'def, Pi.add_apply]
    linear_combination (norm := abel) -e
  refine ⟨weightedSum (I.prod I) ρ β', (isSmoothFormOn_weightedSum hρ hρs fun i =>
    (hβ' i).mono inter_subset_right).isSmoothForm, funext fun p => ?_⟩
  obtain ⟨i, hi⟩ := hcov p.2
  rw [extDeriv_congr_of_eqOn (hO i) (η' := β' i) (fun q hq => weightedSum_eq_of_forall (hρ1 q)
    fun l hl => hagree i l q ⟨hq.1, hq.2, (hρU l q hl).2⟩) ⟨mem_univ _, hi⟩]
  simp only [hβ'def]
  rw [(hθ i).extDeriv_add ((hh i).extDeriv (hO i)) ⟨mem_univ _, hi⟩, hθd i p ⟨mem_univ _, hi⟩,
    extDeriv_extDeriv_apply (hO i) (hh i) ⟨mem_univ _, hi⟩, add_zero]

/-- **An antisymmetric primitive of a two-form** with vanishing pull-backs to the two slices at
`a` and to the diagonal. -/
theorem exists_antisymm_primitive_square (a : M)
    (hH1 : ∀ ν : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ, IsSmoothForm I ν →
      extDeriv I ν = 0 → ∃ g, IsSmoothForm I g ∧ extDeriv I g = ν)
    {T : (p : M × M) → TangentSpace (I.prod I) p [⋀^Fin 2]→L[ℝ] ℝ}
    (hT : IsSmoothForm (I.prod I) T) (hTd : extDeriv (I.prod I) T = 0)
    (hTs : pullback (I.prod I) (I.prod I) Prod.swap T = -T)
    (hTl : pullback I (I.prod I) (fun y : M => (a, y)) T = 0) :
    ∃ β, IsSmoothForm (I.prod I) β ∧ extDeriv (I.prod I) β = T ∧
      pullback (I.prod I) (I.prod I) Prod.swap β = -β ∧
      pullback I (I.prod I) (fun y : M => (a, y)) β = 0 ∧
      pullback I (I.prod I) (fun x : M => (x, a)) β = 0 ∧
      pullback I (I.prod I) (fun x : M => (x, x)) β = 0 := by
  have hrl : (fun x : M => (x, a)) = Prod.swap ∘ fun y : M => (a, y) := rfl
  have hTr : pullback I (I.prod I) (fun x : M => (x, a)) T = 0 := by
    rw [hrl, pullback_comp (contMDiff_swap.mdifferentiable (by simp))
      ((contMDiff_mk_left a).mdifferentiable (by simp)), hTs, ← neg_one_smul ℝ T, pullback_smul,
      hTl, smul_zero]
  obtain ⟨β₀, hβ₀, hβ₀d⟩ := exists_extDeriv_eq_square a hH1 hT hTd hTr hTl
  exact exists_antisymm_primitive_of_primitive a hTs hTl hβ₀ hβ₀d

end Manifold

end
