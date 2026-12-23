import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.EndForm
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.SquareIntegrablePrimitive
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.WeakPotential
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.WeakPrimitive

/-!
# Potentials of a cocycle that vanishes on the ends

A cocycle that vanishes on the ends has a square integrable primitive of its two-form. On the
cells and on the enlarged horoballs that primitive has weak potentials, whose differences give a
cochain with the cocycle as coboundary, which need not yet be equivariant.

## Main results

* `Canon.CoreCover.IsPartition.exists_potentials`
-/

noncomputable section

open Set Topology MeasureTheory Filter
open scoped MatrixGroups ContDiff

-- for the norm on maps into alternating maps
set_option maxSynthPendingDepth 3

namespace Canon

open UpperHalfSpace3 EquivariantForm CoreCover

variable {ι V : Type*} {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {g : ι → SL(2, ℂ)}
  {h : ι → ℝ} {c : V → UpperHalfSpace3} {r : ℝ} {m l : ι → Γ} {τ : ι → ℂ}

/-- The values of a differentiable function with vanishing exterior derivative have derivative
zero. -/
theorem EquivariantForm.hasFDerivAt_zero_of_extDeriv_eq_zero {d : Form 0} {z : Space}
    (hd : DifferentiableAt ℝ d z) (h0 : extDeriv d z = 0) :
    HasFDerivAt (fun w => d w ![]) (0 : Space →L[ℝ] Sl2) z := by
  have h1 := hd.hasFDerivAt.continuousAlternatingMap_apply_const ![]
  refine h1.congr_fderiv (ContinuousLinearMap.ext fun u => ?_)
  have h2 := congrArg (fun a => a ![u]) h0
  rw [extDeriv_apply hd] at h2
  rw [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.val_zero, pow_zero, one_smul] at h2
  rw [show (Fin.removeNth 0 ![u] : Fin 0 → Space) = ![] from Subsingleton.elim _ _, h1.fderiv] at h2
  simpa using h2

namespace CoreCover.IsPartition

/-- **Potentials**: the primitive `η` of the two-form of the cocycle, its weak potentials `f` on
the cells and `k` in the enlarged horoballs, and the cochain `e` of their differences. -/
theorem exists_potentials [Finite ι] [Finite V] {χ : Γ × V → Space → ℝ}
    (hχ : IsPartition g h c r χ) (hC : IsCoreCover Γ g h c r) (hD : IsCuspData Γ g h m l τ)
    {y : (Fin 3 → Γ × V) → Sl2} (hy : y ∈ cochains g h c r 2)
    (hd : coboundary g h c r 2 y = 0) (hyv : ∀ i s, EndMeets g h c r i s → y s = 0) :
    ∃ (η : Form 1) (e : (Fin 2 → Γ × V) → Sl2) (f : Γ × V → Form 0) (k : ι → Form 0),
      IsSquareIntegrable Γ η ∧ (∀ u, LocallyIntegrableOn (fun v => η v u) upperHalf) ∧
      (∀ x, IsWeakPrimitive (toEuclidean '' cell g h c r x)
        (fun v => homotopy χ (step χ (constForm y)) ![x] v - η v) (f x)) ∧
      (∀ i, IsWeakPrimitive (endHoroball g h r i) η (k i)) ∧
      (∀ i x, ∃ a, ∀ v ∈ toEuclidean '' cell g h c r x ∩ endHoroball g h r i,
        f x v ![] + k i v ![] = a) ∧
      (∀ (s : Fin 2 → Γ × V) (v : Space), v ∈ toEuclidean '' cell g h c r (s 0) →
        v ∈ toEuclidean '' cell g h c r (s 1) →
          e s = homotopy χ (constForm y) s v ![] - f (s 1) v ![] + f (s 0) v ![]) ∧
      ∀ (s : Fin 3 → Γ × V) (v : Space), (∀ j, v ∈ toEuclidean '' cell g h c r (s j)) →
        y s = alternatingSum e s := by
  have := hD.properlyDiscontinuous
  obtain ⟨α, hα, hαc, hαL, hαW, hαH⟩ := hχ.exists_closed_extension hD hy hyv hC hd
  obtain ⟨η, hηL, hη⟩ := exists_isWeakPrimitive (q := 1) le_rfl hα hαc hαL
  obtain ⟨β, hβ, hdβ⟩ := exists_extDeriv_eq isOpen_upperHalf
    (convex_upperHalf.starConvex (toEuclidean_mem_upperHalf (default : UpperHalfSpace3)))
    hα hαc
  have hint : ∀ {q : ℕ} {θ : Form q} {U : Set Space}, IsOpen U → ContDiffOn ℝ ∞ θ U →
      ∀ u, LocallyIntegrableOn (fun v => θ v u) U := fun hU hθ u =>
    ((ContinuousAlternatingMap.apply ℝ Space Sl2 u).continuous.comp_continuousOn
      hθ.continuousOn).locallyIntegrableOn hU.measurableSet
  have hθ : IsWeakPrimitive upperHalf (0 : Form 2) fun v => η v - β v :=
    (hη.sub ((isWeakPrimitive_extDeriv isOpen_upperHalf (hβ.of_le (by simp))).congr hdβ)
      (hint isOpen_upperHalf hα) (hint isOpen_upperHalf hα)).congr fun v _ => sub_self _
  have hθi : ∀ u, LocallyIntegrableOn (fun v => (η v - β v) u) upperHalf := hθ.1
  obtain ⟨F, hF⟩ := hθ.exists_weakPrimitive
  have hA := hχ.isAdapted hD
  have hc : ∀ (s : Fin 4 → Γ × V) (v : Space), (∀ j, v ∈ toEuclidean '' cell g h c r (s j)) →
      alternatingSum y s = 0 := fun s v hs => alternatingSum_eq_zero_of_coboundary_eq_zero hd hs
  have hUu : ∀ x, toEuclidean '' cell g h c r x ⊆ upperHalf := fun x =>
    (hA.apply_subset x).trans hA.subset_upperHalf
  -- smooth primitives on the cells
  have hg : ∀ x, ∃ p : Form 0, ContDiffOn ℝ ∞ p (toEuclidean '' cell g h c r x) ∧
      ∀ v ∈ toEuclidean '' cell g h c r x,
        extDeriv p v + β v = homotopy χ (step χ (constForm y)) ![x] v := by
    intro x
    set U : Set Space := toEuclidean '' cell g h c r x
    have hU : IsOpen U := hA.isOpen_apply x
    obtain ⟨A, hconv⟩ := hC.exists_convex_iInter_cell fun _ : Unit => x
    have hζ : ContDiffOn ℝ ∞ (homotopy χ (step χ (constForm y)) ![x]) U :=
      (hA.contDiffOn_homotopy (hA.contDiffOn_step fun s => contDiffOn_constForm y s _) _).mono
        (hUu x)
    have hβx : ContDiffOn ℝ ∞ β U := hβ.mono (hUu x)
    obtain ⟨p, hp, hdp⟩ := exists_extDeriv_eq_of_convex_preimage (toIsometryEquiv A)⁻¹ hU (hUu x)
      (by
        rw [inter_preimage_chartMap]
        simp only [iInter_const] at hconv
        convert hconv using 3
        rfl)
      (hζ.add (hβx.const_smul (-1 : ℝ))) fun v hv => by
        have dζ := (hζ.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hv)
        have dβ := (hβx.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hv)
        rw [extDeriv_fun_add dζ (dβ.fun_const_smul _),
          show (fun w => (-1 : ℝ) • β w) = (-1 : ℝ) • β from rfl, extDeriv_smul,
          hdβ v (hUu x hv), hαW v (hA.apply_subset x hv), hA.twoForm_eq hc hv, neg_one_smul]
        exact add_neg_cancel _
    exact ⟨p, hp, fun v hv => by rw [hdp v hv, neg_one_smul, neg_add_cancel_right]⟩
  choose p hp hdp using hg
  -- smooth primitives in the enlarged horoballs
  have hG : ∀ i, ∃ G : Form 0, ContDiffOn ℝ ∞ G (endHoroball g h r i) ∧
      ∀ v ∈ endHoroball g h r i, extDeriv G v = (-1 : ℝ) • β v := by
    intro i
    have hH : endHoroball g h r i ⊆ upperHalf := inter_subset_left
    refine exists_extDeriv_eq_of_convex_preimage (toIsometryEquiv (g i)) (isOpen_endHoroball i) hH
      ?_ ((hβ.mono hH).const_smul (-1 : ℝ)) fun v hv => ?_
    · rw [show upperHalf ∩ chartMap (toIsometryEquiv (g i)) ⁻¹' endHoroball g h r i =
          upperHalf ∩ {w | h i * Real.exp (-r) < w 2} from Set.ext fun w => and_congr_right
            fun hw => by simp [endHoroball, mapsTo_chartMap _ hw, ← chartMap_mul, chartMap_one hw]]
      exact convex_upperHalf.inter (convex_halfSpace_gt ⟨fun _ _ => rfl, fun _ _ => rfl⟩ _)
    · rw [show (fun w => (-1 : ℝ) • β w) = (-1 : ℝ) • β from rfl, extDeriv_smul,
        hdβ v (hH hv), hαH i v hv, smul_zero]
  choose G hG hdG using hG
  obtain ⟨e, he, hye⟩ := hA.exists_eq_coboundary hc
    (fun x x' => by
      rw [← image_inter toEuclidean_injective]
      refine IsPreconnected.image ?_ _ continuous_toEuclidean.continuousOn
      have := hC.isPreconnected_iInter_cell ![x, x']
      rwa [show ⋂ j, cell g h c r (![x, x'] j) = cell g h c r x ∩ cell g h c r x' by
        ext q; simp [Fin.forall_fin_two]] at this) hp hdp
  refine ⟨η, e, fun x v => p x v - F v, fun i v => F v - G i v, hηL, hη.1, fun x => ?_,
    fun i => ?_, fun i x => ?_, fun s v h0 h1 => ?_, hye⟩
  · refine (((isWeakPrimitive_extDeriv (hA.isOpen_apply x) ((hp x).of_le (by simp))).congr
      (α' := fun v => homotopy χ (step χ (constForm y)) ![x] v - β v)
        fun v hv => eq_sub_of_add_eq (hdp x v hv)).sub (hF.mono (hUu x))
      (fun u => ?_) fun u => (hθi u).mono_set (hUu x)).congr
        fun v _ => sub_sub_sub_cancel_right _ _ _
    exact hint (hA.isOpen_apply x) (((hA.contDiffOn_homotopy
      (hA.contDiffOn_step fun s => contDiffOn_constForm y s _) ![x]).sub hβ).mono (hUu x)) u
  · have hH : endHoroball g h r i ⊆ upperHalf := inter_subset_left
    refine ((hF.mono hH).sub
      ((isWeakPrimitive_extDeriv (isOpen_endHoroball i) ((hG i).of_le (by simp))).congr (hdG i))
      (fun u => (hθi u).mono_set hH)
      (hint (isOpen_endHoroball i) ((hβ.mono hH).const_smul (-1 : ℝ)))).congr fun v _ => ?_
    show η v - β v - (-1 : ℝ) • β v = η v
    rw [neg_one_smul, sub_neg_eq_add, sub_add_cancel]
  · set S : Set Space := toEuclidean '' cell g h c r x ∩ endHoroball g h r i
    have hS : IsOpen S := (hA.isOpen_apply x).inter (isOpen_endHoroball i)
    have hSc : IsPreconnected S := by
      have : S = toEuclidean '' (cell g h c r x ∩ endStrip g h r i) := by
        ext v
        constructor
        · rintro ⟨⟨q, hq, rfl⟩, hi⟩
          exact ⟨q, ⟨hq, mem_endStrip_of_mem_coreRegion hq.2 hi⟩, rfl⟩
        · rintro ⟨q, ⟨hq, hqs⟩, rfl⟩
          exact ⟨mem_image_of_mem _ hq, toEuclidean_mem_endHoroball.2 hqs.1⟩
      rw [this]
      exact (hC.isPreconnected_cell_endStrip x i).image _ continuous_toEuclidean.continuousOn
    have h0 : ∀ z ∈ S, HasFDerivAt (fun w => (p x w - G i w) ![]) (0 : Space →L[ℝ] Sl2) z := by
      intro z hz
      have d1 := ((hp x).differentiableOn (by simp)).differentiableAt
        ((hA.isOpen_apply x).mem_nhds hz.1)
      have d2 := ((hG i).differentiableOn (by simp)).differentiableAt
        ((isOpen_endHoroball i).mem_nhds hz.2)
      refine hasFDerivAt_zero_of_extDeriv_eq_zero (d := fun w => p x w - G i w) (d1.sub d2) ?_
      have h1 := hdp x z hz.1
      rw [homotopy_step_eq_zero_endHoroball hχ hD hyv hz.1 hz.2] at h1
      have hadd : extDeriv (fun w => p x w - G i w) z = extDeriv (p x) z - extDeriv (G i) z := by
        simp only [extDeriv, ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply]
        rw [← _root_.map_sub]
        exact congrArg _ (fderiv_sub d1 d2)
      rw [hadd, hdG i z hz.2, neg_one_smul, sub_neg_eq_add, h1]
    obtain ⟨a, ha⟩ : ∃ a, ∀ v ∈ S, (p x v - G i v) ![] = a := by
      rcases S.eq_empty_or_nonempty with hS0 | ⟨z, hz⟩
      · exact ⟨0, fun v hv => absurd hv (hS0 ▸ notMem_empty v)⟩
      · exact ⟨_, fun v hv => hS.is_const_of_fderiv_eq_zero hSc
          (fun w hw => (h0 w hw).differentiableAt.differentiableWithinAt)
          (fun w hw => (h0 w hw).fderiv) hv hz⟩
    exact ⟨a, fun v hv => by
      rw [← ha v hv]
      simp only [ContinuousAlternatingMap.sub_apply]
      abel⟩
  · rw [he s v h0 h1]
    simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply]
    abel

end CoreCover.IsPartition

end Canon

end
