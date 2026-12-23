import Canon.Other.Proofs.Lemmas.FactorizationHomology.PuncturedSurface
import Canon.Other.Proofs.Lemmas.Topology.CircleValuedDegree
import Canon.Other.Proofs.Lemmas.Topology.LoopSign
import Mathlib.Topology.Algebra.Support

/-!
# Parities of winding of loops in a punctured closed surface

A map to the circle that is one outside a compact set extends to the closed surface, so the parity
of its winding along loops factors through the first homology of the closed surface. On a surface
of genus `g` the loops thus give at most `2 ^ (2g)` functions of such maps.

## Main results

* `Canon.exists_fundamentalGroup_loopSign_eq`: a loop has a class of which every parity of winding
  is a value.
* `Canon.IsPuncturedClosedSurface.exists_loopSign_eq_sum`: `2g` functions span all parities.
-/

noncomputable section

open Set Function Topology
open scoped unitInterval

namespace Canon

/-- A loop of period one joined to a base point has a class at which the degree of every map to the
circle has the parity of the winding along the loop. -/
theorem exists_fundamentalGroup_loopSign_eq {X : Type*} [TopologicalSpace X] {x : X} {γ : ℝ → X}
    (hγ : Continuous γ) (hper : Periodic γ 1) (a : Path x (γ 0)) :
    ∃ c : FundamentalGroup X x, ∀ q : C(X, Circle),
      loopSign (fun t => q (γ t)) = (circleDegreeHom q x c).toAdd.negOnePow := by
  let b : Path (γ 0) (γ 0) := ⟨⟨fun s => γ s, by fun_prop⟩, rfl, by simpa using hper 0⟩
  refine ⟨FundamentalGroup.fromPath (.mk ((a.trans b).trans a.symm)), fun q => ?_⟩
  obtain ⟨θ, k, hθ, hl, hk⟩ :=
    exists_angle (g := fun t => q (γ t)) (by fun_prop) fun t => congrArg q (hper t)
  obtain ⟨L, hL, hLq⟩ := exists_continuous_circleExp_lift
    (g := fun s : ℝ => q (a.extend s)) (by fun_prop)
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (show Circle.exp (L 1) = Circle.exp (θ 0) by
    rw [hLq, hl, Path.extend_one])
  let A : Path (L 0) (L 1) := ⟨⟨fun s => L s, by fun_prop⟩, rfl, rfl⟩
  let B : Path (L 1) (L 1 + k * (2 * Real.pi)) :=
    ⟨⟨fun s => θ s + n * (2 * Real.pi), by fun_prop⟩, by simp [hn],
      by simp [hn, show θ 1 = θ 0 + k * (2 * Real.pi) by simpa using hk 0]; ring⟩
  let C : Path (L 1 + k * (2 * Real.pi)) (L 0 + k * (2 * Real.pi)) :=
    ⟨⟨fun s => A.symm s + k * (2 * Real.pi), by fun_prop⟩, by simp, by simp⟩
  have hA : ∀ s, Circle.exp (A s) = q (a s) := fun s =>
    (hLq s).trans (congrArg q (a.extend_apply s.2))
  have hshift : ∀ (u : ℝ) (m : ℤ), Circle.exp (u + m * (2 * Real.pi)) = Circle.exp u :=
    fun u m => by rw [Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
  have hlift : ∀ s, Circle.exp (((A.trans B).trans C) s) = q (((a.trans b).trans a.symm) s) := by
    intro s
    simp only [Path.trans_apply]
    split_ifs
    · exact hA _
    · exact (hshift _ n).trans (hl _)
    · exact (hshift _ k).trans (hA _)
  have hdiff : ((A.trans B).trans C) 1 - ((A.trans B).trans C) 0 = 2 * Real.pi * k := by
    simp only [Path.target, Path.source]
    ring
  rw [loopSign_eq_negOnePow (hasLogShift_of_angle hθ hl hk),
    circleDegreeHom_of_lift q ((A.trans B).trans C).toContinuousMap hlift hdiff, toAdd_ofAdd]

variable {F : Type*} [TopologicalSpace F] {g p : ℕ}

/-- **The parities of winding of loops on a surface of genus `g`.** There are `2g` functions of
maps to the circle such that along each loop the parity of winding of the maps that are one outside
a compact set is a combination of them. -/
theorem IsPuncturedClosedSurface.exists_loopSign_eq_sum (hF : IsPuncturedClosedSurface g p F) :
    ∃ v : Fin (2 * g) → (F → Circle) → ZMod 2, ∀ γ : ℝ → F, Continuous γ → Periodic γ 1 →
      ∃ n : Fin (2 * g) → ZMod 2, ∀ q : F → Circle, Continuous q → HasCompactMulSupport q →
        loopSign (fun t => q (γ t)) = (-1) ^ (∑ i, n i * v i q).val := by
  classical
  rcases isEmpty_or_nonempty F with hem | ⟨⟨x₀⟩⟩
  · exact ⟨fun _ _ => 0, fun γ _ _ => (IsEmpty.false (γ 0)).elim⟩
  have := hF.pathConnectedSpace x₀
  obtain ⟨S, _, hS, V, -, ⟨f⟩⟩ := hF
  have := hS.orientable.1.t2Space
  let j : F → S := fun y => f y
  have hj : IsOpenEmbedding j :=
    V.finite_toSet.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal.comp f.isOpenEmbedding
  -- the extension by one to the closed surface
  have hext : ∀ q : F → Circle, Continuous q → HasCompactMulSupport q →
      Continuous (extend j q fun _ => 1) := by
    intro q hq hc
    have hclosed : IsClosed (j '' mulTSupport q) := (hc.isCompact.image hj.continuous).isClosed
    refine continuous_iff_continuousAt.2 fun s => ?_
    by_cases hs : s ∈ range j
    · obtain ⟨y, rfl⟩ := hs
      refine hj.continuousAt_iff.1 ?_
      rw [Function.extend_comp hj.injective q fun _ => 1]
      exact hq.continuousAt
    · refine (continuousAt_const (y := (1 : Circle))).congr ?_
      filter_upwards [hclosed.isOpen_compl.mem_nhds
        fun ⟨y, _, hy⟩ => hs ⟨y, hy⟩] with t ht
      by_cases hr : t ∈ range j
      · obtain ⟨y, rfl⟩ := hr
        rw [hj.injective.extend_apply]
        exact (image_eq_one_of_notMem_mulTSupport fun h => ht ⟨y, h, rfl⟩).symm
      · rw [extend_apply' _ _ _ hr]
  obtain ⟨e⟩ : Nonempty (AbelianizedFundamentalGroup S (j x₀) ≃+ (Fin (2 * g) → ℤ)) :=
    hS.firstHomology (j x₀)
  -- the parities of the degree of a map as a character of the first homology
  let χ : C(S, Circle) → AbelianizedFundamentalGroup S (j x₀) →+ ZMod 2 := fun q =>
    (Int.castAddHom (ZMod 2)).comp
      (MonoidHom.toAdditiveLeft (Abelianization.lift (circleDegreeHom q (j x₀))))
  refine ⟨fun i q => if h : Continuous (extend j q fun _ => 1) then
    χ ⟨_, h⟩ (e.symm (Pi.single i 1)) else 0, fun γ hγ hper => ?_⟩
  let a : Path (j x₀) (j (γ 0)) := (PathConnectedSpace.somePath x₀ (γ 0)).map hj.continuous
  obtain ⟨c, hc⟩ := exists_fundamentalGroup_loopSign_eq (γ := fun t => j (γ t))
    (hj.continuous.comp hγ) (fun t => congrArg j (hper t)) a
  refine ⟨fun i => (e (Additive.ofMul (Abelianization.of c)) i : ZMod 2),
    fun q hq hqc => ?_⟩
  have h := hc ⟨_, hext q hq hqc⟩
  simp only [ContinuousMap.coe_mk, hj.injective.extend_apply] at h
  rw [h]
  set Q : C(S, Circle) := ⟨_, hext q hq hqc⟩
  set z := (circleDegreeHom Q (j x₀) c).toAdd
  have hz : (z : ZMod 2) = χ Q (Additive.ofMul (Abelianization.of c)) := rfl
  have hsum : χ Q (Additive.ofMul (Abelianization.of c)) =
      ∑ i, (e (Additive.ofMul (Abelianization.of c)) i : ZMod 2) *
        χ Q (e.symm (Pi.single i 1)) := by
    set w := Additive.ofMul (Abelianization.of c)
    conv_lhs => rw [← e.symm_apply_apply w, ← Finset.univ_sum_single (e w)]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show Pi.single i (e w i) = e w i • Pi.single (M := fun _ : Fin (2 * g) => ℤ) i 1 by
        rw [← Pi.single_smul, smul_eq_mul, mul_one],
      map_zsmul, map_zsmul, zsmul_eq_mul]
  rw [show (∑ i, (e (Additive.ofMul (Abelianization.of c)) i : ZMod 2) *
      if h : Continuous (extend j q fun _ => 1) then χ ⟨_, h⟩ (e.symm (Pi.single i 1)) else 0) =
        (z : ZMod 2) by simp only [dif_pos (hext q hq hqc)]; exact hsum.symm.trans hz.symm]
  rcases Int.even_or_odd z with h' | h'
  · rw [Int.negOnePow_even z h', (ZMod.intCast_eq_zero_iff_even (n := z)).2 h']
    simp
  · rw [Int.negOnePow_odd z h', (ZMod.intCast_eq_one_iff_odd (n := z)).2 h']
    simp [ZMod.val_one]

end Canon

end
