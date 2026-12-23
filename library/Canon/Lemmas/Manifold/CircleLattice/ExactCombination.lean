/-
Exact real combinations of angular forms.
-/
import Canon.Lemmas.Manifold.CircleLattice.FirstBetti

/-!
# Exact combinations of angular forms

A real combination of the angular forms of maps to the circle which is the differential of a
function has vanishing periods: the combination of the classes of the maps is zero.  Along a loop
the same combination of angles differs from the function by a constant; a real functional which
vanishes on all loops vanishes, as its compositions with rational functionals are multiples of
integral ones.

## Main results

* `CircleLattice.sum_mul_eq_zero_of_exact`: the periods vanish.
-/

open scoped Manifold ContDiff Topology
open Set Filter Module AlgebraicTopology CategoryTheory SingularHomology

noncomputable section

namespace CircleLattice

variable {X : Type} [TopologicalSpace X] {ι : Type*} [Fintype ι]

/-- A real combination of integral homomorphisms which vanishes on loops vanishes. -/
theorem sum_mul_eq_zero_of_forall_loop (c : ι → ℝ)
    (α : ι → (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)) →+ ℤ)
    (h : ∀ σ : C(stdSimplex ℝ (Fin 2), X),
      σ (stdSimplex.vertex 0) = σ (stdSimplex.vertex 1) →
        ∑ j, c j * (α j (cycleClass ℤ (singularChainComplexB ℤ X) 1
          (singularChainComplexB.ofSimplex ℤ 1 σ)) : ℝ) = 0) (t) :
    ∑ j, c j * (α j t : ℝ) = 0 := by
  refine (Module.forall_dual_apply_eq_zero_iff ℚ (∑ j, c j * (α j t : ℝ))).1 fun φ => ?_
  have hφ : ∀ t, φ (∑ j, c j * (α j t : ℝ)) = ∑ j, (α j t : ℚ) * φ (c j) := fun t => by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show c j * (α j t : ℝ) = (α j t : ℚ) • c j by rw [Rat.smul_def, Rat.cast_intCast]; ring,
      map_smul, smul_eq_mul]
  set D : ℕ := ∏ j, (φ (c j)).den with hD
  have hk : ∀ j, ∃ k : ℤ, (k : ℚ) = D * φ (c j) := fun j => by
    obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun j => (φ (c j)).den) (Finset.mem_univ j)
    refine ⟨m * (φ (c j)).num, ?_⟩
    rw [hD, hm]
    push_cast
    rw [mul_comm ((φ (c j)).den : ℚ) m, mul_assoc, mul_comm _ (φ (c j)), Rat.mul_den_eq_num]
  choose k hk using hk
  have hcast : ∀ t, (((∑ j, k j • α j) t : ℤ) : ℚ) = D * φ (∑ j, c j * (α j t : ℝ)) := fun t => by
    simp only [hφ, AddMonoidHom.finsetSum_apply, AddMonoidHom.smul_apply, smul_eq_mul,
      Int.cast_sum, Int.cast_mul, hk, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h0 := eq_zero_of_forall_loop (∑ j, k j • α j) fun σ hσ => by
    refine (Int.cast_eq_zero (α := ℚ)).1 ((hcast _).trans ?_)
    refine mul_eq_zero_of_right _ ((congrArg φ (h σ hσ)).trans (map_zero φ))
  have := hcast t
  rw [h0, AddMonoidHom.zero_apply, Int.cast_zero] at this
  exact (mul_eq_zero.1 this.symm).resolve_left
    (Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun j _ => Rat.den_nz _))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H X] [IsManifold I ∞ X]
  [BoundarylessManifold I X] [LocallyConnectedSpace X]

/-- **An exact combination of angular forms has no periods.** -/
theorem sum_mul_eq_zero_of_exact (c : ι → ℝ) {F : ι → X → ℂ}
    {α : ι → (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)) →+ ℤ}
    (hF : ∀ j, ContMDiff I 𝓘(ℝ, ℂ) ∞ (F j)) (hw : ∀ j, IsWindingHom (F j) (α j)) {f : X → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hd : ∀ x v, ∑ j, c j * Manifold.angularForm I (F j) x ![v] = mvfderiv I f x v) (t) :
    ∑ j, c j * (α j t : ℝ) = 0 := by
  refine sum_mul_eq_zero_of_forall_loop c α (fun σ hσ => ?_) t
  choose θ hθ using fun j => exists_angle_stdSimplex
    ⟨fun s => F j (σ s), (hw j).1.comp σ.continuous⟩ fun s => (hw j).2.1 _
  let S : stdSimplex ℝ (Fin 2) → ℝ := fun s => ∑ j, c j * θ j s - f (σ s)
  have hS : IsLocallyConstant S := (IsLocallyConstant.iff_eventually_eq S).2 fun s₀ => by
    choose g V hV hxV hg hexp hgd using fun j => exists_angle (hF j) (hw j).2.1 (σ s₀)
    set U := connectedComponentIn (⋂ j, V j) (σ s₀) with hU
    have hUV : ∀ j, U ⊆ V j := fun j =>
      (connectedComponentIn_subset _ _).trans (iInter_subset V j)
    have hUo : IsOpen U := (isOpen_iInter_of_finite hV).connectedComponentIn
    have hxU : σ s₀ ∈ U := mem_connectedComponentIn (mem_iInter.2 hxV)
    obtain ⟨a, ha⟩ := exists_eq_const_of_mvfderiv_eq (I := I)
      (f := fun x => ∑ j, c j * g j x + 0) (g := f) hUo isPreconnected_connectedComponentIn
      (fun x hx => ((ContMDiffAt.sum fun j _ => contMDiffAt_const.mul (hg j x (hUV j hx))).add
        contMDiffAt_const).mdifferentiableAt (by simp))
      (fun x _ => hf.mdifferentiableAt (by simp)) fun x hx => ContinuousLinearMap.ext fun v => by
        rw [mvfderiv_sum_mul_add c (fun j => (hg j x (hUV j hx)).mdifferentiableAt (by simp))
          mdifferentiableAt_const, mvfderiv_const, ← hd x v]
        simp [hgd _ x (hUV _ hx)]
    have hev : ∀ j, ∀ᶠ s in 𝓝 s₀, θ j s - g j (σ s) = θ j s₀ - g j (σ s₀) := fun j => by
      choose n hn using fun s => turn_eq_turn_iff.1
        ((hθ j s).symm.trans (hexp j (σ s)) : turn (θ j s) = turn (g j (σ s)))
      have hcont : ContinuousAt ((fun m : ℤ => (m : ℝ)) ∘ n) s₀ :=
        (((θ j).continuous.continuousAt).sub ((hg j _ (hxV j)).continuousAt.comp
          σ.continuous.continuousAt)).congr (Eventually.of_forall hn)
      filter_upwards [(Int.isClosedEmbedding_coe_real.isEmbedding.isInducing.continuousAt_iff.2
        hcont) ((isOpen_discrete {n s₀}).mem_nhds rfl)] with s hs
      rw [hn s, hn s₀, show n s = n s₀ from hs]
    filter_upwards [eventually_all.2 hev, σ.continuous.continuousAt (hUo.mem_nhds hxU)]
      with s hs hsU
    have h1 := ha (σ s) hsU
    have h2 := ha (σ s₀) hxU
    have h3 : ∑ j, c j * θ j s - ∑ j, c j * θ j s₀ =
        ∑ j, c j * g j (σ s) - ∑ j, c j * g j (σ s₀) := by
      simp only [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by linear_combination c j * hs j
    show S s = S s₀
    simp only [S]
    linarith
  have : PreconnectedSpace (stdSimplex ℝ (Fin 2)) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin 2)).isPreconnected
  have h01 := hS.apply_eq_of_preconnectedSpace (stdSimplex.vertex 0) (stdSimplex.vertex 1)
  simp only [S, hσ] at h01
  have hval : ∀ j, (α j (cycleClass ℤ (singularChainComplexB ℤ X) 1
      (singularChainComplexB.ofSimplex ℤ 1 σ)) : ℝ) =
      θ j (stdSimplex.vertex 1) - θ j (stdSimplex.vertex 0) := fun j =>
    (hw j).2.2 σ (θ j) hσ (hθ j)
  simp only [hval, mul_sub, Finset.sum_sub_distrib]
  linarith

end CircleLattice
