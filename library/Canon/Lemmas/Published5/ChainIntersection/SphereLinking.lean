/-
The linking number of two components of a link of the 3-sphere as an intersection number of chains.
-/
import Canon.Lemmas.Knot.CurveLoop
import Canon.Lemmas.StandardForms.Blanchfield.Linking

/-!
# Linking numbers in the sphere

The intersection number of a component of a link of the 3-sphere with a singular 2-chain that bounds
another component is their linking number.

## Main results

* `Knot.crossingIndex_eq_sphereLinkingNumber`
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology Metric Set
open scoped Manifold

noncomputable section

namespace Knot

/-- **Linking numbers in the sphere.**  The intersection number of a component of a link of the
3-sphere with a 2-chain that bounds another component is their linking number. -/
theorem crossingIndex_eq_sphereLinkingNumber
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
    (hid : IsLocallyInjective (ContinuousMap.id (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
    {c b : C(Circle, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hc : ∀ t, c (Circle.exp t) = L 0 t)
    (hb : ∀ t, b (Circle.exp t) = L 1 t)
    {d : singularChain (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2}
    (hd : singularChainBoundary _ 2 d = loopChain b) :
    crossingIndex (ContinuousMap.id _) hid (loopChain c) d = L.sphereLinkingNumber 0 1 := by
  obtain ⟨k, hk⟩ := L.exists_isotopic_toSphere
  obtain ⟨ι, hemb, hsm, hinj, hι, hpos, hlk⟩ := exists_positive_chart_of_isotopicB_toSphere hk
  let γ : Fin 2 → C(Circle, EuclideanSpace ℝ (Fin 3)) := fun i =>
    curveLoop (k i) (k.contDiff i).continuous (k.periodic i)
  have hγ : ∀ i t, γ i (Circle.exp t) = k i t := fun i t => curveLoop_exp ..
  let ι' : C(EuclideanSpace ℝ (Fin 3), sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ⟨ι, hemb.continuous⟩
  have hιi : IsLocallyInjective ι' := fun x => ⟨univ, isOpen_univ, mem_univ x, hemb.injective.injOn⟩
  have hcγ : ι'.comp (γ 0) = c := ContinuousMap.ext fun z => by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    exact (congrArg ι (hγ 0 t)).trans ((hι 0 t).trans (hc t).symm)
  have hbγ : ι'.comp (γ 1) = b := ContinuousMap.ext fun z => by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    exact (congrArg ι (hγ 1 t)).trans ((hι 1 t).trans (hb t).symm)
  have hne : ∀ z w, γ 0 z ≠ γ 1 w := fun z w h => by
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    obtain ⟨t, rfl⟩ := Circle.exp_surjective w
    exact absurd (k.injective' 0 1 s t ((hγ 0 s).symm.trans (h.trans (hγ 1 t)))).1 (by decide)
  obtain ⟨Γ, hΓ⟩ := exists_boundary_eq_of_normedSpace (singularChainBoundary_loopChain (γ 0))
  obtain ⟨σ, hσ⟩ := exists_boundary_eq_of_normedSpace (singularChainBoundary_loopChain (γ 1))
  have hfun : ∀ i, (fun s => γ i (Circle.exp s)) = k i := fun i => funext (hγ i)
  have hnum := crossingIndex_loopChain_eq_curveLinkingNumber hιi (hsm.differentiable (by simp)) hpos
    (γ 0) (γ 1) (by rw [hfun]; exact (k.contDiff 0).of_le (by norm_cast))
    (by rw [hfun]; exact (k.contDiff 1).of_le (by norm_cast)) hne hσ
  rw [hfun, hfun] at hnum
  have hpush : ∀ i, singularChainPush 1 ι' (loopChain (γ i)) = loopChain (ι'.comp (γ i)) :=
    fun i => singularChainPush_loopChain ι' (γ i)
  have hdis : Disjoint (range c) (range b) := by
    rw [← hcγ, ← hbγ]
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
    exact hne z w (hemb.injective hw).symm
  have hb' : singularChainBoundary _ 2 (singularChainPush 2 ι' σ) = loopChain b := by
    rw [singularChainBoundary_singularChainPush, hσ, hpush, hbγ]
  rw [hlk L k (fun i t => (hι i t).symm) 0 1, Link.linkingNumber, if_neg (by decide), ← hnum,
    ← crossingIndex_push (ContinuousMap.id _) hid ι' hιi ι' hemb.injective
      (ContinuousMap.id_comp ι')
      (by rw [singularChainBoundary_loopChain]; exact ChainsDisjoint.zero_left)
      (by
        rw [hσ]
        exact ChainsDisjoint.of_mem (loopChain_mem_range _) (loopChain_mem_range _)
          (Set.disjoint_left.2 fun _ ⟨z, hz⟩ ⟨w, hw⟩ => hne z w (hz.trans hw.symm))), hpush, hcγ]
  refine StandardForms.Blanchfield.crossingIndex_eq_of_homologous _ hid hdis (w := 0) (v := 0)
    (Γ := singularChainPush 2 ι' Γ) (loopChain_mem_range c) (hd ▸ loopChain_mem_range b)
    (hb' ▸ loopChain_mem_range b) (Submodule.zero_mem _) (Submodule.zero_mem _) (by simp)
    (by rw [hd, hb']; simp) ?_
  rw [singularChainBoundary_singularChainPush, hΓ, hpush, hcγ]

end Knot
