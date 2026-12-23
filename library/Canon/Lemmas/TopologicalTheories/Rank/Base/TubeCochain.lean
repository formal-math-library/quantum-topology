/-
Integral cocycles of a tube, carried to the ambient space.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Base.Linking.TubePairing
import Canon.Lemmas.TopologicalTheories.Rho.Glue.Cocycle
import Canon.Lemmas.SingularCohomology.SmallCocycle

/-!
# Cocycles of a tube in the ambient space

An integral cocycle of the product of the circle with the plane that vanishes off the core is
carried by a tube to a cocycle of the ambient space that vanishes off the core of the tube and
pulls back to it.

## Main results

* `FarTopology.Rank.Base.exists_tubeCochain`: the cocycle.
-/

open CategoryTheory Simplicial Opposite Set Metric Topology AlgebraicTopology SingularSimplex
open Knot
open scoped Manifold

noncomputable section

namespace FarTopology.Rank.Base

variable {M : Type} [TopologicalSpace M] [T2Space M]
  {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- **A cocycle of a tube**, vanishing off the core, extends by one vanishing off the core. -/
theorem exists_tubeCochain {e : C(EuclideanSpace ℝ (Fin 3), M)} (he : IsOpenEmbedding e)
    (T : Tube K) {v : singularCochain (Circle × ℂ) ℤ 2}
    (hv : singularCoboundary ℤ (Circle × ℂ) ℤ 2 v = 0)
    (hv0 : IsVanishingOn v (univ ×ˢ ({0} : Set ℂ))ᶜ) :
    ∃ w : singularCochain M ℤ 2, singularCoboundary ℤ M ℤ 2 w = 0 ∧
      IsVanishingOn w (tubeBall e T 0)ᶜ ∧
      singularCochainMap ℤ ℤ 2 (e.comp T.circleTubeMap) w = v := by
  classical
  set ι : C(Circle × ℂ, M) := e.comp T.circleTubeMap with hιdef
  have hι : IsOpenEmbedding ι := he.comp T.isOpenEmbedding_circleTubeMap
  set Z := tubeBall e T 0 with hZdef
  have hZ : IsClosed Z := (isCompact_tubeBall e T 0).isClosed
  have hZι : Z = ι '' (univ ×ˢ ({0} : Set ℂ)) := by
    rw [hZdef, tubeBall_eq, closedBall_zero]
  let push : (TopCat.toSSet.obj (TopCat.of (Circle × ℂ))) _⦋2⦌ →
      (TopCat.toSSet.obj (TopCat.of M)) _⦋2⦌ := (TopCat.toSSet.map (TopCat.ofHom ι)).app (op ⦋2⦌)
  let ψ : singularCochain M ℤ 2 := Function.extend push v 0
  have hinj : Function.Injective push := fun σ σ' h => ext_toMap fun t =>
    hι.injective (congrArg (fun ρ => toMap ρ t) h)
  have hlift : ∀ {n : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋n⦌),
      (∀ t, toMap σ t ∈ range ι) → ∃ τ, (TopCat.toSSet.map (TopCat.ofHom ι)).app (op ⦋n⦌) τ = σ :=
    fun σ h => ⟨ofMap (FarTopology.Rho.liftThrough hι.isEmbedding (toMap σ) h),
      ext_toMap fun t => by
        show ι (toMap (ofMap (FarTopology.Rho.liftThrough hι.isEmbedding (toMap σ) h)) t) = _
        rw [toMap_ofMap]
        exact FarTopology.Rho.apply_liftThrough hι.isEmbedding _ h t⟩
  have hψι : singularCochainMap ℤ ℤ 2 ι ψ = v := funext fun τ => hinj.extend_apply _ _ τ
  have hψZ : IsVanishingOn ψ Zᶜ := fun σ hσ => by
    by_cases h : ∃ τ, push τ = σ
    · obtain ⟨τ, rfl⟩ := h
      show Function.extend push v 0 (push τ) = 0
      rw [hinj.extend_apply]
      exact hv0 τ fun t ht => hσ t (hZι.ge ⟨_, ht, rfl⟩)
    · exact Function.extend_apply' _ _ _ h
  have hcov : ⋃ V ∈ ({range ι, Zᶜ} : Set (Set M)), interior V = univ := by
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ Z
    · refine mem_biUnion (mem_insert _ _) ?_
      rw [hι.isOpen_range.interior_eq]
      obtain ⟨p, -, rfl⟩ := hZι.le hx
      exact mem_range_self p
    · refine mem_biUnion (mem_insert_of_mem _ rfl) ?_
      rwa [hZ.isOpen_compl.interior_eq]
  have hsmall : IsVanishingOnSmall ({range ι, Zᶜ} : Set (Set M))
      (singularCoboundary ℤ M ℤ 2 ψ) := fun σ ⟨V, hV, hσV⟩ => by
    rw [Set.range_subset_iff] at hσV
    rcases hV with rfl | rfl
    · obtain ⟨τ, rfl⟩ := hlift σ hσV
      rw [singularCoboundary_apply_eq_linearCombination (R := ℤ), ← singularChainPush_single,
        singularChainBoundary_singularChainPush, ← linearCombination_singularCochainMap_eq (R := ℤ),
        hψι, ← singularCoboundary_apply_eq_linearCombination (R := ℤ), hv]
      rfl
    · exact hψZ.singularCoboundary ℤ σ hσV
  obtain ⟨w, hw, hwψ, hwS⟩ := exists_cocycle_eq_on_small hcov hsmall
  refine ⟨w, hw, hwS _ fun σ hσ _ => hψZ σ hσ, ?_⟩
  rw [← hψι]
  funext τ
  exact hwψ _ ⟨_, mem_insert _ _, fun t => mem_range_self (toMap τ t)⟩

/-- An integral cochain read in the complex numbers. -/
def intCochain {X : Type} [TopologicalSpace X] {n : ℕ} (w : singularCochain X ℤ n) :
    singularCochain X ℂ n := fun σ => (w σ : ℂ)

omit [T2Space M] in
/-- The value on a chain of an integral cochain read in the complex numbers. -/
theorem linearCombination_intCochain {n : ℕ} (w : singularCochain M ℤ n) (c : singularChain M n) :
    Finsupp.linearCombination ℤ (intCochain w) c = (Finsupp.linearCombination ℤ w c : ℂ) :=
  linearCombination_comp_addMonoidHom (Int.castAddHom ℂ) w c

omit [T2Space M] in
/-- Reading in the complex numbers commutes with the coboundary. -/
theorem singularCoboundary_intCochain {n : ℕ} (w : singularCochain M ℤ n) :
    singularCoboundary ℂ M ℂ n (intCochain w) = intCochain (singularCoboundary ℤ M ℤ n w) :=
  singularCoboundary_comp_addMonoidHom_ringChange ℤ ℂ (Int.castAddHom ℂ) w

omit [T2Space M] in
/-- Reading in the complex numbers keeps the sets of vanishing. -/
theorem isVanishingOn_intCochain {n : ℕ} {w : singularCochain M ℤ n} {U : Set M}
    (h : IsVanishingOn w U) : IsVanishingOn (intCochain w) U := fun σ hσ => by
  simp [intCochain, h σ hσ]

end FarTopology.Rank.Base

end
