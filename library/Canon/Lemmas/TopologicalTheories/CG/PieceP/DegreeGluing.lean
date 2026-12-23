/-
Degrees on the first homology of a union of two open sets.
-/
import Canon.Lemmas.SingularHomology.FirstHomologyUnion
import Canon.Lemmas.SingularHomology.MayerVietorisSymmetric

/-!
# A homomorphism on the first homology of a union

When two open sets meet in a path connected set, homomorphisms on their first homology that agree
on the intersection extend to the union.

## Main results

* `FarTopology.CG.exists_hom_union`: the extension.
-/

open CategoryTheory AlgebraicTopology Set SingularHomology

noncomputable section

namespace FarTopology.CG

variable {X : Type} [TopologicalSpace X] {O A B S : Set X} {G : Type*} [AddCommGroup G]

/-- **A homomorphism on the union.**  The end of the Mayer–Vietoris sequence of two open sets with
path connected intersection glues homomorphisms on first homology that agree there. -/
theorem exists_hom_union (h : IsCoverSquare O A B S) [PathConnectedSpace ↥O]
    (dA : integralH1 ↥A →+ G) (dB : integralH1 ↥B →+ G)
    (hd : ∀ z, dA (integralH1.map (ContinuousMap.inclusion h.subset_left) z) =
      dB (integralH1.map (ContinuousMap.inclusion h.subset_right) z)) :
    ∃ δ : integralH1 ↥S →+ G,
      (∀ u, δ (integralH1.map (ContinuousMap.inclusion h.left_subset) u) = dA u) ∧
        ∀ v, δ (integralH1.map (ContinuousMap.inclusion h.right_subset) v) = dB v := by
  let M := ModuleCat.of ℤ (ULift.{0} ℤ)
  let iA := integralH1.map (ContinuousMap.inclusion h.left_subset)
  let iB := integralH1.map (ContinuousMap.inclusion h.right_subset)
  let Φ : integralH1 ↥A × integralH1 ↥B →+ integralH1 ↥S :=
    (iA.toAddMonoidHom.comp (AddMonoidHom.fst _ _)) - iB.toAddMonoidHom.comp (AddMonoidHom.snd _ _)
  let Ψ : integralH1 ↥A × integralH1 ↥B →+ G :=
    dA.comp (AddMonoidHom.fst _ _) - dB.comp (AddMonoidHom.snd _ _)
  have hΦ : Function.Surjective Φ := fun x => by
    obtain ⟨u, v, huv⟩ := (h.bd_eq_zero_iff M 0 x).1 (h.bd_zero_eq_zero M x)
    exact ⟨(u, v), huv⟩
  have hker : Φ.ker ≤ Ψ.ker := fun p hp => by
    obtain ⟨z, hz₁, hz₂⟩ := (h.incl_eq_incl_iff M 1 p.1 p.2).1 (sub_eq_zero.1 hp)
    have h₁ : integralH1.map (ContinuousMap.inclusion h.subset_left) z = p.1 := hz₁
    have h₂ : integralH1.map (ContinuousMap.inclusion h.subset_right) z = p.2 := hz₂
    show dA p.1 - dB p.2 = 0
    rw [← h₁, ← h₂, hd, sub_self]
  let δ := Φ.liftOfSurjective hΦ ⟨Ψ, hker⟩
  have hδ : ∀ p, δ (Φ p) = Ψ p :=
    fun p => DFunLike.congr_fun
      (Φ.liftOfRightInverse_comp _ (Function.rightInverse_surjInv hΦ) ⟨Ψ, hker⟩) p
  refine ⟨δ, fun u => ?_, fun v => ?_⟩
  · simpa [Φ, Ψ, iA, iB] using hδ (u, 0)
  · simpa [Φ, Ψ, iA, iB] using hδ (0, -v)

end FarTopology.CG
