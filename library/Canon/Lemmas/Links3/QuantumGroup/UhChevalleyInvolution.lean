/-
The Chevalley involutions of the generic and of the h-adic quantum group.
-/
import Canon.Published3.QuantumGroup.ChevalleyInvolution
import Canon.Published3.QuantumGroup.UhChevalleyInvolution
import Canon.QuantumGroup.HadicComparison

/-!
# The Chevalley involution under `q = e^h`

## Main results

* `Published3.DrinfeldJimbo.map_toHadic`: the comparison homomorphism `U_q(𝔤) → U_h(𝔤)` carries the
  Chevalley involution of `U_q(𝔤)` to that of `U_h(𝔤)`.
-/

noncomputable section

namespace Published3.DrinfeldJimbo

open PowerSeries QuantumGroup TensorProduct

/-- The comparison homomorphism `U_q(𝔤) → U_h(𝔤)` at `q = e^h` takes the Chevalley involution of
`U_q(𝔤)` to that of `U_h(𝔤)`. -/
theorem map_toHadic (k : Type*) [Field k] [Algebra ℚ k] {I : Type*} (C : CartanDatum I)
    (x : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) :
    Algebra.TensorProduct.map (AlgHom.id (FractionRing k⟦X⟧) (FractionRing k⟦X⟧))
        (chevalleyInvolution k C 1 : UhB k C 1 →ₐ[k⟦X⟧] UhB k C 1) (Uq.toHadic k C x) =
      Uq.toHadic k C (Published3.chevalleyInvolution _ _ _ x) := by
  let ω := Published3.chevalleyInvolution (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)
  let f := Algebra.TensorProduct.map (AlgHom.id (FractionRing k⟦X⟧) (FractionRing k⟦X⟧))
    (chevalleyInvolution k C 1 : UhB k C 1 →ₐ[k⟦X⟧] UhB k C 1)
  obtain ⟨hs, hg⟩ := (Uq.toHadic.unique k C).default.2
  have h := congrArg Subtype.val ((Uq.toHadic.unique k C).uniq
    ⟨f.toRingHom.comp ((Uq.toHadic k C).comp ω.toAlgHom.toRingHom), fun c x => ?_, fun i => ?_⟩)
  · have h1 : ω (ω x) = x := AlgHom.congr_fun Uq.chevalleyHom_comp_self x
    have h2 := RingHom.congr_fun h (ω x)
    change f (Uq.toHadic k C (ω (ω x))) = _ at h2
    rw [h1] at h2
    exact h2
  · change f (Uq.toHadic k C (ω (c • x))) = _ • f (Uq.toHadic k C (ω x))
    rw [map_smul, ← map_smul f]
    exact congrArg f (hs c _)
  · obtain ⟨hE, hF, hK⟩ := hg i
    refine ⟨?_, ?_, ?_⟩
    · change f (Uq.toHadic k C (ω _)) = _
      rw [show ω (Uq.E _ _ _ i) = Uq.F _ _ _ i from Uq.chevalleyHom_E i]
      refine (congrArg f hF).trans ((Algebra.TensorProduct.map_tmul _ _ _ _).trans ?_)
      exact congrArg _ (UhB.omegaHom_F k C 1 i)
    · change f (Uq.toHadic k C (ω _)) = _
      rw [show ω (Uq.F _ _ _ i) = Uq.E _ _ _ i from Uq.chevalleyHom_F i]
      refine (congrArg f hE).trans ((Algebra.TensorProduct.map_tmul _ _ _ _).trans ?_)
      exact congrArg _ (UhB.omegaHom_E k C 1 i)
    · change f (Uq.toHadic k C (ω _)) = _
      rw [show ω (Uq.K _ _ _ (Finsupp.single i 1)) = Uq.K _ _ _ (-Finsupp.single i 1) from
        Uq.chevalleyHom_K _]
      have h1 := congrArg (fun y => f (Uq.toHadic k C y))
        (Uq.K_neg_mul_K (k := RatFunc ℚ) (q := genericParameter ℚ) (R := RootDatum.rootLattice C)
          (Finsupp.single i 1))
      have h2 : f (Uq.toHadic k C (Uq.K _ _ _ (Finsupp.single i 1))) =
          (1 : FractionRing k⟦X⟧) ⊗ₜ[k⟦X⟧] (((UhB.K k C 1 i)⁻¹ : (UhB k C 1)ˣ) : UhB k C 1) :=
        (congrArg f hK).trans ((Algebra.TensorProduct.map_tmul _ _ _ _).trans
          (congrArg _ (UhB.omegaHom_K k C 1 i)))
      simp only [map_mul, map_one, h2] at h1
      refine left_inv_eq_right_inv h1 ?_
      rw [Algebra.TensorProduct.tmul_mul_tmul, Units.inv_mul, one_mul,
        Algebra.TensorProduct.one_def]

end Published3.DrinfeldJimbo

end
