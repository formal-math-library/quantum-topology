/-
The simple modules of the quantum group over the field of fractions factor through the
comparison map to the h-adic quantum group.
-/
import Canon.Lemmas.QuantumGroup.HadicPBW.LongestWord
import Canon.Lemmas.QuantumGroup.RMatrix.Transfer
import Canon.Lemmas.QuantumGroup.SemilinearExt

/-!
# The comparison map and the simple modules

Let `k` be a field of characteristic zero, `C` a Cartan datum of finite type and `t` a power
series with nonzero constant coefficient.  The comparison map `UhB.ofUq` goes from the quantum
group over the field of fractions of `k⟦X⟧`, at the image of `q = e^{t h}`, to the extension of
scalars of `U_h(𝔤)`.  Every simple module `L(x)` of a dominant weight carries a lattice
representation of `U_h(𝔤)` (`UhB.exists_latticeRep`), and the action of the quantum group on
`L(x)` is the composite of the comparison map with the extension of scalars of that
representation.  Hence an element in the kernel of the comparison map acts by zero on every
`L(x)`.
-/

open PowerSeries TensorProduct

namespace QuantumGroup

namespace UhB

variable {I : Type*} [DecidableEq I] [Fintype I] {k : Type*} [Field k] [Algebra ℚ k]
  {C : CartanDatum I} {t : k⟦X⟧}

/-- An element of the quantum group over the field of fractions of `k⟦X⟧` that the comparison
map sends to zero acts by zero on the simple module of every dominant weight. -/
theorem smul_simpleModule_eq_zero_of_ofUq_eq_zero (hC : C.IsFiniteType)
    (ht : constantCoeff t ≠ 0) (x : I → ℕ)
    {u : Uq (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C)}
    (hu : ofUq k C t ht u = 0)
    (v : SimpleModule (qFrac k t) (RootDatum.rootLattice C) (C.weight fun i => (x i : ℤ))) :
    u • v = 0 := by
  classical
  have hq := qFrac_pow_ne_one k t ht
  obtain ⟨d, b, y, ρ, hb, hH, hρE, hρF⟩ := exists_latticeRep k C t hC hq x
  -- the maps to matrices over the field of fractions
  obtain ⟨φ, hφ⟩ : ∃ φ : UhB k C t →ₐ[k⟦X⟧] Matrix (Fin d) (Fin d) (FractionRing k⟦X⟧),
      ∀ a, φ a = (ρ a).map (algebraMap k⟦X⟧ (FractionRing k⟦X⟧)) :=
    ⟨(Algebra.ofId k⟦X⟧ (FractionRing k⟦X⟧)).mapMatrix.comp ρ, fun a => rfl⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : FractionRing k⟦X⟧ ⊗[k⟦X⟧] UhB k C t →ₐ[FractionRing k⟦X⟧]
      Matrix (Fin d) (Fin d) (FractionRing k⟦X⟧),
      ∀ a : UhB k C t, Φ (Hadic.fracMk k (UhB k C t) a) = φ a := by
    have hcomm : ∀ (c : FractionRing k⟦X⟧) (a : UhB k C t),
        Commute (Algebra.ofId (FractionRing k⟦X⟧)
          (Matrix (Fin d) (Fin d) (FractionRing k⟦X⟧)) c) (φ a) :=
      fun c a => Algebra.commute_algebraMap_left c (φ a)
    refine ⟨Algebra.TensorProduct.lift (Algebra.ofId (FractionRing k⟦X⟧) _) φ hcomm,
      fun a => ?_⟩
    have h := Algebra.TensorProduct.lift_tmul (Algebra.ofId (FractionRing k⟦X⟧)
      (Matrix (Fin d) (Fin d) (FractionRing k⟦X⟧))) φ hcomm (1 : FractionRing k⟦X⟧) a
    rw [map_one, one_mul] at h
    exact h
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Uq (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C) →ₐ[
      FractionRing k⟦X⟧] Matrix (Fin d) (Fin d) (FractionRing k⟦X⟧),
      ∀ u, ψ u = LinearMap.toMatrix b b (Algebra.lsmul (FractionRing k⟦X⟧) (FractionRing k⟦X⟧)
        (SimpleModule (qFrac k t) (RootDatum.rootLattice C) (C.weight fun i => (x i : ℤ))) u) :=
    ⟨(LinearMap.toMatrixAlgEquiv b).toAlgHom.comp (Algebra.lsmul _ _ _), fun u => rfl⟩
  have key : (Φ.comp (ofUq k C t ht)).toRingHom = ψ.toRingHom := by
    refine Uq.ringHom_ext_rootLattice_of_semilinear (RingHom.id (FractionRing k⟦X⟧))
      (fun c z => map_smul (Φ.comp (ofUq k C t ht)) c z) (fun c z => map_smul ψ c z)
      (fun i => ?_) (fun i => ?_) (fun i => ?_)
    · show Φ (ofUq k C t ht _) = ψ _
      rw [ofUq_E, hΦ, hφ, hψ]
      exact hρE i
    · show Φ (ofUq k C t ht _) = ψ _
      rw [ofUq_F, hΦ, hφ, hψ]
      exact hρF i
    · show Φ (ofUq k C t ht _) = ψ _
      rw [ofUq_K_single, hΦ, hφ, hψ, map_K_of_map_H_diagonal k C t ρ y hH i,
        toMatrix_lsmul_K b (fun a => C.weight (y a)) hb, Matrix.diagonal_map (map_zero _)]
      congr 1
      funext a
      rw [algebraMap_q_zpow, CartanDatum.weight_single, one_mul]
  have h0 : ψ u = 0 := by
    have h1 := congrArg (fun g : Uq (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C) →+*
      Matrix (Fin d) (Fin d) (FractionRing k⟦X⟧) => g u) key
    have h2 : Φ (ofUq k C t ht u) = ψ u := h1
    rw [← h2, hu, map_zero]
  have h3 : Algebra.lsmul (FractionRing k⟦X⟧) (FractionRing k⟦X⟧)
      (SimpleModule (qFrac k t) (RootDatum.rootLattice C) (C.weight fun i => (x i : ℤ))) u = 0 :=
    (LinearMap.toMatrix b b).injective (by rw [← hψ, h0, map_zero])
  exact LinearMap.congr_fun h3 v

end UhB

end QuantumGroup
