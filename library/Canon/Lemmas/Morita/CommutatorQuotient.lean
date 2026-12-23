/-
The isomorphism of commutator quotients of a Morita context, and compatible forms.
-/
import Canon.Lemmas.Morita.Compatible

/-!
# The isomorphism of commutator quotients of a Morita context

A Morita context `f = (M, N, ε, η)` between algebras `A` and `B`, with `ε⁻¹ (1) = ∑ nᵢ ⊗ mᵢ`,
determines the isomorphism of `A/[A, A]` with `B/[B, B]` that takes the class of `a` to that of
`∑ η⁻¹ (mᵢ · a ⊗ nᵢ)`.

* `Morita.Context.existsUnique_commutatorEquiv`: there is exactly one such isomorphism, whatever
  the decomposition of `ε⁻¹ (1)`, and `f` is compatible with two symmetric forms if and only if it
  carries one to the other.
-/

universe u

open CategoryTheory MulOpposite

namespace Morita.Context

open Bimodule

variable {k : Type u} [CommRing k] {A B : Alg2.{u} k}

/-- Linear maps on `A` that agree on the values `ε (n ⊗ m)` are equal. -/
theorem linearMap_ext (f : Context A B) {V : Type*} [AddCommGroup V] [Module k V]
    {T T' : A.carrier →ₗ[k] V} (h : ∀ n m, T (f.pairA n m) = T' (f.pairA n m)) : T = T' := by
  obtain ⟨r, n, m, hdec⟩ := Tensor.exists_sum_tmul (s := f.N.str) (t := f.M.str)
    (f.counit.inv (1 : A.carrier))
  ext a
  rw [← one_mul a, ← f.sum_pairA_eq_one hdec, Finset.sum_mul, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [← f.pairA_rsmul, h]

/-- The map of commutator quotients that a decomposition `ε⁻¹ (1) = ∑ nᵢ ⊗ mᵢ` gives. -/
theorem exists_commutatorMap (f : Context A B) {r : ℕ} {n : Fin r → f.N.carrier}
    {m : Fin r → f.M.carrier}
    (hdec : f.counit.inv (1 : A.carrier) = ∑ i, tmul f.N.str f.M.str (n i) (m i)) :
    ∃ F : (A.carrier ⧸ Alg2.commutator A) →ₗ[k] B.carrier ⧸ Alg2.commutator B,
      (∀ a, F (Submodule.Quotient.mk a) =
        Submodule.Quotient.mk (∑ i, f.pairB (f.M.str.rsmul (op a) (m i)) (n i))) ∧
      ∀ n m, F (Submodule.Quotient.mk (f.pairA n m)) = Submodule.Quotient.mk (f.pairB m n) := by
  let T : A.carrier →ₗ[k] B.carrier ⧸ Alg2.commutator B :=
    { toFun := fun a => Submodule.Quotient.mk (∑ i, f.pairB (f.M.str.rsmul (op a) (m i)) (n i))
      map_add' := fun a b => by
        rw [← Submodule.Quotient.mk_add, ← Finset.sum_add_distrib]
        simp only [op_add, pairB, map_add, LinearMap.add_apply]
      map_smul' := fun c a => by
        rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul, Finset.smul_sum]
        simp only [op_smul, pairB, map_smul, LinearMap.smul_apply] }
  have hT (n m) : T (f.pairA n m) = Submodule.Quotient.mk (f.pairB m n) :=
    (f.mk_pairB_eq_sum hdec m n).symm
  refine ⟨(Alg2.commutator A).liftQ T ?_, fun a => rfl, hT⟩
  rw [Alg2.commutator, Submodule.span_le]
  rintro _ ⟨⟨a, x⟩, rfl⟩
  have h : T ∘ₗ LinearMap.mulLeft k a = T ∘ₗ LinearMap.mulRight k a :=
    f.linearMap_ext fun n m => by
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
      rw [← f.pairA_lsmul, ← f.pairA_rsmul, hT, hT, pairB, ← tmul_rsmul]
  rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero]
  exact LinearMap.congr_fun h x

/-- **The isomorphism of commutator quotients of a Morita context**: exactly one isomorphism takes
the class of `a` to that of `∑ η⁻¹ (mᵢ · a ⊗ nᵢ)` whenever `ε⁻¹ (1) = ∑ nᵢ ⊗ mᵢ`.  The context is
compatible with two symmetric forms if and only if the maps that they give on the commutator
quotients correspond to each other under this isomorphism. -/
theorem existsUnique_commutatorEquiv (f : Context A B) :
    ∃! F : (A.carrier ⧸ Alg2.commutator A) ≃ₗ[k] B.carrier ⧸ Alg2.commutator B,
      (∀ (r : ℕ) (n : Fin r → f.N.carrier) (m : Fin r → f.M.carrier),
        f.counit.inv (1 : A.carrier) = ∑ i, tmul f.N.str f.M.str (n i) (m i) →
          ∀ a : A.carrier, F (Submodule.Quotient.mk a) = Submodule.Quotient.mk
            (∑ i, (f.unit.inv (tmul f.M.str f.N.str (f.M.str.rsmul (op a) (m i)) (n i)) :
              B.carrier))) ∧
      ∀ lA lB, f.IsCompatible (lA ∘ₗ (Alg2.commutator A).mkQ) (lB ∘ₗ (Alg2.commutator B).mkQ) ↔
        lB ∘ₗ F.toLinearMap = lA := by
  obtain ⟨r, n, m, hdec⟩ := Tensor.exists_sum_tmul (s := f.N.str) (t := f.M.str)
    (f.counit.inv (1 : A.carrier))
  obtain ⟨F, -, hF⟩ := f.exists_commutatorMap hdec
  obtain ⟨r', m', n', hdec'⟩ := Tensor.exists_sum_tmul (s := f.M.str) (t := f.N.str)
    (f.unit.hom (1 : B.carrier))
  obtain ⟨G, -, hG⟩ := f.symm.exists_commutatorMap hdec'
  have hGF : G ∘ₗ F = LinearMap.id :=
    Submodule.linearMap_qext _ (f.linearMap_ext fun n m => (congrArg G (hF n m)).trans (hG m n))
  have hFG : F ∘ₗ G = LinearMap.id :=
    Submodule.linearMap_qext _ (f.symm.linearMap_ext fun m n =>
      (congrArg F (hG m n)).trans (hF n m))
  refine ⟨.ofLinearMap F G hFG hGF, ⟨fun r n m hdec a => ?_, fun lA lB => ?_⟩, fun F' hF' => ?_⟩
  · obtain ⟨F', h, hF'⟩ := f.exists_commutatorMap hdec
    rw [← h a]
    exact LinearMap.congr_fun (Submodule.linearMap_qext _ (f.linearMap_ext fun n m =>
      (hF n m).trans (hF' n m).symm)) _
  · rw [isCompatible_iff_pairing fun x y => congrArg lB <| (Submodule.Quotient.eq _).2 <|
      Alg2.mul_sub_mul_mem_commutator x y]
    refine ⟨fun h => Submodule.linearMap_qext _ (f.linearMap_ext fun n m =>
      (congrArg lB (hF n m)).trans (h m n)), ?_⟩
    rintro rfl m n
    exact (congrArg lB (hF n m)).symm
  · refine LinearEquiv.toLinearMap_injective (Submodule.linearMap_qext _ (f.linearMap_ext
      fun n' m' => ?_))
    exact (hF'.1 r n m hdec _).trans ((f.mk_pairB_eq_sum hdec m' n').symm.trans (hF n' m').symm)

end Morita.Context
