/-
The specialised De Concini–Kac form by generators and relations.
-/
import Canon.Lemmas.FurtherTheorems.PointedHopf.PresentedForm
import Canon.Lemmas.QuantumGroup.DeConciniKacSpecializationCharacters
import Canon.Lemmas.QuantumGroup.PBW.Braid
import Canon.QuantumGroup.DeConciniKacAlgebra

/-!
# The specialised De Concini–Kac form by generators and relations

## Main results

* `QuantumGroup.Uq.deConciniKacSpecialization.existsUnique_algEquiv`: the classes of the generators
  satisfy the relations of the quantum group at `ζ` and no others.
-/

namespace QuantumGroup.Uq.deConciniKacSpecialization

variable {I k : Type*} [Field k] [Fintype I] {C : CartanDatum I} {ζ : kˣ}

/-- **The generators of the specialisation.**  In finite type let `ζ` be no root of unity, or one of
odd order prime to the `d_i`, where the order is not three if a double bond has a neighbour.  Then
exactly one isomorphism to the specialisation from the algebra that the relations of the quantum
group at `ζ` present takes the generators `E_i`, `F_i` and `K_i` to their classes. -/
theorem existsUnique_algEquiv (hC : C.IsFiniteType) (hζ : (∀ n : ℕ, n ≠ 0 → ζ ^ n ≠ 1) ∨
    ∃ l : ℕ, 1 < l ∧ Odd l ∧ (∀ i, l.Coprime (C.d i)) ∧ IsPrimitiveRoot (ζ : k) l ∧
      (l = 3 → ∀ i j, C.cartan i j = -2 →
        ∀ m, m ≠ i → m ≠ j → C.cartan i m = 0 ∧ C.cartan j m = 0)) :
    ∃! e : DeConciniKacAlgebra C k ζ ≃ₐ[k] deConciniKacSpecialization k C ζ, ∀ i,
      e (DeConciniKacAlgebra.E C k ζ i) = deConciniKacSpecialization.E k C ζ i ∧
      e (DeConciniKacAlgebra.F C k ζ i) = deConciniKacSpecialization.F k C ζ i ∧
      e (DeConciniKacAlgebra.K C k ζ i) =
        deConciniKacSpecialization.K k C ζ (Finsupp.single i 1) := by
  classical
  obtain ⟨g, hg⟩ : ∃ g : IsGoodValue C ζ, Function.Bijective (specHom g) := by
    obtain h | ⟨l, hl, hodd, hd, h, h3⟩ := hζ
    · have hq (i : I) (m : ℕ) (hm : m ≠ 0) : (ζ ^ C.d i) ^ m ≠ 1 := by
        rw [← pow_mul]
        exact h _ (mul_ne_zero (C.d_pos i).ne' hm)
      have g : IsGoodValue C ζ :=
        ⟨fun i => by simpa using KBinomial.sub_inv_ne_zero (hq i),
          fun i _ _ m _ => KBinomial.qFactorial_ne_zero (hq i) m⟩
      exact ⟨g, specHom_bijective hC g fun i => ⟨braidHom k ζ hC h i, braidHom_E hC h i⟩⟩
    · exact ⟨_, FurtherTheorems.PointedHopf.specHom_bijective_of_isPrimitiveRoot hC hl hodd hd h h3⟩
  refine ⟨AlgEquiv.ofBijective (specHom g) hg,
    fun i => ⟨specHom_E g i, specHom_F g i, specHom_K g _⟩, fun e he => ?_⟩
  refine AlgEquiv.symm_bijective.injective (AlgEquiv.coe_toAlgHom_injective ?_)
  refine algHom_ext_generators (fun i => ?_) (fun i => ?_) fun i => ?_
  · exact (e.symm_apply_eq.2 (he i).1.symm).trans
      ((AlgEquiv.symm_apply_eq _).2 (specHom_E g i).symm).symm
  · exact (e.symm_apply_eq.2 (he i).2.1.symm).trans
      ((AlgEquiv.symm_apply_eq _).2 (specHom_F g i).symm).symm
  · exact (e.symm_apply_eq.2 (he i).2.2.symm).trans
      ((AlgEquiv.symm_apply_eq _).2 (specHom_K g _).symm).symm

end QuantumGroup.Uq.deConciniKacSpecialization
