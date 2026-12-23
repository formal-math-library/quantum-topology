import Canon.ClassicalLanglands.Representation.HighestWeight
import Canon.Lemmas.LanglandsSatake.Semisimple.SemisimpleQuotient
import Canon.Lemmas.MainEquivalence.Doubled.BlockLevi
import Canon.Lemmas.MainEquivalence.LeviWeights.CentralWeights
import Canon.Lemmas.MainEquivalence.ParabolicComodules.Weights

/-!
# The centre of a Levi subgroup with two equal blocks

The central one-parameter group of a Levi subgroup with two equal blocks acts trivially on the
representations of the two factors, and by scalars on matrices.

## Main results

* `MainEquivalence.DoubledGroup.IsBlockLevi.weightSpace_eq_top`: the factors.
* `MainEquivalence.DoubledGroup.IsBlockLevi.exists_weightSpace_eq_top`: matrices.
-/

noncomputable section

universe u

open CategoryTheory FDComod HopfAlgebra SatakeTheory.Parabolic SatakeTheory.MainEquivalence

namespace MainEquivalence

/-- A constant one-parameter group of a torus acts trivially. -/
theorem weightSpace_zero_comp_eq_top {k A X : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
    [AddCommGroup X] {φ : A →ₐc[k] AddMonoidAlgebra k X} (V : FDComod k A) :
    weightSpace ((AddMonoidAlgebra.mapDomainBialgHom k (0 : X →+ ℤ)).comp φ) V 0 = ⊤ :=
  top_le_iff.1 ((iSup_weightSpace φ V).ge.trans (iSup_le fun _ _ hv => mem_weightSpace_comp hv))

variable {k : Type u} [Field k] [IsAlgClosed k]
  {H : Type u} [CommRing H] [HopfAlgebra k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {H' : Type u} [CommRing H'] [HopfAlgebra k H'] {Λ' : Type u} [AddCommGroup Λ'] [Module.Free ℤ Λ']
  [Module.Finite ℤ Λ'] {Hd' : Type u} [CommRing Hd'] [HopfAlgebra k Hd']
  {Z : Type u} [AddCommGroup Z] [Module.Free ℤ Z] [Module.Finite ℤ Z]
  {P : Pinning k H Λ} {Pd : Pinning k Hd (Module.Dual ℤ Λ)} {P' : Pinning k H' Λ'}
  {Pd' : Pinning k Hd' (Module.Dual ℤ Λ')} (M : DoubledGroup Z P Pd P' Pd')

/-- The maps of tori of the two homomorphisms of a doubled group. -/
theorem DoubledGroup.torus_apply (a : Hd) :
    Pd'.torus (M.fst a) = AddMonoidAlgebra.mapDomainBialgHom k (LinearMap.dualMap
      (LinearMap.fst ℤ Λ Λ ∘ₗ LinearMap.fst ℤ _ Z ∘ₗ
        M.characters.toIntLinearMap)).toAddMonoidHom (Pd.torus a) ∧
    Pd'.torus (M.snd a) = AddMonoidAlgebra.mapDomainBialgHom k (LinearMap.dualMap
      (LinearMap.snd ℤ Λ Λ ∘ₗ LinearMap.fst ℤ _ Z ∘ₗ
        M.characters.toIntLinearMap)).toAddMonoidHom (Pd.torus a) := by
  obtain ⟨PP, T, Q, h₁, -, h₂, h₃⟩ := M.exists_isIsogeny_dual
  simp only [M.fst_apply, M.snd_apply, h₃.torus_apply, h₂.torus_tmul, h₁.torus_tmul, map_one,
    mul_one, one_mul, AddMonoidAlgebra.mapDomainBialgHom_mapDomainBialgHom]
  exact ⟨rfl, rfl⟩

variable [CharZero k] {Hd₂ : Type u} [CommRing Hd₂] [HopfAlgebra k Hd₂] [Algebra.FiniteType k Hd₂]
  [ConnectedSpace (PrimeSpectrum Hd₂)] {Pd₂ : Pinning k Hd₂ (Module.Dual ℤ Λ')}
  {m : Module.Dual ℤ Λ' →+ ℤ} {hGd₂ : IsReductive k Hd₂} {hm : Pd₂.IsDominant m}
  {M : DoubledGroup Z P Pd P' (leviPinning hGd₂ Pd₂ hm)} {n : ℕ} {β : Fin n → Module.Dual ℤ Λ}
  {β' : Fin (2 * n + 1) → Module.Dual ℤ Λ'} (hM : M.IsBlockLevi Pd₂ m β β')

include hM

/-- **The centre of the Levi subgroup** acts trivially on the representations of the two
factors. -/
theorem DoubledGroup.IsBlockLevi.weightSpace_eq_top (V : FDComod.{u, u} k Hd) :
    weightSpace (leviCocharacter Pd₂.torus m) (corestrictObj M.fst.toCoalgHom V) 0 = ⊤ ∧
      weightSpace (leviCocharacter Pd₂.torus m) (corestrictObj M.snd.toCoalgHom V) 0 = ⊤ := by
  have key {q : Hd →ₐc[k] Hd₂ ⧸ fixedIdeal (innerAction Pd₂.torus) m}
      {f : Module.Dual ℤ Λ →+ Module.Dual ℤ Λ'} (hf : ∀ i, m (f (β i)) = 0)
      (hq : ∀ a, (leviPinning hGd₂ Pd₂ hm).torus (q a) =
        AddMonoidAlgebra.mapDomainBialgHom k f (Pd.torus a)) :
      weightSpace (leviCocharacter Pd₂.torus m) (corestrictObj q.toCoalgHom V) 0 = ⊤ := by
    have h₁ : m.comp f = 0 := AddMonoidHom.eq_of_eqOn_dense hM.closure_range (by
      rintro _ ⟨i, rfl⟩
      exact hf i)
    have h₂ : (leviCocharacter Pd₂.torus m).comp q =
        (AddMonoidAlgebra.mapDomainBialgHom k (0 : Module.Dual ℤ Λ →+ ℤ)).comp Pd.torus := by
      rw [← h₁, AddMonoidAlgebra.mapDomainBialgHom_comp]
      exact BialgHom.ext fun a => congrArg (AddMonoidAlgebra.mapDomainBialgHom k m) (hq a)
    rw [LanglandsSatake.weightSpace_corestrictObj_comp, h₂, weightSpace_zero_comp_eq_top]
  refine ⟨key (fun i => ?_) fun a => (M.torus_apply a).1,
    key (fun i => ?_) fun a => (M.torus_apply a).2⟩
  · exact (congrArg m (LinearMap.ext fun x => (hM.apply_first i x).symm)).trans
      ((hM.apply_eq_zero_iff _).2 i.2.ne)
  · exact (congrArg m (LinearMap.ext fun x => (hM.apply_last i x).symm)).trans
      ((hM.apply_eq_zero_iff _).2 (show n + 1 + (i : ℕ) ≠ n by omega))

/-- **The centre of the Levi subgroup** acts on matrices by scalars. -/
theorem DoubledGroup.IsBlockLevi.exists_weightSpace_eq_top
    {J : FDComod.{u, u} k (Hd₂ ⧸ fixedIdeal (innerAction Pd₂.torus) m)} [Simple J]
    (hJ : (leviPinning hGd₂ Pd₂ hm).toBorelTorus.IsHighestWeight J (∑ i, β' i)) :
    ∃ t, t ≠ 0 ∧ weightSpace (leviCocharacter Pd₂.torus m) J t = ⊤ := by
  classical
  obtain ⟨t, ht⟩ := MainEquivalence.exists_weightSpace_eq_top
    (isCentralCocharacter_leviCocharacter Pd₂.torus m) J
  refine ⟨t, ?_, ht⟩
  obtain ⟨L, ⟨h₁, -⟩, hL⟩ := hJ
  obtain ⟨v, hv, -⟩ := finrank_eq_one_iff'.1 h₁
  have h₂ : (v : J) ∈ weightSpace (leviCocharacter Pd₂.torus m) J (m (∑ i, β' i)) :=
    mem_weightSpace_comp (hL v.2)
  have h₃ := act_weightFunctional_eq _ J h₂ t
  rw [act_weightFunctional_eq _ J (ht.ge trivial), if_pos rfl] at h₃
  obtain rfl : m (∑ i, β' i) = t := by
    by_contra h
    rw [if_neg h] at h₃
    exact hv (Subtype.ext h₃)
  rw [map_sum, Finset.sum_eq_single ⟨n, by omega⟩ (fun i _ hi =>
    (hM.apply_eq_zero_iff i).2 fun h => hi (Fin.ext h)) (by simp)]
  exact fun h => (hM.apply_eq_zero_iff _).1 h rfl

end MainEquivalence

end
