import Canon.Lemmas.QuantumAffine.QCharacterInjective
import Canon.Lemmas.QuantumAffine.HernandezLeclerc.SimpleCharacter

/-!
# The classes of simple modules are linearly independent

## Main statements

* `QuantumGroup.QuantumAffine.linearIndependent_of_simple`: classes of simple type 1 modules that
  are pairwise different are linearly independent in the Grothendieck group.
-/

noncomputable section

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- Pairwise different classes of simple modules are linearly independent: their q-characters
have pairwise different top monomials. -/
theorem linearIndependent_of_simple (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q) {ι : Type*}
    (V : ι → TypeOneModule C q) (hV : ∀ k, IsSimpleModule (QuantumAffine C q) (V k))
    (hinj : Function.Injective fun k => RepGroup.of C q (V k)) :
    LinearIndependent ℤ fun k => RepGroup.of C q (V k) := by
  classical
  obtain ⟨φ, hφ, -⟩ := exists_injective_addMonoidHom_qCharacter C q hC hq
  choose top htop using fun k => (show ∃ m, HasTopMonomial C q (qCharacter C q (V k)) m from
    letI := hV k
    let ⟨m, _, _, _, _, _, h⟩ := exists_highest_hasTopMonomial hC hq (V k)
    ⟨m, h⟩)
  have htopinj : Function.Injective top := fun k l h => hinj (by
    have := hV k
    have := hV l
    obtain ⟨e⟩ := nonempty_equiv_of_hasTopMonomial hC hq (V k) (V l) (htop k) (h ▸ htop l)
    exact RepGroup.of_congr e)
  refine linearIndependent_iff'.2 fun s c hc k₀ hk₀ => ?_
  by_contra hne
  let above : {k // k ∈ s ∧ c k ≠ 0} → {k // k ∈ s ∧ c k ≠ 0} → Prop := fun a b =>
    RightNegative q (top b.1 - top a.1) ∧ top b.1 ≠ top a.1
  have : Finite {k // k ∈ s ∧ c k ≠ 0} := Finite.of_injective
    (fun k => (⟨k.1, k.2.1⟩ : s)) fun a b h => Subtype.ext (congrArg (fun x : s => x.1) h)
  have : IsTrans _ above := ⟨fun _ _ _ h h' => by
    refine ⟨by simpa using h'.1.add h.1, fun he => ?_⟩
    exact h'.1.add_ne_zero h.1 (sub_ne_zero.mpr h'.2) (by rw [he]; abel)⟩
  have : Std.Irrefl above := ⟨fun k h => h.2 rfl⟩
  obtain ⟨⟨k, hk, hck⟩, -, hmax⟩ := (Finite.wellFounded_of_trans_of_irrefl above).has_min
    Set.univ ⟨⟨k₀, hk₀, hne⟩, trivial⟩
  have h := congrArg (fun x => (φ x).coeff (top k)) hc
  simp only [map_sum, map_zsmul, hφ, map_zero, AddMonoidAlgebra.coeff_sum,
    AddMonoidAlgebra.coeff_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
    AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h
  rw [Finset.sum_eq_single k, (htop k).1, mul_one] at h
  · exact hck h
  · intro l hl hlk
    by_contra hl0
    obtain ⟨y, hy, hx⟩ := (htop l).2 _ (right_ne_zero_of_mul hl0)
    refine hmax ⟨l, hl, left_ne_zero_of_mul hl0⟩ trivial
      ⟨?_, fun he => hlk (htopinj he).symm⟩
    show RightNegative q (top k - top l)
    rw [show top k - top l = y from sub_eq_iff_eq_add'.mpr hx]
    exact rightNegative_of_mem_lowerCone hC hq hy
  · exact fun h => absurd hk h

end QuantumGroup.QuantumAffine
