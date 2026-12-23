import Canon.Lemmas.BandInsulator.LowValues

/-!
# Superconducting chains

On the line the phases of insulators in class D are two signs: the parity at a momentum, and the
invariant of the Majorana chain, which tells the two components of the real invertible masses apart.

## Main results

* `Supplements.topologicalPhases_D_line`
-/

noncomputable section

open KTheory FreeFermion AltlandZirnbauer LatticeSymmetry

-- the degrees are read in `ZMod n` as a commutative ring, also when `n` is prime
attribute [local instance 2000] ZMod.commRing CommRing.toRing CommSemiring.toSemiring
  CommRing.toCommSemiring

namespace Supplements

/-- **Class D on the line**: the invariant of the Majorana chain and the parity at a momentum. -/
theorem topologicalPhases_D_line (σ : LatticeSymmetry 1) (h : σ.IsProductWithClass (.real .D)) :
    Nonempty (TopologicalPhases σ ≃+ ZMod 2 × ZMod 2) := by
  obtain ⟨Φ, -⟩ := TopologicalPhases.exists_addEquiv_karoubiK (σ := σ)
  obtain ⟨-, ⟨b⟩, -⟩ := karoubiK_classGroups_real h (s := 2) rfl
  let G := fun j : Fin 2 => higherKR ((2 : ZMod 8) - ((j : ℕ) : ZMod 8)).val RealSpace.point ∅
    (Set.mapsTo_empty _ _)
  obtain ⟨e₀⟩ : Nonempty (G 0 ≃+ ZMod 2) :=
    (nonempty_higherKR_point _).elim fun e =>
      ((pointPhases_realClass _).2.1 (Or.inr rfl)).map e.trans
  obtain ⟨e₁⟩ : Nonempty (G 1 ≃+ ZMod 2) :=
    (nonempty_higherKR_point _).elim fun e =>
      ((pointPhases_realClass _).2.1 (Or.inl rfl)).map e.trans
  refine ⟨(Φ.trans b).trans (AddEquiv.ofBijective (AddMonoidHom.mk'
    (fun f : (j : Fin 2) → Fin (Nat.choose 1 j) → G j =>
      (e₁ (f 1 ⟨0, Nat.one_pos⟩), e₀ (f 0 ⟨0, Nat.one_pos⟩)))
    fun f g => Prod.ext (map_add e₁ _ _) (map_add e₀ _ _)) ⟨fun f g hfg => ?_, fun p => ?_⟩)⟩
  · obtain ⟨h₁, h₀⟩ := Prod.ext_iff.1 hfg
    funext j k
    fin_cases j
    · obtain rfl : k = ⟨0, Nat.one_pos⟩ := Fin.fin_one_eq_zero _
      exact e₀.injective h₀
    · obtain rfl : k = ⟨0, Nat.one_pos⟩ := Fin.fin_one_eq_zero _
      exact e₁.injective h₁
  · exact ⟨Fin.cons (fun _ => e₀.symm p.2) (Fin.cons (fun _ => e₁.symm p.1) fun j => j.elim0),
      Prod.ext (e₁.apply_symm_apply _) (e₀.apply_symm_apply _)⟩

end Supplements

end
