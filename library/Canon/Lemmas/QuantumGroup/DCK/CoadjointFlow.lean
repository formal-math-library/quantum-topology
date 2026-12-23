/-
The flows of the quantum coadjoint action.
-/
import Canon.Lemmas.QuantumGroup.DCK.BracketClosure
import Canon.Lemmas.QuantumGroup.DCK.CentralLCenter
import Canon.Lemmas.QuantumGroup.DCK.DividedPower
import Canon.Lemmas.QuantumGroup.DCK.Triangular

/-!
# The derivations of the quantum coadjoint action

The derivations `e_i` and `f_i` of `U_ε` preserve `Z₀`, are there the brackets with multiples of
`E_i ^ l` and `F_i ^ l`, and generate `U_ε` by triangular steps.

## Main definitions

* `Uq.powerLift`: the lifts `E_i ^ l`, `F_i ^ l` in the local form.
* `Uq.centralPowerLift`: their classes as elements of `Z₀` inside the centre.

## Main results

* `Uq.exists_coadjointDerivation`: the derivation, its restriction and the generation.
-/

noncomputable section

namespace QuantumGroup

namespace Uq

/-- The powers `E_i ^ l` and `F_i ^ l` in the form over the functions regular at `ζ`. -/
def powerLift {I : Type*} {k : Type*} [Field k] (C : CartanDatum I) (ζ : kˣ) (l : ℕ)
    (j : I ⊕ I) : dckLocalForm k C ζ :=
  Sum.elim (fun i => localE C ζ i ^ l) (fun i => localF C ζ i ^ l) j

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {l : ℕ} {ε : ℂˣ}
  (hC : C.IsFiniteType) (hl : 1 < l) (hodd : Odd l) (hd : ∀ i, l.Coprime (C.d i))
  (hε : IsPrimitiveRoot (ε : ℂ) l) {w : List I} (hw : C.IsLongestWord w)
include hC hl hodd hd hε

include hw in
/-- The classes of the `E_i ^ l` and `F_i ^ l` lie in `Z₀`. -/
theorem powerLift_mem_lCenter (j : I ⊕ I) :
    dckLocalMk ℂ C ε (powerLift C ε l j) ∈ deConciniKacSpecialization.lCenter ℂ C ε w l := by
  rcases j with i | i
  · rw [powerLift, Sum.elim_inl, map_pow, dckLocalMk_localE]
    exact (generator_pow_mem_lCenter hC hl hodd hd hε hw i).1
  · rw [powerLift, Sum.elim_inr, map_pow, dckLocalMk_localF]
    exact (generator_pow_mem_lCenter hC hl hodd hd hε hw i).2

include hw in
/-- The classes of the `E_i ^ l` and `F_i ^ l` are central. -/
theorem powerLift_mem_center (j : I ⊕ I) :
    dckLocalMk ℂ C ε (powerLift C ε l j) ∈ Subalgebra.center ℂ
      (deConciniKacSpecialization ℂ C ε) :=
  lCenter_le_center hC hl hodd hd hε w (powerLift_mem_lCenter hC hl hodd hd hε hw j)

/-- The classes of the `E_i ^ l` and `F_i ^ l` as elements of `Z₀` inside the centre. -/
def centralPowerLift (hw : C.IsLongestWord w) (j : I ⊕ I) :
    deConciniKacSpecialization.centralLCenter ℂ C ε w l hC hl hodd hε (Or.inl hd) :=
  ⟨⟨_, powerLift_mem_center hC hl hodd hd hε hw j⟩,
    mem_centralLCenter.2 (powerLift_mem_lCenter hC hl hodd hd hε hw j)⟩

include hw in
/-- The derivation `e_i` or `f_i`, its restriction to `Z₀`, and the triangular step that generates
`U_ε`. -/
theorem exists_coadjointDerivation (j : I ⊕ I) :
    ∃ (c : ℂ) (D : deConciniKacSpecialization ℂ C ε →ₗ[ℂ]
        deConciniKacSpecialization ℂ C ε)
      (δ : deConciniKacSpecialization.centralLCenter ℂ C ε w l hC hl hodd hε (Or.inl hd) →ₗ[ℂ]
        deConciniKacSpecialization.centralLCenter ℂ C ε w l hC hl hodd hε (Or.inl hd)),
      c ≠ 0 ∧
      (∀ x y, Sum.elim
          (fun i => deConciniKacSpecialization.IsDividedPowerCommutatorE ℂ
            C ε i l)
          (fun i => deConciniKacSpecialization.IsDividedPowerCommutatorF ℂ
            C ε i l) j x y ↔ y = D x) ∧
      (∀ x y, D (x * y) = D x * y + x * D y) ∧
      (∀ g, D (algebraMap (deConciniKacSpecialization.centralLCenter ℂ C ε w l hC hl hodd hε (Or.inl hd)) _ g) =
        algebraMap (deConciniKacSpecialization.centralLCenter ℂ C ε w l hC hl hodd hε (Or.inl hd))
          (deConciniKacSpecialization ℂ C ε) (δ g)) ∧
      (∀ g h : deConciniKacSpecialization.centralLCenter ℂ C ε w l hC hl hodd hε (Or.inl hd),
        deConciniKacSpecialization.IsBracket ℂ (RootDatum.rootLattice C) ε
          (dckLocalMk ℂ C ε (powerLift C ε l j)) g.1.1 h.1.1 → δ g = c • h) ∧
      ∀ S : Subalgebra ℂ (deConciniKacSpecialization ℂ C ε),
        (∀ (h : deConciniKacSpecialization.centralLCenter ℂ C ε w l hC hl hodd hε (Or.inl hd))
          (x : deConciniKacSpecialization ℂ C ε),
          D h.1.1 = 0 → D x - h.1.1 * x ∈ S → x ∈ S) → S = ⊤ := by
  have hX := powerLift_mem_center hC hl hodd hd hε hw j
  have hXZ := powerLift_mem_lCenter hC hl hodd hd hε hw j
  obtain ⟨c, hc, hrel⟩ : ∃ c : ℂ, c ≠ 0 ∧ ∀ x y, Sum.elim
      (fun i => deConciniKacSpecialization.IsDividedPowerCommutatorE ℂ
        C ε i l)
      (fun i => deConciniKacSpecialization.IsDividedPowerCommutatorF ℂ
        C ε i l) j x y ↔
        y = c • dckAd (powerLift C ε l j) hX x := by
    rcases j with i | i
    · obtain ⟨_, _, c, hc, h, -⟩ := exists_isDividedPowerCommutator_iff hC hl hodd hd hε i
      exact ⟨c, hc, h⟩
    · obtain ⟨_, _, c, hc, -, h⟩ := exists_isDividedPowerCommutator_iff hC hl hodd hd hε i
      exact ⟨c, hc, h⟩
  have hpres : ∀ g : deConciniKacSpecialization.centralLCenter ℂ C ε w l hC hl hodd hε (Or.inl hd),
      c • dckAd (powerLift C ε l j) hX g.1.1 ∈
        deConciniKacSpecialization.lCenter ℂ C ε w l := fun g => by
    refine Subalgebra.smul_mem _ ?_ c
    rw [← centreBracket_eq_dckAd hX g.1.2]
    exact centreBracket_mem_lCenter hC hl hodd hd hε hw hXZ (mem_centralLCenter.1 g.2)
  refine ⟨c, c • dckAd (powerLift C ε l j) hX,
    { toFun := fun g => ⟨⟨c • dckAd (powerLift C ε l j) hX g.1.1,
          lCenter_le_center hC hl hodd hd hε w (hpres g)⟩, mem_centralLCenter.2 (hpres g)⟩
      map_add' := fun g h => Subtype.ext (Subtype.ext (by
        simp only [AddMemClass.coe_add, map_add, smul_add]))
      map_smul' := fun r g => Subtype.ext (Subtype.ext (by
        simp only [SetLike.val_smul, map_smul, RingHom.id_apply]
        exact smul_comm c r _)) },
    hc, hrel, fun x y => ?_, fun g => rfl, fun g h hgh => ?_, fun S hS => ?_⟩
  · simp only [LinearMap.smul_apply, dckAd_mul, smul_add, smul_mul_assoc, mul_smul_comm]
  · obtain ⟨y, hy⟩ := dckLocalMk_surjective g.1.1
    rw [← hy, isBracket_iff_dckPoisson (hy ▸ g.1.2) hX, ← dckAd_mk hX, hy] at hgh
    refine Subtype.ext (Subtype.ext ?_)
    change c • dckAd (powerLift C ε l j) hX g.1.1 = c • h.1.1
    rw [hgh]
  · have hDX : dckAd (powerLift C ε l j) hX (dckLocalMk ℂ C ε (powerLift C ε l j)) = 0 := by
      rw [dckAd_mk, ← map_zero (dckLocalMk ℂ C ε)]
      exact dckPoisson_eq (by rw [sub_self, ZeroMemClass.coe_zero, smul_zero])
    have hstep : ∀ (r : ℂ) y, dckAd (powerLift C ε l j) hX y -
        r • (dckLocalMk ℂ C ε (powerLift C ε l j) * y) ∈ S → y ∈ S := by
      intro r y hy
      refine hS ⟨⟨(c * r) • dckLocalMk ℂ C ε (powerLift C ε l j), Subalgebra.smul_mem _ hX _⟩,
        mem_centralLCenter.2 (Subalgebra.smul_mem _ hXZ _)⟩ y ?_ ?_
      · simp only [LinearMap.smul_apply, map_smul, hDX, smul_zero]
      · have := S.smul_mem hy c
        rwa [smul_sub, smul_smul, ← smul_mul_assoc] at this
    rcases j with i | i
    · refine eq_top_of_step_E hC hl hodd hd hε i hX S fun r y hy => hstep r y ?_
      have e : dckLocalMk ℂ C ε (powerLift C ε l (Sum.inl i)) =
          deConciniKacSpecialization.E ℂ C ε i ^ l := by
        simp [powerLift, map_pow, dckLocalMk_localE]
      rw [e]
      exact hy
    · refine eq_top_of_step_F hC hl hodd hd hε i hX S fun r y hy => hstep r y ?_
      have e : dckLocalMk ℂ C ε (powerLift C ε l (Sum.inr i)) =
          deConciniKacSpecialization.F ℂ C ε i ^ l := by
        simp [powerLift, map_pow, dckLocalMk_localF]
      rw [e]
      exact hy

end Uq

end QuantumGroup

end
