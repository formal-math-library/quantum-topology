import Canon.DerivedGeometry.DifferentialOperator
import Canon.Lemmas.SatakeCategory.SmoothDifferentiallySimple

/-!
# Fibres of torsion modules with derivations

Derivations of a domain act on a module. An element that is killed by a function other than zero
vanishes in every fibre: if the function has order `r` at the point, `r` derivations make a unit of
it. So a module with one fibre other than zero lives everywhere.

## Main results

* `exists_smul_mem_smul_top_of_smul_eq_zero`: torsion vanishes in the fibres.
* `DerivedGeometry.exists_smul_mem_smul_top`: modules over the operators of a smooth domain.
* `DerivedGeometry.exists_forall_smul_ne_zero`: a module with a fibre other than zero.
-/

noncomputable section

universe u

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The functions that vanish at a prime together with all derivatives of order less than `r`. -/
private def vanishingIdeal (d : ι → Derivation ℤ R R) (P : Ideal R) : ℕ → Ideal R
  | 0 => ⊤
  | r + 1 =>
    { carrier := {f | f ∈ P ∧ f ∈ vanishingIdeal d P r ∧ ∀ i, d i f ∈ vanishingIdeal d P r}
      zero_mem' := ⟨P.zero_mem, Ideal.zero_mem _, fun i => by simp⟩
      add_mem' := fun ha hb => ⟨P.add_mem ha.1 hb.1, Ideal.add_mem _ ha.2.1 hb.2.1, fun i => by
        rw [map_add]
        exact Ideal.add_mem _ (ha.2.2 i) (hb.2.2 i)⟩
      smul_mem' := fun a f hf => ⟨P.mul_mem_left a hf.1, Ideal.mul_mem_left _ a hf.2.1, fun i => by
        rw [smul_eq_mul, Derivation.leibniz]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ a (hf.2.2 i))
          (Ideal.mul_mem_right _ _ hf.2.1)⟩ }

/-- **Torsion vanishes in the fibres**: derivations act on a module over `R`, and no ideal other
than zero inside the prime `P` is stable under them. An element killed by some `f ≠ 0` is zero in
the fibre at `P`. -/
theorem exists_smul_mem_smul_top_of_smul_eq_zero (d : ι → Derivation ℤ R R) (t : ι → M →+ M)
    (ht : ∀ i (a : R) x, t i (a • x) = a • t i x + d i a • x) {P : Ideal R}
    (hP : ∀ I ≤ P, (∀ i, ∀ a ∈ I, d i a ∈ I) → I = ⊥) {f : R} (hf : f ≠ 0) {x : M}
    (hx : f • x = 0) : ∃ s ∉ P, s • x ∈ P • (⊤ : Submodule R M) := by
  classical
  have key : ∀ r (f : R) (x : M), f ∈ vanishingIdeal d P r → f ∉ vanishingIdeal d P (r + 1) →
      f • x ∈ vanishingIdeal d P (r + 1) • (⊤ : Submodule R M) →
      ∃ s ∉ P, s • x ∈ P • (⊤ : Submodule R M) := by
    intro r
    induction r with
    | zero =>
      exact fun f x _ h1 h2 => ⟨f, fun hf => h1 ⟨hf, trivial, fun i => trivial⟩,
        Submodule.smul_mono_left (fun a (ha : a ∈ vanishingIdeal d P 1) => ha.1) h2⟩
    | succ r ih =>
      intro f x h0 h1 h2
      obtain ⟨i, hi⟩ : ∃ i, d i f ∉ vanishingIdeal d P (r + 1) := by
        by_contra! h
        exact h1 ⟨h0.1, h0, h⟩
      refine ih (d i f) x (h0.2.2 i) hi ?_
      have h3 : ∀ y ∈ vanishingIdeal d P (r + 2) • (⊤ : Submodule R M),
          t i y ∈ vanishingIdeal d P (r + 1) • (⊤ : Submodule R M) := by
        intro y hy
        induction hy using Submodule.smul_induction_on' with
        | smul a ha m _ =>
          rw [ht]
          exact add_mem (Submodule.smul_mem_smul ha.2.1 Submodule.mem_top)
            (Submodule.smul_mem_smul (ha.2.2 i) Submodule.mem_top)
        | add y _ z _ hy hz => exact map_add (t i) y z ▸ add_mem hy hz
      have h4 := h3 _ h2
      rw [ht] at h4
      exact (Submodule.add_mem_iff_right _ (Submodule.smul_mem_smul h0 Submodule.mem_top)).1 h4
  have hr : ∃ r, f ∉ vanishingIdeal d P r := by
    by_contra! h
    have h1 : ⨅ r, vanishingIdeal d P r ≤ P :=
      (iInf_le _ 1).trans fun a (ha : a ∈ vanishingIdeal d P 1) => ha.1
    exact hf ((Submodule.eq_bot_iff _).1 (hP _ h1 fun i a ha => (Submodule.mem_iInf _).2 fun r =>
      ((Submodule.mem_iInf _).1 ha (r + 1)).2.2 i) f ((Submodule.mem_iInf _).2 h))
  have hm := Nat.find_spec hr
  obtain ⟨q, hq⟩ : ∃ q, Nat.find hr = q + 1 :=
    Nat.exists_eq_succ_of_ne_zero fun h => hm (h ▸ trivial)
  rw [hq] at hm
  exact key q f x (not_not.1 (Nat.find_min hr (by omega))) hm (hx ▸ zero_mem _)

namespace DerivedGeometry

variable {k R : Type u} {M : Type*} [Field k] [CharZero k] [CommRing R] [Algebra k R]
  [Algebra.Smooth k R] [IsDomain R] [AddCommGroup M] [Module R M]
  [Module (differentialOperators k R) M]
  (h : ∀ (a : R) (x : M), mulOperator (k := k) a • x = a • x)

include h in
/-- **Torsion of a module over the operators of a smooth domain** vanishes in the fibres. -/
theorem exists_smul_mem_smul_top {P : Ideal R} (hP : P ≠ ⊤) {f : R} (hf : f ≠ 0) {x : M}
    (hx : f • x = 0) : ∃ s ∉ P, s • x ∈ P • (⊤ : Submodule R M) := by
  let op (D : Derivation k R R) : differentialOperators k R := 
    ⟨D, 1, Derivation.isDifferentialOperatorLE_one D⟩
  refine exists_smul_mem_smul_top_of_smul_eq_zero (fun D : Derivation k R R => D.restrictScalars ℤ)
    (fun D => DistribSMul.toAddMonoidHom M (op D)) (fun D a x => ?_) (fun I hI hst => ?_) hf hx
  · have h1 : op D * mulOperator a = mulOperator a * op D + mulOperator (D a) := by
      ext b
      exact (D.leibniz a b).trans (congrArg (a • D b + ·) (mul_comm b (D a)))
    change op D • a • x = a • op D • x + D a • x
    rw [← h, ← h, ← h, ← mul_smul, h1, add_smul, mul_smul]
  · by_contra hne
    exact hP (top_le_iff.1
      ((SatakeCategory.eq_top_of_derivation_mem (k := k) I hne hst).ge.trans hI))

include h in
/-- **A module over the operators of a smooth domain with a fibre other than zero** is not
torsion, so it is not zero at the generic point. -/
theorem exists_forall_smul_ne_zero {P : Ideal R} [P.IsMaximal]
    (hP : P • (⊤ : Submodule R M) ≠ ⊤) : ∃ x : M, ∀ f : R, f ≠ 0 → f • x ≠ 0 := by
  by_contra! hM
  refine hP (eq_top_iff.2 fun x _ => ?_)
  obtain ⟨f, hf, hx⟩ := hM x
  obtain ⟨s, hs, hsx⟩ := exists_smul_mem_smul_top (k := k) h (Ideal.IsMaximal.ne_top ‹_›) hf hx
  obtain ⟨a, b, hb, hab⟩ := Ideal.IsMaximal.exists_inv ‹P.IsMaximal› hs
  rw [← one_smul R x, ← hab, add_smul, mul_smul]
  exact add_mem (Submodule.smul_mem _ a hsx) (Submodule.smul_mem_smul hb Submodule.mem_top)

end DerivedGeometry

end
