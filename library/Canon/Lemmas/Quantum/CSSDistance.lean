/-
The distance of a CSS code is the least weight of an undetected error.
-/
import Canon.Lemmas.Checks.Quantum.ClassicalCodePair
import Canon.Lemmas.Checks.Quantum.StabilizerCode
import Canon.Lemmas.Checks.Quantum.StabilizerGroundSpace

/-!
# The distance of a CSS code

The distance of a CSS code is defined by binary vectors.  It is the distance of the stabilizer code
of the checks, so the least weight of an error that no check detects: of a Pauli operator that maps
the ground space of the code Hamiltonian to itself and is no scalar there.

## Main results

* `Quantum.CSSCode.stabilizerDistance_checkGroup`: the distance of the group of the checks.
* `Quantum.CSSCode.isLeast_distance`: undetected errors.
-/

open Module Set

namespace Quantum.CSSCode

variable {n mX mZ : ℕ} (C : CSSCode n mX mZ)

/-- The flips and the signs of the checks. -/
def checkBits : Fin mX ⊕ Fin mZ → Fin n → ZMod 2 × ZMod 2 :=
  Sum.elim (fun a i => (C.HX a i, 0)) fun b i => (0, C.HZ b i)

/-- The sums of the flips and the signs of the checks. -/
theorem mem_span_checkBits (w : Fin n → ZMod 2 × ZMod 2) :
    w ∈ Submodule.span (ZMod 2) (range C.checkBits) ↔
      (fun i => (w i).1) ∈ Submodule.span (ZMod 2) (range C.HX.row) ∧
        (fun i => (w i).2) ∈ Submodule.span (ZMod 2) (range C.HZ.row) := by
  let f := (LinearMap.fst (ZMod 2) (ZMod 2) (ZMod 2)).compLeft (Fin n)
  let g := (LinearMap.snd (ZMod 2) (ZMod 2) (ZMod 2)).compLeft (Fin n)
  let f' := (LinearMap.inl (ZMod 2) (ZMod 2) (ZMod 2)).compLeft (Fin n)
  let g' := (LinearMap.inr (ZMod 2) (ZMod 2) (ZMod 2)).compLeft (Fin n)
  constructor
  · intro h
    refine (Submodule.span_le (p := (Submodule.span _ (range C.HX.row)).comap f ⊓
      (Submodule.span _ (range C.HZ.row)).comap g)).2 ?_ h
    rintro _ ⟨a | b, rfl⟩
    · exact ⟨Submodule.subset_span ⟨a, rfl⟩, zero_mem (Submodule.span _ _)⟩
    · exact ⟨zero_mem (Submodule.span _ _), Submodule.subset_span ⟨b, rfl⟩⟩
  · rintro ⟨h, h'⟩
    have e : w = f' (fun i => (w i).1) + g' (fun i => (w i).2) :=
      funext fun i => Prod.ext (add_zero _).symm (zero_add _).symm
    rw [e]
    refine add_mem ((Submodule.span_le (p := (Submodule.span _ (range C.checkBits)).comap f')).2 ?_
      h) ((Submodule.span_le (p := (Submodule.span _ (range C.checkBits)).comap g')).2 ?_ h')
    · rintro _ ⟨a, rfl⟩
      exact Submodule.subset_span ⟨.inl a, rfl⟩
    · rintro _ ⟨b, rfl⟩
      exact Submodule.subset_span ⟨.inr b, rfl⟩

/-- The bits of the operators that commute with the checks. -/
theorem mem_orthogonal_checkBits (w : Fin n → ZMod 2 × ZMod 2) :
    w ∈ (SymplecticCode.pairing (Fin n)).orthogonal (Submodule.span (ZMod 2) (range C.checkBits)) ↔
      C.HZ.mulVec (fun i => (w i).1) = 0 ∧ C.HX.mulVec (fun i => (w i).2) = 0 := by
  have h : w ∈ (SymplecticCode.pairing (Fin n)).orthogonal
      (Submodule.span (ZMod 2) (range C.checkBits)) ↔
        ∀ k, SymplecticCode.pairing (Fin n) (C.checkBits k) w = 0 := by
    refine Iff.trans (Submodule.span_le
      (p := LinearMap.ker ((SymplecticCode.pairing (Fin n)).flip w))) ?_
    exact range_subset_iff
  rw [h, Sum.forall, and_comm, funext_iff, funext_iff]
  refine and_congr (forall_congr' fun b => ?_) (forall_congr' fun a => ?_) <;>
    simp [SymplecticCode.pairing_apply, checkBits, Matrix.mulVec, dotProduct]

/-- The group that the operators of the checks generate. -/
noncomputable def checkGroup : Subgroup (unitary (QubitSpace (Fin n) →L[ℂ] QubitSpace (Fin n))) :=
  Subgroup.closure (range fun k => pauliOfBits (C.checkBits k))

theorem checkGroup_le : C.checkGroup ≤ pauliGroup (Fin n) :=
  (Subgroup.closure_le _).2 (range_subset_iff.2 fun _ => pauliOfBits_mem _)

/-- The code space of the checks is the ground space of the code Hamiltonian. -/
theorem mem_codeSpace_checkGroup (ψ : QubitSpace (Fin n)) :
    ψ ∈ stabilizerCodeSpace C.checkGroup ↔ C.hamiltonian ψ = 0 := by
  have h : C.checkGroup = Subgroup.closure
      (range fun k => pauliOfBits (C.checkBits (finSumFinEquiv.symm k))) :=
    congrArg Subgroup.closure (finSumFinEquiv.symm.surjective.range_comp _).symm
  have hX (a : Fin mX) : (pauliOfBits (C.checkBits (.inl a))).1 = pauliXString (C.HX a) :=
    (congrArg (pauliXString (C.HX a) * ·) pauliZString_zero).trans (mul_one _)
  have hZ (b : Fin mZ) : (pauliOfBits (C.checkBits (.inr b))).1 = pauliZString (C.HZ b) :=
    (congrArg (· * pauliZString (C.HZ b)) pauliXString_zero).trans (one_mul _)
  rw [h, Checks.StabilizerGroup.mem_codeSpace_closure_iff]
  refine (finSumFinEquiv.symm.forall_congr_right
    (q := fun k => (pauliOfBits (C.checkBits k)).1 ψ = ψ)).trans (Sum.forall.trans ?_)
  rw [Checks.CSSCode.hamiltonian_apply_eq_zero_iff]
  exact and_congr (forall_congr' fun a => by rw [hX]) (forall_congr' fun b => by rw [hZ])

/-- The operators of the checks generate a stabilizer group. -/
theorem isStabilizerGroup_checkGroup : IsStabilizerGroup C.checkGroup := by
  refine Checks.StabilizerGroup.isStabilizerGroup_iff.2 ⟨C.checkGroup_le, fun h => ?_⟩
  obtain ⟨ψ, h0, hX, hZ⟩ := exists_ne_zero_forall_string_eq_self (fun a => C.HX a)
    (fun b => C.HZ b) fun a b => congrFun (congrFun C.orthogonal a) b
  exact h0 ((Submodule.mem_bot ℂ).1 (h ▸ (C.mem_codeSpace_checkGroup ψ).2
    ((Checks.CSSCode.hamiltonian_apply_eq_zero_iff C ψ).2 ⟨hX, hZ⟩)))

/-- The errors that the checks do not detect, by their flips and signs. -/
theorem isNontrivialLogical_checkGroup_iff
    {P : unitary (QubitSpace (Fin n) →L[ℂ] QubitSpace (Fin n))} (hP : P ∈ pauliGroup (Fin n)) :
    IsNontrivialLogical C.checkGroup P ↔
      (C.HZ.mulVec (fun i => (pauliBits P.1 i).1) = 0 ∧
        C.HX.mulVec (fun i => (pauliBits P.1 i).2) = 0) ∧
      ¬((fun i => (pauliBits P.1 i).1) ∈ Submodule.span (ZMod 2) (range C.HX.row) ∧
        (fun i => (pauliBits P.1 i).2) ∈ Submodule.span (ZMod 2) (range C.HZ.row)) := by
  have h : bitsSubmodule C.checkGroup C.checkGroup_le =
      Submodule.span (ZMod 2) (range C.checkBits) := by
    refine (bitsSubmodule_closure_eq_span _ C.checkGroup_le).trans ?_
    simp only [pauliBits_pauliOfBits]
  rw [isNontrivialLogical_iff_pauliBits C.checkGroup_le hP, h, mem_orthogonal_checkBits,
    mem_span_checkBits]

/-- **The distance of a CSS code** is that of the stabilizer code of its checks. -/
theorem stabilizerDistance_checkGroup : stabilizerDistance C.checkGroup = C.distance := by
  have hw {P : unitary (QubitSpace (Fin n) →L[ℂ] QubitSpace (Fin n))}
      (hP : P ∈ pauliGroup (Fin n)) : weight P.1 = hammingNorm (pauliBits P.1) := by
    rw [weight, support_eq_pauliBits hP, hammingNorm, ← ncard_coe_finset, Finset.coe_filter_univ]
  have hn (f : ZMod 2 →+ ZMod 2 × ZMod 2) (hf : Function.Injective f) (v : Fin n → ZMod 2) :
      hammingNorm (fun i => f (v i)) = hammingNorm v :=
    hammingNorm_comp (fun _ => f) (fun _ => hf) fun _ => map_zero f
  have hm (f : ZMod 2 × ZMod 2 →+ ZMod 2) (w : Fin n → ZMod 2 × ZMod 2) :
      hammingNorm (fun i => f (w i)) ≤ hammingNorm w :=
    hammingNorm_comp_le_hammingNorm (fun _ => f) fun _ => map_zero f
  refine le_antisymm (le_iInf₂ fun v hv => ?_) (le_iInf₂ fun P hP => ?_)
  · have key (w : Fin n → ZMod 2 × ZMod 2) (h : hammingNorm w = hammingNorm v)
        (h' : IsNontrivialLogical C.checkGroup (pauliOfBits w)) :
        stabilizerDistance C.checkGroup ≤ hammingNorm v := by
      refine (iInf₂_le _ h').trans_eq ?_
      rw [hw (pauliOfBits_mem w), pauliBits_pauliOfBits, h]
    rcases hv with ⟨hv, h⟩ | ⟨hv, h⟩
    · refine key (fun i => (v i, 0)) (hn (.inl _ _) (fun a b h => congrArg Prod.fst h) v) ?_
      rw [isNontrivialLogical_checkGroup_iff C (pauliOfBits_mem _), pauliBits_pauliOfBits]
      exact ⟨⟨hv, C.HX.mulVec_zero⟩, fun h' => h h'.1⟩
    · refine key (fun i => (0, v i)) (hn (.inr _ _) (fun a b h => congrArg Prod.snd h) v) ?_
      rw [isNontrivialLogical_checkGroup_iff C (pauliOfBits_mem _), pauliBits_pauliOfBits]
      exact ⟨⟨C.HZ.mulVec_zero, hv⟩, fun h' => h h'.2⟩
  · obtain ⟨⟨hz, hx⟩, h⟩ := (isNontrivialLogical_checkGroup_iff C hP.1).1 hP
    rw [hw hP.1]
    rcases not_and_or.1 h with h | h
    · exact (iInf₂_le _ (.inl ⟨hz, h⟩)).trans (Nat.cast_le.2 (hm (.fst _ _) _))
    · exact (iInf₂_le _ (.inr ⟨hx, h⟩)).trans (Nat.cast_le.2 (hm (.snd _ _) _))

/-- **Undetected errors.**  If a CSS code encodes a qubit, then its distance is the least weight of
a Pauli operator that maps the ground space of the code Hamiltonian to itself and is no scalar
there. -/
theorem isLeast_distance (h : C.distance ≠ ⊤) :
    IsLeast {d : ℕ∞ | ∃ P ∈ pauliGroup (Fin n),
      (∀ ψ, C.hamiltonian ψ = 0 → C.hamiltonian (P.1 ψ) = 0) ∧
      (¬∃ c : ℂ, ∀ ψ, C.hamiltonian ψ = 0 → P.1 ψ = c • ψ) ∧ d = weight P.1} C.distance := by
  have h' : ∃ P, IsNontrivialLogical C.checkGroup P := by
    by_contra! h'
    refine h (C.stabilizerDistance_checkGroup.symm.trans ?_)
    simp [stabilizerDistance, h']
  simpa only [mem_codeSpace_checkGroup, stabilizerDistance_checkGroup] using
    Checks.isLeast_stabilizerDistance C.isStabilizerGroup_checkGroup h'

end Quantum.CSSCode
