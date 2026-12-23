/-
Weights, nilpotence and generation for the objects of `O_int`.
-/
import Canon.QuantumGroup.IntegrableRep
import Canon.Lemmas.QuantumGroup.HighestWeight.Classification
import Canon.Lemmas.QuantumGroup.HighestWeight.WeightSpaces
import Canon.Lemmas.QuantumGroup.QuantumWeyl.SemisimpleDescent
import Canon.Lemmas.QuantumGroup.QuantumWeyl.WeightModule

/-!
# Weights and nilpotence in `O_int`

The objects of `O_int` have finitely many weights, so these are bounded above and the weight
spaces are finite-dimensional, and all `E i` and `F i` act nilpotently.

## Main results

* `QuantumGroup.OIntRep.finite_setOf_weightPiece_ne_bot`: an object has finitely many weights.
* `QuantumGroup.OIntRep.finite_weightSpace`, `QuantumGroup.OIntRep.exists_bound`,
  `QuantumGroup.OIntRep.nilpotent_E`, `QuantumGroup.OIntRep.nilpotent_F`: finite-dimensional
  weight spaces, bounded weights and local nilpotence.
* `QuantumGroup.OIntRep.weightSpace_tensor_le`: the weight spaces of a tensor product.
* `QuantumGroup.OIntRep.eq_top_of_highest_mem`: a subspace that contains the highest weight
  vectors and is stable under the `F i` is the whole space.
-/

universe u

namespace QuantumGroup.OIntRep

variable {I : Type*} [Fintype I] {C : CartanDatum I} {k : Type u} [Field k] {q : kˣ}
  [hfin : Fact C.IsFiniteType] [hq : Fact (∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)]

/-- An object of `O_int` has finitely many weights. -/
theorem finite_setOf_weightPiece_ne_bot (M : OIntRep C q) :
    {x | M.weightPiece x ≠ ⊥}.Finite := by
  have : FiniteDimensional k (RepModule M.ρ) := M.finiteDimensional
  exact WellFoundedGT.finite_ne_bot_of_iSupIndep
    ((iSupIndep_weightSpace (q := q) (R := RootDatum.rootLattice C) (V := RepModule M.ρ)
      hq.out).comp (CartanDatum.weight_injective C))

/-- The weight spaces of an object of `O_int` are finite-dimensional. -/
theorem finite_weightSpace (M : OIntRep C q) (x : I → ℤ) :
    FiniteDimensional k
      (weightSpace q (RootDatum.rootLattice C) (RepModule M.ρ) (C.weight x)) :=
  have : FiniteDimensional k (RepModule M.ρ) := M.finiteDimensional
  inferInstance

/-- The weights of an object of `O_int` lie in finitely many sets `y - Q⁺`. -/
theorem exists_bound (M : OIntRep C q) : ∃ T : Finset (I → ℤ), ∀ x : I → ℤ,
    weightSpace q (RootDatum.rootLattice C) (RepModule M.ρ) (C.weight x) ≠ ⊥ →
      ∃ y ∈ T, ∃ β : I → ℕ, x = y - C.toWeight fun i => (β i : ℤ) :=
  ⟨(finite_setOf_weightPiece_ne_bot M).toFinset, fun x hx =>
    ⟨x, (finite_setOf_weightPiece_ne_bot M).mem_toFinset.2 hx, 0, by
      funext j; simp [CartanDatum.toWeight]⟩⟩

/-- Each `E i` acts locally nilpotently on an object of `O_int`. -/
theorem nilpotent_E (M : OIntRep C q) (i : I) (v : M.V) :
    ∃ n : ℕ, (M.ρ (Uq.E k q (RootDatum.rootLattice C) i) ^ n) v = 0 := by
  have : FiniteDimensional k (RepModule M.ρ) := M.finiteDimensional
  obtain ⟨n, hn⟩ :=
    Uq.exists_E_pow_smul_eq_zero_of_finiteDimensional (C := C) (M := RepModule M.ρ) hq.out i
        (RepModule.of M.ρ v)
  exact ⟨n, by rw [RepModule.smul_def, map_pow] at hn; exact hn⟩

/-- Each `F i` acts locally nilpotently on an object of `O_int`. -/
theorem nilpotent_F (M : OIntRep C q) (i : I) (v : M.V) :
    ∃ n : ℕ, (M.ρ (Uq.F k q (RootDatum.rootLattice C) i) ^ n) v = 0 := by
  have : FiniteDimensional k (RepModule M.ρ) := M.finiteDimensional
  obtain ⟨n, hn⟩ :=
    Uq.exists_F_pow_smul_eq_zero_of_finiteDimensional (C := C) (M := RepModule M.ρ) hq.out i
        (RepModule.of M.ρ v)
  exact ⟨n, by rw [RepModule.smul_def, map_pow] at hn; exact hn⟩

/-- `E i` acts locally nilpotently on an object of `O_int`. -/
theorem nilE_eq_top (M : OIntRep C q) (i : I) :
    Uq.nilE q (RootDatum.rootLattice C) (RepModule M.ρ) i = ⊤ :=
  eq_top_iff.2 fun v _ => by
    obtain ⟨n, hn⟩ := M.nilpotent_E i v
    exact ⟨n, by rw [RepModule.smul_def, map_pow]; exact hn⟩

/-- `F i` acts locally nilpotently on an object of `O_int`. -/
theorem nilF_eq_top (M : OIntRep C q) (i : I) :
    Uq.nilF q (RootDatum.rootLattice C) (RepModule M.ρ) i = ⊤ :=
  eq_top_iff.2 fun v _ => by
    obtain ⟨n, hn⟩ := M.nilpotent_F i v
    exact ⟨n, by rw [RepModule.smul_def, map_pow]; exact hn⟩

/-- An object of `O_int` is of type `1`. -/
theorem isTypeOne (M : OIntRep C q) :
    IsTypeOne q (RootDatum.rootLattice C) (RepModule M.ρ) := by
  rw [isTypeOne_iff_iSup, eq_top_iff, ← M.iSup_weightSpace]
  exact iSup_le fun x => le_iSup₂_of_le (C.weight x)
    (fun i => ⟨x i, LatticeDatum.weight_rootLattice_root C x i⟩) le_rfl

/-- **Highest induction**: a subspace of an object of `O_int` that contains the highest weight
vectors and is stable under all `F i` is the whole space. -/
theorem eq_top_of_highest_mem (h2 : (2 : k) ≠ 0) (hC : C.IsFiniteType) (M : OIntRep C q)
    {S : Submodule k M.V}
    (hS : ∀ x, ∀ v ∈ M.weightPiece x,
      (∀ i, M.ρ (Uq.E k q (RootDatum.rootLattice C) i) v = 0) → v ∈ S)
    (hF : ∀ i, ∀ v ∈ S, M.ρ (Uq.F k q (RootDatum.rootLattice C) i) v ∈ S) : S = ⊤ := by
  classical
  have : FiniteDimensional k (RepModule M.ρ) := M.finiteDimensional
  have hss : IsSemisimpleModule (Uq k q (RootDatum.rootLattice C)) (RepModule M.ρ) :=
    Uq.isSemisimpleModule_of_two_ne_zero h2 hC hq.out (addSubgroup_closure_range_single_one I)
  -- the vectors whose whole orbit lies in `S`
  let S' : Submodule (Uq k q (RootDatum.rootLattice C)) (RepModule M.ρ) :=
    { carrier := {m | ∀ u : Uq k q (RootDatum.rootLattice C), (show M.V from u • m) ∈ S}
      add_mem' := fun {a b} ha hb u => by rw [smul_add]; exact S.add_mem (ha u) (hb u)
      zero_mem' := fun u => by rw [smul_zero]; exact S.zero_mem
      smul_mem' := fun c m hm u => by rw [smul_smul]; exact hm _ }
  set G := {v : RepModule M.ρ | ∃ x : I → ℤ,
    v ∈ weightSpace q (RootDatum.rootLattice C) (RepModule M.ρ) (C.weight x) ∧
      ∀ i, Uq.E k q (RootDatum.rootLattice C) i • v = 0}
  have hG : Submodule.span _ G ≤ S' := by
    rw [Submodule.span_le]
    rintro v ⟨x, hv, hE⟩ u
    have hw := Uq.span_singleton_le_span_prod_F hv hE
      (Submodule.smul_mem (Submodule.span (Uq k q (RootDatum.rootLattice C)) {v}) u
        (Submodule.mem_span_singleton_self v))
    refine (Submodule.span_le (p := (show Submodule k (RepModule M.ρ) from S))).2 ?_ hw
    rintro _ ⟨w, rfl⟩
    induction w with
    | nil =>
      simp only [List.map_nil, List.prod_nil, one_smul]
      exact hS x v hv hE
    | cons j w ih =>
      simp only [List.map_cons, List.prod_cons, mul_smul]
      exact hF j _ ih
  obtain ⟨P, hP⟩ := exists_isCompl (Submodule.span (Uq k q (RootDatum.rootLattice C)) G)
  have hbot : P = ⊥ := by
    by_contra hne
    have : Nontrivial P := Submodule.nontrivial_iff_ne_bot.2 hne
    have : FiniteDimensional k P :=
      inferInstanceAs (FiniteDimensional k (P.restrictScalars k))
    obtain ⟨x, v, -, hv0, hv, hE⟩ := exists_isHighestWeightVector_of_isTypeOne (V := P) hC hq.out
      ((isTypeOne M).submodule hq.out P)
    refine hv0 (Subtype.ext (Submodule.disjoint_def.1 hP.disjoint _
      (Submodule.subset_span ⟨x, (mem_weightSpace_submodule P v).1 hv, fun i => ?_⟩) v.2))
    rw [← Submodule.coe_smul, hE i, Submodule.coe_zero]
  rw [hbot] at hP
  refine eq_top_iff.2 fun v _ => ?_
  have hv : RepModule.of M.ρ v ∈ Submodule.span (Uq k q (RootDatum.rootLattice C)) G := by
    rw [eq_top_of_isCompl_bot hP]
    exact Submodule.mem_top
  have h := hG hv 1
  rw [one_smul] at h
  exact h

open scoped TensorProduct in
/-- A vector of weight `z` in a tensor product lies in the span of the tensors of weight vectors
whose weights add up to `z`. -/
theorem weightSpace_tensor_le [DecidableEq I] (M N : OIntRep C q) (z : I → ℤ) :
    weightSpace q (RootDatum.rootLattice C) (RepModule (tensorRho M.ρ N.ρ)) (C.weight z) ≤
      ⨆ (p : (I → ℤ) × (I → ℤ)) (_ : p.1 + p.2 = z),
        Submodule.map₂ (TensorProduct.mk k M.V N.V) (M.weightPiece p.1) (N.weightPiece p.2) := by
  set S := fun p : (I → ℤ) × (I → ℤ) =>
    Submodule.map₂ (TensorProduct.mk k M.V N.V) (M.weightPiece p.1) (N.weightPiece p.2) with hS
  set P := fun x : I → ℤ =>
    weightSpace q (RootDatum.rootLattice C) (RepModule (tensorRho M.ρ N.ρ)) (C.weight x)
  have hle : ∀ p, S p ≤ P (p.1 + p.2) := fun p =>
    Submodule.map₂_le.2 fun v hv w hw => tmul_mem_weightSpace hv hw
  intro (t : M.V ⊗[k] N.V) ht
  have htop : (⊤ : Submodule k (M.V ⊗[k] N.V)) ≤
      (⨆ (p) (_ : p.1 + p.2 = z), S p) ⊔ ⨆ (p) (_ : p.1 + p.2 ≠ z), S p := by
    have hM : ⨆ x, M.weightPiece x = ⊤ := M.iSup_weightSpace
    have hN : ⨆ y, N.weightPiece y = ⊤ := N.iSup_weightSpace
    rw [← TensorProduct.map₂_mk_top_top_eq_top, ← hM, ← hN, Submodule.map₂_iSup_left]
    refine iSup_le fun x => ?_
    rw [Submodule.map₂_iSup_right]
    refine iSup_le fun y => ?_
    rcases eq_or_ne (x + y) z with h | h
    · exact le_sup_of_le_left (le_iSup₂_of_le (x, y) h le_rfl)
    · exact le_sup_of_le_right (le_iSup₂_of_le (x, y) h le_rfl)
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (htop (Submodule.mem_top (x := t)))
  have haz : a ∈ P z := (iSup₂_le fun p hp => hp ▸ hle p :
    (⨆ (p) (_ : p.1 + p.2 = z), S p) ≤ P z) ha
  have hbne : b ∈ ⨆ (x) (_ : x ≠ z), P x := (iSup₂_le fun p hp =>
    le_iSup₂_of_le (p.1 + p.2) hp (hle p) :
    (⨆ (p) (_ : p.1 + p.2 ≠ z), S p) ≤ ⨆ (x) (_ : x ≠ z), P x) hb
  have hbz : b ∈ P z := by
    have : b = t - a := by rw [← hab, add_sub_cancel_left]
    exact this ▸ sub_mem ht haz
  have hb0 : b = 0 := Submodule.disjoint_def.1
    ((iSupIndep_weightSpace (q := q) (R := RootDatum.rootLattice C)
      (V := RepModule (tensorRho M.ρ N.ρ)) hq.out).comp (CartanDatum.weight_injective C) z)
      b hbz hbne
  rw [← hab, hb0, add_zero]
  exact ha

end QuantumGroup.OIntRep
