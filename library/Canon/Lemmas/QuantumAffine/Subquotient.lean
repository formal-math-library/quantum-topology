import Canon.Lemmas.QuantumAffine.Action
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Stable subspaces and the additivity of eigenspace dimensions

A stable subspace and its quotient carry actions, and the dimension of each joint generalised
eigenspace of the Cartan modes is additive over the two.
-/

open Module

namespace QuantumAffine

variable {K I V : Type*} [Field K] [AddCommGroup V] [Module K V]

namespace LoopAction

variable {C : I → I → ℤ} {d : I → ℕ} {q : Kˣ} (A : LoopAction C d q V)

/-- A subspace stable under all the operators. -/
structure IsStable (N : Submodule K V) : Prop where
  /-- Stable under the raising modes. -/
  xPlus : ∀ i n, N ≤ N.comap (A.xPlus i n)
  /-- Stable under the lowering modes. -/
  xMinus : ∀ i n, N ≤ N.comap (A.xMinus i n)
  /-- Stable under the Cartan modes. -/
  cartan : ∀ x, N ≤ N.comap (A.cartan x)

variable {A} {N : Submodule K V}

/-- The whole space is stable. -/
theorem isStable_top : A.IsStable (⊤ : Submodule K V) :=
  ⟨fun _ _ => le_top, fun _ _ => le_top, fun _ => le_top⟩

/-- The action on a stable subspace. -/
def restrict (hN : A.IsStable N) : LoopAction C d q N where
  xPlus i n := (A.xPlus i n).restrict (hN.xPlus i n)
  xMinus i n := (A.xMinus i n).restrict (hN.xMinus i n)
  cartan x := (A.cartan x).restrict (hN.cartan x)
  cartan_comm x y := LinearMap.ext fun w => Subtype.ext
    (LinearMap.congr_fun (A.cartan_comm x y).eq (w : V))
  cartan_zero_mul j := LinearMap.ext fun w => Subtype.ext
    (LinearMap.congr_fun (A.cartan_zero_mul j) (w : V))
  lowering_exchange i :=
    ⟨fun j n => LinearMap.ext fun w => Subtype.ext
        (LinearMap.congr_fun ((A.lowering_exchange i).zero j n) (w : V)),
      fun j m n => LinearMap.ext fun w => Subtype.ext
        (LinearMap.congr_fun ((A.lowering_exchange i).plus j m n) (w : V)),
      fun j m n => LinearMap.ext fun w => Subtype.ext
        (LinearMap.congr_fun ((A.lowering_exchange i).minus j m n) (w : V))⟩
  raising_exchange i :=
    ⟨fun j n => LinearMap.ext fun w => Subtype.ext
        (LinearMap.congr_fun ((A.raising_exchange i).zero j n) (w : V)),
      fun j m n => LinearMap.ext fun w => Subtype.ext
        (LinearMap.congr_fun ((A.raising_exchange i).plus j m n) (w : V)),
      fun j m n => LinearMap.ext fun w => Subtype.ext
        (LinearMap.congr_fun ((A.raising_exchange i).minus j m n) (w : V))⟩
  commutator_ne i j n m h := LinearMap.ext fun w => Subtype.ext
    (LinearMap.congr_fun (A.commutator_ne i j n m h).eq (w : V))
  commutator i := (A.commutator i).imp
    (fun h n => ⟨LinearMap.ext fun w => Subtype.ext (LinearMap.congr_fun (h n).1 (w : V)),
      LinearMap.ext fun w => Subtype.ext (LinearMap.congr_fun (h n).2 (w : V))⟩)
    fun h n m => LinearMap.ext fun w => Subtype.ext <| by
      have h1 := LinearMap.congr_fun (h n m) (w : V)
      simp only [cartanDifference] at h1 ⊢
      split_ifs at h1 ⊢ <;> exact h1

/-- The action on the quotient by a stable subspace. -/
def quotient (hN : A.IsStable N) : LoopAction C d q (V ⧸ N) where
  xPlus i n := N.mapQ N (A.xPlus i n) (hN.xPlus i n)
  xMinus i n := N.mapQ N (A.xMinus i n) (hN.xMinus i n)
  cartan x := N.mapQ N (A.cartan x) (hN.cartan x)
  cartan_comm x y := Submodule.linearMap_qext N <| LinearMap.ext fun w =>
    congrArg N.mkQ (LinearMap.congr_fun (A.cartan_comm x y).eq w)
  cartan_zero_mul j := Submodule.linearMap_qext N <| LinearMap.ext fun w =>
    congrArg N.mkQ (LinearMap.congr_fun (A.cartan_zero_mul j) w)
  lowering_exchange i :=
    ⟨fun j n => Submodule.linearMap_qext N <| LinearMap.ext fun w =>
        congrArg N.mkQ (LinearMap.congr_fun ((A.lowering_exchange i).zero j n) w),
      fun j m n => Submodule.linearMap_qext N <| LinearMap.ext fun w =>
        congrArg N.mkQ (LinearMap.congr_fun ((A.lowering_exchange i).plus j m n) w),
      fun j m n => Submodule.linearMap_qext N <| LinearMap.ext fun w =>
        congrArg N.mkQ (LinearMap.congr_fun ((A.lowering_exchange i).minus j m n) w)⟩
  raising_exchange i :=
    ⟨fun j n => Submodule.linearMap_qext N <| LinearMap.ext fun w =>
        congrArg N.mkQ (LinearMap.congr_fun ((A.raising_exchange i).zero j n) w),
      fun j m n => Submodule.linearMap_qext N <| LinearMap.ext fun w =>
        congrArg N.mkQ (LinearMap.congr_fun ((A.raising_exchange i).plus j m n) w),
      fun j m n => Submodule.linearMap_qext N <| LinearMap.ext fun w =>
        congrArg N.mkQ (LinearMap.congr_fun ((A.raising_exchange i).minus j m n) w)⟩
  commutator_ne i j n m h := Submodule.linearMap_qext N <| LinearMap.ext fun w =>
    congrArg N.mkQ (LinearMap.congr_fun (A.commutator_ne i j n m h).eq w)
  commutator i := (A.commutator i).imp
    (fun h n => ⟨Submodule.linearMap_qext N <| LinearMap.ext fun w =>
        congrArg N.mkQ (LinearMap.congr_fun (h n).1 w),
      Submodule.linearMap_qext N <| LinearMap.ext fun w =>
        congrArg N.mkQ (LinearMap.congr_fun (h n).2 w)⟩)
    fun h n m => Submodule.linearMap_qext N <| LinearMap.ext fun w => by
      have h1 := congrArg N.mkQ (LinearMap.congr_fun (h n m) w)
      simp only [cartanDifference] at h1 ⊢
      split_ifs at h1 ⊢ <;> exact h1

/-- The eigenspaces of a stable subspace are those of the whole space cut down to it. -/
theorem mem_lSpace_restrict (hN : A.IsStable N) (p : CartanIndex I → K) (w : N) :
    w ∈ (restrict hN).lSpace p ↔ (w : V) ∈ A.lSpace p := by
  have hpow : ∀ (x : CartanIndex I) (k : ℕ) (u : N),
      ((((restrict hN).cartan x - p x • 1) ^ k) u : V) = ((A.cartan x - p x • 1) ^ k) u := by
    intro x k
    induction k with
    | zero => intro u; rfl
    | succ k ih =>
      intro u
      rw [pow_succ, Module.End.mul_apply, pow_succ, Module.End.mul_apply, ih]
      rfl
  simp only [lSpace, Submodule.mem_iInf, End.mem_maxGenEigenspace, ← Subtype.val_inj,
    ZeroMemClass.coe_zero, hpow]

/-- The quotient map sends an eigenspace into the eigenspace of the same eigenvalues. -/
theorem map_lSpace_le (hN : A.IsStable N) (p : CartanIndex I → K) :
    (A.lSpace p).map N.mkQ ≤ (quotient hN).lSpace p := by
  rintro _ ⟨u, hu, rfl⟩
  simp only [lSpace, Submodule.mem_iInf, End.mem_maxGenEigenspace, SetLike.mem_coe] at hu ⊢
  intro x
  obtain ⟨k, hk⟩ := hu x
  refine ⟨k, ?_⟩
  have hpow : ∀ (k : ℕ) (u : V), (((quotient hN).cartan x - p x • 1) ^ k) (N.mkQ u) =
      N.mkQ (((A.cartan x - p x • 1) ^ k) u) := by
    intro k
    induction k with
    | zero => intro u; rfl
    | succ k ih =>
      intro u
      rw [pow_succ, Module.End.mul_apply, pow_succ, Module.End.mul_apply, ← ih]
      rfl
  rw [hpow, hk, map_zero]

/-- The eigenspaces of the quotient are the images of those of the space. -/
theorem lSpace_quotient [IsAlgClosed K] [FiniteDimensional K V] (hN : A.IsStable N)
    (p : CartanIndex I → K) : (quotient hN).lSpace p = (A.lSpace p).map N.mkQ := by
  refine le_antisymm (fun u hu => ?_) (map_lSpace_le hN p)
  obtain ⟨v, rfl⟩ := N.mkQ_surjective u
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp
    ((A.lSpace_sup_otherSpaces p).symm ▸ Submodule.mem_top : v ∈ A.lSpace p ⊔ A.otherSpaces p)
  have hmap : (A.otherSpaces p).map N.mkQ ≤ (quotient hN).otherSpaces p := by
    rw [otherSpaces, Submodule.map_iSup]
    refine iSup_le fun r => ?_
    rw [Submodule.map_iSup]
    exact iSup_le fun hr => (map_lSpace_le hN r).trans (le_biSup (quotient hN).lSpace hr)
  have ha' := map_lSpace_le hN p ⟨a, ha, rfl⟩
  rw [map_add] at hu ⊢
  rw [(Submodule.disjoint_def.mp ((quotient hN).iSupIndep_lSpace p)) (N.mkQ b)
    ((Submodule.add_mem_iff_right _ ha').mp hu) (hmap ⟨b, hb, rfl⟩), add_zero]
  exact ⟨a, ha, rfl⟩

/-- Dimensions of eigenspaces are additive over a stable subspace and its quotient. -/
theorem finrank_lSpace_add [IsAlgClosed K] [FiniteDimensional K V] (hN : A.IsStable N)
    (p : CartanIndex I → K) :
    finrank K (A.lSpace p) =
      finrank K ((restrict hN).lSpace p) + finrank K ((quotient hN).lSpace p) := by
  rw [← LinearMap.finrank_range_add_finrank_ker (N.mkQ ∘ₗ (A.lSpace p).subtype), add_comm]
  congr 1
  · rw [LinearMap.ker_comp, Submodule.ker_mkQ]
    have h : ((restrict hN).lSpace p).map N.subtype =
        (N.comap (A.lSpace p).subtype).map (A.lSpace p).subtype := by
      ext u
      simp only [Submodule.mem_map, mem_lSpace_restrict, Submodule.coe_subtype,
        Submodule.mem_comap]
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨⟨w, hw⟩, w.2, rfl⟩
      · rintro ⟨w, hw, rfl⟩
        exact ⟨⟨w, hw⟩, w.2, rfl⟩
    have h1 := Submodule.finrank_map_subtype_eq N ((restrict hN).lSpace p)
    have h2 := Submodule.finrank_map_subtype_eq (A.lSpace p) (N.comap (A.lSpace p).subtype)
    rw [← h1, h, h2]
  · rw [LinearMap.range_comp, Submodule.range_subtype, lSpace_quotient hN p]

end LoopAction

end QuantumAffine
