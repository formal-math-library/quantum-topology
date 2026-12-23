import Canon.Lemmas.Links3.Proofs.QuantumGroup.VermaModule
import Canon.Lemmas.Links3.QuantumGroup.SingularVector
import Canon.Other.Proofs.Lemmas.QuantumGroup.TypeOne.SimpleModule

/-!
# Singular vectors of Verma modules: two versions that agree

A proof in the library takes the singular vectors `θ_i ^ (l_i + 1)` of the Verma module of weight
`l`, the submodule that they generate and the quotient by it.  Officially they are the vectors
`F_i ^ (⟨λ, α_i^∨⟩ + 1) v_λ` for a dominant weight `λ`.  The isomorphism of the two Verma modules
carries the ones to the others.

## Main results

In the namespace `Published3.Links.SingularVector`:

* `isDominant_weight_iff`: the dominant weights are the same.
* `map_singularVector`: the singular vectors correspond.
* `map_mem_singularSubmodule_iff`: the submodules correspond.
* `exists_dominantModule_equiv`: the quotients are isomorphic.
-/

open QuantumGroup

namespace Published3.Links.SingularVector

variable {I : Type*} {k : Type*} [Field k] (C : CartanDatum I) (q : kˣ) (l : I → ℤ)

/-- The value of a weight on a simple root. -/
private theorem weight_root (i : I) :
    C.weight l ((RootDatum.rootLattice C).root i) = (C.d i : ℤ) * l i := by
  change C.weight l (Finsupp.single i 1) = _
  simp [CartanDatum.weight]

/-- A weight is dominant exactly when none of its coordinates is negative. -/
theorem isDominant_weight_iff :
    (RootDatum.rootLattice C).IsDominant (C.weight l) ↔ C.toOther.weightLattice.IsDominant l := by
  refine forall_congr' fun i => ?_
  have hd : (C.d i : ℤ) ≠ 0 := by exact_mod_cast (C.d_pos i).ne'
  rw [weight_root]
  refine ⟨fun ⟨n, hn⟩ => ?_, fun h => ?_⟩
  · have : l i = n := mul_left_cancel₀ hd hn
    change 0 ≤ l i
    omega
  · exact ⟨(l i).toNat, by rw [Int.toNat_of_nonneg (show 0 ≤ l i from h)]⟩

variable {C q l} {e : VermaModuleB q (RootDatum.rootLattice C) (C.weight l) ≃ₗ[k]
    Canon.QuantumGroup.Verma C.toOther q l}
  (he : ∀ u x, e (u • x) = Uq.otherEquiv C q u • e x)
  (hv : e (vermaVac q (RootDatum.rootLattice C) (C.weight l)) =
    Canon.QuantumGroup.Verma.mk C.toOther q l 1)
  (hl : (RootDatum.rootLattice C).IsDominant (C.weight l))

include he hv in
/-- **Singular vectors.**  The isomorphism of the Verma modules, which respects the action and the
highest weight vectors, carries the official singular vectors of a dominant weight to those of the
proof. -/
theorem map_singularVector (i : I) :
    e (QuantumGroup.singularVector q _ _ hl i) =
      Canon.QuantumGroup.singularVector C.toOther q l i := by
  have h0 : 0 ≤ l i := (isDominant_weight_iff C l).1 hl i
  rw [QuantumGroup.singularVector_eq (n := (l i).toNat)
    (by rw [weight_root, Int.toNat_of_nonneg h0]), he, hv, map_pow, Uq.otherEquiv_F,
    ← Canon.QuantumGroup.negHom_theta_pow, Canon.QuantumGroup.Verma.negHom_smul, mul_one]
  rfl

include he hv in
/-- **The submodule of the singular vectors.**  A vector lies in the official submodule exactly when
its image lies in the one of the proof. -/
theorem map_mem_singularSubmodule_iff
    (x : VermaModuleB q (RootDatum.rootLattice C) (C.weight l)) :
    e x ∈ Canon.QuantumGroup.singularSubmodule C.toOther q l ↔
      x ∈ QuantumGroup.singularSubmodule q _ _ hl := by
  let σ := (Uq.otherEquiv C q).toRingEquiv.toRingHom
  have : RingHomSurjective σ := ⟨(Uq.otherEquiv C q).surjective⟩
  let f : VermaModuleB q (RootDatum.rootLattice C) (C.weight l) →ₛₗ[σ]
      Canon.QuantumGroup.Verma C.toOther q l := ⟨⟨e, map_add e⟩, he⟩
  have hf : (QuantumGroup.singularSubmodule q _ _ hl).map f =
      Canon.QuantumGroup.singularSubmodule C.toOther q l := by
    rw [QuantumGroup.singularSubmodule, Submodule.map_span, ← Set.range_comp]
    exact congrArg (fun v => Submodule.span _ (Set.range v)) (funext (map_singularVector he hv hl))
  rw [← hf]
  exact ⟨fun ⟨y, hy, hyx⟩ => e.injective hyx ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩

variable (C q l) in
/-- **The module of a dominant weight.**  The official quotient of the Verma module by the singular
vectors and the one of the proof are isomorphic over the isomorphism `QuantumGroup.Uq.otherEquiv` of
the quantum groups, by a map that sends the highest weight vector to the highest weight vector. -/
theorem exists_dominantModule_equiv :
    ∃ f : QuantumGroup.DominantModule q (RootDatum.rootLattice C) (C.weight l) hl ≃ₗ[k]
        Canon.QuantumGroup.DominantModule C.toOther q l,
      (∀ u x, f (u • x) = Uq.otherEquiv C q u • f x) ∧
        f (QuantumGroup.DominantModule.vac q _ _ hl) =
          (Canon.QuantumGroup.singularSubmodule C.toOther q l).mkQ
            (Canon.QuantumGroup.Verma.mk C.toOther q l 1) := by
  obtain ⟨e, he, hv⟩ := VermaModule.exists_equiv C q l
  let P := QuantumGroup.singularSubmodule q (RootDatum.rootLattice C) (C.weight l) hl
  let Q := Canon.QuantumGroup.singularSubmodule C.toOther q l
  have hPQ : (P.restrictScalars k).map (e : VermaModuleB q (RootDatum.rootLattice C) (C.weight l)
      →ₗ[k] Canon.QuantumGroup.Verma C.toOther q l) = Q.restrictScalars k := by
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    exact ⟨fun ⟨z, hz, hzx⟩ => (map_mem_singularSubmodule_iff he hv hl x).2
      (e.injective hzx ▸ hz), fun hx => ⟨x, (map_mem_singularSubmodule_iff he hv hl x).1 hx, rfl⟩⟩
  refine ⟨((Submodule.Quotient.restrictScalarsEquiv k P).symm.trans
    (Submodule.Quotient.equiv _ _ e hPQ)).trans (Submodule.Quotient.restrictScalarsEquiv k Q),
    fun u x => ?_, congrArg Q.mkQ hv⟩
  obtain ⟨x, rfl⟩ := P.mkQ_surjective x
  exact congrArg Q.mkQ (he u x)

end Published3.Links.SingularVector
