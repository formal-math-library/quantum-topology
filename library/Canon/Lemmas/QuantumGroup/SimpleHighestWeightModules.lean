/-
Irreducibility and weights of small modules, and type 1 from irreducibility.
-/
import Canon.QuantumGroup.RestrictedWeight
import Canon.Hopf.Irreducible
import Canon.Lemmas.QuantumGroup.RestrictedCrossRelations
import Canon.Lemmas.QuantumGroup.RestrictedSmall
import Canon.Lemmas.QuantumGroup.RestrictedTensor
import Canon.Lemmas.QuantumGroup.RestrictedWeylKBinomial
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Complex.Basic

/-!
# Weight vectors in irreducible modules

* `Hopf.isIrreducibleRep_plane`: a representation on `ℂ²` in which two elements act by the
  standard nilpotent matrices is irreducible.
* `RestrictedUq.isTypeOne_of_isIrreducibleRep`: an irreducible representation with a nonzero
  weight vector is of type 1, as the sum of the weight spaces is stable.
* `RestrictedUq.weylRep_one_E`, `weylRep_one_F`, `single_mem_weightSpace_weylRep_one`: the
  two-dimensional Weyl module of quantum `𝔰𝔩₂`.
-/

namespace Hopf

/-- A representation on `ℂ²` in which some elements act by `!![0, 1; 0, 0]` and `!![0, 0; 1, 0]`
is irreducible. -/
theorem isIrreducibleRep_plane {A : Type*} [Ring A] [Algebra ℂ A]
    (ρ : A →ₐ[ℂ] Module.End ℂ (Fin 2 → ℂ)) (a b : A)
    (ha : ∀ v, ρ a v = !![(0 : ℂ), 1; 0, 0].mulVec v)
    (hb : ∀ v, ρ b v = !![(0 : ℂ), 0; 1, 0].mulVec v) : IsIrreducibleRep ρ := by
  refine ⟨inferInstance, fun W hW => ?_⟩
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  obtain ⟨v, hv, hv0⟩ := W.exists_mem_ne_zero_of_ne_bot hbot
  have h0 : (Pi.single 0 1 : Fin 2 → ℂ) ∈ W := by
    by_cases h1 : v 1 = 0
    · have h00 : v 0 ≠ 0 := fun h => hv0 (funext fun i => by fin_cases i <;> assumption)
      have : (Pi.single 0 1 : Fin 2 → ℂ) = (v 0)⁻¹ • v := by
        funext i
        fin_cases i <;> simp [h1, h00]
      exact this ▸ W.smul_mem _ hv
    · have : (Pi.single 0 1 : Fin 2 → ℂ) = (v 1)⁻¹ • ρ a v := by
        rw [ha]
        funext i
        fin_cases i <;> simp [dotProduct, Fin.sum_univ_two, h1]
      exact this ▸ W.smul_mem _ (hW a v hv)
  have h1 : (Pi.single 1 1 : Fin 2 → ℂ) ∈ W := by
    have : (Pi.single 1 1 : Fin 2 → ℂ) = ρ b (Pi.single 0 1) := by
      rw [hb]
      funext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    exact this ▸ hW b _ h0
  refine Or.inr (eq_top_iff.2 fun w _ => ?_)
  rw [show w = w 0 • (Pi.single 0 1 : Fin 2 → ℂ) + w 1 • Pi.single 1 1 by
    funext i
    fin_cases i <;> simp]
  exact W.add_mem (W.smul_mem _ h0) (W.smul_mem _ h1)

end Hopf

namespace QuantumGroup

namespace RestrictedUq

section TypeOne

variable {I : Type*} {C : CartanDatum I} {B : Type*} [CommRing B] {ζ : Bˣ}
  {V : Type*} [AddCommGroup V] [Module B V]
  {ρ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B V}

/-- Every `K_μ` acts on a weight vector by a scalar. -/
theorem K_apply_mem_span_of_mem_weightSpace {x : I → ℤ} {v : V} (hv : v ∈ weightSpace ρ x)
    (μ : I →₀ ℤ) :
    ρ (K (RootDatum.rootLattice C) B ζ μ) v ∈ Submodule.span B {v} := by
  let S : Subalgebra B (RestrictedUq (RootDatum.rootLattice C) B ζ) :=
    { carrier := {u | ρ u v ∈ Submodule.span B {v}}
      mul_mem' := fun {a b} ha hb => by
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hb
        show ρ (a * b) v ∈ Submodule.span B {v}
        rw [map_mul, Module.End.mul_apply, ← hc, map_smul]
        exact Submodule.smul_mem _ c ha
      add_mem' := fun {a b} ha hb => by
        show ρ (a + b) v ∈ Submodule.span B {v}
        rw [map_add, LinearMap.add_apply]
        exact Submodule.add_mem _ ha hb
      algebraMap_mem' := fun b => by
        show ρ (algebraMap B _ b) v ∈ Submodule.span B {v}
        rw [AlgHom.commutes, Module.algebraMap_end_apply]
        exact Submodule.smul_mem _ b (Submodule.mem_span_singleton_self v) }
  refine K_mem_of_single_mem C B ζ S (fun i => ?_) (fun i => ?_) μ
  · exact Submodule.mem_span_singleton.2 ⟨_, ((hv i).1).symm⟩
  · exact Submodule.mem_span_singleton.2 ⟨_, (K_neg_root_apply_of_mem_weightSpace hv i).symm⟩

/-- An irreducible representation with a nonzero weight vector is of type 1. -/
theorem isTypeOne_of_isIrreducibleRep (hρ : Hopf.IsIrreducibleRep ρ) {x : I → ℤ} {v : V}
    (hv0 : v ≠ 0) (hv : v ∈ weightSpace ρ x) : IsTypeOne ρ := by
  set P : Submodule B V := ⨆ y : I → ℤ, weightSpace ρ y
  have hmem : ∀ (u : RestrictedUq (RootDatum.rootLattice C) B ζ),
      (∀ (y : I → ℤ), ∀ w ∈ weightSpace ρ y, ρ u w ∈ P) → ∀ w ∈ P, ρ u w ∈ P := by
    intro u hu w hw
    have hle : P ≤ P.comap (ρ u) := iSup_le fun y w hw => hu y w hw
    exact hle hw
  have hinv : ∀ u, ∀ w ∈ P, ρ u w ∈ P := fun u w hw =>
    map_mem_of_generators _ B ζ ρ P
      (fun i n => hmem _ fun y w hw =>
        Submodule.mem_iSup_of_mem _ (E_apply_mem_weightSpace_add hw i n))
      (fun i n => hmem _ fun y w hw =>
        Submodule.mem_iSup_of_mem _ (F_apply_mem_weightSpace_sub hw i n))
      (fun μ => hmem _ fun y w hw => by
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (K_apply_mem_span_of_mem_weightSpace hw μ)
        exact hc ▸ Submodule.mem_iSup_of_mem y (Submodule.smul_mem _ c hw)) u hw
  refine (hρ.2 P hinv).resolve_left fun h => hv0 ?_
  have hvP : v ∈ P := Submodule.mem_iSup_of_mem x hv
  rwa [h, Submodule.mem_bot] at hvP

end TypeOne

section WeylOne

variable (ζ : ℂˣ)

/-- On the two-dimensional Weyl module `E` acts by the standard nilpotent matrix. -/
theorem weylRep_one_E :
    weylRep ℂ ζ 1 (E (RootDatum.rootLattice (CartanDatum.typeA 1)) ℂ ζ 0 1) =
      !![(0 : ℂ), 1; 0, 0] := by
  refine (weylRep_E ℂ ζ 1 1).trans ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Sl2Weyl.EDiv_apply]

/-- On the two-dimensional Weyl module `F` acts by the transposed matrix. -/
theorem weylRep_one_F :
    weylRep ℂ ζ 1 (F (RootDatum.rootLattice (CartanDatum.typeA 1)) ℂ ζ 0 1) =
      !![(0 : ℂ), 0; 1, 0] := by
  refine (weylRep_F ℂ ζ 1 1).trans ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Sl2Weyl.FDiv_apply]

/-- The basis vectors of the two-dimensional Weyl module have the weights `1` and `-1`. -/
theorem single_mem_weightSpace_weylRep_one (j : Fin 2) :
    (Pi.single j 1 : Fin 2 → ℂ) ∈ weightSpace (C := CartanDatum.typeA 1)
      ((Matrix.toLinAlgEquiv' : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℂ ≃ₐ[ℂ] _).toAlgHom.comp
        (weylRep ℂ ζ 1)) (fun _ => 1 - 2 * ((j : ℕ) : ℤ)) := by
  intro i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
  refine ⟨?_, fun t => ?_⟩
  · change (weylRep ℂ ζ 1 _).mulVec _ = _
    rw [weylRep_K_root, Sl2Weyl.K, hd, pow_one, Matrix.diagonal_mulVec_single, mul_one,
      ← Pi.single_smul']
    simp
  · change (weylRep ℂ ζ 1 _).mulVec _ = _
    rw [weylRep_kBinomial, hd, pow_one, Matrix.diagonal_mulVec_single, mul_one,
      ← Pi.single_smul', smul_eq_mul, mul_one, qBinomialInt]
    simp

end WeylOne

end RestrictedUq

end QuantumGroup
