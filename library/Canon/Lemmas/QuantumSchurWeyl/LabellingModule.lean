/-
Specht modules of the Hecke algebra in Jimbo's normalisation.
-/
import Canon.Hopf.FDRep
import Canon.Hopf.Irreducible
import Canon.Lemmas.Hecke.GenericSemisimple
import Canon.Lemmas.Hecke.Seminormal.BaseChange
import Canon.Lemmas.Hecke.Seminormal.Bridge

/-!
# Specht modules in Jimbo's normalisation

For a unit `v` of a field, sending `T i` to `v⁻¹ • T i` identifies the Hecke algebra with
`(T - v) (T + v⁻¹) = 0` with the one with `(T - v * v) (T + 1) = 0`
(`HeckeAlgebraB.sqEquiv`). Pulled back along it, the seminormal modules give the representations
`HeckeAlgebraB.spechtRep`; when `v * v` is generic they are irreducible, every irreducible
representation is isomorphic to one of them, they are told apart by the traces of the products
of generators, and the one of a diagram with one row is the line on which each generator acts
as `v`.
-/

universe u

namespace HeckeAlgebraB

open Seminormal

variable {k : Type u} [Field k] {n : ℕ}

/-- The identification of the Hecke algebra with `(T - v) (T + v⁻¹) = 0` with the one with
`(T - v * v) (T + 1) = 0`, which sends `T i` to `v⁻¹ • T i`. -/
noncomputable def sqEquiv (v : kˣ) :
    HeckeAlgebraB k ((v : k) - ((v⁻¹ : kˣ) : k)) 1 n ≃ₐ[k]
      HeckeAlgebraB k ((v : k) * v - 1) ((v : k) * v) n :=
  (rescale n v _ 1).trans (congrParam n (by rw [mul_sub, Units.mul_inv]) (by rw [sq, mul_one]))

/-- The identification sends a generator to `v⁻¹` times the generator. -/
theorem sqEquiv_T (v : kˣ) (i : Fin (n - 1)) :
    sqEquiv v (T ((v : k) - ((v⁻¹ : kˣ) : k)) 1 i) =
      ((v⁻¹ : kˣ) : k) • T ((v : k) * v - 1) ((v : k) * v) i := by
  change congrParam n _ _ (rescaleHom n v _ 1 (T _ _ i)) = _
  rw [rescaleHom_T, map_smul, congrParam_apply_T]

/-- The identification sends a product of generators to a power of `v⁻¹` times the product of
the same generators. -/
theorem sqEquiv_prod_map_T (v : kˣ) (w : List (Fin (n - 1))) :
    sqEquiv v (w.map (T ((v : k) - ((v⁻¹ : kˣ) : k)) 1)).prod =
      ((v⁻¹ : kˣ) : k) ^ w.length • (w.map (T ((v : k) * v - 1) ((v : k) * v))).prod := by
  induction w with
  | nil => simp
  | cons i w ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, map_mul, sqEquiv_T, ih,
      smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [pow_succ']
    ring_nf

/-- The Specht module of the Young diagram `μ` as a representation of the Hecke algebra with
`(T - v) (T + v⁻¹) = 0`, at a generic parameter `v * v`. -/
noncomputable def spechtRep (v : kˣ) (hv : IsGeneric ((v : k) * v)) (μ : YoungDiagram)
    (hμ : μ.card = n) : Hopf.FDRep k (HeckeAlgebraB k ((v : k) - ((v⁻¹ : kˣ) : k)) 1 n) where
  V := Specht hv (⟨μ, hμ⟩ : YD n)
  ρ := (Algebra.lsmul k k (Specht hv (⟨μ, hμ⟩ : YD n))).comp (sqEquiv v).toAlgHom

variable {v : kˣ} (hv : IsGeneric ((v : k) * v))

/-- The action on a Specht module goes through the identification of the algebras. -/
theorem spechtRep_apply (μ : YoungDiagram) (hμ : μ.card = n)
    (x : HeckeAlgebraB k ((v : k) - ((v⁻¹ : kˣ) : k)) 1 n) (w : Specht hv (⟨μ, hμ⟩ : YD n)) :
    (spechtRep v hv μ hμ).ρ x w = sqEquiv v x • w :=
  rfl

/-- The Specht representations are irreducible. -/
theorem isIrreducibleRep_spechtRep (μ : YoungDiagram) (hμ : μ.card = n) :
    Hopf.IsIrreducibleRep (spechtRep v hv μ hμ).ρ := by
  refine ⟨Specht.nontrivial hv ⟨μ, hμ⟩, fun W hW => ?_⟩
  let W' : Submodule (HeckeAlgebraB k ((v : k) * v - 1) ((v : k) * v) n)
      (Specht hv (⟨μ, hμ⟩ : YD n)) :=
    { carrier := (W.carrier : Set (Specht hv (⟨μ, hμ⟩ : YD n)))
      add_mem' := fun ha hb => W.add_mem ha hb
      zero_mem' := W.zero_mem
      smul_mem' := fun a w hw => by
        have h := hW ((sqEquiv v).symm a) w hw
        rw [spechtRep_apply, AlgEquiv.apply_symm_apply] at h
        exact h }
  rcases (Specht.isSimpleModule hv (⟨μ, hμ⟩ : YD n)).eq_bot_or_eq_top W' with h | h
  · exact Or.inl (SetLike.coe_injective (congrArg SetLike.coe h :))
  · exact Or.inr (SetLike.coe_injective (congrArg SetLike.coe h :))

/-- Every irreducible representation is isomorphic to a Specht representation. -/
theorem exists_iso_spechtRep (S : Hopf.FDRep k (HeckeAlgebraB k ((v : k) - ((v⁻¹ : kˣ) : k)) 1 n))
    (hS : Hopf.IsIrreducibleRep S.ρ) :
    ∃ ν : YD n, Nonempty (S ≅ spechtRep v hv ν.1 ν.2) := by
  let _ : Module (HeckeAlgebraB k ((v : k) * v - 1) ((v : k) * v) n) S.V :=
    Module.compHom S.V (S.ρ.comp (sqEquiv v).symm.toAlgHom).toRingHom
  have hsmul : ∀ (a : HeckeAlgebraB k ((v : k) * v - 1) ((v : k) * v) n) (x : S.V),
      a • x = S.ρ ((sqEquiv v).symm a) x := fun _ _ => rfl
  have : IsScalarTower k (HeckeAlgebraB k ((v : k) * v - 1) ((v : k) * v) n) S.V :=
    ⟨fun c a x => by rw [hsmul, hsmul, map_smul, map_smul, LinearMap.smul_apply]⟩
  have : Nontrivial S.V := hS.1
  have : IsSimpleModule (HeckeAlgebraB k ((v : k) * v - 1) ((v : k) * v) n) S.V := by
    refine @IsSimpleModule.mk _ _ _ _ _ ?_
    refine { exists_pair_ne := exists_pair_ne _, eq_bot_or_eq_top := fun W => ?_ }
    rcases hS.2 (W.restrictScalars k) (fun a w hw => by
      have h := W.smul_mem (sqEquiv v a) (show w ∈ W from hw)
      rw [hsmul, AlgEquiv.symm_apply_apply] at h
      exact h) with h | h
    · exact Or.inl ((Submodule.restrictScalars_eq_bot_iff ..).1 h)
    · exact Or.inr ((Submodule.restrictScalars_eq_top_iff ..).1 h)
  obtain ⟨ν, ⟨e⟩⟩ := Specht.exists_linearEquiv_of_isSimpleModule (m := n) hv S.V
  refine ⟨ν, ⟨Hopf.FDRep.isoOfLinearEquiv (e.symm.restrictScalars k) fun a => ?_⟩⟩
  refine LinearMap.ext fun x => ?_
  have h := e.symm.map_smul (sqEquiv v a) x
  rw [hsmul, AlgEquiv.symm_apply_apply] at h
  exact h

include hv in
/-- In the Specht module of a diagram with one row every generator acts as `v`. -/
theorem spechtRep_T_of_colLen_eq_one (μ : YoungDiagram) (hμ : μ.card = n) (h : μ.colLen 0 = 1)
    (i : Fin (n - 1)) :
    (spechtRep v hv μ hμ).ρ (T ((v : k) - ((v⁻¹ : kˣ) : k)) 1 i) = (v : k) • 1 := by
  have hrow : ∀ c ∈ μ.cells, c.1 = 0 := fun c hc => by
    have h0 : (c.1, 0) ∈ μ := μ.isLowerSet (show ((c.1, 0) : ℕ × ℕ) ≤ c from
      Prod.le_def.2 ⟨le_rfl, Nat.zero_le _⟩) hc
    rw [YoungDiagram.mem_iff_lt_colLen, h] at h0
    omega
  refine LinearMap.ext fun (w : Specht hv (⟨μ, hμ⟩ : YD n)) => ?_
  change sqEquiv v (T _ 1 i) • w = (v : k) • w
  rw [sqEquiv_T, smul_assoc, Specht.T_smul_of_row hv (⟨μ, hμ⟩ : YD n) hrow, smul_smul,
    Units.inv_mul_cancel_left]

include hv in
/-- The Specht module of a diagram with one row is one-dimensional. -/
theorem finrank_spechtRep_of_colLen_eq_one (μ : YoungDiagram) (hμ : μ.card = n)
    (h : μ.colLen 0 = 1) : Module.finrank k (spechtRep v hv μ hμ).V = 1 := by
  obtain ⟨hnt, hsimple⟩ := isIrreducibleRep_spechtRep hv μ hμ
  obtain ⟨x, hx⟩ := exists_ne (0 : (spechtRep v hv μ hμ).V)
  have hW : k ∙ x = ⊤ := by
    refine (hsimple (k ∙ x) fun a w hw => ?_).resolve_left fun hbot =>
      hx ((Submodule.span_singleton_eq_bot).1 hbot)
    induction a using HeckeAlgebraB.induction_on generalizing w with
    | scalar r =>
      rw [AlgHom.commutes, Module.algebraMap_end_apply]
      exact Submodule.smul_mem _ r hw
    | gen i =>
      rw [spechtRep_T_of_colLen_eq_one hv μ hμ h i, LinearMap.smul_apply, Module.End.one_apply]
      exact Submodule.smul_mem _ _ hw
    | add a b ha hb => rw [map_add, LinearMap.add_apply]; exact add_mem (ha w hw) (hb w hw)
    | mul a b ha hb => rw [map_mul, Module.End.mul_apply]; exact ha _ (hb w hw)
  rw [← finrank_top k (spechtRep v hv μ hμ).V, ← hW]
  exact finrank_span_singleton hx

end HeckeAlgebraB
