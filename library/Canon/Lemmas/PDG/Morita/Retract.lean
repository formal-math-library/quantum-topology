import Canon.Lemmas.PDG.Morita.DualAdjunction
import Mathlib.LinearAlgebra.Trace

/-!
# Cancelling a finite-dimensional p-complex

When the dimension of `P` is invertible, `V` is a retract of the tensor product of `V`, `P` and
the dual of `P`, so `V` is compact when `P ⊗ V` is (`PDG.Mod.isCompact_of_derivedTensor`).
-/

noncomputable section

open CategoryTheory Module TensorProduct Finset

namespace PDG

universe u v w

/-- A retract of a compact object is compact. -/
theorem IsCompact.of_retract {C : Type v} [Category.{w} C] {X Y : C} (h : IsCompact.{u} X)
    (s : Y ⟶ X) (r : X ⟶ Y) (hsr : s ≫ r = 𝟙 Y) : IsCompact.{u} Y := by
  intro ι Z c hc f
  obtain ⟨t, c', hc', g, hg⟩ := h ι Z c hc (r ≫ f)
  exact ⟨t, c', hc', s ≫ g, by
    rw [Category.assoc, hg, ← Category.assoc, hsr, Category.id_comp]⟩

namespace Mod

variable {k : Type u} [Field k] {p : ℕ} {δ : ℤ} {B : Alg k p δ} {P Q : Mod B}

/-- The pairings of the family add up to the dimension. -/
theorem DualPair.sum_pairing [FiniteDimensional k P.carrier] (D : DualPair P Q) :
    ∑ i, D.pairing (D.left i) (D.right i) = (finrank k P.carrier : k) := by
  have h : ∑ i, (D.pairing.flip (D.right i)).smulRight (D.left i) = LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.flip_apply,
      LinearMap.id_apply]
    exact D.sum_left x
  rw [← LinearMap.trace_id k P.carrier, ← h, map_sum]
  simp

variable [Fact p.Prime] [CharP k p] (hB : Function.Bijective (algebraMap k B.carrier))

/-- The unit followed by the other counit multiplies by the dimension. -/
theorem DualPair.unitHom_counitHom_symm [FiniteDimensional k P.carrier] (D : DualPair P Q)
    (V : Mod B) (v : V.carrier) :
    (D.unitHom hB V ≫ D.symm.counitHom hB V).toLinearMap v = (finrank k P.carrier : k) • v := by
  change D.symm.counitMap V.carrier (D.unitMap V.carrier v) = _
  rw [D.unitMap_apply, map_sum, ← D.sum_pairing, Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ => D.symm.counitMap_tmul _ _ _

include hB in
/-- A finite-dimensional `p`-complex of invertible dimension can be cancelled from a compact
tensor product. -/
theorem isCompact_of_derivedTensor (P : Mod B) [FiniteDimensional k P.carrier]
    (hP : (finrank k P.carrier : k) ≠ 0) {V : Mod B}
    (h : IsCompact.{u} (toDerived (P.tensorMod V))) : IsCompact.{u} (toDerived V) := by
  obtain ⟨Q, ⟨D⟩⟩ := exists_dualPair hB P
  have : FiniteDimensional k Q.carrier :=
    FiniteDimensional.of_surjective (Fintype.linearCombination k D.right) fun y =>
      ⟨fun i => D.pairing (D.left i) y, D.sum_right y⟩
  have h' := (isCompact_derivedTensor hB Q h).of_iso (Q.derivedTensorIso _)
  let r : Q.tensorMod (P.tensorMod V) ⟶ V :=
    { toLinearMap := Ground.toLinear hB (M := (Q.tensorMod (P.tensorMod V)).carrier)
        (N := V.carrier) ((finrank k P.carrier : k)⁻¹ •
          Hom.base (D.symm.counitHom hB V))
      map_mem := fun n x hx =>
        Submodule.smul_mem _ _ ((D.symm.counitHom hB V).map_mem n x hx)
      map_d := fun x => by
        change (finrank k P.carrier : k)⁻¹ • (D.symm.counitHom hB V).toLinearMap _ =
          V.d ((finrank k P.carrier : k)⁻¹ • (D.symm.counitHom hB V).toLinearMap x)
        rw [(D.symm.counitHom hB V).map_d, map_smul] }
  have hr : D.unitHom hB V ≫ r = 𝟙 V := hom_ext fun v => by
    change (finrank k P.carrier : k)⁻¹ •
      ((D.unitHom hB V ≫ D.symm.counitHom hB V).toLinearMap v) = v
    rw [D.unitHom_counitHom_symm, smul_smul, inv_mul_cancel₀ hP, one_smul]
  refine h'.of_retract ((derivedQ B).map ((toHomotopy B).map (D.unitHom hB V)))
    ((derivedQ B).map ((toHomotopy B).map r)) ?_
  refine ((derivedQ B).map_comp _ _).symm.trans ?_
  rw [← (toHomotopy B).map_comp, hr]
  exact (congrArg (derivedQ B).map ((toHomotopy B).map_id V)).trans ((derivedQ B).map_id _)

end Mod

end PDG
