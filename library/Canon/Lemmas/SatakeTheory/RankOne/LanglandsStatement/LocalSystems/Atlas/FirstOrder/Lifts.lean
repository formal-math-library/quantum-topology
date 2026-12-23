import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.Atlas.CechModel.Connections

/-!
# Lifts of an affine torsor with a connection

Let `q : E → T₀` be a map of affine torsors over a square-zero surjection of the bases and `δ` a
connection on `E` over a connection `δ₀` on `T₀`.  Every lift of `(T₀, δ₀)` is `(E, δ + ω)` for an
adjoint form `ω` with values in the kernel of `q`, and two of these are isomorphic over `T₀`
exactly when the forms differ by the derivative of a form.  So the lifts are the cokernel of the
derivative, naturally in maps of torsors.

## Main results

* `HopfAlgebra.AffineTorsor.Hom.IsRestriction.extend`: naturality.
* `HopfAlgebra.AffineTorsor.exists_row_of_form`, `HopfAlgebra.AffineTorsor.exists_form_of_row`:
  forms with values in a kernel as adjoint rows in it.
-/

noncomputable section

open TensorProduct RightComodule RightComodule.IsAlgebraCoaction
open HopfAlgebra (PointDerivation adjointCoact antipode)

universe u

namespace SatakeTheory.RankOne.HopfAlgebra.AffineTorsor

open SatakeTheory.RankOne _root_.HopfAlgebra _root_.HopfAlgebra.AffineTorsor

variable {k H B B' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  [CommRing B'] [Algebra k B']

section Transport

variable {T T' : AffineTorsor k H B}

/-- A connection is carried back along a map over the identity. -/
theorem IsConnectionOver.exists_transport {D : Derivation k B B} {δ' : Derivation k T'.A T'.A}
    (h : T'.IsConnectionOver D δ') (f : Hom (AlgHom.id k B) T T') :
    ∃ δ : Derivation k T.A T.A, T.IsConnectionOver D δ ∧ f.IsRestriction 1 δ δ' := by
  have hid : ∀ b, AlgHom.id k B b = b := fun _ ↦ rfl
  obtain ⟨δ, h₁, h₂, h₃⟩ := (f.inv hid).exists_derivation δ' h.isEquivariant h.apply_algebraMap D
    (e := 1) fun b ↦ by simp
  refine ⟨δ, ⟨h₁, h₂⟩, fun a ↦ ?_⟩
  have ha := h₃ (f.toAlgHom a)
  rw [f.inv_apply_apply hid, map_one, one_mul] at ha
  rw [ha, f.apply_inv_apply hid, map_one, one_mul]

end Transport

namespace Hom

variable {ψ : B →ₐ[k] B'}

/-- **Naturality of lifts**: if restrictions with one factor lie over an isomorphism `f` of the
sources and `f'` is the induced map of the targets, then `f'` carries the restricted connection to
the restricted one. -/
theorem IsRestriction.extend {E E' : AffineTorsor k H B} {E₂ E₂' : AffineTorsor k H B'}
    {g : Hom ψ E E₂} {g' : Hom ψ E' E₂'} {f : Hom (AlgHom.id k B) E E'}
    {f' : Hom (AlgHom.id k B') E₂ E₂'}
    (hcomm : ∀ a, f'.toAlgHom (g.toAlgHom a) = g'.toAlgHom (f.toAlgHom a))
    {D₂ : Derivation k B' B'} {e : B'} {δ : Derivation k E.A E.A} {δ' : Derivation k E'.A E'.A}
    {δ₂ : Derivation k E₂.A E₂.A} {δ₂' : Derivation k E₂'.A E₂'.A}
    (h₂ : E₂.IsConnectionOver D₂ δ₂) (h₂' : E₂'.IsConnectionOver D₂ δ₂')
    (hg : g.IsRestriction e δ δ₂) (hg' : g'.IsRestriction e δ' δ₂')
    (hf : f.IsRestriction 1 δ δ') : f'.IsRestriction 1 δ₂ δ₂' := fun z ↦ by
  induction z using g.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, mul_add, hx, hy]
  | mul b a =>
    have h₁ : δ₂' (f'.toAlgHom (g.toAlgHom a)) = f'.toAlgHom (δ₂ (g.toAlgHom a)) := by
      have hfa := hf a
      rw [map_one, one_mul] at hfa
      rw [hcomm, hg', hg, map_mul, f'.map_algebraMap, hcomm, hfa]
      rfl
    simp only [map_one, one_mul, map_mul, Derivation.leibniz, smul_eq_mul, map_add,
      f'.map_algebraMap, AlgHom.id_apply, h₂'.apply_algebraMap, h₂.apply_algebraMap, h₁]

end Hom

section Rows

variable {n : ℕ} {d : Fin n → Fin n → H} {b : Module.Basis (Fin n) k (PointDerivation k H)}
  [Algebra.FiniteType k H] (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)
  {ψ : B →ₐ[k] B'} {T : AffineTorsor k H B} {T' : AffineTorsor k H B'} (g : Hom ψ T T')

/-- A form with values in the kernel of a map is that of a row which the map kills. -/
theorem exists_row_of_form (ω : adjointForms T.coaction g.ker) :
    ∃ v : T.rows (fun i l ↦ antipode k (d l i)),
      T.rowDerivation hb v = formDerivation ω ∧ g.mapRows v = 0 := by
  obtain ⟨v, hv⟩ : ∃ v : T.rows (fun i l ↦ antipode k (d l i)),
      T.isTorsor.adjointFormsEquivEquivariantRows b hb v =
        ⟨ω.1, ω.2.1, fun _ ↦ Submodule.mem_top, ω.2.2.2⟩ :=
    (T.isTorsor.adjointFormsEquivEquivariantRows b hb).surjective _
  have hv' : formOfRow b (v : Fin n → T.A) = ω.1 := congrArg Subtype.val hv
  refine ⟨v, Derivation.ext fun a ↦ ?_, ?_⟩
  · rw [rowDerivation_apply, formDerivation_apply, hv']
  · refine (T'.isTorsor.adjointFormsEquivEquivariantRows b hb).map_eq_zero_iff.1
      (Subtype.ext (LinearMap.ext fun f ↦ ?_))
    show formOfRow b (g.toAlgHom ∘ (v : Fin n → T.A)) f = 0
    rw [← comp_formOfRow, hv']
    exact ω.2.2.1 f

/-- A row that a map kills gives a form with values in its kernel. -/
theorem exists_form_of_row (v : T.rows (fun i l ↦ antipode k (d l i))) (hv : g.mapRows v = 0) :
    ∃ ω : adjointForms T.coaction g.ker, formDerivation ω = T.rowDerivation hb v := by
  have hω := (T.isTorsor.adjointFormsEquivEquivariantRows b hb v).2
  refine ⟨⟨formOfRow b (v : Fin n → T.A), hω.1, fun f ↦ ?_, hω.2.2⟩, Derivation.ext fun a ↦ rfl⟩
  show g.toAlgHom (formOfRow b (v : Fin n → T.A) f) = 0
  rw [show g.toAlgHom (formOfRow b (v : Fin n → T.A) f) =
    formOfRow b (g.toAlgHom ∘ (v : Fin n → T.A)) f from LinearMap.congr_fun (comp_formOfRow ..) f,
    show g.toAlgHom ∘ (v : Fin n → T.A) = 0 from congrArg Subtype.val hv, map_zero]
  rfl

end Rows

end SatakeTheory.RankOne.HopfAlgebra.AffineTorsor

end
