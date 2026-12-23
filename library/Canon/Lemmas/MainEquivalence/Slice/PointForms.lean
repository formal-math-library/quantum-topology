import Canon.Lemmas.MainEquivalence.Separated.ConnectionElement

/-!
# Connections on a torsor at a point, as linear forms

The element `1 + ε A` of a connection at a point `x` of a torsor is determined by the linear form
`A` on the functions on the group.

## Main definitions

* `MainEquivalence.alongForm`: a linear form on the group gives one on the torsor.

## Main results

* `MainEquivalence.IsConnectionAt.apply_eq`: the connection in terms of the form.
* `MainEquivalence.eq_zero_of_alongForm_eq_zero`: the forms are determined by their values.
-/

noncomputable section

open Coalgebra HopfAlgebra PositiveGradedBialgebra TrivSqZeroExt WithConv
open scoped TensorProduct

namespace MainEquivalence

variable {k H T B S : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing T]
  [Algebra k T] [CommRing B] [Algebra k B] {ρ : RightComodule k H T} (hρ : ρ.IsAlgebraCoaction)
  {δ : Derivation k T T} {D : Derivation k B B}

/-- The linear form `t ↦ x (t₀) m (t₁)` on the functions on a torsor that a linear form `m` on the
functions on the group gives at the point `x`. -/
def alongForm (ρ : RightComodule k H T) (x : T →ₐ[k] B) (m : H →ₗ[k] B) : T →ₗ[k] B :=
  LinearMap.mul' k B ∘ₗ TensorProduct.map x.toLinearMap m ∘ₗ ρ.coact

/-- Sums of forms. -/
theorem alongForm_add (x : T →ₐ[k] B) (m m' : H →ₗ[k] B) (t : T) :
    alongForm ρ x (m + m') t = alongForm ρ x m t + alongForm ρ x m' t := by
  simp [alongForm, TensorProduct.map_add_right]

/-- Differences of forms. -/
theorem alongForm_sub (x : T →ₐ[k] B) (m m' : H →ₗ[k] B) (t : T) :
    alongForm ρ x (m - m') t = alongForm ρ x m t - alongForm ρ x m' t :=
  eq_sub_of_add_eq (by rw [← alongForm_add, sub_add_cancel])

/-- Extension of the values. -/
theorem alongForm_mk {R : Type*} [CommRing R] [Algebra k R] (x : T →ₐ[k] B) (m : H →ₗ[k] B) (r : R)
    (t : T) : alongForm ρ (Algebra.TensorProduct.includeRight.comp x)
      (TensorProduct.mk k R B r ∘ₗ m) t = r ⊗ₜ alongForm ρ x m t := by
  simp only [alongForm, LinearMap.comp_apply]
  induction ρ.coact t with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb, TensorProduct.tmul_add]
  | tmul a b => simp

/-- Maps of torsors. -/
theorem alongForm_apply {T' : Type*} [CommRing T'] [Algebra k T'] {ρ' : RightComodule k H T'}
    {f : T' →ₐ[k] T} (hf : ρ'.IsEquivariant ρ f.toLinearMap) (x : T →ₐ[k] B) (m : H →ₗ[k] B)
    (t : T') : alongForm ρ x m (f t) = alongForm ρ' (x.comp f) m t := by
  have h := hf.apply t
  simp only [alongForm, LinearMap.comp_apply]
  refine congrArg _ ((congrArg _ h.symm).trans ?_)
  induction ρ'.coact t with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b => simp

variable [CommRing S] [Algebra k S] [Algebra S T] [IsScalarTower k S T] {hρ}

/-- The element of a connection at a point is a tangent vector. -/
theorem IsConnectionAt.fst_eq (h : hρ.IsTorsor S) {x : T →ₐ[k] B} {c : Points k H (DualNumber B)}
    (hc : IsConnectionAt hρ δ D x c) (a : H) :
    fst (pointHom c a) = algebraMap k B (counit a) := by
  have h₁ : hρ.act x (toConv ((fstHom k B B).comp (pointHom c))) = x := by
    have h₂ := congrArg (fstHom k B B).comp hc
    rw [hρ.comp_act] at h₂
    convert h₂ using 2 <;> exact AlgHom.ext fun t => by simp
  have h₂ := (h.existsUnique_act_eq x x fun _ => rfl).unique h₁ (hρ.act_one x)
  exact DFunLike.congr_fun (congrArg WithConv.ofConv h₂) a

/-- The connection in terms of its element. -/
theorem IsConnectionAt.apply_eq (h : hρ.IsTorsor S) {x : T →ₐ[k] B}
    {c : Points k H (DualNumber B)} (hc : IsConnectionAt hρ δ D x c) (t : T) :
    x (δ t) = D (x t) +
      alongForm ρ x ((sndHom B B).restrictScalars k ∘ₗ (pointHom c).toLinearMap) t := by
  have key (z : T ⊗[k] H) : snd (Algebra.TensorProduct.lift ((flow D).comp x) (pointHom c)
      (fun _ _ => Commute.all _ _) z) = D (x (TensorProduct.rid k T (counit.lTensor T z))) +
        LinearMap.mul' k B (TensorProduct.map x.toLinearMap
          ((sndHom B B).restrictScalars k ∘ₗ (pointHom c).toLinearMap) z) := by
    induction z with
    | zero => simp
    | add a b ha hb => simp only [map_add, snd_add, ha, hb]; abel
    | tmul a b => simp [hc.fst_eq h, mul_comm, Algebra.smul_def]
  have h₁ := congrArg snd (DFunLike.congr_fun hc t)
  rw [snd_displace] at h₁
  rw [← h₁]
  refine (key (ρ.coact t)).trans ?_
  rw [ρ.rid_lTensor_counit_coact]
  rfl

/-- **A form is determined by its values on the torsor.** -/
theorem eq_zero_of_alongForm_eq_zero (h : hρ.IsTorsor S) {x : T →ₐ[k] B} {m : H →ₗ[k] B}
    (hm : ∀ t, alongForm ρ x m t = 0) : m = 0 := by
  have key (z : T ⊗[S] T) : LinearMap.mul' k B (TensorProduct.map x.toLinearMap m
      (hρ.relShear h.isInvariantOver z)) = 0 := by
    induction z with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb, add_zero]
    | tmul a b =>
      have h₁ (w : T ⊗[k] H) :
          LinearMap.mul' k B (TensorProduct.map x.toLinearMap m ((a ⊗ₜ[k] (1 : H)) * w)) =
            x a * LinearMap.mul' k B (TensorProduct.map x.toLinearMap m w) := by
        induction w with
        | zero => simp
        | add a b ha hb => simp only [map_add, mul_add, ha, hb]
        | tmul a b => simp [mul_assoc]
      rw [hρ.relShear_tmul, h₁]
      exact (congrArg (x a * ·) (hm b)).trans (mul_zero _)
  refine LinearMap.ext fun a => ?_
  have := key (h.shearInv (1 ⊗ₜ a))
  rw [h.relShear_shearInv] at this
  simpa using this

/-- **An equivariant map to a torsor is determined by its values at a point** over a dense subset
of the base. -/
theorem eq_zero_of_isEquivariant {T' : Type*} [AddCommGroup T'] [Module k T']
    {ρ' : RightComodule k H T'} (h : hρ.IsTorsor S) {f : T' →ₗ[k] T} (hf : ρ'.IsEquivariant ρ f)
    {x : T →ₐ[k] B} (hx : Function.Injective fun s => x (algebraMap S T s))
    (h0 : ∀ t, x (f t) = 0) (t : T') : f t = 0 := by
  let _ : Algebra S B := (x.comp (IsScalarTower.toAlgHom k S T)).toAlgebra
  have : IsScalarTower k S B := .of_algebraMap_eq fun a =>
    ((x.comp (IsScalarTower.toAlgHom k S T)).commutes a).symm
  have := h.faithfullyFlat
  let i : T →ₐ[k] T ⊗[S] B := Algebra.TensorProduct.includeLeft (S := k)
  let j : B →ₐ[k] T ⊗[S] B :=
    (Algebra.TensorProduct.includeRight : B →ₐ[S] T ⊗[S] B).restrictScalars k
  have hi : Function.Injective i := Algebra.TensorProduct.includeLeft_injective (S := k) hx
  obtain ⟨g, hg, -⟩ := h.existsUnique_act_eq (j.comp x) i fun s =>
    (Algebra.TensorProduct.algebraMap_apply' s).symm
  refine hi ?_
  rw [map_zero, ← hg, hρ.act_apply, ← hf.apply]
  induction ρ'.coact t with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb, add_zero]
  | tmul a b => simp [h0]

end MainEquivalence

end
