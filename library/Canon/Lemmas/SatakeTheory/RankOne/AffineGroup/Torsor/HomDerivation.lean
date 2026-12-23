import Canon.Lemmas.AffineGroup.Torsor.Pushout
import Canon.Lemmas.SatakeTheory.RankOne.AffineGroup.TorsorLifting.SplitForms
import Mathlib.Algebra.DualNumber

/-!
# An equivariant derivation extends along a map of torsors

For a map of torsors over `ψ : B → B'`, an equivariant derivation over a derivation `d` of `B`
extends to one over a derivation `d'` of `B'` whenever `d' ψ` is a multiple of `ψ d`.

## Main results

* `HopfAlgebra.AffineTorsor.Hom.exists_derivation`
-/

noncomputable section

open TensorProduct TrivSqZeroExt RightComodule

universe u

namespace SatakeTheory.RankOne.HopfAlgebra.AffineTorsor.Hom

open SatakeTheory.RankOne _root_.HopfAlgebra _root_.HopfAlgebra.AffineTorsor

variable {k H B B' : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B'] {ψ : B →ₐ[k] B'}
  {T : AffineTorsor k H B} {T' : AffineTorsor k H B'}

/-- **Extension of a derivation along a map of torsors.** -/
theorem exists_derivation (f : Hom ψ T T') (δ : Derivation k T.A T.A)
    (hδ : T.coaction.IsEquivariant T.coaction δ.toLinearMap) {d : Derivation k B B}
    (hd : ∀ b, δ (algebraMap B T.A b) = algebraMap B T.A (d b)) (d' : Derivation k B' B') {e : B'}
    (he : ∀ b, d' (ψ b) = e * ψ (d b)) :
    ∃ δ' : Derivation k T'.A T'.A, T'.coaction.IsEquivariant T'.coaction δ'.toLinearMap ∧
      (∀ b, δ' (algebraMap B' T'.A b) = algebraMap B' T'.A (d' b)) ∧
      ∀ a, δ' (f.toAlgHom a) = algebraMap B' T'.A e * f.toAlgHom (δ a) := by
  let ι : B' →ₐ[k] T'.A := IsScalarTower.toAlgHom k B' T'.A
  let u : T.A →ₐ[k] DualNumber T'.A :=
    AlgHom.ofLinearMap
      ((inlAlgHom k T'.A T'.A).toLinearMap ∘ₗ f.toAlgHom.toLinearMap +
        (inrHom T'.A T'.A).restrictScalars k ∘ₗ
          ((Algebra.lmul k T'.A (ι e)) ∘ₗ f.toAlgHom.toLinearMap ∘ₗ δ.toLinearMap))
      (by ext <;> simp) fun a b ↦ by
        ext
        · simp
        · simp [mul_comm, mul_left_comm, mul_add, add_comm]
  let v : B' →ₐ[k] DualNumber T'.A :=
    AlgHom.ofLinearMap
      ((inlAlgHom k T'.A T'.A).toLinearMap ∘ₗ ι.toLinearMap +
        (inrHom T'.A T'.A).restrictScalars k ∘ₗ (ι.toLinearMap ∘ₗ d'.toLinearMap))
      (by ext <;> simp) fun a b ↦ by ext <;> simp [mul_comm]
  obtain ⟨G, ⟨hGf, hGb⟩, -⟩ := f.existsUnique_algHom u v fun b ↦ by
    ext
    · simp [u, v, ι, f.map_algebraMap]
    · simp [u, v, ι, hd, he, f.map_algebraMap, Algebra.smul_def]
  have hf : ∀ a, G (f.toAlgHom a) = u a := fun a ↦ DFunLike.congr_fun hGf a
  have hb : ∀ b, G (algebraMap B' T'.A b) = v b := fun b ↦ DFunLike.congr_fun hGb b
  have hfst : ∀ x, (G x).fst = x :=
    DFunLike.congr_fun (f := (fstHom k T'.A T'.A).comp G) (g := AlgHom.id k T'.A)
      (f.algHom_ext (fun a ↦ by simp [hf, u]) fun b ↦ by simp [hb, v, ι])
  let δ' : Derivation k T'.A T'.A :=
    Derivation.mk' ((sndHom T'.A T'.A).restrictScalars k ∘ₗ G.toLinearMap)
      fun a b ↦ by simp [hfst, mul_comm]
  have hδf : ∀ a, δ' (f.toAlgHom a) = algebraMap B' T'.A e * f.toAlgHom (δ a) := fun a ↦ by
    show (G (f.toAlgHom a)).snd = _
    rw [hf]
    simp [u, ι, Algebra.algebraMap_eq_smul_one]
  have hδb : ∀ b, δ' (algebraMap B' T'.A b) = algebraMap B' T'.A (d' b) := fun b ↦ by
    show (G (algebraMap B' T'.A b)).snd = _
    rw [hb]
    simp [v, ι, Algebra.algebraMap_eq_smul_one]
  refine ⟨δ', ?_, hδb, hδf⟩
  -- equivariance
  have hr : ∀ z w : T'.A ⊗[k] H, δ'.toLinearMap.rTensor H (z * w) =
      z * δ'.toLinearMap.rTensor H w + w * δ'.toLinearMap.rTensor H z := fun z w ↦ by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [add_mul, map_add, mul_add, hp, hq]; abel
    | tmul a b =>
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [add_mul, map_add, mul_add, hp, hq]; abel
      | tmul a' b' =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.rTensor_tmul,
          Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul, TensorProduct.add_tmul]
        rw [mul_comm b' b]
  refine LinearMap.ext fun x ↦ ?_
  show δ'.toLinearMap.rTensor H (T'.coaction.coact x) = T'.coaction.coact (δ' x)
  induction x using f.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | mul b a =>
    have hb' : ∀ b, T'.coaction.coact (algebraMap B' T'.A b) = algebraMap B' T'.A b ⊗ₜ 1 :=
      fun b ↦ mem_invariants.mp (T'.isTorsor.isInvariantOver b)
    have key : ∀ z : T.A ⊗[k] H, δ'.toLinearMap.rTensor H (f.toAlgHom.toLinearMap.rTensor H z) =
        (algebraMap B' T'.A e ⊗ₜ[k] (1 : H)) *
          f.toAlgHom.toLinearMap.rTensor H (δ.toLinearMap.rTensor H z) := fun z ↦ by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [map_add, mul_add, hp, hq]
      | tmul p q => simp [hδf]
    have hfa : ∀ a, T'.coaction.coact (f.toAlgHom a) =
        f.toAlgHom.toLinearMap.rTensor H (T.coaction.coact a) :=
      fun a ↦ (f.isEquivariant.apply a).symm
    rw [T'.isAlgebraCoaction.coact_mul, hr, hb', LinearMap.rTensor_tmul, hfa, key,
      hδ.apply, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add,
      T'.isAlgebraCoaction.coact_mul, T'.isAlgebraCoaction.coact_mul, Derivation.coeFn_coe, hδb,
      hδf, T'.isAlgebraCoaction.coact_mul, hb', hb', hb', hfa a, hfa (δ a)]
    simp only [Derivation.coeFn_coe, hδb]

end SatakeTheory.RankOne.HopfAlgebra.AffineTorsor.Hom

end
