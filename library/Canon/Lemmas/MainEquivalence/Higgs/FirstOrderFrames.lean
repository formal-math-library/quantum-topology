import Canon.Lemmas.MainEquivalence.Covectors.GluedFrames
import Canon.Lemmas.MainEquivalence.Covectors.TorsorDerivations
import Canon.Lemmas.MainEquivalence.Nilpotency.TangentSpan
import Canon.Lemmas.MainEquivalence.Regular.AdjointValue

/-!
# Frames over the dual numbers

Two frames of a torsor over the dual numbers of an algebra that agree at `ε = 0` and lie over one
point of the base differ by a tangent vector of the group.

## Main results

* `HopfAlgebra.AffineTorsor.exists_act_tangentPoint_eq`
* `HopfAlgebra.AffineTorsor.exists_adjointValue_add_eq`
* `HopfAlgebra.AffineTorsor.exists_adjointValue_add_eq_of_derivation`
-/

noncomputable section

open RightComodule TensorProduct TrivSqZeroExt WithConv

universe u

namespace HopfAlgebra.AffineTorsor

variable {k H B B' L O : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  [CommRing B'] [Algebra k B'] [CommRing L] [Algebra k L] [CommRing O] [Algebra k O]
  {P : AffineTorsor k H B} {Q : AffineTorsor k H B'} {φ : B →ₐ[k] B'}

/-- A frame over the dual numbers moved by a tangent vector. -/
theorem act_tangentPoint (c : P →ₐ[k] DualNumber L) (V : tangentSpace k H L) (a : P) :
    P.act c (tangentPoint V) a = c a + inr
      (P.act ((inlAlgHom k L).comp ((fstAlgHom k L).comp c)) (tangentPoint V) a).snd := by
  let g : H →ₐ[k] DualNumber L := (tangentPoint V : WithConv (H →ₐ[k] DualNumber L)).ofConv
  have h (z : P ⊗[k] H) : Algebra.TensorProduct.lift c g (fun _ _ ↦ .all _ _) z =
      c (TensorProduct.rid k P ((Coalgebra.counit (R := k)).lTensor P z)) +
        inr (Algebra.TensorProduct.lift ((inlAlgHom k L).comp ((fstAlgHom k L).comp c)) g
          (fun _ _ ↦ .all _ _) z).snd := by
    induction z with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add, hx, hy, snd_add, inr_add]
      abel
    | tmul x f =>
      have hf : g f = tangentAlgHom V f := rfl
      have hx : c (TensorProduct.rid k P ((Coalgebra.counit (R := k)).lTensor P (x ⊗ₜ f))) =
          c x * inl (algebraMap k L (Coalgebra.counit (R := k) f)) := by
        rw [← algebraMap_eq_inl', ← Algebra.commutes, ← Algebra.smul_def]
        simp
      rw [hx, Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul, hf]
      exact TrivSqZeroExt.ext (by simp) (by simp [add_comm])
  refine (h (P.coaction.coact a)).trans ?_
  rw [P.coaction.rid_lTensor_counit_coact]
  rfl

/-- **Frames over the dual numbers that agree at `ε = 0`** differ by a tangent vector. -/
theorem exists_act_tangentPoint_eq {α β : P →ₐ[k] DualNumber O}
    (h : ∀ b, α (algebraMap B P b) = β (algebraMap B P b)) (h' : ∀ a, (α a).fst = (β a).fst) :
    ∃ v, P.act α (tangentPoint v) = β := by
  obtain ⟨g, hg, -⟩ := P.existsUnique_act_eq α β h
  obtain ⟨v, rfl⟩ := exists_tangentPoint_eq (g := g)
    ((P.existsUnique_act_eq ((fstAlgHom k O).comp α) _ fun _ ↦ rfl).unique
      (by rw [← comp_act, hg]; exact AlgHom.ext fun a ↦ (h' a).symm) (P.act_one _))
  exact ⟨v, hg⟩

/-- **The value of a section of the adjoint bundle in a frame** is, up to tangent vectors with
values in `O`, the one that moves the frame `c` over the dual numbers to a frame with values in `O`,
if the section does so. -/
theorem exists_adjointValue_add_eq [Algebra.FiniteType k H] {d : ℕ}
    (e : Module.Basis (Fin d) k (adjointComodule k H)) (f : Hom φ P Q)
    {w : Q.rows (adjointCoeff e)} {ρ : Q →ₐ[k] L} {g : O →ₐ[k] L} {c : P →ₐ[k] DualNumber L}
    {α β : P →ₐ[k] DualNumber O} {u : tangentSpace k H L} (hc : ∀ a, (c a).fst = ρ (f.toAlgHom a))
    (hα : ∀ a, dualNumberMap g (α a) = c a + inr (ρ ((rowsEquivVertical e Q w).1 (f.toAlgHom a))))
    (hβ : (dualNumberMap g).comp β = P.act c (tangentPoint u))
    (h : ∀ b, α (algebraMap B P b) = β (algebraMap B P b)) (h' : ∀ a, (α a).fst = (β a).fst) :
    ∃ v, adjointValue e ρ w + tangentBaseChange g v = u := by
  obtain ⟨v, rfl⟩ := exists_act_tangentPoint_eq h h'
  have hα' : (dualNumberMap g).comp α = P.act c (tangentPoint (adjointValue e ρ w)) := by
    refine AlgHom.ext fun a ↦ (hα a).trans ?_
    have hf : (inlAlgHom k L).comp ((fstAlgHom k L).comp c) =
        ((inlAlgHom k L).comp ρ).comp f.toAlgHom := AlgHom.ext fun a ↦ congrArg inl (hc a)
    rw [act_tangentPoint, hf, ← f.act_comp]
    refine congrArg (c a + inr ·) ?_
    refine Eq.trans ?_ (congrArg snd (act_tangentPoint_adjointValue e ρ w (f.toAlgHom a))).symm
    simp
  refine ⟨v, tangentPoint_injective ((P.existsUnique_act_eq c _ fun b ↦
    (P.act_algebraMap c (tangentPoint u) b).symm).unique ?_ rfl)⟩
  rw [tangentPoint_add, P.act_mul, ← hα', tangentPoint_tangentBaseChange, ← P.comp_act, hβ]

section Derivations

open SatakeTheory.CoarseFunctor (IsTorsorDerivation dualHomOfDerivation)

variable {B'' : Type u} [CommRing B''] [Algebra k B''] {Q' : AffineTorsor k H B''}
  {χ : B' →ₐ[k] B''} {q : Hom φ P Q} {a : Hom χ Q Q'} {D : B →ₗ[k] B'} {δ : P →ₗ[k] Q}
  {τ : P →ₗ[k] Q'} {σ : Q →ₐ[k] O} {ρ : Q' →ₐ[k] L} {g : O →ₐ[k] L} {β : P →ₐ[k] DualNumber O}
  {c c' : P →ₐ[k] DualNumber L} {u : tangentSpace k H L}
  (hδ : IsTorsorDerivation q D δ)
  (hτ : IsTorsorDerivation (a.comp q (χ := χ.comp φ) fun _ ↦ rfl) (χ.toLinearMap ∘ₗ D) τ)
  (hρ : ∀ y, ρ (a.toAlgHom y) = g (σ y)) (hβ : (dualNumberMap g).comp β = P.act c (tangentPoint u))
  (hβσ : ∀ y, (β y).fst = σ (q.toAlgHom y))
  (hβD : ∀ b, (β (algebraMap B P b)).snd = σ (algebraMap B' Q (D b)))
  (hc : ∀ y, c' y = inl (ρ (a.toAlgHom (q.toAlgHom y))) + inr (ρ (τ y)))

include hτ hρ hβ hβσ hβD hc in
/-- The frames `c` and `c'` over the dual numbers lie over one point of the base. -/
theorem frame_algebraMap_eq (b : B) : c (algebraMap B P b) = c' (algebraMap B P b) := by
  have h := DFunLike.congr_fun hβ (algebraMap B P b)
  rw [AlgHom.comp_apply, P.act_algebraMap, dualNumberMap_apply, hβσ, hβD] at h
  rw [← h, hc, hρ, hτ.apply_algebraMap, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    ← a.map_algebraMap, hρ]

include hδ hρ hβ hβσ hβD hc in
/-- **The value in a frame of the difference of two derivations.** -/
theorem exists_adjointValue_add_eq_of_derivation [Algebra.FiniteType k H] {d : ℕ}
    (e : Module.Basis (Fin d) k (adjointComodule k H)) (h : c = c') {v : Q'.rows (adjointCoeff e)}
    (hv : ∀ y, (rowsEquivVertical e Q' v).1 (a.toAlgHom (q.toAlgHom y)) = a.toAlgHom (δ y) - τ y) :
    ∃ v', adjointValue e ρ v + tangentBaseChange g v' = u := by
  subst h
  let α : P →ₐ[k] DualNumber O :=
    dualHomOfDerivation (σ.comp q.toAlgHom) (σ.toLinearMap ∘ₗ δ) fun y z ↦ by simp [hδ.leibniz]
  have hα (y : P) : α y = inl (σ (q.toAlgHom y)) + inr (σ (δ y)) := rfl
  refine exists_adjointValue_add_eq e (a.comp q (χ := χ.comp φ) fun _ ↦ rfl) (α := α) (β := β)
    (c := c) (fun y ↦ ?_) (fun y ↦ ?_) hβ (fun b ↦ ?_) fun y ↦ ?_
  · simp only [hc, fst_add, fst_inl, fst_inr, add_zero]
    rfl
  · refine Eq.trans ?_ (congrArg (fun z ↦ c y + inr (ρ z)) (hv y).symm)
    rw [hc, hα, dualNumberMap_apply, map_sub, hρ, hρ]
    exact TrivSqZeroExt.ext (by simp) (by simp)
  · rw [hα]
    refine TrivSqZeroExt.ext ?_ ?_
    · simp [hβσ]
    · simp [hβD, hδ.apply_algebraMap]
  · rw [hα, hβσ]
    simp

end Derivations

end HopfAlgebra.AffineTorsor
