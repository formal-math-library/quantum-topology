import Canon.Lemmas.MainEquivalence.DeepBundles.Proofs.SmallerWeights

/-!
# Lowest values of the weights of representations of the dual group

Let `μ` be the highest weight of an irreducible representation of the dual group.  At the highest
weight of a fundamental representation for a Borel subgroup where `μ` is antidominant, no weight of
the representation is smaller than `μ`.

## Main results

* `MainEquivalence.exists_toLinearMap_eq`: the Weyl group moves the weights of a stable set.
* `HopfAlgebra.CellDatum.FundamentalRep.apply_le_of_weightSpace_ne_bot`: the lowest value.
-/

noncomputable section

universe u

open CategoryTheory RootPairing

namespace MainEquivalence

/-- **The Weyl group moves the weights of a stable set.** -/
theorem exists_toLinearMap_eq {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    {P : RootPairing ι ℤ X Y} {b : P.Base} {S : Set X}
    (hS : ∀ i ∈ b.support, ∀ x ∈ S, P.reflection i x ∈ S) {w : Y ≃ₗ[ℤ] Y}
    (hw : w ∈ b.coweightWeyl) {x : X} (hx : x ∈ S) :
    ∃ y ∈ S, ∀ l, P.toLinearMap y (w l) = P.toLinearMap x l := by
  have h {i : ι} (hi : i ∈ b.support) {x : X} (hx : x ∈ S) :
      ∃ y ∈ S, ∀ l, P.toLinearMap y (P.coreflection i l) = P.toLinearMap x l := by
    refine ⟨_, hS i hi x hx, fun l ↦ ?_⟩
    have h₁ : P.toLinearMap x (P.coroot i) = P.coroot' i x := rfl
    have h₂ : P.root' i (P.coroot i) = 2 := P.root_coroot_two i
    rw [toLinearMap_reflection, coreflection_apply, map_sub, map_sub, map_smul, map_smul, h₁, h₂,
      smul_eq_mul, smul_eq_mul]
    ring
  induction hw using Subgroup.closure_induction'' generalizing x with
  | mem w hw =>
    obtain ⟨i, hi, rfl⟩ := hw
    exact h hi hx
  | inv_mem w hw =>
    obtain ⟨i, hi, rfl⟩ := hw
    exact P.coreflection_inv i ▸ h hi hx
  | one => exact ⟨x, hx, fun _ ↦ rfl⟩
  | mul f g _ _ hf hg =>
    obtain ⟨y, hy, h₁⟩ := hg hx
    obtain ⟨z, hz, h₂⟩ := hf hy
    exact ⟨z, hz, fun l ↦ (h₂ _).trans (h₁ l)⟩

end MainEquivalence

namespace HopfAlgebra.CellDatum.FundamentalRep

variable {k H Λ ι : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Finite ℤ Λ]
  [Module.Free ℤ Λ] {D : CellDatum k H ι Λ (Λ →+ ℤ)} [Finite ι] [D.P.IsReduced] {b : D.P.Base}
  {i : ι} {n : ℕ} (U : D.FundamentalRep b i n) (hH : IsReductive k H) {P : Pinning k H Λ}
  (hD : D.torus = P.torus) (hev : ∀ x l, D.P.toLinearMap x l = l x)
  (R : RootDecomposition P.torus D.P) {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)] (hHd : IsReductive k Hd)
  {Pd : Pinning k Hd (Module.Dual ℤ Λ)} (hdual : P.IsDual Pd)

include hH hD hev R hHd hdual

/-- **The highest weight of an irreducible representation of the dual group** is the least one on
the highest weight of a fundamental representation for a Borel subgroup where it is antidominant. -/
theorem apply_le_of_weightSpace_ne_bot {μ : Module.Dual ℤ Λ}
    (hμ : ∀ j ∈ b.support, μ (D.P.root j) ≤ 0) {V : FDComod.{u, u} k Hd} [Simple V]
    (hV : Pd.IsHighestWeight V μ) {ν : Module.Dual ℤ Λ}
    (hν : FDComod.weightSpace Pd.torus V ν ≠ ⊥) : μ (U.weight 0) ≤ ν (U.weight 0) := by
  have := hH.1
  have : Algebra.FiniteType k H := inferInstance
  obtain ⟨b', -, hb, -⟩ := BorelTorus.exists_base_of_torus_eq (P' := P.toBorelTorus) R rfl
  have hS j hj x := U.reflection_mem hH hD hb (j := j) hj (x := x)
  obtain ⟨w, hw, hd⟩ := b'.exists_isDominantCoweight_apply ν.toAddMonoidHom
  obtain ⟨y, hy, e⟩ := MainEquivalence.exists_toLinearMap_eq hS hw ⟨0, rfl⟩
  obtain ⟨_, ⟨p, rfl⟩, h⟩ := MainEquivalence.exists_toLinearMap_le hS (Set.finite_range _) hd
    (hdual.sub_mem_corootCone hH hev hb hHd (m := (w ν.toAddMonoidHom).toIntLinearMap) hV
      ((hdual.weightSpace_ne_bot_iff hH hev hb hHd hw _).2 hν)) hy
  rw [e, hev, hev] at h
  exact (U.apply_le hμ p).trans h

end HopfAlgebra.CellDatum.FundamentalRep

end
