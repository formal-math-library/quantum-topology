import Canon.Lemmas.MainEquivalence.Parabolic.InducedModification

/-!
# Modifications in extremal position are induced from the Levi quotient

Let `P → M` be a map of affine groups with a section, and let `d` be the matrix of a representation
of `P` such that at the points where `d` is integral the factor in the kernel of `P → M` is
integral. If two torsors under `P` become the same over a larger base and the sections of the bundle
of `d` for the first are sections for the second, the second comes from its torsor under `M`.

## Main results

* `MainEquivalence.BoundsKernelPart`: the condition on the matrix `d`.
* `MainEquivalence.isInducedModification_of_rowsImage_le`: the modifications.
-/

noncomputable section

universe u

open HopfAlgebra LanglandsSpectral PositiveGradedBialgebra TensorProduct

namespace MainEquivalence

/-- The points of `P` at which the matrix `d` is integral are products of a point of `M` and an
integral point of the kernel of `P → M`. -/
def BoundsKernelPart {k H L : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing L]
    [HopfAlgebra k L] (i : H →ₐc[k] L) (r : L →ₐc[k] H) {n : ℕ} (d : Fin n → Fin n → H) : Prop :=
  ∀ {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra k K] {j : A →ₐ[k] K},
    Function.Injective j → ∀ p : Points k H K, (∀ a b, pointHom p (d a b) ∈ j.range) →
      ∃ g : Points k H A, Points.comap i (Points.comap r p) * pointsMap k H j g = p

variable {k H L S K : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing L]
  [HopfAlgebra k L] [CommRing S] [Algebra k S] [CommRing K] [Algebra k K] [Algebra S K]
  [IsScalarTower k S K] {i : H →ₐc[k] L} {r : L →ₐc[k] H} {n : ℕ} {d : Fin n → Fin n → H}
  {E E' : AffineTorsor k H S} {V V' : AffineTorsor k L S} {F : AffineTorsor k H K}
  {W : AffineTorsor k L K} [Algebra S W] [IsScalarTower S K W] [Algebra S F] [IsScalarTower S K F]
  {φ : AffineTorsor.Hom (IsScalarTower.toAlgHom k S K) E F}
  {φ' : AffineTorsor.Hom (IsScalarTower.toAlgHom k S K) E' F}
  {ψ : AffineTorsor.Hom (IsScalarTower.toAlgHom k S K) V W}
  {ψ' : AffineTorsor.Hom (IsScalarTower.toAlgHom k S K) V' W}
  (hSK : Function.Injective (algebraMap S K)) (hir : ∀ x, i (r x) = x)
  (hd : BoundsKernelPart i r d) (hc : FDComod.IsComatrix (k := k) d)
  (h : φ.rowsImage d ≤ φ'.rowsImage d)

include hSK hir hd hc h in
/-- Two reductions of modifications in bounded position differ by a regular twisted point, and the
torsors under `M` are in bounded position. -/
theorem exists_mapTwisted_eq_of_move_eq {σ : HomAlong i (AlgHom.id k S) E V}
    {σ' : HomAlong i (AlgHom.id k S) E' V'} {g : twistedPoints i r W}
    (hg : (σ'.map φ' ψ').move g = σ.map φ ψ) :
    (∃ g' : twistedPoints i r V', mapTwisted ψ' g' = g) ∧
      ψ.rowsImage (fun a b ↦ i (d a b)) ≤ ψ'.rowsImage fun a b ↦ i (d a b) := by
  have := V.isTorsor.faithfullyFlat
  have : IsScalarTower k S W.A := isScalarTower_torsor (K := K)
  have hψ' := ψ'.injective_toAlgHom hSK
  let j : V.A ⊗[S] V'.A →ₐ[k] V.A ⊗[S] W.A :=
    (Algebra.TensorProduct.map (AlgHom.id S V.A) ψ'.toBaseAlgHom).restrictScalars k
  have hj : Function.Injective j :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := V.A) ψ'.toBaseAlgHom.toLinearMap hψ'
  let x : V.A →ₐ[k] V.A ⊗[S] V'.A := (Algebra.TensorProduct.includeLeft (S := S)).restrictScalars k
  let x' : V'.A →ₐ[k] V.A ⊗[S] V'.A :=
    (Algebra.TensorProduct.includeRight (R := S) (A := V.A)).restrictScalars k
  let y' : W.A →ₐ[k] V.A ⊗[S] W.A :=
    (Algebra.TensorProduct.includeRight (R := S) (A := V.A)).restrictScalars k
  obtain ⟨y, m, hy, hm⟩ := exists_act_eq_includeRight ψ (AlgHom.id S V.A)
  have hy₁ : y.comp ψ.toAlgHom = j.comp x := AlgHom.ext fun v ↦ (hy v).trans (by simp [j, x])
  have hy₂ : y'.comp ψ'.toAlgHom = j.comp x' := AlgHom.ext fun v ↦ by simp [j, x']; rfl
  let u := pointsMap k H y' (g : Points k H W.A)
  have hp : F.act (y.comp (σ.map φ ψ).toAlgHom) (Points.comap i m * u⁻¹) =
      y'.comp (σ'.map φ' ψ').toAlgHom := by
    rw [F.act_mul, ← HomAlong.act_comp, hm, ← hg, HomAlong.move_toAlgHom, F.comp_act, ← F.act_mul,
      mul_inv_cancel, F.act_one]
  have hpd := pointHom_mem_range_of_rowsImage_le hc h (e := x.comp σ.toAlgHom)
    (e' := x'.comp σ'.toAlgHom)
    (by rw [AlgHom.comp_assoc, HomAlong.map_comp, ← AlgHom.comp_assoc, hy₁, AlgHom.comp_assoc])
    (by rw [AlgHom.comp_assoc, HomAlong.map_comp, ← AlgHom.comp_assoc, hy₂, AlgHom.comp_assoc]) hp
  obtain ⟨g', hg'⟩ := hd hj _ hpd
  have h1 : Points.comap r (Points.comap i m * u⁻¹) = m := by
    rw [map_mul, map_inv, ← Points.pointsMap_comap, g.2.1, map_one, inv_one, mul_one]
    exact Units.ext (WithConv.ext (AlgHom.ext fun a ↦ congrArg (pointHom m) (hir a)))
  rw [h1] at hg'
  refine ⟨exists_mapTwisted_eq_of_pointsMap_eq (T := V.A) hψ' (g' := g'⁻¹) ?_,
    rowsImage_le_of_pointHom_mem_range hSK hy hm fun a b ↦ ?_⟩
  · rw [map_inv]
    exact inv_eq_iff_eq_inv.1 (mul_left_cancel hg').symm
  · have h2 : Points.comap i m = Points.comap i m * u⁻¹ * pointsMap k H j g'⁻¹ := by
      rw [map_inv, ← hg', mul_inv_cancel_right]
    change pointHom (Points.comap i m) (d a b) ∈ j.range
    rw [h2, pointHom_mul, hc.1, map_sum]
    refine sum_mem fun c _ ↦ ?_
    rw [Algebra.TensorProduct.lift_tmul]
    exact mul_mem (hpd a c) ⟨_, rfl⟩

variable {p : HomAlong r (AlgHom.id k S) V E} {p' : HomAlong r (AlgHom.id k S) V' E'}
  {q : HomAlong r (AlgHom.id k K) W F}

include hSK hir hd hc h in
/-- **A modification in extremal position is induced from the Levi quotient.** -/
theorem isInducedModification_of_rowsImage_le
    (hσ : ∃ σ : HomAlong i (AlgHom.id k S) E V, σ.toAlgHom.comp p.toAlgHom = AlgHom.id k V.A)
    (hσ' : ∃ σ : HomAlong i (AlgHom.id k S) E' V', σ.toAlgHom.comp p'.toAlgHom = AlgHom.id k V'.A)
    (hq : q.toAlgHom.comp ψ.toAlgHom = φ.toAlgHom.comp p.toAlgHom)
    (hq' : q.toAlgHom.comp ψ'.toAlgHom = φ'.toAlgHom.comp p'.toAlgHom) :
    IsInducedModification i p φ ψ φ' ψ' ∧
      ψ.rowsImage (fun a b ↦ i (d a b)) ≤ ψ'.rowsImage fun a b ↦ i (d a b) := by
  obtain ⟨σ, hσ⟩ := hσ
  obtain ⟨σ', hσ'⟩ := hσ'
  have h1 {V₁ : AffineTorsor k L S} {E₁ : AffineTorsor k H S}
      {p₁ : HomAlong r (AlgHom.id k S) V₁ E₁} {σ₁ : HomAlong i (AlgHom.id k S) E₁ V₁}
      (h₁ : σ₁.toAlgHom.comp p₁.toAlgHom = AlgHom.id k V₁.A)
      {φ₁ : AffineTorsor.Hom (IsScalarTower.toAlgHom k S K) E₁ F}
      {ψ₁ : AffineTorsor.Hom (IsScalarTower.toAlgHom k S K) V₁ W}
      (hq : q.toAlgHom.comp ψ₁.toAlgHom = φ₁.toAlgHom.comp p₁.toAlgHom) :
      (σ₁.map φ₁ ψ₁).toAlgHom.comp q.toAlgHom = AlgHom.id k W.A := by
    refine algHom_ext_of_hom ψ₁ (fun b ↦ ?_) ?_
    · simp [HomAlong.map_algebraMap]
    · rw [AlgHom.comp_assoc, hq, ← AlgHom.comp_assoc, HomAlong.map_comp, AlgHom.comp_assoc, h₁]
      rfl
  obtain ⟨g, hg, -⟩ := q.existsUnique_move_eq (h1 hσ' hq') (h1 hσ hq)
  obtain ⟨⟨g', rfl⟩, hle⟩ := exists_mapTwisted_eq_of_move_eq hSK hir hd hc h hg
  exact ⟨⟨σ, σ'.move g', hσ, (HomAlong.map_move ..).trans hg⟩, hle⟩

end MainEquivalence
