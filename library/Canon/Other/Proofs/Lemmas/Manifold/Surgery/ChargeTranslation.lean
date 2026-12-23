import Canon.Other.Proofs.Lemmas.Manifold.Surgery.CoresLinkingValue
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.Spider
import Canon.Other.Proofs.Manifold.Torsion.SubdivisionEuler

/-!
# The charge and the translation of Euler structures

Two integer vectors are each twice an invariant less one constant, and the invariants differ,
modulo the linking matrix, by the linking vector of the quotient of two Euler structures. Then
the first vector is the second plus twice the linking vector of the translation between the
structures, up to twice the image of the linking matrix.

## Main results

* `Canon.SpatialFramedLink.IsMeridianLift.exists_charge_translation`
-/

noncomputable section

open Set Topology Matrix
open scoped Manifold ContDiff

namespace Canon.SpatialFramedLink

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CWComplex (univ : Set M)] [RelCWComplex.Finite (univ : Set M)]
  {o : ManifoldOrientation (𝓡 3) M} {F : SpatialFramedLink}
  {τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
  {σ : Fin F.numComponents → ℝ × ℂ → M} {a : Fin F.numComponents → ℂ}
  {c : singularHomology 1 M →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}

omit [T2Space M] [RelCWComplex.Finite (univ : Set M)] in
/-- If `k = 2 I - d` and `k₀ = 2 I₀ - d`, and `I - I₀` is modulo the linking matrix the linking
vector of the quotient of `E` by `e₀`, then `e₀` is translated to `E` by a class with linking
vector `l` and `k = k₀ + 2 l` up to twice the image of the linking matrix. -/
theorem IsMeridianLift.exists_charge_translation [PathConnectedSpace M]
    (ha : F.IsMeridianLift ψ c a) (hτ : F.toLink.HasTubeFramings τ F.framingNumber)
    (g : F.toLink.IsSurgeryGluing o τ ψ σ)
    {f : singularHomology 1 M →+
      (Fin F.numComponents → ℤ) ⧸ F.linkingMatrix.mulVecLin.range.toAddSubgroup}
    (hf : ∀ z : singularCycles ↥(tubeCores σ)ᶜ 0,
      f (singularHomologyMap 1 (coresInclusion σ) (cycleClass _ 0 z)) =
        QuotientAddGroup.mk fun i => evalChain (g.coresLinkingCocycle i) z.1)
    (X' : CellularSubdivision M) {E e₀ : EulerStructure X'.Space} (x : M)
    {k k₀ I I₀ d : Fin F.numComponents → ℤ} (hk : ∀ j, k j = 2 * I j - d j)
    (hk₀ : ∀ j, k₀ j = 2 * I₀ j - d j)
    (hI : (QuotientAddGroup.mk I :
        (Fin F.numComponents → ℤ) ⧸ F.linkingMatrix.mulVecLin.range.toAddSubgroup) =
      QuotientAddGroup.mk I₀ +
        f (show singularHomology 1 M from EulerStructure.quotient (X := X'.Space) E e₀)) :
    ∃ (h : Abelianization (FundamentalGroup M x)) (l n : Fin F.numComponents → ℤ),
      (let x' : X'.Space := x
        let h' : Abelianization (FundamentalGroup X'.Space x') := h
        h' • e₀ = E) ∧
      c (hurewiczHom x (Additive.ofMul h)) =
        ∑ j, l j • (QuotientAddGroup.mk (a j) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) ∧
      ∀ j, k j = k₀ j + 2 * l j + 2 * ∑ i, F.linkingMatrix j i * n i := by
  let x' : X'.Space := x
  obtain ⟨h, hh⟩ := EulerStructure.exists_smul_eq (x := x') e₀ E
  set q : singularHomology 1 M := EulerStructure.quotient (X := X'.Space) E e₀
  have hq : hurewiczHom x (Additive.ofMul (show Abelianization (FundamentalGroup M x) from h)) =
      q := by
    show hurewiczHom x' (Additive.ofMul h) = EulerStructure.quotient (X := X'.Space) E e₀
    rw [← hh, EulerStructure.smul_def, EulerStructure.quotient_vadd]
  obtain ⟨l, hl⟩ := QuotientAddGroup.mk_surjective (f q)
  rw [← hl, ← QuotientAddGroup.mk_add] at hI
  obtain ⟨n, hn⟩ := QuotientAddGroup.eq.1 hI
  refine ⟨h, l, -n, hh, by rw [hq]; exact ha.apply_eq_of_coresLinking hτ g hf hl.symm, fun j => ?_⟩
  have hj := congrFun hn j
  simp only [mulVecLin_apply, mulVec, dotProduct, Pi.add_apply, Pi.neg_apply] at hj
  simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
  rw [hk, hk₀, hj]
  ring

end Canon.SpatialFramedLink

end
