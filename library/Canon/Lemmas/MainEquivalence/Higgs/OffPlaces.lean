import Canon.Lemmas.MainEquivalence.Higgs.FrameValues
import Canon.Lemmas.MainEquivalence.Higgs.LocalClasses

/-!
# The class of a bundle changed by a loop off the point

Let a bundle be changed at a point `x` by a loop over the dual numbers.  On a chart of the curve the
class of the new bundle is a section of the adjoint bundle over the field of rational functions: the
difference of a lift of the derivation `ε ↦ 1` and the lift that is constant off `x`.  This section
is regular at all places off `x`.

## Main results

* `ClassicalLanglands.Glueing.mem_generatedLattice`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open AlgebraicSet BeilinsonDrinfeldGrassmannian CurveField HopfAlgebra LaurentSeries TensorProduct
open SatakeTheory.CoarseFunctor
open scoped MonObj

namespace ClassicalLanglands.Glueing

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
  {X : Over (Spec (CommRingCat.of k))} {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage x)} {ht : IsUniformizerAt x t} {A : Type u} [CommRing A]
  [Algebra k A] {j : (Spec (.of A)).asOver (Spec (.of k)) ⟶ X}
  [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]
  {P : OffPoint (LanglandsStatement.hopfGroup k H) (pointCover ht)} {E : Glueing P}
  {N₁ : AffineTorsor k H (P.algebra ⊗[k] A)} {N₂ : AffineTorsor k H (DualNumber P.algebra ⊗[k] A)}
  {e₁ : N₁.torsor.tot ⟶ E.torsor.tot}
  {g : (pointCover ht).meet.obj (op (dualNumbers P.algebra)) ⟶ LanglandsStatement.hopfGroup k H}
  {F : Glueing ((P.push (toDualNumbers P.algebra)).move g)} {f₂ : N₂.torsor.tot ⟶ F.torsor.tot}
  {q : AffineTorsor.Hom (Algebra.TensorProduct.map (TrivSqZeroExt.fstHom k P.algebra P.algebra)
    (AlgHom.id k A)) N₂ N₁}
  {K S : Type u} [Field K] [Algebra k K] {Q : AffineTorsor k H K}
  {χ : P.algebra ⊗[k] A →ₐ[k] K} {d : ℕ} (e : Module.Basis (Fin d) k (adjointComodule k H))

/-- **The class is regular off the point.** -/
theorem mem_generatedLattice
    (w : (pointCover ht).meet.map (ofDualNumbers P.algebra).op ≫ g = 1)
    (h₁ : IsBaseChange N₁.torsor E.torsor (prodChart j P.algebra) e₁)
    (h₂ : IsBaseChange N₂.torsor F.torsor (prodChart j (DualNumber P.algebra)) f₂)
    (hq : q.specMap ≫ f₂ = e₁ ≫ (F.hom E (OffPoint.moveTo P.ofConstant w)).torsor.hom)
    {a : AffineTorsor.Hom χ N₁ Q} {τ : N₂ →ₗ[k] Q}
    (hτ : IsTorsorDerivation (a.comp q (χ := χ.comp (Algebra.TensorProduct.map
      (TrivSqZeroExt.fstHom k P.algebra P.algebra) (AlgHom.id k A))) fun _ ↦ rfl) (χ.toLinearMap ∘ₗ
        ((TrivSqZeroExt.sndHom P.algebra P.algebra).restrictScalars k).rTensor A) τ)
    (hτc : IsConstantDerivation e₁ f₂ q a.toAlgHom τ) {δ : N₂ →ₗ[k] N₁}
    (hδ : IsTorsorDerivation q
      (((TrivSqZeroExt.sndHom P.algebra P.algebra).restrictScalars k).rTensor A) δ)
    {v : Q.rows (adjointCoeff e)} (hv : ∀ y, (AffineTorsor.rowsEquivVertical e Q v).1
      (a.toAlgHom (q.toAlgHom y)) = a.toAlgHom (δ y) - τ y)
    {L : Type*} [Field L] [Algebra L K] {z : Place L K} {χ' : P.algebra ⊗[k] A →+* z.ring}
    (hχ : ∀ b, (χ' b : K) = χ b) (hz : ∀ p : PrimeSpectrum z.ring, j.left (p.comap (χ'.comp
      (Algebra.TensorProduct.includeRight (R := k)).toRingHom)) ≠ ratPointImage x) :
    letI := AffineTorsor.constantsModule (c := adjointCoeff e) L Q
    v ∈ generatedLattice (fun u : N₁.rows (adjointCoeff e) ↦ a.mapRows u) z := by
  let _ := AffineTorsor.constantsModule (c := adjointCoeff e) L Q
  let _ : Algebra k z.ring := (χ'.comp (algebraMap k (P.algebra ⊗[k] A))).toAlgebra
  let χ₁ : P.algebra ⊗[k] A →ₐ[k] z.ring := { χ' with commutes' _ := rfl }
  let i : z.ring →ₐ[k] K :=
    { z.ring.subtype with commutes' c := (hχ _).trans (χ.commutes c) }
  let b := N₁.baseChangeHom χ₁
  obtain ⟨f, hf, -⟩ := b.existsUnique_extend (χ := i) (fun b ↦ (hχ b).symm) a
  have hf' (y : N₁) : f.toAlgHom (b.toAlgHom y) = a.toAlgHom y := DFunLike.congr_fun hf y
  obtain ⟨τ', hτ', hτc'⟩ := exists_isConstantDerivation_chart w h₁ h₂ hq b hz
  have h (y : N₂) : τ y = f.toAlgHom (τ' y) := by
    refine LinearMap.congr_fun (hτc.eq h₂ (hf ▸ hτc'.comp f.toAlgHom) fun b ↦ ?_) y
    exact (hτ.apply_algebraMap b).trans ((congrArg f.toAlgHom (hτ'.apply_algebraMap b)).trans
      ((f.map_algebraMap _).trans (congrArg (algebraMap K Q) (hχ _)))).symm
  have hc : FDComod.IsComatrix (k := k) (adjointCoeff e) :=
    (FDComod.isComatrix_coeff (adjointComodule k H) e).transpose_antipode
  obtain ⟨u, rfl⟩ := (hδ.postcomp (g' := b) (e := b.comp q (χ := χ₁.comp (Algebra.TensorProduct.map
    (TrivSqZeroExt.fstHom k P.algebra P.algebra) (AlgHom.id k A))) fun _ ↦ rfl)
      fun _ ↦ rfl).exists_mapRows_eq e hτ' f (v := v) fun y ↦ by
    have h₃ := hv y
    rw [← hf', ← hf', h, ← map_sub] at h₃
    exact h₃
  have hr : (fun u : N₁.rows (adjointCoeff e) ↦ a.mapRows u) = fun u ↦ f.mapRows (b.mapRows u) :=
    funext fun u ↦ Subtype.ext (funext fun i ↦ (hf' _).symm)
  exact hr ▸ f.mapRows_mem_generatedLattice b (fun b ↦ b.2) hc u

end ClassicalLanglands.Glueing
