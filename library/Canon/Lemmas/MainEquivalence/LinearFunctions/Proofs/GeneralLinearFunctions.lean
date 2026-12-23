import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.LinearCoordinates
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.FullSheaves
import Canon.Lemmas.MainEquivalence.Groups.VectorPairings
import Canon.Lemmas.MainEquivalence.LinearFunctions.Proofs.PairedFunctions
import Canon.Lemmas.MainEquivalence.LinearFunctions.Proofs.RepresentedFunctions

/-!
# Linear functions on matrices

Pairs of invertible matrices act on all matrices.  The linear functions on the quotient are the
pairs of a vector and a covector.  On the invertible part, the classifying stack of the general
linear group, their value is the evaluation.

## Main result

* `MainEquivalence.IsGeneralLinear.exists_linearFunctions`
-/

universe u

open CategoryTheory Limits MonoidalCategory DerivedGeometry DerivedGeometry.Prestack HopfAlgebra
  LanglandsSpectral SatakeTheory SatakeTheory.DerivedFoundations SatakeTheory.MainEquivalence
  Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {B Z : Prestack k} {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {η₀ : classifyingPoints k H ⟶ B.obj} {n : ℕ}
  {u : Fin n → Fin n → H} {f : Z ⟶ prod B B}

attribute [local instance] additiveColours additive_colourPullback in
/-- **The linear functions on matrices**, with their value on the invertible part. -/
theorem IsGeneralLinear.exists_linearFunctions (hη : IsClassifyingStack k H η₀)
    (hu : IsGeneralLinear (k := k) u) {G : _} (hG : IsRealisation η₀ G) {W W' : FDComod.{u, u} k H}
    (b : Module.Basis (Fin n) k W)
    (hb : ∀ i j, FDComod.coeff W b i j = HopfAlgebra.antipode k (u j i)) [ExactPairing W' W]
    {ζ : (ClassicalPrestack.quotient (affineAction hu.coaction)).animatedPoints ⟶ Z.obj}
    (h : IsAffineQuotient (productClassifyingMap η₀ η₀) hu.coaction ζ f) {g : B ⟶ Z}
    (hgf : g ≫ f = prod.lift (𝟙 B) (𝟙 B))
    (hg : ∀ {V : FDComod.{u, u} k (H ⊗[k] H)} {E : sheafColours (prod B B)},
      IsRepresentationClass (productClassifyingMap η₀ η₀) (degreeZero V) (toSkeleton E) →
        ∀ κ κ' : 𝟙_ _ ⟶ (colourPullback f).obj E,
          (colourPullback g).map κ = (colourPullback g).map κ' → κ = κ') :
    let N := (colourPullback (prod.fst B B)).obj (hG.sheaves.obj W) ⊗
      (colourPullback (prod.snd B B)).obj (hG.sheaves.obj W')
    let p := pointSlice.toBase (prod B B)
      ((productClassifyingMap η₀ η₀).left.app _ (trivialTorsor k (H ⊗[k] H)))
    let q := strictPullback.fst p f h.leftFibrations_points
    ∃ (α : (colourPullback f).obj N ⟶ 𝟙_ _) (e : Fin n × Fin n → (𝟙_ _ ⟶ (colourPullback p).obj N)),
      eqToHom (colourPullback_obj_of_comp hgf N) ≫ (colourPullback g).map α ≫ η (colourPullback g) =
          pairValue hG.sheaves (Prestack.prod.lift_fst _ _) (Prestack.prod.lift_snd _ _) (ε_ W' W) ∧
        Nonempty (IsColimit (Cofan.mk _ e)) ∧ HasCoordinates (colourPullback q) fun j =>
          ε (colourPullback q) ≫ (colourPullback q).map (e j) ≫
            restrictFunctions (strictPullback.condition p f h.leftFibrations_points).symm α := by
  intro N p q
  have : Algebra.FiniteType k (H ⊗[k] H) := .trans (S := H) inferInstance inferInstance
  have hη' := isClassifyingStack_productClassifyingMap hη hη
  obtain ⟨b', hb'⟩ := exists_dualBasis b hb (BraidedCategory.exactPairing_swap W' W)
  obtain ⟨w, hw, hw'⟩ := hu.exists_hom_functionComodule_of_basis b b' hb hb'
  have hN := isRepresentationClass_tensor_sheaves hη hG W W'
  have he (j) : w.1 (b.tensorProduct b' j) = MvPolynomial.X j :=
    (congrArg w.1 (b.tensorProduct_apply' b' j)).trans (hw _ _)
  obtain ⟨α₀, e₀, ⟨he₀⟩, hα₀⟩ := h.exists_coordinates hη' he hw'
    (show IsRepresentationClass (productClassifyingMap η₀ η₀)
      (inDegreeZero (FDComod.externalTensor W W').toComod) (toSkeleton N) from hN)
  have := hG.full_sheaves
  obtain ⟨φ, hφ⟩ := exists_pairValue_eq hG.sheaves (Prestack.prod.lift_fst (𝟙 B) (𝟙 B))
    (Prestack.prod.lift_snd (𝟙 B) (𝟙 B)) (eqToHom (colourPullback_obj_of_comp hgf N) ≫
      (colourPullback g).map α₀ ≫ η (colourPullback g))
  have hφ₀ : n ≠ 0 → φ ≠ 0 := by
    rintro hn rfl
    have : NeZero n := ⟨hn⟩
    have := hG.additive_sheaves
    have h₁ : eqToHom (colourPullback_obj_of_comp hgf N) ≫ (colourPullback g).map α₀ ≫
        η (colourPullback g) = 0 := by
      rw [← hφ]
      simp [pairValue]
    have h₂ : (colourPullback g).map α₀ = (colourPullback g).map 0 := by
      rw [Functor.map_zero]
      refine (cancel_epi (eqToHom (colourPullback_obj_of_comp hgf N))).1
        ((cancel_mono (η (colourPullback g))).1 ?_)
      rw [Category.assoc, h₁, comp_zero, zero_comp]
    have h₃ : α₀ = 0 := injective_map_linearFunctions hη' hg hN h₂
    exact hα₀.ne_zero id_unit_trivialTorsor_ne_zero (0, 0) (by simp [h₃, restrictFunctions])
  obtain ⟨s, hs⟩ := exists_whiskerRight_comp_eq b hb hu hφ₀
  let t : N ≅ N := whiskerRightIso ((hG.sheaves ⋙ colourPullback (prod.fst B B)).mapIso s.symm) _
  refine ⟨(colourPullback f).map t.hom ≫ α₀, fun j => e₀ j ≫ (colourPullback p).map t.inv,
    ?_, ⟨he₀.ofIsoColimit (Cofan.ext ((colourPullback p).mapIso t.symm) fun j => rfl)⟩, ?_⟩
  · have h₁ : s.inv ▷ W' ≫ φ = ε_ W' W := by rw [← hs, inv_hom_whiskerRight_assoc]
    have h₂ := (eqToHom (SatakeTheory.MainEquivalence.colourPullback_eq_comp hgf)).naturality t.hom
    rw [eqToHom_app] at h₂
    rw [← h₁, pairValue_whiskerRight_comp, hφ, Functor.map_comp, Category.assoc]
    exact ((reassoc_of% h₂) _).symm
  · refine cast (congrArg (HasCoordinates _) (funext fun j => ?_)) hα₀
    refine Eq.symm ((matrixFunction_comp (strictPullback.condition p f h.leftFibrations_points)
      (e₀ j ≫ (colourPullback p).map t.inv) t.hom α₀).trans (congrArg (matrixFunction
        (strictPullback.condition p f h.leftFibrations_points) · α₀) ?_))
    simp [← Functor.map_comp]

end MainEquivalence

end
