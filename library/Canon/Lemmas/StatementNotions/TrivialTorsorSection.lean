import Canon.ClassicalLanglands.TorsorBundle
import Canon.Lemmas.ClassicalLanglands.BunG.Automorphism.AdjointPoint
import Canon.Lemmas.ClassicalLanglands.BunDeterminant.PointEval
import Canon.Lemmas.StatementNotions.AdjointBracket

/-!
# Sections of the adjoint bundle of a trivial torsor

On `Y × G` the function `(y, u) ↦ Ad(u⁻¹) ξ` is equivariant, so every tangent vector `ξ` is the
value at the unit of a section of the adjoint bundle.

## Main results

* `StatementNotions.exists_section_of_trivialisation`: that section.
* `StatementNotions.exists_trivial_pair`: two of them on the trivial torsor over a point.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry TensorProduct
open HopfAlgebra ClassicalLanglands WithConv
open scoped MonObj

namespace StatementNotions

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H]
  {Y : Over (Spec (CommRingCat.of k))}
  (P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y)

omit [Algebra.FiniteType k H] in
/-- Multiplying the coordinate of the group by the pulled back inverse of `φ`. -/
theorem points_mul_inverse
    (φ : P.tot ⟶ (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))
    (hφ : P.act ≫ φ = (fst _ _ ≫ φ) * snd _ _) :
    Points.ofAlgHom k H ((globalMap (snd P.tot
        ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))).comp (toSpecSections H)) *
      Points.ofAlgHom k H ((globalMap P.act).comp ((globalPointsEquiv P.tot).symm φ⁻¹).ofConv) =
    Points.ofAlgHom k H ((globalMap (fst P.tot
        ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))).comp
          ((globalPointsEquiv P.tot).symm φ⁻¹).ofConv) := by
  refine Units.ext ?_
  rw [Units.val_mul, Points.val_ofAlgHom, Points.val_ofAlgHom, Points.val_ofAlgHom]
  refine (globalPointsEquiv _).injective ?_
  rw [map_mul, ← comp_globalPointsEquiv, ← comp_globalPointsEquiv, ← comp_globalPointsEquiv,
    MulEquiv.apply_symm_apply]
  erw [globalPointsEquiv_toSpecSections, Category.comp_id]
  rw [GrpObj.comp_inv, GrpObj.comp_inv, hφ, mul_inv_rev, mul_inv_cancel_left]

/-- A map `φ` to the group with `φ (p g) = φ p · g` carries `Ad(φ⁻¹) ξ` to a section of `ad P`:
its form at `x` is the pullback along `φ⁻¹` of the conjugated form of `ξ`. -/
theorem exists_section_of_trivialisation
    (φ : P.tot ⟶ (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))
    (hφ : P.act ≫ φ = (fst _ _ ≫ φ) * snd _ _) (ξ : PointDerivation k H) :
    ∃ s : Γ(P.adjointBundle, ⊤), ∀ x, totalFunctions P (sectionForm (P.sectionFunction s) x) =
      ((globalPointsEquiv P.tot).symm φ⁻¹).ofConv (conjugatedForm ξ x) := by
  let ψ := AlgEquiv.ofBijective (totalFunctions P) (bijective_totalFunctions P)
  let q₀ : H →ₐ[k] globalFunctions P.tot := ((globalPointsEquiv P.tot).symm φ⁻¹).ofConv
  let q : H →ₐ[k] totalSections Y.hom P.proj.left ⊤ := ψ.symm.toAlgHom.comp q₀
  let z : totalSections Y.hom P.proj.left ⊤ ⊗[k] PointDerivation k H :=
    TensorProduct.comm k (PointDerivation k H) _
      (q.toLinearMap.lTensor (PointDerivation k H) (adjointCoact k H ξ))
  have hform : ∀ x, sectionForm (H := H) z x = q (conjugatedForm ξ x) := fun x => by
    rw [← evalTensor_adjointCoact]
    show evalTensor k H _ ((TensorProduct.comm k _ _) z) x = _
    simp only [z, TensorProduct.comm_comm]
    induction adjointCoact k H ξ with
    | zero => simp
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
    | tmul ν a => simp
  have htot : ∀ x, totalFunctions P (q x) = q₀ x := fun x => ψ.apply_symm_apply _
  let W := P.tot ⊗ ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))
  let Pm : H →ₐ[k] globalFunctions W := (globalMap (fst _ _)).comp q₀
  let Am : H →ₐ[k] globalFunctions W := (globalMap P.act).comp q₀
  let γ : H →ₐ[k] globalFunctions W := (globalMap (snd _ _)).comp (toSpecSections H)
  have hγA := points_mul_inverse P φ hφ
  have key : ∀ x, Pm (conjugatedForm ξ x) =
      LinearMap.mul' k _ (TensorProduct.map (Am.toLinearMap ∘ₗ conjugatedForm ξ) γ.toLinearMap
        (conjugationAlgHom k H x)) := by
    let R := globalFunctions W
    let L : H ⊗[k] R →ₗ[k] R :=
      (TensorProduct.lid k R).toLinearMap ∘ₗ (PointDerivation.toForm k H ξ).rTensor R
    have hL : ∀ (m : H →ₐ[k] R) (w : H ⊗[k] H),
        L (Algebra.TensorProduct.map (AlgHom.id k H) m w) =
          m (TensorProduct.lid k H ((PointDerivation.toForm k H ξ).rTensor H w)) := fun m w => by
      induction w with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul a b => simp [L]
    have hmul : ∀ (u : H ⊗[k] R) (b : R), L (u * ((1 : H) ⊗ₜ[k] b)) = L u * b := fun u b => by
      induction u with
      | zero => simp
      | add a c ha hc => simp only [add_mul, map_add, ha, hc]
      | tmul a c => simp [L]
    let θ : H ⊗[k] H →ₐ[k] H ⊗[k] R :=
      Algebra.TensorProduct.lift
        ((Algebra.TensorProduct.map (AlgHom.id k H) Am).comp (conjugationAlgHom k H))
        (Algebra.TensorProduct.includeRight.comp γ) fun _ _ => Commute.all _ _
    have hθ : θ.comp (conjugationAlgHom k H) =
        (Algebra.TensorProduct.map (AlgHom.id k H) Pm).comp (conjugationAlgHom k H) := by
      let p : (H →ₐ[k] H ⊗[k] R) → Points k H (H ⊗[k] R) := Points.ofAlgHom k H
      let iR : R →ₐ[k] H ⊗[k] R := Algebra.TensorProduct.includeRight
      have hm : ∀ m : H →ₐ[k] R, p ((Algebra.TensorProduct.map (AlgHom.id k H) m).comp
          (conjugationAlgHom k H)) =
            p (iR.comp m) * p Algebra.TensorProduct.includeLeft * (p (iR.comp m))⁻¹ := fun m => by
        have hl : (Algebra.TensorProduct.map (AlgHom.id k H) m).comp
            Algebra.TensorProduct.includeLeft = Algebra.TensorProduct.includeLeft :=
          AlgHom.ext fun a => by simp
        have hr : (Algebra.TensorProduct.map (AlgHom.id k H) m).comp
            Algebra.TensorProduct.includeRight = iR.comp m := AlgHom.ext fun a => by simp [iR]
        simp only [p]
        rw [comp_conjugationAlgHom, hl, hr]
      have hP : p (iR.comp γ) * p (iR.comp Am) = p (iR.comp Pm) := by
        simp only [p, ← Points.pointsMap_ofAlgHom', ← map_mul]
        exact congrArg _ hγA
      have hl : θ.comp Algebra.TensorProduct.includeLeft =
          (Algebra.TensorProduct.map (AlgHom.id k H) Am).comp (conjugationAlgHom k H) :=
        AlgHom.ext fun a => by simp [θ]
      have hr : θ.comp Algebra.TensorProduct.includeRight = iR.comp γ :=
        AlgHom.ext fun a => by simp [θ, iR]
      have e : p (θ.comp (conjugationAlgHom k H)) =
          p ((Algebra.TensorProduct.map (AlgHom.id k H) Pm).comp (conjugationAlgHom k H)) := by
        rw [hm, ← hP]
        simp only [p]
        rw [comp_conjugationAlgHom, hl, hr]
        show p _ * p ((Algebra.TensorProduct.map (AlgHom.id k H) Am).comp _) * (p _)⁻¹ = _
        rw [hm]
        simp only [p]
        group
      have e' := congrArg (fun g : Points k H (H ⊗[k] R) => g.val.ofConv) e
      simpa [p, Points.val_ofAlgHom] using e'
    intro x
    rw [conjugatedForm_apply, ← hL]
    refine (congrArg L (DFunLike.congr_fun hθ x).symm).trans ?_
    rw [AlgHom.comp_apply]
    induction conjugationAlgHom k H x with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b =>
      have hab : θ (a ⊗ₜ b) = Algebra.TensorProduct.map (AlgHom.id k H) Am
          (conjugationAlgHom k H a) * ((1 : H) ⊗ₜ[k] γ b) := by
        simp [θ]
      rw [hab, hmul, hL]
      rfl
  have hmem : z ∈ ClassicalLanglands.equivariantSections Y.hom P.proj.left P.schemeAct
      P.schemeAct_proj (adjointComodule k H) ⊤ := by
    refine (mem_equivariantSections_adjoint_iff _ _ _ _ ⊤ _).2 fun x => ?_
    have hact : ∀ w : H ⊗[k] H, actPairing Y.hom P.proj.left P.schemeAct P.schemeAct_proj ⊤
        (sectionForm (H := H) z) w = productComparison P (LinearMap.mul' k _
          (TensorProduct.map (Am.toLinearMap ∘ₗ conjugatedForm ξ) γ.toLinearMap w)) := fun w => by
      induction w with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul a b =>
        simp only [actPairing, LinearMap.comp_apply, TensorProduct.map_tmul,
          LinearMap.mul'_apply, map_mul, AlgHom.toLinearMap_apply, hform,
          ← productComparison_act, ← productComparison_snd, htot, Am, γ, AlgHom.comp_apply]
        rfl
    rw [hact, ← key, hform, ← productComparison_fst, htot]
    rfl
  refine ⟨(⟨z, hmem⟩ : ClassicalLanglands.equivariantSections Y.hom P.proj.left P.schemeAct
    P.schemeAct_proj (adjointComodule k H) ⊤), fun x => ?_⟩
  exact (congrArg (totalFunctions P) (hform x)).trans (htot _)

/-- At the unit the conjugated form is the vector. -/
theorem counit_conjugatedForm (ξ : PointDerivation k H) (x : H) :
    Coalgebra.counit (R := k) (conjugatedForm ξ x) = PointDerivation.toForm k H ξ x := by
  have h := congrArg (fun z => evalTensor k H k z x)
    (LinearMap.congr_fun (adjointCoact_counit k H) ξ)
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
    evalTensor_tmul, smul_eq_mul, mul_one] at h
  rw [← h, ← evalTensor_adjointCoact]
  induction adjointCoact k H ξ with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | tmul a b => simp

/-- Any two tangent vectors are the values at the unit of sections of the adjoint bundle of the
trivial torsor over a point. -/
theorem exists_trivial_pair (ξ ν : PointDerivation k H) :
    ∃ (P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) (pointBase k))
      (σ : pointBase k ⟶ P.tot)
      (φ : P.tot ⟶ (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))
      (s s' : Γ(P.adjointBundle, ⊤)), σ ≫ φ = 1 ∧
      (∀ x, totalFunctions P (sectionForm (P.sectionFunction s) x) =
        ((globalPointsEquiv P.tot).symm φ⁻¹).ofConv (conjugatedForm ξ x)) ∧
      ∀ x, totalFunctions P (sectionForm (P.sectionFunction s') x) =
        ((globalPointsEquiv P.tot).symm φ⁻¹).ofConv (conjugatedForm ν x) := by
  let G := (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))
  have : Flat G.hom := (HasRingHomProperty.Spec_iff (P := @Flat)).2
    (RingHom.flat_algebraMap_iff.2 (inferInstanceAs (Module.Flat k H)))
  have : LocallyOfFinitePresentation G.hom :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).2
      (RingHom.finitePresentation_algebraMap.2
        (Algebra.FinitePresentation.of_finiteType.1 inferInstance))
  let P := SchemeTorsor.trivial G (pointBase k)
  have hφ : P.act ≫ snd (pointBase k) G = (fst _ _ ≫ snd (pointBase k) G) * snd _ _ :=
    lift_snd _ _
  obtain ⟨s, hs⟩ := exists_section_of_trivialisation P (snd _ _) hφ ξ
  obtain ⟨s', hs'⟩ := exists_section_of_trivialisation P (snd _ _) hφ ν
  exact ⟨P, lift (𝟙 _) 1, snd _ _, s, s', lift_snd _ _, hs, hs'⟩

end StatementNotions
