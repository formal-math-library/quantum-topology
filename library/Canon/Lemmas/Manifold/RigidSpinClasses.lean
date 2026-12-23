/-
Spin structures in rigid form and their classes on connected manifolds.
-/
import Canon.Manifold.RigidSpinStructure
import Canon.Lemmas.FundamentalGroup.FreeLoopValue
import Canon.Lemmas.Manifold.FrameBundleConnected
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Classes of spin structures in rigid form

On a connected manifold the passage from spin structures in rigid form to spin structures is
surjective and has as fibres the isomorphism classes.

## Main results

* `Manifold.RigidSpinStructure.exists_eq_spinStructure`
* `Manifold.RigidSpinStructure.isPullback_id_empty_iff_spinStructure_eq`
-/

noncomputable section

namespace Manifold.RigidSpinStructure

open scoped Manifold
open Module CategoryTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o : Orientation I M}

/-- The transport along a reversed path is the transport along the path. -/
private theorem toFun_symm (q : RigidSpinStructure o) {p₁ p₂ : OrientedFrameBundle o}
    (γ : Path p₁ p₂) :
    q.toFun γ.symm = q.toFun γ := by
  have h : q.toFun γ * q.toFun γ.symm = 1 := by
    rw [← q.map_trans, ← q.map_refl p₁]
    exact q.map_homotopic (Path.Homotopic.symm ⟨Path.Homotopy.reflTransSymm γ⟩)
  rw [← inv_eq_of_mul_eq_one_right h, Int.units_inv_eq_self]

variable [ConnectedSpace M] {p₀ : OrientedFrameBundle o}

/-- The spin structure of a structure in rigid form has on a based loop the transport of the
loop. -/
private theorem spinStructure_fromPath (q : RigidSpinStructure o) (γ : Path p₀ p₀) :
    (q.spinStructure p₀).1 (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      q.toFun γ :=
  rfl

/-- Every spin structure comes from a structure in rigid form. -/
theorem exists_eq_spinStructure (σ : SpinStructureB o p₀) :
    ∃ q : RigidSpinStructure o, q.spinStructure p₀ = σ := by
  classical
  let δ : ∀ p : OrientedFrameBundle o,
      FundamentalGroupoid.mk p₀ ⟶ FundamentalGroupoid.mk p := fun p =>
    FundamentalGroupoid.fromPath
      (Path.Homotopic.Quotient.mk (OrientedFrameBundle.joined p₀ p).somePath)
  let cls : ∀ {p₁ p₂ : OrientedFrameBundle o}, Path p₁ p₂ →
      FundamentalGroup (OrientedFrameBundle o) p₀ := fun {p₁ p₂} γ =>
    FundamentalGroup.fromArrow (δ p₁ ≫
      FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk γ) ≫ Groupoid.inv (δ p₂))
  refine ⟨⟨fun γ => σ.1 (cls γ), fun {p₁ p₂ γ γ'} h => ?_, fun {p₁ p₂ p₃} γ γ' => ?_,
    fun p i j h => ?_⟩, Subtype.ext (MonoidHom.ext fun g => ?_)⟩
  · simp only [cls]
    rw [Path.Homotopic.Quotient.eq.2 h]
  · have e : cls (γ.trans γ') = cls γ' * cls γ := by
      show δ p₁ ≫ (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk γ) ≫
          FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk γ')) ≫ Groupoid.inv (δ p₃) =
        (δ p₁ ≫ FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk γ) ≫
            Groupoid.inv (δ p₂)) ≫
          δ p₂ ≫ FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk γ') ≫
            Groupoid.inv (δ p₃)
      simp [Category.assoc]
    show σ.1 _ = σ.1 _ * σ.1 _
    rw [e, map_mul, mul_comm]
  · refine σ.2 p i j h _ (FundamentalGroup.representsLoop_iff_exists_hom.2 ⟨δ _, ?_⟩)
    simp only [cls, FundamentalGroup.circleClass]
    simp [Category.assoc]
  · induction g using Quotient.inductionOn with
    | h γ =>
      show σ.1 (cls γ) = σ.1 _
      have h1 : (cls γ : FundamentalGroup (OrientedFrameBundle o) p₀) =
          (FundamentalGroup.fromArrow (δ p₀))⁻¹ *
            FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) *
            FundamentalGroup.fromArrow (δ p₀) := rfl
      rw [h1, map_mul, map_mul, map_inv, mul_comm (_⁻¹), inv_mul_cancel_right]
      rfl

/-- Two structures in rigid form on a connected manifold are isomorphic exactly when they give
the same spin structure. -/
theorem isPullback_id_empty_iff_spinStructure_eq (q q' : RigidSpinStructure o) :
    q.IsPullback id q' ∅ ↔ q.spinStructure p₀ = q'.spinStructure p₀ := by
  classical
  constructor
  · rintro ⟨h, -, hq⟩
    refine Subtype.ext (MonoidHom.ext fun g => ?_)
    induction g using Quotient.inductionOn with
    | h γ =>
      obtain ⟨p₁', p₂', γ', hi, hv⟩ := hq p₀ p₀ γ
      have he : ∀ t, γ' t = γ t := fun t => Subtype.ext (Prod.ext (hi t).1 (funext fun i => by
        rw [(hi t).2 i, tangentMap_id]; rfl))
      obtain rfl : p₁' = p₀ := γ'.source.symm.trans ((he 0).trans γ.source)
      obtain rfl : p₂' = p₁' := γ'.target.symm.trans ((he 1).trans γ.target)
      rw [show γ' = γ from Path.ext (funext he), mul_comm, ← mul_assoc, Int.units_mul_self,
        one_mul] at hv
      exact hv
  · intro hs
    let δ : ∀ p : OrientedFrameBundle o, Path p₀ p := fun p =>
      (OrientedFrameBundle.joined p₀ p).somePath
    refine ⟨fun p => q.toFun (δ p) * q'.toFun (δ p), by simp, fun p₁ p₂ γ =>
      ⟨p₁, p₂, γ, fun t => ⟨rfl, fun i => by rw [tangentMap_id]; rfl⟩, ?_⟩⟩
    have key := congrArg (fun σ : SpinStructureB o p₀ =>
      σ.1 (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((δ p₁).trans (γ.trans (δ p₂).symm))))) hs
    simp only [spinStructure_fromPath, map_trans, toFun_symm] at key
    rw [show q.toFun (δ p₁) * q'.toFun (δ p₁) * q'.toFun γ * (q.toFun (δ p₂) * q'.toFun (δ p₂)) =
      q.toFun (δ p₁) * q.toFun (δ p₂) * (q'.toFun (δ p₁) * (q'.toFun γ * q'.toFun (δ p₂))) by
        ac_rfl, ← key, show q.toFun (δ p₁) * q.toFun (δ p₂) *
      (q.toFun (δ p₁) * (q.toFun γ * q.toFun (δ p₂))) =
      (q.toFun (δ p₁) * q.toFun (δ p₁)) * (q.toFun (δ p₂) * q.toFun (δ p₂)) * q.toFun γ by ac_rfl,
      Int.units_mul_self, Int.units_mul_self, one_mul, one_mul]

end Manifold.RigidSpinStructure

end
