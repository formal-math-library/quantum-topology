import Canon.Lemmas.ClassicalLanglands.AffineGrassmannian.Presentation
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.ReductiveModel
import Canon.Lemmas.LanglandsSpectral.HK.Proofs.IndProjectivePoints
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Composition.Proofs.ReachedAdjoints
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Composition.SmoothLoops
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.FramedRestriction

/-!
# Universal left adjoints for crystals on framed chains

Chains of one bundle after a framed one are points of the affine Grassmannian, which is a union of
projective schemes.  So crystals on them have left adjoints to pullback, kept by base change.

## Main results

* `SatakeTheory.OneLabel.isUniversallyLeftAdjointable_framedToPoint`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra Opposite DerivedGeometry
open DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (IsUniversallyLeftAdjointable)

namespace SatakeTheory.OneLabel

section Lattice

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (M : MatrixModel k H)

/-- The lattice of a bundle after a framed one. -/
def modelLattice (P : FramedChain k H 1) : M.latticeFunctor.obj P.base :=
  M.cosetToLattice.app _ (AffineGrassmannian.ofLoop k H P.base (P.loop 0))

/-- Maps of chains are those of lattices. -/
theorem map_modelLattice_eq_iff {P Q : FramedChain k H 1} (φ : P.base ⟶ Q.base) :
    M.latticeFunctor.map φ (modelLattice M P) = modelLattice M Q ↔
      (Q.loop 0)⁻¹ * (DiscChange.ofUnit φ 1).loops H (P.loop 0) ∈
        (ArcGroup.toLoopGroup k H Q.base).range := by
  have h : M.latticeFunctor.map φ (modelLattice M P) = M.cosetToLattice.app _
      (AffineGrassmannian.ofLoop k H Q.base ((DiscChange.ofUnit φ 1).loops H (P.loop 0))) := by
    rw [DiscChange.loops_ofUnit_one]
    exact (ConcreteCategory.congr_hom (M.cosetToLattice.naturality φ) _).symm
  rw [h, eq_comm, ← QuotientGroup.leftRel_apply]
  exact (M.cosetToLattice_injective _).eq_iff.trans Quotient.eq''

end Lattice

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)

include hH

/-- **Universal left adjoints for crystals on framed chains.** -/
theorem isUniversallyLeftAdjointable_framedToPoint
    (P : (framedChains k H 1).toBasedCategory ⥤ᵇ
      (ofFunctor (coyoneda.obj (op (CommAlgCat.of k k)))).toBasedCategory) :
    IsUniversallyLeftAdjointable (deRhamMap P) := by
  have : Algebra.Smooth k H := hH.1
  obtain ⟨M⟩ := hH.nonempty_matrixModel
  let F := M.latticeFunctor ⋙ uliftFunctor.{u + 1}
  obtain ⟨p, hp⟩ : ∃ p : F ⟶ (Scheme.schemePoints (.of k)).obj
      ((algSpec (.of k)).obj (op (CommAlgCat.of k k))) ⋙ uliftFunctor.{u + 1},
      IsIndProjectiveOnAlgebras.{u, u + 1} (k := .of k) (F := F) p := by
    have key : ∀ {Y : Over (Spec (CommRingCat.of k))}, Y = Over.mk (𝟙 _) →
        ∃ p : F ⟶ (Scheme.schemePoints (.of k)).obj Y ⋙ uliftFunctor.{u + 1},
          IsIndProjectiveOnAlgebras.{u, u + 1} (k := .of k) (F := F) p := by
      rintro _ rfl
      obtain ⟨D, ι, h⟩ := M.exists_isIndPresentation_latticeFunctor.{u, u + 1}
        (toGroundPoints (CommRingCat.of k) _)
      exact ⟨_, _, _, inferInstance, D, ι, h⟩
    exact key (congrArg Over.mk (Spec.map_id _))
  obtain ⟨G, π, θ, hθ, -, hπ, -⟩ := LanglandsSpectral.exists_points_of_isIndProjectiveOnAlgebras
    (R := CommAlgCat.of k k) inferInstance inferInstance p hp
  have hc {a b : FramedChain k H 1} (φ : a.base ⟶ b.base) :
      G.map φ (θ _ ⟨modelLattice M a⟩) = θ _ ⟨modelLattice M b⟩ ↔
        M.latticeFunctor.map φ (modelLattice M a) = modelLattice M b :=
    ⟨fun h => congrArg ULift.down ((θ _).injective ((hθ φ ⟨_⟩).trans h)),
      fun h => (hθ φ ⟨_⟩).symm.trans (congrArg (fun x => θ _ ⟨x⟩) h)⟩
  let Φ : (framedChains k H 1).toBasedCategory ⥤ᵇ (ofFunctor G).toBasedCategory :=
    toFunctor (fun a : FramedChain k H 1 => θ _ ⟨modelLattice M a⟩)
      fun {a b} φ => (hc _).2 ((map_modelLattice_eq_iff M _).2 (FramedChain.Hom.isArc φ 0))
  have : Φ.toFunctor.Full := ⟨fun {a b} f =>
    ⟨(⟨f.1, Fin.forall_fin_one.2 ((map_modelLattice_eq_iff M _).1 ((hc _).1 f.2))⟩ :
      FramedChain.Hom a b), rfl⟩⟩
  have : Φ.toFunctor.Faithful := ⟨fun {a b f g} h => FramedChain.Hom.ext (congrArg Subtype.val h)⟩
  have e : P = Φ.comp (ofFunctorMap π) := ext_of_valueAt fun _ =>
    CommAlgCat.hom_ext (Subsingleton.elim _ _)
  rw [e]
  refine isUniversallyLeftAdjointable_deRhamMap_comp_of_reached Φ (fun ⟨R, y⟩ _ q => ?_) hπ
  obtain ⟨S, φ, g, hφ, hs, hg⟩ := exists_smooth_loop M ((θ R).symm y).down
  refine ⟨⟨S, G.map φ y⟩, CategoryOfElements.homMk _ _ φ rfl, ⟨⟨S, fun _ => g⟩,
    ⟨CategoryOfElements.homMk _ _ (𝟙 S) ?_⟩⟩, hφ, hs q⟩
  exact (Functor.map_id_apply G _ _).trans ((congrArg (fun x => θ S ⟨x⟩) hg).trans
    ((hθ φ _).trans (congrArg _ ((θ R).apply_symm_apply y))))

end SatakeTheory.OneLabel

end
