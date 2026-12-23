import Canon.Lemmas.AlgebraicGeometry.SmoothDimension
import Canon.Lemmas.ClassicalLanglands.Connection.AbelianGeometry
import Canon.Lemmas.ClassicalLanglands.Connection.InvariantFrame
import Canon.Lemmas.ClassicalLanglands.Fourier.FormsFrame
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.VectorField.Instances

/-!
# The rank of an invariant frame

The derivations of an affine open of a smooth group scheme form a free module on the fields of an
invariant frame, so for an abelian variety the number of fields is the dimension.

## Main results

* `ClassicalLanglands.InvariantFrame.rank_eq`: the rank of a frame is the dimension.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Opposite
  TopologicalSpace DerivedGeometry

namespace SatakeTheory.RankOne.ClassicalLanglands

open SatakeTheory.RankOne _root_.ClassicalLanglands

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {A : Over (Spec (CommRingCat.of k))} [GrpObj A]

/-- The value of a vector field on an affine open, as a linear map to derivations. -/
def vectorFieldDerivationLinear (U : A.left.Opens) :
    vectorFields A U →ₗ[Γ(A.left, U)] Derivation k Γ(A.left, U) Γ(A.left, U) where
  toFun := vectorFieldDerivation
  map_add' _ _ := rfl
  map_smul' a P := Derivation.ext fun s => by
    change restrictSections A le_rfl a * P.1.1 ⟨U, le_rfl⟩ s = a * P.1.1 ⟨U, le_rfl⟩ s
    rw [restrictSections_self]

namespace InvariantFrame

variable (F : InvariantFrame A)

/-- The frame on an open, as a basis of the vector fields. -/
def basisOn (U : A.left.Opens) : Module.Basis (Fin F.rank) Γ(A.left, U) (vectorFields A U) :=
  frameBasis F.field F.bijective U

include F in
/-- The derivations of an affine open form a free module on as many elements as the frame. -/
theorem nonempty_derivation_equiv [LocallyOfFiniteType A.hom] {W : A.left.Opens}
    (hW : IsAffineOpen W) :
    Nonempty ((Fin F.rank → Γ(A.left, W)) ≃ₗ[Γ(A.left, W)]
      Derivation k Γ(A.left, W) Γ(A.left, W)) := by
  obtain ⟨U₀, hU₀, ε, n, hb, hε⟩ := exists_cotangentChart (G := A)
  let := ε.toRingHom.toAlgebra
  obtain ⟨b⟩ := hb
  have : IsScalarTower k Γ(A.left, U₀) k := IsScalarTower.of_algebraMap_eq' ε.comp_algebraMap.symm
  let j₀ : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k Γ(A.left, U₀))) ⟶ A :=
    affineChart hU₀
  have : IsOpenImmersion j₀.left := isOpenImmersion_affineChart hU₀
  have h₀ : chartPoint k Γ(A.left, U₀) j₀ = 1 := hε
  choose P hP using fun i => exists_invariantVectorField
    (tangentOfDerivation j₀ h₀ (cotangentCoord b i))
  have haff := fun W' hW' => invariant_bijective_affine b j₀ h₀ P hP (W := W') hW'
  refine ⟨(F.basisOn W).equivFun.symm.trans (LinearEquiv.ofBijective
    (vectorFieldDerivationLinear W) ⟨vectorFieldDerivation_injective hW, fun d => ?_⟩)⟩
  obtain ⟨a, ha⟩ := (haff W hW).2 d
  exact ⟨_, ha⟩

variable [IsAbelianVariety A]

include F in
/-- An abelian variety is smooth of relative dimension the rank of an invariant frame. -/
theorem smoothOfRelativeDimension : SmoothOfRelativeDimension F.rank A.hom := by
  have := IsAbelianVariety.smooth A
  refine ⟨fun x => ?_⟩
  obtain ⟨U, hU, V, hV, hxV, e, hf⟩ := Smooth.exists_isStandardSmooth A.hom x
  have htop : U = ⊤ := by
    refine top_le_iff.1 fun y _ => ?_
    rw [Subsingleton.elim y (A.hom x)]
    exact e hxV
  subst htop
  refine ⟨⊤, hU, V, hV, hxV, e, ?_⟩
  let E : k ≃+* Γ(Spec (CommRingCat.of k), ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv
  have hsm : (algebraMap k Γ(A.left, V)).IsStandardSmooth :=
    RingHom.isStandardSmooth_respectsIso.right (A.hom.appLE ⊤ V e).hom E hf
  have : Algebra.IsStandardSmooth k Γ(A.left, V) := RingHom.isStandardSmooth_algebraMap.1 hsm
  have : Nonempty (V : Scheme) := ⟨⟨x, hxV⟩⟩
  obtain ⟨d⟩ := F.nonempty_derivation_equiv hV
  have hd : Module.finrank Γ(A.left, V) Ω[Γ(A.left, V)⁄k] = F.rank := by
    rw [← Module.finrank_linearMap_self Γ(A.left, V) Γ(A.left, V) (M := Ω[Γ(A.left, V)⁄k]),
      ((KaehlerDifferential.linearMapEquivDerivation k Γ(A.left, V)).trans d.symm).finrank_eq,
      Module.finrank_fin_fun]
  have h : Algebra.IsStandardSmoothOfRelativeDimension F.rank k Γ(A.left, V) := by
    rw [Algebra.IsStandardSmoothOfRelativeDimension.iff_of_isStandardSmooth, ← hd,
      Module.finrank_eq_rank]
  have h' : (algebraMap k Γ(A.left, V)).IsStandardSmoothOfRelativeDimension F.rank :=
    (RingHom.isStandardSmoothOfRelativeDimension_algebraMap _).2 h
  have := RingHom.isStandardSmoothOfRelativeDimension_respectsIso.right _ E.symm h'
  convert this using 1
  ext y
  exact congrArg (A.hom.appLE ⊤ V e).hom (E.apply_symm_apply y).symm

include F in
/-- **The rank of an invariant frame of an abelian variety is its dimension.** -/
theorem rank_eq [IsAlgClosed k] {g : ℕ} (hg : topologicalKrullDim A.left = g) : F.rank = g := by
  have := F.smoothOfRelativeDimension
  have := IsAbelianVariety.isIntegral A
  have h := topologicalKrullDim_eq_of_smoothOfRelativeDimension A.hom F.rank
  rw [hg] at h
  exact_mod_cast h.symm

end InvariantFrame

end SatakeTheory.RankOne.ClassicalLanglands

end
