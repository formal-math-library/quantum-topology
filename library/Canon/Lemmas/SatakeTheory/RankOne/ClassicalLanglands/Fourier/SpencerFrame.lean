import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Change
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.LocalFrame.Slice
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.TopForm.Frame
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-!
# The differential frame of a global frame of vector fields

Commuting global vector fields that form a basis of the vector fields on every open lift to a
differential frame of `D_X(W)` for every affine open `W` inside an affine open with coordinates:
the coordinates pass to `W`, the inclusion being etale, and the matrix that takes their derivations
to the vector fields is invertible.

## Main results

* `DerivedGeometry.CoordinateSystem.ofFormallyEtale`: coordinates along a formally etale map.
* `ClassicalLanglands.exists_frame_of_globalFrame`: the frame.
-/

attribute [local instance 10] Pi.nonAssocSemiring Pi.nonAssocRing

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry
  SatakeTheory.RankOne.DerivedGeometry

namespace SatakeTheory.RankOne.DerivedGeometry.CoordinateSystem

variable {k A ι : Type*} [CommRing k] [CommRing A] [Algebra k A] (c : CoordinateSystem k A ι)

/-- Coordinates of an algebra give coordinates of each formally etale algebra over it. -/
def ofFormallyEtale (B : Type*) [CommRing B] [Algebra A B] [Algebra k B] [IsScalarTower k A B]
    [Algebra.FormallyEtale A B] : CoordinateSystem k B ι where
  coord i := algebraMap A B (c.coord i)
  basis := (c.basis.baseChange B).map (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k A B)
  basis_apply i := by
    simp [c.basis_apply]

/-- Coordinates with any number of variables of a trivial algebra. -/
def ofSubsingleton [Subsingleton A] (ι : Type*) : CoordinateSystem k A ι where
  coord _ := 0
  basis :=
    haveI := Module.subsingleton A Ω[A⁄k]
    .ofRepr (LinearEquiv.ofSubsingleton _ _)
  basis_apply _ :=
    haveI := Module.subsingleton A Ω[A⁄k]
    Subsingleton.elim _ _

end SatakeTheory.RankOne.DerivedGeometry.CoordinateSystem

namespace SatakeTheory.RankOne.ClassicalLanglands

open SatakeTheory.RankOne _root_.ClassicalLanglands

/-- Elements with unique combinations as a basis. -/
theorem exists_basis_of_bijective {A V : Type*} [CommRing A] [AddCommGroup V] [Module A V] {n : ℕ}
    (Q : Fin n → V) (hQ : Function.Bijective fun a : Fin n → A => ∑ i, a i • Q i) :
    ∃ b : Module.Basis (Fin n) A V, ∀ i, b i = Q i := by
  refine ⟨.ofEquivFun (LinearEquiv.ofBijective (Fintype.linearCombination A Q) hQ).symm,
    fun i => ?_⟩
  rw [Module.Basis.coe_ofEquivFun, LinearEquiv.symm_symm]
  exact (Fintype.linearCombination_apply_single (R := A) Q i 1).trans (one_smul _ _)

/-- A basis of commuting operators in the span of a differential frame is a frame. -/
theorem exists_frame_of_basis {A D V : Type*} [CommRing A] [Ring D] [AddCommGroup V] [Module A V]
    {n : ℕ} (Φ : DifferentialFrame A D n) (ι : V →+ D) (hι : ∀ r v, ι (r • v) = Φ.coeff r * ι v)
    (e b : Module.Basis (Fin n) A V) (he : ∀ j, ι (e j) = Φ.op j)
    (hb : ∀ i j, Commute (ι (b i)) (ι (b j))) :
    ∃ Ψ : DifferentialFrame A D n, Ψ.coeff = Φ.coeff ∧ ∀ i, Ψ.op i = ι (b i) := by
  have hop i : Φ.changeOp (e.toMatrix b).transpose i = ι (b i) := by
    rw [← e.sum_repr (b i), map_sum]
    exact Finset.sum_congr rfl fun j _ => (congrArg _ (he j).symm).trans (hι _ _).symm
  exact ⟨Φ.change _ (fun i j => by rw [hop, hop]; exact hb i j) ((Matrix.isUnit_transpose _).2
    (IsUnit.of_mul_eq_one _ (e.toMatrix_mul_toMatrix_flip b))), rfl, hop⟩

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

attribute [local instance] sectionsAlgebra

/-- Restriction between affine opens is etale. -/
theorem etale_restrictSections {U W : X.left.Opens} (hU : IsAffineOpen U) (hW : IsAffineOpen W)
    (h : W ≤ U) : (restrictSections X h).toRingHom.Etale := by
  have e := HasRingHomProperty.appLE @Etale (𝟙 X.left) inferInstance ⟨U, hU⟩ ⟨W, hW⟩
    (show W ≤ (𝟙 X.left : X.left ⟶ X.left) ⁻¹ᵁ U from h)
  rw [show Scheme.Hom.appLE (𝟙 X.left) U W h = X.left.presheaf.map (homOfLE h).op from
    Category.id_comp _] at e
  exact e

/-- An affine open inside an affine open with coordinates has coordinates. -/
theorem nonempty_coordinateSystem_of_le {U W : X.left.Opens} {ι : Type*} (hU : IsAffineOpen U)
    (hW : IsAffineOpen W) (h : W ≤ U) (c : CoordinateSystem k Γ(X.left, U) ι) :
    Nonempty (CoordinateSystem k Γ(X.left, W) ι) := by
  let := restrictionAlgebra X h
  have := isScalarTower_restriction X h
  have : Algebra.Etale Γ(X.left, U) Γ(X.left, W) :=
    RingHom.etale_algebraMap.1 (etale_restrictSections hU hW h)
  exact ⟨c.ofFormallyEtale Γ(X.left, W)⟩

variable [CharZero k]

/-- A global frame of commuting vector fields gives a frame of the operators on every affine open
inside an affine open with coordinates. -/
theorem exists_frame_of_globalFrame {n m : ℕ} (P : Fin n → vectorFields X ⊤)
    (hP : ∀ U : X.left.Opens, Function.Bijective fun a : Fin n → Γ(X.left, U) =>
      ∑ i, a i • restrictVectorField (le_top : U ≤ ⊤) (P i))
    (hcomm : ∀ i j, vectorFieldBracket (P i) (P j) = 0) {U W : X.left.Opens}
    (hU : IsAffineOpen U) (hW : IsAffineOpen W) (h : W ≤ U)
    (c : CoordinateSystem k Γ(X.left, U) (Fin m)) :
    ∃ Φ : DifferentialFrame Γ(X.left, W) (differentialOperatorsOn X W) n,
      (∀ r, Φ.coeff r = mulOn X W r) ∧
        ∀ i, Φ.op i = (restrictVectorField (le_top : W ≤ ⊤) (P i)).1 := by
  obtain ⟨b, hb⟩ := exists_basis_of_bijective _ (hP W)
  obtain ⟨c'⟩ : Nonempty (CoordinateSystem k Γ(X.left, W) (Fin n)) := by
    obtain ⟨c₁⟩ := nonempty_coordinateSystem_of_le hU hW h c
    rcases subsingleton_or_nontrivial Γ(X.left, W) with hs | hs
    · exact ⟨CoordinateSystem.ofSubsingleton _⟩
    · exact ⟨c₁.reindex ((coordinateFieldBasis hW c₁ le_rfl).indexEquiv b)⟩
  obtain ⟨Φ, hΦ, hop⟩ := exists_frame_of_basis (differentialFrameOn X hW c')
    (vectorFields X W).subtype
    (fun r θ => congrArg (· * θ.1) (coe_differentialFrameOn_coeff X hW c' r).symm)
    (coordinateFieldBasis hW c' le_rfl) b
    (fun j => congrArg Subtype.val (congrFun (coe_coordinateFieldBasis hW c' le_rfl) j))
    fun i j => by
      have h₀ : (P i).1 * (P j).1 - (P j).1 * (P i).1 = 0 := congrArg Subtype.val (hcomm i j)
      exact (congrArg₂ Commute (congrArg Subtype.val (hb i)) (congrArg Subtype.val (hb j))).mpr
        ((show Commute (P i).1 (P j).1 from sub_eq_zero.1 h₀).map (restrictOperators X le_top))
  exact ⟨Φ, fun r => congr($hΦ r).trans (coe_differentialFrameOn_coeff X hW c' r),
    fun i => (hop i).trans (congrArg Subtype.val (hb i))⟩

end SatakeTheory.RankOne.ClassicalLanglands

end
