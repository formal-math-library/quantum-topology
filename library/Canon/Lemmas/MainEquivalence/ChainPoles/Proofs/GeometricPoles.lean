import Canon.Lemmas.MainEquivalence.ChainPoles.Proofs.GeometricClasses
import Canon.Lemmas.MainEquivalence.Parabolic.LoopPoles

/-!
# Poles over algebraically closed fields

Over an algebraically closed field a modification of a bundle on a curve has the class of a loop at
each of its points.  The poles of these loops bound those of the modification.

## Main results

* `SatakeTheory.MainEquivalence.hasPolesLE_of_isAlgClosed`: the bound.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra PositiveGradedBialgebra ClassicalLanglands
  LanglandsStatement LanglandsSpectral
open MainEquivalence (HasPolesLE)
open scoped LaurentSeries

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {K : Type u} [Field K] [Algebra k K] [IsAlgClosed K] {H : Type u}
  [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
  {P : BunPoint X (hopfGroup k H)} {A : CommAlgCat.{u} k} {I : Type u} [Fintype I]
  {y : I → (testScheme P.algebra ⟶ X)}

/-- **The poles of a modification over an algebraically closed field** are those of the loops of
which it has the class at its points. -/
theorem hasPolesLE_of_isAlgClosed (e : A ≅ CommAlgCat.of k K) {φ : P.algebra ⟶ A} [IsIso φ]
    {M : Modification A y P.torsor} (hM : M.map = φ.hom) {n : ℕ} {d : Fin n → Fin n → H}
    (hd : FDComod.IsComatrix (k := k) d) {a : I → ℤ}
    (h : ∀ {F : FramedPoint P} {i : I} {g : LoopGroup k H A}, F.point = y i →
      F.HasClass M (loopTorsorClass k H A g) → ∀ p q, ∀ m < -∑ᶠ j ∈ {j | y j = y i}, a j,
        (pointHom g (d p q) : (A : Type u)⸨X⸩).coeff m = 0) : HasPolesLE a d M.off := by
  classical
  have hA : IsField A := (CommAlgCat.algEquivOfIso e).toMulEquiv.isField (Field.toIsField K)
  let l (i : I) : Set.range y := ⟨y i, i, rfl⟩
  have hl : Function.Surjective l := fun ⟨_, i, hi⟩ ↦ ⟨i, Subtype.ext hi⟩
  choose F hF using fun c : Set.range y ↦ exists_framedPoint (asIso φ ≪≫ e) c.1
  choose g hg using fun c ↦ (F c).exists_hasClass_of_isAlgClosed e M
  have hx (c : Set.range y) : movedPoint (F c).point M.map = testHom φ ≫ c.1 :=
    (congrArg (_ ≫ ·) (hF c)).trans (congrArg (fun ψ ↦ testHom (CommAlgCat.ofHom ψ) ≫ c.1) hM)
  refine hasPolesLE_of_hasClass (F := F) (l := l) (fun c c' hcc ↦ ?_) hl (fun i ↦ ?_) hg hd
    fun c p q m hm ↦ ?_
  · have : IsIso (testHom φ) := inferInstanceAs (IsIso ((algSpec (CommRingCat.of k)).map φ.op))
    exact liesOffGraphs_of_ne hA fun h' ↦ hcc (Subtype.ext ((cancel_epi (testHom φ)).1
      ((hx c).symm.trans (h'.trans (hx c')))))
  · exact congrArg (_ ≫ ·) (hF (l i)).symm
  · obtain ⟨i, rfl⟩ := hl c
    refine h (hF _) (hg _) p q m (hm.trans_eq (congrArg _ ?_))
    rw [← finsum_mem_coe_finset, Finset.coe_filter_univ]
    exact finsum_congr fun j ↦ finsum_congr_Prop (propext Subtype.ext_iff) fun _ ↦ rfl

end SatakeTheory.MainEquivalence

end
