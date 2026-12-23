import Canon.Lemmas.InfinityCat.KernelTheoryOfFunctors
import Canon.Lemmas.InfinityCat.Operators.TensorFunctorial
import Canon.Lemmas.LanglandsSpectral.RK1.Laumon.TensorInverse
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.BaseChange.Proofs.LocallyProduct
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothDescent.AtlasVanishing

/-!
# Twists from the point

An invertible sheaf on a prestack with the sheaves of the point comes from the point, so it gives
one on every prestack `D`.  Tensoring with it and an automorphism of `D` is an autoequivalence of
the sheaves on `D`, which pullback along any map `s : A ⟶ D` turns into the same twist on `A`.

## Main results

* `LanglandsSpectral.RankOne.exists_twist_of_point`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  DerivedGeometry DerivedGeometry.Prestack SatakeTheory.RankOne.DerivedGeometry.Prestack
  InfinityCat.SymmetricMonoidalInfinityCategory
open InfinityCat.Operators (objColour)

noncomputable section

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.RankOne.LanglandsSpectral.RankOne

open SatakeTheory.RankOne _root_.LanglandsSpectral.RankOne

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hM : IsCoCartesianFamily (moduleFamilyProj k))

include hM in
/-- **A twist from the point** extends along every map to an autoequivalence. -/
theorem exists_twist_of_point {W A D : Prestack k}
    (hW : InfinityCat.IsEquivalence (underlyingPullback (toPoint W)))
    {y y' : (QCoh W : SSet.{u + 1}) _⦋0⦌}
    (hy : Nonempty (objColour (C := qcohMonoidal hM W) y ⊗
      objColour (C := qcohMonoidal hM W) y' ≅ 𝟙_ _))
    (m : A ⟶ W) (s : A ⟶ D) {a : A ⟶ A} {d : D ⟶ D}
    (hs : AreNaturallyEquivalent (underlyingPullback (a ≫ s)) (underlyingPullback (s ≫ d)))
    (hd : InfinityCat.IsEquivalence (underlyingPullback d))
    {T : (QCoh A : SSet.{u + 1}) ⊗ (QCoh A : SSet.{u + 1}) ⟶ (QCoh A : SSet.{u + 1})}
    (hT : (qcohMonoidal hM A).IsTensorProduct T) :
    ∃ Θ : (QCoh D : SSet.{u + 1}) ⟶ (QCoh D : SSet.{u + 1}), InfinityCat.IsEquivalence Θ ∧
      AreNaturallyEquivalent (Θ ≫ underlyingPullback s)
        (underlyingPullback s ≫
          (lift (𝟙 _) (SSet.const ((underlyingPullback m).app _ y)) ≫ T) ≫
          underlyingPullback a) := by
  have hQ : ∀ Z : Prestack k, Quasicategory (QCoh Z : SSet.{u + 1}) :=
    fun Z => (underlyingQCat (qcohMonoidal hM Z)).property
  obtain ⟨x, i, hi⟩ := hW.exists_edge_to_app y
  obtain ⟨x', i', hi'⟩ := hW.exists_edge_to_app y'
  let pt := fun Z : Prestack k => isSymMonFunctor_pullback hM (toPoint Z)
  obtain ⟨e⟩ := hy
  have hcol : ∀ {z z' : (QCoh W : SSet.{u + 1}) _⦋0⦌} (j : SSet.Edge z z'),
      InfinityCat.IsInvertibleEdge j → Nonempty (objColour (C := qcohMonoidal hM W) z ≅
        objColour (C := qcohMonoidal hM W) z') := fun j hj => by
    have := (isInvertibleEdge_iff_isIso_class j).1 hj
    exact ⟨(Operators.underlyingToColours (qcohMonoidal hM W)).mapIso (@asIso _ _ _ _ _ this)⟩
  obtain ⟨c⟩ := hcol i hi
  obtain ⟨c'⟩ := hcol i' hi'
  obtain ⟨e₀⟩ := nonempty_tensor_iso_unit_of_app (C := qcohMonoidal hM (Prestack.point k))
    (D := qcohMonoidal hM W) (pt W) hW (x := x) (y := x') ((c.symm ⊗ᵢ c'.symm) ≪≫ e)
  obtain ⟨e₁⟩ := nonempty_tensor_iso_unit_app (C := qcohMonoidal hM (Prestack.point k))
    (D := qcohMonoidal hM D) (pt D) e₀
  obtain ⟨T', hT'⟩ := Operators.exists_tensorProduct (qcohMonoidal hM D)
  let z := (underlyingPullback (toPoint D)).app _ x
  refine ⟨(lift (𝟙 _) (SSet.const z) ≫ T') ≫ underlyingPullback d,
    (isEquivalence_tensor_const hT' e₁).comp hd, ?_⟩
  have hz : (underlyingPullback s).app _ z =
      (underlyingPullback m).app _ ((underlyingPullback (toPoint W)).app _ x) := by
    have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app
      (underlyingPullback_comp s (toPoint D)).symm (op ⦋0⦌)) x
    have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app
      (underlyingPullback_comp m (toPoint W)) (op ⦋0⦌)) x
    exact h₁.trans (Eq.trans (by rw [toPoint_ext (s ≫ toPoint D) (m ≫ toPoint W)]) h₂)
  have hzy : AreNaturallyEquivalent
      (SSet.const (X := (QCoh D : SSet.{u + 1})) ((underlyingPullback s).app _ z))
      (SSet.const ((underlyingPullback m).app _ y)) := by
    rw [hz]
    exact (areNaturallyEquivalent_const_of_edge (i.map (underlyingPullback m))
      (hi.map (underlyingPullback m))).symm
  have ht := Operators.areNaturallyEquivalent_lift_comp_tensor
    (C := qcohMonoidal hM D) (D := qcohMonoidal hM A) (f := Prestack.pullback s)
    (isSymMonFunctor_pullback hM s) hT' hT (𝟙 (QCoh D : SSet.{u + 1})) (SSet.const z)
  have h₁ : AreNaturallyEquivalent ((lift (𝟙 _) (SSet.const z) ≫ T') ≫ underlyingPullback s)
      (underlyingPullback s ≫
        lift (𝟙 _) (SSet.const ((underlyingPullback m).app _ y)) ≫ T) := by
    refine ht.symm.trans ?_
    rw [← Category.assoc (underlyingPullback s), comp_lift, Category.comp_id, SSet.comp_const]
    refine (Operators.areNaturallyEquivalent_lift ?_ ?_).comp_right T
    · exact areNaturallyEquivalent_refl _
    · rw [SSet.const_comp]
      exact hzy
  have hds : AreNaturallyEquivalent (underlyingPullback d ≫ underlyingPullback s)
      (underlyingPullback s ≫ underlyingPullback a) := by
    rw [← underlyingPullback_comp, ← underlyingPullback_comp]
    exact hs.symm
  have h₂ := h₁.comp_right (underlyingPullback a)
  have h₃ := hds.comp_left (lift (𝟙 _) (SSet.const z) ≫ T')
  simp only [Category.assoc] at h₂ h₃ ⊢
  exact h₃.trans h₂

end SatakeTheory.RankOne.LanglandsSpectral.RankOne

end
