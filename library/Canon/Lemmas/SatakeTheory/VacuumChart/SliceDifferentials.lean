import Canon.Lemmas.SatakeTheory.VacuumChart.CharacterSlice
import Canon.Lemmas.SatakeTheory.VacuumChart.SliceValues

/-!
# Differentials of a character on a chart

On a chart around an atlas of the bundles with fixed torus bundle on which a character is a linear
form, a covector is the differential of the character at a bundle if and only if it has the values
of the linear form.

## Main results

* `SatakeTheory.MainEquivalence.CharacterSlice.nonempty_hom`
* `SatakeTheory.MainEquivalence.CharacterSlice.forall_coordinates_eq_iff`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra LanglandsStatement ClassicalLanglands
open DerivedGeometry DerivedGeometry.ClassicalPrestack

/-- The value of a morphism to the affine line is natural. -/
theorem LanglandsStatement.map_lineValue {k : Type u} [Field k] {Y : ClassicalPrestack k}
    (ψ : Y.toBasedCategory ⥤ᵇ (affineLine k).toBasedCategory) {y y' : Y.obj} (m : y ⟶ y') :
    (Y.p.map m).hom (lineValue ψ y) = lineValue ψ y' := by
  have h : eqToHom (ψ.w_obj y) ≫ Y.p.map m =
      (affineLine k).p.map (ψ.map m) ≫ eqToHom (ψ.w_obj y') :=
    (eqToHom_comp_iff _ _ _).2 (Functor.congr_hom ψ.w.symm m)
  exact congr(($h).hom (affineLine.coord k (ψ.obj y))).trans (congrArg _ (ψ.map m).2)

/-- Free extensions are smooth. -/
theorem BunUnipotent.IsFreeExtension.formallySmooth {k : Type u} [Field k] {A B : CommAlgCat.{u} k}
    {n : ℕ} {j : A ⟶ B} {x : Fin n → B} (hj : IsFreeExtension j x) :
    j.hom.toRingHom.FormallySmooth := by
  obtain ⟨e, rfl⟩ := hj.exists_iso_mvPolynomial
  exact (RingHom.formallySmooth_algebraMap.2 inferInstance).comp
    (.of_bijective (CommAlgCat.algEquivOfIso e).bijective)

namespace SatakeTheory.MainEquivalence.CharacterSlice

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  {X : Over (Spec (CommRingCat.of k))} {F : SchemeTorsor P.torusGroup X}
  {L : StackLine (bunStack X (hopfGroup k H))} {V : ModuleCat.{u} k} [Module.Invertible k V]
  {i : StackLine.Iso ((StackLine.constant (bunUnipotentStack P X F) V).tensor
    (StackLine.constant (bunUnipotentStack P X F) V)) (L.pullback (bunUnipotentToBunGroup P X F))}
  {ψ : (bunUnipotentStack P X F).toBasedCategory ⥤ᵇ (affineLine k).toBasedCategory}
  (S : CharacterSlice i ψ)

/-- All bundles with the fixed torus bundle are members of the atlas. -/
theorem nonempty_hom (z : BunUnipotentPoint P X F) : Nonempty (S.atlas ⟶ z) := by
  obtain ⟨b, m₁, m₀, x, hx, -⟩ := S.exists_coproduct z
  obtain ⟨e, ⟨he, -⟩, -⟩ := hx z.borel.algebra (𝟙 _) 0
  obtain ⟨t, -, -⟩ := (bunUnipotentStack P X F).exists_factor m₁ (𝟙 z) e he.symm
  exact ⟨m₀ ≫ t⟩

/-- **Differentials on a chart**: the covectors at a bundle which have the values of the linear form
are those which are the differential of the character. -/
theorem forall_coordinates_eq_iff {y : (squareRootGerbe L).obj} (ζ : Covector y)
    {z : BunUnipotentPoint P X F} (f : S.atlas ⟶ z) (m : (rootSection _ i).obj z ⟶ y) :
    (∀ l, 0 < S.chart.weight l → ζ.coordinates S.chart.coordinates
      (S.chart.slice ≫ (rootSection _ i).map f ≫ m) l = -algebraMap k _ (S.value l)) ↔
    ∀ ⦃w : BunUnipotentPoint P X F⦄ (g : w ⟶ z)
      (D : tangentVectors ((squareRootGerbe L).p.map ((rootSection _ i).map g ≫ m)).hom),
      ζ.toFun ((rootSection _ i).map g ≫ m) D = D.1 ((eqToHom ((ψ.w_obj w).trans
        ((rootSection (bunUnipotentToBunGroup P X F) i).w_obj w).symm)).hom
          (affineLine.coord k (ψ.obj w))) := by
  have hA : lineValue ψ S.atlas = ∑ j, (-S.value j) •
      ((squareRootGerbe L).p.map S.chart.slice).hom (S.chart.coordinates.coord j) := by
    rw [S.lineValue_eq, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ (neg_smul _ _).symm
  constructor
  · intro h w g D
    obtain ⟨b, m₁, m₀, x, hx, hb⟩ := S.exists_coproduct w
    obtain ⟨t, ⟨rfl, rfl⟩, -⟩ := hb g f
    have hm₁ : m₁.group.map.hom.toRingHom.FormallySmooth := m₁.group_map ▸ hx.formallySmooth
    exact S.chart.toFun_eq (rootSection (bunUnipotentToBunGroup P X F) i).toFunctor
      (v := lineValue ψ) (fun _ _ m ↦ (congrArg (fun f ↦ f.hom (lineValue ψ _)) m.group_map).trans
        (map_lineValue ψ m)) hA hm₁ (fun l hl ↦ (h l hl).trans (map_neg _ _).symm) D
  · intro h l hl
    exact (S.chart.coordinates_eq _ (fun D ↦ (h f D).trans (congrArg D.1 hA)) hl).trans
      (map_neg _ _)

end SatakeTheory.MainEquivalence.CharacterSlice

end
