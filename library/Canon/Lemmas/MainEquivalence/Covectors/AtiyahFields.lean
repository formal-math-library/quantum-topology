import Canon.Lemmas.MainEquivalence.Covectors.SplitThickenings
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.CoproductDerivations

/-!
# Covectors vanish on infinitesimal automorphisms

A derivation of the parameters of a family of bundles that lifts to the bundles does not change
them to first order. So covectors of the stack of bundles vanish on it.

## Main results

* `SatakeTheory.CoarseFunctor.Presentation.Restriction.toFun_eq_zero`
* `SatakeTheory.CoarseFunctor.Presentation.Restriction.sum_coordinates_eq_zero`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry TrivSqZeroExt
open ClassicalLanglands ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCover)
open DerivedGeometry DerivedGeometry.ClassicalPrestack

/-- A derivation of the parameters gives a tangent vector at each point. -/
theorem SatakeTheory.CoarseFunctor.FamilyDerivation.comp_mem_tangentVectors {k H R K : Type u}
    [Field k] [CommRing H] [HopfAlgebra k H] {C : Picard.TwoChartCurve k} [CommRing R] [Algebra k R]
    [CommRing K] [Algebra k K] {T : TwoChartTorsor H C R} (t : Atiyah T) (q : R →ₐ[k] K) :
    q.toLinearMap ∘ₗ t.base ∈ tangentVectors q := fun a b ↦
  (congrArg q (t.leibniz a b)).trans (by simp)

namespace SatakeTheory.CoarseFunctor.Presentation.Restriction

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {w y : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))}

/-- **Covectors vanish on derivations of the parameters that lift to the bundles.** -/
theorem toFun_eq_zero (W : Restriction C w) (t : Atiyah W.family)
    (ξ : Covector (X := bunStack X _) y) (g : w ⟶ y)
    {D : tangentVectors ((bunStack X _).p.map g).hom}
    (hD : ∀ a, D.1 a = ((bunStack X _).p.map g).hom (t.base a)) : ξ.toFun g D = 0 := by
  obtain ⟨E, s, r, hrs⟩ := exists_dualFamily W.family
  let R := w.algebra
  obtain ⟨τ, q₀, q₁, hτ⟩ := exists_isRealisation_torsor E
  let e : BunPoint X ((Spec (.of H)).asOver (Spec (.of k))) := ⟨.of k (TrivSqZeroExt R R), τ⟩
  let E' : Restriction C e := ⟨E, q₀, q₁, hτ⟩
  obtain ⟨tr, htr⟩ := E'.exists_hom_eq W (f := CommAlgCat.ofHom (fstHom k R R)) r
  obtain ⟨ts, hts⟩ := W.exists_hom_eq E' (f := CommAlgCat.ofHom (inlAlgHom k R R)) s
  obtain ⟨g₀, F, hF⟩ := t.exists_isExpansion s
  obtain ⟨tu, htu⟩ := W.exists_hom_eq E' (f := CommAlgCat.ofHom g₀) F
  let r' : e ⟶ w := ⟨CommAlgCat.ofHom (fstHom k R R), tr⟩
  let s' : w ⟶ e := ⟨CommAlgCat.ofHom (inlAlgHom k R R), ts⟩
  let u : w ⟶ e := ⟨CommAlgCat.ofHom g₀, tu⟩
  replace htr : E'.hom W r' = r := htr
  replace hts : W.hom E' s' = s := hts
  replace htu : W.hom E' u = F := htu
  have hsr : s' ≫ r' = 𝟙 w := W.hom_ext_of_agrees W ((W.agrees_comp E' W s' r').trans
    (.trans (by
      rw [htr, hts]
      exact ⟨AlgHom.ext fun _ ↦ rfl, congrArg (·.1) hrs, congrArg (·.2.1) hrs,
        congrArg (·.2.2) hrs⟩) W.agrees_id.symm))
  have hur : u ≫ r' = 𝟙 w := W.hom_ext_of_agrees W ((W.agrees_comp E' W u r').trans
    (.trans (by
      have h := hF.maps_comp hrs
      rw [htr, htu]
      exact ⟨AlgHom.ext fun a ↦ (congrArg fst (hF.apply_eq a)).trans (by simp),
        congrArg (·.1) h, congrArg (·.2.1) h, congrArg (·.2.2) h⟩) W.agrees_id.symm))
  let D' : tangentVectors
      ((bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).p.map (r' ≫ g)).hom :=
    ⟨g.map.hom.toLinearMap ∘ₗ (sndHom R R).restrictScalars k, fun (a b : TrivSqZeroExt R R) ↦ by
      change g.map.hom (a * b).snd = g.map.hom a.fst * g.map.hom b.snd +
        g.map.hom b.fst * g.map.hom a.snd
      rw [snd_mul, op_smul_eq_smul, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]⟩
  have h {v : w ⟶ e} (hv : v ≫ r' = 𝟙 w) : v ≫ r' ≫ g = g := by
    rw [← Category.assoc, hv, Category.id_comp]
  refine (ξ.toFun_eq (D' := D') (h hur) fun a ↦ (hD a).trans (congrArg g.map.hom ?_)).trans
    ((ξ.toFun_eq (D := 0) (D' := D') (h hsr) fun a ↦ (map_zero g.map.hom).symm).symm.trans
      (map_zero _))
  exact ((congrArg snd (hF.apply_eq a)).trans (by simp)).symm

/-- **Covectors vanish on these derivations**, in coordinates. -/
theorem sum_coordinates_eq_zero (W : Restriction C w) (t : Atiyah W.family)
    (ξ : Covector (X := bunStack X _) y) (g : w ⟶ y) {n : ℕ}
    (c : CoordinateSystem k ((bunStack X _).p.obj w) (Fin n)) :
    ∑ l, ((bunStack X _).p.map g).hom (t.base (c.coord l)) * ξ.coordinates c g l = 0 := by
  let q := ((bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).p.map g).hom
  let D : tangentVectors q := ⟨_, t.comp_mem_tangentVectors q⟩
  have h := W.toFun_eq_zero t ξ g (D := D) fun a ↦ rfl
  rw [c.eq_sum_tangentVector q D, map_sum] at h
  simp only [map_smul] at h
  exact h

end SatakeTheory.CoarseFunctor.Presentation.Restriction

end
