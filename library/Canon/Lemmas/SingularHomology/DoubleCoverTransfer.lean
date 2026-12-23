/-
The transfer of a double cover on first homology.
-/
import Canon.Lemmas.CassonGordon.ZeroSurgery.CircleClasses.Basic
import Canon.Published2.Covering.Transfer

/-!
# The transfer of a double cover

The transfer of a double cover sends the class of a closed curve to the class of its preimage.  The
curve run twice lifts to two closed curves, which the covering transformation exchanges, and the sum
of their classes is twice the transfer.

## Main results

* `SingularHomology.integralH1.transfer`: the transfer on first homology.
* `SingularHomology.integralH1.transfer_map`: the transfer of the image of a class.
* `SingularHomology.integralH1.two_zsmul_transfer`: the transfer of a closed curve.
-/

open AlgebraicTopology CategoryTheory Published2.Covering

noncomputable section

namespace SingularHomology.integralH1

variable {E X : Type} [TopologicalSpace E] [TopologicalSpace X] {p : C(E, X)}
  (hp : IsCoveringMap p) (hfin : ∀ x, (p ⁻¹' {x}).Finite)

/-- The transfer of a finite-sheeted covering on first integral homology. -/
def transfer : integralH1 X →ₗ[ℤ] integralH1 E :=
  (Published2.Covering.transfer (p := TopCat.ofHom p) (ModuleCat.of ℤ (ULift.{0} ℤ)) 1 hp hfin).hom

variable {d : C(E, E)} (hd : ∀ e, p (d e) = p e) (hfree : ∀ e, d e ≠ e)
  (htwo : ∀ e e', p e = p e' → e' = e ∨ e' = d e)

include hd hfree htwo

/-- **The transfer of an image** under a double cover is the sum of the class and its image under
the covering transformation. -/
theorem transfer_map (c : integralH1 E) : transfer hp hfin (map p c) = c + map d c := by
  classical
  let A := ModuleCat.of ℤ (ULift.{0} ℤ)
  have key : SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom p)) A ≫
      transferChain A (p := TopCat.ofHom p) hp hfin =
        𝟙 _ + SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom d)) A := by
    refine HomologicalComplex.hom_ext _ _ fun n => SSet.chainComplex_hom_ext fun τ => ?_
    have hb := bijOn_simplex_lifts (p := TopCat.ofHom p) hp
      ((TopCat.toSSet.map (TopCat.ofHom p)).app _ τ) (stdSimplex.vertex 0)
    have hdτ : (TopCat.toSSet.map (TopCat.ofHom p)).app _
        ((TopCat.toSSet.map (TopCat.ofHom d)).app _ τ) =
          (TopCat.toSSet.map (TopCat.ofHom p)).app _ τ :=
      ((TopCat.of X).toSSetObjEquiv _).injective (ContinuousMap.ext fun t => hd _)
    have hne : τ ≠ (TopCat.toSSet.map (TopCat.ofHom d)).app _ τ := fun h => hfree _
      (congrArg (fun τ => (TopCat.of E).toSSetObjEquiv _ τ (stdSimplex.vertex 0)) h).symm
    have hs : (finite_simplex_lifts (p := TopCat.ofHom p) hp hfin
        ((TopCat.toSSet.map (TopCat.ofHom p)).app _ τ)).toFinset =
          {τ, (TopCat.toSSet.map (TopCat.ofHom d)).app _ τ} := by
      ext τ'
      rw [Set.Finite.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun h => ?_, ?_⟩
      · exact (htwo _ _ (hb.mapsTo h).symm).imp (hb.injOn h rfl) (hb.injOn h hdτ)
      · rintro (rfl | rfl)
        exacts [rfl, hdτ]
    rw [HomologicalComplex.comp_f, ← Category.assoc, SSet.ι_chainComplexMap_f,
      HomologicalComplex.add_f_apply, Preadditive.comp_add, SSet.ι_chainComplexMap_f]
    refine (Limits.Sigma.ι_desc _ _).trans ((Finset.sum_congr hs fun _ _ => rfl).trans
      ((Finset.sum_pair hne).trans ?_))
    rw [HomologicalComplex.id_f, Category.comp_id]
  have h := congrArg (HomologicalComplex.homologyMap · 1) key
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_add,
    HomologicalComplex.homologyMap_id] at h
  exact ConcreteCategory.congr_hom h c

/-- **The transfer of a closed curve.**  If the closed curve `c` lifts the curve `b` run twice,
twice the transfer of the class of `b` is the sum of those of `c` and of its image under the
covering transformation. -/
theorem two_zsmul_transfer {b : C(Circle, X)} {c : C(Circle, E)} (h : ∀ z, p (c z) = b (z ^ 2)) :
    (2 : ℤ) • transfer hp hfin (map b circleGenerator) =
      map c circleGenerator + map (d.comp c) circleGenerator := by
  have hb : b.comp (Circle.zpowMap 2) = p.comp c := ContinuousMap.ext fun z => (h z).symm
  rw [← map_zsmul, ← map_zsmul, ← map_zpowMap_circleGenerator, ← map_comp_apply, hb, map_comp_apply,
    transfer_map hp hfin hd hfree htwo, map_comp_apply]

end SingularHomology.integralH1
