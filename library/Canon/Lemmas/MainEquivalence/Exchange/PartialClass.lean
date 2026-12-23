import Canon.Lemmas.MainEquivalence.Hecke.GluedClass

/-!
# Torsors on an open part that contains a disc

Let a scheme be glued from an open part and a disc, and let another open part contain the disc. A
torsor on the second part and one on the whole agree on the second part if they agree on the common
part and have one class on the disc.

## Main results

* `AlgebraicGeometry.TrivialisedTorsor.hasGlueCharts_of_comp_eq`: the gluing charts of the part.
* `AlgebraicGeometry.TrivialisedTorsor.exists_mapOver_of_toClass_ofPart_eq`: the torsors agree.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open BeilinsonDrinfeldGrassmannian LanglandsStatement

namespace AlgebraicGeometry.TrivialisedTorsor

open SchemeTorsor (MapOver)

variable {k : Type u} [Field k] {Y U D E V W : Over (Spec (CommRingCat.of k))} {j : U ⟶ Y}
  {i : D ⟶ Y} {u : E ⟶ U} {w : E ⟶ D} {c : V ⟶ Y} {i' : D ⟶ V}
  (hi : i' ≫ c = i) {r : W ⟶ U} {r' : W ⟶ V} (hW : IsPullback r r' j c)

include hi hW in
/-- Gluing charts restrict to an open part that contains the disc. -/
theorem hasGlueCharts_of_comp_eq [IsOpenImmersion c.left] (h : HasGlueCharts j i) :
    HasGlueCharts r' i' := by
  have : Mono c.left := inferInstance
  have : Mono c := Over.mono_of_mono_left _
  subst hi
  exact h.of_isPullback hW ⟨⟨Category.id_comp _⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => s.fst)
    (fun s => Category.comp_id _) (fun s => (cancel_mono c).1 ((Category.assoc _ _ _).trans
      s.condition)) fun s m h _ => (Category.comp_id m).symm.trans h⟩⟩

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
  {P : SchemeTorsor (hopfGroup k H) W} {N : SchemeTorsor (hopfGroup k H) V}
  {S : SchemeTorsor (hopfGroup k H) Y} (a : MapOver r' P N) (b : MapOver (r ≫ j) P S)
  {t : E ⟶ P.tot}

include hi hW in
/-- **Torsors on an open part and on the whole**, with one restriction to a smaller part and one
class on the disc, agree. -/
theorem exists_mapOver_of_toClass_ofPart_eq [IsOpenImmersion c.left] (h : HasGlueCharts j i)
    (hE : IsPullback u w j i) (ht : t ≫ P.proj ≫ r = u) (ht' : t ≫ P.proj ≫ r' = w ≫ i')
    (hN : (t ≫ a.hom) ≫ N.proj = w ≫ i') (hS : (t ≫ b.hom) ≫ S.proj = w ≫ i)
    (hc : (ofPart N i' w (t ≫ a.hom) hN).toClass = (ofPart S i w (t ≫ b.hom) hS).toClass) :
    ∃ m : MapOver c N S, a.hom ≫ m.hom = b.hom := by
  subst hi ht
  have hE' : IsPullback (t ≫ P.proj) w r' i' :=
    .of_right (h₁₂ := r) (v₁₃ := j) (h₂₂ := c) (by rwa [Category.assoc])
      ((Category.assoc _ _ _).trans ht') hW
  let e := (MapOver.ofPullback S c).lift b r' hW.w.symm
  have he : e.hom ≫ S.pullbackFst c = b.hom := MapOver.lift_hom_fst _ _ _ _
  have hS' : (t ≫ e.hom) ≫ (S.pullback c).proj = w ≫ i' := by
    rw [Category.assoc, e.isPullback.w, ht']
  have q := toClass_ofPart (MapOver.ofPullback S c) (i := i' ≫ c) (i' := i') (j := w) (j' := w)
    (d := 𝟙 D) (v := 𝟙 E) (Category.id_comp _)
    ((Category.id_comp w).trans (Category.comp_id w).symm) hS hS'
    ((Category.assoc _ _ _).trans ((congrArg (t ≫ ·) he).trans (Category.id_comp _).symm))
  rw [Class.pullback_eq_self _ rfl rfl] at q
  obtain ⟨m, hm⟩ := exists_mapOver_of_toClass_eq (hasGlueCharts_of_comp_eq rfl hW h) hE' rfl e a
    (q.trans hc.symm)
  refine ⟨m.compOver (.ofPullback S c) (Category.id_comp c), ?_⟩
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ S.pullbackFst c) hm).trans he)

end AlgebraicGeometry.TrivialisedTorsor

end
