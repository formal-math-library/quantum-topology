import Canon.Lemmas.ClassicalLanglands.TorsorDesc.ProductMaps
import Canon.Lemmas.MainEquivalence.Push.InducedFrom

/-!
# Positions of frames

Let a bundle `E` for `G` be isomorphic on a part of its base to the one that is induced from a
bundle `F` for a group `P`.  There a point of `E` and one of `F` over it differ by an element of
`G`, their position.

## Main definition

* `MainEquivalence.IsFramePosition`: the positions.

## Main results

* `MainEquivalence.exists_isFramePosition`, `MainEquivalence.IsFramePosition.unique`
* `MainEquivalence.IsFramePosition.act`: other points.
* `MainEquivalence.PushMap.IsInducedFrom.isFramePosition`: bundles with a push.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open LanglandsTheory.BunPicard
open AlgebraicGeometry.SchemeTorsor (MapOver)
open scoped MonObj

namespace MainEquivalence

variable {k : Type u} [CommRing k] {P G Y Y₀ U W : Over (Spec (CommRingCat.of k))} [GrpObj P]
  [GrpObj G] [IsAffineHom G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom] {j : P ⟶ G}
  [IsMonHom j] {E : SchemeTorsor G Y} {F : SchemeTorsor P Y₀} {q : Y ⟶ Y₀} {v : U ⟶ Y}
  (θ : MapOver (v ≫ q) (E.pullback v) (inducedAlong j F))

/-- The point `x` of `E` goes to the image of the point `y` of `F`, moved by `δ`. -/
def IsFramePosition (x : W ⟶ E.tot) (y : W ⟶ F.tot) (δ : W ⟶ G) : Prop :=
  ∃ z : W ⟶ (E.pullback v).tot, z ≫ E.pullbackFst v = x ∧
    z ≫ θ.hom = lift (y ≫ toInducedAlong j F) δ ≫ (inducedAlong j F).act

/-- Positions exist on the part where the bundles are isomorphic. -/
theorem exists_isFramePosition {x : W ⟶ E.tot} {y : W ⟶ F.tot} {a : W ⟶ U}
    (ha : a ≫ v = x ≫ E.proj) (hy : y ≫ F.proj = x ≫ E.proj ≫ q) :
    ∃ δ, IsFramePosition θ x y δ := by
  let z := (E.isPullback_pullbackFst v).lift x a ha.symm
  have hz : z ≫ (E.pullback v).proj = a := (E.isPullback_pullbackFst v).lift_snd _ _ _
  obtain ⟨δ, hδ⟩ := (inducedAlong j F).exists_eq_act (y ≫ toInducedAlong j F) (z ≫ θ.hom) (by
    rw [Category.assoc, θ.isPullback.w, reassoc_of% hz, reassoc_of% ha, Category.assoc,
      toInducedAlong_proj, hy])
  exact ⟨δ, z, (E.isPullback_pullbackFst v).lift_fst _ _ _, hδ⟩

variable {θ} {x : W ⟶ E.tot} {y : W ⟶ F.tot} {δ δ' : W ⟶ G}

/-- The value of the isomorphism at a point with a given position. -/
theorem IsFramePosition.comp_hom [Mono v] (h : IsFramePosition θ x y δ)
    {z : W ⟶ (E.pullback v).tot} (hz : z ≫ E.pullbackFst v = x) :
    z ≫ θ.hom = lift (y ≫ toInducedAlong j F) δ ≫ (inducedAlong j F).act := by
  obtain ⟨z', hz', h⟩ := h
  obtain rfl : z = z' := (E.isPullback_pullbackFst v).hom_ext (hz.trans hz'.symm)
    ((cancel_mono v).1 (by
      rw [Category.assoc, Category.assoc, ← E.pullbackFst_proj, reassoc_of% hz,
        reassoc_of% hz']))
  exact h

/-- There is one position. -/
theorem IsFramePosition.unique [Mono v] (h : IsFramePosition θ x y δ)
    (h' : IsFramePosition θ x y δ') : δ = δ' := by
  obtain ⟨z, hz, h⟩ := h
  have e := (inducedAlong j F).isPullback.hom_ext (h.symm.trans (h'.comp_hom hz))
    ((lift_fst _ _).trans (lift_fst _ _).symm)
  simpa using congrArg (· ≫ snd _ _) e

/-- Positions restrict. -/
theorem IsFramePosition.comp {W' : Over (Spec (CommRingCat.of k))} (h : IsFramePosition θ x y δ)
    (w : W' ⟶ W) : IsFramePosition θ (w ≫ x) (w ≫ y) (w ≫ δ) := by
  obtain ⟨z, rfl, h⟩ := h
  refine ⟨w ≫ z, Category.assoc _ _ _, ?_⟩
  rw [Category.assoc, h, comp_lift_assoc, Category.assoc]

/-- The positions of other points. -/
theorem IsFramePosition.act (h : IsFramePosition θ x y δ) (g : W ⟶ G) (b : W ⟶ P) :
    IsFramePosition θ (lift x g ≫ E.act) (lift y b ≫ F.act) ((b ≫ j)⁻¹ * δ * g) := by
  obtain ⟨z, rfl, h⟩ := h
  refine ⟨lift z g ≫ (E.pullback v).act, ?_, ?_⟩
  · rw [Category.assoc, E.act_pullbackFst, comp_lift_assoc, lift_fst_assoc, lift_snd]
  · rw [Category.assoc, θ.act_hom, comp_lift_assoc, lift_fst_assoc, lift_snd, h,
      ← GrpObj.RightAction.act_mul, Category.assoc, act_toInducedAlong, comp_lift_assoc,
      lift_fst_assoc, lift_snd_assoc, ← GrpObj.RightAction.act_mul, mul_assoc, mul_inv_cancel_left]

/-- **The position of the frames of a bundle with a push**: the value of the cocharacter at the
section. -/
theorem PushMap.IsInducedFrom.isFramePosition {c : Contraction P} {L : SchemeTorsor (lineUnits k) Y}
    {s : SectionOfLine L} {Q : SchemeTorsor P Y} {p : PushMap c s Q q F}
    {m : MapOver (𝟙 Y) (inducedAlong j Q) E} (h : p.IsInducedFrom j m θ) {x : W ⟶ (Q.prod L).tot}
    {u : W ⟶ lineUnits k} (hu : x ≫ Q.prodSnd L ≫ s.toFun = u ≫ lineUnitsInclusion k) {a : W ⟶ U}
    (ha : a ≫ v = x ≫ (Q.prod L).proj) : IsFramePosition θ
      (x ≫ Q.prodFst L ≫ toInducedAlong j Q ≫ m.hom) (x ≫ p.hom) (u ≫ c.cocharacter ≫ j) := by
  have hm : m.hom ≫ E.proj = (inducedAlong j Q).proj := by
    rw [m.isPullback.w, Category.comp_id]
  refine ⟨(E.isPullback_pullbackFst v).lift _ a ?_, IsPullback.lift_fst .., ?_⟩
  · rw [ha, Q.prod_proj]
    simp only [Category.assoc, hm, toInducedAlong_proj]
  · refine (h x u _ hu (IsPullback.lift_fst ..)).trans ?_
    simp only [Category.assoc, act_toInducedAlong, comp_lift_assoc, lift_fst_assoc,
      lift_snd_assoc]

end MainEquivalence
