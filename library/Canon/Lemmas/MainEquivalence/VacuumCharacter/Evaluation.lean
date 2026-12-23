import Canon.Lemmas.ClassicalLanglands.BunG.Charts.Functions
import Canon.Lemmas.LanglandsStatement.Whittaker.CharacterLifts

/-!
# Values of functions on a torsor

Let `E` be a torsor under `Spec H` and `f` a function on `E` with `ξ (b) f (p b) + a (b) = f (p)`.
The equation holds for every point `p` of `E` and every point `b` of the group with values in an
algebra.

## Main definitions

* `AlgebraicGeometry.SchemeTorsor.pointValue`: the value of a function at a point.

## Main results

* `AlgebraicGeometry.SchemeTorsor.IsCrossed.pointValue_act`: the equation at points.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace
open ClassicalLanglands BunUnipotent.Cospan HopfAlgebra

namespace AlgebraicGeometry.SchemeTorsor

variable {k : Type u} [Field k] {A B : CommAlgCat.{u} k} {G : Over (Spec (CommRingCat.of k))}
  [GrpObj G] {Y : Over (Spec (CommRingCat.of k))} (E : SchemeTorsor G Y)

/-- The value at a point over an algebra of a function on a torsor over an open of the base. -/
def pointValue (x : affineBase A ⟶ E.tot) {U : Y.left.Opens}
    (e : ⊤ ≤ x.left ⁻¹ᵁ (E.proj.left ⁻¹ᵁ U)) : totalSections Y.hom E.proj.left U →ₐ[k] A :=
  BunG.specPullback x.left ((congrArg (x.left ≫ ·) (Over.w E.proj)).trans (Over.w x)) e

variable {E}

/-- The value of a function pulled back to another scheme. -/
theorem specPullback_overMap_eq_pointValue {Z : Scheme.{u}} {z : Z ⟶ Spec (.of k)} {W : Z.Opens}
    {g : Spec (.of A) ⟶ Z} {hg : g ≫ z = Spec.map (CommRingCat.ofHom (algebraMap k A))}
    {e : ⊤ ≤ g ⁻¹ᵁ W} {h : Z ⟶ E.tot.left} {hh : h ≫ E.proj.left ≫ Y.hom = z} {U : Y.left.Opens}
    {eh : W ≤ h ⁻¹ᵁ (E.proj.left ⁻¹ᵁ U)} {x : affineBase A ⟶ E.tot} (hx : g ≫ h = x.left)
    (e' : ⊤ ≤ x.left ⁻¹ᵁ (E.proj.left ⁻¹ᵁ U)) (f : totalSections Y.hom E.proj.left U) :
    BunG.specPullback g hg e (overMap h hh eh f) = E.pointValue x e' f := by
  rw [BunG.specPullback_overMap]
  unfold pointValue
  congr

/-- Values are natural in the algebra. -/
theorem pointValue_affineMap {x : affineBase A ⟶ E.tot} {U : Y.left.Opens}
    (e : ⊤ ≤ x.left ⁻¹ᵁ (E.proj.left ⁻¹ᵁ U)) (φ : A ⟶ B) {y : affineBase B ⟶ E.tot}
    (hy : affineMap φ ≫ x = y) (e' : ⊤ ≤ y.left ⁻¹ᵁ (E.proj.left ⁻¹ᵁ U))
    (f : totalSections Y.hom E.proj.left U) :
    E.pointValue y e' f = φ.hom (E.pointValue x e f) := by
  subst hy
  exact BunG.specPullback_comp φ.hom rfl f

/-- Values of restrictions. -/
theorem pointValue_totalRes {x : affineBase A ⟶ E.tot} {U V : Y.left.Opens} (h : V ≤ U)
    (e : ⊤ ≤ x.left ⁻¹ᵁ (E.proj.left ⁻¹ᵁ V)) (e' : ⊤ ≤ x.left ⁻¹ᵁ (E.proj.left ⁻¹ᵁ U))
    (f : totalSections Y.hom E.proj.left U) :
    E.pointValue x e (totalRes Y.hom E.proj.left h f) = E.pointValue x e' f :=
  specPullback_overMap_eq_pointValue (Category.comp_id _) e' f

variable {H : Type u} [CommRing H] [HopfAlgebra k H]
  {E : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y}

/-- **The equation of a crossed function at points.** -/
theorem IsCrossed.pointValue_act {ξ a : H} {U : Y.left.Opens}
    {f : totalSections Y.hom E.proj.left U} (hf : E.IsCrossed ξ a U f) (x : affineBase A ⟶ E.tot)
    (b : H →ₐ[k] A) (e : ⊤ ≤ x.left ⁻¹ᵁ (E.proj.left ⁻¹ᵁ U)) {y : affineBase A ⟶ E.tot}
    (hy : lift x (algHomEquivSpec b) ≫ E.act = y) (e' : ⊤ ≤ y.left ⁻¹ᵁ (E.proj.left ⁻¹ᵁ U)) :
    E.pointValue y e' f * b ξ + b a = E.pointValue x e f := by
  let z : affineBase A ⟶ E.groupProdOver :=
    Over.homMk (pullback.lift x.left (algHomEquivSpec b).left (by
      refine (congrArg (x.left ≫ ·) (Over.w E.proj)).trans ((Over.w x).trans ?_)
      exact (Over.w (algHomEquivSpec b)).symm)) (by
      refine (pullback.lift_fst_assoc _ _ _ _).trans ?_
      exact (congrArg (x.left ≫ ·) (Over.w E.proj)).trans (Over.w x))
  have h₁ : z ≫ E.groupProdFst = x := Over.OverMorphism.ext (pullback.lift_fst _ _ _)
  have h₂ : z.left ≫ pullback.snd _ _ = Spec.map (CommRingCat.ofHom b.toRingHom) :=
    pullback.lift_snd _ _ _
  have h₃ : z ≫ E.groupProdAct = y := by
    rw [E.groupProdAct_eq, comp_lift_assoc, h₁, show z ≫ E.groupProdSnd = algHomEquivSpec b from
      Over.OverMorphism.ext h₂, hy]
  have e₃ : ⊤ ≤ z.left ⁻¹ᵁ (pullback.fst (E.proj.left ≫ Y.hom) (Spec.map (CommRingCat.ofHom
      (algebraMap k H))) ⁻¹ᵁ (E.proj.left ⁻¹ᵁ U)) := by
    rw [← Scheme.Hom.comp_preimage]
    exact e.trans (congrArg (fun w : affineBase A ⟶ E.tot ↦
      w.left ⁻¹ᵁ (E.proj.left ⁻¹ᵁ U)) h₁.symm).le
  let v : productSections (H := H) Y.hom E.proj.left U →ₐ[k] A :=
    BunG.specPullback z.left (Over.w z) e₃
  have k₁ : v (projMap (H := H) Y.hom E.proj.left U f) = E.pointValue x e f :=
    specPullback_overMap_eq_pointValue (congrArg CommaMorphism.left h₁) e f
  have k₂ : v (actMap Y.hom E.proj.left E.schemeAct E.schemeAct_proj U f) =
      E.pointValue y e' f :=
    specPullback_overMap_eq_pointValue (congrArg CommaMorphism.left h₃) e' f
  have k₃ : ∀ h, v (groupMap (H := H) Y.hom E.proj.left U h) = b h := fun h ↦
    (BunG.specPullback_overMap (hh := pullback.condition.symm) (toSpecSections H h)).trans
      (BunG.specPullback_toSpecSections b h₂ h)
  have := congrArg v hf
  rwa [map_add, map_mul, k₁, k₂, k₃, k₃] at this

end AlgebraicGeometry.SchemeTorsor
