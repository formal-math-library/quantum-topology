/-
The objects of pairs of handlebodies at the circles of any diagram.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.PlainReadings
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.SurfaceGroups

/-!
# The object of a pair of handlebodies at the circles of a diagram

Circles on the surface of a diagram that belong to a pair of handlebodies have an object in a theory
of surfaces, which is identified with that of the pair.  The Floer groups of a based manifold are
carried to the objects of its circles.

## Main definition

* `RefinedNotions.SignedNaturality.SurfaceNecks.circleHom`: the identification.

## Main result

* `RefinedNotions.SignedNaturality.OwnGroups.iso_comp_carry_comp_circleHom`: Floer groups.
-/

open CategoryTheory HeegaardFloer FloerAnalysis Bruschlinsky
open FurtherProofs.FloerNaturality BasedSurface
open scoped Manifold ContDiff ENNReal

universe u v

noncomputable section

namespace RefinedNotions.SignedNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {F : BasedSurface} {E : PointedDiagram}
  {e : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {m : Fin E.k} (hk : E.k = 1) (he : F.IsReadOn (E.w m) e)
  {P Q : SignedPair F} {κ : H1 E.Surface}

section Circles

variable {f : Flavour} {C : Type u} [Category.{v} C] {T : SurfaceTheory f C} (B : SurfaceNecks T)
  (hκ : P.IsSignClass e κ) (v : PairVertex e m f P.chern)

namespace SurfaceNecks

/-- The object of circles of a pair is that of its image over a model surface. -/
def modelHom {g : ℕ} {φ : Diffeo F (modelSurface g)} {P' : SignedPair (modelSurface g)}
    (h : P.move φ = P') : (T.on E m κ).complex v ⟶ modelObj T P' :=
  match g with
  | 0 => (isEmpty_bodyPair.false P'.chern).elim
  | g + 1 => T.signHom hk (modelStage g).k_eq_one he (modelStage g).isReadOn_chart hκ
      P'.isSignClass_signClass h v ((modelStage g).vertex f P'.chern)

/-- **The object of circles** of a pair is that of the pair. -/
def circleHom : (T.on E m κ).complex v ⟶ B.pairModel.toBendTheory.obj P :=
  modelHom hk he hκ v (φ := B.pairModel.chart F) rfl

/-- It is an isomorphism. -/
theorem isIso_circleHom : IsIso (B.circleHom hk he hκ v) := by
  have key : ∀ {g : ℕ} {φ : Diffeo F (modelSurface g)} {P' : SignedPair (modelSurface g)}
      (h : P.move φ = P'), IsIso (modelHom (T := T) hk he hκ v h) := by
    intro g φ P' h
    cases g with
    | zero => exact (isEmpty_bodyPair.false P'.chern).elim
    | succ g =>
      exact T.isIso_signHom hk (modelStage g).k_eq_one he (modelStage g).isReadOn_chart hκ
        P'.isSignClass_signClass h v ((modelStage g).vertex f P'.chern)
  exact key _

end SurfaceNecks

end Circles

variable {X : BasedThreeManifold} {s : X.SpinClass} {n : FloerVertex X .hat s}
  {o : n.diagram.Orientations} {T : SurfaceTheory .hat SignedGroup.{0}} (B : SurfaceNecks T)
  (G : OwnGroups T s) (ho : IsAbsoluteFor s o) {hd : 0 < n.diagram.genus + 1 - 1}
  {d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} (h : IsUnsignedPair s n.diagram d P)
  (hκ : P.IsSignClass e κ)

/-- **The Floer groups** of a based manifold are carried to the objects of its circles. -/
theorem OwnGroups.iso_comp_carry_comp_circleHom {v : PairVertex e m .hat P.chern}
    (hv : IsCarried (P := AnalyticBridge.pointed n.diagram hd) (d.trans e.symm) (ownPath n hd)
      v.path) {h₀} : (G.iso ho hd).hom ≫ T.carry (0 : Fin 1) m (κ := 0) (κ' := κ) hv h₀ ≫
        B.circleHom hk he hκ v = (G.plainReading B).homAll ho h := by
  by_cases hne : (n.diagram.spinGenerators s).Nonempty
  swap
  · exact (isZero_officialGroup hne o).eq_of_src _ _
  obtain ⟨χ, hχ⟩ := exists_isChernFunction_inclusion n.diagram s
  have e₀ : h.ownHom T hk he hd hne hχ hκ v =
      T.carry (0 : Fin 1) m (κ := 0) (κ' := κ) hv h₀ :=
    T.carryHom_eq_carryVertex _ _ _ _ _ (v := ownSpinVertex hd hχ) hv
  have key : ∀ {g : ℕ} {φ : Diffeo F (modelSurface g)} {P' : SignedPair (modelSurface g)}
      (hP : P.move φ = P') (h' : IsUnsignedPair s n.diagram (d.trans φ.toDiffeomorph) P'),
      (G.iso ho hd).hom ≫ h.ownHom T hk he hd hne hχ hκ v ≫
        SurfaceNecks.modelHom hk he hκ v hP = (G.plainReading B).hom ho h' := by
    intro g φ P' hP h'
    cases g with
    | zero => exact (isEmpty_bodyPair.false P'.chern).elim
    | succ g =>
      let S := modelStage g
      exact (whisker_eq _ (h.ownHom_comp_signHom T hk he hd hne hχ hκ S.k_eq_one S.isReadOn_chart hP
        (fun _ => rfl) h' P'.isSignClass_signClass v (S.vertex .hat P'.chern))).trans
          (G.hom_eq S.k_eq_one S.isReadOn_chart ho h' P'.isSignClass_signClass _ hd hne hχ)
  exact e₀ ▸ key _ _

end RefinedNotions.SignedNaturality
