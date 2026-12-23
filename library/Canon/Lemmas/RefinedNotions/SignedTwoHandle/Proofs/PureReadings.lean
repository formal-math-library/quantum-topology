/-
The morphisms of pure exchanges at the circles of any diagram.
-/
import Canon.Lemmas.RefinedNotions.SignedTwoHandle.Proofs.CircleReadings
import Canon.Lemmas.RefinedNotions.SignedTwoHandle.Proofs.PureModel

/-!
# Pure exchanges at the circles of a diagram

Circles on the surface of a diagram that belong to a pair of handlebodies have an object in a theory
of surfaces, which is identified with that of the pair.  The natural morphisms of pure exchanges are
then the morphisms of exchanges of circles.  So are homomorphisms between Floer groups of based
manifolds that exchange circles.

## Main results

* `RefinedNotions.SignedNaturality.SurfaceNecks.circleHom_comp_pureHoms`: exchanges of circles.
* `RefinedNotions.SignedNaturality.OwnGroups.homAll_comp_pureHoms`: homomorphisms of Floer groups that
  are exchanges of circles.
-/

open CategoryTheory FloerAnalysis FurtherProofs.FloerNaturality BasedSurface
open scoped Manifold ContDiff ENNReal

universe u v

noncomputable section

namespace RefinedNotions.SignedNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {F : BasedSurface} {E : PointedDiagram}
  {e : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {m : Fin E.k} (hk : E.k = 1) (he : F.IsReadOn (E.w m) e)
  {P Q : SignedPair F} (h : WithoutSigns @IsPureExchange P Q)

/-- **Exchanges of circles** are the natural morphisms of pure exchanges. -/
theorem SurfaceNecks.circleHom_comp_pureHoms {C : Type u} [Category.{v} C]
    {T : SurfaceTheory .hat C} (hT : T.HasPureExchanges) (B : SurfaceNecks T)
    (v : PairVertex e m .hat P.chern) (w : PairVertex e m .hat Q.chern) :
    B.circleHom hk he (isSignClass_zero h.fst) v ≫ (pureHoms hT B).all h =
      pureTurn hk he hT h.chern 0 v w ≫ B.circleHom hk he (isSignClass_zero h.snd) w := by
  have key : ∀ {g : ℕ} {φ : Diffeo F (modelSurface g)} {P' Q' : SignedPair (modelSurface g)}
      (hP : P.move φ = P') (hQ : Q.move φ = Q') (h' : WithoutSigns @IsPureExchange P' Q'),
      modelHom hk he (isSignClass_zero h.fst) v hP ≫ (pureHoms hT B).hom h' =
        pureTurn hk he hT h.chern 0 v w ≫ modelHom hk he (isSignClass_zero h.snd) w hQ := by
    intro g φ P' Q' hP hQ h'
    cases g with
    | zero => exact (isEmpty_bodyPair.false P'.chern).elim
    | succ g =>
      let S := modelStage g
      have e₁ := T.signHom_comp hk S.k_eq_one S.k_eq_one he S.isReadOn_chart S.isReadOn_chart
        (isSignClass_zero h.fst) P'.isSignClass_signClass (isSignClass_zero h'.fst) (g'' := φ)
        (fun _ => rfl) hP P'.move_refl hP v (S.vertex .hat P'.chern) (S.vertex .hat P'.chern)
      have e₂ := pureTurn_comp_signHom hk S.k_eq_one he S.isReadOn_chart hT h h' hP hQ v w
        (S.vertex .hat P'.chern) (S.vertex .hat Q'.chern)
      have e₃ := T.signHom_comp hk S.k_eq_one S.k_eq_one he S.isReadOn_chart S.isReadOn_chart
        (isSignClass_zero h.snd) (isSignClass_zero h'.snd) Q'.isSignClass_signClass (g'' := φ)
        (fun _ => rfl) hQ Q'.move_refl hQ w (S.vertex .hat Q'.chern) (S.vertex .hat Q'.chern)
      refine (Category.assoc _ _ _).symm.trans ((eq_whisker e₁ _).trans
        ((Category.assoc _ _ _).symm.trans ((eq_whisker e₂.symm _).trans
          ((Category.assoc _ _ _).trans (whisker_eq _ e₃)))))
  exact key _ _ _

/-- **Homomorphisms of Floer groups** that are a pure exchange of circles on some surface are read
as its natural morphism. -/
theorem OwnGroups.homAll_comp_pureHoms {X₀ X : BasedThreeManifold} {s₀ : X₀.SpinClass}
    {s : X.SpinClass} {n₀ : FloerVertex X₀ .hat s₀} {n : FloerVertex X .hat s}
    {o₀ : n₀.diagram.Orientations} {o : n.diagram.Orientations}
    {T : SurfaceTheory .hat SignedGroup.{0}} (hT : T.HasPureExchanges) (B : SurfaceNecks T)
    (G₀ : OwnGroups T s₀) (G : OwnGroups T s) (ho₀ : IsAbsoluteFor s₀ o₀) (ho : IsAbsoluteFor s o)
    {hd₀ : 0 < n₀.diagram.genus + 1 - 1} {hd : 0 < n.diagram.genus + 1 - 1}
    {d₀ : n₀.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F}
    (h₀ : IsUnsignedPair s₀ n₀.diagram d₀ P) (h' : IsUnsignedPair s n.diagram d Q)
    {v : PairVertex e m .hat P.chern} {w : PairVertex e m .hat Q.chern}
    (hv : IsCarried (P := AnalyticBridge.pointed n₀.diagram hd₀) (d₀.trans e.symm) (ownPath n₀ hd₀)
      v.path)
    (hw : IsCarried (P := AnalyticBridge.pointed n.diagram hd) (d.trans e.symm) (ownPath n hd)
      w.path) {hκ hκ'} {φ : officialGroup n₀ o₀ ⟶ officialGroup n o}
    (hφ : φ ≫ (G.iso ho hd).hom ≫ T.carry (0 : Fin 1) m (κ := 0) (κ' := 0) hw hκ' =
      (G₀.iso ho₀ hd₀).hom ≫ T.carry (0 : Fin 1) m (κ := 0) (κ' := 0) hv hκ ≫
        pureTurn hk he hT h.chern 0 v w) :
    (G₀.plainReading B).homAll ho₀ h₀ ≫ (pureHoms hT B).all h =
      φ ≫ (G.plainReading B).homAll ho h' := by
  rw [← G₀.iso_comp_carry_comp_circleHom hk he B ho₀ h₀ (isSignClass_zero h.fst) hv (h₀ := hκ),
    ← G.iso_comp_carry_comp_circleHom hk he B ho h' (isSignClass_zero h.snd) hw (h₀ := hκ')]
  refine (Category.assoc _ _ _).trans ((whisker_eq _ ((Category.assoc _ _ _).trans
    (whisker_eq _ (B.circleHom_comp_pureHoms hk he h hT v w)))).trans ?_)
  have e₁ := eq_whisker hφ (B.circleHom hk he (isSignClass_zero h.snd) w)
  simp only [Category.assoc] at e₁
  exact e₁.symm

end RefinedNotions.SignedNaturality
