/-
Bends of pairs of handlebodies and simple exchanges, with signs.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Bends.Proofs.PairBends
import Canon.Lemmas.RefinedNotions.SignedTwoHandle.Proofs.PureBounds
import Canon.Lemmas.RefinedNotions.SignedTwoHandle.Proofs.PureMorphisms

/-!
# Bends and simple exchanges

Let both handlebodies of two pairs get one more handle, and let a simple exchange change the second
ones.  In a theory of surfaces with necks the morphisms of the exchange commute with the bends.

## Main results

* `RefinedNotions.signHom_comp_of_isPairBend`: bends of pairs and changes of the class.
* `RefinedNotions.comp_pureTurn`: the morphisms for one class of degree one.
* `RefinedNotions.comp_pureHom`: the morphisms between the objects of pairs with the trivial signs.
-/

open CategoryTheory Set HeegaardFloer FloerAnalysis FloerAnalysis.Stab Bruschlinsky
open FurtherProofs.FloerNaturality BasedSurface RefinedNotions.SignedNaturality
open scoped Manifold ContDiff ENNReal

universe u v

noncomputable section

namespace RefinedNotions

variable {F F' : BasedSurface} {E : PointedDiagram} {d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F}
  {m : Fin E.k} {L₀ L N : NeckPlace E} {c : BoundaryCoordinates E.Surface 1}
  {hc : IsShrunkCoordinate c N.coord (1 / 2)} {d' : ModelSurface c ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F'}
  {K : Cut F'} {e : K.Dual} {β : Diffeo F K.base} {P Q : SignedPair F} {P' Q' : SignedPair F'}
  {C : Type u} [Category.{v} C] [Fact (1 ≤ (3 : ℝ≥0∞))]

section Classes

variable {f : Flavour} {T : SurfaceTheory f C} {B : SurfaceNecks T} {hk : E.k = 1}
  {hd : F.IsReadOn (E.w m) d} {hd' : F'.IsReadOn (oldMap c (E.w m)) d'}
  {hK : K.curve.range = d' '' (newMap c '' range torusLower)}
  {he : e.curve.range = d' '' (newMap c '' range torusUpper)}
  {hβ : ∀ x ∉ (c.coord 0).source, β (d x) = K.cap.toFun (d' (oldMap c x))}
  {hP : SignedPair.bend K e (P.move β) = P'} (hL₀ : IsShrunkCoordinate L.coord L₀.coord (1 / 2))
  {l : ℝ} (hL : IsShrunkCoordinate N.coord L.coord l) {v : PairVertex d m f P.chern}
  {v' : PairVertex (E := N.model hc) d' m f P'.chern} {κ κ₁ : H1 E.Surface}
  {κ' κ₁' : H1 (N.model hc).Surface} {i : IsClassOver c κ κ'} {i₁ : IsClassOver c κ₁ κ₁'}
include hL₀ hL

/-- **Bends and changes of the class.** -/
theorem signHom_comp_of_isBendOver (hκ : P.IsSignClass d κ) (hκ₁ : P.IsSignClass d κ₁)
    (hκ' : P'.IsSignClass (D := N.model hc) d' κ') (hκ₁' : P'.IsSignClass (D := N.model hc) d' κ₁')
    {b b₁} (hb : B.IsBendOver L hk hd hd' hK he hβ hP i v v' b)
    (hb₁ : B.IsBendOver L hk hd hd' hK he hβ hP i₁ v v' b₁) :
    T.signHom hk hk hd hd hκ hκ₁ P.move_refl v v ≫ b₁ = b ≫ T.signHom (D := N.model hc)
      (E := N.model hc) hk hk hd' hd' hκ' hκ₁' P'.move_refl v' v' :=
  (hb.comp_signHom hL₀ hL P.move_refl P'.move_refl
    (Cut.actsAs_of_notMem (image_id _) isClosed_empty
      (fun x => let ⟨q, hq⟩ := Path.Homotopic.Quotient.mk_surjective x; ⟨q, hq, fun _ => id⟩)
      fun _ _ _ _ h => h) (image_id _) hκ hκ₁ hκ' hκ₁' hb₁).symm

variable (hκ₁ : P.IsSignClass d κ₁) (hκ₁' : P'.IsSignClass (D := N.model hc) d' κ₁') {b b₁}
  (hb : B.IsPairBend L hk hd hd' hK he hβ hP v v' b)
  (hb₁ : B.IsBendOver L hk hd hd' hK he hβ hP i₁ v v' b₁)
include hb hb₁

/-- **Bends of pairs** before a change to any class. -/
theorem signHom_comp_of_isPairBend : T.signHom hk hk hd hd P.isSignClass_signClass hκ₁ P.move_refl v
    v ≫ b₁ = b ≫ T.signHom (D := N.model hc) (E := N.model hc) hk hk hd' hd'
      P'.isSignClass_signClass hκ₁' P'.move_refl v' v' := by
  obtain ⟨κ, i, hκ, b, hb, rfl⟩ := hb
  have e₁ := signHom_comp_of_isBendOver hL₀ hL P.isSignClass_signClass hκ₁ hκ hκ₁' hb hb₁
  have e₂ := T.signHom_comp (D := N.model hc) (E := N.model hc) (G := N.model hc) hk hk hk hd' hd'
    hd' hκ P'.isSignClass_signClass hκ₁' (g'' := .refl F') (fun _ => rfl) P'.move_refl P'.move_refl
    P'.move_refl v' v' v'
  exact e₁.trans ((whisker_eq b e₂.symm).trans (Category.assoc _ _ _).symm)

/-- **Bends of pairs** after a change from any class. -/
theorem signHom_comp_of_isPairBend' : T.signHom hk hk hd hd hκ₁ P.isSignClass_signClass P.move_refl
    v v ≫ b = b₁ ≫ T.signHom (D := N.model hc) (E := N.model hc) hk hk hd' hd' hκ₁'
      P'.isSignClass_signClass P'.move_refl v' v' := by
  obtain ⟨κ, i, hκ, b, hb, rfl⟩ := hb
  have e₁ := signHom_comp_of_isBendOver hL₀ hL hκ₁ P.isSignClass_signClass hκ₁' hκ hb₁ hb
  have e₂ := T.signHom_comp (D := N.model hc) (E := N.model hc) (G := N.model hc) hk hk hk hd' hd'
    hd' hκ₁' hκ P'.isSignClass_signClass (g'' := .refl F') (fun _ => rfl) P'.move_refl P'.move_refl
    P'.move_refl v' v' v'
  exact (Category.assoc _ _ _).symm.trans ((eq_whisker e₁ _).trans
    ((Category.assoc _ _ _).trans (whisker_eq b₁ e₂)))

end Classes

variable {T : SurfaceTheory .hat C}
  (hT : T.HasPureExchanges) {B : SurfaceNecks T} {hk : E.k = 1} {hd : F.IsReadOn (E.w m) d}
  {hd' : F'.IsReadOn (oldMap c (E.w m)) d'}
  {hK : K.curve.range = d' '' (newMap c '' range torusLower)}
  {he : e.curve.range = d' '' (newMap c '' range torusUpper)}
  {hβ : ∀ x ∉ (c.coord 0).source, β (d x) = K.cap.toFun (d' (oldMap c x))}
  {hP : SignedPair.bend K e (P.move β) = P'} {hQ : SignedPair.bend K e (Q.move β) = Q'}
  (hL₀ : IsShrunkCoordinate L.coord L₀.coord (1 / 2))
  (hL : IsShrunkCoordinate N.coord L.coord (1 / 64)) {v : PairVertex d m .hat P.chern}
  {v' : PairVertex (E := N.model hc) d' m .hat P'.chern} {w : PairVertex d m .hat Q.chern}
  {w' : PairVertex (E := N.model hc) d' m .hat Q'.chern}
include hL₀ hL

/-- **Bends of pairs commute with simple exchanges**, for any classes. -/
theorem comp_pureTurn (h : IsSimpleExchange P.chern Q.chern)
    (h' : IsPureExchange P'.chern Q'.chern) {κ : H1 E.Surface} {κ' : H1 (N.model hc).Surface}
    {i : IsClassOver c κ κ'} {b b₁} (hb : B.IsBendOver L hk hd hd' hK he hβ hP i v v' b)
    (hb₁ : B.IsBendOver L hk hd hd' hK he hβ hQ i w w' b₁) :
    b ≫ pureTurn (E := N.model hc) hk hd' hT h' κ' v' w' =
      pureTurn hk hd hT h.isPureExchange κ v w ≫ b₁ := by
  obtain ⟨a, H, n, ha, hoff, hn, hn'⟩ := h.exists_lowBounds hk hd L₀
  have hl := h.isPureExchange.lower_eq
  have j := congrArg (bodyCircles d m) hl
  have j' := congrArg (bodyCircles (E := N.model hc) d' m) h'.lower_eq
  have hQ' := congrArg SignedPair.chern hQ
  exact hb.comp_exchangeHom (isExchangeClass_pure hk hd hT h.isPureExchange κ)
    (isExchangeClass_pure (E := N.model hc) hk hd' hT h' κ')
    (dependsOnCircles_pairTuples (E := N.model hc) hk P'.chern)
    (fun _ hX => carries_pair_of_isTrivial (E := N.model hc) hk hd' hX)
    (dependsOnCircles_pairTuples (E := N.model hc) hk Q'.chern)
    (j' ▸ fun _ hX => carries_pair_of_isTrivial (E := N.model hc) hk hd' hX) hL₀ hL H ha hoff
    (fun hm {_ _} hσ hδ hr hδ' => ha.addCircle hk hd hd' hK he hβ (congrArg SignedPair.chern hP) hQ'
      hl hm hσ hδ hr hδ') hn hn' (hB₂ := j ▸ j' ▸ N.bends_bodyPair hc hk hd hd' hK he hβ hQ')
    (hb₁.rename j j')

/-- **Bends of pairs commute with simple exchanges.** -/
theorem comp_pureHom (h : IsSimpleExchange P.chern Q.chern) (h₁ : WithoutSigns @IsPureExchange P Q)
    (h' : WithoutSigns @IsPureExchange P' Q') {b b₁}
    (hb : B.IsPairBend L hk hd hd' hK he hβ hP v v' b)
    (hb₁ : B.IsPairBend L hk hd hd' hK he hβ hQ w w' b₁) :
    b ≫ pureHom (E := N.model hc) hk hd' hT h' v' w' = pureHom hk hd hT h₁ v w ≫ b₁ := by
  have i : IsClassOver c (0 : H1 E.Surface) (0 : H1 (N.model hc).Surface) :=
    ⟨1, 1, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨b₂, hb₂⟩ := B.exists_isBendOver hk hd hd' hK he hβ hP hL₀ hL i v v'
  obtain ⟨b₃, hb₃⟩ := B.exists_isBendOver hk hd hd' hK he hβ hQ hL₀ hL i w w'
  exact (CommSq.horiz_comp ⟨signHom_comp_of_isPairBend hL₀ hL (isSignClass_zero h₁.fst)
    (isSignClass_zero h'.fst) hb hb₂⟩ (.horiz_comp ⟨(comp_pureTurn hT hL₀ hL h h'.chern hb₂
      hb₃).symm⟩ ⟨signHom_comp_of_isPairBend' hL₀ hL (isSignClass_zero h₁.snd)
        (isSignClass_zero h'.snd) hb₁ hb₃⟩)).w.symm

end RefinedNotions
