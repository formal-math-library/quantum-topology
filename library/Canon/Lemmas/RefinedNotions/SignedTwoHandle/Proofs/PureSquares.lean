/-
Two pure exchanges of disjoint circles of the second handlebody commute, with signs.
-/
import Canon.Lemmas.RefinedNotions.SignedTwoHandle.Proofs.PureComposites
import Canon.Lemmas.RefinedNotions.SignedTwoHandle.Proofs.PureModel
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.HatSquares

/-!
# Commuting exchanges, with signs

The circle of a cut is exchanged for a dual circle, and on the surface after surgery some circles
are exchanged as well.  Both orders of the two exchanges give the same morphism between the objects
of pairs of handlebodies, for one label in the middle each.  The composites for all other labels are
zero.

## Main definition

* `RefinedNotions.HasSignedComposites`: an exchange is a composite through a handlebody.

## Main results

* `RefinedNotions.hasSignedComposites`: two exchanges in a row, on all surfaces.
* `RefinedNotions.hasSignedComposites_handle`: the two orders of two exchanges.
-/

open CategoryTheory Limits Set Function Canon HeegaardFloer FloerAnalysis
open FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality hiding pairModel vertexIso exchangeHom IsExchangeClass turnHom
open BasedSurface RefinedNotions.SignedNaturality
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions

section Relations

variable {F : BasedSurface} {P Q R S : BodyPair F}

/-- Exchanges of pairs with the trivial class of signs. -/
theorem IsPureExchange.withoutSigns (h : IsPureExchange P Q) :
    WithoutSigns @IsPureExchange (.ofBodyPair P) (.ofBodyPair Q) :=
  ⟨h, rfl, rfl⟩

/-- An exchange does not depend on the label of the second pair. -/
theorem IsPureExchange.middle_fst (h : IsPureExchange P S) (Q : MiddlePair P S.upper) :
    IsPureExchange P Q.1 where
  lower_eq := Q.2.1
  exists_system := Q.2.2.symm ▸ h.exists_system
  isPureIn := Q.2.2.symm ▸ h.isPureIn

/-- An exchange does not depend on the label of the first pair. -/
theorem IsPureExchange.middle_snd (h : IsPureExchange S R) (hS : S.lower = P.lower)
    (Q : MiddlePair P S.upper) : IsPureExchange Q.1 R where
  lower_eq := h.lower_eq.trans (hS.trans Q.2.1.symm)
  exists_system := Q.2.2.symm ▸ h.exists_system
  isPureIn := Q.2.2.symm ▸ Q.2.1.symm ▸ hS ▸ h.isPureIn

/-- The windings of the three handlebodies, for a null-homologous exchange before one of linearly
independent circles. -/
theorem IsNullExchange.inf_sup_windings_le (h : IsNullExchange P S) (h' : IsFreeExchange S R) :
    P.upper.windings ⊓ (P.lower.windings ⊔ R.upper.windings) ≤
      P.lower.windings ⊔ P.upper.windings ⊓ R.upper.windings := by
  rintro L ⟨hL, hL'⟩
  obtain ⟨A, hA, U, hU, rfl⟩ := Submodule.mem_sup.1 (h.windings_le hL)
  refine Submodule.add_mem_sup hA ⟨hU.1, h'.inf_windings_le ⟨hU.2, ?_⟩⟩
  rw [h.lower_eq]
  exact (add_mem_cancel_left (Submodule.mem_sup_left hA)).1 hL'

end Relations

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

section Homs

variable {F : BasedSurface} {P Q R : SignedPair F} {E : PointedDiagram} {m : Fin E.k}
  {d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} (hk : E.k = 1) (hd : F.IsReadOn (E.w m) d)
  {C : Type*} [Category C] {T : SurfaceTheory .hat C} (hT : T.HasPureExchanges)
  (h : WithoutSigns @IsPureExchange P Q) (h' : WithoutSigns @IsPureExchange Q R)

/-- **Composites** of exchanges of pairs with the trivial class of signs. -/
theorem pureHom_comp_pureHom (v : PairVertex d m .hat P.chern) (w : PairVertex d m .hat Q.chern)
    (u : PairVertex d m .hat R.chern) : pureHom hk hd hT h v w ≫ pureHom hk hd hT h' w u =
      T.signHom hk hk hd hd P.isSignClass_signClass (isSignClass_zero h.fst) P.move_refl v v ≫
        (pureTurn hk hd hT h.chern 0 v w ≫ pureTurn hk hd hT h'.chern 0 w u) ≫
          T.signHom hk hk hd hd (isSignClass_zero h'.snd) R.isSignClass_signClass R.move_refl u
            u := by
  have e := T.signHom_comp hk hk hk hd hd hd (isSignClass_zero h.snd) Q.isSignClass_signClass
    (isSignClass_zero h'.fst) (g'' := .refl F) (fun _ => rfl) Q.move_refl Q.move_refl Q.move_refl w
    w w
  rw [T.signHom_of_isTrivial hk hd (isSignClass_zero h.snd)
    (Diffeo.isTrivial_of_apply_eq _ fun _ => rfl) Q.move_refl, (T.on E m 0).vertexIso_self] at e
  refine (Category.assoc _ _ _).trans (whisker_eq _ ((Category.assoc _ _ _).trans
    ((whisker_eq _ ?_).trans (Category.assoc _ _ _).symm)))
  exact (Category.assoc _ _ _).symm.trans ((eq_whisker e _).trans (Category.id_comp _))

end Homs

variable {F F' : BasedSurface} {P R N : BodyPair F} {X : Body F}

/-- Handlebodies with a product of tops are carried along. -/
theorem hasTopTriple_map {f : Flavour} {C : Type*} [Category C] {E : PointedDiagram} {m : Fin E.k}
    {K : CircleMaps f m C} {d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {X Y Z : Body F}
    (h : K.HasTopTriple d X Y Z) (g : Diffeo F F') : K.HasTopTriple (d.trans g.toDiffeomorph)
      (X.map g.loops) (Y.map g.loops) (Z.map g.loops) :=
  let ⟨c, hc, hadm, hX, hY, hZ, hS⟩ := h
  ⟨c, hc, hadm, hX.map g, hY.map g, hZ.map g, hS⟩

variable {T : SurfaceTheory .hat SignedGroup.{0}} (hT : T.HasPureExchanges) (B : SurfaceNecks T)
  (hK : ∀ (E : PointedDiagram) (m : Fin E.k), (T.on E m 0).CountsTriangles) {n : ℕ}
  {x y z : Fin n → SimpleClosedCurve (𝓡 2) F}
  (hX : IsDoubleExchangeSystem R.upper P.upper X R.upper x y z)
  (hN : IsNullExchange P N) (hN' : IsFreeExchange N R)
  (h₁ : ∀ Q : MiddlePair P X, IsPureExchange P Q.1)
  (h₂ : ∀ Q : MiddlePair P X, IsPureExchange Q.1 R) (h₀ : IsPureExchange P R)
  (ht : ∀ (E : PointedDiagram) (m : Fin E.k) (d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F), E.k = 1 →
    F.IsReadOn (E.w m) d → (T.on E m 0).HasTopTriple d P.upper X R.upper)
include hK hX hN hN' ht

/-- Two exchanges in a row, over a model surface. -/
theorem exists_pureHoms_comp {g : ℕ} (c : Diffeo F (modelSurface g)) :
    let φ := pureHoms hT B
    ∃ Q₀ : MiddlePair P X, φ.hom (φ.move c (h₁ Q₀).withoutSigns) ≫
        φ.hom (φ.move c (h₂ Q₀).withoutSigns) = φ.hom (φ.move c h₀.withoutSigns) ∧
      ∀ Q, Q ≠ Q₀ → φ.hom (φ.move c (h₁ Q).withoutSigns) ≫
        φ.hom (φ.move c (h₂ Q).withoutSigns) = 0 := by
  intro φ
  cases g with
  | zero => exact (isEmpty_bodyPair.false (BodyPair.move c P)).elim
  | succ g =>
    let S := modelStage g
    have hd := S.isReadOn_chart.trans c.symm
    have ht' := hasTopTriple_map (ht S.diagram S.index _ S.k_eq_one hd) c
    have e : (S.chart.trans c.symm.toDiffeomorph).trans c.toDiffeomorph = S.chart :=
      Diffeomorph.ext fun x => c.toDiffeomorph.apply_symm_apply _
    rw [e] at ht'
    have k₁ (Q : MiddlePair (BodyPair.move c P) (X.map c.loops)) :
        IsPureExchange (BodyPair.move c P) Q.1 := by
      obtain ⟨Q, rfl⟩ := (middleEquiv P X c).surjective Q
      exact (h₁ Q).move c
    have k₂ (Q : MiddlePair (BodyPair.move c P) (X.map c.loops)) :
        IsPureExchange Q.1 (BodyPair.move c R) := by
      obtain ⟨Q, rfl⟩ := (middleEquiv P X c).surjective Q
      exact (h₂ Q).move c
    obtain ⟨Q₀, H, H'⟩ := exists_pureTurn_comp (P := BodyPair.move c P)
      (R := BodyPair.move c R) S.k_eq_one S.isReadOn_chart
      (isDoubleExchangeSystem_map hX R.normal_upper c)
      ((hN.move c).inf_sup_windings_le (hN'.move c)) hT (hK S.diagram S.index) k₁ k₂ (h₀.move c) ht'
      (S.vertex .hat _) (fun Q => S.vertex .hat Q.1) (S.vertex .hat _)
    obtain ⟨Q₀, rfl⟩ := (middleEquiv P X c).surjective Q₀
    have key (Q : MiddlePair P X) := pureHom_comp_pureHom S.k_eq_one S.isReadOn_chart hT
      (φ.move c (h₁ Q).withoutSigns) (φ.move c (h₂ Q).withoutSigns) (S.vertex .hat _)
        (S.vertex .hat _) (S.vertex .hat _)
    exact ⟨Q₀, (key Q₀).trans (whisker_eq _ (eq_whisker H _)), fun Q hQ => (key Q).trans
      ((whisker_eq _ ((eq_whisker (H' (middleEquiv P X c Q) fun h => hQ
        ((middleEquiv P X c).injective h)) _).trans zero_comp)).trans comp_zero)⟩

omit hK hX hN hN' ht in
variable (P R X) in
/-- The morphism of the exchange of the second handlebody of `P` for that of `R` is the composite
through the pair with `X` for one label of this pair.  The composites for all other labels are
zero. -/
def HasSignedComposites : Prop :=
  ∃ (h₀ : IsPureExchange P R) (h₁ : ∀ Q : MiddlePair P X, IsPureExchange P Q.1)
    (h₂ : ∀ Q : MiddlePair P X, IsPureExchange Q.1 R) (Q₀ : MiddlePair P X),
      (pureHoms hT B).all (h₁ Q₀).withoutSigns ≫ (pureHoms hT B).all (h₂ Q₀).withoutSigns =
        (pureHoms hT B).all h₀.withoutSigns ∧
      ∀ Q, Q ≠ Q₀ →
        (pureHoms hT B).all (h₁ Q).withoutSigns ≫ (pureHoms hT B).all (h₂ Q).withoutSigns = 0

include h₁ h₂ in
/-- **Two exchanges in a row** are one exchange, when the product of the top generators is the top
generator. -/
theorem hasSignedComposites : HasSignedComposites P R X hT B :=
  have h₀ := hN.isPureExchange_trans hN'
    ⟨hN'.lower_eq.trans hN.lower_eq, n, x, z, hX.both.mono le_top⟩
  ⟨h₀, h₁, h₂, exists_pureHoms_comp hT B hK hX hN hN' h₁ h₂ h₀ ht (B.pairModel.chart F)⟩

omit hX ht in
/-- **Two exchanges commute**: some circles of the surface after surgery, and the circle of the cut
for a dual one.  In both orders they are the one exchange from the first to the last handlebody, and
in some order with a pair `N` a null-homologous one comes before one of linearly independent
circles. -/
theorem hasSignedComposites_handle {K : Cut F} (e : K.Dual) {U V : Body K.base} {g : ℕ}
    {a b : Fin g → SimpleClosedCurve (𝓡 2) K.base} (hUV : IsExchangeSystem ⊤ U V a b)
    (hP : P.upper = K.addDual e U) (hR : R.upper = K.addCut V) {S S' : BodyPair F}
    (hS : S.upper = K.addDual e V) (hS' : S'.upper = K.addCut U) (h₁ : IsPureExchange P S)
    (h₂ : IsPureExchange S R) (h₁' : IsPureExchange P S') (h₂' : IsPureExchange S' R) :
    HasSignedComposites P R S.upper hT B ∧ HasSignedComposites P R S'.upper hT B := by
  have hUV' : IsExchangeSystem V U V a b := ⟨hUV.left, hUV.right, hUV.disjoint, fun i =>
    (hUV.exchange i).imp_right fun h => ⟨hUV.right.isOfSystem.2.2.2.2.1 i, h.2⟩⟩
  obtain ⟨⟨c, c', c'', hc⟩, b, b', b'', hb⟩ :=
    hUV'.exists_double_handle hUV.right.isOfSystem.2.2.2.1 e
  rw [← hP, ← hR, ← hS] at hc
  rw [← hP, ← hR, ← hS'] at hb
  refine ⟨hasSignedComposites hT B hK hc hN hN' h₁.middle_fst (h₂.middle_snd h₁.lower_eq)
    fun E m d hk hd => ?_, hasSignedComposites hT B hK hb hN hN' h₁'.middle_fst
      (h₂'.middle_snd h₁'.lower_eq) fun E m d hk hd => ?_⟩
  · rw [hP, hR, hS]
    exact ((T.on E m 0).hasTopTriple hk hd hUV' e).1
  · rw [hP, hR, hS']
    exact ((T.on E m 0).hasTopTriple hk hd hUV' e).2

end RefinedNotions
