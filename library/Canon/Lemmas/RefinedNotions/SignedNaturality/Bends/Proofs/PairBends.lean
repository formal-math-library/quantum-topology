/-
Bends of the objects of pairs of handlebodies with signs.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Bends.Proofs.BendMotions
import Canon.Lemmas.RefinedNotions.SignedNaturality.Bends.Proofs.ExchangeBends
import Canon.Lemmas.RefinedNotions.SignedNaturality.Bends.Proofs.SignClasses
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.BentExchanges
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.SewnMotions

/-!
# Bends of pairs of handlebodies with signs

The surface of a diagram with a torus in the place of a disc is read on a based surface with a
handle.  The objects of a pair of handlebodies with signs are compared with those of the pair that
has one more handle each.  The class of the pair is one of the new surface that is trivial on the
torus, and it has the values of the signs of the new pair.  So a bend for such a class, followed by
a change of the class, is a morphism between the two objects.

## Main definition

* `RefinedNotions.SignedNaturality.SurfaceNecks.IsPairBend`: bends of pairs with signs.

## Main results

* `RefinedNotions.SignedNaturality.SurfaceNecks.exists_isPairBend`: they exist.
* `RefinedNotions.SignedNaturality.SurfaceNecks.IsPairBend.comp_pairHom`: diffeomorphisms.
* `RefinedNotions.SignedNaturality.SurfaceNecks.IsPairBend.comp_rightHom`: exchanges.
-/

open CategoryTheory Set Function HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FurtherTheory.FloerNaturality Bruschlinsky FurtherProofs.NeckTriangles
open FurtherProofs.FloerNaturality hiding vertexIso pairMap rightHom exchangeHom
  IsExchangeClass IsBend IsPairBend
open BasedSurface
open scoped Manifold ContDiff ENNReal

universe u v

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {F F' : BasedSurface} {E : PointedDiagram} {d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F}
  {m : Fin E.k} {L₀ L N : NeckPlace E} {c : BoundaryCoordinates E.Surface 1}
  {hc : IsShrunkCoordinate c N.coord (1 / 2)} {d' : ModelSurface c ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F'}
  {K : Cut F'} {e : K.Dual} {β : Diffeo F K.base} {P Q : SignedPair F} {P' Q' : SignedPair F'}

/-- **Classes over those of a pair**: a class with the values of the signs of a pair is one of the
new surface that is trivial on the torus, with the values of the signs of the pairs with one more
handle on both sides. -/
theorem SignedPair.IsSignClass.exists_isClassOver {κ : H1 E.Surface} (hκ : P.IsSignClass d κ)
    (hc : IsShrunkCoordinate c N.coord (1 / 2))
    (hK : K.curve.range = d' '' (newMap c '' range torusLower))
    (hβ : ∀ x ∉ (c.coord 0).source, β (d x) = K.cap.toFun (d' (oldMap c x))) :
    ∃ κ' : H1 (N.model hc).Surface, IsClassOver c κ κ' ∧
      (SignedPair.sum K (P.move β)).IsSignClass (D := N.model hc) d' κ' ∧
      ∀ e : K.Dual, (SignedPair.bend K e (P.move β)).IsSignClass (D := N.model hc) d' κ' := by
  obtain ⟨κ₀, h₀, rfl⟩ := hκ
  obtain ⟨κ₁, rfl⟩ := β.pullback_surjective κ₀
  obtain ⟨κ', u, u', hκ', e, e', hu, hu'⟩ := exists_modelClass hc hK hβ κ₁
  have hl : β.label P.sign = _ := (congrArg β.label h₀).trans (label_signLabel β _ _ κ₁)
  exact ⟨_, ⟨u, u', e.symm, rfl, hu, hu'⟩,
    ⟨κ', (congrArg (K.label _) hl).trans (cutLabel_signLabel hκ'), e'⟩,
    fun _ => ⟨κ', (congrArg (K.label _) hl).trans (cutLabel_signLabel_dual hκ'), e'⟩⟩

variable {C : Type u} [Category.{v} C]

/-- A square with other names for two of its sides. -/
private theorem comp_eq_of_eq {A A' B B' : C} {b : A ⟶ B} {b' : A' ⟶ B'} {r r₀ : B ⟶ B'}
    {t t₀ : A ⟶ A'} (hr : r = r₀) (ht : t = t₀) (h : b ≫ r₀ = t₀ ≫ b') : b ≫ r = t ≫ b' := by
  rw [hr, ht, h]

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {f : Flavour} {T : SurfaceTheory f C} (B : SurfaceNecks T)
  (hk : E.k = 1) (hd : F.IsReadOn (E.w m) d)
  (hd' : F'.IsReadOn (oldMap c (E.w m)) d')
  (hK : K.curve.range = d' '' (newMap c '' range torusLower))
  (he : e.curve.range = d' '' (newMap c '' range torusUpper))
  (hβ : ∀ x ∉ (c.coord 0).source, β (d x) = K.cap.toFun (d' (oldMap c x)))
  (hP : SignedPair.bend K e (P.move β) = P') (hQ : SignedPair.bend K e (Q.move β) = Q')

namespace SurfaceNecks

variable (L) in
/-- Bends of the systems of a pair, for two classes of degree one. -/
abbrev IsBendOver {κ : H1 E.Surface} {κ' : H1 (N.model hc).Surface} (h : IsClassOver c κ κ')
    (v : PairVertex d m f P.chern) (v' : PairVertex (E := N.model hc) d' m f P'.chern)
    (g : (T.on E m κ).complex v ⟶ (T.on (N.model hc) m κ').complex v') : Prop :=
  (B.on hc m h).IsBend L (isSidedClass_isPairSetting hk hd) (hasReferences_isPairSetting hk hd)
    (N.bends_bodyPair hc hk hd hd' hK he hβ (congrArg SignedPair.chern hP))
    (isSidedClass_isPairSetting (E := N.model hc) (m := m) hk hd')
    (hasReferences_isPairSetting (E := N.model hc) (m := m) hk hd') v v' g

variable (L) in
/-- **Bends of pairs of handlebodies with signs**: the morphism `g` from the object of the pair `P`
to that of the pair `P'` with one more handle each is a bend for a class that is trivial on the
torus, followed by the change of the class. -/
def IsPairBend (v : PairVertex d m f P.chern)
    (v' : PairVertex (E := N.model hc) d' m f P'.chern)
    (g : T.pairObj P v ⟶ T.pairObj (D := N.model hc) P' v') : Prop :=
  ∃ (κ : H1 (N.model hc).Surface) (h : IsClassOver c (P.signClass d) κ)
    (hκ : P'.IsSignClass (D := N.model hc) d' κ)
    (g₀ : T.pairObj P v ⟶ (T.on (N.model hc) m κ).complex v'),
    B.IsBendOver L hk hd hd' hK he hβ hP h v v' g₀ ∧
      g₀ ≫ T.signHom (D := N.model hc) (E := N.model hc) hk hk hd' hd' hκ P'.isSignClass_signClass
        P'.move_refl v' v' = g

/-- Every pair has a bend for any two classes, and it is an isomorphism. -/
theorem exists_isBendOver (hL₀ : IsShrunkCoordinate L.coord L₀.coord (1 / 2))
    (hL : IsShrunkCoordinate N.coord L.coord (1 / 64)) {κ : H1 E.Surface}
    {κ' : H1 (N.model hc).Surface} (h : IsClassOver c κ κ') (v : PairVertex d m f P.chern)
    (v' : PairVertex (E := N.model hc) d' m f P'.chern) :
    ∃ g : (T.on E m κ).complex v ≅ (T.on (N.model hc) m κ').complex v',
      B.IsBendOver L hk hd hd' hK he hβ hP h v v' g.hom :=
  let ⟨g, hg, _⟩ := (B.on hc m h).existsUnique_isBend (L := L) _ _
    (N.bends_bodyPair hc hk hd hd' hK he hβ (congrArg SignedPair.chern hP)) _ _
    (fun _ hX => carries_pair_of_isTrivial hk hd hX)
    (dependsOnCircles_pairTuples (E := N.model hc) hk _)
    (fun _ hX => carries_pair_of_isTrivial (E := N.model hc) hk hd' hX) hL₀ hL v v'
  ⟨g, hg⟩

/-- **Every pair has a bend**, and it is an isomorphism. -/
theorem exists_isPairBend (hL₀ : IsShrunkCoordinate L.coord L₀.coord (1 / 2))
    (hL : IsShrunkCoordinate N.coord L.coord (1 / 64)) (v : PairVertex d m f P.chern)
    (v' : PairVertex (E := N.model hc) d' m f P'.chern) :
    ∃ g : T.pairObj P v ≅ T.pairObj (D := N.model hc) P' v',
      B.IsPairBend L hk hd hd' hK he hβ hP v v' g.hom := by
  obtain ⟨κ, h, -, hκ⟩ := P.isSignClass_signClass.exists_isClassOver hc hK hβ
  obtain ⟨g, hg⟩ := B.exists_isBendOver hk hd hd' hK he hβ hP hL₀ hL h v v'
  have hκ' : P'.IsSignClass (D := N.model hc) d' κ := hP ▸ hκ e
  exact ⟨g ≪≫ @asIso _ _ _ _ _ (T.isIso_signHom (D := N.model hc) (E := N.model hc) hk hk hd' hd'
    hκ' P'.isSignClass_signClass P'.move_refl v' v'), κ, h, hκ', g.hom, hg, rfl⟩

variable {B hk hd hd' hK he hβ hP hQ} (hL₀ : IsShrunkCoordinate L.coord L₀.coord (1 / 2))
  {v : PairVertex d m f P.chern} {v' : PairVertex (E := N.model hc) d' m f P'.chern}
  {w : PairVertex d m f Q.chern} {w' : PairVertex (E := N.model hc) d' m f Q'.chern}
include hL₀

section Diffeos

variable {l : ℝ} (hL : IsShrunkCoordinate N.coord L.coord l) {g : Diffeo F F} {g' : Diffeo F' F'}
  (h : P.move g = Q) (h' : P'.move g' = Q')
include hL

/-- **Bends and diffeomorphisms** that keep the circles of the handle, for any classes. -/
theorem IsBendOver.comp_signHom (hg : K.ActsAs β g' g)
    (hge : g' '' e.curve.range = e.curve.range) {κ κ₁ : H1 E.Surface}
    {κ' κ₁' : H1 (N.model hc).Surface} {i : IsClassOver c κ κ'} {i₁ : IsClassOver c κ₁ κ₁'}
    (hκ : P.IsSignClass d κ) (hκ₁ : Q.IsSignClass d κ₁)
    (hκ' : P'.IsSignClass (D := N.model hc) d' κ')
    (hκ₁' : Q'.IsSignClass (D := N.model hc) d' κ₁') {b b₁}
    (hb : B.IsBendOver L hk hd hd' hK he hβ hP i v v' b)
    (hb₁ : B.IsBendOver L hk hd hd' hK he hβ hQ i₁ w w' b₁) :
    b ≫ T.signHom (D := N.model hc) (E := N.model hc) hk hk hd' hd' hκ' hκ₁' h' v' w' =
      T.signHom hk hk hd hd hκ hκ₁ h v w ≫ b₁ := by
  obtain ⟨g₁', g₁, σ, θ, hl, hA, hθ, hX, hXo, hXn⟩ :=
    exists_sewn_diffeo hk hd hd' hK he hβ hL₀ hL hg.image_curve hge
  obtain ⟨h₁, e₁⟩ := T.exists_signHom_eq hk hd hκ (hA.loops_eq hg hl) hκ₁ h v w
  obtain ⟨h₁', e₁'⟩ := T.exists_signHom_eq (D := N.model hc) hk hd' hκ' hl hκ₁' h' v' w'
  rw [← e₁, ← e₁']
  exact B.comp_carryHom hθ hXo hXn i i₁
    (carries_pair hk hd (apply_readMotion hk hd g₁) (congrArg SignedPair.chern h₁))
    (X' := readMotion (E := N.model hc) hk hd' g₁') _ hX hL₀ hL _
    (fun _ hX => carries_pair_of_isTrivial hk hd hX) hb hb₁

/-- **Bends and diffeomorphisms** that keep the circles of the handle. -/
theorem IsPairBend.comp_pairHom (hg : K.ActsAs β g' g)
    (hge : g' '' e.curve.range = e.curve.range) {b b₁}
    (hb : B.IsPairBend L hk hd hd' hK he hβ hP v v' b)
    (hb₁ : B.IsPairBend L hk hd hd' hK he hβ hQ w w' b₁) :
    b ≫ T.pairHom (D := N.model hc) (E := N.model hc) hk hk hd' hd' h' v' w' =
      T.pairHom hk hk hd hd h v w ≫ b₁ := by
  obtain ⟨κ, i, hκ, b, hb, rfl⟩ := hb
  obtain ⟨κ₁, i₁, hκ₁, b₁, hb₁, rfl⟩ := hb₁
  have e := hb.comp_signHom hL₀ hL h h' hg hge P.isSignClass_signClass Q.isSignClass_signClass hκ
    hκ₁ hb₁
  have e₁ := T.signHom_comp (D := N.model hc) (E := N.model hc) (G := N.model hc) hk hk hk hd' hd'
    hd' hκ P'.isSignClass_signClass Q'.isSignClass_signClass (g'' := g') (fun _ => rfl) P'.move_refl
    h' h' v' v' w'
  have e₂ := T.signHom_comp (D := N.model hc) (E := N.model hc) (G := N.model hc) hk hk hk hd' hd'
    hd' hκ hκ₁ Q'.isSignClass_signClass (g'' := g') (fun _ => rfl) h' Q'.move_refl h' v' w' w'
  exact (CommSq.horiz_comp ⟨e⟩ ⟨e₁.trans e₂.symm⟩).w

end Diffeos

variable (hL : IsShrunkCoordinate N.coord L.coord (1 / 64)) (h : signedPairs.Exchange P Q)
  (h' : signedPairs.Exchange P' Q')
include hL

/-- **Bends of pairs commute with exchanges** of handlebodies, for any classes. -/
theorem IsBendOver.comp_turnOver {κ : H1 E.Surface} {κ' : H1 (N.model hc).Surface}
    {i : IsClassOver c κ κ'} {b b₁} (hb : B.IsBendOver L hk hd hd' hK he hβ hP i v v' b)
    (hb₁ : B.IsBendOver L hk hd hd' hK he hβ hQ i w w' b₁) :
    b ≫ T.turnOver (D := N.model hc) hk hd' h'.1 κ' v' w' = T.turnOver hk hd h.1 κ v w ≫ b₁ := by
  obtain ⟨χ, hχ, a, hg, hoff⟩ := exists_isGuardedFamily_closedDisc hk hd L₀ P.chern Q.chern
  obtain ⟨χ', ho, -, hχ'⟩ := exists_isPairingOver hc hk hK hβ hχ
  obtain ⟨n, hn, hn'⟩ := (isExchangeSetting_exchangeTuples hk hd h.1 hχ hg .minus).exists_lowBounds
    (V := hg.areFamilies.turnGens m (pairTuples d m P.chern) (pairTuples d m Q.chern)) rfl rfl rfl
    rfl rfl rfl
  have j := congrArg (bodyCircles d m) h.1.lower_eq
  have j' := congrArg (bodyCircles (E := N.model hc) d' m) h'.1.lower_eq
  have hQ' := congrArg SignedPair.chern hQ
  exact hb.comp_exchangeHom (isExchangeClass_pair hk hd h.1 (T.on E m κ))
    (isExchangeClass_pair (E := N.model hc) hk hd' h'.1 (T.on (N.model hc) m κ'))
    (dependsOnCircles_pairTuples (E := N.model hc) hk P'.chern)
    (fun _ hX => carries_pair_of_isTrivial (E := N.model hc) hk hd' hX)
    (dependsOnCircles_pairTuples (E := N.model hc) hk Q'.chern)
    (j' ▸ fun _ hX => carries_pair_of_isTrivial (E := N.model hc) hk hd' hX) hL₀ hL hg.areFamilies
    ⟨χ, hχ, hg⟩ hoff (fun ha {_ _} hσ hδ hr hδ' => ⟨χ', hQ' ▸ hχ' e, hg.addCircle N hc ha ho hδ hδ'
      fun i h h' => N.areEquivalentFamilies_of_range_eq (areEquivalentFamilies_exchangeSides hk hd
        hd' hK he hβ (congrArg SignedPair.chern hP) hQ' ha hσ i h h')
        ((hg.areFamilies.addCircle N hc ha hδ).isDiagramFamily i) (congrFun hr i)⟩) hn hn'
    (hB₂ := j ▸ j' ▸ N.bends_bodyPair hc hk hd hd' hK he hβ hQ') (hb₁.rename j j')

/-- **Bends of pairs commute with exchanges** of handlebodies. -/
theorem IsPairBend.comp_rightHom {b b₁} (hb : B.IsPairBend L hk hd hd' hK he hβ hP v v' b)
    (hb₁ : B.IsPairBend L hk hd hd' hK he hβ hQ w w' b₁) :
    b ≫ T.rightHom (E := N.model hc) hk hd' h' v' w' = T.rightHom hk hd h v w ≫ b₁ := by
  obtain ⟨κ, i, hκ, b, hb, rfl⟩ := hb
  obtain ⟨κ₁, i₁, hκ₁, b₁, hb₁, rfl⟩ := hb₁
  have hs := hκ₁.of_exchange h'
  have hs' := Q'.isSignClass_signClass (d := d') (D := N.model hc) |>.of_exchange h'
  -- the bend of the first pair, for the classes of the second one
  obtain ⟨b₂, hb₂⟩ := B.exists_isBendOver hk hd hd' hK he hβ hP hL₀ hL i₁ v v'
  have e₁ := hb.comp_signHom hL₀ hL P.move_refl P'.move_refl
    (Cut.actsAs_of_notMem (image_id _) isClosed_empty
      (fun x => let ⟨q, hq⟩ := Path.Homotopic.Quotient.mk_surjective x; ⟨q, hq, fun _ => id⟩)
      fun _ _ _ _ h => h) (image_id _) P.isSignClass_signClass
    (Q.isSignClass_signClass.of_exchange h) hκ hs hb₂
  have e₂ := hb₂.comp_turnOver hL₀ hL h h' hb₁
  have e₃ := T.turnOver_comp_signHom (D := N.model hc) hk hd' h' hκ₁ Q'.isSignClass_signClass v' v'
    w' w'
  have e₄ := T.signHom_comp (D := N.model hc) (E := N.model hc) (G := N.model hc) hk hk hk hd' hd'
    hd' hκ P'.isSignClass_signClass hs' (g'' := .refl F') (fun _ => rfl) P'.move_refl P'.move_refl
    P'.move_refl v' v' v'
  have e₅ := T.signHom_comp (D := N.model hc) (E := N.model hc) (G := N.model hc) hk hk hk hd' hd'
    hd' hκ hs hs' (g'' := .refl F') (fun _ => rfl) P'.move_refl P'.move_refl P'.move_refl v' v' v'
  have sq := (CommSq.vert_comp ⟨e₁⟩ ⟨e₂⟩).horiz_comp (.vert_comp ⟨e₄.trans e₅.symm⟩ ⟨e₃.symm⟩)
  exact comp_eq_of_eq (T.rightHom_eq_signHom (D := N.model hc) hk hd' h' v' v' w')
    (T.rightHom_eq_signHom hk hd h v v w) sq.w

end SurfaceNecks

end RefinedNotions.SignedNaturality
