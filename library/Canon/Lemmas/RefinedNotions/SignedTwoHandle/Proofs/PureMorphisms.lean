/-
The morphisms of pure exchanges of pairs of handlebodies, with signs.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Bends.Proofs.SignClasses
import Canon.Lemmas.RefinedNotions.SignedNaturality.Sides.Proofs.UnsignedPairs
import Canon.Lemmas.RefinedNotions.SignedTwoHandle.Proofs.PureFamilies

/-!
# Pure exchanges with signs

A theory of surfaces in the hat flavour has morphisms for the circles of pure exchanges.  On the
surface of a diagram they are one morphism between the objects of the two pairs of handlebodies.
With the trivial class of signs it commutes with the isomorphisms of diffeomorphisms.

## Main definitions

* `RefinedNotions.SignedNaturality.SurfaceTheory.HasPureExchanges`: theories in which the circles have
  morphisms.
* `RefinedNotions.WithoutSigns`: related pairs of handlebodies with the trivial class of signs.
* `RefinedNotions.pureTurn`: the morphism for one class of degree one.
* `RefinedNotions.pureHom`: the morphism between the objects of the pairs.

## Main results

* `RefinedNotions.isHatFamily_pair`: circles of the three handlebodies and their images.
* `RefinedNotions.isExchangeClass_pure`: the circles are a class of exchanges of the theory.
* `RefinedNotions.pureHom_comp_pairHom`: the morphisms are natural.
-/

open CategoryTheory Set FloerAnalysis Bruschlinsky
open FurtherProofs.FloerNaturality BasedSurface RefinedNotions.SignedNaturality
open FloerAnalysis.Isotopy (IsDiagramFamily)
open scoped Manifold ContDiff ENNReal

universe u v

noncomputable section

namespace RefinedNotions

/-- In the theory `T` the families of pure exchanges have morphisms. -/
def SignedNaturality.SurfaceTheory.HasPureExchanges {C : Type u} [Category.{v} C]
    (T : SurfaceTheory .hat C) : Prop :=
  ∀ {E : PointedDiagram} {m : Fin E.k} (κ : H1 E.Surface) {S S' : TupleSystem E} {N : ℕ}
    {c : Fin N → CircleFamily E} {σ : Fin N → Fin 3},
    ArePureExchanged m S S' c σ → (T.on E m κ).Exchanged S S' c σ

section Relations

variable {F F' : BasedSurface}

/-- Diffeomorphisms carry pure exchanges along. -/
theorem IsPureExchange.move (g : Diffeo F F') {P Q : BodyPair F} (h : IsPureExchange P Q) :
    IsPureExchange (BodyPair.move g P) (BodyPair.move g Q) where
  toIsUpperExchange := h.toIsUpperExchange.move g
  isPureIn := by
    rintro ⟨L, hL⟩ n hn hL'
    obtain ⟨L₀, h₀, rfl⟩ := Body.mem_windings_map.1 hL
    obtain ⟨_, hA', _, hB', e⟩ := Submodule.mem_sup.1 hL'
    obtain ⟨A, hA, rfl⟩ := Body.mem_windings_map.1 hA'
    obtain ⟨B, hB, rfl⟩ := Body.mem_windings_map.1 hB'
    replace e : (A + B).comp _ = (n • L₀).comp _ := e
    rw [LinearMap.cancel_right g.pullback_surjective] at e
    obtain ⟨A, hA, B, hB, e⟩ := Submodule.mem_sup.1
      (h.isPureIn ⟨L₀, h₀⟩ n hn (e ▸ Submodule.add_mem_sup hA hB :))
    exact Submodule.mem_sup.2 ⟨_, Body.mem_windings_map.2 ⟨A, hA, rfl⟩, _,
      Body.mem_windings_map.2 ⟨B, hB, rfl⟩, congrArg (LinearMap.comp · _) e⟩

variable {R : ∀ ⦃F : BasedSurface⦄, BodyPair F → BodyPair F → Prop}

/-- Pairs with the trivial class of signs whose pairs of handlebodies are related by `R`. -/
structure WithoutSigns (R : ∀ ⦃F : BasedSurface⦄, BodyPair F → BodyPair F → Prop)
    ⦃F : BasedSurface⦄ (P Q : SignedPair F) : Prop where
  chern : R P.chern Q.chern
  fst : P = .ofBodyPair P.chern
  snd : Q = .ofBodyPair Q.chern

namespace WithoutSigns

/-- Diffeomorphisms carry the pairs along. -/
theorem move (g : Diffeo F F') (hR : ∀ {P Q : BodyPair F}, R P Q → R (P.move g) (Q.move g))
    {P Q : SignedPair F} (h : WithoutSigns R P Q) : WithoutSigns R (P.move g) (Q.move g) where
  chern := hR h.chern
  fst := (congrArg (SignedPair.move g) h.fst).trans (SignedPair.move_ofBodyPair g _)
  snd := (congrArg (SignedPair.move g) h.snd).trans (SignedPair.move_ofBodyPair g _)

/-- The pairs with one more handle. -/
theorem bend (K : Cut F) (e : K.Dual) (hR : ∀ {P Q : BodyPair K.base}, R P Q →
    R (BodyPair.bend K e P) (BodyPair.bend K e Q)) {P Q : SignedPair K.base}
    (h : WithoutSigns R P Q) : WithoutSigns R (P.bend K e) (Q.bend K e) where
  chern := hR h.chern
  fst := (congrArg (SignedPair.bend K e) h.fst).trans (SignedPair.bend_ofBodyPair K e _)
  snd := (congrArg (SignedPair.bend K e) h.snd).trans (SignedPair.bend_ofBodyPair K e _)

end WithoutSigns

end Relations

/-- The class zero has the values of the trivial signs. -/
theorem isSignClass_zero {F : BasedSurface} {E : PointedDiagram}
    {d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {P : SignedPair F} (h : P = .ofBodyPair P.chern) :
    P.IsSignClass d 0 :=
  ⟨0, congrArg SignedPair.sign h, map_zero _⟩

variable {F F' : BasedSurface} {E D : PointedDiagram} {m : Fin E.k} {m' : Fin D.k}
  {d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {e : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F'} (hk : E.k = 1)
  (hk' : D.k = 1) (hd : F.IsReadOn (E.w m) d) (he : F'.IsReadOn (D.w m') e)

include hk hk' hd he in
/-- **Admissible circles of the three handlebodies** are carried to those of their images. -/
theorem isHatFamily_pair {P Q : BodyPair F} (g : Diffeo F F') {N : ℕ} {c : Fin N → CircleFamily E}
    {c' : Fin N → CircleFamily D} {σ : Fin N → Fin 3} (hc : IsHatFamily d m P Q c σ)
    (hc' : ∀ a, IsDiagramFamily D (c' a))
    (hcc : ∀ a, (range fun k => range (pairMotion d e g ∘ c a k)) = range (range ∘ c' a)) :
    IsHatFamily e m' (P.move g) (Q.move g) c' σ where
  admissible := by
    have h := isGuardedFamily_pair hk hk' hd he g ((isAdmissibleFamily_iff hk 0).1 hc.admissible)
      hc' hcc
    rw [AddMonoidHom.zero_comp] at h
    exact (isAdmissibleFamily_iff hk' 0).2 h
  fst := (isCarriedSystem_pair hk hk' hd he g P).setting hc.fst hc' hcc
  snd := (isCarriedSystem_pair hk hk' hd he g Q).setting hc.snd hc' hcc

variable {C : Type u} [Category.{v} C] [Fact (1 ≤ (3 : ℝ≥0∞))] {T : SurfaceTheory .hat C}
  (hT : T.HasPureExchanges)
include hT

section Bodies

variable {P Q : BodyPair F} (h : IsPureExchange P Q)
include hk hd h

/-- **The circles of a pure exchange** are a class of exchanges of the theory. -/
theorem isExchangeClass_pure (κ : H1 E.Surface) : (T.on E m κ).IsExchangeClass (pairTuples d m P)
    (pairTuples d m Q) (IsPairSetting d m P) (IsPairSetting d m Q) (bodyCircles d m P.lower)
    (bodyCircles d m P.upper) (bodyCircles d m Q.upper) (IsHatFamily d m P Q) where
  toIsExchangeClass := isExchangeClass_isHatFamily hk hd h.toIsUpperExchange
  exchanged hc := hT κ ⟨hk, F, d, P, Q, hd, h, rfl, rfl, hc.admissible⟩

/-- The morphism of a pure exchange, for any class. -/
def pureTurn (κ : H1 E.Surface) (v : PairVertex d m .hat P) (w : PairVertex d m .hat Q) :
    (T.on E m κ).complex v ⟶ (T.on E m κ).complex w :=
  (isExchangeClass_pure hk hd hT h κ).exchangeHom v
    (w.rename (congrArg (bodyCircles d m) h.lower_eq))

end Bodies

variable {P Q : SignedPair F} {P' Q' : SignedPair F'} (h : WithoutSigns @IsPureExchange P Q)
  (h' : WithoutSigns @IsPureExchange P' Q')

/-- **The morphism of a pure exchange** with the trivial class of signs. -/
def pureHom (v : PairVertex d m .hat P.chern) (w : PairVertex d m .hat Q.chern) :
    T.pairObj P v ⟶ T.pairObj Q w :=
  T.signHom hk hk hd hd P.isSignClass_signClass (isSignClass_zero h.fst) P.move_refl v v ≫
    pureTurn hk hd hT h.chern 0 v w ≫
      T.signHom hk hk hd hd (isSignClass_zero h.snd) Q.isSignClass_signClass Q.move_refl w w

/-- Diffeomorphisms carry the morphisms for the class zero to each other. -/
theorem pureTurn_comp_signHom {g : Diffeo F F'} (hP : P.move g = P') (hQ : Q.move g = Q')
    (v : PairVertex d m .hat P.chern) (w : PairVertex d m .hat Q.chern)
    (v' : PairVertex e m' .hat P'.chern) (w' : PairVertex e m' .hat Q'.chern) :
    pureTurn hk hd hT h.chern 0 v w ≫ T.signHom hk hk' hd he (isSignClass_zero h.snd)
        (isSignClass_zero h'.snd) hQ w w' =
      T.signHom hk hk' hd he (isSignClass_zero h.fst) (isSignClass_zero h'.fst) hP v v' ≫
        pureTurn hk' he hT h'.chern 0 v' w' := by
  have hP' : P.chern.move g = P'.chern := congrArg SignedPair.chern hP
  have hQ' : Q.chern.move g = Q'.chern := congrArg SignedPair.chern hQ
  exact T.exchangeHom_rename_comp_carryHom hk hk' hd he h.chern.lower_eq h'.chern.lower_eq hQ'
    (isExchangeClass_pure hk hd hT h.chern 0) (isExchangeClass_pure hk' he hT h'.chern 0)
    (fun hc hc' hcc => hP' ▸ hQ' ▸ isHatFamily_pair hk hk' hd he g hc hc' hcc)
    (fun L _ => by rw [map_zero, map_zero, map_zero]) _ _ v w v' w'

/-- **The morphisms of pure exchanges are natural.** -/
theorem pureHom_comp_pairHom {g : Diffeo F F'} (hP : P.move g = P') (hQ : Q.move g = Q')
    (v : PairVertex d m .hat P.chern) (w : PairVertex d m .hat Q.chern)
    (v' : PairVertex e m' .hat P'.chern) (w' : PairVertex e m' .hat Q'.chern) :
    pureHom hk hd hT h v w ≫ T.pairHom hk hk' hd he hQ w w' =
      T.pairHom hk hk' hd he hP v v' ≫ pureHom hk' he hT h' v' w' := by
  have e₁ := T.signHom_comp hk hk hk' hd hd he P.isSignClass_signClass (isSignClass_zero h.fst)
    (isSignClass_zero h'.fst) (g'' := g) (fun _ => rfl) P.move_refl hP hP v v v'
  have e₂ := T.signHom_comp hk hk' hk' hd he he P.isSignClass_signClass P'.isSignClass_signClass
    (isSignClass_zero h'.fst) (g'' := g) (fun _ => rfl) hP P'.move_refl hP v v' v'
  have e₃ := T.signHom_comp hk hk hk' hd hd he (isSignClass_zero h.snd) Q.isSignClass_signClass
    Q'.isSignClass_signClass (g'' := g) (fun _ => rfl) Q.move_refl hQ hQ w w w'
  have e₄ := T.signHom_comp hk hk' hk' hd he he (isSignClass_zero h.snd) (isSignClass_zero h'.snd)
    Q'.isSignClass_signClass (g'' := g) (fun _ => rfl) hQ Q'.move_refl hQ w w' w'
  exact (CommSq.horiz_comp ⟨e₁.trans e₂.symm⟩ (.horiz_comp
    ⟨pureTurn_comp_signHom hk hk' hd he hT h h' hP hQ v w v' w'⟩ ⟨e₃.trans e₄.symm⟩)).w

end RefinedNotions
