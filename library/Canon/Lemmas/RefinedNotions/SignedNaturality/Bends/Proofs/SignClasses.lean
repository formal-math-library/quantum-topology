/-
Classes of degree one with the values of the signs of a pair of handlebodies.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Interface.Proofs.PairRights

/-!
# Classes of signs

The objects of a pair of handlebodies with signs are formed with a class of degree one on the
surface of a diagram.  Any class with the values of the signs gives isomorphic objects, and
diffeomorphisms and exchanges act on them in the same way.

## Main definitions

* `RefinedNotions.SignedNaturality.SignedPair.IsSignClass`: the classes.
* `RefinedNotions.SignedNaturality.SurfaceTheory.signHom`: the morphism of a diffeomorphism.
* `RefinedNotions.SignedNaturality.SurfaceTheory.turnOver`: the morphism of an exchange.

## Main results

* `RefinedNotions.SignedNaturality.SurfaceTheory.signHom_comp`: the morphisms compose.
* `RefinedNotions.SignedNaturality.SurfaceTheory.isIso_signHom`: changes of the class.
* `RefinedNotions.SignedNaturality.SurfaceTheory.turnOver_comp_signHom`: exchanges are natural.
-/

open CategoryTheory Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality Bruschlinsky
open FurtherProofs.FloerNaturality hiding vertexIso pairMap rightHom exchangeHom
  IsExchangeClass
open BasedSurface
open scoped Manifold ContDiff ENNReal

universe u v

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {F F' F'' : BasedSurface} {D E G : PointedDiagram} {d : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F}
  {e : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F'} {k : G.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F''} {m : Fin D.k}
  {m' : Fin E.k} {m'' : Fin G.k} {g : Diffeo F F'} {g' : Diffeo F' F''} {P Q : SignedPair F}
  {P' Q' : SignedPair F'} {P'' : SignedPair F''} {κ κ₁ : H1 D.Surface} {κ' : H1 E.Surface}
  {κ'' : H1 G.Surface} (hk : D.k = 1) (hk' : E.k = 1) (hk'' : G.k = 1)
  (hd : F.IsReadOn (D.w m) d) (he : F'.IsReadOn (E.w m') e) (hG : F''.IsReadOn (G.w m'') k)

namespace SignedPair

/-- The identity keeps every pair. -/
theorem move_refl (P : SignedPair F) : P.move (.refl F) = P :=
  signedPairs.move_of_isTrivial _ (Diffeo.isTrivial_of_apply_eq _ fun _ => rfl) P

/-- The class `κ` on the surface of a diagram has the values of the signs of the pair `P`. -/
def IsSignClass (P : SignedPair F) (d : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F) (κ : H1 D.Surface) :
    Prop :=
  ∃ κ₀ : H1 F, P.sign = signLabel P.chern.lower P.chern.upper κ₀ ∧
    pullback (d.toHomeomorph : C(D.Surface, F)) κ₀ = κ

/-- The class of a pair. -/
theorem isSignClass_signClass (P : SignedPair F) : P.IsSignClass d (P.signClass d) :=
  ⟨_, P.exists_sign.choose_spec, rfl⟩

namespace IsSignClass

/-- The classes of an exchanged pair. -/
theorem of_exchange (hκ : Q.IsSignClass d κ) (h : signedPairs.Exchange P Q) :
    P.IsSignClass d κ := by
  obtain ⟨κ₀, h₀, e⟩ := hκ
  obtain ⟨κ₁, h₁⟩ := P.exists_sign
  have key : ∀ L ∈ P.chern.lower.windings ⊓ P.chern.upper.windings, L κ₀ ≡ L κ₁ [ZMOD 2] :=
    fun L hL => (h₀.subset (h.2 (h₁.symm.subset
      (show (L, L κ₁) ∈ signLabel _ _ κ₁ from ⟨hL, .refl _⟩)))).2
  exact ⟨κ₀, h₁.trans (ext fun z => and_congr_right fun hz =>
    ⟨(key z.1 hz).trans, (key z.1 hz).symm.trans⟩), e⟩

include hk hd in
/-- **The classes of a pair and of its image** agree on the windings that die in both
handlebodies. -/
theorem agreeOn (hκ : P.IsSignClass d κ) (hκ' : P'.IsSignClass e κ') (hP : P.move g = P')
    {Φ : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E.Surface} (hΦ : ∀ x, e (Φ x) = g (d x)) :
    AgreeOn Φ (circleSpan (bodyCircles d m P.chern.lower) ⊓
      circleSpan (bodyCircles d m P.chern.upper)) κ κ' := by
  subst hP
  obtain ⟨κ₀, h₀, rfl⟩ := hκ
  obtain ⟨κ₁, h₁, rfl⟩ := hκ'
  intro L hL
  have h : P.sign = signLabel P.chern.lower P.chern.upper (g.pullback κ₁) := by
    rw [← g.label_symm_label (Λ := P.sign), ← g.label_symm_label (Λ := signLabel _ _ _),
      label_signLabel]
    exact congrArg g.symm.label h₁
  have e₁ : pullback (Φ.toHomeomorph : C(D.Surface, E.Surface))
      (pullback (e.toHomeomorph : C(E.Surface, F')) κ₁) =
        pullback (d.toHomeomorph : C(D.Surface, F)) (g.pullback κ₁) := by
    rw [← pullback_comp]
    refine Eq.trans ?_ (pullback_comp _ _ _)
    exact congrArg (pullback · _) (ContinuousMap.ext hΦ)
  rw [e₁]
  exact (P.apply_signClass hk hd h₀ hL).symm.trans (P.apply_signClass hk hd h hL)

include hk hk' hd he in
/-- **A diffeomorphism carries the system of a pair** with such a class to that of its image. -/
theorem isSystemMap (hκ : P.IsSignClass d κ) (hκ' : P'.IsSignClass e κ') (hP : P.move g = P')
    {Φ : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E.Surface} (hΦ : ∀ x, e (Φ x) = g (d x)) :
    IsSystemMap Φ m κ (pairTuples d m P.chern) (IsPairSetting d m P.chern)
      (bodyCircles d m P.chern.lower) (bodyCircles d m P.chern.upper) m' κ'
      (pairTuples e m' P'.chern) (IsPairSetting e m' P'.chern) (bodyCircles e m' P'.chern.lower)
      (bodyCircles e m' P'.chern.upper) :=
  isSystemMap_pair hk hk' hd he hΦ (congrArg SignedPair.chern hP) (hκ.agreeOn hk hd hκ' hP hΦ)

end IsSignClass

end SignedPair

namespace SurfaceTheory

variable {f : Flavour} {C : Type u} [Category.{v} C] [Fact (1 ≤ (3 : ℝ≥0∞))] (T : SurfaceTheory f C)
  (hκ : P.IsSignClass d κ) (hκ₁ : P.IsSignClass d κ₁) (hκ' : P'.IsSignClass e κ')
  (hκ'' : P''.IsSignClass k κ'')

/-- The morphism of a diffeomorphism of based surfaces, for any classes with the values of the
signs. -/
def signHom (hP : P.move g = P') (v : PairVertex d m f P.chern) (v' : PairVertex e m' f P'.chern) :
    (T.on D m κ).complex v ⟶ (T.on E m' κ').complex v' :=
  T.carryHom (hκ.isSystemMap hk hk' hd he hκ' hP (apply_pairMotion g))
    (isSidedClass_isPairSetting hk hd) (hasReferences_isPairSetting hk hd)
    (isSidedClass_isPairSetting hk' he) (hasReferences_isPairSetting hk' he) v v'

/-- It can be read with every diffeomorphism of the surfaces that has the same values. -/
theorem signHom_eq (hP : P.move g = P') {Φ : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E.Surface}
    (hΦ : ∀ x, e (Φ x) = g (d x)) (M : IsSystemMap Φ m κ (pairTuples d m P.chern)
      (IsPairSetting d m P.chern) (bodyCircles d m P.chern.lower) (bodyCircles d m P.chern.upper) m'
      κ' (pairTuples e m' P'.chern) (IsPairSetting e m' P'.chern) (bodyCircles e m' P'.chern.lower)
      (bodyCircles e m' P'.chern.upper)) (v : PairVertex d m f P.chern)
    (v' : PairVertex e m' f P'.chern) : T.signHom hk hk' hd he hκ hκ' hP v v' =
      T.carryHom M (isSidedClass_isPairSetting hk hd) (hasReferences_isPairSetting hk hd)
        (isSidedClass_isPairSetting hk' he) (hasReferences_isPairSetting hk' he) v v' :=
  T.carryHom_congr _ _ _ _ _ M
    (fun x => e.injective ((apply_pairMotion g x).trans (hΦ x).symm)) v v'

/-- **The morphisms compose.** -/
theorem signHom_comp {g'' : Diffeo F F''} (hg : ∀ x, g'' x = g' (g x)) (hP : P.move g = P')
    (hP' : P'.move g' = P'') (hP'' : P.move g'' = P'') (v : PairVertex d m f P.chern)
    (v' : PairVertex e m' f P'.chern) (v'' : PairVertex k m'' f P''.chern) :
    T.signHom hk hk' hd he hκ hκ' hP v v' ≫ T.signHom hk' hk'' he hG hκ' hκ'' hP' v' v'' =
      T.signHom hk hk'' hd hG hκ hκ'' hP'' v v'' :=
  T.carryHom_comp _ _ _ _ _ _ _ _ _ (fun x => k.injective ((apply_pairMotion g'' x).trans
    ((hg _).trans ((congrArg g' (apply_pairMotion g x)).symm.trans
      (apply_pairMotion g' _).symm)))) v v' v''

/-- **Isotopies act as the identifications.** -/
theorem signHom_of_isTrivial {g : Diffeo F F} (hg : g.IsTrivial) (hP : P.move g = P)
    (v v' : PairVertex d m f P.chern) : T.signHom hk hk hd hd hκ hκ hP v v' =
      ((T.on D m κ).vertexIso (isSidedClass_isPairSetting hk hd) (hasReferences_isPairSetting hk hd)
        v v').hom :=
  T.carryHom_eq_vertexIso _ _ (fun _ => carries_pair_of_isTrivial hk hd)
    (fun _ hX => have h := hX.exists_diffeo hd
      hκ.isSystemMap hk hk hd hd hκ (signedPairs.move_of_isTrivial _ h.choose_spec.1 P)
        fun x => (h.choose_spec.2 x).symm) (isTrivial_readMotion hk hd hg) v v'

/-- Diffeomorphisms that agree on loops have the same morphism. -/
theorem exists_signHom_eq {g g' : Diffeo F F} (hg : g.loops = g'.loops) (hQ : Q.IsSignClass d κ₁)
    (h' : P.move g' = Q) (v : PairVertex d m f P.chern) (w : PairVertex d m f Q.chern) :
    ∃ h : P.move g = Q,
      T.signHom hk hk hd hd hκ hQ h v w = T.signHom hk hk hd hd hκ hQ h' v w := by
  have ht := Diffeo.isTrivial_symm_trans hg.symm
  have hm : Q.move (g'.symm.trans g) = Q := signedPairs.move_of_isTrivial _ ht Q
  have e : g'.trans (g'.symm.trans g) = g :=
    Diffeo.ext fun x => congrArg g (g'.toDiffeomorph.symm_apply_apply x)
  have h : P.move g = Q :=
    (congrArg P.move e.symm).trans ((signedPairs.move_trans _ _ P).trans ((congrArg _ h').trans hm))
  have h₁ := T.signHom_comp hk hk hk hd hd hd hκ hQ hQ
    (fun x => congrArg (fun k : Diffeo F F => k x) e.symm) h' hm h v w w
  rw [T.signHom_of_isTrivial hk hd hQ ht, (T.on D m κ₁).vertexIso_self] at h₁
  exact ⟨h, h₁.symm.trans (Category.comp_id _)⟩

/-- The morphisms are isomorphisms. -/
theorem isIso_signHom (hP : P.move g = P') (v : PairVertex d m f P.chern)
    (v' : PairVertex e m' f P'.chern) : IsIso (T.signHom hk hk' hd he hκ hκ' hP v v') := by
  have hg := Diffeo.isTrivial_of_apply_eq (g.trans g.symm) g.toDiffeomorph.symm_apply_apply
  have hg' := Diffeo.isTrivial_of_apply_eq (g.symm.trans g) g.toDiffeomorph.apply_symm_apply
  have h₁ : P.move (g.trans g.symm) = P := signedPairs.move_of_isTrivial _ hg P
  have h₂ : P'.move (g.symm.trans g) = P' := signedPairs.move_of_isTrivial _ hg' P'
  have h₃ : P'.move g.symm = P := by
    rw [← hP]
    exact (signedPairs.move_trans g g.symm P).symm.trans h₁
  refine ⟨T.signHom hk' hk he hd hκ' hκ h₃ v' v, ?_, ?_⟩
  · rw [T.signHom_comp hk hk' hk hd he hd hκ hκ' hκ (fun _ => rfl) hP h₃ h₁,
      T.signHom_of_isTrivial hk hd hκ hg h₁, (T.on D m κ).vertexIso_self]
    rfl
  · rw [T.signHom_comp hk' hk hk' he hd he hκ' hκ hκ' (fun _ => rfl) h₃ hP h₂,
      T.signHom_of_isTrivial hk' he hκ' hg' h₂, (T.on E m' κ').vertexIso_self]
    rfl

/-- The morphism of an exchange of the second handlebody, for any class. -/
def turnOver {P Q : BodyPair F} (h : P.IsExchange Q) (κ : H1 D.Surface) (v : PairVertex d m f P)
    (w : PairVertex d m f Q) : (T.on D m κ).complex v ⟶ (T.on D m κ).complex w :=
  (isExchangeClass_pair hk hd h (T.on D m κ)).exchangeHom v
    (w.rename (congrArg (bodyCircles d m) h.lower_eq))

variable (h : signedPairs.Exchange P Q)

/-- **The morphism of an exchange of pairs** changes the class first. -/
theorem rightHom_eq_signHom (v u : PairVertex d m f P.chern) (w : PairVertex d m f Q.chern) :
    T.rightHom hk hd h v w = T.signHom hk hk hd hd P.isSignClass_signClass
      (Q.isSignClass_signClass.of_exchange h) P.move_refl v u ≫
        T.turnOver hk hd h.1 (Q.signClass d) u w := by
  have hid : ∀ x, d ((.refl _ D.Surface _ : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface) x) =
      (Diffeo.refl F) (d x) := fun _ => rfl
  have M := P.isSignClass_signClass.isSystemMap hk hk hd hd
    (Q.isSignClass_signClass.of_exchange h) P.move_refl hid
  rw [T.signHom_eq hk hk hd hd _ _ P.move_refl hid M]
  exact T.rightHom_eq hk hd h M v u w

/-- **Exchanges are natural** for changes of the class. -/
theorem turnOver_comp_signHom (hκ : Q.IsSignClass d κ) (hκ₁ : Q.IsSignClass d κ₁)
    (v v' : PairVertex d m f P.chern) (w w' : PairVertex d m f Q.chern) :
    T.turnOver hk hd h.1 κ v w ≫ T.signHom hk hk hd hd hκ hκ₁ Q.move_refl w w' =
      T.signHom hk hk hd hd (hκ.of_exchange h) (hκ₁.of_exchange h) P.move_refl v v' ≫
        T.turnOver hk hd h.1 κ₁ v' w' :=
  T.exchangeHom_comp_carryHom_pair hk hk hd hd (apply_pairMotion (.refl F)) h.1 h.1
    (congrArg SignedPair.chern P.move_refl) (congrArg SignedPair.chern Q.move_refl) _ _ v w v' w'

end SurfaceTheory

end RefinedNotions.SignedNaturality
